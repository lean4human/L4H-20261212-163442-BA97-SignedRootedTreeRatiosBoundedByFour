import SignedRatio.RootDecomposition

private theorem signed_depth_relabel {n : ℕ} {T U : RatioSignedRootedTree n}
    (e : Equiv.Perm (Fin n)) (root : e T.root = U.root)
    (parent : Function.Semiconj e T.parent U.parent) (v : Fin n) :
    signedTreeDepth T v = signedTreeDepth U (e v) := by
  apply Nat.le_antisymm
  · apply signedTreeDepth_le T
    apply e.injective
    rw [(parent.iterate_right _) v, root]
    exact signedTreeDepth_spec U (e v)
  · apply signedTreeDepth_le U
    rw [← (parent.iterate_right _) v, signedTreeDepth_spec T v, root]

private theorem signed_child_relabel {n : ℕ} {T U : RatioSignedRootedTree n}
    (e : Equiv.Perm (Fin n)) (root : e T.root = U.root)
    (parent : Function.Semiconj e T.parent U.parent) (v : Fin n) :
    e (signedRootChild T v) = signedRootChild U (e v) := by
  unfold signedRootChild
  rw [(parent.iterate_right _) v, signed_depth_relabel e root parent v]

private def relabelSignedChild {n : ℕ} {T U : RatioSignedRootedTree n}
    (e : Equiv.Perm (Fin n)) (root : e T.root = U.root)
    (parent : Function.Semiconj e T.parent U.parent) : SignedChild T ≃ SignedChild U where
  toFun j := ⟨e j.val, fun h => j.property.1 (e.injective (h.trans root.symm)), by
    rw [← parent j.val, j.property.2, root]⟩
  invFun q := ⟨e.symm q.val, fun h => q.property.1 ((e.symm_apply_eq.mp h).trans root), by
    apply e.injective
    rw [parent (e.symm q.val), e.apply_symm_apply, q.property.2, root]⟩
  left_inv j := Subtype.ext (e.symm_apply_apply j.val)
  right_inv q := Subtype.ext (e.apply_symm_apply q.val)

private def relabelSignedBranch {n : ℕ} {T U : RatioSignedRootedTree n}
    (e : Equiv.Perm (Fin n)) (root : e T.root = U.root)
    (parent : Function.Semiconj e T.parent U.parent) (j : SignedChild T) :
    SignedBranchVertex T j ≃ SignedBranchVertex U (relabelSignedChild e root parent j) where
  toFun v := ⟨e v.val, fun h => v.property.1 (e.injective (h.trans root.symm)), by
    rw [← signed_child_relabel e root parent, v.property.2]
    rfl⟩
  invFun w := ⟨e.symm w.val, fun h => w.property.1 ((e.symm_apply_eq.mp h).trans root), by
    apply e.injective
    rw [signed_child_relabel e root parent, e.apply_symm_apply]
    exact w.property.2⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv w := Subtype.ext (e.apply_symm_apply w.val)

private theorem signedClass_eq_of_equiv {n m : ℕ}
    {T : RatioSignedRootedTree n} {U : RatioSignedRootedTree m}
    (e : Fin n ≃ Fin m) (flip : Fin n → Bool)
    (root : e T.root = U.root) (parent : Function.Semiconj e T.parent U.parent)
    (sign : ∀ v, v ≠ T.root → U.sign (e v) = (T.sign v ^^ flip (T.parent v))) :
    (⟨n, Quot.mk _ T⟩ : SignedTreeClass) = ⟨m, Quot.mk _ U⟩ := by
  have h : n = m := by simpa using Fintype.card_congr e
  subst m
  exact congrArg (Sigma.mk n) (Quot.sound ⟨e, flip, root, parent, sign⟩)

private theorem signedBranchClass_relabel {n : ℕ} {T U : RatioSignedRootedTree n}
    (e : Equiv.Perm (Fin n)) (f : Fin n → Bool)
    (root : e T.root = U.root) (parent : Function.Semiconj e T.parent U.parent)
    (sign : ∀ v, v ≠ T.root → U.sign (e v) = (T.sign v ^^ f (T.parent v)))
    (j : SignedChild T) :
    signedBranchClass T j = signedBranchClass U (relabelSignedChild e root parent j) := by
  let k := relabelSignedChild e root parent j
  let b := relabelSignedBranch e root parent j
  let l := signedBranchLabels T j
  let r := signedBranchLabels U k
  let lex := (l.symm.trans b).trans r
  have bRoot : b (signedBranchRoot T j) = signedBranchRoot U k :=
    Subtype.ext rfl
  have bParent (v : SignedBranchVertex T j) :
      b (signedBranchParent T j v) = signedBranchParent U k (b v) := by
    by_cases hv : v.val = j.val
    · have hk : (b v).val = k.val := congrArg e hv
      unfold signedBranchParent
      rw [dite_eq_left hv, dite_eq_left hk, bRoot]
    · have hk : (b v).val ≠ k.val := fun h => hv (e.injective h)
      unfold signedBranchParent
      rw [dite_eq_right hv, dite_eq_right hk]
      exact Subtype.ext (parent v.val)
  apply signedClass_eq_of_equiv lex (fun x => f (l.symm x).val)
  · change r (b (l.symm (l (signedBranchRoot T j)))) = r (signedBranchRoot U k)
    rw [l.symm_apply_apply, bRoot]
  · intro x
    change r (b (l.symm (l (signedBranchParent T j (l.symm x))))) =
      r (signedBranchParent U k (r.symm (r (b (l.symm x)))))
    rw [l.symm_apply_apply, r.symm_apply_apply, bParent]
  · intro x nonroot
    let v := l.symm x
    have hv : v.val ≠ j.val := by
      intro h
      apply nonroot
      change x = l (signedBranchRoot T j)
      rw [← l.apply_symm_apply x]
      exact congrArg l (Subtype.ext h)
    have hk : r (b v) ≠ r (signedBranchRoot U k) := by
      intro h
      have h' := b.injective ((r.injective h).trans bRoot.symm)
      exact hv (congrArg Subtype.val h')
    have vParent : (signedBranchParent T j v).val = T.parent v.val := by
      unfold signedBranchParent
      rw [dite_eq_right hv]
    change (if r (b v) = r (signedBranchRoot U k) then false else
      U.sign (r.symm (r (b v))).val) =
      ((if x = l (signedBranchRoot T j) then false else T.sign v.val) ^^
        f (l.symm (l (signedBranchParent T j v))).val)
    rw [ite_eq_right hk, ite_eq_right (show x ≠ l (signedBranchRoot T j) from nonroot),
      r.symm_apply_apply, l.symm_apply_apply, vParent]
    exact sign v.val v.property.1

theorem signedRootSignPart_relabel {n : ℕ} {T U : RatioSignedRootedTree n}
    (e : Equiv.Perm (Fin n)) (f : Fin n → Bool)
    (root : e T.root = U.root) (parent : Function.Semiconj e T.parent U.parent)
    (sign : ∀ v, v ≠ T.root → U.sign (e v) = (T.sign v ^^ f (T.parent v))) (b : Bool) :
    signedRootSignPart T b = signedRootSignPart U (b ^^ f T.root) := by
  classical
  let eChild := relabelSignedChild e root parent
  let : Fintype (SignedChild T) := Fintype.ofFinite _
  let : Fintype (SignedChild U) := Fintype.ofFinite _
  let a := Finset.univ.filter (fun j : SignedChild T => T.sign j.val = b)
  let c := Finset.univ.filter (fun j : SignedChild U => U.sign j.val = (b ^^ f T.root))
  have child_sign (j : SignedChild T) :
      U.sign (eChild j).val = (T.sign j.val ^^ f T.root) := by
    have h := sign j.val j.property.1
    rw [j.property.2] at h
    exact h
  have hc : a.map eChild.toEmbedding = c := by
    ext v
    let j := eChild.symm v
    have eq : eChild j = v := eChild.apply_symm_apply v
    rw [← eq]
    simp only [a, c, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, child_sign]
    cases f T.root <;> simp
  change a.val.map (signedBranchClass T) = c.val.map (signedBranchClass U)
  rw [← hc, Finset.map_val, Multiset.map_map]
  apply congrArg (fun f => a.val.map f)
  funext j
  exact signedBranchClass_relabel e f root parent sign j
