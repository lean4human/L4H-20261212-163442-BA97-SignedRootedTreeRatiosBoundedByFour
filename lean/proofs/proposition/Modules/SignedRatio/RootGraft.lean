import SignedRatio.RootAssembly

noncomputable section

private def componentTree (c : SignedTreeClass) : RatioSignedRootedTree c.1 :=
  c.2.out

private theorem componentTree_class (c : SignedTreeClass) :
    (⟨c.1, Quot.mk _ (componentTree c)⟩ : SignedTreeClass) = c :=
  congrArg (Sigma.mk c.1) (Quot.out_eq c.2)

variable {X : Type} [Fintype X] (component : X → SignedTreeClass)

private abbrev GraftCarrier :=
  Option (Σ i : X, Fin (component i).1)

private def graftParent : GraftCarrier component → GraftCarrier component
  | none => none
  | some ⟨i, v⟩ =>
    if v = (componentTree (component i)).root then none
    else some ⟨i, (componentTree (component i)).parent v⟩

omit [Fintype X] in
private theorem graftParent_reaches (v : GraftCarrier component) :
    ∃ k : ℕ, ((graftParent component)^[k]) v = none := by
  cases v with
  | none => exact ⟨0, rfl⟩
  | some v =>
    obtain ⟨i, v⟩ := v
    let T := componentTree (component i)
    have descend (d : ℕ) : ∀ w, signedTreeDepth T w = d →
        ∃ k : ℕ, ((graftParent component)^[k]) (some ⟨i, w⟩) = none := by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro w size
        by_cases h : w = T.root
        · exact ⟨1, by simpa [graftParent, T] using h⟩
        · have step := signedTreeDepth_parent_succ T h
          obtain ⟨k, hk⟩ := ih _ (by omega) (T.parent w) rfl
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          simpa [graftParent, T, h] using hk
    exact descend _ v rfl

private def graftLabels :
    GraftCarrier component ≃ Fin (Fintype.card (GraftCarrier component)) :=
  Fintype.equivFin _

private def graftTree (label : X → Bool) :
    RatioSignedRootedTree (Fintype.card (GraftCarrier component)) where
  root := graftLabels component none
  parent := fun x => graftLabels component (graftParent component ((graftLabels component).symm x))
  parent_root := by simp [graftParent]
  reaches_root := by
    intro x
    let e := graftLabels component
    let p := graftParent component
    have conjugate : Function.Semiconj e p (fun x => e (p (e.symm x))) := by intro v; simp
    obtain ⟨k, reaches⟩ := graftParent_reaches component (e.symm x)
    exact ⟨k, by simpa using ((conjugate.iterate_right k) (e.symm x)).symm.trans (congrArg e reaches)⟩
  sign := fun x =>
    match (graftLabels component).symm x with
    | none => false
    | some ⟨i, v⟩ =>
      if v = (componentTree (component i)).root then label i
      else (componentTree (component i)).sign v
  sign_root := by simp

private abbrev graftVertex (i : X) (v : Fin (component i).1) :=
  graftLabels component (some ⟨i, v⟩)

variable (label : X → Bool)

private theorem graftVertex_ne_root (i : X) (v : Fin (component i).1) :
    graftVertex component i v ≠ (graftTree component label).root := by
  intro eq
  have h : some (⟨i, v⟩ : Σ i : X, Fin (component i).1) = none :=
    (graftLabels component).injective eq
  cases h

private theorem graftVertex_parent (i : X) (v : Fin (component i).1) :
    (graftTree component label).parent (graftVertex component i v) =
      if v = (componentTree (component i)).root then (graftTree component label).root
      else graftVertex component i ((componentTree (component i)).parent v) := by
  by_cases h : v = (componentTree (component i)).root <;> simp [graftTree, graftParent, h]

private theorem graftVertex_sign (i : X) (v : Fin (component i).1) :
    (graftTree component label).sign (graftVertex component i v) =
      if v = (componentTree (component i)).root then label i else (componentTree (component i)).sign v := by
  simp [graftTree]

private def graftChild (i : X) : SignedChild (graftTree component label) :=
  let T := componentTree (component i)
  ⟨graftVertex component i T.root, graftVertex_ne_root component label i T.root,
    (graftVertex_parent component label i T.root).trans (ite_eq_left (show T.root = _ from rfl))⟩

private theorem graftVertex_root_child (i : X) (v : Fin (component i).1) :
    signedRootChild (graftTree component label) (graftVertex component i v) =
      (graftChild component label i).val := by
  let T := componentTree (component i)
  let U := graftTree component label
  have descend (d : ℕ) : ∀ w, signedTreeDepth T w = d →
      signedRootChild U (graftVertex component i w) = (graftChild component label i).val := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w size
      by_cases h : w = T.root
      · subst w
        exact signedRootChild_eq_self_of_parent_eq_root U (graftChild component label i).property.1
          (graftChild component label i).property.2
      · have step := signedTreeDepth_parent_succ T h
        have p : U.parent (graftVertex component i w) = graftVertex component i (T.parent w) := by
          simpa [T, h] using graftVertex_parent component label i w
        have stay : U.parent (graftVertex component i w) ≠ U.root := by
          rw [p]
          exact graftVertex_ne_root component label i _
        rw [← signedRootChild_parent_eq U (graftVertex_ne_root component label i w) stay, p]
        exact ih _ (by omega) (T.parent w) rfl
  exact descend _ v rfl

private theorem graft_index_eq {i j : X} {v : Fin (component i).1} {w : Fin (component j).1}
    (eq : graftVertex component i v = graftVertex component j w) : i = j := by
  have some_eq := (graftLabels component).injective eq
  exact congrArg Sigma.fst (Option.some.inj some_eq)

private theorem graftChild_bijective : Function.Bijective (graftChild component label) := by
  constructor
  · intro i j h
    exact graft_index_eq component (congrArg Subtype.val h)
  · intro j
    obtain ⟨v, value⟩ := (graftLabels component).surjective j.val
    cases v with
    | none => exact (j.property.1 value.symm).elim
    | some v =>
      obtain ⟨i, v⟩ := v
      change graftVertex component i v = j.val at value
      have parent : (graftTree component label).parent (graftVertex component i v) =
          (graftTree component label).root := by rw [value, j.property.2]
      have localRoot : v = (componentTree (component i)).root := by
        by_contra h
        rw [graftVertex_parent component label, ite_eq_right h] at parent
        exact graftVertex_ne_root component label i _ parent
      exact ⟨i, Subtype.ext (by simpa [graftChild, localRoot] using value)⟩

private def graftChildEquiv : X ≃ SignedChild (graftTree component label) :=
  Equiv.ofBijective (graftChild component label) (graftChild_bijective component label)

private theorem graftChild_sign (i : X) :
    (graftTree component label).sign (graftChildEquiv component label i).val = label i := by
  change (graftTree component label).sign (graftVertex component i (componentTree (component i)).root) = _
  simp [graftVertex_sign]

private def graftBranchVertex (i : X) (v : Fin (component i).1) :
    SignedBranchVertex (graftTree component label) (graftChildEquiv component label i) :=
  ⟨graftVertex component i v, graftVertex_ne_root component label i v,
    graftVertex_root_child component label i v⟩

private theorem graftBranchVertex_bijective (i : X) :
    Function.Bijective (graftBranchVertex component label i) := by
  constructor
  · intro v w eq
    have h : graftVertex component i v = graftVertex component i w := congrArg Subtype.val eq
    exact (Sigma.mk.inj_iff.mp (Option.some.inj ((graftLabels component).injective h))).2.eq
  · intro v
    obtain ⟨w, value⟩ := (graftLabels component).surjective v.val
    cases w with
    | none => exact (v.property.1 value.symm).elim
    | some w =>
      obtain ⟨j, w⟩ := w
      change graftVertex component j w = v.val at value
      have eq : (graftChild component label j).val = (graftChild component label i).val := by
        rw [← graftVertex_root_child component label j w, value]
        exact v.property.2
      have same := graft_index_eq component eq
      subst j
      exact ⟨w, Subtype.ext value⟩

private theorem graftBranchClass (i : X) :
    signedBranchClass (graftTree component label) (graftChildEquiv component label i) = component i := by
  let T := componentTree (component i)
  let U := graftTree component label
  let j := graftChildEquiv component label i
  let g := Equiv.ofBijective (graftBranchVertex component label i)
    (graftBranchVertex_bijective component label i)
  let l := signedBranchLabels U j
  have root : g T.root = signedBranchRoot U j := Subtype.ext rfl
  have parent (v : Fin (component i).1) :
      g (T.parent v) = signedBranchParent U j (g v) := by
    by_cases h : v = T.root
    · rw [h, T.parent_root, root, signedBranchParent_root]
    · have away : (g v).val ≠ j.val := by
        intro eq
        exact h (g.injective ((Subtype.ext eq).trans root.symm))
      apply Subtype.ext
      change graftVertex component i (T.parent v) = (signedBranchParent U j (g v)).val
      rw [show (signedBranchParent U j (g v)).val = U.parent (g v).val by simp [signedBranchParent, away]]
      change graftVertex component i (T.parent v) = U.parent (graftVertex component i v)
      symm
      simpa [T, h] using graftVertex_parent component label i v
  have relabel : (⟨(component i).1, Quot.mk _ T⟩ : SignedTreeClass) =
      signedBranchClass U j := by
    apply signed_class_eq_iff.mpr
    refine ⟨g.trans l, fun _ => false, congrArg l root, ?_, ?_⟩
    · intro v
      change l (g (T.parent v)) = l (signedBranchParent U j (l.symm (l (g v))))
      rw [l.symm_apply_apply, parent]
    · intro v hv
      have away : l (g v) ≠ l (signedBranchRoot U j) :=
        fun h => hv (g.injective ((l.injective h).trans root.symm))
      change (if l (g v) = l (signedBranchRoot U j) then false else U.sign (l.symm (l (g v))).val) =
        (T.sign v ^^ false)
      rw [ite_eq_right away, l.symm_apply_apply, Bool.xor_false]
      change U.sign (graftVertex component i v) = T.sign v
      simpa [T, hv] using graftVertex_sign component label i v
  exact relabel.symm.trans (componentTree_class (component i))

private theorem signed_graft_parts (b : Bool) :
    signedRootSignPart (graftTree component label) b =
      (Finset.univ.filter (fun i : X => label i = b)).val.map component := by
  let U := graftTree component label
  let e := graftChildEquiv component label
  let : Fintype (SignedChild U) := Fintype.ofFinite _
  let A := Finset.univ.filter (fun i : X => label i = b)
  let B := Finset.univ.filter (fun j : SignedChild U => U.sign j.val = b)
  have h : A.map e.toEmbedding = B := by
    ext v
    obtain ⟨i, rfl⟩ := e.surjective v
    simp [A, B, e, U, graftChild_sign]
  change B.val.map (signedBranchClass U) = A.val.map component
  rw [← h, Finset.map_val, Multiset.map_map]
  apply congrArg (fun f => A.val.map f)
  funext i
  exact graftBranchClass component label i

def joinSignedClasses (A B : Multiset SignedTreeClass) : SignedTreeClass :=
  let a := A.toList
  let b := B.toList
  let component : Fin a.length ⊕ Fin b.length → SignedTreeClass :=
    Sum.elim (fun i => a[i.val]) (fun i => b[i.val])
  ⟨_, Quot.mk _ (graftTree component Sum.isRight)⟩

theorem joinSignedClasses_parts (A B : Multiset SignedTreeClass) :
    ∃ (n : ℕ) (T : RatioSignedRootedTree n),
      joinSignedClasses A B = ⟨n, Quot.mk _ T⟩ ∧
      signedRootSignPart T false = A ∧ signedRootSignPart T true = B := by
  let a := A.toList
  let b := B.toList
  let component : Fin a.length ⊕ Fin b.length → SignedTreeClass :=
    Sum.elim (fun i => a[i.val]) (fun i => b[i.val])
  let T := graftTree component Sum.isRight
  refine ⟨_, T, rfl, ?_, ?_⟩
  · rw [signed_graft_parts component Sum.isRight false]
    have h : Finset.univ.filter (fun i : Fin a.length ⊕ Fin b.length => i.isRight = false) =
        Finset.univ.map Function.Embedding.inl := by
      ext i
      cases i <;> simp
    rw [h, Finset.map_val, Multiset.map_map]
    change ((Finset.univ : Finset (Fin a.length)).val.map (fun i => a[i.val])) = A
    rw [Fin.univ_val_map, List.ofFn_getElem]
    exact Multiset.coe_toList A
  · rw [signed_graft_parts component Sum.isRight true]
    have h : Finset.univ.filter (fun i : Fin a.length ⊕ Fin b.length => i.isRight = true) =
        Finset.univ.map Function.Embedding.inr := by
      ext i
      cases i <;> simp
    rw [h, Finset.map_val, Multiset.map_map]
    change ((Finset.univ : Finset (Fin b.length)).val.map (fun i => b[i.val])) = B
    rw [Fin.univ_val_map, List.ofFn_getElem]
    exact Multiset.coe_toList B
