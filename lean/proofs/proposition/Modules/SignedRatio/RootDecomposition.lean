import SignedRatio.Cardinality
import SignedRatio.StructuralBounds

noncomputable def signedTreeDepth {n : ℕ} (T : RatioSignedRootedTree n) (v : Fin n) : ℕ := by
  classical
  exact Nat.find (T.reaches_root v)

theorem signedTreeDepth_spec {n : ℕ} (T : RatioSignedRootedTree n) (v : Fin n) :
    (T.parent^[signedTreeDepth T v]) v = T.root := by
  classical
  exact Nat.find_spec (T.reaches_root v)

theorem signedTreeDepth_le {n k : ℕ} (T : RatioSignedRootedTree n) {v : Fin n}
    (reaches : (T.parent^[k]) v = T.root) :
    signedTreeDepth T v ≤ k := by
  classical
  exact Nat.find_min' (T.reaches_root v) reaches

theorem signedTreeDepth_zero_iff {n : ℕ} (T : RatioSignedRootedTree n) (v : Fin n) :
    signedTreeDepth T v = 0 ↔ v = T.root := by
  constructor
  · intro h
    have spec := signedTreeDepth_spec T v
    simpa [h] using spec
  · intro h
    exact Nat.eq_zero_of_le_zero (signedTreeDepth_le T (k := 0) h)

theorem signedTreeDepth_parent_succ {n : ℕ} (T : RatioSignedRootedTree n)
    {v : Fin n} (nonroot : v ≠ T.root) :
    signedTreeDepth T (T.parent v) + 1 = signedTreeDepth T v := by
  have h : 0 < signedTreeDepth T v :=
    Nat.pos_of_ne_zero (fun h => nonroot ((signedTreeDepth_zero_iff T v).mp h))
  obtain ⟨d, eq⟩ : ∃ d, signedTreeDepth T v = d + 1 := ⟨signedTreeDepth T v - 1, by omega⟩
  have later := signedTreeDepth_spec T (T.parent v)
  have earlier := signedTreeDepth_spec T v
  rw [eq, Function.iterate_succ_apply] at earlier
  have le₁ := signedTreeDepth_le T earlier
  have le₂ := signedTreeDepth_le T (k := signedTreeDepth T (T.parent v) + 1)
    (by rw [Function.iterate_succ_apply]; exact later)
  omega

noncomputable def signedRootChild {n : ℕ} (T : RatioSignedRootedTree n) (v : Fin n) : Fin n :=
  (T.parent^[signedTreeDepth T v - 1]) v

theorem signedRootChild_nonroot {n : ℕ} (T : RatioSignedRootedTree n) {v : Fin n}
    (nonroot : v ≠ T.root) : signedRootChild T v ≠ T.root := by
  intro h
  have dPos := Nat.pos_of_ne_zero (fun h => nonroot ((signedTreeDepth_zero_iff T v).mp h))
  have le := signedTreeDepth_le T (k := signedTreeDepth T v - 1) h
  omega

theorem signedRootChild_parent_eq_root {n : ℕ} (T : RatioSignedRootedTree n) {v : Fin n}
    (nonroot : v ≠ T.root) : T.parent (signedRootChild T v) = T.root := by
  have dPos := Nat.pos_of_ne_zero (fun h => nonroot ((signedTreeDepth_zero_iff T v).mp h))
  have h := signedTreeDepth_spec T v
  rw [← Nat.sub_add_cancel (show 1 ≤ signedTreeDepth T v by omega), Function.iterate_succ_apply'] at h
  exact h

theorem signedRootChild_eq_self_of_parent_eq_root {n : ℕ} (T : RatioSignedRootedTree n)
    {j : Fin n} (nonroot : j ≠ T.root) (parent : T.parent j = T.root) :
    signedRootChild T j = j := by
  have d := signedTreeDepth_parent_succ T nonroot
  rw [parent, (signedTreeDepth_zero_iff T T.root).mpr rfl] at d
  simp [signedRootChild, ← d]

theorem signedRootChild_parent_eq {n : ℕ} (T : RatioSignedRootedTree n) {v : Fin n}
    (nonroot : v ≠ T.root) (parentNonroot : T.parent v ≠ T.root) :
    signedRootChild T (T.parent v) = signedRootChild T v := by
  have parentPos := Nat.pos_of_ne_zero
    (fun h => parentNonroot ((signedTreeDepth_zero_iff T (T.parent v)).mp h))
  have d := signedTreeDepth_parent_succ T nonroot
  unfold signedRootChild
  have h : signedTreeDepth T v - 1 = signedTreeDepth T (T.parent v) - 1 + 1 := by omega
  rw [h, Function.iterate_succ_apply]

abbrev SignedChild {n : ℕ} (T : RatioSignedRootedTree n) :=
  {j : Fin n // j ≠ T.root ∧ T.parent j = T.root}

abbrev SignedBranchVertex {n : ℕ} (T : RatioSignedRootedTree n) (j : SignedChild T) :=
  {v : Fin n // v ≠ T.root ∧ signedRootChild T v = j.val}

noncomputable def signedBranchRoot {n : ℕ} (T : RatioSignedRootedTree n) (j : SignedChild T) :
    SignedBranchVertex T j :=
  ⟨j.val, j.property.1, signedRootChild_eq_self_of_parent_eq_root T j.property.1 j.property.2⟩

theorem parent_stays_in_signed_branch {n : ℕ} (T : RatioSignedRootedTree n)
    (j : SignedChild T) (v : SignedBranchVertex T j) (nonroot : v.val ≠ j.val) :
    T.parent v.val ≠ T.root ∧ signedRootChild T (T.parent v.val) = j.val := by
  have nonroot' : T.parent v.val ≠ T.root := by
    intro h
    exact nonroot ((signedRootChild_eq_self_of_parent_eq_root T v.property.1 h).symm.trans v.property.2)
  exact ⟨nonroot', (signedRootChild_parent_eq T v.property.1 nonroot').trans v.property.2⟩

noncomputable def signedBranchParent {n : ℕ} (T : RatioSignedRootedTree n) (j : SignedChild T)
    (v : SignedBranchVertex T j) : SignedBranchVertex T j :=
  if hv : v.val = j.val then signedBranchRoot T j
  else ⟨T.parent v.val, parent_stays_in_signed_branch T j v hv⟩

theorem signedBranchParent_root {n : ℕ} (T : RatioSignedRootedTree n)
    (j : SignedChild T) :
    signedBranchParent T j (signedBranchRoot T j) = signedBranchRoot T j := by
  unfold signedBranchParent
  rw [dite_eq_left (show (signedBranchRoot T j).val = j.val from rfl)]

theorem signedBranch_reaches_root {n : ℕ} (T : RatioSignedRootedTree n) (j : SignedChild T)
    (v : SignedBranchVertex T j) :
    ∃ k : ℕ, ((signedBranchParent T j)^[k]) v = signedBranchRoot T j := by
  have descend (d : ℕ) : ∀ w : SignedBranchVertex T j, signedTreeDepth T w.val = d →
      ∃ k : ℕ, ((signedBranchParent T j)^[k]) w = signedBranchRoot T j := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w hd
      by_cases atRoot : w.val = j.val
      · exact ⟨0, Subtype.ext atRoot⟩
      · have shape : (signedBranchParent T j w).val = T.parent w.val := by
          simp [signedBranchParent, atRoot]
        have step := signedTreeDepth_parent_succ T w.property.1
        have le : signedTreeDepth T (signedBranchParent T j w).val < d := by
          rw [shape, ← hd]
          omega
        obtain ⟨k, hk⟩ := ih _ le (signedBranchParent T j w) rfl
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  exact descend _ v rfl

noncomputable def signedBranchCard {n : ℕ} (T : RatioSignedRootedTree n) (j : SignedChild T) : ℕ :=
  Nat.card (SignedBranchVertex T j)

noncomputable def signedBranchLabels {n : ℕ} (T : RatioSignedRootedTree n) (j : SignedChild T) :
    SignedBranchVertex T j ≃ Fin (signedBranchCard T j) := by
  classical
  let : Fintype (SignedBranchVertex T j) := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)

noncomputable def signedBranchTree {n : ℕ} (T : RatioSignedRootedTree n) (j : SignedChild T) :
    RatioSignedRootedTree (signedBranchCard T j) where
  root := signedBranchLabels T j (signedBranchRoot T j)
  parent := fun x => signedBranchLabels T j (signedBranchParent T j ((signedBranchLabels T j).symm x))
  parent_root := by simp [signedBranchParent_root]
  reaches_root := by
    intro x
    let e := signedBranchLabels T j
    obtain ⟨k, hk⟩ := signedBranch_reaches_root T j (e.symm x)
    have semiconj : Function.Semiconj e (signedBranchParent T j)
        (fun x => e (signedBranchParent T j (e.symm x))) := by intro u; simp
    refine ⟨k, ?_⟩
    simpa [e] using ((semiconj.iterate_right k) (e.symm x)).symm.trans (congrArg e hk)
  sign := fun x =>
    if x = signedBranchLabels T j (signedBranchRoot T j) then false
    else T.sign ((signedBranchLabels T j).symm x).val
  sign_root := by simp

abbrev SignedTreeClass := Σ n : ℕ, Quot (RatioSignedRootedTree.Equivalent (n := n))

noncomputable def signedBranchClass {n : ℕ} (T : RatioSignedRootedTree n) (j : SignedChild T) :
    SignedTreeClass :=
  ⟨signedBranchCard T j, Quot.mk _ (signedBranchTree T j)⟩

noncomputable def signedBranchPartition {n : ℕ} (T : RatioSignedRootedTree n) :
    Option (Σ j : SignedChild T, SignedBranchVertex T j) ≃ Fin n := by
  classical
  let f : Option (Σ j : SignedChild T, SignedBranchVertex T j) → Fin n
    | none => T.root
    | some q => q.2.val
  apply Equiv.ofBijective f
  constructor
  · intro v w eq
    cases v with
    | none =>
      cases w with
      | none => rfl
      | some w =>
        exact (w.2.property.1 eq.symm).elim
    | some v =>
      cases w with
      | none =>
        exact (v.2.property.1 eq).elim
      | some w =>
        apply congrArg some
        have vertices : v.2.val = w.2.val := eq
        have kids : v.1 = w.1 := Subtype.ext
          (v.2.property.2.symm.trans ((congrArg (signedRootChild T) vertices).trans w.2.property.2))
        obtain ⟨j, v⟩ := v
        obtain ⟨k, w⟩ := w
        dsimp at kids vertices
        subst k
        exact congrArg (Sigma.mk j) (Subtype.ext vertices)
  · intro v
    by_cases root : v = T.root
    · exact ⟨none, root.symm⟩
    · let j : SignedChild T :=
        ⟨signedRootChild T v, signedRootChild_nonroot T root, signedRootChild_parent_eq_root T root⟩
      exact ⟨some ⟨j, ⟨v, root, rfl⟩⟩, rfl⟩

noncomputable def signedRootSignPart {n : ℕ} (T : RatioSignedRootedTree n) (b : Bool) :
    Multiset SignedTreeClass := by
  classical
  let : Fintype (SignedChild T) := Fintype.ofFinite _
  exact (Finset.univ.filter (fun j : SignedChild T => T.sign j.val = b)).val.map (signedBranchClass T)

theorem signedRootSignPart_mass {n : ℕ} (T : RatioSignedRootedTree n) :
    1 + childMass Sigma.fst (signedRootSignPart T false) +
      childMass Sigma.fst (signedRootSignPart T true) = n := by
  classical
  let : Fintype (SignedChild T) := Fintype.ofFinite _
  let : ∀ j : SignedChild T, Fintype (SignedBranchVertex T j) := fun _ => Fintype.ofFinite _
  have count := Fintype.card_congr (signedBranchPartition T)
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin] at count
  have identity (b : Bool) :
      childMass Sigma.fst (signedRootSignPart T b) =
        ∑ j : SignedChild T, if T.sign j.val = b then Fintype.card (SignedBranchVertex T j) else 0 := by
    classical
    change (((Finset.univ.filter (fun j : SignedChild T => T.sign j.val = b)).val.map
      (signedBranchClass T)).map Sigma.fst).sum = _
    rw [Multiset.map_map]
    change (∑ j ∈ Finset.univ.filter (fun j : SignedChild T => T.sign j.val = b), signedBranchCard T j) = _
    simp [signedBranchCard, Nat.card_eq_fintype_card, Finset.sum_filter]
  rw [identity false, identity true]
  have exhaustive : (∑ j : SignedChild T, if T.sign j.val = false then Fintype.card (SignedBranchVertex T j) else 0) +
      (∑ j : SignedChild T, if T.sign j.val = true then Fintype.card (SignedBranchVertex T j) else 0) =
        ∑ j : SignedChild T, Fintype.card (SignedBranchVertex T j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases T.sign j.val <;> simp
  omega
