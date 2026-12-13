import SignedRatio.ChildMatching

private def treeSetoid (n : ℕ) : Setoid (RatioSignedRootedTree n) :=
  ⟨RatioSignedRootedTree.Equivalent,
    ⟨signed_equivalent_refl, signed_equivalent_symm, signed_equivalent_trans⟩⟩

theorem signed_class_eq_iff {n m : ℕ}
    {T : RatioSignedRootedTree n} {U : RatioSignedRootedTree m} :
    (⟨n, Quot.mk _ T⟩ : SignedTreeClass) = ⟨m, Quot.mk _ U⟩ ↔
      ∃ (e : Fin n ≃ Fin m) (flip : Fin n → Bool),
        e T.root = U.root ∧ Function.Semiconj e T.parent U.parent ∧
        ∀ v, v ≠ T.root → U.sign (e v) = (T.sign v ^^ flip (T.parent v)) := by
  constructor
  · intro eq
    have size := congrArg Sigma.fst eq
    change n = m at size
    subst m
    have h : Quot.mk RatioSignedRootedTree.Equivalent T = Quot.mk RatioSignedRootedTree.Equivalent U := by
      simpa only [Sigma.mk.inj_iff, true_and, heq_eq_eq] using eq
    exact Quotient.exact (s := treeSetoid n) h
  · rintro ⟨e, flip, root, parent, sign⟩
    have size : n = m := by simpa using Fintype.card_congr e
    subst m
    exact congrArg (Sigma.mk n) (Quot.sound ⟨e, flip, root, parent, sign⟩)

private theorem branch_morph_of_class {n m : ℕ}
    {T : RatioSignedRootedTree n} {U : RatioSignedRootedTree m}
    {j : SignedChild T} {k : SignedChild U} (eq : signedBranchClass T j = signedBranchClass U k) :
    ∃ (b : SignedBranchVertex T j ≃ SignedBranchVertex U k) (flip : SignedBranchVertex T j → Bool),
      b (signedBranchRoot T j) = signedBranchRoot U k ∧
      Function.Semiconj b (signedBranchParent T j) (signedBranchParent U k) ∧
      ∀ v, v.val ≠ j.val → U.sign (b v).val =
        (T.sign v.val ^^ flip (signedBranchParent T j v)) := by
  obtain ⟨e, f, root, parent, sign⟩ := signed_class_eq_iff.mp eq
  let l := signedBranchLabels T j
  let r := signedBranchLabels U k
  let b := (l.trans e).trans r.symm
  have root' : b (signedBranchRoot T j) = signedBranchRoot U k := by
    change r.symm (e (l (signedBranchRoot T j))) = signedBranchRoot U k
    rw [show e (l (signedBranchRoot T j)) = r (signedBranchRoot U k) from root, r.symm_apply_apply]
  refine ⟨b, f ∘ l, root', ?_, ?_⟩
  · intro v
    have h := parent (l v)
    change e (l (signedBranchParent T j (l.symm (l v)))) =
      r (signedBranchParent U k (r.symm (e (l v)))) at h
    rw [l.symm_apply_apply] at h
    exact (r.symm_apply_eq.mpr h)
  · intro v hv
    have hl : l v ≠ (signedBranchTree T j).root :=
      fun h => hv (congrArg Subtype.val (l.injective h))
    have hr : e (l v) ≠ (signedBranchTree U k).root := by
      rw [← root]
      exact fun h => hl (e.injective h)
    have h := sign (l v) hl
    change (if e (l v) = r (signedBranchRoot U k) then false else U.sign (r.symm (e (l v))).val) =
      ((if l v = l (signedBranchRoot T j) then false else T.sign (l.symm (l v)).val) ^^
        f (l (signedBranchParent T j (l.symm (l v))))) at h
    rw [ite_eq_right (show e (l v) ≠ r (signedBranchRoot U k) from hr),
      ite_eq_right (show l v ≠ l (signedBranchRoot T j) from hl), l.symm_apply_apply] at h
    exact h

theorem signed_class_eq_of_root_parts {n m : ℕ}
    {T : RatioSignedRootedTree n} {U : RatioSignedRootedTree m} (rootFlip : Bool)
    (same : ∀ sign, signedRootSignPart T sign = signedRootSignPart U (sign ^^ rootFlip)) :
    (⟨n, Quot.mk _ T⟩ : SignedTreeClass) = ⟨m, Quot.mk _ U⟩ := by
  obtain ⟨children, child_matches⟩ := exists_matching_signed_children_with_flip rootFlip same
  have branches (j : SignedChild T) := branch_morph_of_class (child_matches j).2.symm
  choose branch flip branch_root branch_parent branch_sign using branches
  let left := signedBranchPartition T
  let right := signedBranchPartition U
  let middle := Equiv.optionCongr (Equiv.sigmaCongr children branch)
  let e := (left.symm.trans middle).trans right
  let f : Fin n → Bool := fun v =>
    match left.symm v with
    | none => rootFlip
    | some w => flip w.1 w.2
  have e_root : e T.root = U.root := by
    change right (middle (left.symm (left none))) = right none
    rw [left.symm_apply_apply]
    rfl
  have f_root : f T.root = rootFlip := by
    change (match left.symm (left none) with | none => rootFlip | some w => flip w.1 w.2) = rootFlip
    rw [left.symm_apply_apply]
  have e_branch (j : SignedChild T) (v : SignedBranchVertex T j) :
      e v.val = (branch j v).val := by
    change right (middle (left.symm (left (some ⟨j, v⟩)))) = _
    rw [left.symm_apply_apply]
    rfl
  have f_branch (j : SignedChild T) (v : SignedBranchVertex T j) :
      f v.val = flip j v := by
    change (match left.symm (left (some ⟨j, v⟩)) with
      | none => rootFlip | some w => flip w.1 w.2) = flip j v
    rw [left.symm_apply_apply]
  have e_child (j : SignedChild T) : e j.val = (children j).val := by
    change e (signedBranchRoot T j).val = (children j).val
    rw [e_branch, branch_root]
    rfl
  have e_parent (j : SignedChild T) (v : SignedBranchVertex T j) (away : v.val ≠ j.val) :
      e (T.parent v.val) = U.parent (e v.val) := by
    have away' : (branch j v).val ≠ (children j).val := by
      intro h
      apply away
      have h' : branch j v = signedBranchRoot U (children j) := Subtype.ext h
      exact congrArg Subtype.val ((branch j).injective (h'.trans (branch_root j).symm))
    have pv : (signedBranchParent T j v).val = T.parent v.val := by simp [signedBranchParent, away]
    have pw : (signedBranchParent U (children j) (branch j v)).val = U.parent (branch j v).val := by
      simp [signedBranchParent, away']
    rw [← pv, e_branch, e_branch]
    exact (congrArg Subtype.val (branch_parent j v)).trans pw
  apply signed_class_eq_iff.mpr
  refine ⟨e, f, e_root, ?_, ?_⟩
  · intro v
    obtain ⟨w, rfl⟩ := left.surjective v
    cases w with
    | none =>
      change e (T.parent T.root) = U.parent (e T.root)
      rw [T.parent_root, e_root, U.parent_root]
    | some w =>
      obtain ⟨j, v⟩ := w
      change e (T.parent v.val) = U.parent (e v.val)
      by_cases hv : v.val = j.val
      · rw [hv, j.property.2, e_root, e_child, (children j).property.2]
      · exact e_parent j v hv
  · intro v hv
    obtain ⟨w, rfl⟩ := left.surjective v
    cases w with
    | none => exact (hv rfl).elim
    | some w =>
      obtain ⟨j, v⟩ := w
      change U.sign (e v.val) = (T.sign v.val ^^ f (T.parent v.val))
      by_cases hj : v.val = j.val
      · rw [hj, e_child, j.property.2, f_root]
        exact (child_matches j).1
      · have pv : (signedBranchParent T j v).val = T.parent v.val := by simp [signedBranchParent, hj]
        rw [e_branch, ← pv, f_branch]
        exact branch_sign j v hj
