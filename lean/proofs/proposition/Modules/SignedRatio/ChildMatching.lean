import SignedRatio.DecompositionInvariant

private theorem fiber_card_of_multiset_count {X Y : Type*} [Fintype X]
    (f : X → Y) [DecidableEq Y] (y : Y) :
    Fintype.card {x // f x = y} = ((Finset.univ : Finset X).val.map f).count y := by
  let s := (Finset.univ : Finset X).filter (fun x => f x = y)
  let e : {x // f x = y} ≃ ↥s := Equiv.subtypeEquivRight (fun x => by simp [s])
  rw [Fintype.card_congr e, Fintype.card_coe, Multiset.count_map]
  change ((Finset.univ : Finset X).val.filter (fun x => f x = y)).card = _
  congr 1
  apply Multiset.filter_congr
  intro x _
  exact eq_comm

theorem exists_equiv_of_equal_label_multisets {X X' Y : Type*} [Fintype X] [Fintype X']
    (f : X → Y) (g : X' → Y)
    (same : (Finset.univ : Finset X).val.map f = (Finset.univ : Finset X').val.map g) :
    ∃ e : X ≃ X', ∀ x, g (e x) = f x := by
  classical
  let e (y : Y) : {x // f x = y} ≃ {x' // g x' = y} := Fintype.equivOfCardEq (by
    rw [fiber_card_of_multiset_count f y, fiber_card_of_multiset_count g y, same])
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem child_labels_split {n : ℕ} (T : RatioSignedRootedTree n) :
    let _ : Fintype (SignedChild T) := Fintype.ofFinite _
    (Finset.univ : Finset (SignedChild T)).val.map (fun j => (T.sign j.val, signedBranchClass T j)) =
      (signedRootSignPart T false).map (fun t => (false, t)) +
      (signedRootSignPart T true).map (fun t => (true, t)) := by
  classical
  let : Fintype (SignedChild T) := Fintype.ofFinite _
  let U : Multiset (SignedChild T) := (Finset.univ : Finset (SignedChild T)).val
  let value := fun j : SignedChild T => (T.sign j.val, signedBranchClass T j)
  let A := U.filter (fun j => T.sign j.val = false)
  let B := U.filter (fun j => T.sign j.val = true)
  have cover : A + B = U := by
    unfold A B
    convert Multiset.filter_add_not (fun j : SignedChild T => T.sign j.val = false) U using 2
    apply Multiset.filter_congr
    intro j _
    cases T.sign j.val <;> simp
  have a : A.map value = A.map (fun j => (false, signedBranchClass T j)) := by
    refine Multiset.map_congr rfl ?_
    intro j hj
    exact Prod.ext (Multiset.mem_filter.mp hj).2 rfl
  have b : B.map value = B.map (fun j => (true, signedBranchClass T j)) := by
    refine Multiset.map_congr rfl ?_
    intro j hj
    exact Prod.ext (Multiset.mem_filter.mp hj).2 rfl
  change U.map value = _
  rw [← cover, Multiset.map_add, a, b]
  simp [signedRootSignPart, A, B, U, Multiset.map_map]

theorem exists_matching_signed_children {n m : ℕ}
    {T : RatioSignedRootedTree n} {U : RatioSignedRootedTree m}
    (same : ∀ b, signedRootSignPart T b = signedRootSignPart U b) :
    ∃ e : SignedChild T ≃ SignedChild U, ∀ j,
      U.sign (e j).val = T.sign j.val ∧ signedBranchClass U (e j) = signedBranchClass T j := by
  classical
  let : Fintype (SignedChild T) := Fintype.ofFinite _
  let : Fintype (SignedChild U) := Fintype.ofFinite _
  have ht := child_labels_split T
  have hu := child_labels_split U
  rw [same false, same true] at ht
  obtain ⟨e, matched⟩ := exists_equiv_of_equal_label_multisets _ _ (ht.trans hu.symm)
  exact ⟨e, fun j => ⟨congrArg Prod.fst (matched j), congrArg Prod.snd (matched j)⟩⟩

theorem exists_matching_signed_children_with_flip {n m : ℕ}
    {T : RatioSignedRootedTree n} {U : RatioSignedRootedTree m} (flip : Bool)
    (same : ∀ b, signedRootSignPart T b = signedRootSignPart U (b ^^ flip)) :
    ∃ e : SignedChild T ≃ SignedChild U, ∀ j,
      U.sign (e j).val = (T.sign j.val ^^ flip) ∧
        signedBranchClass U (e j) = signedBranchClass T j := by
  classical
  let : Fintype (SignedChild T) := Fintype.ofFinite _
  let : Fintype (SignedChild U) := Fintype.ofFinite _
  cases flip
  · have same' (b : Bool) : signedRootSignPart T b = signedRootSignPart U b := by
      simpa using same b
    simpa using exists_matching_signed_children (T := T) (U := U) same'
  · let toggle : Bool × SignedTreeClass → Bool × SignedTreeClass := fun x => (!x.1, x.2)
    have ht := congrArg (Multiset.map toggle) (child_labels_split T)
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, toggle, Bool.not_false,
      Bool.not_true] at ht
    have hfalse := same false
    have htrue := same true
    change signedRootSignPart T false = signedRootSignPart U true at hfalse
    change signedRootSignPart T true = signedRootSignPart U false at htrue
    rw [hfalse, htrue, add_comm] at ht
    obtain ⟨e, matched⟩ := exists_equiv_of_equal_label_multisets _ _ (ht.trans (child_labels_split U).symm)
    exact ⟨e, fun j => ⟨by simpa using congrArg Prod.fst (matched j),
      congrArg Prod.snd (matched j)⟩⟩
