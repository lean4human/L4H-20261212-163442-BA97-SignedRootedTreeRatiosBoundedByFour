import Target

theorem signed_tree_finite (n : ℕ) : Finite (RatioSignedRootedTree n) := by
  let data (t : RatioSignedRootedTree n) :
      Fin n × (Fin n → Fin n) × (Fin n → Bool) := (t.root, t.parent, t.sign)
  apply Finite.of_injective data
  rintro ⟨root, parent, hp, hr, sign, hsig⟩ ⟨root', parent', hp', hr', sign', hsig'⟩ he
  change (root, parent, sign) = (root', parent', sign') at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

private def star {n : ℕ} (root : Fin n) : RatioSignedRootedTree n where
  root := root
  parent := fun _ => root
  parent_root := rfl
  reaches_root := fun _ => ⟨1, rfl⟩
  sign := fun _ => false
  sign_root := rfl

theorem signed_count_positive {n : ℕ} (hn : 0 < n) : 0 < signedRootedTreeCount n := by
  let := signed_tree_finite n
  let : Nonempty (Quot (RatioSignedRootedTree.Equivalent (n := n))) :=
    ⟨Quot.mk _ (star ⟨0, hn⟩)⟩
  exact Nat.card_pos


theorem signed_equivalent_refl {n : ℕ} (T : RatioSignedRootedTree n) : T.Equivalent T := by
  refine ⟨Equiv.refl _, fun _ => false, rfl, fun _ => rfl, ?_⟩
  intro v _
  simp

theorem signed_equivalent_symm {n : ℕ} {T U : RatioSignedRootedTree n}
    (h : T.Equivalent U) : U.Equivalent T := by
  obtain ⟨e, f, root, parent, sign⟩ := h
  refine ⟨e.symm, fun u => f (e.symm u), ?_, ?_, ?_⟩
  · exact e.symm_apply_eq.mpr root.symm
  · intro v
    have eq := (parent (e.symm v)).symm
    rw [e.apply_symm_apply] at eq
    exact e.symm_apply_eq.mpr eq
  · intro v hv
    have v' : e.symm v ≠ T.root := fun eq => hv (e.symm_apply_eq.mp eq |>.trans root)
    have hsign := sign (e.symm v) v'
    rw [e.apply_symm_apply] at hsign
    have transported : e.symm (U.parent v) = T.parent (e.symm v) :=
      e.symm_apply_eq.mpr (by simpa using (parent (e.symm v)).symm)
    change T.sign (e.symm v) = (U.sign v ^^ f (e.symm (U.parent v)))
    rw [hsign, transported, Bool.xor_assoc]
    cases f (T.parent (e.symm v)) <;> simp

theorem signed_equivalent_trans {n : ℕ} {T U V : RatioSignedRootedTree n}
    (a : T.Equivalent U) (b : U.Equivalent V) : T.Equivalent V := by
  obtain ⟨e, f, root, parent, sign⟩ := a
  obtain ⟨e', f', root', parent', sign'⟩ := b
  refine ⟨e.trans e', fun u => f u ^^ f' (e u), ?_, ?_, ?_⟩
  · exact (congrArg e' root).trans root'
  · intro v
    exact (congrArg e' (parent v)).trans (parent' (e v))
  · intro v hv
    have hv' : e v ≠ U.root := fun he => hv (e.injective (he.trans root.symm))
    change V.sign (e' (e v)) = (T.sign v ^^ (f (T.parent v) ^^ f' (e (T.parent v))))
    rw [sign' _ hv', sign _ hv, ← parent v, Bool.xor_assoc]
