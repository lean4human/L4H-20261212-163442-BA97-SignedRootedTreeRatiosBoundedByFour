import SignedRatio.RootGraft

/-!
Kim and Park, *The Number of Signed Rooted Trees*, arXiv:2612.15972v1,
Theorem 1.2 and Section 3. The injections from that proof are implemented
in StructuralBounds. The root decomposition here uses the exact
relabeling and parent-flip equivalence from the target.
-/

private theorem signed_class_size_pos (t : SignedTreeClass) : 0 < t.1 := by
  obtain ⟨n, t⟩ := t
  refine Quot.inductionOn t ?_
  intro T
  exact Nat.zero_lt_of_lt T.root.isLt

private theorem join_mass (A B : Multiset SignedTreeClass) :
    (joinSignedClasses A B).1 = 1 + childMass Sigma.fst A + childMass Sigma.fst B := by
  obtain ⟨n, T, eq, ha, hb⟩ := joinSignedClasses_parts A B
  have mass := signedRootSignPart_mass T
  rw [ha, hb] at mass
  exact (congrArg Sigma.fst eq).trans mass.symm

private theorem join_eq (A B C D : Multiset SignedTreeClass) :
    joinSignedClasses A B = joinSignedClasses C D ↔
      (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  obtain ⟨n, T, l, ht₀, ht₁⟩ := joinSignedClasses_parts A B
  obtain ⟨m, U, r, hu₀, hu₁⟩ := joinSignedClasses_parts C D
  rw [l, r]
  constructor
  · intro eq
    have size := congrArg Sigma.fst eq
    change n = m at size
    subst m
    obtain ⟨e, f, root, parent, sign⟩ := signed_class_eq_iff.mp eq
    have eq₀ := signedRootSignPart_relabel e f root parent sign false
    have eq₁ := signedRootSignPart_relabel e f root parent sign true
    rw [ht₀] at eq₀
    rw [ht₁] at eq₁
    cases flip : f T.root
    · exact Or.inl ⟨by simpa [flip, hu₀] using eq₀, by simpa [flip, hu₁] using eq₁⟩
    · exact Or.inr ⟨by simpa [flip, hu₁] using eq₀, by simpa [flip, hu₀] using eq₁⟩
  · rintro (⟨h₀, h₁⟩ | ⟨h₀, h₁⟩)
    · apply signed_class_eq_of_root_parts false
      intro b
      cases b
      · simpa [ht₀, hu₀] using h₀
      · simpa [ht₁, hu₁] using h₁
    · apply signed_class_eq_of_root_parts true
      intro b
      cases b
      · simpa [ht₀, hu₁] using h₀
      · simpa [ht₁, hu₀] using h₁

private theorem join_surjective (t : SignedTreeClass) :
    ∃ A B, joinSignedClasses A B = t := by
  obtain ⟨n, t⟩ := t
  refine Quot.inductionOn t ?_
  intro T
  let A := signedRootSignPart T false
  let B := signedRootSignPart T true
  obtain ⟨m, U, eq, h₀, h₁⟩ := joinSignedClasses_parts A B
  refine ⟨A, B, eq.trans (signed_class_eq_of_root_parts false ?_)⟩
  intro b
  cases b
  · simpa [A] using h₀
  · simpa [B] using h₁

private noncomputable def signedRootedTreeModel : SignedRootModel SignedTreeClass where
  weight := Sigma.fst
  weight_pos := signed_class_size_pos
  join := joinSignedClasses
  join_weight := join_mass
  join_equiv := join_eq
  join_surj := join_surjective

private noncomputable def quotient_equiv_grade (n : ℕ) :
    Quot (RatioSignedRootedTree.Equivalent (n := n)) ≃ {t : SignedTreeClass // t.1 = n} :=
  Equiv.ofBijective (fun t => ⟨⟨n, t⟩, rfl⟩) (by
    constructor
    · intro t u eq
      have h : (⟨n, t⟩ : SignedTreeClass) = ⟨n, u⟩ := congrArg Subtype.val eq
      exact (Sigma.mk.inj_iff.mp h).2.eq
    · rintro ⟨⟨m, u⟩, h⟩
      change m = n at h
      subst m
      exact ⟨u, rfl⟩)

private theorem grade_finite (n : ℕ) : Finite {t : SignedTreeClass // t.1 = n} := by
  let : Finite (RatioSignedRootedTree n) := signed_tree_finite n
  exact Finite.of_equiv _ (quotient_equiv_grade n)

private theorem count_le_four_mul {n : ℕ} (hn : 0 < n) :
    signedRootedTreeCount (n + 1) ≤ 4 * signedRootedTreeCount n := by
  let : Finite {t : SignedTreeClass // signedRootedTreeModel.weight t = n} := grade_finite n
  have bound := signed_model_ratio_bound signedRootedTreeModel hn
  rw [show Nat.card {t : SignedTreeClass // signedRootedTreeModel.weight t = n + 1} =
    signedRootedTreeCount (n + 1) from (Nat.card_congr (quotient_equiv_grade (n + 1))).symm,
    show Nat.card {t : SignedTreeClass // signedRootedTreeModel.weight t = n} =
      signedRootedTreeCount n from (Nat.card_congr (quotient_equiv_grade n)).symm] at bound
  exact bound

theorem signed_rooted_tree_ratios_bounded_by_four :
    ∀ n : ℕ, 2 ≤ n → 0 < signedRootedTreeCount (n - 1) ∧
      (signedRootedTreeCount n : ℚ) / (signedRootedTreeCount (n - 1) : ℚ) ≤ 4 := by
  intro n hn
  have hp : 0 < n - 1 := by omega
  refine ⟨signed_count_positive hp, ?_⟩
  have size : n - 1 + 1 = n := by omega
  have bound := count_le_four_mul hp
  rw [size] at bound
  have positive : (0 : ℚ) < (signedRootedTreeCount (n - 1) : ℚ) := by
    exact_mod_cast signed_count_positive hp
  exact (div_le_iff₀ positive).mpr (by exact_mod_cast bound)
