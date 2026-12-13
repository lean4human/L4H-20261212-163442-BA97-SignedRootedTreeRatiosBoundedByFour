import Mathlib

def childMass {Tree : Type*} (weight : Tree → ℕ) (children : Multiset Tree) : ℕ :=
  (children.map weight).sum

private theorem childMass_add {Tree : Type*} (weight : Tree → ℕ) (a b : Multiset Tree) :
    childMass weight (a + b) = childMass weight a + childMass weight b := by
  simp [childMass]

private theorem childMass_cons {Tree : Type*} (weight : Tree → ℕ)
    (t : Tree) (a : Multiset Tree) : childMass weight (t ::ₘ a) = weight t + childMass weight a := by
  simp [childMass]

private theorem weight_le_childMass {Tree : Type*} (weight : Tree → ℕ)
    {t : Tree} {children : Multiset Tree} (h : t ∈ children) :
    weight t ≤ childMass weight children := by
  classical
  rw [← Multiset.cons_erase h, childMass_cons]
  exact Nat.le_add_right _ _

structure SignedRootModel (Tree : Type*) where
  weight : Tree → ℕ
  weight_pos : ∀ t, 0 < weight t
  join : Multiset Tree → Multiset Tree → Tree
  join_weight : ∀ A B, weight (join A B) = 1 + childMass weight A + childMass weight B
  join_equiv : ∀ A B C D, join A B = join C D ↔
    (A = C ∧ B = D) ∨ (A = D ∧ B = C)
  join_surj : ∀ t, ∃ A B, join A B = t

private theorem least_component {Tree : Type*} (weight : Tree → ℕ)
    {F : Multiset Tree} (nonempty : F ≠ 0) :
    ∃ t ∈ F, ∀ u ∈ F, weight t ≤ weight u := by
  classical
  have h : F.toFinset.Nonempty := by
    by_contra! empty
    exact nonempty (by simpa using empty)
  obtain ⟨t, ht, least⟩ := Finset.exists_min_image F.toFinset weight h
  exact ⟨t, Multiset.mem_toFinset.mp ht, fun u hu => least u (Multiset.mem_toFinset.mpr hu)⟩

private theorem oriented_root_parts {Tree : Type*} (model : SignedRootModel Tree) (t : Tree) :
    ∃ P Q, model.join P Q = t ∧ childMass model.weight Q ≤ childMass model.weight P := by
  obtain ⟨A, B, split⟩ := model.join_surj t
  by_cases h : childMass model.weight B ≤ childMass model.weight A
  · exact ⟨A, B, split, h⟩
  · refine ⟨B, A, ?_, le_of_not_ge h⟩
    exact ((model.join_equiv B A A B).mpr (Or.inr ⟨rfl, rfl⟩)).trans split

private theorem decode_right_heavy_join {Tree : Type*} (model : SignedRootModel Tree)
    {P Q R P' Q' R' : Multiset Tree}
    (q : childMass model.weight Q ≤ childMass model.weight P)
    (q' : childMass model.weight Q' ≤ childMass model.weight P')
    (large : ∀ u ∈ R, childMass model.weight P < model.weight u)
    (large' : ∀ u ∈ R', childMass model.weight P' < model.weight u)
    (hR : R ≠ 0) (hR' : R' ≠ 0)
    (equal : model.join (Q + R) P = model.join (Q' + R') P') :
    P = P' ∧ Q = Q' ∧ R = R' := by
  classical
  have heavy {A B C : Multiset Tree} (hC : C ≠ 0)
      (large : ∀ u ∈ C, childMass model.weight A < model.weight u) :
      childMass model.weight A < childMass model.weight (B + C) := by
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hC
    exact (large u hu).trans_le (weight_le_childMass _ (Multiset.mem_add.mpr (Or.inr hu)))
  have h := (model.join_equiv _ _ _ _).mp equal
  rcases h with ⟨sameLarge, p⟩ | ⟨p₁, p₂⟩
  · subst P'
    let small := fun u => model.weight u ≤ childMass model.weight P
    have recover (A B : Multiset Tree) (w : childMass model.weight A ≤ childMass model.weight P)
        (b : ∀ u ∈ B, childMass model.weight P < model.weight u) :
        (A + B).filter small = A := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr, add_zero]
      · exact fun u hu => Nat.not_le_of_gt (b u hu)
      · exact fun u hu => (weight_le_childMass _ hu).trans w
    have recovered := congrArg (Multiset.filter small) sameLarge
    rw [recover Q R q large, recover Q' R' q' large'] at recovered
    exact ⟨rfl, recovered, add_left_cancel (recovered ▸ sameLarge)⟩
  · have a := heavy (B := Q) hR large
    have b := heavy (B := Q') hR' large'
    rw [p₁] at a
    rw [← p₂] at b
    exact (Nat.lt_asymm a b).elim

private theorem merge_forest_exists {Tree : Type*} (model : SignedRootModel Tree)
    {F : Multiset Tree} (plural : 2 ≤ F.card) :
    ∃ t P Q R, F = t ::ₘ R ∧ model.join P Q = t ∧
      childMass model.weight Q ≤ childMass model.weight P ∧ R ≠ 0 ∧
      ∀ u ∈ R, childMass model.weight P < model.weight u := by
  classical
  have nonempty : F ≠ 0 := by
    intro e
    simp [e] at plural
  obtain ⟨t, ht, least⟩ := least_component model.weight nonempty
  obtain ⟨P, Q, tEq, order⟩ := oriented_root_parts model t
  let R := F.erase t
  have decomposition : F = t ::ₘ R := (Multiset.cons_erase ht).symm
  have rPos : R ≠ 0 := by
    intro h
    have card := congrArg Multiset.card decomposition
    rw [h] at card
    simp at card
    omega
  have size := model.join_weight P Q
  rw [tEq] at size
  exact ⟨t, P, Q, R, decomposition, tEq, order, rPos, by
    intro u hu
    have h := least u (Multiset.mem_of_mem_erase hu)
    omega⟩

private structure ForestMerge {Tree : Type*} (model : SignedRootModel Tree) (F : Multiset Tree) where
  t : Tree
  P : Multiset Tree
  Q : Multiset Tree
  R : Multiset Tree
  decomposition : F = t ::ₘ R
  root_parts : model.join P Q = t
  order : childMass model.weight Q ≤ childMass model.weight P
  rest_nonempty : R ≠ 0
  rest_larger : ∀ u ∈ R, childMass model.weight P < model.weight u

private noncomputable def forestMerge {Tree : Type*} (model : SignedRootModel Tree)
    (F : Multiset Tree) (plural : 2 ≤ F.card) : ForestMerge model F := by
  apply Classical.choice
  obtain ⟨t, P, Q, R, hF, hPQ, order, rest, sizes⟩ := merge_forest_exists model plural
  exact ⟨⟨t, P, Q, R, hF, hPQ, order, rest, sizes⟩⟩

private noncomputable def mergeIntoTree {Tree : Type*} (model : SignedRootModel Tree)
    (F : Multiset Tree) (plural : 2 ≤ F.card) : Tree :=
  let w := forestMerge model F plural
  model.join (w.Q + w.R) w.P

private theorem mergeIntoTree_weight {Tree : Type*} (model : SignedRootModel Tree)
    (F : Multiset Tree) (plural : 2 ≤ F.card) :
    model.weight (mergeIntoTree model F plural) = childMass model.weight F := by
  let w := forestMerge model F plural
  change model.weight (model.join (w.Q + w.R) w.P) = _
  have size := model.join_weight w.P w.Q
  rw [w.root_parts] at size
  have hmass := congrArg (childMass model.weight) w.decomposition
  rw [childMass_cons, size] at hmass
  rw [model.join_weight, childMass_add]
  omega

private theorem mergeIntoTree_injective {Tree : Type*} (model : SignedRootModel Tree)
    {F F' : Multiset Tree} {plural : 2 ≤ F.card} {plural' : 2 ≤ F'.card}
    (equal : mergeIntoTree model F plural = mergeIntoTree model F' plural') : F = F' := by
  let w := forestMerge model F plural
  let w' := forestMerge model F' plural'
  change model.join (w.Q + w.R) w.P = model.join (w'.Q + w'.R) w'.P at equal
  obtain ⟨p, q, r⟩ := decode_right_heavy_join model w.order w'.order
    w.rest_larger w'.rest_larger w.rest_nonempty w'.rest_nonempty equal
  rw [w.decomposition, w'.decomposition, ← w.root_parts, ← w'.root_parts, p, q, r]

noncomputable def signed_multicomponent_forest_embedding {Tree : Type*}
    (model : SignedRootModel Tree) (n : ℕ) :
    {F : Multiset Tree // childMass model.weight F = n ∧ 2 ≤ F.card} ↪
      {t : Tree // model.weight t = n} where
  toFun F := ⟨mergeIntoTree model F.val F.property.2,
    (mergeIntoTree_weight model _ _).trans F.property.1⟩
  inj' := by
    intro F F' eq
    apply Subtype.ext
    exact mergeIntoTree_injective model (congrArg Subtype.val eq)

private theorem singleton_forest {Tree : Type*} (model : SignedRootModel Tree) {n : ℕ}
    (positive : 0 < n) (F : {F : Multiset Tree // childMass model.weight F = n})
    (small : ¬2 ≤ F.val.card) :
    ∃ t, F.val = {t} ∧ model.weight t = n := by
  have nonzero : F.val.card ≠ 0 := by
    intro h
    have empty := Multiset.card_eq_zero.mp h
    have mass := F.property
    rw [empty] at mass
    simp [childMass] at mass
    omega
  have one : F.val.card = 1 := by omega
  obtain ⟨t, eq⟩ := Multiset.card_eq_one.mp one
  exact ⟨t, eq, by simpa [eq, childMass] using F.property⟩

noncomputable def signed_forest_embedding {Tree : Type*} (model : SignedRootModel Tree)
    {n : ℕ} (positive : 0 < n) :
    {F : Multiset Tree // childMass model.weight F = n} ↪
      Bool × {t : Tree // model.weight t = n} := by
  classical
  let connected := signed_multicomponent_forest_embedding model n
  let single (F : {F : Multiset Tree // childMass model.weight F = n}) (small : ¬2 ≤ F.val.card) :=
    singleton_forest model positive F small
  let embed (F : {F : Multiset Tree // childMass model.weight F = n}) :
      Bool × {t : Tree // model.weight t = n} :=
    if h : 2 ≤ F.val.card then (true, connected ⟨F.val, F.property, h⟩)
    else (false, ⟨Classical.choose (single F h), (Classical.choose_spec (single F h)).2⟩)
  refine ⟨embed, ?_⟩
  intro F G eq
  by_cases hF : 2 ≤ F.val.card <;> by_cases hG : 2 ≤ G.val.card
  · have ht : connected ⟨F.val, F.property, hF⟩ = connected ⟨G.val, G.property, hG⟩ := by
      simpa only [embed, dite_eq_left hF, dite_eq_left hG] using congrArg Prod.snd eq
    have he := connected.injective ht
    have vals : F.val = G.val := congrArg (fun p : {p : Multiset Tree //
      childMass model.weight p = n ∧ 2 ≤ p.card} => p.val) he
    exact Subtype.ext vals
  · have hb : true = false := by
      simpa only [embed, dite_eq_left hF, dite_eq_right hG] using congrArg Prod.fst eq
    contradiction
  · have hb : false = true := by
      simpa only [embed, dite_eq_right hF, dite_eq_left hG] using congrArg Prod.fst eq
    contradiction
  · have ht : Classical.choose (single F hF) = Classical.choose (single G hG) := by
      simpa only [embed, dite_eq_right hF, dite_eq_right hG] using congrArg (fun p => p.2.val) eq
    apply Subtype.ext
    exact ((Classical.choose_spec (single F hF)).1.trans (congrArg (fun t : Tree => ({t} : Multiset Tree)) ht)).trans
      (Classical.choose_spec (single G hG)).1.symm

private theorem childMass_positive {Tree : Type*} (model : SignedRootModel Tree)
    {A : Multiset Tree} (notEmpty : A ≠ 0) : 0 < childMass model.weight A := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero notEmpty
  exact (model.weight_pos a).trans_le (weight_le_childMass _ ha)

private theorem weight_eq_childMass_implies_singleton {Tree : Type*} (model : SignedRootModel Tree)
    {t : Tree} {A : Multiset Tree} (mem : t ∈ A)
    (mass : childMass model.weight A = model.weight t) :
    A = {t} := by
  classical
  have decomposition := Multiset.cons_erase mem
  have count := congrArg (childMass model.weight) decomposition
  rw [childMass_cons, mass] at count
  have empty : A.erase t = 0 := by
    by_contra h
    have hpos := childMass_positive model h
    omega
  simpa [empty] using decomposition.symm

private structure OrderedRootParts {Tree : Type*} (model : SignedRootModel Tree) (t : Tree) where
  P : Multiset Tree
  Q : Multiset Tree
  combined : model.join P Q = t
  order : childMass model.weight Q ≤ childMass model.weight P
  components : childMass model.weight Q = childMass model.weight P → P.card ≤ Q.card

private noncomputable def orderedRootParts {Tree : Type*} (model : SignedRootModel Tree)
    (t : Tree) : OrderedRootParts model t := by
  apply Classical.choice
  obtain ⟨P, Q, eq, order⟩ := oriented_root_parts model t
  by_cases tie : childMass model.weight Q = childMass model.weight P
  · by_cases cards : P.card ≤ Q.card
    · exact ⟨⟨P, Q, eq, order, fun _ => cards⟩⟩
    · have swap := (model.join_equiv Q P P Q).mpr (Or.inr ⟨rfl, rfl⟩)
      exact ⟨⟨Q, P, swap.trans eq, tie.symm.le, fun _ => le_of_not_ge cards⟩⟩
  · exact ⟨⟨P, Q, eq, order, fun h => (tie h).elim⟩⟩

private theorem decode_singleton_join {Tree : Type*} (model : SignedRootModel Tree)
    {u v : Tree} {Q S : Multiset Tree}
    (massQ : childMass model.weight Q ≤ model.weight u)
    (massS : childMass model.weight S ≤ model.weight v)
    (equal : u ::ₘ Q = v ::ₘ S) :
    model.join {u} Q = model.join {v} S := by
  classical
  by_cases same : u = v
  · subst v
    have tails : Q = S := (Multiset.cons_inj_right u).mp equal
    rw [tails]
  · have memQ : v ∈ Q := by
      have mem : v ∈ u ::ₘ Q := equal.symm ▸ Multiset.mem_cons_self v S
      exact (Multiset.mem_cons.mp mem).resolve_left (Ne.symm same)
    have memS : u ∈ S := by
      have mem : u ∈ v ::ₘ S := equal ▸ Multiset.mem_cons_self u Q
      exact (Multiset.mem_cons.mp mem).resolve_left same
    have vWeight := weight_le_childMass model.weight memQ
    have uWeight := weight_le_childMass model.weight memS
    have q := weight_eq_childMass_implies_singleton model memQ (by omega)
    have r := weight_eq_childMass_implies_singleton model memS (by omega)
    exact (model.join_equiv _ _ _ _).mpr (Or.inr ⟨r.symm, q⟩)

private theorem decode_plural_join {Tree : Type*} (model : SignedRootModel Tree)
    {P Q P' Q' : Multiset Tree} (hP : 2 ≤ P.card) (hP' : 2 ≤ P'.card)
    (order : childMass model.weight Q ≤ childMass model.weight P)
    (order' : childMass model.weight Q' ≤ childMass model.weight P')
    (ties : childMass model.weight Q = childMass model.weight P → P.card ≤ Q.card)
    (ties' : childMass model.weight Q' = childMass model.weight P' → P'.card ≤ Q'.card)
    (eq : mergeIntoTree model P hP ::ₘ Q = mergeIntoTree model P' hP' ::ₘ Q') :
    model.join P Q = model.join P' Q' := by
  classical
  have dominates {P Q : Multiset Tree} (many : 2 ≤ P.card)
      (size : childMass model.weight Q ≤ childMass model.weight P)
      (ties : childMass model.weight Q = childMass model.weight P → P.card ≤ Q.card) :
      ∀ u ∈ Q, model.weight u < childMass model.weight P := by
    intro u hu
    have h := weight_le_childMass model.weight hu
    by_contra! reverse
    have full : Q = {u} := weight_eq_childMass_implies_singleton model hu (by omega)
    have hcard := ties (by omega)
    rw [full, Multiset.card_singleton] at hcard
    omega
  let a := mergeIntoTree model P hP
  let b := mergeIntoTree model P' hP'
  have ab : a = b := by
    by_contra different
    change a ::ₘ Q = b ::ₘ Q' at eq
    have aMem : a ∈ Q' := by
      have mem : a ∈ b ::ₘ Q' := eq ▸ Multiset.mem_cons_self a Q
      exact (Multiset.mem_cons.mp mem).resolve_left different
    have bMem : b ∈ Q := by
      have mem : b ∈ a ::ₘ Q := eq.symm ▸ Multiset.mem_cons_self b Q'
      exact (Multiset.mem_cons.mp mem).resolve_left (Ne.symm different)
    have l := dominates hP order ties b bMem
    have r := dominates hP' order' ties' a aMem
    rw [← mergeIntoTree_weight model P hP] at l
    rw [← mergeIntoTree_weight model P' hP'] at r
    exact Nat.lt_asymm l r
  have sameP := mergeIntoTree_injective model (show mergeIntoTree model P hP = _ from ab)
  change a ::ₘ Q = b ::ₘ Q' at eq
  rw [ab] at eq
  have tails := (Multiset.cons_inj_right b).mp eq
  rw [sameP, tails]

private theorem nonempty_root_part {Tree : Type*} (model : SignedRootModel Tree)
    {t : Tree} {n : ℕ} (w : OrderedRootParts model t) (h : model.weight t = n + 1)
    (positive : 0 < n) : w.P ≠ 0 := by
  intro empty
  have mass := model.join_weight w.P w.Q
  rw [w.combined, h, empty] at mass
  have order := w.order
  rw [empty] at order
  simp [childMass] at *
  omega

noncomputable def signed_tree_forest_embedding {Tree : Type*} (model : SignedRootModel Tree)
    {n : ℕ} (positive : 0 < n) :
    {t : Tree // model.weight t = n + 1} ↪
      Bool × {F : Multiset Tree // childMass model.weight F = n} := by
  classical
  let encode (T : {t : Tree // model.weight t = n + 1}) :
      Bool × {F : Multiset Tree // childMass model.weight F = n} :=
    let w := orderedRootParts model T.val
    have size : childMass model.weight w.P + childMass model.weight w.Q = n := by
      have h := model.join_weight w.P w.Q
      rw [w.combined, T.property] at h
      omega
    if plural : 2 ≤ w.P.card then
      (true, ⟨mergeIntoTree model w.P plural ::ₘ w.Q, by
        rw [childMass_cons, mergeIntoTree_weight]
        exact size⟩)
    else
      (false, ⟨w.P + w.Q, (childMass_add _ _ _).trans size⟩)
  refine ⟨encode, ?_⟩
  intro T U equal
  let w := orderedRootParts model T.val
  let w' := orderedRootParts model U.val
  by_cases plural : 2 ≤ (orderedRootParts model T.val).P.card <;>
    by_cases plural' : 2 ≤ (orderedRootParts model U.val).P.card
  · have eq : mergeIntoTree model w.P plural ::ₘ w.Q =
        mergeIntoTree model w'.P plural' ::ₘ w'.Q := by
      simpa only [encode, dite_eq_left plural, dite_eq_left plural'] using
        congrArg (fun p => p.2.val) equal
    apply Subtype.ext
    exact w.combined.symm.trans ((decode_plural_join model plural plural' w.order w'.order
      w.components w'.components eq).trans w'.combined)
  · have unequal : true = false := by
      simpa only [encode, dite_eq_left plural, dite_eq_right plural'] using
        congrArg Prod.fst equal
    contradiction
  · have unequal : false = true := by
      simpa only [encode, dite_eq_right plural, dite_eq_left plural'] using
        congrArg Prod.fst equal
    contradiction
  · have eq : w.P + w.Q = w'.P + w'.Q := by
      simpa only [encode, dite_eq_right plural, dite_eq_right plural'] using
        congrArg (fun p => p.2.val) equal
    have one {t : Tree} (h : model.weight t = n + 1) (r : OrderedRootParts model t)
        (small : ¬2 ≤ r.P.card) : r.P.card = 1 := by
      have ne := nonempty_root_part model r h positive
      have lo : r.P.card ≠ 0 := fun eq => ne (Multiset.card_eq_zero.mp eq)
      omega
    obtain ⟨u, hu⟩ := Multiset.card_eq_one.mp (one T.property w plural)
    obtain ⟨v, hv⟩ := Multiset.card_eq_one.mp (one U.property w' plural')
    have huMass : childMass model.weight w.Q ≤ model.weight u := by
      simpa [hu, childMass] using w.order
    have hvMass : childMass model.weight w'.Q ≤ model.weight v := by
      simpa [hv, childMass] using w'.order
    have inputEq : u ::ₘ w.Q = v ::ₘ w'.Q := by
      simpa only [hu, hv, Multiset.singleton_add] using eq
    apply Subtype.ext
    have proof := decode_singleton_join model huMass hvMass inputEq
    rw [← hu, ← hv] at proof
    exact w.combined.symm.trans (proof.trans w'.combined)

theorem signed_model_ratio_bound {Tree : Type*} (model : SignedRootModel Tree)
    {n : ℕ} (positive : 0 < n) [Finite {t : Tree // model.weight t = n}] :
    Nat.card {t : Tree // model.weight t = n + 1} ≤
      4 * Nat.card {t : Tree // model.weight t = n} := by
  let e := (signed_tree_forest_embedding model positive).trans
    ((Function.Embedding.refl Bool).prodMap (signed_forest_embedding model positive))
  have h := Nat.card_le_card_of_injective e e.injective
  have two : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  simpa only [Nat.card_prod, two, ← Nat.mul_assoc, Nat.reduceMul] using h
