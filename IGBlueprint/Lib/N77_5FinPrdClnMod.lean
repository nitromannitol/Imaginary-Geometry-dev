import IGBlueprint.Lib.N77_5FinPrdClnReg
import IGBlueprint.Lib.N77_5FinPrdFgoCfg
import IGBlueprint.Lib.N77_5FinPrdFgoFil
import IGBlueprint.Lib.N77_3FinChart

/-!
# 77.5, clean ribbons: the ends of the second ribbon are given by the stubs

`Mdl`: the second path of the model comes to its ribbon at the last contact on the inner stub and leaves it at the first contact on the outer
stub. The stubs with the integer `j` fix these contacts (`ends_unique`): so all ribbon pairs over the same stubs have the same two ends.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_5FinPrd.Cln

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N77_5FinPrd.Fgo
open IGBlueprint.Lib.N29_5Fin (deck_add Below lineArc)
open IGBlueprint.Lib.N77_2Fin (Core core_of_ordered proper_deck deck_comp)
open IGBlueprint.Lib.N77_5FinFst.Len

local notation "𝕀" => unitInterval

/-- The two ends `c`, `e` of the second ribbon on the lifts of one pair. -/
structure Mdl (A D : Curve) (a b : Passage) (α β : ℝ) (c e : Sph) : Prop where
  core : Core a.pos b.pos
  S : Stb A D a α β
  inn : ∃ s₀ s₁ σ, Ct a b s₀ s₁ σ ∧ s₀ ≤ α ∧ s₁ ≤ α ∧ ex b σ = c ∧ ∀ p q τ, Ct a b p q τ → ex b τ ∈ A.trace → τ ≤ σ
  out : ∃ s₀ s₁ σ, Ct a b s₀ s₁ σ ∧ β ≤ s₀ ∧ β ≤ s₁ ∧ ex b σ = e ∧ ∀ p q τ, Ct a b p q τ → ex b τ ∈ D.trace → σ ≤ τ

variable {A D : Curve} {j : ℤ} {B C : Ribbon}

/-- **The model of a ribbon pair.** -/
theorem mdl_of (hd : Disjoint (innerFill A) (outerFill D)) (hr : ribbonPair B C A D j) :
    C.entry ∈ A.trace ∧ C.exit ∈ D.trace ∧ ∃ x : DirectedPair, keepsStubs A D j x ∧
      ∀ α β, Stb A D (heldLift x.1) α β → Mdl A D (heldLift x.1) (relativeLift (heldLift x.1) x.2) α β C.entry C.exit := by
  obtain ⟨hB, hC, -, hCf, hBC, hR, hBe, hBx, E, F, hE, hF, hEe, hFe, hk'⟩ := hr
  have hAD : Disjoint A.trace D.trace := hd.mono (trace_fill A) (trace_fill' D)
  have hCo := hC.1.1.1.2.1
  have hBA : Disjoint B.outer A.trace := hR.mono subset_union_left subset_union_left
  have hBD : Disjoint B.outer D.trace := hR.mono subset_union_left subset_union_right
  have hCA : Disjoint C.outer A.trace := hR.mono subset_union_right subset_union_left
  have hCD : Disjoint C.outer D.trace := hR.mono subset_union_right subset_union_right
  have ho' := hk'.2.2.2.2.2.2.2
  have hBm : B.model.openTrace ⊆ B.outer := hB.2.2.2.2.2.2.2.trans hB.2.1
  have hCm : C.model.openTrace ⊆ C.outer := hC.2.2.2.2.2.2.2.trans hC.2.1
  have m0 : C.model.start = C.entry := hC.2.2.2.2.2.1
  have m1 : C.model.finish = C.exit := hC.2.2.2.2.2.2.1
  have cl : ∀ {u : Sph}, u ∈ closure half → C.chart u ∈ closure C.outer := fun {u} hu => by
    rw [N77_3Fin.closure_eq hC.1.1]; exact mem_image_of_mem _ hu
  have c0 : C.model.start ∈ closure C.outer := by rw [m0, ← hC.1.2.1]; exact cl N17_2Chart.pt_zero_mem
  have c1 : C.model.finish ∈ closure C.outer := by rw [m1, ← hC.1.2.2]; exact cl N17_2Chart.pole_mem
  have i0 : C.model.start ∈ innerFill A := by rw [m0, ← hEe]; exact hE (N14_2Fin.finish_mem E)
  have i1 : C.model.finish ∈ outerFill D := by rw [m1, ← hFe]; exact hF (N14_2Fin.start_mem F)
  have o0 : Disjoint C.outer (fil A pole) := fil_off hCo.2.isPreconnected hCA c1 fun h => Set.disjoint_left.1 hd h i1
  have o1 : Disjoint C.outer (fil D (pt 0)) := fil_off hCo.2.isPreconnected hCD c0 fun h => Set.disjoint_left.1 hd i0 h
  have en : C.entry ∈ A.trace := m0 ▸ fil_bdry hCo.2.isPreconnected o0 c0 i0
  have ee : C.exit ∈ D.trace := m1 ▸ fil_bdry hCo.2.isPreconnected o1 c1 i1
  refine ⟨en, ee, _, hk', fun α β S' => ?_⟩
  have mB' := model_mid (by rw [hB.2.2.2.2.2.1, hBe]) (by rw [hB.2.2.2.2.2.2.1, hBx]) hB.2.2.2.2.1 ho'.1 S' hBm
  obtain ⟨σ₁, σ₂, t, tm⟩ := join_times (by rw [hEe, m0]) (by rw [m1, hFe]) hC.2.2.2.2.1 ho'.2.1
  have tA : A.trace ⊆ ((A.join B.model).join D).trace := by
    rw [trace_ex ho'.1, ← S'.trA]; exact image_mono (Icc_subset_Icc_right S'.mT.2.le)
  have tD : D.trace ⊆ ((A.join B.model).join D).trace := by
    rw [trace_ex ho'.1, ← S'.trD]; exact image_mono (Icc_subset_Icc_left S'.mU.1.le)
  have c₁ := inner_ends ho' S' tm hCo.2.isPreconnected hCm tA hAD (fun u hu => Set.disjoint_left.1 hBA (mB' u hu)) hE o0 c0 i0
  have c₂ := outer_ends ho' S' tm hCo.2.isPreconnected hCm tD hAD (fun u hu => Set.disjoint_left.1 hBD (mB' u hu)) hF o1 c1 i1
  obtain ⟨u₀, hu₀, e₀⟩ := c₁ 0 (.inl rfl)
  obtain ⟨u₁, hu₁, e₁⟩ := c₁ 1 (.inr rfl)
  obtain ⟨v₀, hv₀, f₀⟩ := c₂ 0 (.inl rfl)
  obtain ⟨v₁, hv₁, f₁⟩ := c₂ 1 (.inr rfl)
  rw [N77_5Tips.translate_zero] at e₀ f₀
  refine ⟨core_of_ordered ho', S', ⟨u₀, u₁, σ₁, ⟨⟨hu₀.1, hu₀.2.trans S'.mT.2.le⟩, ⟨hu₁.1, hu₁.2.trans S'.mT.2.le⟩, tm.h1, e₀.symm, e₁.symm⟩,
      hu₀.2, hu₁.2, tm.e₁.trans m0, fun p q τ h hA => ?_⟩,
    ⟨v₀, v₁, σ₂, ⟨⟨S'.mU.1.le.trans hv₀.1, hv₀.2⟩, ⟨S'.mU.1.le.trans hv₁.1, hv₁.2⟩, tm.h2, f₀.symm, f₁.symm⟩,
      hv₀.1, hv₁.1, tm.e₂.trans m1, fun p q τ h hD => ?_⟩⟩
  · by_contra! hn
    rcases lt_or_ge τ σ₂ with h1 | h1
    · obtain ⟨h2, h3⟩ := tm.tm τ ⟨hn, h1⟩
      exact Set.disjoint_left.1 hCA (hCm ⟨_, h2, h3.symm⟩) hA
    · exact Set.disjoint_left.1 hd (trace_fill A hA) (hF (tm.post τ ⟨h1, h.iτ.2⟩))
  · by_contra! hn
    rcases lt_or_ge σ₁ τ with h1 | h1
    · obtain ⟨h2, h3⟩ := tm.tm τ ⟨h1, hn⟩
      exact Set.disjoint_left.1 hCD (hCm ⟨_, h2, h3.symm⟩) hD
    · exact Set.disjoint_left.1 hd (hE (tm.pre τ ⟨h.iτ.1, h1⟩)) (trace_fill' D hD)

/-! ### Two models -/

section two

variable {a a' b b' : Passage} {n : ℤ} {p q p' q' : ℝ} {θ : ℝ → ℝ}

theorem same_ex (s : Same a (a'.translate n) p q p' q' θ) {y : ℝ} (hy : y ∈ Icc p q) : ex a y = ex a' (θ y) := by
  rw [← ex_shift a' n]; exact congrArg (fun z => expPacked (pt z)) (s.run y hy).symm

theorem same_maps (s : Same a (a'.translate n) p q p' q' θ) {y : ℝ} (hy : y ∈ Icc p q) : θ y ∈ Icc p' q' := by
  have := s.mono.monotoneOn.mapsTo_Icc hy
  rwa [s.lo, s.hi] at this

/-- A contact with both times on the common piece is a contact for the other line. -/
theorem same_contact (s : Same a (a'.translate n) p q p' q' θ) (hI : Icc p q ⊆ 𝕀) (hI' : Icc p' q' ⊆ 𝕀) {y z : ℝ} (hy : y ∈ Icc p q)
    (hz : z ∈ Icc p q) : lineArc a.pos y = lineArc (deck 1 ∘ a.pos) z ↔ lineArc a'.pos (θ y) = lineArc (deck 1 ∘ a'.pos) (θ z) := by
  have ty := hI' (same_maps s hy)
  have tz := hI' (same_maps s hz)
  have e1 : lineArc (deck n ∘ a'.pos) (θ y) = lineArc a.pos y := s.run y hy
  have e2 : lineArc (deck 1 ∘ deck n ∘ a'.pos) (θ z) = lineArc (deck 1 ∘ a.pos) z := lineArc_deck tz (hI hz) (s.run z hz) 1
  rw [← e1, ← e2, deck_comp]
  constructor
  · intro h
    have := lineArc_deck ty tz h (-n)
    rwa [deck_comp, deck_comp, neg_add_cancel, N29_5Fin.deck_zero_comp, show -n + (1 + n) = 1 by ring] at this
  · intro h
    have := lineArc_deck ty tz h n
    rwa [deck_comp, show n + 1 = 1 + n by ring] at this

theorem ct_of (H : Core a.pos b.pos) {y z : ℝ} (hy : y ∈ 𝕀) (hz : z ∈ 𝕀) (e : lineArc a.pos y = lineArc (deck 1 ∘ a.pos) z) :
    ∃ τ, Ct a b y z τ := by
  obtain ⟨σ, hσ, h⟩ := N29_5Fin.middle_contact H.lf H.lg (proper_deck H.lf 1) H.lo H.hi hy hz e
  exact ⟨σ, hy, hz, hσ, h.symm, e.symm.trans h.symm⟩

theorem le_of (H : Core a.pos b.pos) {s₀ s₁ σ u₀ u₁ τ : ℝ} (h : Ct a b s₀ s₁ σ) (h' : Ct a b u₀ u₁ τ) : u₀ ≤ s₀ ↔ τ ≤ σ := by
  rw [← not_lt, ← not_lt, h.lt0 H h']

end two

/-- **The stubs and the integer fix the two ends.** -/
theorem ends_unique (hd : Disjoint (innerFill A) (outerFill D)) {B' C' : Ribbon} (hr : ribbonPair B C A D j) (hr' : ribbonPair B' C' A D j) :
    C.entry = C'.entry ∧ C.exit = C'.exit := by
  obtain ⟨en, ee, x, hk, H⟩ := mdl_of hd hr
  obtain ⟨en', ee', x', hk', H'⟩ := mdl_of hd hr'
  obtain ⟨n, T, U, T', U', θ₁, θ₂, S, S', s₁, s₂⟩ := stubs_shift hd hk hk'
  have M := H T U S
  have M' := H' T' U' S'
  have I1 : Icc 0 T ⊆ 𝕀 := Icc_subset_Icc_right S.mT.2.le
  have I1' : Icc 0 T' ⊆ 𝕀 := Icc_subset_Icc_right S'.mT.2.le
  have I2 : Icc U 1 ⊆ 𝕀 := Icc_subset_Icc_left S.mU.1.le
  have I2' : Icc U' 1 ⊆ 𝕀 := Icc_subset_Icc_left S'.mU.1.le
  constructor
  · obtain ⟨p₀, p₁, σ, h, h0, h1, hc, hm⟩ := M.inn
    obtain ⟨p₀', p₁', σ', h', h0', h1', hc', hm'⟩ := M'.inn
    have i0 : p₀ ∈ Icc 0 T := ⟨h.i0.1, h0⟩
    have i1 : p₁ ∈ Icc 0 T := ⟨h.i1.1, h1⟩
    have surj : ∀ u' ∈ Icc 0 T', ∃ u ∈ Icc 0 T, θ₁ u = u' := fun u' hu' =>
      intermediate_value_Icc S.mT.1.le s₁.cont (by rw [s₁.lo, s₁.hi]; exact hu')
    obtain ⟨u₀, hu₀, rfl⟩ := surj p₀' ⟨h'.i0.1, h0'⟩
    obtain ⟨u₁, hu₁, rfl⟩ := surj p₁' ⟨h'.i1.1, h1'⟩
    obtain ⟨τ', k'⟩ := ct_of M'.core (I1' (same_maps s₁ i0)) (I1' (same_maps s₁ i1)) ((same_contact s₁ I1 I1' i0 i1).1 (h.e0.trans h.e1.symm))
    obtain ⟨τ, k⟩ := ct_of M.core (I1 hu₀) (I1 hu₁) ((same_contact s₁ I1 I1' hu₀ hu₁).2 (h'.e0.trans h'.e1.symm))
    have l1 := (le_of M'.core h' k').2 (hm' _ _ _ k' (by rw [← k'.x0, ← same_ex s₁ i0, h.x0, hc]; exact en))
    have l2 := (le_of M.core h k).2 (hm _ _ _ k (by rw [← k.x0, same_ex s₁ hu₀, h'.x0, hc']; exact en'))
    have e : p₀ = u₀ := le_antisymm (s₁.mono.le_iff_le i0 hu₀ |>.1 l1) l2
    rw [← hc, ← hc', ← h.x0, ← h'.x0, ← same_ex s₁ hu₀, e]
  · obtain ⟨p₀, p₁, σ, h, h0, h1, hc, hm⟩ := M.out
    obtain ⟨p₀', p₁', σ', h', h0', h1', hc', hm'⟩ := M'.out
    have i0 : p₀ ∈ Icc U 1 := ⟨h0, h.i0.2⟩
    have i1 : p₁ ∈ Icc U 1 := ⟨h1, h.i1.2⟩
    have surj : ∀ u' ∈ Icc U' 1, ∃ u ∈ Icc U 1, θ₂ u = u' := fun u' hu' =>
      intermediate_value_Icc S.mU.2.le s₂.cont (by rw [s₂.lo, s₂.hi]; exact hu')
    obtain ⟨u₀, hu₀, rfl⟩ := surj p₀' ⟨h0', h'.i0.2⟩
    obtain ⟨u₁, hu₁, rfl⟩ := surj p₁' ⟨h1', h'.i1.2⟩
    obtain ⟨τ', k'⟩ := ct_of M'.core (I2' (same_maps s₂ i0)) (I2' (same_maps s₂ i1)) ((same_contact s₂ I2 I2' i0 i1).1 (h.e0.trans h.e1.symm))
    obtain ⟨τ, k⟩ := ct_of M.core (I2 hu₀) (I2 hu₁) ((same_contact s₂ I2 I2' hu₀ hu₁).2 (h'.e0.trans h'.e1.symm))
    have l1 := (le_of M'.core k' h').2 (hm' _ _ _ k' (by rw [← k'.x0, ← same_ex s₂ i0, h.x0, hc]; exact ee))
    have l2 := (le_of M.core k h).2 (hm _ _ _ k (by rw [← k.x0, same_ex s₂ hu₀, h'.x0, hc']; exact ee'))
    have e : p₀ = u₀ := le_antisymm l2 (s₂.mono.le_iff_le hu₀ i0 |>.1 l1)
    rw [← hc, ← hc', ← h.x0, ← h'.x0, ← same_ex s₂ hu₀, e]

end IGBlueprint.Lib.N77_5FinPrd.Cln
