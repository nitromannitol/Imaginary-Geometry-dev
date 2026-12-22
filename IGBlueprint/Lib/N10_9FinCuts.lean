import IGBlueprint.Lib.N10_9FinMany

/-!
# Node 10.9: returns at many crosscuts

`HasCut Φ β ℓ`: a crosscut at the level `ℓ` with one ray that is high after it and one that is low before it.
`Back`: a return through the crosscut, in one of the two directions. `back_bound`: returns at all prescribed
crosscuts are unlikely, as in node 10.8.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin

local notation "I" => unitInterval

/-- A crosscut at the level `ℓ` with controlled rays. -/
structure CutAt (Φ : SphereMap) (β ℓ : ℝ) (γ : ℝ → Sph) (a : Side → ℝ) : Prop where
  wc : Wc γ a
  lev : ∀ p ∈ tr γ, Φ p ∈ atLevel ℓ
  zero : low ℓ (Φ (pt 0))
  pole : high ℓ (Φ pole)
  above : ∃ s : Side, ∀ y, a s ≤ y → high (ℓ - β - 1/4) (Φ (realPt (s.sign * y)))
  below : ∃ s : Side, ∀ y, 0 < y → y ≤ a s → low (ℓ + β + 1/4) (Φ (realPt (s.sign * y)))

/-- There is such a crosscut. -/
def HasCut (Φ : SphereMap) (β ℓ : ℝ) : Prop := ∃ γ a, CutAt Φ β ℓ γ a

variable {k l r : ℝ}

/-- **Free routes in both directions.** -/
theorem cut_routes (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {μ : Measure Curve} (hμ : Two k l r x y μ) {Φ : SphereMap} (hΦ : Zp Φ) {β ℓ : ℝ} (hβ : 0 ≤ β) {γ : ℝ → Sph}
    {a : Side → ℝ} (h : CutAt Φ β ℓ γ a) :
    (∀ᵐ c ∂μ, FreeRoute Φ (c.through (tr γ)) {z | high (ℓ - β - 1/2) z}) ∧
      ∀ᵐ c ∂μ.map changeEnds, FreeRoute (rv Φ) (c.through (tr (rc γ))) {z | high (-ℓ - β - 1/2) z} := by
  obtain ⟨s, hs⟩ := h.above
  obtain ⟨s', hs'⟩ := h.below
  refine ⟨route_law hk hl hr hx hy hμ hΦ h.wc (fun p hp => not_low_high (by linarith) (h.lev p hp).2)
    (high_mono (by linarith) h.pole) (s := s) fun y hy => high_mono (by linarith) (hs y hy), ?_⟩
  refine route_law hk hl hr hx hy hμ.rev (zp_rv hΦ) h.wc.rev (fun p hp => ?_) ?_ (s := s'.opp) fun y hy => ?_
  · rw [tr_rc] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [rv_exch, high_exch]
    exact not_high_low (by linarith) (h.lev q hq).1
  · rw [rv_pole, high_exch]; exact low_mono (by linarith) h.zero
  · rw [show s'.opp.opp = s' by cases s' <;> rfl] at hy
    have hy0 : 0 < y := (inv_pos.2 (h.wc.pos s')).trans_le hy
    have hne : s'.sign * y⁻¹ ≠ 0 := by
      have := hy0.ne'
      cases s' <;> simp [Side.sign, this]
    have e : realPt (s'.opp.sign * y) = exchange (realPt (s'.sign * y⁻¹)) := by
      rw [N9_4Fin.exch_real hne]
      congr 1
      cases s' <;> simp [Side.sign, Side.opp]
    rw [e, rv_exch, high_exch]
    exact low_mono (by linarith) (hs' _ (inv_pos.2 hy0) (inv_le_of_inv_le₀ (h.wc.pos s') hy))

/-- A return through the crosscut by at least `g`, in one of the two directions. -/
def Back (Φ : SphereMap) (γ : ℝ → Sph) (ℓ g : ℝ) (c : Curve) : Prop :=
  LateC Φ γ (ℓ - g) c ∨ LateC (rv Φ) (rc γ) (-ℓ - g) (changeEnds c)

/-- The count of late cuts of the reversed configuration. -/
theorem late_reflect' {Φ : SphereMap} {γ : ℕ → ℝ → Sph} {h : ℕ → ℝ} {b D : ℝ} {m : ℕ} {c : Curve} :
    ((Finset.range m).filter fun i => LateC (rv Φ) (rc (γ i)) (-h i - b - D + 1/2) c).card ≤
      N10_8Fin.late (rv Φ) (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) b D m c := late_reflect

/-- **Returns at all crosscuts.** -/
theorem back_bound (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (ε : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ G : ℝ, 0 < G ∧ ∀ {x y : ℝ}, Pos ε x y → ∀ {Φ : SphereMap}, Zp Φ → ∀ {β g : ℝ}, 0 ≤ β → β + G ≤ g →
      ∀ {m : ℕ} {γ : ℕ → ℝ → Sph} {a : ℕ → Side → ℝ} {h : ℕ → ℝ}, (∀ i < m, CutAt Φ β (h i) (γ i) (a i)) →
        (∀ i j, i < j → j < m → h i + g + 1/2 ≤ h j) →
        chordal k (.two l r x y) {c | ∀ i < m, Back Φ (γ i) (h i) g c} ≤ ENNReal.ofReal (p ^ m) := by
  obtain ⟨K, c₀, C, δ, hK, hc₀, hC, hδ, H⟩ := late_law hk hl hr
  obtain ⟨D₁, hD₁, hsp⟩ := exists_spacing (K := K) (C := C) hc₀ hδ hp
  refine ⟨D₁, by linarith, fun {x y} hpos {Φ} hΦ {β g} hβ hg {m γ a h} hcut hinc => ?_⟩
  have hx := hpos.nonneg.1
  have hy := hpos.nonneg.2
  set μ := chordal k (.two l r x y) with hμd
  have hμ : Two k l r x y μ := Or.inl rfl
  have hP := hμ.prob hk hl hr hx hy
  have hP' := hμ.rev.prob hk hl hr hx hy
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  set D := g - β + 1/2 with hD
  have hD2 : 2 ≤ D := by linarith
  obtain ⟨hθ1, hθ⟩ := hsp D (by linarith)
  have hCf : Cfg Φ m γ a h D := ⟨hΦ, fun i hi => (hcut i hi).wc, fun i hi => (hcut i hi).lev,
    fun i j hij hj => by have := hinc i j hij hj; linarith, fun i hi => (hcut i hi).pole, fun i hi => (hcut i hi).zero⟩
  set q : ℕ := (m + 1) / 2 with hq
  have hr1 := H hpos hμ hCf hβ hD2 (fun i hi => (cut_routes hk hl hr hx hy hμ hΦ hβ (hcut i hi)).1) q
  have hr2 := H hpos hμ.rev hCf.rev hβ hD2 (fun i hi =>
    (cut_routes hk hl hr hx hy hμ hΦ hβ (hcut (m - 1 - i) (by omega))).2) q
  have hcov : {c | ∀ i < m, Back Φ (γ i) (h i) g c} ⊆ {c | q ≤ N10_8Fin.late Φ γ h β D m c} ∪
      changeEnds ⁻¹' {c | q ≤ N10_8Fin.late (rv Φ) (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) β D m c} := by
    intro c hc
    have h2 : m ≤ N10_8Fin.late Φ γ h β D m c +
        ((Finset.range m).filter fun i => LateC (rv Φ) (rc (γ i)) (-h i - β - D + 1/2) (changeEnds c)).card := by
      calc m = (Finset.range m).card := (Finset.card_range m).symm
        _ ≤ (((Finset.range m).filter fun i => LateC Φ (γ i) (h i - β - D + 1/2) c) ∪
            ((Finset.range m).filter fun i =>
              LateC (rv Φ) (rc (γ i)) (-h i - β - D + 1/2) (changeEnds c))).card := by
            refine Finset.card_le_card fun i hi => ?_
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            have h1 := hc i (Finset.mem_range.1 hi)
            unfold Back at h1
            rw [show h i - β - D + 1/2 = h i - g by rw [hD]; ring, show -h i - β - D + 1/2 = -h i - g by rw [hD]; ring]
            exact h1.imp (fun h => ⟨hi, h⟩) fun h => ⟨hi, h⟩
        _ ≤ _ := Finset.card_union_le _ _
    have h3 := h2.trans (Nat.add_le_add_left late_reflect' _)
    by_cases h4 : q ≤ N10_8Fin.late Φ γ h β D m c
    · exact Or.inl h4
    · refine Or.inr ?_
      show q ≤ _
      omega
  have hmap : μ.real (changeEnds ⁻¹' {c | q ≤ N10_8Fin.late (rv Φ)
      (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) β D m c}) ≤
      (μ.map changeEnds).real {c | q ≤ N10_8Fin.late (rv Φ)
        (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) β D m c} :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_map_apply N17_2Rev.measurable_changeEnds.aemeasurable _)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {c | ∀ i < m, Back Φ (γ i) (h i) g c})]
  refine ENNReal.ofReal_le_ofReal ?_
  calc μ.real {c | ∀ i < m, Back Φ (γ i) (h i) g c}
      ≤ μ.real ({c | q ≤ N10_8Fin.late Φ γ h β D m c} ∪ changeEnds ⁻¹' {c | q ≤ N10_8Fin.late (rv Φ)
        (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) β D m c}) := measureReal_mono hcov
    _ ≤ C * (2 ^ m * (2 * (K * Real.exp (-c₀ * D))) ^ q) ^ δ +
        C * (2 ^ m * (2 * (K * Real.exp (-c₀ * D))) ^ q) ^ δ :=
        (measureReal_union_le _ _).trans (add_le_add hr1 (hmap.trans hr2))
    _ = 2 * (C * (2 ^ m * (2 * (K * Real.exp (-c₀ * D))) ^ q) ^ δ) := by ring
    _ ≤ p ^ m := final_arith hC hδ (by positivity) hθ1 hθ hm (by omega)

/-- **A return in the pattern sense is a return through the crosscut.** -/
theorem back_of_ret {Φ : SphereMap} {β ℓ g : ℝ} (hg : 0 < g) {γ : ℝ → Sph} {a : Side → ℝ} (h : CutAt Φ β ℓ γ a)
    {c : Curve} (hc : N4_5I.Good c) (ho : Occ (Φ ∘ c.rep) (Rt ℓ g)) : Back Φ γ ℓ g c := by
  obtain ⟨hs, h0, h1, htr, -⟩ := hc
  obtain ⟨s, u, t, hsu, hut, h2, h3⟩ := ho
  obtain ⟨t', ht', hm⟩ := h.wc.hits (N1_2.continuousOn_run c) h0 h1 fun t ht => htr ⟨t, ht, rfl⟩
  have hst : (s : ℝ) ≤ t := hsu.trans hut
  have h2' : high (ℓ + g) (Φ (c.run s)) := by rw [N17_2Chart.run_coe]; exact h2
  have h3' : low (ℓ - g) (Φ (c.run t)) := by rw [N17_2Chart.run_coe]; exact h3
  have hl := h.lev _ hm
  rcases le_or_gt t' s with h4 | h4
  · refine Or.inl ⟨t', ht', t, t.2, lt_of_le_of_ne (h4.trans hst) fun e => ?_, hm, h3'⟩
    rw [← e] at h3'
    exact hl.2 (low_mono (by linarith) h3')
  · refine Or.inr (late_of_early hs s.2 ht' h4 hm ?_)
    rw [rv_exch, low_exch]
    refine high_mono (by linarith) h2'

end IGBlueprint.Lib.N10_9Fin
