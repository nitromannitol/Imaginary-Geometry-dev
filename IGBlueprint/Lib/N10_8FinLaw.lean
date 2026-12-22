import IGBlueprint.Lib.N10_8FinCmb
import IGBlueprint.Lib.N10_8FinRte
import IGBlueprint.Lib.N10_8FinTwo
import IGBlueprint.Lib.N10_8FinSym

/-!
# Node 10.8: the two laws

`Cfg`: a chart with increasing crosscuts, free of the way the crosscuts were given. `route_law`, `late_law`: the
free routes and the bound for the number of late cuts, for a two-force chord and for the chord read backwards.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin

variable {k l r x y : ℝ}

/-- A chart with crosscuts at increasing levels. -/
structure Cfg (Φ : SphereMap) (N : ℕ) (γ : ℕ → ℝ → Sph) (a : ℕ → Side → ℝ) (h : ℕ → ℝ) (D : ℝ) : Prop where
  zp : Zp Φ
  wc : ∀ i < N, Wc (γ i) (a i)
  lev : ∀ i < N, ∀ p ∈ tr (γ i), Φ p ∈ atLevel (h i)
  inc : ∀ i j, i < j → j < N → h i + D ≤ h j
  pole : ∀ i < N, high (h i) (Φ pole)
  zero : ∀ i < N, low (h i) (Φ (pt 0))

theorem rv_pole (Φ : SphereMap) : rv Φ pole = exchange (Φ (pt 0)) := by
  rw [← N7_1C.exchange_zero, rv_exch]

theorem rv_zero (Φ : SphereMap) : rv Φ (pt 0) = exchange (Φ pole) := by
  rw [← N7_1C.exchange_pole, rv_exch]

/-- The configuration read from the other end. -/
theorem Cfg.rev {Φ : SphereMap} {N : ℕ} {γ : ℕ → ℝ → Sph} {a : ℕ → Side → ℝ} {h : ℕ → ℝ} {D : ℝ}
    (H : Cfg Φ N γ a h D) : Cfg (rv Φ) N (fun i => rc (γ (N - 1 - i))) (fun i s => (a (N - 1 - i) s.opp)⁻¹)
      (fun i => -h (N - 1 - i)) D where
  zp := zp_rv H.zp
  wc := fun i hi => (H.wc (N - 1 - i) (by omega)).rev
  lev := fun i hi p hp => by
    rw [tr_rc] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    rw [rv_exch]
    exact atLevel_exch (H.lev _ (by omega) p hp)
  inc := fun i j hij hj => by
    have := H.inc (N - 1 - j) (N - 1 - i) (by omega) (by omega)
    linarith
  pole := fun i hi => by
    rw [rv_pole, high_exch, neg_neg]; exact H.zero _ (by omega)
  zero := fun i hi => by
    rw [rv_zero, low_exch, neg_neg]; exact H.pole _ (by omega)

/-- The chord of 10.8 or the same chord read backwards. -/
def Two (k l r x y : ℝ) (ν : Measure Curve) : Prop :=
  ν = chordal k (.two l r x y) ∨ ν = reverseLaw (chordal k (.two l r x y))

theorem Two.prob (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) {ν : Measure Curve}
    (h : Two k l r x y ν) : IsProbabilityMeasure ν := by
  have i1 : IsProbabilityMeasure (chordal k (.two l r x y)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (two_ok hl hr hx hy).legal.1
  rcases h with rfl | rfl
  · exact i1
  · exact (Measure.isProbabilityMeasure_map_iff N17_2Rev.measurable_changeEnds.aemeasurable).2 i1

theorem Two.rev {ν : Measure Curve} (h : Two k l r x y ν) : Two k l r x y (ν.map changeEnds) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · refine Or.inl ?_
    have me := N17_2Rev.measurable_changeEnds
    rw [reverseLaw, Measure.map_map me me]
    have : changeEnds ∘ changeEnds = id := funext N6_5Fin.changeEnds_invol
    rw [this, Measure.map_id]

/-- An almost sure property of all chords of the two words. -/
theorem Two.ae (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) {ν : Measure Curve}
    (h : Two k l r x y ν) {p : Curve → Prop} (hp : ∀ w, Ok l r w → ∀ᵐ c ∂chordal k w, p c) :
    ∀ᵐ c ∂ν, p c := by
  have h1 := two_ok hl hr hx hy
  rcases h with rfl | rfl
  · exact hp _ h1
  · exact (rev_ae hk hl hr h1 two_one).2 (hp _ (check_ok h1))

theorem Two.good (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) {ν : Measure Curve}
    (h : Two k l r x y ν) : ∀ᵐ c ∂ν, N4_5I.Good c :=
  h.ae hk hl hr hx hy fun w hw => N4_5I.C3a k w hk (N5_2.ready_of_legal hw.legal) hw.legal

/-- **Free routes at a crosscut with one high ray, for the two laws.** -/
theorem route_law (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) {ν : Measure Curve}
    (h : Two k l r x y ν) {Φ : SphereMap} (hΦ : Zp Φ) {γ : ℝ → Sph} {b : Side → ℝ} (hγ : Wc γ b) {ℓ : ℝ}
    (hlev : ∀ p ∈ tr γ, high ℓ (Φ p)) (hpole : high ℓ (Φ pole)) {s : Side}
    (hray : ∀ y, b s ≤ y → high ℓ (Φ (realPt (s.sign * y)))) :
    ∀ᵐ c ∂ν, FreeRoute Φ (c.through (tr γ)) {z | high ℓ z} :=
  h.ae hk hl hr hx hy fun _ hw => (ae_chordal' hk.1 hw.legal.1).2
    (route_ae hk (lo_gt hl hr) up_nonneg hw.legal hw.low hw.abs hΦ hγ hlev hpole hray)

/-- The number of late cuts of a curve. -/
def late (Φ : SphereMap) (γ : ℕ → ℝ → Sph) (h : ℕ → ℝ) (b D : ℝ) (N : ℕ) (c : Curve) : ℕ :=
  ((Finset.range N).filter fun i => LateC Φ (γ i) (h i - b - D + 1/2) c).card

theorem late_word (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {Φ : SphereMap} {N : ℕ} {γ : ℕ → ℝ → Sph} {a : ℕ → Side → ℝ}
      {h : ℕ → ℝ} {b D : ℝ}, Ok l r w → Cfg Φ N γ a h D → 0 ≤ b → 2 ≤ D →
      (∀ i < N, ∀ᵐ c ∂chordal k w, FreeRoute Φ (c.through (tr (γ i))) {z | high (h i - b - 1/2) z}) →
      ∀ q : ℕ, (chordal k w).real {c | q ≤ late Φ γ h b D N c} ≤
        2 ^ N * (2 * (K * Real.exp (-c * D))) ^ q := by
  obtain ⟨K, c, hK, hc, H⟩ := late_bound hk (lo_gt hl hr) (up_nonneg (l := l) (r := r))
  refine ⟨K, c, hK, hc, fun {w Φ N γ a h b D} hw hC hb hD hrt q => ?_⟩
  have h1 := H (b := b) hw.legal hw.low hw.abs hC.zp hC.wc hC.lev hC.inc hb hD
    (fun i hi => (ae_chordal' hk.1 hw.legal.1).1 (hrt i hi)) q
  have h2 : chordal k w {c | q ≤ late Φ γ h b D N c} ≤
      2 ^ N * (2 * ENNReal.ofReal (K * Real.exp (-c * D))) ^ q := by
    refine (chordal_le hk.1 hw.legal.1 _).trans ((measure_mono_ae ?_).trans h1)
    filter_upwards [ae_full hk hw.legal] with a ha haq
    refine le_trans (show q ≤ late Φ γ h b D N a.path from haq) (Finset.card_le_card fun i hi => ?_)
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    have hiN := Finset.mem_range.1 hi1
    refine Finset.mem_filter.2 ⟨hi1, stage_late ha (fun hn => ?_) hi2⟩
    exact high_not_low (hC.pole i hiN) (low_mono (by linarith) hn)
  have e : (2 : ℝ≥0∞) ^ N * (2 * ENNReal.ofReal (K * Real.exp (-c * D))) ^ q =
      ENNReal.ofReal (2 ^ N * (2 * (K * Real.exp (-c * D))) ^ q) := by
    have h3 : 0 ≤ K * Real.exp (-c * D) := by positivity
    set θ : ℝ := K * Real.exp (-c * D) with hθ
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ N by positivity), ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num),
      ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 * θ by positivity), ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
      show ENNReal.ofReal 2 = 2 by norm_num]
  rw [e] at h2
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

/-- **The number of late cuts for the two laws.** -/
theorem late_law (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∃ K c C δ : ℝ, 0 < K ∧ 0 < c ∧ 1 ≤ C ∧ 0 < δ ∧ ∀ {ε x y : ℝ}, Pos ε x y → ∀ {ν : Measure Curve},
      Two k l r x y ν → ∀ {Φ : SphereMap} {N : ℕ} {γ : ℕ → ℝ → Sph} {a : ℕ → Side → ℝ}
      {h : ℕ → ℝ} {b D : ℝ}, Cfg Φ N γ a h D → 0 ≤ b → 2 ≤ D →
      (∀ i < N, ∀ᵐ c ∂ν, FreeRoute Φ (c.through (tr (γ i))) {z | high (h i - b - 1/2) z}) →
      ∀ q : ℕ, ν.real {c | q ≤ late Φ γ h b D N c} ≤
        C * (2 ^ N * (2 * (K * Real.exp (-c * D))) ^ q) ^ δ := by
  obtain ⟨K, c, hK, hc, H⟩ := late_word hk hl hr
  obtain ⟨C, δ, hC, hδ, hδ1, hcost⟩ := rev_cost hk hl hr
  refine ⟨K, c, C, δ, hK, hc, hC, hδ, fun {ε x y} hxy {ν} hν {Φ N γ a h b D} hCf hb hD hrt q => ?_⟩
  have hok := two_ok hl hr hxy.nonneg.1 hxy.nonneg.2
  have hP := hν.prob hk hl hr hxy.nonneg.1 hxy.nonneg.2
  set β : ℝ := 2 ^ N * (2 * (K * Real.exp (-c * D))) ^ q with hβ
  have hβ0 : 0 < β := by positivity
  rcases hν with rfl | rfl
  · have h1 := H hok hCf hb hD hrt q
    rcases le_or_gt 1 β with h2 | h2
    · have h3 := Real.one_le_rpow h2 hδ.le
      have h4 : (chordal k (.two l r x y)).real {c | q ≤ late Φ γ h b D N c} ≤ 1 := measureReal_le_one
      nlinarith
    · have h3 := Real.rpow_le_rpow_of_exponent_ge hβ0 h2.le hδ1
      rw [Real.rpow_one] at h3
      have h4 : 0 < β ^ δ := Real.rpow_pos_of_pos hβ0 _
      nlinarith
  · refine hcost ε x y hxy _ β hβ0.le (H (check_ok hok) hCf hb hD (fun i hi => ?_) q)
    exact (rev_ae hk hl hr hok two_one).1 (hrt i hi)

end IGBlueprint.Lib.N10_8Fin
