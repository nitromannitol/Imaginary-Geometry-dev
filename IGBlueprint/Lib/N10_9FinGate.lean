import IGBlueprint.Lib.N10_9FinF
import IGBlueprint.Lib.N10_9FinMod
import IGBlueprint.Lib.N10_8FinLaw
import IGBlueprint.Lib.N10_7FinMod

/-!
# Node 10.9: a curve clear of a protected bank does not come close to its edge in the chart

`Bed`: the assumptions on a chart in a window around level `0`. `Ok`: the assumptions on a chord. `gate`: at a
time when the image is in the window, the chord is away from the edges whose bank is protected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint continuousOn_lg logPoint_mem logPoint_half
  continuous_logPoint isClosed_Sclosed)
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono high_not_low)

local notation "I" => unitInterval

/-- The two banks are apart in the window; each is in the class `P` or lies in the wall line there. -/
structure Bed (Φ : SphereMap) (P : Side → Prop) (d B : ℝ) : Prop where
  zp : Zp Φ
  sep : ∀ s : Side, ∀ y ∈ bankLog Φ s, ∀ y' ∈ bankLog Φ s.opp, |y.re| ≤ B → |y'.re| ≤ B → 2 * d ≤ ‖y - y'‖
  side : ∀ s, P s ∨ Flat Φ s B

/-- A chord that is clear of the banks in `P`, with no return between the levels `A` and `A + g`. -/
structure Ok (Φ : SphereMap) (P : Side → Prop) (d δ A g : ℝ) (c : Curve) : Prop where
  half : halfChord c
  nv : ∀ s, P s → ¬ CloseToBank Φ s 0 (A + g + 1) d δ c
  up : ∀ s t : I, s ≤ t → high (A + g) (Φ (c.rep s)) → high A (Φ (c.rep t))
  dn : ∀ s t : I, s ≤ t → low (-(A + g)) (Φ (c.rep t)) → low (-A) (Φ (c.rep s))

theorem rep_mem {c : Curve} (h : c.trace ⊆ closure IGBlueprint.half) (t : I) :
    c.rep t ∈ closure IGBlueprint.half := h ⟨t, t.2, N17_2Chart.run_coe c t⟩

theorem rep_zero {c : Curve} (h : halfChord c) : c.rep 0 = pt 0 := by
  rw [← h.1]; exact (N17_2Chart.run_coe c 0).symm

theorem rep_one {c : Curve} (h : halfChord c) : c.rep 1 = pole := by
  rw [← h.2.1]; exact (N17_2Chart.run_coe c 1).symm

theorem high_log {z : ℂ} {h : ℝ} : high h (logPoint z) ↔ h < z.re := by
  unfold high
  rw [level_logPoint]
  exact ⟨fun h' => h'.elim (fun e => absurd e logPoint_ne.2) fun e => e.2, fun h' => Or.inr ⟨logPoint_ne.1, h'⟩⟩

theorem low_log {z : ℂ} {h : ℝ} : low h (logPoint z) ↔ z.re < h := by
  unfold low
  rw [level_logPoint]
  exact ⟨fun h' => h'.elim (fun e => absurd e logPoint_ne.1) fun e => e.2, fun h' => Or.inr ⟨logPoint_ne.2, h'⟩⟩

/-- A point is beyond the window or in it. -/
theorem three {p : Sph} (hp : p ∈ closure half) (A : ℝ) :
    low (-A) p ∨ high A p ∨ ∃ z ∈ win0 A, p = logPoint z := by
  by_cases h0 : p = pt 0
  · exact Or.inl (Or.inl h0)
  by_cases h1 : p = pole
  · exact Or.inr (Or.inl (Or.inl h1))
  obtain ⟨h2, h3⟩ := lg_spec hp h0 h1
  rw [← h3]
  rcases lt_or_ge (lg p).re (-A) with h | h
  · exact Or.inl (low_log.2 h)
  rcases lt_or_ge A (lg p).re with h' | h'
  · exact Or.inr (Or.inl (high_log.2 h'))
  · exact Or.inr (Or.inr ⟨_, ⟨h2, abs_le.2 ⟨h, h'⟩⟩, rfl⟩)

/-- Low points and high points are apart in the round disk. -/
theorem round_apart {A : ℝ} (hA : 0 < A) : ∃ ω : ℝ, 0 < ω ∧ ∀ p ∈ closure half, ∀ q ∈ closure half,
    low (-A) p → high A q → ω < ‖toRound p - toRound q‖ := by
  set S := closure half ∩ {p | high (-A) p}ᶜ with hS
  set T := closure half ∩ {p | low A p}ᶜ with hT
  have hSc : IsCompact S := (isClosed_closure.inter (N14_1.isOpen_high _).isClosed_compl).isCompact
  have hTc : IsCompact T := (isClosed_closure.inter (N14_1.isOpen_low _).isClosed_compl).isCompact
  have hd : Disjoint (toRound '' S) (toRound '' T) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e' := injOn_toRound hq.1 hp.1 e
    subst e'
    rcases three hp.1 (A / 2) with h | h | ⟨z, hz, rfl⟩
    · exact hq.2 (low_mono (by linarith) h)
    · exact hp.2 (high_mono (by linarith) h)
    · have h1 : ¬ -A < z.re := fun h => hp.2 (high_log.2 h)
      linarith [(abs_le.1 hz.2).1]
  obtain ⟨ω, hω, H⟩ := hd.exists_thickenings (hSc.image_of_continuousOn (continuousOn_toRound.mono inter_subset_left))
    (hTc.image_of_continuousOn (continuousOn_toRound.mono inter_subset_left)).isClosed
  refine ⟨ω / 2, by positivity, fun p hp q hq h1 h2 => ?_⟩
  by_contra hn
  have m1 : toRound p ∈ toRound '' S := ⟨p, ⟨hp, fun h => high_not_low h h1⟩, rfl⟩
  have m2 : toRound q ∈ toRound '' T := ⟨q, ⟨hq, fun h => high_not_low h2 h⟩, rfl⟩
  refine disjoint_left.1 H (Metric.mem_thickening_iff.2 ⟨_, m1, ?_⟩) (self_subset_thickening hω _ m2)
  rw [dist_eq_norm, norm_sub_rev]; linarith [not_lt.1 hn]

/-- A path between the inside and the outside of a circle meets it. -/
theorem cross_circ {c : Curve} (hc : c.trace ⊆ closure half) {x r : ℝ} {a b : I}
    (h1 : c.rep a ∈ pt '' {z : ℂ | ‖z - x‖ < r}) (h2 : c.rep b ∉ pt '' {z : ℂ | ‖z - x‖ ≤ r}) :
    ∃ u ∈ uIcc a b, c.rep u ∈ circ x r := by
  by_contra hn
  push Not at hn
  set U := pt '' {z : ℂ | ‖z - x‖ < r} with hU
  set V := (pt '' {z : ℂ | ‖z - x‖ ≤ r})ᶜ with hV
  have hUo : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hVo : IsOpen V := by
    have e : {z : ℂ | ‖z - x‖ ≤ r} = closedBall (x : ℂ) r := by ext z; simp [dist_eq_norm]
    rw [hV, e]
    exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hS : IsPreconnected (c.rep '' uIcc a b) := isPreconnected_uIcc.image _ c.rep.continuous.continuousOn
  have hcov : c.rep '' uIcc a b ⊆ U ∪ V := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra h3
    rw [mem_union, not_or] at h3
    obtain ⟨z, hz, e⟩ := not_not.1 h3.2
    have h4 : ‖z - x‖ = r := le_antisymm hz (not_lt.1 fun h => h3.1 ⟨z, h, e⟩)
    refine hn u hu ?_
    rw [← e]
    refine mem_circ.2 ⟨?_, h4⟩
    have h5 := rep_mem hc u
    rw [← e] at h5
    exact N9_3Fin.im_nonneg_of_mem h5
  obtain ⟨p, -, ⟨z, hz, e⟩, h3⟩ := hS U V hUo hVo hcov ⟨_, ⟨a, left_mem_uIcc, rfl⟩, h1⟩
    ⟨_, ⟨b, right_mem_uIcc, rfl⟩, h2⟩
  exact h3 ⟨z, le_of_lt (show ‖z - x‖ < r from hz), e⟩

theorem mem_strip {c : Curve} (hc : c.trace ⊆ closure half) {Φ : SphereMap} (hΦ : Zp Φ) {t : I} {z : ℂ}
    (hz : z ∈ Sclosed) (h : Φ (c.rep t) = logPoint z) : z ∈ inStrip (c.map Φ) := by
  refine ⟨hz, ?_⟩
  show logPoint z ∈ (c.map Φ).trace
  rw [(N7_3Fin.map_facts hc hΦ.cont).2.2, ← h]
  exact ⟨_, ⟨t, t.2, N17_2Chart.run_coe c t⟩, rfl⟩

/-- A point of the curve near the image of a protected bank is a close approach. -/
theorem no_close {Φ : SphereMap} {P : Side → Prop} {d δ A g : ℝ} (hδ : δ ≤ d) (hd1 : d ≤ 1)
    (hB : Bed Φ P d (A + g + 3)) {c : Curve} (hc : Ok Φ P d δ A g c) {s : Side} (hs : P s) {t : I} {z : ℂ}
    (hz : z ∈ win0 (A + g + 1)) (h : Φ (c.rep t) = logPoint z) {y : ℂ} (hy : y ∈ bankLog Φ s) : δ ≤ ‖z - y‖ := by
  by_contra hn
  push Not at hn
  have hre : ∀ w : ℂ, ‖z - w‖ < 1 → |w.re| ≤ A + g + 3 := fun w hw => by
    have h1 := (Complex.abs_re_le_norm (z - w)).trans hw.le
    rw [Complex.sub_re, abs_sub_comm] at h1
    linarith [abs_sub_abs_le_abs_sub w.re z.re, hz.2]
  refine hc.nv s hs ⟨z, mem_strip hc.half.2.2 hB.zp hz.1 h, by rw [sub_zero]; exact hz.2, ⟨y, hy, hn⟩,
    fun y' hy' => ?_⟩
  by_contra hn'
  push Not at hn'
  have h1 := hB.sep s y hy y' hy' (hre y (by linarith)) (hre y' (by linarith))
  have h2 : ‖y - y'‖ ≤ ‖z - y'‖ + ‖z - y‖ := by
    calc ‖y - y'‖ = ‖(z - y') - (z - y)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  linarith

/-- **The gate.** -/
theorem gate {A g d δ : ℝ} (hA : 0 < A) (hg : 0 ≤ g) (hδ : 0 < δ) (hδd : δ ≤ d) (hd1 : d ≤ 1) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ {Φ : SphereMap} {P : Side → Prop}, Bed Φ P d (A + g + 3) → ∀ {c : Curve}, Ok Φ P d δ A g c →
      ∀ {t : I} {ζ : ℂ}, ζ ∈ Sclosed → c.rep t = logPoint ζ → Fi Φ ζ → |(F Φ ζ).re| ≤ A →
      ∀ s, P s → ρ < |ζ.im - bankCoord s| := by
  obtain ⟨ω₁, hω₁, H1⟩ := near_round (A + g + 1) (half_pos hδ)
  obtain ⟨ω₂, hω₂, H2⟩ := round_apart (A := A + g + 1) (by linarith)
  obtain ⟨ρ, hρ, hρ1, H3⟩ := wolff (lt_min hω₁ hω₂)
  refine ⟨ρ ^ 2 / 2, by positivity, fun {Φ P} hB {c} hc {t ζ} hζ ht hf hA' s hs => ?_⟩
  by_contra hn
  push Not at hn
  have hΦ := hB.zp
  set x := s.sign * Real.exp ζ.re with hx
  have hxr : x ∈ s.ray := sign_ray s ζ.re
  have hx0 : x ≠ 0 := by rintro h; rw [h] at hxr; exact absurd (show 0 < s.sign * (0 : ℝ) from hxr) (by simp)
  have hxa : 0 < |x| := abs_pos.2 hx0
  obtain ⟨r, hr, hs'⟩ := H3 hΦ hx0
  have hr0 : 0 < r := (pow_pos hρ 2).trans hr.1
  obtain ⟨g1, g2⟩ := F_spec hΦ hζ hf
  have hft := norm_foot s ζ
  have hin : c.rep t ∈ pt '' {z : ℂ | ‖z - x‖ < r * |x|} := by
    rw [ht]
    refine ⟨Complex.exp ζ, ?_, rfl⟩
    have h1 : ‖ζ - ⟨ζ.re, bankCoord s⟩‖ ≤ ρ ^ 2 / 2 := by
      rw [show (⟨ζ.re, bankCoord s⟩ : ℂ) = foot s ζ from rfl, hft]; exact hn
    have h2 := edge_near (h1.trans (by nlinarith))
    refine h2.trans_lt (mul_lt_mul_of_pos_right ?_ hxa)
    linarith [hr.1]
  have hout0 : c.rep 0 ∉ pt '' {z : ℂ | ‖z - x‖ ≤ r * |x|} := by
    rw [rep_zero hc.half]
    rintro ⟨z, hz, e⟩
    rw [OnePoint.coe_injective e] at hz
    simp only [mem_ofPred_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hz
    nlinarith [hr.2]
  have hout1 : c.rep 1 ∉ pt '' {z : ℂ | ‖z - x‖ ≤ r * |x|} := by
    rw [rep_one hc.half]
    rintro ⟨z, -, e⟩
    exact OnePoint.coe_ne_infty _ e
  obtain ⟨u, hu, huc⟩ := cross_circ hc.half.2.2 hin hout0
  obtain ⟨v, hv, hvc⟩ := cross_circ hc.half.2.2 hin hout1
  rw [uIcc_of_ge (show (0 : I) ≤ t from t.2.1)] at hu
  rw [uIcc_of_le (show t ≤ (1 : I) from t.2.2)] at hv
  have hqc : pt ((x + r * |x| : ℝ) : ℂ) ∈ circ x (r * |x|) := by
    refine mem_circ.2 ⟨by simp, ?_⟩
    rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hqr : pt ((x + r * |x| : ℝ) : ℂ) ∈ closure s.physicalRay := by
    refine subset_closure ⟨x + r * |x|, ?_, rfl⟩
    have h1 : 0 < s.sign * x := hxr
    show 0 < s.sign * (x + r * |x|)
    cases s
    · simp only [Side.sign] at h1 ⊢
      rw [abs_of_neg (by linarith)]; nlinarith [hr.2]
    · simp only [Side.sign] at h1 ⊢
      rw [abs_of_pos (by linarith)]; nlinarith [hr.2]
  -- no crossing point in the window
  have key : ∀ w : I, c.rep w ∈ circ x (r * |x|) → ∀ z ∈ win0 (A + g + 1), Φ (c.rep w) ≠ logPoint z := by
    intro w hw z hz e
    obtain ⟨n0, n1, n2⟩ := H1 z hz _ (hΦ.maps (N5_2Fin.ray_closure_half s hqr))
      (by rw [← e]; exact (hs' _ hw _ hqc).trans (min_le_left _ _))
    have h5 := no_close hδd hd1 hB hc hs hz e (N10_4Fin.lg_bankLog hΦ hqr n0 n1)
    linarith
  have hAt : Φ (c.rep t) = logPoint (F Φ ζ) := by rw [ht, g2]
  have hm : ∀ w : I, Φ (c.rep w) ∈ closure half := fun w => hΦ.maps (rep_mem hc.half.2.2 w)
  obtain ⟨a1, a2⟩ := abs_le.1 hA'
  rcases three (hm u) (A + g + 1) with h1 | h1 | ⟨z, hz, e⟩
  · rcases three (hm v) (A + g + 1) with h2 | h2 | ⟨z, hz, e⟩
    · have h3 := hc.dn t v hv.1 (low_mono (by linarith) h2)
      rw [hAt, low_log] at h3
      linarith
    · have h3 := H2 _ (hm u) _ (hm v) h1 h2
      exact absurd ((hs' _ huc _ hvc).trans (min_le_right _ _)) (not_le.2 h3)
    · exact key v hvc z hz e
  · have h3 := hc.up u t hu.2 (high_mono (by linarith) h1)
    rw [hAt, high_log] at h3
    linarith
  · exact key u huc z hz e

/-- Points of an admissible chord are clear in the window. -/
theorem Ok.clr {Φ : SphereMap} {P : Side → Prop} {d δ A g : ℝ} (hδ : δ ≤ d) (hd1 : d ≤ 1) (hg : 0 ≤ g)
    (hB : Bed Φ P d (A + g + 3)) {c : Curve} (hc : Ok Φ P d δ A g c) {t : I} {z : ℂ} (hz : z ∈ win0 A)
    (h : Φ (c.rep t) = logPoint z) : Clr Φ δ z := by
  have hre : ∀ w : ℂ, ‖z - w‖ < 1 → |w.re| ≤ A + g + 3 := fun w hw => by
    have h1 := (Complex.abs_re_le_norm (z - w)).trans hw.le
    rw [Complex.sub_re, abs_sub_comm] at h1
    linarith [abs_sub_abs_le_abs_sub w.re z.re, hz.2]
  -- the bank `s` near the point
  obtain ⟨s, hs⟩ : ∃ s : Side, ∀ y ∈ bankLog Φ s.opp, d ≤ ‖z - y‖ := by
    by_contra hn
    push Not at hn
    obtain ⟨y, hy, h1⟩ := hn .right
    obtain ⟨y', hy', h2⟩ := hn .left
    have h3 := hB.sep .left y hy y' hy' (hre y (by linarith)) (hre y' (by linarith))
    have h4 : ‖y - y'‖ ≤ ‖z - y'‖ + ‖z - y‖ := by
      calc ‖y - y'‖ = ‖(z - y') - (z - y)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  refine ⟨s, fun y hy => hδ.trans (hs y hy), fun y hy hlt => ?_⟩
  rcases hB.side s with h1 | h1
  · exact absurd (no_close hδ hd1 hB hc h1 ⟨hz.1, by linarith [hz.2]⟩ h hy) (not_le.2 hlt)
  · exact h1 y hy (hre y (by linarith))

/-- A point with a clear value is not an end of the chord. -/
theorem not_end {Φ : SphereMap} {d : ℝ} {z z' : ℂ} (hc : Clr Φ d z) (hzz : ‖z - z'‖ < d) (hz' : z' ∈ Sclosed)
    {p : Sph} (h : Φ p = logPoint z') : p ≠ pt 0 ∧ p ≠ pole := by
  obtain ⟨s, h1, -⟩ := hc
  have key : ∀ q ∈ closure s.opp.physicalRay, p ≠ q := fun q hq e => by
    refine absurd (h1 z' ⟨hz', ?_⟩) (not_le.2 hzz)
    show logPoint z' ∈ _
    rw [← h, e]; exact ⟨q, hq, rfl⟩
  exact ⟨key _ (N5_2Fin.pt_zero_closure _), key _ (N5_2Fin.pole_closure _)⟩

end IGBlueprint.Lib.N10_9Fin
