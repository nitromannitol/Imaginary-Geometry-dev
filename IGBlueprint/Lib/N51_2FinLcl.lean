import IGBlueprint.Lib.N51_2FinLoc
import IGBlueprint.Lib.N54_1FinHit

/-!
# Node 51.2: the local estimate

`local_left`: the chord with the weight `b` at `0⁻` and `a` at `D`, seen through a conformal map `g` which sends the gap
`(-∞, 0] ∪ [D, ∞]` into the interval `[-r, r]`, leaves the disc of radius `R` before it visits `[D, ∞]` with probability at
most `C / log (R / r)`; the constant depends only on `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (split_ae)

local notation "I" => unitInterval

/-- `g` is a conformal map of the half-plane into itself which sends the gap `(-∞, 0] ∪ [D, ∞]` into `[-r, r]`. -/
structure FlatL (g : SphereMap) (D r : ℝ) : Prop where
  cont : ContinuousOn g (closure half)
  maps : MapsTo g half half
  inj : InjOn g half
  hol : ∀ z ∈ H, DifferentiableAt ℂ (localCoord g) z
  real : ∀ s, s ≤ 0 ∨ D ≤ s → ∃ y ∈ Icc (-r) r, g (realPt s) = realPt y
  far : ∃ y ∈ Icc (-r) r, g pole = realPt y

theorem half_at {g : SphereMap} (h : MapsTo g half half) {z : ℂ} (hz : z ∈ H) : g (pt z) = pt (localCoord g z) ∧ localCoord g z ∈ H := by
  have h1 := h (N6_6.pt_mem_half hz)
  have h2 : g (pt z) = pt (localCoord g z) := (N16_1Fin.pt_value_half h1).symm
  exact ⟨h2, N6_6.mem_of_pt_mem_half (h2 ▸ h1)⟩

section Map
variable {g : SphereMap} {D r : ℝ} (hg : FlatL g D r) (hD : 0 < D)
include hg hD

theorem FlatL.comp_cont : ContinuousOn (g ∘ targetMap D) (closure half) :=
  hg.cont.comp (N33_1FinBd.mob_target hD.ne').cont.continuousOn (N33_1FinBd.mob_target hD.ne').closed

theorem FlatL.comp_maps : MapsTo (g ∘ targetMap D) half half :=
  hg.maps.comp (N33_1FinBd.mob_target hD.ne').half.mapsTo

theorem FlatL.comp_hol : DifferentiableOn ℂ (localCoord (g ∘ targetMap D)) UH := by
  have hm := N33_1FinBd.mob_target hD.ne'
  intro z hz
  have h1 := hm.at (z := z) hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine ((hg.hol _ h1.2).comp z (hm.hol z hz)).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds (show z ∈ H from hz)] with w hw
  show value (g (targetMap D (pt w))) = value (g (pt (localCoord (targetMap D) w)))
  rw [← (hm.at hw).1]

theorem FlatL.comp_inj : InjOn (localCoord (g ∘ targetMap D)) UH := by
  have hm := N33_1FinBd.mob_target hD.ne'
  intro z hz w hw h
  have h1 := half_at (hg.comp_maps hD) (z := z) hz
  have h2 := half_at (hg.comp_maps hD) (z := w) hw
  have h3 : (g ∘ targetMap D) (pt z) = (g ∘ targetMap D) (pt w) := by rw [h1.1, h2.1, h]
  exact OnePoint.coe_injective (hm.half.injOn (N6_6.pt_mem_half hz) (N6_6.pt_mem_half hw)
    (hg.inj (hm.half.mapsTo (N6_6.pt_mem_half hz)) (hm.half.mapsTo (N6_6.pt_mem_half hw)) h3))

/-- The values near a point `p` of the closed half-plane. -/
theorem FlatL.near {p : ℂ} (hp : pt p ∈ closure half) {O : Set ℂ} (hO : IsOpen O) (h : (g ∘ targetMap D) (pt p) ∈ pt '' O) :
    ∀ᶠ z in 𝓝[UH] p, localCoord (g ∘ targetMap D) z ∈ O := by
  have h1 : Tendsto (fun z : ℂ => (g ∘ targetMap D) (pt z)) (𝓝[UH] p) (𝓝 ((g ∘ targetMap D) (pt p))) := by
    refine ((hg.comp_cont hD) _ hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto p).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz => subset_closure (N6_6.pt_mem_half hz)
  filter_upwards [h1 ((OnePoint.isOpenEmbedding_coe.isOpenMap _ hO).mem_nhds h), self_mem_nhdsWithin] with z hz hzH
  have h2 : (g ∘ targetMap D) (pt z) ∈ pt '' O := hz
  rw [(half_at (hg.comp_maps hD) hzH).1] at h2
  obtain ⟨y, hy, h3⟩ := h2
  rwa [← OnePoint.coe_injective h3]

theorem FlatL.bdd (hr : 0 < r) {x : ℝ} (hx : x < 0) (hxD : x ≠ -D) :
    ∀ᶠ z in 𝓝[UH] (x : ℂ), ‖localCoord (g ∘ targetMap D) z‖ < 2 * r := by
  have h1 : ∃ y ∈ Icc (-r) r, (g ∘ targetMap D) (realPt x) = realPt y := by
    show ∃ y ∈ Icc (-r) r, g (targetMap D (realPt x)) = realPt y
    rw [target_real hxD]
    refine hg.real _ ?_
    rcases lt_or_gt_of_ne hxD with h | h
    · right
      rw [le_div_iff_of_neg (by linarith)]
      nlinarith
    · left
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  obtain ⟨y, hy, h2⟩ := h1
  have h3 := hg.near hD (p := x) (real_cl x) (O := Metric.ball 0 (2 * r)) Metric.isOpen_ball
    ⟨y, by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.2 hy], h2.symm⟩
  filter_upwards [h3] with z hz
  exact mem_ball_zero_iff.1 hz

/-- A visit of the outer set gives a point of the half-plane near the visit with a large image. -/
theorem FlatL.exists_near {R : ℝ} (hrR : r < R) {q : Sph} (hq : q ∈ closure half) (h : g (targetMap D q) ∉ pt '' Metric.ball 0 R) :
    ∃ ζ ∈ UH, R / 2 ≤ ‖localCoord (g ∘ targetMap D) ζ‖ ∧ ∃ z : ℂ, q = pt z ∧ ‖z - ζ‖ ≤ 2 * ζ.im := by
  have hR : ∀ y ∈ Icc (-r) r, realPt y ∈ pt '' Metric.ball 0 R := fun y hy =>
    ⟨y, by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.2 hy], rfl⟩
  have hR0 : 0 < R := by
    obtain ⟨y, hy, -⟩ := hg.far
    linarith [hy.1.trans hy.2]
  rcases N5_2Fin.closure_half_cases hq with rfl | ⟨z, hz, rfl⟩
  · exfalso
    rw [target_pole] at h
    obtain ⟨y, hy, h2⟩ := hg.real D (Or.inr le_rfl)
    rw [h2] at h
    exact h (hR y hy)
  · by_contra hn
    set v : ℝ → ℂ := fun t => z + t * Complex.I with hv
    have hvi : ∀ t : ℝ, (v t).im = z.im + t := fun t => by simp [hv]
    have hvU : ∀ t ∈ Ioi (0 : ℝ), v t ∈ UH := fun t ht => by
      show 0 < (v t).im
      rw [hvi]
      exact add_pos_of_nonneg_of_pos hz ht
    have hvn : ∀ t ∈ Ioi (0 : ℝ), ‖localCoord (g ∘ targetMap D) (v t)‖ < R / 2 := fun t ht => by
      by_contra h1
      refine hn ⟨v t, hvU t ht, not_lt.1 h1, z, rfl, ?_⟩
      have : z - v t = -(t * Complex.I) := by simp only [hv]; ring
      rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, hvi]
      linarith [show (0 : ℝ) < t from ht]
    have hv0 : Tendsto v (𝓝[>] 0) (𝓝 z) := by
      have h1 : Tendsto v (𝓝 0) (𝓝 (v 0)) := (by fun_prop : Continuous v).tendsto 0
      simp only [hv, Complex.ofReal_zero, zero_mul, add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun t => (g ∘ targetMap D) (pt (v t))) (𝓝[>] 0) (𝓝 ((g ∘ targetMap D) (pt z))) := by
      refine ((hg.comp_cont hD) _ hq).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (OnePoint.continuous_coe.tendsto z).comp hv0
      · exact eventually_nhdsWithin_of_forall fun t ht => subset_closure (N6_6.pt_mem_half (hvU t ht))
    have hcl : IsClosed (pt '' Metric.closedBall (0 : ℂ) (R / 2)) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    obtain ⟨y, hy, h5⟩ := hcl.mem_of_tendsto h3 (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [(half_at (hg.comp_maps hD) (hvU t ht)).1]
      exact ⟨_, mem_closedBall_zero_iff.2 (hvn t ht).le, rfl⟩)
    refine h ⟨y, ?_, h5⟩
    rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.1 hy]

end Map

/-- **The local estimate**, for a gap with its near end at the tip. -/
theorem local_left (h35 : Open35_3) {K : ℝ} (hK : narrow K) : ∃ C : ℝ, 1 < C ∧ ∀ (a b D r R : ℝ) (g : SphereMap) (P : Set Sph),
    -2 < a → -2 < b → a + b = K - 6 → 0 < D → 0 < r → FlatL g D r → C * r < R → IsClosed P →
    (∀ q ∈ P, g q ∉ pt '' Metric.ball 0 R) →
    chordal K (gapW b D a) (visitBefore P (rayR D)) ≤ ENNReal.ofReal (C / Real.log (R / r)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨c, C₀, hc0, hc1, hC0, hnear⟩ := near_pos hK
  set E := Real.exp (2 * (Real.log 2 + 2 * Real.exp π)) with hE
  have hE1 : 1 < E := by
    rw [hE, Real.one_lt_exp_iff]
    have := Real.log_pos (one_lt_two)
    positivity
  have hπ := Real.pi_pos
  have hX : 0 < 72 * π ^ 2 * C₀ / c := by positivity
  refine ⟨2 * (72 * π ^ 2 * C₀ / c) + 4 * E, by linarith, ?_⟩
  intro a b D r R g P ha hb hab hD hr hg hrR hP hgP
  have hrR4 : 4 * E * r < R := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hr.le) hrR
  have hr4 : 4 * r < R := lt_of_le_of_lt (by nlinarith) hrR4
  have hw := gap_branching hK ha hb hab hD
  have hl := N35_3.sums35 K _ hK.1 hw D hD.ne'
  have hm := N33_1FinBd.mob_target hD.ne'
  have hP1 := StageLaw.isProbabilityMeasure_chordal hK0 hl.1
  -- the curves whose image visits `P`
  set S : Set Curve := {c | ∃ t ∈ I, c.run t ∈ targetMap D ⁻¹' P} with hS
  have hSm : MeasurableSet S := measurable_visits (hP.preimage hm.cont)
  have hVm := measurable_visitBefore hP (isClosed_rayR D)
  have h1 : chordal K (gapW b D a) (visitBefore P (rayR D)) ≤ chordal K ((gapW b D a).retarget K D) S := by
    rw [← N7_4Fin.chordal_map hK0 hw.1.1, ← N7_4Fin.chordal_map hK0 hl.1, ← N49_3Fin.target_law hK0 hw.1.1 hD.ne',
      Measure.map_apply (N7_4Fin.meas_graph hK0 hw.1.1) hVm, Measure.map_apply (N7_4Fin.meas_graph hK0 hl.1) hSm,
      Measure.map_apply (N33_1FinBd.measurable_targetField hD.ne') (N7_4Fin.meas_graph hK0 hl.1 hSm)]
    refine measure_mono_ae ?_
    filter_upwards [split_ae h35 hK hw (real_cl D) N4_5.pole_mem_closure_half (OnePoint.coe_ne_infty _)] with h hs hv
    obtain ⟨t, ht, h2, h3⟩ := (show graphPath K (gapW b D a) h ∈ visitBefore P (rayR D) from hv)
    rw [branch_pole, branch_real _ _ hD.ne'] at hs
    set T := graphPath K (gapW b D a) h
    set T' := graphPath K ((gapW b D a).retarget K D) (targetField K D h)
    obtain ⟨t', ht', h4⟩ := couple hs (isPreconnected_rayR D) (rayR_sub D) (mem_insert_of_mem _ ⟨D, self_mem_Ici, rfl⟩) (mem_insert _ _) ht h2
    have h5 : T.run t ∈ (T'.map (targetMap D)).trace := by
      refine N49_3Fin.trace_prefix ⟨t', ht', h4⟩ ?_
      rw [N49_3Fin.trace_part T ht]
      exact ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
    rw [N54_1Fin.trace_map_on hm.cont.continuousOn] at h5
    obtain ⟨q, ⟨u, hu, rfl⟩, h6⟩ := h5
    exact ⟨u, hu, by rw [mem_preimage, h6]; exact h3⟩
  have h2 := energy_neg (P := chordal K ((gapW b D a).retarget K D)) (G := Curve.finiteTrace) (hg.comp_hol hD) (hg.comp_inj hD)
    (fun z hz => (half_at (hg.comp_maps hD) hz).2) hc0 hc1 hC0 hr (R := R / 2) (by rw [← hE]; linarith) (q := -D)
    (fun x hx hxD => hg.bdd hD hr hx hxD) measurable_infDist (fun x hx h hh => hnear a b D ha hb hab hD x hx h hh)
  refine h1.trans (le_trans (measure_mono_ae ?_) (h2.trans (ENNReal.ofReal_le_ofReal ?_)))
  · filter_upwards [chord_side hK0 hl] with c' h3 h4
    obtain ⟨t, ht, h5⟩ := (show c' ∈ S from h4)
    obtain ⟨ζ, h6, h7, z, h8, h9⟩ := hg.exists_near hD (by linarith) (h3.2.2 ⟨t, ht, rfl⟩) (hgP _ h5)
    exact ⟨ζ, h6, h7, z, ⟨t, ht, h8⟩, h9⟩
  · have h3 : 0 < R / r := div_pos (by linarith) hr
    have h4 : 4 < R / r := (lt_div_iff₀ hr).2 hr4
    have h5 : Real.log (R / 2 / r) = Real.log (R / r) - Real.log 2 := by
      rw [show R / 2 / r = R / r / 2 by ring, Real.log_div h3.ne' two_ne_zero]
    have h6 : 2 * Real.log 2 < Real.log (R / r) := by
      rw [← Real.log_rpow two_pos]
      exact Real.log_lt_log (by positivity) (by norm_num; exact h4)
    have h7 := Real.log_pos (one_lt_two)
    rw [h5, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

end IGBlueprint.Lib.N51_2Fin
