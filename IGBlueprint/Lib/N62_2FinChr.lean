import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N62_2FinCrn
import IGBlueprint.Lib.N59_2FinStem
import IGBlueprint.Lib.N43_3FinRstEnd
import IGBlueprint.Lib.N31_6

/-!
# Node 62.2: the hydrodynamic chart of a landed ray

`Hyd z γ c x l r`: the curve `c` of the ray lands at `x`, its hydrodynamic chart exists and has the corners `l < r`. `Hyd.crn`: then
the chart has the structure `Crn` at the right corner. `Hyd.lift`: the real lift of its argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin IGBlueprint.Lib.N29_4Fin
open InteractingSLE (IsHPHull fillH)
open InteractingSLE.HalfPlaneSep
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r : ℝ}

/-- A landed ray with a hydrodynamic chart and its corners. -/
structure Hyd (z : ℂ) (γ : Ray) (c : Curve) (x l r : ℝ) : Prop where
  hz : z ∈ H
  wlk : Wlk z γ c (realPt x)
  hydro : c.halfCut.hydro 1 (c.halfCut.cap 1) c.hydroChart
  lt : l < r
  tip : {v : ℝ | c.hydroChart (realPt v) = realPt x} = {l, r}

theorem Wlk.trace_sub (h : Wlk z γ c (realPt x)) (hz : z ∈ H) : c.trace ⊆ closure half \ {pole} := by
  have key : ∀ w : ℂ, 0 ≤ w.im → pt w ∈ closure half \ {pole} := fun w hw => ⟨pt_mem_closure hw, fun h => OnePoint.coe_ne_infty _ h⟩
  intro u hu
  rcases (h.trace u).1 hu with rfl | rfl | ⟨s, hs, rfl⟩
  · exact key _ (by simp)
  · exact key _ (le_of_lt hz)
  · exact key _ (le_of_lt ((N43_2Fin.path_of_fine h.fine).maps hs))

/-- The points of the curve in the closed half-plane. -/
theorem Wlk.mem_finite (h : Wlk z γ c (realPt x)) (w : ℂ) :
    w ∈ c.finiteTrace ↔ w = x ∨ w = z ∨ ∃ s ∈ Alive (around hWin z) γ, w = N43_1Fin.pos hWin z γ s := by
  show pt w ∈ c.trace ↔ _
  rw [h.trace]
  refine or_congr ⟨fun h => pt_inj h, fun h => by rw [h]; rfl⟩ (or_congr ⟨fun h => pt_inj h, fun h => by rw [h]⟩ ?_)
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => pt_inj h, fun h => by rw [h]⟩

theorem Wlk.hydroAt (h : Wlk z γ c (realPt x)) (hz : z ∈ H) (hy : c.halfCut.hydro 1 (c.halfCut.cap 1) c.hydroChart) :
    HydroAt c.halfCut 1 := by
  have h1 := h.trace_sub hz
  have hr : c.rev.trace ⊆ closure half \ {pole} := by rw [N14_1.trace_rev_eq]; exact h1
  have h0 : (value c.rev.start).im = 0 := by
    rw [N31_6.start_rev, h.finish]; show ((x : ℂ)).im = 0; simp
  have hK := (hydroAt_of hr h0).hull
  have e1 : c.rev.finiteTrace = c.finiteTrace := by unfold Curve.finiteTrace; rw [N14_1.trace_rev_eq]
  rw [Kf_eq hr, e1, ← Kf_eq h1] at hK
  have hext : c.halfCut.exterior 1 = QuantumZipper.H \ N29_4Fin.Kf c.halfCut 1 := by
    unfold HalfPath.exterior HalfPath.track
    exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image (continuous_eta h1) 1)
  refine ⟨hK, hext, ?_⟩
  have h2 : Hydro.IsHydro (c.halfCut.exterior 1) (c.halfCut.cap 1) (c.halfCut.f 1) := hy
  rwa [hext] at h2

namespace Hyd

variable (h : Hyd z γ c x l r)
include h

theorem at1 : HydroAt c.halfCut 1 := h.wlk.hydroAt h.hz h.hydro

theorem sub : c.trace ⊆ closure half \ {pole} := h.wlk.trace_sub h.hz

theorem bij : BijOn (hf c) H (ext c) := by
  rw [← ext_eq h.sub]; exact (conf_at h.at1).2

theorem f_real (v : ℝ) : c.hydroChart (realPt v) = pt (hf c v) := hydroChart_pt h.at1 (by simp)

theorem tip_iff (v : ℝ) : hf c v = x ↔ v = l ∨ v = r := by
  have h1 := Set.ext_iff.1 h.tip v
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at h1
  rw [← h1, h.f_real]
  exact ⟨fun h => by rw [h]; rfl, fun h => pt_inj h⟩

theorem near : NearId (hf c) := by
  obtain ⟨M, hM⟩ := bdd_at h.at1
  have hcont : ContinuousOn (hf c) Hc := cont_at h.at1
  refine ⟨(conf_at h.at1).1, h.bij.injOn, hcont, max M 1, by positivity, fun v hv => le_trans ?_ (le_max_left _ _)⟩
  have : (𝓝[H] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh hv)
  have h1 : Tendsto (fun w => ‖hf c w - w‖) (𝓝[H] v) (𝓝 ‖hf c v - v‖) :=
    (((hcont v hv).tendsto.mono_left (nhdsWithin_mono _ H_sub)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using hM w hw

/-- The values at real points are not in the exterior. -/
theorem real_notMem (y : ℝ) : hf c y ∉ ext c := by
  intro h0
  have hK := h.at1.hull
  rw [← ext_eq h.sub] at h0
  have hc : ContinuousAt (Gf c.halfCut 1) (hf c y) :=
    ((mapOut_at h.at1).1.1.continuousOn).continuousAt (hK.isOpen.mem_nhds h0)
  have h1 : Tendsto (hf c) (𝓝[H] (y : ℂ)) (𝓝 (hf c y)) :=
    (h.near.cont y (ofReal_mem_Hc y)).tendsto.mono_left (nhdsWithin_mono _ H_sub)
  have h2 := hc.tendsto.comp h1
  have h3 : Tendsto (fun w => Gf c.halfCut 1 (hf c w)) (𝓝[H] (y : ℂ)) (𝓝 (y : ℂ)) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with w hw using (Gf_f h.at1 hw).symm
  have := neBot_uh y
  have h4 := tendsto_nhds_unique h2 h3
  obtain ⟨w, hw, hw'⟩ := (conf_at h.at1).2.surjOn h0
  have h5 : Gf c.halfCut 1 (hf c y) = w := by
    rw [← hw']; exact Gf_f h.at1 hw
  rw [h5] at h4
  have h6 : (0 : ℝ) < w.im := hw
  rw [h4] at h6; simp at h6

theorem im_nonneg (y : ℝ) : 0 ≤ (hf c y).im := by
  have := neBot_uh y
  have h1 : Tendsto (hf c) (𝓝[H] (y : ℂ)) (𝓝 (hf c y)) :=
    (h.near.cont y (ofReal_mem_Hc y)).tendsto.mono_left (nhdsWithin_mono _ H_sub)
  refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp h1) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using le_of_lt (h.bij.mapsTo hw).1

/-- The values at real points are real or on the curve. -/
theorem real_or (y : ℝ) (hy : 0 < (hf c y).im) : hf c y ∈ c.finiteTrace := by
  have := neBot_uh y
  have h1 : Tendsto (hf c) (𝓝[H] (y : ℂ)) (𝓝 (hf c y)) :=
    (h.near.cont y (ofReal_mem_Hc y)).tendsto.mono_left (nhdsWithin_mono _ H_sub)
  have h2 : hf c y ∈ closure (ext c) := mem_closure_of_tendsto h1 (by
    filter_upwards [self_mem_nhdsWithin] with w hw using h.bij.mapsTo hw)
  have h3 : hf c y ∈ fillH c.finiteTrace := by
    by_contra hcon; exact h.real_notMem y ⟨hy, hcon⟩
  have h4 := InteractingSLE.mem_closure_of_mem_fillH_of_mem_closure h3 h2
  rwa [(isCompact_slit h.sub).isClosed.closure_eq] at h4

/-- **Between the corners the values are inner points of the curve.** -/
theorem inner (t : ℝ) (ht : t ∈ Ioo l r) : 0 < (hf c t).im := by
  have hcr : Continuous fun t : ℝ => hf c t :=
    h.near.cont.comp_continuous Complex.continuous_ofReal fun t => by simp
  have hci : Continuous fun t : ℝ => (hf c t).im := Complex.continuous_im.comp hcr
  by_contra hcon
  have h0 : (hf c t).im = 0 := le_antisymm (not_lt.1 hcon) (h.im_nonneg t)
  -- the points with real values
  have hop : IsOpen {t ∈ Ioo l r | (hf c t).im = 0} := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨hs, hs0⟩
    have h1 : hf c s ∉ c.finiteTrace := by
      rw [h.wlk.mem_finite]
      rintro (h2 | h2 | ⟨u, hu, h2⟩)
      · rcases (h.tip_iff s).1 h2 with h3 | h3
        · exact hs.1.ne' h3
        · exact hs.2.ne h3
      · have h3 : 0 < z.im := h.hz
        rw [← h2, hs0] at h3; exact lt_irrefl _ h3
      · have h3 : 0 < (N43_1Fin.pos hWin z γ u).im := (N43_2Fin.path_of_fine h.wlk.fine).maps hu
        rw [← h2, hs0] at h3; exact lt_irrefl _ h3
    filter_upwards [isOpen_Ioo.mem_nhds hs,
      hcr.continuousAt ((isCompact_slit h.sub).isClosed.isOpen_compl.mem_nhds h1)] with u hu hu'
    exact ⟨hu, le_antisymm (not_lt.1 fun h2 => hu' (h.real_or u h2)) (h.im_nonneg u)⟩
  have hall : Ioo l r ⊆ {t ∈ Ioo l r | (hf c t).im = 0} := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hop ⟨t, ht, ht, h0⟩ ?_
    rintro s ⟨hs, hs'⟩
    have h1 : closure {t ∈ Ioo l r | (hf c t).im = 0} ⊆ {t | (hf c t).im = 0} :=
      closure_minimal (fun u hu => hu.2) (isClosed_eq hci continuous_const)
    exact ⟨hs', h1 hs⟩
  obtain ⟨Λ, hΛ⟩ := h.near.exists_secArg
  have hmono := (N43_3Fin.Rst.outer h.near (fun w hw => (h.bij.mapsTo hw).1) hΛ (a := l) (b := r) fun s hs => (hall hs).2).1
  have hre : Continuous fun t : ℝ => (hf c t).re := Complex.continuous_re.comp hcr
  obtain ⟨p, hp⟩ := exists_between h.lt
  obtain ⟨p', hp'⟩ := exists_between hp.2
  have h1 : (hf c l).re ≤ (hf c p).re := by
    refine le_of_tendsto ((hre.tendsto l).mono_left (nhdsWithin_le_nhds (s := Ioi l))) ?_
    filter_upwards [Ioo_mem_nhdsGT hp.1] with s hs
    exact (hmono ⟨hs.1, hs.2.trans hp.2⟩ hp hs.2).le
  have h2 : (hf c p').re ≤ (hf c r).re := by
    refine ge_of_tendsto ((hre.tendsto r).mono_left (nhdsWithin_le_nhds (s := Iio r))) ?_
    filter_upwards [Ioo_mem_nhdsLT hp'.2] with s hs
    exact (hmono ⟨hp.1.trans hp'.1, hp'.2⟩ ⟨hp.1.trans (hp'.1.trans hs.1), hs.2⟩ hs.1).le
  have h3 := hmono hp ⟨hp.1.trans hp'.1, hp'.2⟩ hp'.1
  rw [(h.tip_iff l).2 (Or.inl rfl)] at h1
  rw [(h.tip_iff r).2 (Or.inr rfl)] at h2
  simp only at h3
  linarith

theorem lnd : Lnd z γ x := h.wlk.lnd h.hz

/-- **The structure at the right corner.** -/
theorem crn : Crn (hf c) z γ x l r := by
  have hoff : ∀ y ∈ QH, hf c y ∉ c.finiteTrace := fun y hy => (ext_sub h.sub (h.bij.mapsTo hy)).2
  refine ⟨h.near, fun y hy => (h.bij.mapsTo hy).1, fun y hy => ⟨fun h1 => hoff y hy ?_, fun t ht h1 => hoff y hy ?_⟩, h.lt,
    (h.tip_iff r).2 (Or.inr rfl), fun t ht => ?_⟩
  · exact (h.wlk.mem_finite _).2 (Or.inr (Or.inl h1))
  · exact (h.wlk.mem_finite _).2 (Or.inr (Or.inr ⟨t, ht, h1⟩))
  · rcases (h.wlk.mem_finite _).1 (h.real_or t (h.inner t ht)) with h1 | h1
    · have h2 := h.inner t ht
      rw [h1] at h2; simp at h2
    · exact h1

/-- **The real lift of the argument of the chart.** -/
theorem lift : Lift H (hf c) c.hydroArg ∧ Tendsto c.hydroArg (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
  have ha := h.at1
  have hbij : BijOn (hf c) QH (QH \ Kf c.halfCut 1) := (conf_at ha).2
  have hd : DifferentiableOn ℂ (hf c) QH := (conf_at ha).1
  have hθ : ∀ w ∈ QH, c.hydroArg w = -(Lf c.halfCut 1 (hf c w)).im := fun w hw => by
    show -c.halfCut.argDeriv 1 (hf c w) = _
    rw [argDeriv_eq_at ha (hbij.mapsTo hw)]
  have hLc : ContinuousOn (fun w => (Lf c.halfCut 1 w).im) (QH \ Kf c.halfCut 1) :=
    Complex.continuous_im.comp_continuousOn (canon_at ha).1.1.continuousOn
  refine ⟨⟨((hLc.comp hd.continuousOn hbij.mapsTo).neg).congr hθ, fun w hw => ?_⟩, ?_⟩
  · rw [hθ w hw]
    have h1 := argOf_canon ha (hbij.mapsTo hw)
    have h2 := ((mapOut_at ha).1.1.differentiableAt (ha.hull.isOpen.mem_nhds (hbij.mapsTo hw))).hasDerivAt
    have h3 := (hd.differentiableAt (isOpen_uh.mem_nhds hw)).hasDerivAt
    have h4 : HasDerivAt (fun w => w) (deriv (Gf c.halfCut 1) (hf c w) * deriv (hf c) w) w := by
      refine (h2.comp w h3).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_uh.mem_nhds hw] with v hv using (Gf_f ha hv).symm
    have h5 := h4.unique (hasDerivAt_id' w)
    have h6 : deriv (hf c) w = (deriv (Gf c.halfCut 1) (hf c w))⁻¹ := eq_inv_of_mul_eq_one_right h5
    rw [h6]
    exact N25_6Fin.argOf_inv h1
  · have h1 := (Complex.continuous_im.tendsto _).comp (canon_tendsto_zero ha.hull (mapOut_at ha) (canon_at ha))
    have h2 : Tendsto (hf c) (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ ⊓ 𝓟 (QH \ Kf c.halfCut 1)) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · obtain ⟨M, -, hM⟩ := h.near.near
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have h3 : Tendsto (fun w : ℂ => ‖w‖ - M) (Bornology.cobounded ℂ ⊓ 𝓟 H) atTop :=
          tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
        refine tendsto_atTop_mono' _ ?_ h3
        filter_upwards [mem_inf_of_right (mem_principal_self H)] with w hw
        have h4 := hM w (le_of_lt hw)
        have h5 := norm_sub_norm_le w (hf c w)
        rw [norm_sub_rev] at h5; linarith
      · filter_upwards [mem_inf_of_right (mem_principal_self H)] with w hw using hbij.mapsTo hw
    have h3 := (h1.comp h2).neg
    simp only [Complex.zero_im, neg_zero] at h3
    refine h3.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with w hw
    rw [hθ w hw]; rfl

/-- **The corrected mean just before the right corner.** -/
theorem value {k θ : ℝ} {m : ℂ → ℝ} (hk : flowing k)
    (hpl : ∀ q : ℚ, Ray.live (around hWin z) γ q → ∃ e : PlaneRay, N29_7Fin.Fine e ∧ N27_1Fin.Reads hWin z γ e q ∧
      Bnk k θ z (H \ c.finiteTrace) m e q)
    {j : ℤ} (hj : (Passage.ray hWin z γ k θ).terminalIndex x j) {a₀ : ℝ} (ha₀ : a₀ < r) :
    ∃ c' d', a₀ < c' ∧ l < c' ∧ c' < d' ∧ d' < r ∧ ∀ t ∈ Ioo c' d',
      Tendsto (fun y => m (hf c y) + θ * chi k - chi k * c.hydroArg y) (𝓝[H] (t : ℂ)) (𝓝 (arriveHeight k j .right)) := by
  obtain ⟨Λ, hΛ⟩ := h.near.exists_secArg
  obtain ⟨c', d', h1, h2, h3, h4, h5⟩ := corner hk h.lnd hpl h.crn (fun y hy => ext_sub h.sub (h.bij.mapsTo hy)) hΛ hj ha₀
  refine ⟨c', d', h1, h2, h3, h4, fun t ht => ?_⟩
  have e1 : arriveHeight k j .right = -lam k + j * (2 * π * chi k) := by
    show -lam k + (j : ℝ) * period k = _
    rw [show period k = 2 * π * chi k from rfl]
  rw [e1]
  refine (h5 t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [N43_3Fin.Rst.diag_eq hΛ h.lift.1 h.lift.2 y hy]

end Hyd

end IGBlueprint.Lib.N62_2Fin
