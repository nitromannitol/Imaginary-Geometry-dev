import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools

/-!
# Node 7.4: The opening prefix for a chart conformal at zero
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-- **`U`-independent conformal-at-`0` opening match (`opening_prefix_match_at_zero_inv`)**:
when `q.ofChord U` is conformal at `0` (`hreal_both` + `harg0` on `(-r₀, r₀)`), puts the
conformal map `Ψ := InverseOn q.chart (closure half)` on **`v₀`** (`L_inv := ⟨v₀, Ψ, -q.arg ∘ Ψ⟩`)
and leaves **`w₀`** on the **100% `q`-independent `N37_3.idLaunch w₀`**!
Hence ONE single `q`-independent family `G_id η` works simultaneously on `paired k w₀` (fixed!)
and on every fixed `q`-fiber `paired k v₀`! -/
theorem opening_prefix_match_at_zero_inv {k : ℝ} (hk : 0 < k) {w₀ v₀ : Word}
    (hw₀ : w₀.ready) (hv₀ : v₀.ready) (heq0 : ∀ d, v₀.cum d 0 = w₀.cum d 0)
    {U : Curve} {q : Pocket} (hq_of : q.ofChord U)
    (hq0 : q.chart (pt 0) = pt 0) (hq1 : q.chart pole = pole)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal_both : ∀ x ∈ Ioo (-r₀) r₀, ∃ y : ℝ, q.chart (realPt x) = realPt y ∧
      (x < 0 → y < 0) ∧ (0 < x → 0 < y))
    (harg0 : ∀ x ∈ Ioo (-r₀) r₀, Tendsto q.arg (𝓝[H] (x : ℂ)) (𝓝 0))
    (G_id : ∀ η : ℚ, 0 < η → Fld (N6_3Nest.semiNest (η : ℝ)).middle.inside → Curve)
    (hG_id : ∀ (η : ℚ) (hη : 0 < η) (B : Launch),
      B.valid (N6_3Nest.semiNest (η : ℝ)) →
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn (N6_3Nest.semiNest (η : ℝ)) k B →
      ∀ᵐ z ∂paired k B.word, G_id η hη (B.localField (N6_3Nest.semiNest (η : ℝ)) k z.2) =
        B.segment (N6_3Nest.semiNest (η : ℝ)) z.1) :
    let Ψ : SphereMap := InverseOn q.chart (closure half)
    let Ψ_arg : ℂ → ℝ := fun z => -q.arg (localCoord Ψ z)
    let L_inv : Launch := ⟨v₀, Ψ, Ψ_arg⟩
    ∃ (η : ℚ) (hη : 0 < η),
      let N := N6_3Nest.semiNest (η : ℝ)
      (N37_3.idLaunch w₀).valid N ∧
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k (N37_3.idLaunch w₀) ∧
      L_inv.valid N ∧
      (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k L_inv ∧
      (∀ h : HField, L_inv.localField N k (q.inPocket k h) = (N37_3.idLaunch w₀).localField N k h) ∧
      (∀ᵐ z ∂paired k v₀, G_id η hη (L_inv.localField N k z.2) = L_inv.segment N z.1) ∧
      (∀ M' : Curve, M'.start = pt 0 → M'.trace ⊆ closure half →
        (M'.through (Ψ '' N.inner.edge.trace)).map q.chart = L_inv.segment N M') := by
  intro Ψ Ψ_arg L_inv
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hq_pc : ContinuousOn q.chart (closure half) := hq_of.2.2.2.2.1.1.1.2
  have hq_pi : InjOn q.chart (closure half) := hq_of.2.2.2.2.1.2
  have hpf := N4_5J.pocket_facts hq_of
  -- By Schwarz reflection of `localCoord q.chart` on `ball 0 (r₀ / 2)`, `q.chart '' (Hbar ∩ ball 0 (r₀ / 2))`
  -- contains `Hbar ∩ ball 0 δ₁` for some `δ₁ > 0`, and `localCoord Ψ` is conformal on `H ∩ ball 0 δ₁`!
  have hcont_r : ContinuousOn (fun x : ℝ => (value (q.chart (realPt x))).re) (Icc (-(r₀ / 2)) (r₀ / 2)) :=
    Complex.continuous_re.continuousOn.comp
      (fun x hx => by
        obtain ⟨y, hy, -, -⟩ := hreal_both x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hne : q.chart (realPt x) ≠ pole := by rw [hy]; exact OnePoint.coe_ne_infty _
        have hv : ContinuousAt value (q.chart (realPt x)) := by
          obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hne
          rw [← hc]; exact SphereRiemann.continuousAt_value c
        exact hv.comp_continuousWithinAt (f := fun u : ℝ => q.chart (realPt u))
          ((hq_pc (realPt x) (N9_8.realPt_mem_closure_half x)).comp
            (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
            fun u _ => N9_8.realPt_mem_closure_half u))
      (fun _ _ => mem_univ _)
  obtain ⟨y_neg, hy_neg, hyn_lt, -⟩ := hreal_both (-(r₀ / 2)) ⟨by linarith, by linarith⟩
  obtain ⟨y_pos, hy_pos, -, hyp_gt⟩ := hreal_both (r₀ / 2) ⟨by linarith, by linarith⟩
  have hyn0 : y_neg < 0 := hyn_lt (by linarith)
  have hyp0 : 0 < y_pos := hyp_gt (by linarith)
  -- `q.chart '' (pt '' (Hbar ∩ ball 0 (r₀ / 2)))` is a closed neighborhood of `pt 0` in `closure half`!
  -- By compactness of `closure half \ pt '' (ball 0 (r₀ / 2))` and injectivity of `q.chart`, its image stays away from `pt 0`!
  have hcomp_out : IsCompact (q.chart '' (closure half \ pt '' ball (0 : ℂ) (r₀ / 2))) :=
    (isClosed_closure.sdiff (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)).isCompact.image_of_continuousOn
      (hq_pc.mono diff_subset)
  have h0_not_out : pt 0 ∉ q.chart '' (closure half \ pt '' ball (0 : ℂ) (r₀ / 2)) := by
    rintro ⟨p, ⟨hpcl, hpnot⟩, hp0⟩
    have hp_eq : p = pt 0 := hq_pi hpcl N6_6.pt_zero_mem_closure_half (hp0.trans hq0.symm)
    exact hpnot (hp_eq ▸ ⟨0, mem_ball_self (half_pos hr₀), rfl⟩)
  obtain ⟨δ₀, hδ₀, hδ₀_b⟩ := Metric.isOpen_iff.1
    ((hcomp_out.isClosed.isOpen_compl).preimage OnePoint.continuous_coe) (0 : ℂ) h0_not_out
  -- Cleanly build `δ₁ > 0` via `exists_reflection_extension` + Open Mapping Theorem (`AnalyticAt.eventually_nhds_image_mem_nhds`)!
  have hcont_b : ContinuousOn (localCoord q.chart) (Hbar ∩ ball (0 : ℂ) (r₀ / 2)) := fun w hw => by
    have hne : q.chart (pt w) ≠ pole := fun hp =>
      OnePoint.coe_ne_infty w (hq_pi (N1_1.pt_mem_cl hw.1) N17_2Chart.pole_mem (hp.trans hq1.symm))
    have hv : ContinuousAt value (q.chart (pt w)) := by
      obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hne
      rw [← hc]; exact SphereRiemann.continuousAt_value c
    have hmaps : MapsTo (fun u : ℂ => pt u) (Hbar ∩ ball (0 : ℂ) (r₀ / 2)) (closure half) :=
      fun u hu => N1_1.pt_mem_cl hu.1
    have hcoe : ContinuousWithinAt (fun u : ℂ => pt u) (Hbar ∩ ball (0 : ℂ) (r₀ / 2)) w :=
      (show Continuous (fun u : ℂ => pt u) from OnePoint.continuous_coe).continuousWithinAt
    exact hv.comp_continuousWithinAt (f := fun u : ℂ => q.chart (pt u))
      (ContinuousWithinAt.comp (hq_pc (pt w) (N1_1.pt_mem_cl hw.1)) hcoe hmaps)
  have hreal_b : ∀ z ∈ ball (0 : ℂ) (r₀ / 2), z.im = 0 → (localCoord q.chart z).im = 0 := fun z hz hz0 => by
    have hzr : z.re ∈ Ioo (-r₀) r₀ := by
      have h1 : |z.re| < r₀ / 2 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
      rw [abs_lt] at h1; constructor <;> linarith
    obtain ⟨y, hy, -, -⟩ := hreal_both z.re hzr
    rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [hz0])]
    change (value (q.chart (realPt z.re))).im = 0; rw [hy]; simp [realPt, value, pt]
  obtain ⟨G, hGd, hGe, hGconj⟩ := QuantumZipper.CA.exists_reflection_extension
    (hpf.1.mono fun _ hz => hz.1) hcont_b hreal_b
  have hG0 : G 0 = 0 := by
    rw [hGe (show (0 : ℂ) ∈ Hbar ∩ ball (0 : ℂ) (r₀ / 2) from ⟨by simp [Hbar], mem_ball_self (half_pos hr₀)⟩)]
    change value (q.chart (pt 0)) = 0; rw [hq0]; rfl
  have hG_an : AnalyticAt ℂ G 0 :=
    (hGd.analyticOnNhd isOpen_ball) 0 (mem_ball_self (half_pos hr₀))
  have hG_nc : ¬ G =ᶠ[𝓝 0] fun _ => G 0 := by
    intro hconst
    obtain ⟨ε, hε, hε_c⟩ := Metric.eventually_nhds_iff.1 hconst
    set w := ((min (ε / 2) (r₀ / 4) : ℝ) : ℂ) * Complex.I
    have hm : (0 : ℝ) < min (ε / 2) (r₀ / 4) := lt_min (half_pos hε) (by linarith)
    have hw_im : w.im = min (ε / 2) (r₀ / 4) := by
      show (((min (ε / 2) (r₀ / 4) : ℝ) : ℂ) * Complex.I).im = _
      simp [Complex.mul_im]
    have hnorm : ‖w‖ = min (ε / 2) (r₀ / 4) := by
      show ‖((min (ε / 2) (r₀ / 4) : ℝ) : ℂ) * Complex.I‖ = _
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
    have hw_H : w ∈ H := by
      show 0 < w.im
      rw [hw_im]; exact hm
    have hw_B : w ∈ ball (0 : ℂ) (r₀ / 2) := by
      rw [mem_ball_zero_iff, hnorm]
      linarith [min_le_right (ε / 2) (r₀ / 4)]
    have hGw : G w = 0 := (hε_c (by
      rw [dist_zero_right, hnorm]
      linarith [min_le_left (ε / 2) (r₀ / 4)])).trans hG0
    have hw_Hbar : w ∈ Hbar := le_of_lt (show (0 : ℝ) < w.im from hw_H)
    rw [hGe ⟨hw_Hbar, hw_B⟩] at hGw
    have h1 : (localCoord q.chart w).im = 0 := by rw [hGw]; simp
    exact (hpf.2.1 hw_H).ne' h1
  have hopen_im : G '' ball (0 : ℂ) (r₀ / 2) ∈ 𝓝 (0 : ℂ) := by
    have h : G '' ball (0 : ℂ) (r₀ / 2) ∈ 𝓝 (G 0) :=
      (hG_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hG_nc)
        (Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₀))))
    rwa [hG0] at h
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 hopen_im
  -- Every `z ∈ Hbar ∩ ball 0 δ₁` lies in `G '' (Hbar ∩ ball 0 (r₀ / 2)) = localCoord q.chart '' (Hbar ∩ ball 0 (r₀ / 2))`!
  have hball_into_q : ∀ z ∈ Hbar ∩ ball (0 : ℂ) δ₁, ∃ w ∈ Hbar ∩ ball (0 : ℂ) (r₀ / 2),
      q.chart (pt w) = pt z ∧ (z ∈ H → w ∈ H) ∧ (z.im = 0 → w.im = 0) := by
    intro z ⟨hzH, hzB⟩
    obtain ⟨w, hwB, hwG⟩ := hδ₁_sub hzB
    have hw_im_ge : 0 ≤ w.im := by
      by_contra hlt; push_neg at hlt
      have hconj_H : starRingEnd ℂ w ∈ H := by
        show 0 < (starRingEnd ℂ w).im
        rw [Complex.conj_im]; linarith
      have hconj_B : starRingEnd ℂ w ∈ ball (0 : ℂ) (r₀ / 2) := by
        simpa [mem_ball_zero_iff] using hwB
      have h1 := hGconj w hwB
      have hconj_Hbar : starRingEnd ℂ w ∈ Hbar := le_of_lt (show (0 : ℝ) < (starRingEnd ℂ w).im from hconj_H)
      rw [hwG, hGe ⟨hconj_Hbar, hconj_B⟩] at h1
      have him_pos : 0 < (localCoord q.chart (starRingEnd ℂ w)).im := hpf.2.1 hconj_H
      have him_neg : (starRingEnd ℂ z).im ≤ 0 := by simp; exact hzH
      linarith [congrArg Complex.im h1]
    have hq_w : q.chart (pt w) = pt z := by
      have hne : q.chart (pt w) ≠ pole := fun hp =>
        OnePoint.coe_ne_infty w (hq_pi (N1_1.pt_mem_cl hw_im_ge) N17_2Chart.pole_mem (hp.trans hq1.symm))
      rw [← N17_2Chart.pt_value hne]
      exact congrArg pt ((hGe ⟨hw_im_ge, hwB⟩).symm.trans hwG)
    refine ⟨w, ⟨hw_im_ge, hwB⟩, hq_w, fun hzH' => ?_, fun hz0 => ?_⟩
    · refine lt_of_le_of_ne hw_im_ge fun h0 => ?_
      have := hreal_b w hwB h0.symm
      rw [← hGe ⟨hw_im_ge, hwB⟩, hwG] at this; exact hzH'.ne' this
    · by_contra hne
      have hwH : w ∈ H := lt_of_le_of_ne hw_im_ge (Ne.symm hne)
      have := hpf.2.1 hwH
      rw [← hGe ⟨hw_im_ge, hwB⟩, hwG] at this; exact this.ne' hz0
  -- Hence on `ball 0 δ₁`, `localCoord Ψ` is conformal on `H ∩ ball 0 δ₁`, continuous on `Hbar ∩ ball 0 δ₁`,
  -- preserves `0` and both rays, and `Ψ_arg → 0` on `(-δ₁, δ₁)`!
  have hΨ_sub_cl : pt '' (Hbar ∩ ball (0 : ℂ) δ₁) ⊆ q.chart '' closure half := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q z hz
    exact ⟨pt w, N1_1.pt_mem_cl hw.1, hwq⟩
  have hinv_c : ContinuousOn Ψ (q.chart '' closure half) :=
    N14_1.continuousOn_inverseOn hK hq_pc hq_pi
  have hinv_i : InjOn Ψ (q.chart '' closure half) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ heq
    rw [show Ψ (q.chart u) = u from N6_6Branch.inverse_at hq_of hu,
      show Ψ (q.chart v) = v from N6_6Branch.inverse_at hq_of hv] at heq
    exact congrArg q.chart heq
  have hΨ_maps_hd : MapsTo (localCoord Ψ) (halfDisk δ₁) H := fun z hz => by
    obtain ⟨w, hw, hwq, hwH, -⟩ := hball_into_q z ⟨le_of_lt (show (0 : ℝ) < z.im from hz.1), hz.2⟩
    have h1 : localCoord Ψ z = w := by
      change value (InverseOn q.chart (closure half) (pt z)) = w
      rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
    rw [h1]; exact hwH hz.1
  have hΨ_diff : DifferentiableOn ℂ (localCoord Ψ) (halfDisk δ₁) := fun z hz => by
    obtain ⟨w, hw, hwq, hwH, -⟩ := hball_into_q z ⟨le_of_lt (show (0 : ℝ) < z.im from hz.1), hz.2⟩
    have h1 : localCoord Ψ z = w := by
      change value (InverseOn q.chart (closure half) (pt z)) = w
      rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
    have hcomp : ∀ u ∈ halfDisk δ₁, localCoord q.chart (localCoord Ψ u) = u := fun u hu => by
      obtain ⟨w', hw', hw'q, -, -⟩ := hball_into_q u ⟨le_of_lt (show (0 : ℝ) < u.im from hu.1), hu.2⟩
      have hu' : localCoord Ψ u = w' := by
        change value (InverseOn q.chart (closure half) (pt u)) = w'
        rw [← hw'q, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw'.1)]; rfl
      rw [hu']; change value (q.chart (pt w')) = u; rw [hw'q]; rfl
    have hcont : ContinuousAt (localCoord Ψ) z := by
      have hne : Ψ (pt z) ≠ pole := by
        change InverseOn q.chart (closure half) (pt z) ≠ pole
        rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; exact OnePoint.coe_ne_infty w
      have hnb : pt '' (Hbar ∩ ball (0 : ℂ) δ₁) ∈ 𝓝 (pt z) :=
        Filter.mem_of_superset
          ((OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.isOpen_H.inter isOpen_ball)).mem_nhds
            (show pt z ∈ ((↑) : ℂ → Sph) '' (QuantumZipper.H ∩ ball (0 : ℂ) δ₁) from ⟨z, ⟨hz.1, hz.2⟩, rfl⟩))
          (by rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨u, ⟨le_of_lt (show (0 : ℝ) < u.im from hu1), hu2⟩, rfl⟩)
      have hv : ContinuousAt value (Ψ (pt z)) := by
        obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hne
        rw [← hc]; exact SphereRiemann.continuousAt_value c
      exact hv.comp (f := fun u : ℂ => Ψ (pt u))
        (((hinv_c (pt z) (hΨ_sub_cl ⟨z, ⟨le_of_lt (show (0 : ℝ) < z.im from hz.1), hz.2⟩, rfl⟩)).continuousAt (Filter.mem_of_superset hnb hΨ_sub_cl)).comp
          OnePoint.continuous_coe.continuousAt)
    have hda := (hpf.1 w (hwH hz.1)).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hwH hz.1))
    have hdn : deriv (localCoord q.chart) w ≠ 0 := (hq_of.2.2.2.2.2.2.2.2.2.1.2 w (hwH hz.1)).1
    exact (HasDerivAt.of_local_left_inverse hcont (by rw [h1]; exact hda.hasDerivAt) hdn
      (Filter.eventually_of_mem ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hz.1, hz.2⟩) hcomp)).differentiableAt.differentiableWithinAt
  have hΨ_lift : Lift (halfDisk δ₁) (localCoord Ψ) Ψ_arg := by
    refine ⟨?_, fun z hz => ?_⟩
    · exact (hpf.2.2.2.2.comp hΨ_diff.continuousOn hΨ_maps_hd).neg
    · obtain ⟨w, hw, hwq, hwH, -⟩ := hball_into_q z ⟨le_of_lt (show (0 : ℝ) < z.im from hz.1), hz.2⟩
      have h1 : localCoord Ψ z = w := by
        change value (InverseOn q.chart (closure half) (pt z)) = w
        rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
      have hcomp : (localCoord q.chart ∘ localCoord Ψ) =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hz.1, hz.2⟩) fun u hu => by
          obtain ⟨w', hw', hw'q, -, -⟩ := hball_into_q u ⟨le_of_lt (show (0 : ℝ) < u.im from hu.1), hu.2⟩
          have hu' : localCoord Ψ u = w' := by
            change value (InverseOn q.chart (closure half) (pt u)) = w'
            rw [← hw'q, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw'.1)]; rfl
          simp only [Function.comp_apply, hu', id]; change value (q.chart (pt w')) = u; rw [hw'q]; rfl
      have hda_Ψ := (hΨ_diff z hz).differentiableAt ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hz.1, hz.2⟩)
      have hda_q := (hpf.1 w (hwH hz.1)).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hwH hz.1))
      have hmul : deriv (localCoord q.chart) w * deriv (localCoord Ψ) z = 1 := by
        have hch := deriv_comp z (show DifferentiableAt ℂ (localCoord q.chart) (localCoord Ψ z) by rw [h1]; exact hda_q) hda_Ψ
        have h1' : deriv (localCoord q.chart ∘ localCoord Ψ) z = 1 := by rw [hcomp.deriv_eq]; exact deriv_id z
        rw [h1', h1] at hch; exact hch.symm
      have hdn_q := (hq_of.2.2.2.2.2.2.2.2.2.1.2 w (hwH hz.1)).1
      have hdn_Ψ : deriv (localCoord Ψ) z ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
      refine ⟨hdn_Ψ, ?_⟩
      have harg_q := (hq_of.2.2.2.2.2.2.2.2.2.1.2 w (hwH hz.1)).2
      have hinv_d : deriv (localCoord Ψ) z = (deriv (localCoord q.chart) w)⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [hinv_d, norm_inv]
      conv_lhs => rw [harg_q]
      rw [mul_inv, ← Complex.ofReal_inv]
      congr 1
      change (Complex.exp ((q.arg w : ℂ) * Complex.I))⁻¹ = Complex.exp ((Ψ_arg z : ℂ) * Complex.I)
      rw [← Complex.exp_neg]; congr 1; simp [Ψ_arg, h1]
  -- Pick rational `η > 0` small enough that `3 * η < δ₁`, `(-3η, 3η)` avoids nonzero marks of `w₀`,
  -- AND `L_inv.wall '' (-3η, 3η)` avoids nonzero marks of `v₀`!
  have hmk_w : (w₀.marks \ {0}).Finite := (N4_1.marks_finite w₀).subset diff_subset
  have hmk_v : (v₀.marks \ {0}).Finite := (N4_1.marks_finite v₀).subset diff_subset
  obtain ⟨δ_w, hδw, hδw_b⟩ := Metric.isOpen_iff.1 hmk_w.isClosed.isOpen_compl (0 : ℝ) (by simp)
  have hcont_w : ContinuousOn L_inv.wall (Ioo (-δ₁) δ₁) :=
    Complex.continuous_re.continuousOn.comp
      (fun x hx => by
        obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q (x : ℂ) ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩
        have hne : Ψ (realPt x) ≠ pole := by
          change InverseOn q.chart (closure half) (pt (x : ℂ)) ≠ pole
          rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; exact OnePoint.coe_ne_infty w
        have hv : ContinuousAt value (Ψ (realPt x)) := by
          obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hne
          rw [← hc]; exact SphereRiemann.continuousAt_value c
        exact hv.comp_continuousWithinAt (f := fun u : ℝ => Ψ (realPt u))
          ((hinv_c (realPt x) (hΨ_sub_cl ⟨(x : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩, rfl⟩)).comp
            (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt
            fun u hu => hΨ_sub_cl ⟨(u : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hu⟩, rfl⟩))
      (fun _ _ => mem_univ _)
  have h0_w : L_inv.wall 0 = 0 := by
    have : Ψ (pt 0) = pt 0 := by exact (congrArg (InverseOn q.chart (closure half)) hq0).symm.trans (N6_6Branch.inverse_at hq_of N6_6.pt_zero_mem_closure_half)
    show (value (Ψ (pt 0))).re = 0; rw [this]; simp [value, pt]
  obtain ⟨δ_v, hδv, hδv_b⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont_w 0 ⟨by linarith, by linarith⟩) (hmk_v.isClosed.isOpen_compl.mem_nhds (by simp [h0_w])))
  obtain ⟨η, hη_pos, hη_lt⟩ := exists_rat_btwn (show (0 : ℝ) < min δ₁ (min δ_w δ_v) / 4 by positivity)
  have hη_q : (0 : ℚ) < η := by exact_mod_cast hη_pos
  set N := N6_3Nest.semiNest (η : ℝ)
  have hN : N.valid := N6_3Nest.semiNest_valid hη_pos
  have h3η_δ1 : 3 * (η : ℝ) < δ₁ := by linarith [min_le_left δ₁ (min δ_w δ_v)]
  have h3η_w : 3 * (η : ℝ) < δ_w := by linarith [(min_le_right δ₁ (min δ_w δ_v)).trans (min_le_left δ_w δ_v)]
  have h3η_v : 3 * (η : ℝ) < δ_v := by linarith [(min_le_right δ₁ (min δ_w δ_v)).trans (min_le_right δ_w δ_v)]
  have hph : points (hCap (3 * (η : ℝ))) = halfDisk (3 * (η : ℝ)) :=
    (show IsOpen (halfDisk (3 * (η : ℝ))) from QuantumZipper.isOpen_H.inter Metric.isOpen_ball).interior_eq
  have hcl_sub_b : closure (onSphere N.outer.inside) ⊆ pt '' (Hbar ∩ ball (0 : ℂ) δ₁) := by
    have h1 : closure (onSphere N.outer.inside) = pt '' N6_3Nest.cdisk (3 * (η : ℝ)) := by
      simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, onSphere, hph] using N6_3Nest.closure_semi (show 0 < 3 * (η : ℝ) by linarith)
    rw [h1]; exact image_mono fun z hz => ⟨hz.1, mem_ball_zero_iff.2 (hz.2.trans_lt h3η_δ1)⟩
  have hout_sub_hd : points N.outer.inside ⊆ halfDisk δ₁ := fun z hz => by
    have h1 : z ∈ halfDisk (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, hph] using hz
    exact ⟨h1.1, mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 h1.2).trans h3η_δ1)⟩
  have hΨ_real : ∀ x ∈ Ioo (-δ₁) δ₁, ∃ y : ℝ, Ψ (realPt x) = realPt y ∧ (x < 0 → y < 0) ∧ (0 < x → 0 < y) := fun x hx => by
    obtain ⟨w, hw, hwq, -, hw0⟩ := hball_into_q (x : ℂ) ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw0 rfl])
    have hw_r : w.re ∈ Ioo (-r₀) r₀ := by
      have : |w.re| < r₀ / 2 := (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.2)
      rw [abs_lt] at this; constructor <;> linarith
    obtain ⟨x', hx', hneg, hpos⟩ := hreal_both w.re hw_r
    have hxx' : x' = x := N61_1.realPt_injective (hx'.symm.trans (by show q.chart (pt (w.re : ℂ)) = _; rw [← hw_eq]; exact hwq))
    subst hxx'
    refine ⟨w.re, ?_, fun hxn => ?_, fun hxp => ?_⟩
    · change InverseOn q.chart (closure half) (realPt x') = realPt w.re
      rw [← hx', N6_6Branch.inverse_at hq_of (N9_8.realPt_mem_closure_half w.re)]
    · by_contra hge; push_neg at hge
      rcases hge.eq_or_lt with h0 | hp
      · rw [← h0, show realPt 0 = pt 0 from rfl, hq0] at hx'; exact hxn.ne (N61_1.realPt_injective hx'.symm)
      · linarith [hpos hp]
    · by_contra hle; push_neg at hle
      rcases hle.eq_or_lt with h0 | hn
      · rw [h0, show realPt 0 = pt 0 from rfl, hq0] at hx'; exact hxp.ne' (N61_1.realPt_injective hx'.symm)
      · linarith [hneg hn]
  have hid_w0_v : (N37_3.idLaunch w₀).valid N := by
    refine ⟨hw₀, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
      fun ⟨y, hy, hp⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
      ⟨continuousOn_const, fun z hz => by
        have hd : deriv (localCoord id) z = 1 := by
          have h0 : localCoord id = (id : ℂ → ℂ) := funext fun _ => rfl
          rw [h0]; exact deriv_id z
        show ArgOf 0 (deriv (localCoord id) z); rw [hd]; exact N37_3.argOf_zero_one⟩, strictMonoOn_id, fun _ _ => rfl⟩
  have hid_w0_m : (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k (N37_3.idLaunch w₀) := by
    intro x hx
    have hx_I : x ∈ Ioo (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hx_d : dist x 0 < δ_w := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
    refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
    · simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re]
      constructor
      · intro hm
        have hx0 : x = 0 := by
          have : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).marks = {0} := by
            ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]; exact eq_comm
          rwa [this, mem_singleton_iff] at hm
        change x ∈ _; rw [hx0]; exact mem_insert 0 _
      · intro hm; by_contra hne
        have hx0 : x ≠ 0 := fun h0 => hne (by change x ∈ _; rw [h0]; exact mem_insert 0 _)
        exact hδw_b hx_d ⟨hm, hx0⟩
    · intro hnm
      simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at hnm ⊢
      have hx0 : x ≠ 0 := fun h0 => hnm (by change x ∈ _; rw [h0]; exact mem_insert 0 _)
      rw [N6_3Nest.adj_heights]
      change (if x < 0 then -(π / √k) * (1 + w₀.cum Side.left 0) else π / √k * (1 + w₀.cum Side.right 0)) =
        w₀.heights k x
      by_cases hlt : x < 0
      · rw [if_pos hlt, N5_3.heights_left hw₀.1 k hlt (fun i hi => hδw_b hx_d ⟨Or.inr (Or.inl ⟨i, hi⟩), hx0⟩)]
        have hc : w₀.cum .left |x| = w₀.cum .left 0 := by
          change (∑ i : Fin w₀.left.length, if |(w₀.left.get i).1| ≤ |x| then (w₀.left.get i).2 else 0) =
            ∑ i : Fin w₀.left.length, if |(w₀.left.get i).1| ≤ 0 then (w₀.left.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans (abs_nonneg _)⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi0 : (w₀.left.get i).1 ≠ 0 := abs_pos.1 hne0
          exact hδw_b (by rw [mem_ball, Real.dist_eq, sub_zero]; exact hle.trans_lt (abs_lt.2 ⟨by linarith [hx_I.1], by linarith [hx_I.2]⟩))
            ⟨N6_4.mem_marks_left i, hxi0⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
      · have hxp : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) hx0.symm
        rw [if_neg hlt, N5_3.heights_right hw₀.1 k hxp.le]
        have hc : w₀.cum .right x = w₀.cum .right 0 := by
          change (∑ i : Fin w₀.right.length, if |(w₀.right.get i).1| ≤ x then (w₀.right.get i).2 else 0) =
            ∑ i : Fin w₀.right.length, if |(w₀.right.get i).1| ≤ 0 then (w₀.right.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hxp.le⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi0 : (w₀.right.get i).1 ≠ 0 := abs_pos.1 hne0
          exact hδw_b (by rw [mem_ball, Real.dist_eq, sub_zero]; exact hle.trans_lt (by linarith [hx_I.2]))
            ⟨N6_4.mem_marks_right i, hxi0⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
  have hLinv_v : L_inv.valid N := by
    have hflat_sub : N.outer.flat ⊆ Ioo (-δ₁) δ₁ := fun x hx => by
      have : x ∈ Icc (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat] using hx
      constructor <;> linarith [this.1, this.2]
    have hwall_eq : ∀ x ∈ N.outer.flat, Ψ (realPt x) = realPt (L_inv.wall x) := fun x hx => by
      obtain ⟨y, hy, -, -⟩ := hΨ_real x (hflat_sub hx)
      have : L_inv.wall x = y := by show (value (Ψ (realPt _))).re = y; rw [hy]; simp [realPt, value, pt]
      rw [this, hy]
    have hwall_inj : InjOn L_inv.wall N.outer.flat := fun x₁ hx₁ x₂ hx₂ heq =>
      N61_1.realPt_injective (hinv_i (hΨ_sub_cl ⟨(x₁ : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hflat_sub hx₁⟩, rfl⟩)
        (hΨ_sub_cl ⟨(x₂ : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hflat_sub hx₂⟩, rfl⟩)
        ((hwall_eq x₁ hx₁).trans ((congrArg realPt heq).trans (hwall_eq x₂ hx₂).symm)))
    have hwall_mono : StrictMonoOn L_inv.wall N.outer.flat := by
      have hflat_eq : N.outer.flat = Icc (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simp [N, N6_3Nest.semiNest, N6_3Nest.semiCap, Cap.flat]
      rw [hflat_eq] at hwall_inj ⊢
      rcases (hcont_w.mono (hflat_eq ▸ hflat_sub)).strictMonoOn_of_injOn_Icc' (by linarith) hwall_inj with hm | ha
      · exact hm
      · exfalso
        obtain ⟨y, hy, -, hyp⟩ := hΨ_real (η : ℝ) ⟨by linarith, by linarith⟩
        have h1 : L_inv.wall (η : ℝ) = y := by show (value (Ψ (realPt _))).re = y; rw [hy]; simp [realPt, value, pt]
        have := ha ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hη_pos
        linarith [h0_w, hyp hη_pos]
    refine ⟨hv₀, by exact (congrArg (InverseOn q.chart (closure half)) hq0).symm.trans (N6_6Branch.inverse_at hq_of N6_6.pt_zero_mem_closure_half),
      hinv_c.mono (hcl_sub_b.trans hΨ_sub_cl), hinv_i.mono (hcl_sub_b.trans hΨ_sub_cl),
      fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hy
        have h1 := hΨ_maps_hd (hout_sub_hd hz)
        obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q z ⟨le_of_lt (show (0 : ℝ) < z.im from (hout_sub_hd hz).1), (hout_sub_hd hz).2⟩
        have hne : Ψ (pt z) ≠ pole := by
          change InverseOn q.chart (closure half) (pt z) ≠ pole
          rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; exact OnePoint.coe_ne_infty w
        change Ψ (pt z) ∈ half
        rw [← N17_2Chart.pt_value hne]; exact ⟨_, h1, rfl⟩,
      fun ⟨y, hy, hp⟩ => by
        obtain ⟨z, hz, rfl⟩ := hcl_sub_b hy
        obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q z hz
        change InverseOn q.chart (closure half) (pt z) = pole at hp
        rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)] at hp
        exact OnePoint.coe_ne_infty w hp,
      hΨ_diff.mono hout_sub_hd, ⟨hΨ_lift.1.mono hout_sub_hd, fun z hz => hΨ_lift.2 z (hout_sub_hd hz)⟩,
      hwall_mono, hwall_eq⟩
  have hLinv_m : (N37_3.idLaunch (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0))).matchesOn N k L_inv := by
    intro x hx
    have hx_I : x ∈ Ioo (-(3 * (η : ℝ))) (3 * (η : ℝ)) := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hx_d1 : x ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hx_I.1], by linarith [hx_I.2]⟩
    have hx_dv : dist x 0 < δ_v := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hx_I.1, hx_I.2]
    set y := L_inv.wall x
    have hy_0 : y = 0 ↔ x = 0 := by
      constructor
      · intro hy0; by_contra hne
        obtain ⟨y', hy', hneg, hpos⟩ := hΨ_real x hx_d1
        have : y = y' := by show (value (Ψ (realPt x))).re = y'; rw [hy']; simp [realPt, value, pt]
        rw [this] at hy0
        rcases lt_or_gt_of_ne hne with hn | hp
        · linarith [hneg hn]
        · linarith [hpos hp]
      · intro hx0; show L_inv.wall x = 0; rw [hx0]; exact h0_w
    have hy_nm : y ≠ 0 → y ∉ v₀.marks := fun hne hm => hδv_b ⟨hx_dv, hx_d1⟩ ⟨hm, hne⟩
    refine ⟨?_, ⟨0, tendsto_const_nhds, ?_⟩, ?_⟩
    · simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re]
      constructor
      · intro hm
        have hx0 : x = 0 := by
          have : (Word.adjacent (w₀.cum .left 0) (w₀.cum .right 0)).marks = {0} := by
            ext u; simp [Word.marks, Word.adjacent, InteractingSLE.forceJumpSet, Word.xL, Word.xR]; exact eq_comm
          rwa [this, mem_singleton_iff] at hm
        rw [hy_0.2 hx0]; exact mem_insert 0 _
      · intro hm; by_contra hne
        exact hy_nm (mt hy_0.1 (fun h0 => hne (by change x ∈ _; rw [h0]; exact mem_insert 0 _))) hm
    · -- `Ψ_arg z = -q.arg (localCoord Ψ z) → 0` as `z → x` inside `points N.outer.inside`!
      obtain ⟨w, hw, hwq, -, hw0⟩ := hball_into_q (x : ℂ) ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx_d1⟩
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw0 rfl])
      have hw_r : w.re ∈ Ioo (-r₀) r₀ := by
        have : |w.re| < r₀ / 2 := (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.2)
        rw [abs_lt] at this; constructor <;> linarith
      have hconv : Tendsto (localCoord Ψ) (𝓝[points N.outer.inside] (x : ℂ)) (𝓝[H] (w.re : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hΨ_maps_hd (hout_sub_hd hz)⟩
        have hne : Ψ (realPt x) ≠ pole := by
          change InverseOn q.chart (closure half) (pt (x : ℂ)) ≠ pole
          rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; exact OnePoint.coe_ne_infty w
        have hval : localCoord Ψ (x : ℂ) = (w.re : ℂ) := by
          rw [← hw_eq]; change value (InverseOn q.chart (closure half) (pt (x : ℂ))) = w
          rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
        rw [← hval]
        have hv : ContinuousAt value (Ψ (realPt x)) := by
          obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hne
          rw [← hc]; exact SphereRiemann.continuousAt_value c
        exact hv.comp_continuousWithinAt (f := fun u : ℂ => Ψ (pt u))
          ((hinv_c (pt (x : ℂ)) (hΨ_sub_cl ⟨(x : ℂ), ⟨by simp [Hbar], by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx_d1⟩, rfl⟩)).comp
            OnePoint.continuous_coe.continuousWithinAt fun z hz => hΨ_sub_cl ⟨z, ⟨le_of_lt (show (0 : ℝ) < z.im from (hout_sub_hd hz).1), (hout_sub_hd hz).2⟩, rfl⟩)
      simpa [Ψ_arg, neg_zero] using ((harg0 w.re hw_r).comp hconv).neg
    · intro hnm
      simp only [Launch.wall, N37_3.idLaunch, realPt, value, pt, Complex.ofReal_re] at hnm ⊢
      have hx0 : x ≠ 0 := fun h0 => hnm (by change x ∈ _; rw [h0]; exact mem_insert 0 _)
      have hy0 : y ≠ 0 := mt hy_0.1 hx0
      obtain ⟨y', hy', hneg, hpos⟩ := hΨ_real x hx_d1
      have hy_eq : y = y' := by show (value (Ψ (realPt x))).re = y'; rw [hy']; simp [realPt, value, pt]
      rw [N6_3Nest.adj_heights]
      change (if x < 0 then -(π / √k) * (1 + w₀.cum Side.left 0) else π / √k * (1 + w₀.cum Side.right 0)) =
        v₀.heights k y
      by_cases hlt : x < 0
      · have hyn : y < 0 := hy_eq ▸ hneg hlt
        rw [if_pos hlt, N5_3.heights_left hv₀.1 k hyn (fun i hi => hy_nm hy0 (Or.inr (Or.inl ⟨i, hi⟩))), ← heq0 .left]
        have hc : v₀.cum .left |y| = v₀.cum .left 0 := by
          change (∑ i : Fin v₀.left.length, if |(v₀.left.get i).1| ≤ |y| then (v₀.left.get i).2 else 0) =
            ∑ i : Fin v₀.left.length, if |(v₀.left.get i).1| ≤ 0 then (v₀.left.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans (abs_nonneg _)⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi0 : (v₀.left.get i).1 ≠ 0 := abs_pos.1 hne0
          have hxi_le0 : (v₀.left.get i).1 ≤ 0 := hv₀.1.2.1 i
          have hxi_in : (v₀.left.get i).1 ∈ Icc y 0 := ⟨by rw [abs_of_nonpos hxi_le0, abs_of_neg hyn] at hle; linarith, hxi_le0⟩
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hlt.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, hx_I.1], by linarith [hu.2, h3η_δ1]⟩)) (by rw [h0_w]; exact hxi_in)
          exact hδv_b ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.1],
            ⟨by linarith [ht.1, hx_I.1], by linarith [ht.2, h3η_δ1]⟩⟩ ⟨htw ▸ N6_4.mem_marks_left i, htw ▸ hxi0⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
      · have hxp : 0 < x := lt_of_le_of_ne (le_of_not_gt hlt) hx0.symm
        have hyp : 0 < y := hy_eq ▸ hpos hxp
        rw [if_neg hlt, N5_3.heights_right hv₀.1 k hyp.le, ← heq0 .right]
        have hc : v₀.cum .right y = v₀.cum .right 0 := by
          change (∑ i : Fin v₀.right.length, if |(v₀.right.get i).1| ≤ y then (v₀.right.get i).2 else 0) =
            ∑ i : Fin v₀.right.length, if |(v₀.right.get i).1| ≤ 0 then (v₀.right.get i).2 else 0
          refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hyp.le⟩ rfl rfl
          by_contra hne0; push_neg at hne0
          have hxi0 : (v₀.right.get i).1 ≠ 0 := abs_pos.1 hne0
          have hxi_ge0 : 0 ≤ (v₀.right.get i).1 := hv₀.1.2.2.2 i
          have hxi_in : (v₀.right.get i).1 ∈ Icc 0 y := ⟨hxi_ge0, by rw [abs_of_nonneg hxi_ge0] at hle; linarith⟩
          obtain ⟨t, ht, htw⟩ := intermediate_value_Icc hxp.le
            (hcont_w.mono (fun u hu => ⟨by linarith [hu.1, h3η_δ1], by linarith [hu.2, hx_I.2]⟩)) (by rw [h0_w]; exact hxi_in)
          exact hδv_b ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, hx_I.2],
            ⟨by linarith [ht.1, h3η_δ1], by linarith [ht.2, hx_I.2]⟩⟩ ⟨htw ▸ N6_4.mem_marks_right i, htw ▸ hxi0⟩
        rw [hc]; simp [lam, InteractingSLE.sleLambda]
  refine ⟨η, hη_q, hid_w0_v, hid_w0_m, hLinv_v, hLinv_m, fun h => ?_, hG_id η hη_q L_inv hLinv_v hLinv_m, fun M' hM'0 hM'tr => ?_⟩
  · -- Field identity: `L_inv.localField N k (q.inPocket k h) = (idLaunch w₀).localField N k h`!
    have hmid_hd : points N.middle.inside ⊆ halfDisk δ₁ := (N4_1.middle_subset_outer hN).trans hout_sub_hd
    unfold Launch.localField Pocket.inPocket coordField N37_3.idLaunch
    change pullAdd N.middle.inside (localCoord Ψ) ((fun _ => -chi k) * Ψ_arg)
        (pullAdd hWin (localCoord q.chart) ((fun _ => -chi k) * q.arg) h) =
      pullAdd N.middle.inside (localCoord id) (fun _ => -chi k * 0) h
    rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) hpf.1 hpf.2.2.1 hpf.2.1 (continuousOn_const.mul hpf.2.2.2.2)
      (hΨ_diff.mono hmid_hd) (fun z₁ hz₁ z₂ hz₂ heq => by
        have h1 := hinv_i (hΨ_sub_cl ⟨z₁, ⟨le_of_lt (show (0 : ℝ) < z₁.im from (hmid_hd hz₁).1), (hmid_hd hz₁).2⟩, rfl⟩)
          (hΨ_sub_cl ⟨z₂, ⟨le_of_lt (show (0 : ℝ) < z₂.im from (hmid_hd hz₂).1), (hmid_hd hz₂).2⟩, rfl⟩)
        obtain ⟨w₁, hw₁, hw₁q, -, -⟩ := hball_into_q z₁ ⟨le_of_lt (show (0 : ℝ) < z₁.im from (hmid_hd hz₁).1), (hmid_hd hz₁).2⟩
        obtain ⟨w₂, hw₂, hw₂q, -, -⟩ := hball_into_q z₂ ⟨le_of_lt (show (0 : ℝ) < z₂.im from (hmid_hd hz₂).1), (hmid_hd hz₂).2⟩
        have hne1 : Ψ (pt z₁) ≠ pole := by change InverseOn q.chart (closure half) (pt z₁) ≠ pole; rw [← hw₁q, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw₁.1)]; exact OnePoint.coe_ne_infty w₁
        have hne2 : Ψ (pt z₂) ≠ pole := by change InverseOn q.chart (closure half) (pt z₂) ≠ pole; rw [← hw₂q, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw₂.1)]; exact OnePoint.coe_ne_infty w₂
        exact OnePoint.coe_injective (h1 (by rw [← N17_2Chart.pt_value hne1, ← N17_2Chart.pt_value hne2]; exact congrArg pt heq)))
      (hΨ_maps_hd.mono_left hmid_hd) (continuousOn_const.mul (hΨ_lift.1.mono hmid_hd))]
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z _ => by simp [L_inv, Ψ_arg]) h
    obtain ⟨w, hw, hwq, -, -⟩ := hball_into_q z ⟨le_of_lt (show (0 : ℝ) < z.im from (hmid_hd hz).1), (hmid_hd hz).2⟩
    have h1 : localCoord Ψ z = w := by
      change value (InverseOn q.chart (closure half) (pt z)) = w
      rw [← hwq, N6_6Branch.inverse_at hq_of (N1_1.pt_mem_cl hw.1)]; rfl
    simp only [Function.comp_apply, h1]; change value (q.chart (pt w)) = z; rw [hwq]; rfl
  · -- Segment restoration: `(M'.through (Ψ '' N.inner.edge.trace)).map q.chart = L_inv.segment N M'`!
    have hK_cl : IsCompact (closure (onSphere N.outer.inside)) := isClosed_closure.isCompact
    have hL_rest : (L_inv.segment N M').map Ψ = M'.through (Ψ '' N.inner.edge.trace) :=
      N6_4.launch_restore hN hLinv_v hM'0 hM'tr
    have hseg_tr : (M'.through (Ψ '' N.inner.edge.trace)).trace ⊆ Ψ '' closure (onSphere N.outer.inside) :=
      (N4_1.segment_trace_subset hN hLinv_v hM'0 hM'tr).trans (image_mono (N4_1.closure_inner_subset hN))
    have hL_tr : (L_inv.segment N M').trace ⊆ closure (onSphere N.outer.inside) := by
      unfold Launch.segment
      have hK_im : IsCompact (Ψ '' closure (onSphere N.outer.inside)) := hK_cl.image_of_continuousOn hLinv_v.2.2.1
      rw [N4_1.trace_map_compact hK_im hseg_tr (N14_1.continuousOn_inverseOn hK_cl hLinv_v.2.2.1 hLinv_v.2.2.2.1)]
      rintro _ ⟨y, hy, rfl⟩; exact (N14_1.inverseOn_spec (hseg_tr hy)).1
    have hΨ_sub_cl' : Ψ '' closure (onSphere N.outer.inside) ⊆ closure half := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨ζ, hζ, hζq⟩ := hΨ_sub_cl (hcl_sub_b hy)
      change InverseOn q.chart (closure half) y ∈ closure half
      rw [← hζq, N6_6Branch.inverse_at hq_of hζ]; exact hζ
    rw [← hL_rest, N17_2Chart.map_map hK_cl hK hL_tr hLinv_v.2.2.1
      (fun y hy => hΨ_sub_cl' (mem_image_of_mem Ψ hy)) hq_pc]
    have hid_on : EqOn (q.chart ∘ Ψ) id (L_inv.segment N M').trace := fun y hy => by
      obtain ⟨ζ, hζ, hζq⟩ := hΨ_sub_cl (hcl_sub_b (hL_tr hy))
      change q.chart (InverseOn q.chart (closure half) y) = y
      rw [← hζq, N6_6Branch.inverse_at hq_of hζ]
    exact map_congr_id Subset.rfl hid_on

end IGBlueprint.Lib.N7_4
