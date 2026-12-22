import IGBlueprint.Lib.N39_4FinSuc
import IGBlueprint.Lib.N39_3Fin

/-!
# Node 39.4: the chance of success in one ring, two bounds

`fs_low`: by 39.3 the mean chance is at least `p` if the obstacle has small capacity. `fs_zero`: there is no success if the ray comes
to the disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (cw sd)
open IGBlueprint.Lib.N39_2Fin (tst buf_le measurable_tst)
open IGBlueprint.Lib.N39_3Fin (Dual adm_bdd win_sdiff)

variable {U : Window} {x z : ℂ} {r θ : ℝ} {d : AnnularTrial}

/-- The trial, with other names for its windows. -/
theorem trial_eq (hd : d.setup θ) {E : Set ℂ} {W B : Window} (hW : win (points d.V.base \ E) = W) (hB : win (points d.A.base \ E) = B)
    (hWB : W ≤ B) (hBb : Bornology.IsBounded (points B)) {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points B)) :
    d.trial E f d.geometric = ∫⁻ h, sg d {s | (s, tst d.observe W s h) ∈ d.geometric} ∂gffLaw B f := by
  subst hW hB
  have := sg_prob hd
  have hP : IsProbabilityMeasure (gffLaw (win (points d.A.base \ E)) f) := N25_2.isProbabilityMeasure_gffLaw (adm_bdd hBb) hf
  have h1 : Measurable fun p : ℂ × Fld (win (points d.A.base \ E)) => (p.1, tst d.observe (win (points d.V.base \ E)) p.1 p.2) :=
    measurable_fst.prodMk (measurable_tst hd.2.2.2.2.2.2.1 hWB)
  have hg := hd.2.2.2.2.2.2.2.2.1
  show ((sg d).prod (gffLaw (win (points d.A.base \ E)) f)).map (fun p => (p.1, tst d.observe (win (points d.V.base \ E)) p.1 p.2)) d.geometric = _
  rw [Measure.map_apply h1 hg, Measure.prod_apply_symm (h1 hg)]
  rfl

theorem ring_le {V A : RingDomain} (h : V.fits A) (hr : 0 < r) : V.atScale x r ≤ A.atScale x r := fun v hv => by
  have h1 := mem_scale.1 (show v ∈ points (V.atScale x r) from hv)
  exact mem_scale.2 ⟨(mul_lt_mul_of_pos_left h.2.2.1 hr).trans h1.1, h1.2.trans (mul_lt_mul_of_pos_left h.2.2.2 hr)⟩

theorem ring_bdd (A : RingDomain) : Bornology.IsBounded (points (A.atScale x r)) :=
  isBounded_closedBall.subset fun v hv => by
    rw [mem_closedBall, dist_eq_norm]; exact (mem_scale.1 hv).2.le

theorem fs_low (hd : d.setup θ) (hr : 0 < r) {L p : ℝ} {f : ℂ → ℝ} (hf : Dual (d.A.atScale x r) f L)
    (hp : ∀ g : ℂ → ℝ, Dual d.A.base g L → ENNReal.ofReal p ≤ d.trial (hole d.A x r U) g d.geometric) :
    ENNReal.ofReal p ≤ ∫⁻ h, Fs d x r (d.V.atScale x r ⊓ U) (d.A.atScale x r ⊓ U) h ∂gffLaw (d.A.atScale x r ⊓ U) f := by
  set V := d.V.atScale x r ⊓ U with hV
  set A := d.A.atScale x r ⊓ U with hA
  have hVA : V ≤ A := inf_le_inf_right U (ring_le hd.1 hr)
  have hAb : Bornology.IsBounded (points A) := (ring_bdd d.A).subset fun v hv => hv.1
  have hfA : LocallyIntegrableOn f (points A) := hf.1.mono_set fun v hv => hv.1
  have h0 := dual_aff (x := x) hr hf
  rw [zoom_ring hr] at h0
  have h1 := hp _ h0
  rw [trial_eq hd (win_hole hr (N39_3Fin.base_le hd)) (win_hole hr le_rfl) (zoom_le hVA) (zoom_bdd hAb hr) (int_aff hr hfA), ← law_aff hAb hr hfA,
    lintegral_map ?_ (pw_meas hr 0)] at h1
  · refine h1.trans (lintegral_mono fun h => measure_mono fun s hs => ⟨0, ?_⟩)
    change (s, tst d.observe (zoom x r V) s (pw A x r 0 h)) ∈ d.geometric at hs
    rw [← tst_res d.observe (zoom_le hVA), pull_restrict hr hVA] at hs
    simpa using hs
  · have := sg_prob hd
    have h2 : Measurable fun p : Fld (zoom x r A) × ℂ => (p.2, tst d.observe (zoom x r V) p.2 p.1) :=
      measurable_snd.prodMk ((measurable_tst hd.2.2.2.2.2.2.1 (zoom_le hVA)).comp (measurable_snd.prodMk measurable_fst))
    exact measurable_measure_prodMk_left (h2 hd.2.2.2.2.2.2.2.2.1)

/-- **No success if the ray comes to the disc.** -/
theorem fs_zero (hb : Bornology.IsBounded (points U)) (hU : properMean U 0) (hd : d.setup θ) (hz : z ∈ points U) (hr : 0 < r)
    (hzr : r * d.V.hi < ‖z - x‖) {S : Set (Fld U)} (hS : ∀ h ∈ S, ∃ K, Seen θ U z h K ∧ ¬ Disjoint K (closedBall x r)) :
    ∀ᵐ h ∂(gffLaw U 0).restrict S, Fs d x r (d.V.atScale x r ⊓ U) (d.A.atScale x r ⊓ U) (restrictField (d.A.atScale x r ⊓ U) h) = 0 := by
  have := sg_prob hd
  have := N39_3Fin.prob_zero (adm_bdd hb)
  set V := d.V.atScale x r ⊓ U with hV
  set A := d.A.atScale x r ⊓ U with hA
  have hVA : V ≤ A := inf_le_inf_right U (ring_le hd.1 hr)
  have hAU : A ≤ U := inf_le_right
  have hVU : V ≤ U := inf_le_right
  have hm : Measurable fun p : Fld U × ℂ => (p.2, restrictField V p.1) :=
    measurable_snd.prodMk ((N25_2.measurable_restrictField hVU).comp measurable_fst)
  have hms := hm (sucW_meas (x := x) hd hr V)
  have e : ∀ h : Fld U, Fs d x r V A (restrictField A h) = sg d {s | (s, restrictField V h) ∈ sucW d x r V} := fun h => by
    unfold Fs; rw [N21_2.restrictField_trans hVA hAU]
  simp only [e]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hms)).1 ?_
  have h1 : ∫⁻ h, sg d (Prod.mk h ⁻¹' ((fun p : Fld U × ℂ => (p.2, restrictField V p.1)) ⁻¹' sucW d x r V)) ∂(gffLaw U 0).restrict S = _ :=
    (Measure.prod_apply hms).symm
  refine h1.trans ?_
  rw [Measure.prod_apply_symm hms]
  refine (lintegral_congr fun s => ?_).trans lintegral_zero
  have hsl : MeasurableSet {h : Fld U | (s, restrictField V h) ∈ sucW d x r V} :=
    (measurable_const.prodMk (N25_2.measurable_restrictField hVU)) (sucW_meas (x := x) hd hr V)
  refine (Measure.restrict_apply hsl).trans (measure_eq_zero_iff_ae_notMem.2 ?_)
  by_cases hs : s ∈ d.seeds
  · have h2 : ∀ᵐ h ∂gffLaw U 0, ∀ n : ℤ, _ := ae_all_iff.2 fun n => blk hb hU hd hz hr hzr (W := zoom x r V) (zoom_le hVU)
      (by rw [← zoom_ring (x := x) hr d.V]; exact zoom_le inf_le_left) hs n
    filter_upwards [h2] with h h3 ⟨⟨n, h4⟩, h5⟩
    obtain ⟨K, h6, h7⟩ := hS h h5
    refine h7 (h3 n ?_ K h6)
    rw [← tst_res d.observe (zoom_le hVU), pull_restrict hr hVU]
    exact h4
  · refine .of_forall fun h ⟨⟨n, h4⟩, _⟩ => hs ?_
    exact (hd.2.2.2.2.2.2.2.2.2.2.2.1 _ h4).1

end IGBlueprint.Lib.N39_4Fin
