import IGBlueprint.Lib.N56_9FinDefs
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N43_1FinRcv
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N19_2Geo

/-!
# Node 56.9: images of a random curve under a fixed map, and the cover

* `aem_map`: the image of a random curve under a Borel map which is continuous on its trace is measurable;
* `At`: a curve from `pt 0` to `pole` on which `coverIn u` is continuous, and the clock of its image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_9Fin

open IGBlueprint IGBlueprint.Lib

local notation "𝕀" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The image of a random curve.** -/
theorem aem_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : SphereMap} (hF : Measurable F) {c : Ω → Curve}
    (hcm : AEMeasurable c P) (hc : ∀ᵐ ω ∂P, ContinuousOn F (c ω).trace) : AEMeasurable (fun ω => (c ω).map F) P := by
  obtain ⟨N, hN, hNm, hN'⟩ := (hc.and hcm.ae_eq_mk).exists_measurable_mem
  have hcont : ∀ ω ∈ N, Continuous fun u => F ((c ω).rep u) := fun ω h =>
    (hN' ω h).1.comp_continuous (c ω).rep.continuous (N17_2Chart.rep_mem_trace (c ω))
  let R : Ω → RawCurve := fun ω => ⟨fun u => if ω ∈ N then F ((c ω).rep u) else pole, by
    by_cases h : ω ∈ N
    · simpa only [ite_eq_left h] using hcont ω h
    · simpa only [ite_eq_right h] using continuous_const⟩
  have hR : Measurable R := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have e : (fun ω => R ω u) = fun ω => if ω ∈ N then F ((hcm.mk c ω).rep u) else pole := by
      funext ω
      show (if ω ∈ N then F ((c ω).rep u) else pole) = _
      by_cases h : ω ∈ N
      · rw [ite_eq_left h, ite_eq_left h, (hN' ω h).2]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [e]
    exact Measurable.ite hNm (hF.comp (((continuous_eval_const u).measurable.comp CurveRepMeasurable.measurable_rep).comp
      hcm.measurable_mk)) measurable_const
  refine ⟨fun ω => Curve.ofRaw (R ω), N42_1Fin.measurable_ofRaw.comp hR, ?_⟩
  filter_upwards [hN, hc] with ω h h1
  rw [N17_2Chart.map_eq (N19_2.isCompact_trace _) subset_rfl h1]
  exact congrArg Curve.ofRaw (ContinuousMap.ext fun u => (ite_eq_left h).symm)

/-! ### The cover -/

variable {u : ℂ}

/-- The projection of the cover is continuous off the target. -/
theorem continuousAt_coverDisk (u : ℂ) {x : Sph} (hx : x ≠ pt 0) :
    ContinuousAt (coverDisk u) x := by
  obtain ⟨w, hw⟩ : ∃ w, exchange x = pt w := by
    induction x using OnePoint.rec with
    | infty => exact ⟨0, N59_2Fin.exchange_pole⟩
    | coe z => exact ⟨_, N59_2Fin.exchange_of_ne fun e => hx (by rw [e]; rfl)⟩
  have h1 : ContinuousAt (coverDisk u ∘ exchange) (pt w) := by
    have h2 : (coverDisk u ∘ exchange) ∘ pt =
        fun z => pt (cis (2*u.arg)*Complex.exp (Complex.I*z)) :=
      funext fun z => N59_2Fin.coverDisk_exchange u z
    refine (OnePoint.continuousAt_coe (f := coverDisk u ∘ exchange)).2 ?_
    show ContinuousAt ((coverDisk u ∘ exchange) ∘ pt) w
    rw [h2]
    refine (OnePoint.continuous_coe.comp ?_).continuousAt
    fun_prop
  have h3 : coverDisk u = (coverDisk u ∘ exchange) ∘ exchange := by
    funext y
    show _ = coverDisk u (exchange (exchange y))
    rw [N3_2.exchange_exchange]
  rw [h3]
  refine ContinuousAt.comp ?_ N17_2Rev.continuous_exchange.continuousAt
  rwa [hw]

theorem coverIn_at (hu : u ∈ H) {x : Sph} (hx : x ≠ pt 0) : ContinuousAt (coverIn u) x :=
  (N59_2Fin.continuous_diskToHalf u hu).continuousAt.comp (continuousAt_coverDisk u hx)

theorem coverIn_zero (u : ℂ) : coverIn u (pt 0) = pt u := by
  show diskToHalf u (coverDisk u (pt 0)) = _
  rw [show coverDisk u (pt 0) = pt 0 from ite_eq_left rfl]
  show (if (0 : ℂ) = 1 then pole else pt ((u - 0 * star u) / (1 - 0))) = _
  rw [ite_eq_right zero_ne_one]; simp

theorem coverIn_pole (hu : u ∈ H) : coverIn u pole = pt 0 := by
  have him : 0 < u.im := hu
  have h0 : u ≠ 0 := fun h => by rw [h] at him; exact lt_irrefl _ him
  have h1 : cis (2 * u.arg) * star u = u := by
    have e : star u = (‖u‖ : ℂ) * Complex.exp (((-u.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      simp
    rw [e]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    unfold cis
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h2 : cis (2 * u.arg) ≠ 1 := fun h => by
    rw [h, one_mul] at h1
    have := congrArg Complex.im h1
    simp at this; linarith
  show diskToHalf u (coverDisk u pole) = _
  have e : coverDisk u pole = pt (cis (2 * u.arg)) := by
    unfold coverDisk
    rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _)]
    congr 1
    show _ * Complex.exp (-Complex.I / 0) = _
    simp
  rw [e]
  show (if cis (2 * u.arg) = 1 then pole else pt ((u - cis (2 * u.arg) * star u) / (1 - cis (2 * u.arg)))) = _
  rw [ite_eq_right h2, h1, sub_self, zero_div]

theorem measurable_coverIn (hu : u ∈ H) : Measurable (coverIn u) := by
  have h1 : ContinuousOn (coverIn u) {pt 0}ᶜ := fun x hx => (coverIn_at hu hx).continuousWithinAt
  have h2 : Measurable (({pt 0}ᶜ : Set Sph).piecewise (coverIn u) fun _ => pt u) :=
    h1.measurable_piecewise continuousOn_const (measurableSet_singleton _).compl
  convert h2 using 1
  funext x
  by_cases hx : x = pt 0
  · rw [hx, piecewise_eq_of_notMem _ _ _ (by simp), coverIn_zero]
  · rw [piecewise_eq_of_mem _ _ _ hx]

/-! ### Parts of the image of a curve -/

/-- The image of a curve, parametrized by the curve. -/
def img (F : SphereMap) (c : Curve) (h : ContinuousOn F c.trace) : RawCurve :=
  ⟨fun t => F (c.rep t), h.comp_continuous c.rep.continuous (N17_2Chart.rep_mem_trace c)⟩

theorem map_img {F : SphereMap} {c : Curve} (h : ContinuousOn F c.trace) : c.map F = Curve.ofRaw (img F c h) :=
  N17_2Chart.map_eq (N19_2.isCompact_trace c) subset_rfl h

theorem img_run {F : SphereMap} {c : Curve} (h : ContinuousOn F c.trace) {t : ℝ} (ht : t ∈ 𝕀) :
    img F c h (projIcc 0 1 zero_le_one t) = F (c.run t) := by
  rw [projIcc_of_mem zero_le_one ht]
  show F (c.rep ⟨t, ht⟩) = _
  rw [← N1_2.run_eq_rep]

/-- **A part of the image is the image of a part.** -/
theorem img_part {F : SphereMap} {c : Curve} (h : ContinuousOn F c.trace) (hL : 0 < Curve.clock (img F c h) 1) {t : ℝ}
    (ht : t ∈ 𝕀) : (c.map F).part 0 (StrongMarkov.phr (img F c h) t) = (c.part 0 t).map F := by
  have h1 := StrongMarkov.part_ofRaw hL ⟨le_rfl, zero_le_one⟩ ht ht.1
  rw [StrongMarkov.phr_zero hL] at h1
  rw [map_img h, h1]
  have h2 : (c.part 0 t).trace ⊆ c.trace := by
    rw [N15_1.trace_part c le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc_right ht.2)
  rw [map_img (h.mono h2)]
  refine N17_2Chart.ofFun_eq fun v => ?_
  show F ((c.part 0 t).rep v) = _
  have h3 : 0 + (t - 0) * (v : ℝ) = t * v := by ring
  rw [h3, img_run h (unitInterval.mul_mem ht v.2), ← N1_1.part_run c ht v.2, N1_2.run_eq_rep]

/-- **Between two equal beginnings.** -/
theorem part_mid {X : Curve} {a b d : ℝ} (ha : a ∈ 𝕀) (hd : d ∈ 𝕀) (hab : a ≤ b) (hbd : b ≤ d) (hL : 0 < N1_1.Lc X)
    (h : X.part 0 a = X.part 0 d) : b = a := by
  have h1 := congrArg N1_1.Lc h
  rw [N1_1.Lc_part X ha, N1_1.Lc_part X hd] at h1
  have h2 := mul_right_cancel₀ hL.ne' h1
  linarith

end IGBlueprint.Lib.N56_9Fin
