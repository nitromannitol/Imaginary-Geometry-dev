import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Lib.N2_3Phys
import InteractingSLE.GFF.PushforwardMeas
import SupercriticalConformalCovariance.ZBConformal.Pullback
import IGBlueprint.Lib.N1_1LiftCut

/-!
# The field written in a valid chart

For a forward chart `C` of a window `V` (`Forward C (points V)`), `C.1 : V → ℍ` is a conformal
bijection, and `coordField V C.1 C.2.2 σ h` is the conformal pullback of `h` plus `−σ·lift`:
its value on a test `ψ` is `h (confPushTest ψ) + ∫ (−σ · lift) ψ` (`pullAdd_apply`).

The set of valid charts is not measurable for the product σ-algebra of the charts, but on it the
patch `⟨V, coordField …⟩` is measurable for the trace σ-algebra. Its code (`pcode`) has a
standard Borel target, so it extends measurably to all parameters (`exists_eq_measurable_comp`),
and decoding gives a jointly measurable patch map agreeing with the written field on valid charts
(`exists_patch_write`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N2_3

open IGBlueprint IGBlueprint.Lib.N2_3R
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

section Write

variable {V : Window} {C : InteractingSLE.Chart}

theorem isConformalBijection_fwd (hC : Forward C (points V)) :
    IsConformalBijection C.1 V hWin :=
  ⟨hC.2.1, hC.2.2.1, hC.2.2.2.2.1.1.injOn, fun w hw => ⟨C.2.1 w, hC.2.2.2.1 hw, hC.2.2.2.2.1.2 hw⟩⟩

theorem invFunOn_fwd (hC : Forward C (points V)) {w : ℂ} (hw : w ∈ H) :
    Function.invFunOn C.1 (points V) w = C.2.1 w := by
  have hex : ∃ a ∈ points V, C.1 a = w := ⟨C.2.1 w, hC.2.2.2.1 hw, hC.2.2.2.2.1.2 hw⟩
  exact hC.2.2.2.2.1.1.injOn (Function.invFunOn_mem hex) (hC.2.2.2.1 hw)
    ((Function.invFunOn_eq hex).trans (hC.2.2.2.2.1.2 hw).symm)

theorem deriv_mul_deriv (hC : Forward C (points V)) {z : ℂ} (hz : z ∈ points V) :
    deriv C.2.1 (C.1 z) * deriv C.1 z = 1 := by
  have h1 : HasDerivAt C.1 (deriv C.1 z) z :=
    ((hC.2.1 z hz).differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt
  have hw : C.1 z ∈ H := hC.2.2.1 hz
  have h2 : HasDerivAt C.2.1 (deriv C.2.1 (C.1 z)) (C.1 z) :=
    ((differentiableOn_inv hC _ hw).differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hw)).hasDerivAt
  have h4 : (id : ℂ → ℂ) =ᶠ[𝓝 z] C.2.1 ∘ C.1 :=
    Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hz) fun y hy => (hC.2.2.2.2.1.1 hy).symm
  exact ((h2.comp z h1).congr_of_eventuallyEq h4).unique (hasDerivAt_id z)

theorem confPush_apply (hC : Forward C (points V)) (ψ : Test V) (w : ℂ) :
    confPushTest (isConformalBijection_fwd hC) ψ w =
      H.indicator (fun y => ‖deriv C.2.1 y‖ ^ 2 * ψ (C.2.1 y)) w := by
  change H.indicator (fun y => ‖deriv (Function.invFunOn C.1 (points V)) y‖ ^ 2 *
    ψ (Function.invFunOn C.1 (points V) y)) w = _
  by_cases hw : w ∈ H
  · rw [indicator_of_mem hw, indicator_of_mem hw, invFunOn_fwd hC hw]
    have he : Function.invFunOn C.1 (points V) =ᶠ[𝓝 w] C.2.1 :=
      Filter.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hw) fun y hy => invFunOn_fwd hC hy
    rw [he.deriv_eq]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw]

theorem confPush_fwd (hC : Forward C (points V)) (ψ : Test V) {z : ℂ} (hz : z ∈ points V) :
    confPushTest (isConformalBijection_fwd hC) ψ (C.1 z) * ‖deriv C.1 z‖ ^ 2 = ψ z := by
  rw [confPush_apply hC, indicator_of_mem (hC.2.2.1 hz), hC.2.2.2.2.1.1 hz]
  have h : ‖deriv C.2.1 (C.1 z)‖ * ‖deriv C.1 z‖ = 1 := by
    rw [← norm_mul, deriv_mul_deriv hC hz, norm_one]
  calc ‖deriv C.2.1 (C.1 z)‖ ^ 2 * ψ z * ‖deriv C.1 z‖ ^ 2
      = (‖deriv C.2.1 (C.1 z)‖ * ‖deriv C.1 z‖) ^ 2 * ψ z := by ring
    _ = ψ z := by rw [h]; ring

theorem pullAdd_spec (hC : Forward C (points V)) {g : ℂ → ℝ} (hg : ContinuousOn g (points V))
    (h : HField) : PullAdd C.1 g h (pullAdd V C.1 g h) := by
  refine Classical.epsilon_spec (p := PullAdd C.1 g h)
    ⟨SupercriticalConformalCovariance.ZBConformal.distPullback (isConformalBijection_fwd hC) h +
      Distribution.ofFun V g volume ⊤, fun φ => ⟨confPushTest (isConformalBijection_fwd hC) φ,
        ?_, fun z hz => confPush_fwd hC φ hz, ?_⟩⟩
  · rw [image_fwd hC]
    exact (confPushTest (isConformalBijection_fwd hC) φ).tsupport_subset
  · show h _ + Distribution.ofFun V g volume ⊤ φ = _
    rw [Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]

theorem pullAdd_apply (hC : Forward C (points V)) {g : ℂ → ℝ} (hg : ContinuousOn g (points V))
    (h : HField) (φ : Test V) :
    pullAdd V C.1 g h φ = h (confPushTest (isConformalBijection_fwd hC) φ) + ∫ z, g z * φ z := by
  obtain ⟨ψ, hψs, hψ, he⟩ := pullAdd_spec hC hg h φ
  have hψe : ψ = confPushTest (isConformalBijection_fwd hC) φ := by
    ext w
    by_cases hw : w ∈ H
    · have hz : C.2.1 w ∈ points V := hC.2.2.2.1 hw
      have hne : ‖deriv C.1 (C.2.1 w)‖ ^ 2 ≠ 0 := by
        have h1 := deriv_mul_deriv hC hz
        have h2 : deriv C.1 (C.2.1 w) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
        positivity
      rw [← hC.2.2.2.2.1.2 hw]
      exact mul_right_cancel₀ hne ((hψ _ hz).trans (confPush_fwd hC φ hz).symm)
    · have h1 : w ∉ tsupport ψ := fun hm => hw (by rw [← image_fwd hC]; exact hψs hm)
      have h2 : w ∉ tsupport (confPushTest (isConformalBijection_fwd hC) φ) := fun hm =>
        hw ((confPushTest (isConformalBijection_fwd hC) φ).tsupport_subset hm)
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  rw [he, hψe]

end Write

/-! ### Measurability on the valid charts -/

section Meas

/-- Parameters: the variance factor, the window and the chart. -/
abbrev Par : Type := ℝ × Window × InteractingSLE.Chart

def ValidP : Set Par := {x | Forward x.2.2 (points x.2.1)}

/-- The written patch. -/
def wPatch (x : Par) (h : HField) : Patch := ⟨x.2.1, coordField x.2.1 x.2.2.1 x.2.2.2.2 x.1 h⟩

theorem measurable_par_win : Measurable fun x : Par => x.2.1 := measurable_fst.comp measurable_snd

theorem measurable_par_inv (z : ℂ) : Measurable fun x : Par => x.2.2.2.1 z :=
  (measurable_pi_apply z).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    measurable_snd)))

theorem measurable_par_lift (z : ℂ) : Measurable fun x : Par => x.2.2.2.2 z :=
  (measurable_pi_apply z).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_snd)))

theorem tendsto_dq {V : Window} {C : InteractingSLE.Chart} (hC : Forward C (points V)) {w : ℂ}
    (hw : w ∈ H) :
    Tendsto (fun n : ℕ => ‖((n : ℂ) + 1) • (C.2.1 (w + ((n : ℂ) + 1)⁻¹ • (1 : ℂ)) - C.2.1 w)‖ ^ 2)
      atTop (𝓝 (‖deriv C.2.1 w‖ ^ 2)) := by
  have hdiff : DifferentiableAt ℂ C.2.1 w :=
    (differentiableOn_inv hC w hw).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
  have hlim := hdiff.hasFDerivAt.lim (1 : ℂ) (c := fun n : ℕ => (n : ℂ) + 1) (l := atTop) (by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
    exact le_abs_self _)
  exact ((continuous_norm.tendsto _).comp hlim).pow 2

/-- The transported test of a piece test, on a valid chart. -/
def tq (s : Finset ℕ) (ψ : Test (oWin s)) (x : ValidP) : HTest :=
  if kSet s ⊆ points x.1.2.1 then confPushTest (isConformalBijection_fwd x.2) (asTest x.1.2.1 ψ)
  else 0

theorem tq_apply (s : Finset ℕ) (ψ : Test (oWin s)) (x : ValidP) (w : ℂ) :
    tq s ψ x w = if kSet s ⊆ points x.1.2.1 then
      H.indicator (fun y => ‖deriv x.1.2.2.2.1 y‖ ^ 2 * ψ (x.1.2.2.2.1 y)) w else 0 := by
  unfold tq
  split_ifs with hk
  · rw [confPush_apply x.2]
    congr 1
    funext y
    rw [asTest_val ψ (ψ.tsupport_subset.trans ((oSet_subset_kSet s).trans hk))]
  · rfl

theorem measurable_tq_apply (s : Finset ℕ) (ψ : Test (oWin s)) (w : ℂ) :
    Measurable fun x : ValidP => tq s ψ x w := by
  have hk : MeasurableSet {x : ValidP | kSet s ⊆ points x.1.2.1} :=
    (measurableSet_subset_window (isCompact_kSet s)).preimage
      (measurable_par_win.comp measurable_subtype_coe)
  simp_rw [tq_apply]
  by_cases hw : w ∈ H
  · simp only [indicator_of_mem hw]
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (x : ValidP) =>
      if kSet s ⊆ points x.1.2.1 then
        ‖((n : ℂ) + 1) • (x.1.2.2.2.1 (w + ((n : ℂ) + 1)⁻¹ • (1 : ℂ)) - x.1.2.2.2.1 w)‖ ^ 2 *
          ψ (x.1.2.2.2.1 w) else 0) (fun n => ?_) ?_
    · refine Measurable.ite hk ?_ measurable_const
      exact (((((measurable_par_inv _).sub (measurable_par_inv w)).const_smul ((n : ℂ) + 1)).norm.pow_const
        2).mul (ψ.continuous.measurable.comp (measurable_par_inv w))).comp measurable_subtype_coe
    · rw [tendsto_pi_nhds]
      intro x
      by_cases hx : kSet s ⊆ points x.1.2.1
      · simp only [if_pos hx]
        exact (tendsto_dq x.2 hw).mul_const _
      · simp only [if_neg hx]
        exact tendsto_const_nhds
  · simp only [indicator_of_notMem hw, ite_self]
    exact measurable_const

theorem continuous_mul_of_tsupport {a : ℂ → ℝ} {U : Set ℂ} (ha : ContinuousOn a U) (hU : IsOpen U)
    {φ : ℂ → ℝ} (hφ : Continuous φ) (hs : tsupport φ ⊆ U) : Continuous fun z => a z * φ z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ U
  · exact (ha.continuousAt (hU.mem_nhds hz)).mul hφ.continuousAt
  · have h0 : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)
    refine (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun y hy => ?_)
    simp only [hy, Pi.zero_apply, mul_zero]

/-- The lift integrated against a piece test, on a valid chart. -/
def jq (s : Finset ℕ) (ψ : Test (oWin s)) (x : ValidP) : ℝ :=
  ∫ z, (if kSet s ⊆ points x.1.2.1 then x.1.2.2.2.2 z * ψ z else 0)

theorem measurable_jq (s : Finset ℕ) (ψ : Test (oWin s)) : Measurable (jq s ψ) := by
  have hk : MeasurableSet {x : ValidP | kSet s ⊆ points x.1.2.1} :=
    (measurableSet_subset_window (isCompact_kSet s)).preimage
      (measurable_par_win.comp measurable_subtype_coe)
  have hu : Measurable (Function.uncurry fun (z : ℂ) (x : ValidP) =>
      if kSet s ⊆ points x.1.2.1 then x.1.2.2.2.2 z * ψ z else 0) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun x => ?_) fun z => ?_
    · by_cases hx : kSet s ⊆ points x.1.2.1
      · simp only [if_pos hx]
        exact continuous_mul_of_tsupport x.2.2.2.2.2.2.1 x.1.2.1.isOpen ψ.continuous
          (ψ.tsupport_subset.trans ((oSet_subset_kSet s).trans hx))
      · simp only [if_neg hx]
        exact continuous_const
    · exact Measurable.ite hk (((measurable_par_lift z).comp measurable_subtype_coe).mul_const _)
        measurable_const
  exact (hu.stronglyMeasurable.integral_prod_left (μ := volume)).measurable

theorem pr_wPatch (x : ValidP) (h : HField) (s : Finset ℕ) (ψ : Test (oWin s)) :
    pr x.1.2.1 (coordField x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.1.1 h) s ψ =
      if kSet s ⊆ points x.1.2.1 then h (tq s ψ x) + -x.1.1 * jq s ψ x else 0 := by
  unfold pr
  split_ifs with hk
  · have hψ : tsupport ψ ⊆ points x.1.2.1 :=
      ψ.tsupport_subset.trans ((oSet_subset_kSet s).trans hk)
    rw [restrictField_apply ((oSet_subset_kSet s).trans hk), coordField,
      pullAdd_apply x.2 (g := fun z => -x.1.1 * x.1.2.2.2.2 z)
        (continuousOn_const.mul x.2.2.2.2.2.2.1) h, tq, if_pos hk, jq]
    simp only [if_pos hk]
    congr 1
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [asTest_val ψ hψ]
    ring
  · rfl

theorem measurable_pcode_wPatch :
    Measurable fun q : ValidP × HField => pcode (wPatch q.1.1 q.2) := by
  have hV : Measurable fun q : ValidP × HField => q.1.1.2.1 :=
    measurable_par_win.comp (measurable_subtype_coe.comp measurable_fst)
  refine (measurable_wcode.comp hV).prodMk
    (measurable_pi_iff.2 fun s => measurable_fld_iff.2 fun ψ => ?_)
  have e : (fun q : ValidP × HField => pr (wPatch q.1.1 q.2).dom (wPatch q.1.1 q.2).h s ψ) =
      fun q =>
      if kSet s ⊆ points q.1.1.2.1 then q.2 (tq s ψ q.1) + -q.1.1.1 * jq s ψ q.1 else 0 :=
    funext fun q => pr_wPatch q.1 q.2 s ψ
  rw [e]
  refine Measurable.ite ((measurableSet_subset_window (isCompact_kSet s)).preimage hV) ?_
    measurable_const
  refine (InteractingSLE.RandomTest.measurable_apply_of_forall_measurable measurable_snd
    fun w => (measurable_tq_apply s ψ w).comp measurable_fst).add ?_
  exact ((measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)).neg).mul
    ((measurable_jq s ψ).comp measurable_fst)

/-- **The written patch is, on valid charts, a jointly measurable map.** -/
theorem exists_patch_write : ∃ Ψ : Par × HField → Patch, Measurable Ψ ∧
    ∀ x ∈ ValidP, ∀ h, Ψ (x, h) = wPatch x h := by
  let ι : ValidP × HField → Par × HField := fun q => (q.1.1, q.2)
  have hle : (inferInstance : MeasurableSpace (ValidP × HField)) ≤
      MeasurableSpace.comap ι inferInstance := by
    refine sup_le ?_ ?_
    · calc MeasurableSpace.comap Prod.fst
            (MeasurableSpace.comap Subtype.val (inferInstance : MeasurableSpace Par))
          = MeasurableSpace.comap ι
              (MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Par)) := by
            rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]; rfl
        _ ≤ _ := MeasurableSpace.comap_mono le_sup_left
    · calc MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace HField)
          = MeasurableSpace.comap ι
              (MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace HField)) := by
            rw [MeasurableSpace.comap_comp]; rfl
        _ ≤ _ := MeasurableSpace.comap_mono le_sup_right
  have hg := measurable_pcode_wPatch.mono hle le_rfl
  have := standardBorelSpace_pcode
  haveI : Nonempty PCode := ⟨(fun _ => default, fun _ => 0)⟩
  obtain ⟨t, ht, hgt⟩ := hg.exists_eq_measurable_comp
  refine ⟨pdec ∘ t, measurable_pdec.comp ht, fun x hx h => ?_⟩
  have e := congrFun hgt (⟨x, hx⟩, h)
  simp only [Function.comp_apply] at e ⊢
  rw [show (x, h) = ι (⟨x, hx⟩, h) from rfl, ← e, pdec_pcode]

/-- Restriction of a patch to a window. -/
def resP (P : Patch) (U : Window) : Patch := ⟨P.dom ⊓ U, restrictField (P.dom ⊓ U) P.h⟩

theorem measurable_inf_window : Measurable fun q : Window × Window => q.1 ⊓ q.2 := by
  refine measurable_generateFrom ?_
  rintro _ ⟨A, hA, rfl⟩
  have e : (fun q : Window × Window => q.1 ⊓ q.2) ⁻¹' {V : Window | (A \ points V).Nonempty} =
      (Prod.fst ⁻¹' {V : Window | (A \ points V).Nonempty}) ∪
        (Prod.snd ⁻¹' {V : Window | (A \ points V).Nonempty}) := by
    ext q
    simp only [mem_preimage, mem_setOf_eq, mem_union, points, TopologicalSpace.Opens.coe_inf]
    constructor
    · rintro ⟨z, hzA, hz⟩
      by_cases h1 : z ∈ (q.1 : Set ℂ)
      · exact Or.inr ⟨z, hzA, fun h2 => hz ⟨h1, h2⟩⟩
      · exact Or.inl ⟨z, hzA, h1⟩
    · rintro (⟨z, hzA, hz⟩ | ⟨z, hzA, hz⟩)
      exacts [⟨z, hzA, fun h => hz h.1⟩, ⟨z, hzA, fun h => hz h.2⟩]
  rw [e]
  exact (measurable_fst (measurableSet_window_hit hA)).union
    (measurable_snd (measurableSet_window_hit hA))

theorem resP_read (P : Patch) (U : Window) (φ : PlaneTest) :
    (resP P U).read φ = if tsupport φ ⊆ points U then P.read φ else 0 := by
  have e1 : (resP P U).read φ = if tsupport φ ⊆ points (P.dom ⊓ U) then
      restrictField (P.dom ⊓ U) P.h (asTest (P.dom ⊓ U) φ) else 0 := rfl
  have e2 : P.read φ = if tsupport φ ⊆ points P.dom then P.h (asTest P.dom φ) else 0 := rfl
  rw [e1, e2]
  by_cases hU : tsupport φ ⊆ points U
  · rw [if_pos hU]
    by_cases hP : tsupport φ ⊆ points P.dom
    · have hi : tsupport φ ⊆ points (P.dom ⊓ U) := fun z hz => ⟨hP hz, hU hz⟩
      rw [if_pos hi, if_pos hP, restrictField_apply inf_le_left]
      exact congrArg P.h (congrArg (asTest P.dom) (coe_asTest φ hi))
    · rw [if_neg (fun h => hP (h.trans inf_le_left)), if_neg hP]
  · rw [if_neg hU, if_neg (fun h => hU (h.trans inf_le_right))]

theorem measurable_resP : Measurable fun q : Patch × Window => resP q.1 q.2 := by
  refine measurable_patch_iff.2 ⟨measurable_inf_window.comp
    ((measurable_patch_dom.comp measurable_fst).prodMk measurable_snd), fun φ => ?_⟩
  simp_rw [resP_read]
  exact Measurable.ite ((measurableSet_subset_window φ.hasCompactSupport.isCompact).preimage
    measurable_snd) ((measurable_patch_read φ).comp measurable_fst) measurable_const

/-- A prefix stays in the trace of the curve. -/
theorem trace_prefix {a b : Curve} (h : a.Prefix b) : a.trace ⊆ b.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨t * s, unitInterval.mul_mem ht hs, (IGBlueprint.Lib.N1_1.part_run b ht hs).symm⟩

end Meas

end IGBlueprint.Lib.N2_3
