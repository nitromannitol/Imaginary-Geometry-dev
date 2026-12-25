import MoT.S08IA
import MoT.S08IB
import MoT.Sk07Def
import MoT.S07A
import MoT.S08IC

/-!
# Piece 8i1, part E: the field law on the reverse side

`Sk07.Block` is the recurrent reverse driver up to the inverse local time `T`. Its marked path is stopped at `T` and centered at the
start (`stp (two G U V ω) (T ω)`), known at each time (`measurable_stp`); `FRev_eq_tr`: the reverse map of 7.3 is its transition.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open Anc6 S05M6

/-- Charts which agree on the window give the same field. -/
theorem chg_congr (γ : ℝ) {U V : Window} {f g : ℂ → ℂ} (h : EqOn f g (points V)) (x : Fld U) : chg γ V f x = chg γ V g x := by
  unfold chg
  refine Lib.N21_2Fin.pullAdd_congr_window x h fun z hz => ?_
  have : f =ᶠ[𝓝 z] g := h.eventuallyEq_of_mem (V.isOpen.mem_nhds hz)
  simp only [corr, this.deriv_eq]

/-- A path through the times up to `t`. -/
abbrev Rec (t : ℝ≥0) : Type := Iic t → ℝ × ℝ

def top (t : ℝ≥0) : Iic t := ⟨t, mem_Iic.2 le_rfl⟩

/-- The gap at the last time of the record. -/
def lastGap {t : ℝ≥0} (z : Rec t) : ℝ := (z (top t)).2 - (z (top t)).1

theorem measurable_lastGap {t : ℝ≥0} : Measurable (lastGap (t := t)) :=
  (measurable_snd.comp (measurable_pi_apply _)).sub (measurable_fst.comp (measurable_pi_apply _))

/-- The mean read from the record. -/
def recMean (γ r : ℝ) {t : ℝ≥0} (z : Rec t) : ℂ → ℝ := Frame.half.mean γ r 0 (lastGap z : ℂ)

theorem measurable_recMean (γ r : ℝ) {t : ℝ≥0} (φ : Test hWin) : Measurable fun z : Rec t => ∫ x, recMean γ r z x * φ x := by
  have h1 : Measurable fun p : Rec t × ℂ => recMean γ r p.1 p.2 * φ p.2 := by
    have h2 : Measurable fun p : Rec t × ℂ => ((lastGap p.1 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (measurable_lastGap.comp measurable_fst)
    have h3 : Measurable fun p : Rec t × ℂ => p.2 := measurable_snd
    have h4 : Measurable fun p : Rec t × ℂ => φ p.2 := φ.continuous.measurable.comp measurable_snd
    unfold recMean Frame.mean
    simp only [sub_zero]
    exact (((Real.measurable_log.comp h3.norm).const_mul _).sub ((Real.measurable_log.comp (h3.sub h2).norm).const_mul _)).mul h4
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- With both marks at `0` and `r = w + 2` the mean is that of the chord. -/
theorem mean_zero (γ w : ℝ) : Frame.half.mean γ (w + 2) 0 ((0 : ℝ) : ℂ) = fun z => -(w / γ) * Real.log ‖z‖ := by
  funext z
  simp only [Frame.mean, Complex.ofReal_zero, sub_zero]; ring

section Indep

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A field which is independent of `𝒟` is free given `𝒟`, if its law is that of a free field plus a deterministic mean. -/
theorem free_of_indep [IsProbabilityMeasure P] (hle : 𝒟 ≤ mΩ) {U : Window} {K : ℂ → ℂ → ℝ} {m : ℂ → ℝ} {y : Ω → Fld U}
    (hy : AEMeasurable y P) (hi : Indep (MeasurableSpace.comap y inferInstance) 𝒟 P)
    (hc : ∀ φ : Test U, ∫ z, φ z = 0 → ∫ g, cis (g φ) ∂(P.map y) = charGaussian (∫ z, m z * φ z) (S03F1.pair K φ φ)) :
    FreeGiven 𝒟 P U K (fun _ => m) y := by
  refine of_set hle MeasurableSet.univ hy.restrict (fun φ => measurable_const) fun φ hφ A hA _ => ?_
  have h1 : (P.restrict A).map y = P A • P.map y := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply_of_aemeasurable hy.restrict hB, Measure.restrict_apply₀' (hle _ hA).nullMeasurableSet, Measure.smul_apply,
      Measure.map_apply_of_aemeasurable hy hB, smul_eq_mul, mul_comm]
    exact (Indep_iff _ _ _).1 hi _ _ ⟨B, hB, rfl⟩ hA
  have hcm : ∀ μ : Measure (Fld U), AEStronglyMeasurable (fun g : Fld U => cis (g φ)) μ := fun μ =>
    (measurable_cis.comp (S03F1.measurable_eval φ)).aestronglyMeasurable
  rw [setIntegral_const, ← hc φ hφ, ← integral_map hy.restrict (hcm _), h1, integral_smul_measure]
  rfl

end Indep

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

section Block

variable {γ w : ℝ} {u : ℝ≥0} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {B U V : ℝ≥0 → Ω → ℝ} {ℓ : Ω → ℝ≥0 → ℝ≥0} {T : Ω → ℝ≥0}

/-- The good paths. -/
structure GoodRev (U V : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) (ω : Ω) : Prop where
  contU : Continuous (U · ω)
  contV : Continuous (V · ω)
  zeroU : U 0 ω = 0
  zeroV : V 0 ω = 0
  stop : V (T ω) ω = U (T ω) ω

theorem continuous_of_all {f : ℝ≥0 → ℝ} (h : ∀ N : ℕ, ContinuousOn (fun t : ℝ => f t.toNNReal) (Icc 0 (N : ℝ))) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  have h1 : ContinuousWithinAt (fun t : ℝ => f t.toNNReal) (Icc 0 (N : ℝ)) (t : ℝ) := h N _ ⟨t.coe_nonneg, hN.le⟩
  have h2 : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝 t) (𝓝[Icc 0 (N : ℝ)] (t : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.tendsto t, ?_⟩
    filter_upwards [(NNReal.continuous_coe.tendsto t).eventually (gt_mem_nhds hN)] with s hs using ⟨s.coe_nonneg, le_of_lt hs⟩
  have h3 := h1.tendsto.comp h2
  simpa [Function.comp_def, ContinuousAt] using h3

theorem ae_goodRev (h : Sk07.Block γ w u P 𝓕 B U V ℓ T) : ∀ᵐ ω ∂P, GoodRev U V T ω := by
  filter_upwards [ae_all_iff.2 fun N : ℕ => (h.driver N).marked, h.start, h.clock, h.label] with ω h1 h2 h3 h4
  have h5 := (invR_spec h3.1 u).2
  exact ⟨continuous_of_all fun N => (h1 N).contU, continuous_of_all fun N => (h1 N).contV, h2.1, h2.2, by rw [h4]; exact h5⟩

/-- The path `(U, V)` on a good event, zero elsewhere. -/
def two (G : Set Ω) (U V : ℝ≥0 → Ω → ℝ) (ω : Ω) : C(ℝ≥0, ℝ × ℝ) :=
  if h : ω ∈ G ∧ Continuous (U · ω) ∧ Continuous (V · ω) then ⟨fun t => (U t ω, V t ω), h.2.1.prodMk h.2.2⟩ else 0

/-- The marked path stopped at `τ`, centered at the start. -/
def stp (p : C(ℝ≥0, ℝ × ℝ)) (τ : ℝ≥0) : C(ℝ≥0, ℝ × ℝ) :=
  ⟨fun s => ((p (min s τ)).1 - (p 0).1, (p (min s τ)).2 - (p 0).1), by
    have h : Continuous fun s => p (min s τ) := p.continuous.comp (continuous_id.min continuous_const)
    exact ((continuous_fst.comp h).sub continuous_const).prodMk ((continuous_snd.comp h).sub continuous_const)⟩

theorem two_apply {G : Set Ω} (hG : ∀ ω ∈ G, GoodRev U V T ω) (s : ℝ≥0) :
    (fun ω => two G U V ω s) = G.indicator fun ω => (U s ω, V s ω) := by
  funext ω
  by_cases h : ω ∈ G
  · rw [indicator_of_mem h, two, dite_eq_left ⟨h, (hG ω h).contU, (hG ω h).contV⟩]; rfl
  · rw [indicator_of_notMem h, two, dite_eq_right fun h' => h h'.1]; rfl

/-- The stopped path at the time `s` is known at the time `s`. -/
theorem measurable_stp {G : Set Ω} (hG : ∀ ω ∈ G, GoodRev U V T ω) (hG0 : MeasurableSet[𝓕 0] G) (hU : ∀ t, Measurable[𝓕 t] (U t))
    (hV : ∀ t, Measurable[𝓕 t] (V t)) (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) (s : ℝ≥0) :
    Measurable[𝓕 s] fun ω => stp (two G U V ω) (T ω) s := by
  let _ : MeasurableSpace Ω := 𝓕 s
  have h1 : ∀ r ≤ s, Measurable fun ω => two G U V ω r := fun r hr => by
    rw [two_apply hG]
    exact (((hU r).mono (𝓕.mono hr) le_rfl).prodMk ((hV r).mono (𝓕.mono hr) le_rfl)).indicator (𝓕.mono bot_le _ hG0)
  have h2 : Measurable fun ω => min s (T ω) := by
    refine measurable_of_Iic fun r => ?_
    rcases le_or_gt s r with hr | hr
    · convert MeasurableSet.univ using 1
      ext ω; simp [hr]
    · have h3 := 𝓕.mono hr.le _ (hT r)
      convert h3 using 1
      ext ω
      simp only [mem_preimage, mem_Iic, min_le_iff, hr.not_ge, false_or, mem_ofPred_eq]
      exact WithTop.coe_le_coe.symm
  let q : Ω → C(ℝ≥0, ℝ × ℝ) := fun ω => ⟨fun r => two G U V ω (min r s), (two G U V ω).continuous.comp (continuous_id.min continuous_const)⟩
  have h3 : Measurable fun ω => q ω (min s (T ω)) := S08F.measurable_at (p := q) (fun r => h1 (min r s) (min_le_right r s)) h2
  have h4 : (fun ω => q ω (min s (T ω))) = fun ω => two G U V ω (min s (T ω)) := by
    funext ω; show two G U V ω (min (min s (T ω)) s) = _; rw [min_eq_left (min_le_left _ _)]
  rw [h4] at h3
  exact ((measurable_fst.comp h3).sub (measurable_fst.comp (h1 0 bot_le))).prodMk ((measurable_snd.comp h3).sub (measurable_fst.comp (h1 0 bot_le)))

theorem stp_two {G : Set Ω} {ω : Ω} (hω : ω ∈ G) (h : GoodRev U V T ω) (s : ℝ≥0) :
    stp (two G U V ω) (T ω) s = (U (min s (T ω)) ω, V (min s (T ω)) ω) := by
  have e : ∀ r, two G U V ω r = (U r ω, V r ω) := fun r => by rw [two, dite_eq_left ⟨hω, h.contU, h.contV⟩]; rfl
  show ((two G U V ω (min s (T ω))).1 - (two G U V ω 0).1, (two G U V ω (min s (T ω))).2 - (two G U V ω 0).1) = _
  rw [e, e, h.zeroU, sub_zero, sub_zero]

/-- The reverse map of 7.3 is the transition of the stopped path. -/
theorem FRev_eq_tr {G : Set Ω} {ω : Ω} (hω : ω ∈ G) (h : GoodRev U V T ω) {t : ℝ≥0} (ht : t ≤ T ω) :
    EqOn (S07A.FRev (fun r => U r.toNNReal ω) t (T ω)) (tr (stp (two G U V ω) (T ω)) t (T ω)) (points hWin) := by
  intro z hz
  have hc : ContinuousOn (fun r : ℝ => U r.toNNReal ω) (Icc 0 (T ω : ℝ)) := (h.contU.comp continuous_real_toNNReal).continuousOn
  have ht' : (t : ℝ) ≤ T ω := NNReal.coe_le_coe.2 ht
  obtain ⟨h1, h2, -, -, -, h3⟩ := S07A.reverse_is_inverse hc t.coe_nonneg ht' le_rfl
  rw [← h3 hz]
  unfold tr
  rw [NNReal.coe_sub ht]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (T ω - t) := ⟨le_rfl, sub_nonneg.2 ht'⟩
  refine InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc h1 (continuous_bk' _ _) ?_ (bk_zero' _ _) (sub_nonneg.2 ht') (fun r hr => ?_) hz
  · rw [h2 0 h0, sub_zero, sub_self]
  · rw [h2 r hr]
    show _ = bk _ _ r.toNNReal
    unfold bk
    have e : ((T ω : ℝ) - r).toNNReal = T ω - r.toNNReal := by
      refine NNReal.eq ?_
      rw [Real.coe_toNNReal _ (by have := hr.2; have := t.coe_nonneg; linarith), NNReal.coe_sub, Real.coe_toNNReal _ hr.1]
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; have := hr.2; have := t.coe_nonneg; linarith
    rw [stp_two hω h, stp_two hω h, min_self, min_eq_left tsub_le_self]
    simp only [Real.toNNReal_coe, e]

end Block

end MoT.S08I
