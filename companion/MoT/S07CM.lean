import MoT.S07CJ
import MoT.S07CL
import MoT.S07BA

/-!
# 7.3, part M: the martingale and optional stopping

* `cut n ζ`: the part of `ζ` before its mass passes `n`;
* `Dat.stop`: `E[E_τ ; G] = E_0 P(G)` for every finite stopping time `τ` and `G ∈ 𝓕_0`, without a bound on the mass of `ζ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE InteractingSLE.Ito
open MoT.S03F1 (kerH pair)
open scoped NNReal

namespace MoT.S07C

/-! ### Cutting `ζ` when its mass passes `n` -/

/-- The mass of `ζ` on `(0,s]`. -/
def mass (ζ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in Ioc 0 s, |ζ x|

/-- `ζ` before its mass passes `n`, and `0` after. -/
def cut (n : ℝ) (ζ : ℝ → ℝ) (s : ℝ) : ℝ := if 0 < s ∧ mass ζ s ≤ n then ζ s else 0

section Cut

variable {ζ : ℝ → ℝ} {n : ℝ}

theorem mass_mono (hζ : Integrable ζ) : Monotone (mass ζ) := fun _ _ h =>
  setIntegral_mono_set hζ.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _) (Ioc_subset_Ioc_right h).eventuallyLE

theorem mass_cont (hζ : Integrable ζ) : ContinuousOn (mass ζ) (Ici 0) := by
  have h := (intervalIntegral.continuous_primitive (fun _ _ => hζ.abs.intervalIntegrable) 0).continuousOn (s := Ici 0)
  exact h.congr fun s hs => (intervalIntegral.integral_of_le hs).symm

theorem mass_le (hζ : Integrable ζ) (s : ℝ) : mass ζ s ≤ ∫ x, |ζ x| :=
  setIntegral_le_integral hζ.abs (Eventually.of_forall fun _ => abs_nonneg _)

theorem cut_eq (hζ : Integrable ζ) (hn : ∫ x, |ζ x| ≤ n) {s : ℝ} (hs : 0 < s) : cut n ζ s = ζ s :=
  if_pos ⟨hs, (mass_le hζ s).trans hn⟩

theorem cut_ind : cut n ζ = {s | 0 < s ∧ mass ζ s ≤ n}.indicator ζ := by
  classical
  funext s; simp only [cut, indicator, mem_ofPred_eq]; congr

theorem cut_set (hζ : Integrable ζ) : MeasurableSet {s | 0 < s ∧ mass ζ s ≤ n} := by
  have : {s | 0 < s ∧ mass ζ s ≤ n} = Ioi 0 ∩ {s | mass ζ s ≤ n} := rfl
  rw [this]
  exact measurableSet_Ioi.inter ((mass_mono hζ).measurable measurableSet_Iic)

theorem cut_int (hζ : Integrable ζ) : Integrable (cut n ζ) := by
  rw [cut_ind]; exact hζ.indicator (cut_set hζ)

theorem cut_mass (hζ : Integrable ζ) (hn : 0 ≤ n) : ∫ x, |cut n ζ x| ≤ n := by
  have e : (fun x => |cut n ζ x|) = {s | 0 < s ∧ mass ζ s ≤ n}.indicator fun x => |ζ x| := by
    funext x; rw [cut_ind]; exact (indicator_comp_of_zero (g := fun y : ℝ => |y|) abs_zero).symm ▸ rfl
  rw [e, integral_indicator (cut_set hζ)]
  have h0 : ∀ x, 0 ≤ |ζ x| := fun x => abs_nonneg _
  let S : Set ℝ := Ici 0 ∩ mass ζ ⁻¹' Iic n
  have hS : IsClosed S := (mass_cont hζ).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨self_mem_Ici, by simpa [mass] using hn⟩
  by_cases hb : BddAbove S
  · have hm := hS.csSup_mem ⟨0, h0S⟩ hb
    refine le_trans ?_ hm.2
    exact setIntegral_mono_set hζ.abs.integrableOn (Eventually.of_forall h0)
      (HasSubset.Subset.eventuallyLE fun s hs => ⟨hs.1, le_csSup hb ⟨hs.1.le, hs.2⟩⟩)
  · have hall : ∀ s, mass ζ s ≤ n := fun s => by
      obtain ⟨u, hu, hsu⟩ := not_bddAbove_iff.1 hb s
      exact (mass_mono hζ hsu.le).trans hu.2
    have hl := intervalIntegral_tendsto_integral_Ioi 0 hζ.abs.integrableOn (tendsto_id (α := ℝ) (x := atTop))
    have h1 : ∫ x in Ioi 0, |ζ x| ≤ n := le_of_tendsto hl (by
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [id, intervalIntegral.integral_of_le hs]; exact hall s)
    exact (setIntegral_mono_set hζ.abs.integrableOn (Eventually.of_forall h0)
      (HasSubset.Subset.eventuallyLE fun s hs => hs.1)).trans h1

end Cut

theorem NN_congr' {W W' ζ ζ' : ℝ → ℝ} {γ r δ t : ℝ} {φ : ℂ → ℝ} (ht : 0 ≤ t) (h : EqOn W W' (Icc 0 t))
    (hζ : EqOn ζ ζ' (Ioc 0 t)) : NN γ r W ζ δ φ t = NN γ r W' ζ' δ φ t := by
  have e := fun s hs => fl_congr (δ := δ) (s := s) h hs ht
  rw [NN, NN, h0, h0, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  simp only [e t le_rfl]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  simp only [dens, h1, h2, e s hs.2, hζ hs]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ → ℝ} {γ r δ : ℝ}

theorem cut_prog {m : MeasurableSpace Ω} {t : ℝ} (n : ℝ) (h : Measurable[m.prod inferInstance] fun p : Ω × ℝ => ζ p.1 (min p.2 t)) :
    Measurable[m.prod inferInstance] fun p : Ω × ℝ => cut n (ζ p.1) (min p.2 t) := by
  have h1 : Measurable fun q : (Ω × ℝ) × ℝ => (Ioc 0 (min q.1.2 t)).indicator (fun x => |ζ q.1.1 (min x t)|) q.2 := by
    have hs : MeasurableSet {q : (Ω × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ min q.1.2 t} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_snd.comp measurable_fst).min measurable_const))
    have hf : Measurable fun q : (Ω × ℝ) × ℝ => |ζ q.1.1 (min q.2 t)| :=
      _root_.measurable_abs.comp (h.comp (f := fun q : (Ω × ℝ) × ℝ => (q.1.1, q.2))
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hf.indicator hs
  have h2 : Measurable fun p : Ω × ℝ => mass (ζ p.1) (min p.2 t) := by
    have h3 := (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    convert h3 using 1
    funext p
    simp only
    rw [integral_indicator measurableSet_Ioc, mass]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp only [min_eq_left (hx.2.trans (min_le_right _ _))]
  exact Measurable.ite ((measurableSet_lt measurable_const (measurable_snd.min measurable_const)).inter
    (measurableSet_le h2 measurable_const)) h measurable_const

namespace Dat

theorem cut (D : Dat 𝓕 P B ζ) (n : ℝ) : Dat 𝓕 P B fun ω => cut n (ζ ω) :=
  ⟨D.bm, D.cont, D.zero, fun t => cut_prog n (D.prog t), fun ω => cut_int (D.int ω)⟩

theorem drv0 (D : Dat 𝓕 P B ζ) (ω : Ω) : drv γ r (pth B ω) (ζ ω) 0 = 0 := by
  simp [drv, pth, D.zero ω]

/-- The normalized exponential. -/
def WW (γ r : ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ → ℝ) (δ : ℝ) (φ : Test hWin) (t : ℝ≥0) (ω : Ω) : ℂ :=
  ((Real.exp (-(pair kerH φ φ) / 2) : ℝ) : ℂ) * EE γ r (drv γ r (pth B ω) (ζ ω)) (ζ ω) δ φ t

variable {φ : Test hWin}

theorem WW_norm (D : Dat 𝓕 P B ζ) (hδ : 0 < δ) (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) (h0 : ∫ z, φ z = 0) (t : ℝ≥0) (ω : Ω) :
    ‖WW γ r B ζ δ φ t ω‖ ≤ 1 := by
  rw [WW, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), EE_norm, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  linarith [AA_le_pair (D.dc r ω) (D.drv0 ω) hδ t.coe_nonneg φ hs h0 (W := drv γ r (pth B ω) (ζ ω))]

theorem WW_cont (D : Dat 𝓕 P B ζ) (hδ : 0 < δ) (ω : Ω) : Continuous fun t => WW γ r B ζ δ φ t ω :=
  continuous_const.mul ((EE_cont (D.dc r ω) hδ φ.continuous φ.hasCompactSupport (D.int ω)).comp NNReal.continuous_coe)

theorem WW_adap (D : Dat 𝓕 P B ζ) (hδ : 0 < δ) : StronglyAdapted 𝓕 (WW γ r B ζ δ φ) := fun t =>
  (Measurable.const_mul (D.meas r hδ φ.continuous t).1 _).stronglyMeasurable

/-- **The exponential is a martingale**, for a drift of bounded mass. -/
theorem mart (D : Dat 𝓕 P B ζ) {K : ℝ} (hK : ∀ ω, ∫ x, |ζ ω x| ≤ K) (hγ : 0 < γ) (hδ : 0 < δ)
    (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) (h0 : ∫ z, φ z = 0) : Martingale (WW γ r B ζ δ φ) 𝓕 P := by
  have hP := D.bm.isProbabilityMeasure'
  have hi : ∀ t, Integrable (WW γ r B ζ δ φ t) P := fun t =>
    Integrable.of_bound ((D.WW_adap hδ t).mono (𝓕.le t)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => D.WW_norm hδ hs h0 t ω)
  refine ⟨D.WW_adap hδ, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi t) (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ?_)
    (D.WW_adap hδ s).aestronglyMeasurable).symm
  have hAm : MeasurableSet A := 𝓕.le s A hA
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) → L (∫ ω in A, (WW γ r B ζ δ φ t ω - WW γ r B ζ δ φ s ω) ∂P) = 0 := by
    intro L hL
    have h1 := D.comp_identity hK hγ r hδ φ.continuous φ.hasCompactSupport hst L hL (ξ := A.indicator fun _ => 1)
      (measurable_const.indicator hA) (fun ω => by unfold indicator; split_ifs <;> simp)
    have hii : Integrable (fun ω => WW γ r B ζ δ φ t ω - WW γ r B ζ δ φ s ω) (P.restrict A) :=
      ((hi t).sub (hi s)).integrableOn
    rw [← L.integral_comp_comm hii, ← integral_indicator hAm]
    have e : (A.indicator fun ω => L (WW γ r B ζ δ φ t ω - WW γ r B ζ δ φ s ω)) = fun ω =>
        Real.exp (-(pair kerH φ φ) / 2) * (A.indicator (fun _ => (1 : ℝ)) ω *
          (L (EE γ r (drv γ r (pth B ω) (ζ ω)) (ζ ω) δ φ t) - L (EE γ r (drv γ r (pth B ω) (ζ ω)) (ζ ω) δ φ s))) := by
      funext ω
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, indicator_of_mem hω, WW, WW, ← mul_sub, ← Complex.real_smul, map_smul, map_sub, one_mul]
        rfl
      · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul, mul_zero]
    rw [e, integral_const_mul, h1, mul_zero]
  have h2 : ∫ ω in A, (WW γ r B ζ δ φ t ω - WW γ r B ζ δ φ s ω) ∂P = 0 :=
    Complex.ext (key Complex.reCLM Complex.abs_re_le_norm) (key Complex.imCLM Complex.abs_im_le_norm)
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at h2
  exact (sub_eq_zero.1 h2).symm

/-- Optional stopping for a drift of bounded mass, at a time bounded by `n`. -/
theorem stop_bdd (D : Dat 𝓕 P B ζ) {K : ℝ} (hK : ∀ ω, ∫ x, |ζ ω x| ≤ K) (hγ : 0 < γ) (hδ : 0 < δ)
    (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) (h0 : ∫ z, φ z = 0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) {n : ℝ≥0} (hn : ∀ ω, τ ω ≤ n) {G : Set Ω}
    (hG : MeasurableSet[𝓕 0] G) :
    AEStronglyMeasurable (fun ω => WW γ r B ζ δ φ (τ ω) ω) P ∧
    ∫ ω in G, WW γ r B ζ δ φ (τ ω) ω ∂P = ∫ ω in G, WW γ r B ζ δ φ 0 ω ∂P := by
  have hP := D.bm.isProbabilityMeasure'
  have hM := D.mart (r := r) hK hγ hδ hs h0
  have hc : ∀ᵐ ω ∂P, Continuous (WW γ r B ζ δ φ · ω) := Eventually.of_forall fun ω => D.WW_cont hδ ω
  have hb : ∀ᵐ ω ∂P, ∀ t, ‖WW γ r B ζ δ φ t ω‖ ≤ 1 := Eventually.of_forall fun ω t => D.WW_norm hδ hs h0 t ω
  have hn' : ∀ ω, ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ n := fun ω => WithTop.coe_le_coe.2 (hn ω)
  have hG' : MeasurableSet[hτ.measurableSpace] G :=
    hτ.le_measurableSpace_of_const_le (fun ω => WithTop.coe_le_coe.2 (zero_le (a := τ ω))) G hG
  constructor
  · have h := (stronglyMeasurable_stoppedValue_of_le
      (hM.1.isStronglyProgressive_of_continuous fun ω => D.WW_cont hδ ω) hτ hn').mono (𝓕.le n)
    exact h.aestronglyMeasurable
  · have h := S07B.setIntegral_bounded hM hc hb hτ hn' hG'
    exact h.trans (hM.setIntegral_eq (zero_le (a := n)) hG).symm

/-- **Optional stopping**, no bound on the mass of `ζ` or on `τ`. -/
theorem stop (D : Dat 𝓕 P B ζ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) (h0 : ∫ z, φ z = 0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) {G : Set Ω} (hG : MeasurableSet[𝓕 0] G) :
    AEStronglyMeasurable (fun ω => WW γ r B ζ δ φ (τ ω) ω) P ∧
    ∫ ω in G, WW γ r B ζ δ φ (τ ω) ω ∂P = ∫ ω in G, WW γ r B ζ δ φ 0 ω ∂P := by
  have hP := D.bm.isProbabilityMeasure'
  let τn : ℕ → Ω → ℝ≥0 := fun n ω => min (τ ω) n
  have hτn : ∀ n, IsStoppingTime 𝓕 fun ω => ((τn n ω : ℝ≥0) : WithTop ℝ≥0) := fun n => by
    have := hτ.min_const (n : ℝ≥0)
    convert this using 1
    funext ω
    exact WithTop.coe_min _ _
  have hst := fun n : ℕ => (D.cut n).stop_bdd (r := r) (fun ω => cut_mass (D.int ω) n.cast_nonneg) hγ hδ hs h0 (hτn n)
    (n := n) (fun ω => min_le_right _ _) hG
  have hz : ∀ (n : ℕ) ω, WW γ r B (fun ω => S07C.cut n (ζ ω)) δ φ 0 ω = WW γ r B ζ δ φ 0 ω := fun n ω => by
    have e0 : EqOn (drv γ r (pth B ω) (S07C.cut n (ζ ω))) (drv γ r (pth B ω) (ζ ω)) (Icc 0 0) := fun s hs => by
      have : s = 0 := le_antisymm hs.2 hs.1
      simp [drv, this]
    simp only [WW, EE, NNReal.coe_zero]
    rw [AA_congr le_rfl e0]
    simp only [NN, intervalIntegral.integral_same, S07C.h0, fl_congr e0 le_rfl le_rfl]
  have hlim : ∀ ω, Tendsto (fun n : ℕ => WW γ r B (fun ω => S07C.cut n (ζ ω)) δ φ (τn n ω) ω) atTop
      (𝓝 (WW γ r B ζ δ φ (τ ω) ω)) := fun ω => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈max (∫ x, |ζ ω x|) (τ ω)⌉₊] with n hn
    have hn1 := (Nat.ceil_le.1 hn)
    have a1 : ∫ x, |ζ ω x| ≤ n := (le_max_left _ _).trans hn1
    have a2 : τn n ω = τ ω := min_eq_left (by exact_mod_cast (le_max_right _ _).trans hn1)
    have e1 : ∀ s, 0 < s → S07C.cut n (ζ ω) s = ζ ω s := fun s hs => cut_eq (D.int ω) a1 hs
    have e2 : EqOn (drv γ r (pth B ω) (ζ ω)) (drv γ r (pth B ω) (S07C.cut n (ζ ω))) (Icc 0 (τ ω)) := fun s hs => by
      simp only [drv]
      congr 2
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx => (e1 x hx.1).symm
    simp only [WW, EE, a2]
    rw [AA_congr (τ ω).coe_nonneg e2]
    rw [NN_congr' (τ ω).coe_nonneg e2 fun s hs => (e1 s hs.1).symm]
  constructor
  · exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hst n).1) (Eventually.of_forall hlim)
  · have hl := tendsto_integral_of_dominated_convergence (μ := P.restrict G) (fun _ => (1 : ℝ))
      (fun n => (hst n).1.restrict) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => (D.cut n).WW_norm hδ hs h0 _ ω) (Eventually.of_forall hlim)
    have e : ∀ n : ℕ, ∫ ω in G, WW γ r B (fun ω => S07C.cut n (ζ ω)) δ φ (τn n ω) ω ∂P = ∫ ω in G, WW γ r B ζ δ φ 0 ω ∂P :=
      fun n => (hst n).2.trans (integral_congr_ae (Eventually.of_forall fun ω => hz n ω))
    simp only [e] at hl
    exact (tendsto_nhds_unique tendsto_const_nhds hl).symm

end Dat

end MoT.S07C
