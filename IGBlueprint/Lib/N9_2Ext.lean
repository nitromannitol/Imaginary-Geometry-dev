import IGBlueprint.Lib.N9_2Koebe
import QuantumZipper.Proofs.Loewner.RealLine
import QuantumZipper.Proofs.Loewner.ReverseHolo

/-!
# Node 9.2: the inverse Loewner map up to an unswallowed real interval

Loewner input of the Koebe step (IG.tex 3594-3597). The inverse of the forward map at time `T` is
the reverse flow driven by the time-reversed increment (Leo's `fwdMapInv_eq_revMap_timeRev`). We
extend the reverse map `revMap V T` from `ℍ` to the real line by the real reverse flow
(`ext V T`), and show, for a real point `a` all of whose real neighbours in `B(a, r)` are not hit
by time `T`:

* `ext V T` is continuous on `ℍ̄ ∩ B(a, r)` (`continuousOn_ext`), from the Gronwall bound
  `‖v_t - u_t‖ ≤ ‖z - a‖ e^{8T/c²}` for the complex flow from `z ∈ ℍ` near `a`
  (`norm_revSol_sub_le`, the bound of Leo's `norm_revSol_sub_realSol_le` for general `z`);
* the hypotheses of `N9_2Koebe.koebe_boundary` hold, and the derivative of the reflection at `a`
  is `exp ∫₀ᵀ 2/u_s²` (`deriv_eq`). Hence (`koebe_rev`)
  `c₀ r exp(∫₀ᵀ 2/u_s² ds) ≤ dist(u_T, K)` for every `K ⊆ ℍ̄` avoiding the image of
  `ℍ̄ ∩ B(a, r)`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory Complex intervalIntegral
open QuantumZipper (H Hbar IsReverseSol revMap IsRealRevSol realRevMap)

namespace IGBlueprint.Lib.N9_2Ext

/-- The reverse map on `ℍ`, extended to the real line by the real reverse flow. -/
def ext (V : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then revMap V T z else (realRevMap V T z.re : ℂ)

theorem ext_of_pos {V : ℝ → ℝ} {T : ℝ} {z : ℂ} (hz : 0 < z.im) : ext V T z = revMap V T z := by
  simp [ext, hz]

theorem ext_of_nonpos {V : ℝ → ℝ} {T : ℝ} {z : ℂ} (hz : z.im ≤ 0) :
    ext V T z = (realRevMap V T z.re : ℂ) := by
  simp [ext, not_lt.2 hz]

/-- The Gronwall constant. -/
def E (T c : ℝ) : ℝ := Real.exp (2 * T / (c / 2) ^ 2)

theorem E_pos (T c : ℝ) : 0 < E T c := Real.exp_pos _

/-- The complex reverse flow from `z ∈ ℍ` stays close to the real flow from `x`. -/
theorem norm_revSol_sub_le {V : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℝ} (hT : 0 ≤ T)
    (h : IsRealRevSol V x T u) {c : ℝ} (hc : 0 < c) (hcu : ∀ t ∈ Icc (0 : ℝ) T, c ≤ |u t|)
    {z : ℂ} (hsmall : ‖z - x‖ * E T c < c / 2) {v : ℝ → ℂ} (hv : IsReverseSol V z T v) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖v t - u t‖ ≤ ‖z - x‖ * E T c := by
  set δ := ‖z - x‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hv0 : v 0 = z - V 0 := by
    have := (hv.2 0 ⟨le_rfl, hT⟩).2
    rw [this, integral_same, sub_zero]
  have hdiff0 : ‖v 0 - (u 0 : ℂ)‖ = δ := by
    rw [hv0, QuantumZipper.RealLine.isRealRevSol_zero h hT, hδ]
    push_cast
    congr 1
    ring
  have step1 : ∀ t ∈ Icc (0 : ℝ) T, (∀ s ∈ Ico (0 : ℝ) t, ‖v s - u s‖ < c / 2) →
      ‖v t - u t‖ ≤ δ * E T c := by
    intro t ht hs
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hg := QuantumZipper.RealLine.norm_sub_le_of_revField (W := V) (T := t)
      (by positivity : 0 < c / 2) ht.1 (u₁ := v) (u₂ := fun s => (u s : ℂ))
      (fun s hs' => (QuantumZipper.isReverseSol_hasDerivWithinAt V _ T hv (hsub hs')).mono hsub)
      (fun s hs' =>
        (QuantumZipper.RealLine.isRealRevSol_hasDerivWithinAt_ofReal h (hsub hs')).mono hsub)
      (fun s hs' => by
        have hsT : s ∈ Icc (0 : ℝ) T := hsub (Ico_subset_Icc_self hs')
        have h1 := hcu s hsT
        have h2 := hs s hs'
        have h3 : ‖(u s : ℂ)‖ = |u s| := by rw [Complex.norm_real, Real.norm_eq_abs]
        have h4 : ‖(u s : ℂ)‖ ≤ ‖v s‖ + ‖v s - u s‖ := by
          have := norm_sub_le (v s) (v s - u s)
          rwa [sub_sub_cancel] at this
        constructor <;> linarith)
    rw [hdiff0] at hg
    refine le_trans hg (mul_le_mul_of_nonneg_left ?_ hδ0)
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith [ht.2]) (by positivity))
  set A := Icc (0 : ℝ) T ∩ (fun t => ‖v t - u t‖) ⁻¹' Ici (c / 2) with hA
  have hAclosed : IsClosed A :=
    (continuous_norm.comp_continuousOn
      (hv.1.sub (continuous_ofReal.comp_continuousOn h.1))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hAempty : A = ∅ := by
    by_contra hne
    have hne' : A.Nonempty := nonempty_iff_ne_empty.2 hne
    have hbdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
    have hmem := hAclosed.csInf_mem hne' hbdd
    have hlt : ∀ s ∈ Ico (0 : ℝ) (sInf A), ‖v s - u s‖ < c / 2 := by
      intro s hs
      by_contra hge
      push_neg at hge
      have hsA : s ∈ A := ⟨⟨hs.1, le_trans hs.2.le hmem.1.2⟩, hge⟩
      have := csInf_le hbdd hsA
      linarith [hs.2]
    have := step1 _ hmem.1 hlt
    have h2 : c / 2 ≤ ‖v (sInf A) - u (sInf A)‖ := hmem.2
    linarith
  intro t ht
  refine step1 t ht (fun s hs => ?_)
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2.le ht.2⟩
  by_contra hge
  push_neg at hge
  have : s ∈ A := ⟨hsT, hge⟩
  rw [hAempty] at this
  exact this

/-- The reverse map at time `s ≤ T` from `z ∈ ℍ` near `x`. -/
theorem norm_revMap_sub_le {V : ℝ → ℝ} (hV : Continuous V) {x T : ℝ} {u : ℝ → ℝ} (hT : 0 ≤ T)
    (h : IsRealRevSol V x T u) {c : ℝ} (hc : 0 < c) (hcu : ∀ t ∈ Icc (0 : ℝ) T, c ≤ |u t|)
    {z : ℂ} (hz : 0 < z.im) (hsmall : ‖z - x‖ * E T c < c / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ‖revMap V s z - u s‖ ≤ ‖z - x‖ * E T c := by
  obtain ⟨v, hv⟩ := QuantumZipper.exists_isReverseSol V hV z hz T hT
  rw [QuantumZipper.revMap_eq V hV z hs.1 hs.2 hv]
  exact norm_revSol_sub_le hT h hc hcu hsmall hv s hs

/-- The extended map near a real point that is not hit. -/
theorem norm_ext_sub_le {V : ℝ → ℝ} (hV : Continuous V) {x T : ℝ} {u : ℝ → ℝ} (hT : 0 ≤ T)
    (h : IsRealRevSol V x T u) {c : ℝ} (hc : 0 < c) (hcu : ∀ t ∈ Icc (0 : ℝ) T, c ≤ |u t|)
    {z : ℂ} (hz : 0 ≤ z.im) (hzr : z.im = 0 → ∃ u', IsRealRevSol V z.re T u')
    (hsmall : ‖z - x‖ * E T c < c / 2) :
    ‖ext V T z - u T‖ ≤ ‖z - x‖ * E T c := by
  rcases hz.lt_or_eq with hz | hz
  · rw [ext_of_pos hz]
    exact norm_revMap_sub_le hV hT h hc hcu hz hsmall ⟨hT, le_rfl⟩
  · obtain ⟨u', hu'⟩ := hzr hz.symm
    rw [ext_of_nonpos hz.symm.le, QuantumZipper.RealLine.realRevMap_eq hV hu' hT le_rfl]
    have hzre : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz])
    have hlim := QuantumZipper.RealLine.tendsto_revMap_of_isRealRevSol hV hu' ⟨hT, le_rfl⟩
    rw [← hzre] at hsmall ⊢
    have hg : Tendsto (fun y : ℝ => ‖((z.re : ℂ) + y * I) - x‖ * E T c) (𝓝[>] 0)
        (𝓝 (‖(z.re : ℂ) - x‖ * E T c)) := by
      have hc' : Continuous fun y : ℝ => ‖((z.re : ℂ) + y * I) - x‖ * E T c := by fun_prop
      have := hc'.tendsto 0
      simp only [ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ y : ℝ in 𝓝[>] 0,
        ‖revMap V T ((z.re : ℂ) + y * I) - u T‖ ≤ ‖((z.re : ℂ) + y * I) - x‖ * E T c := by
      filter_upwards [hg.eventually (gt_mem_nhds hsmall), self_mem_nhdsWithin] with y hy hy0
      have hy0' : (0 : ℝ) < y := hy0
      have him : 0 < ((z.re : ℂ) + y * I).im := by simpa using hy0'
      exact norm_revMap_sub_le hV hT h hc hcu him hy ⟨hT, le_rfl⟩
    exact le_of_tendsto_of_tendsto ((hlim.sub tendsto_const_nhds).norm) hg hev

/-- **Continuity up to the unswallowed real interval.** -/
theorem continuousOn_ext {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ} (hT : 0 ≤ T) {a r : ℝ}
    (hunhit : ∀ b : ℝ, (b : ℂ) ∈ ball (a : ℂ) r → ∃ u, IsRealRevSol V b T u) :
    ContinuousOn (ext V T) (Hbar ∩ ball (a : ℂ) r) := by
  intro z hz
  rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with hzp | hz0
  · have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
    have heq : ext V T =ᶠ[𝓝 z] revMap V T := by
      filter_upwards [hopen.mem_nhds hzp] with w hw
      exact ext_of_pos hw
    exact ((QuantumZipper.hasDerivAt_revMap V hV hT hzp).continuousAt.congr
      heq.symm).continuousWithinAt
  · have hzre : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
    obtain ⟨u, hu⟩ := hunhit z.re (by rw [hzre]; exact hz.2)
    obtain ⟨c, hc, hcu⟩ := QuantumZipper.RealLine.exists_pos_le_abs_isRealRevSol hu hT
    have hval : ext V T z = u T := by
      rw [ext_of_nonpos hz0.symm.le, QuantumZipper.RealLine.realRevMap_eq hV hu hT le_rfl]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hE := E_pos T c
    refine ⟨min (c / 2 / E T c) (ε / E T c), by positivity, fun w hw hwz => ?_⟩
    have hwz' : ‖w - (z.re : ℂ)‖ < min (c / 2 / E T c) (ε / E T c) := by
      rwa [hzre, ← dist_eq_norm]
    have h1 : ‖w - (z.re : ℂ)‖ * E T c < c / 2 := by
      have := (lt_min_iff.1 hwz').1
      rwa [lt_div_iff₀ hE] at this
    have h2 : ‖w - (z.re : ℂ)‖ * E T c < ε := by
      have := (lt_min_iff.1 hwz').2
      rwa [lt_div_iff₀ hE] at this
    have hwr : w.im = 0 → ∃ u', IsRealRevSol V w.re T u' := fun hw0 => by
      have hwre : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hw0])
      exact hunhit w.re (by rw [hwre]; exact hw.2)
    have := norm_ext_sub_le hV hT hu hc hcu hw.1 hwr h1
    rw [dist_eq_norm, hval]
    linarith

/-! ### The derivative of the reflection at the real point -/

/-- The integrand of the logarithmic derivative. -/
theorem tendsto_integral {V : ℝ → ℝ} (hV : Continuous V) {a T : ℝ} {u : ℝ → ℝ} (hT : 0 ≤ T)
    (h : IsRealRevSol V a T u) :
    Tendsto (fun y : ℝ => ∫ s in (0 : ℝ)..T, 2 / (revMap V s ((a : ℂ) + y * I)) ^ 2) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..T, 2 / ((u s : ℂ)) ^ 2)) := by
  obtain ⟨c, hc, hcu⟩ := QuantumZipper.RealLine.exists_pos_le_abs_isRealRevSol h hT
  have hE := E_pos T c
  have hg : Tendsto (fun y : ℝ => ‖((a : ℂ) + y * I) - a‖ * E T c) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous fun y : ℝ => ‖((a : ℂ) + y * I) - a‖ * E T c := by fun_prop
    have := hc'.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero, sub_self, norm_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ ‖((a : ℂ) + y * I) - a‖ * E T c < c / 2 := by
    filter_upwards [hg.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c / 2)),
      self_mem_nhdsWithin] with y hy hy0
    exact ⟨hy0, hy⟩
  have him : ∀ y : ℝ, 0 < y → 0 < ((a : ℂ) + y * I).im := fun y hy => by simpa using hy
  have hcl : ∀ y : ℝ, 0 < y → ‖((a : ℂ) + y * I) - a‖ * E T c < c / 2 →
      ∀ s ∈ Icc (0 : ℝ) T, c / 2 ≤ ‖revMap V s ((a : ℂ) + y * I)‖ := by
    intro y hy hys s hs
    have h1 := norm_revMap_sub_le hV hT h hc hcu (him y hy) hys hs
    have h2 := hcu s hs
    have h3 : ‖(u s : ℂ)‖ = |u s| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h4 := norm_sub_norm_le (u s : ℂ) (revMap V s ((a : ℂ) + y * I))
    rw [norm_sub_rev] at h4
    linarith
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 / (c / 2) ^ 2) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hsmall] with y hy
    have hcont : ContinuousOn (fun s => 2 / (revMap V s ((a : ℂ) + y * I)) ^ 2) (Icc 0 T) :=
      continuousOn_const.div ((QuantumZipper.continuousOn_revMap_time V hV (him y hy.1) hT).pow 2)
        fun s hs => pow_ne_zero 2
          (QuantumZipper.revMap_ne_zero_of_im hV (him y hy.1) hs.1)
    rw [uIoc_of_le hT]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hsmall] with y hy
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hT] at hs
    have h1 := hcl y hy.1 hy.2 s (Ioc_subset_Icc_self hs)
    have h2 : (0 : ℝ) < c / 2 := by positivity
    rw [norm_div, norm_pow, Complex.norm_two]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (pow_le_pow_left₀ h2.le h1 2)
  · refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hT] at hs
    have hs' : s ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self hs
    have hus : (u s : ℂ) ≠ 0 := by
      have := hcu s hs'
      intro h0
      rw [Complex.ofReal_eq_zero] at h0
      rw [h0, abs_zero] at this
      linarith
    have hconv : Tendsto (fun y : ℝ => revMap V s ((a : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (u s : ℂ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
      filter_upwards [hsmall] with y hy
      exact norm_revMap_sub_le hV hT h hc hcu (him y hy.1) hy.2 hs'
    exact tendsto_const_nhds.div (hconv.pow 2) (pow_ne_zero 2 hus)

theorem isOpen_H : IsOpen H := by
  show IsOpen {z : ℂ | 0 < z.im}
  exact isOpen_lt continuous_const continuous_im

/-- **The derivative of the reflection at the real point.** -/
theorem deriv_eq {V : ℝ → ℝ} (hV : Continuous V) {T a r : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    {u : ℝ → ℝ} (h : IsRealRevSol V a T u) {G : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ G (ball (a : ℂ) r)) (hEq : EqOn G (ext V T) (Hbar ∩ ball (a : ℂ) r)) :
    deriv G a = Complex.exp (∫ s in (0 : ℝ)..T, 2 / ((u s : ℂ)) ^ 2) := by
  have hderH : ∀ w ∈ H ∩ ball (a : ℂ) r,
      deriv G w = Complex.exp (∫ s in (0 : ℝ)..T, 2 / (revMap V s w) ^ 2) := by
    intro w hw
    have heq : G =ᶠ[𝓝 w] revMap V T := by
      filter_upwards [(isOpen_H.inter isOpen_ball).mem_nhds hw] with w' hw'
      have hw'0 : (0 : ℝ) < w'.im := hw'.1
      rw [hEq ⟨show (0 : ℝ) ≤ w'.im from hw'0.le, hw'.2⟩, ext_of_pos hw'0]
    rw [heq.deriv_eq]
    exact QuantumZipper.deriv_revMap V hV hT hw.1
  have hcont : ContinuousAt (deriv G) a :=
    ((hGd.analyticOnNhd isOpen_ball).deriv.continuousOn).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hpath : Tendsto (fun y : ℝ => (a : ℂ) + y * I) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    have hc : Continuous fun y : ℝ => (a : ℂ) + y * I := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have h1 : Tendsto (fun y : ℝ => deriv G ((a : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (deriv G a)) :=
    hcont.tendsto.comp hpath
  have h2 : Tendsto (fun y : ℝ => deriv G ((a : ℂ) + y * I)) (𝓝[>] 0)
      (𝓝 (Complex.exp (∫ s in (0 : ℝ)..T, 2 / ((u s : ℂ)) ^ 2))) := by
    refine ((Complex.continuous_exp.tendsto _).comp (tendsto_integral hV hT h)).congr' ?_
    filter_upwards [hpath.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)),
      self_mem_nhdsWithin] with y hy hy0
    have hy0' : (0 : ℝ) < y := hy0
    have hyH : (a : ℂ) + y * I ∈ H := by
      show (0 : ℝ) < ((a : ℂ) + y * I).im
      simpa using hy0'
    exact (hderH _ ⟨hyH, hy⟩).symm
  exact tendsto_nhds_unique h1 h2

/-- **The Koebe step for the reverse flow at a real point.** -/
theorem koebe_rev {V : ℝ → ℝ} (hV : Continuous V) {T a r : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (hunhit : ∀ b : ℝ, (b : ℂ) ∈ ball (a : ℂ) r → ∃ u, IsRealRevSol V b T u)
    {u : ℝ → ℝ} (h : IsRealRevSol V a T u) {K : Set ℂ} (hKne : K.Nonempty)
    (hKH : ∀ w ∈ K, 0 ≤ w.im) (hK : ∀ z ∈ Hbar ∩ ball (a : ℂ) r, ext V T z ∉ K) :
    QuantumZipper.CA.Koebe.koebeCovConst * r * Real.exp (∫ s in (0 : ℝ)..T, 2 / (u s) ^ 2) ≤
      infDist (u T : ℂ) K := by
  have hd : DifferentiableOn ℂ (ext V T) (H ∩ ball (a : ℂ) r) :=
    ((QuantumZipper.differentiableOn_revMap V hV hT).mono inter_subset_left).congr
      fun w hw => ext_of_pos hw.1
  have hreal : ∀ z ∈ ball (a : ℂ) r, z.im = 0 → (ext V T z).im = 0 := fun z _ hz => by
    rw [ext_of_nonpos hz.le]
    simp
  have hmapH : MapsTo (ext V T) (H ∩ ball (a : ℂ) r) H := fun z hz => by
    have hz0 : (0 : ℝ) < z.im := hz.1
    rw [ext_of_pos hz0]
    show (0 : ℝ) < (revMap V T z).im
    exact lt_of_lt_of_le hz0 (QuantumZipper.im_le_im_revMap V hV z hz0 hT)
  have hinjH : InjOn (ext V T) (H ∩ ball (a : ℂ) r) := fun z hz w hw hzw => by
    rw [ext_of_pos hz.1, ext_of_pos hw.1] at hzw
    exact QuantumZipper.injOn_revMap V hV hT hz.1 hw.1 hzw
  have hinjR : InjOn (ext V T) {z | z ∈ ball (a : ℂ) r ∧ z.im = 0} := by
    intro z hz w hw hzw
    rw [ext_of_nonpos hz.2.le, ext_of_nonpos hw.2.le, Complex.ofReal_inj] at hzw
    have hzre : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz.2])
    have hwre : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hw.2])
    have hzm := hunhit z.re (by rw [hzre]; exact hz.1)
    have hwm := hunhit w.re (by rw [hwre]; exact hw.1)
    have e := (QuantumZipper.RealLine.strictMonoOn_realRevMap hV hT).injOn hzm hwm hzw
    rw [← hzre, ← hwre, e]
  have hK' : ∀ z ∈ Hbar ∩ ball (a : ℂ) r, ext V T z ∉ K := hK
  obtain ⟨G, hGd, hEq, hbound⟩ := N9_2Koebe.koebe_boundary hr hd (continuousOn_ext hV hT hunhit)
    hreal hmapH hinjH hinjR hKne hKH hK'
  rw [deriv_eq hV hT hr h hGd hEq] at hbound
  have hI : (∫ s in (0 : ℝ)..T, 2 / ((u s : ℂ)) ^ 2) =
      ((∫ s in (0 : ℝ)..T, 2 / (u s) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    push_cast
    rfl
  have ha : ext V T a = u T := by
    rw [ext_of_nonpos (by simp), Complex.ofReal_re,
      QuantumZipper.RealLine.realRevMap_eq hV h hT le_rfl]
  rw [hI, Complex.norm_exp_ofReal, ha] at hbound
  exact hbound

/-! ### Forward quantities -/

/-- The time-reversed increment of a driving function. -/
def rev (W : ℝ → ℝ) (t : ℝ) : ℝ → ℝ := fun s => W (t - s) - W t

theorem continuous_rev {W : ℝ → ℝ} (hW : Continuous W) (t : ℝ) : Continuous (rev W t) :=
  (hW.comp (continuous_const.sub continuous_id)).sub continuous_const

/-- A real forward solution read backwards is a real reverse solution for the time-reversed
increment, started at its final value. -/
theorem isRealRevSol_timeRev {W : ℝ → ℝ} {x t : ℝ} {uf : ℝ → ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn uf (Icc 0 t))
    (hsol : ∀ s ∈ Icc (0 : ℝ) t, uf s ≠ 0 ∧ uf s = x - W s + ∫ r in (0 : ℝ)..s, 2 / uf r) :
    IsRealRevSol (rev W t) (uf t) t (fun s => uf (t - s)) := by
  have hmaps : MapsTo (fun s : ℝ => t - s) (Icc 0 t) (Icc 0 t) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg : ContinuousOn (fun r => 2 / uf r) (Icc 0 t) :=
    continuousOn_const.div hc fun r hr => (hsol r hr).1
  have hint : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) t → b ∈ Icc (0 : ℝ) t →
      IntervalIntegrable (fun r => 2 / uf r) volume a b := fun a b ha hb =>
    (hg.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  refine ⟨hc.comp (continuous_const.sub continuous_id).continuousOn hmaps, fun s hs => ?_⟩
  have hts : t - s ∈ Icc (0 : ℝ) t := hmaps hs
  refine ⟨(hsol (t - s) hts).1, ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have htt : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have hcomp : (∫ r in (0 : ℝ)..s, 2 / uf (t - r)) = ∫ r in (t - s)..t, 2 / uf r := by
    rw [intervalIntegral.integral_comp_sub_left (fun r => 2 / uf r), sub_zero]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 (t - s) h0 hts)
    (hint (t - s) t hts htt)
  have e1 := (hsol t htt).2
  have e2 := (hsol (t - s) hts).2
  show uf (t - s) = uf t - (W (t - s) - W t) - ∫ r in (0 : ℝ)..s, 2 / uf (t - r)
  rw [hcomp]
  linarith

/-- **The Koebe step in forward quantities.** For a real forward solution `uf` from `x` on
`[0, t]` (so `g_t(x) - W_t = uf t` and `g_t'(x) = exp (-∫ 2/uf²)`), and `r > 0` such that the
real points of `B(uf t, r)` are not hit by the reverse flow of `rev W t`:
`c₀ r / g_t'(x) ≤ dist(x, K)` for every `K ⊆ ℍ̄` avoiding the extended inverse on
`ℍ̄ ∩ B(uf t, r)`. -/
theorem koebe_fwd {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {x t r : ℝ} {uf : ℝ → ℝ}
    (ht : 0 ≤ t) (hr : 0 < r) (hc : ContinuousOn uf (Icc 0 t))
    (hsol : ∀ s ∈ Icc (0 : ℝ) t, uf s ≠ 0 ∧ uf s = x - W s + ∫ r in (0 : ℝ)..s, 2 / uf r)
    (hunhit : ∀ b : ℝ, (b : ℂ) ∈ ball ((uf t : ℝ) : ℂ) r → ∃ u, IsRealRevSol (rev W t) b t u)
    {K : Set ℂ} (hKne : K.Nonempty) (hKH : ∀ w ∈ K, 0 ≤ w.im)
    (hK : ∀ z ∈ Hbar ∩ ball ((uf t : ℝ) : ℂ) r, ext (rev W t) t z ∉ K) :
    QuantumZipper.CA.Koebe.koebeCovConst * r * Real.exp (∫ s in (0 : ℝ)..t, 2 / (uf s) ^ 2) ≤
      infDist (x : ℂ) K := by
  have h := isRealRevSol_timeRev ht hc hsol
  have hk := koebe_rev (continuous_rev hW t) ht hr hunhit h hKne hKH hK
  have hI : (∫ s in (0 : ℝ)..t, 2 / (uf (t - s)) ^ 2) = ∫ s in (0 : ℝ)..t, 2 / (uf s) ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => 2 / (uf s) ^ 2), sub_self, sub_zero]
  have hx : uf (t - t) = x := by
    rw [sub_self, (hsol 0 ⟨le_rfl, ht⟩).2, intervalIntegral.integral_same, hW0]
    ring
  beta_reduce at hk
  rw [hI, hx] at hk
  exact hk

end IGBlueprint.Lib.N9_2Ext
