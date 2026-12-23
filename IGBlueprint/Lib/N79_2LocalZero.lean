import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A bounded harmonic function on a half disk with horizontal limits zero.

`v` is harmonic and bounded on `{0 < re w, ‖w - y₀ i‖ < r}` and `v (x + y i) → 0` as `x → 0+` for all
but countably many `y`. Then `v → 0` at `y₀ i` from inside the half disk. The proof compares `v (w + δ)`
with the half plane Poisson integral of `|v (δ + i t)|` plus an explicit barrier, and lets `δ → 0`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N79_2

/-- **Maximum principle** for harmonic functions on a bounded preconnected open set, with the
boundary condition as an upper limit. -/
theorem harmonic_nonpos {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUb : Bornology.IsBounded U) (hUne : U ≠ univ) {f : ℂ → ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f U)
    (hbd : ∀ ζ ∈ closure U, ζ ∉ U → ∀ ε > 0, ∀ᶠ w in 𝓝[U] ζ, f w < ε) :
    ∀ w ∈ U, f w ≤ 0 := by
  intro w0 hw0
  by_contra hpos
  rw [not_le] at hpos
  have hfc : ContinuousOn f U := fun w hw => (hf w hw).1.continuousAt.continuousWithinAt
  have hcpt : IsCompact (closure U) := hUb.isCompact_closure
  -- the function is bounded above
  have hbdd : BddAbove (f '' U) := by
    by_contra h
    have hseq (n : ℕ) : ∃ w ∈ U, (n : ℝ) < f w := by
      obtain ⟨_, ⟨w, hw, rfl⟩, hn⟩ := not_bddAbove_iff.1 h n
      exact ⟨w, hw, hn⟩
    choose z hzU hz using hseq
    obtain ⟨ζ, hζ, φ, hφ, hlim⟩ := hcpt.tendsto_subseq fun n => subset_closure (hzU n)
    have hto : Tendsto (fun n => f (z (φ n))) atTop atTop :=
      tendsto_atTop_mono (fun n => (hz (φ n)).le)
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    by_cases hζU : ζ ∈ U
    · have h1 := ((hf ζ hζU).1.continuousAt.tendsto).comp hlim
      exact not_tendsto_atTop_of_tendsto_nhds h1 hto
    · have h1 : Tendsto (fun n => z (φ n)) atTop (𝓝[U] ζ) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hzU _⟩
      obtain ⟨n, hn1, hn2⟩ :=
        ((h1.eventually (hbd ζ hζ hζU 1 one_pos)).and (hto.eventually_ge_atTop 1)).exists
      linarith
  set S := sSup (f '' U) with hS
  have hS0 : 0 < S := hpos.trans_le (le_csSup hbdd ⟨w0, hw0, rfl⟩)
  have hle : ∀ w ∈ U, f w ≤ S := fun w hw => le_csSup hbdd ⟨w, hw, rfl⟩
  -- the supremum is attained
  obtain ⟨c, hcU, hcS⟩ : ∃ c ∈ U, f c = S := by
    obtain ⟨s, -, hs, hsm⟩ := exists_seq_tendsto_sSup (show (f '' U).Nonempty from
      ⟨_, w0, hw0, rfl⟩) hbdd
    choose z hzU hz using hsm
    obtain ⟨ζ, hζ, φ, hφ, hlim⟩ := hcpt.tendsto_subseq fun n => subset_closure (hzU n)
    have hto : Tendsto (fun n => f (z (φ n))) atTop (𝓝 S) := by
      simp only [hz]; exact hs.comp hφ.tendsto_atTop
    by_cases hζU : ζ ∈ U
    · exact ⟨ζ, hζU, tendsto_nhds_unique (((hf ζ hζU).1.continuousAt.tendsto).comp hlim) hto⟩
    · have h1 : Tendsto (fun n => z (φ n)) atTop (𝓝[U] ζ) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hzU _⟩
      obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (hbd ζ hζ hζU (S / 2) (by linarith))).and
        (hto.eventually_const_lt (show S / 2 < S by linarith))).exists
      linarith
  -- the set where it is attained is open
  have hopen : ∀ c ∈ U, f c = S → ∀ᶠ w in 𝓝 c, f w = S := by
    intro c hc hcS
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.1 hUo c hc
    have hfs : InnerProductSpace.HarmonicOnNhd f (ball c s) := fun w hw => hf w (hsub hw)
    obtain ⟨F, hFa, hFe⟩ := hfs.exists_analyticOnNhd_ball_re_eq
    have hmax : IsMaxOn (norm ∘ fun w => exp (F w)) (ball c s) c := fun w hw => by
      have h1 : (F w).re = f w := hFe hw
      have h2 : (F c).re = f c := hFe (mem_ball_self hs)
      simp only [mem_setOf_eq, Function.comp_apply, norm_exp, h1, h2, hcS]
      exact Real.exp_le_exp.2 (hle w (hsub hw))
    have h := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball c s).isPreconnected
      isOpen_ball hFa.differentiableOn.cexp (mem_ball_self hs) hmax
    filter_upwards [ball_mem_nhds c hs] with w hw
    have h3 := congrArg norm (h hw)
    simp only [Function.const_apply, norm_exp] at h3
    have h1 : (F w).re = f w := hFe hw
    have h2 : (F c).re = f c := hFe (mem_ball_self hs)
    rw [← h1, Real.exp_injective h3, h2, hcS]
  have hall : ∀ w ∈ U, f w = S := by
    have h := hUc.subset_of_closure_inter_subset (u := {w | w ∈ U ∧ f w = S})
      (isOpen_iff_mem_nhds.2 fun x hx =>
        inter_mem (hUo.mem_nhds hx.1) (hopen x hx.1 hx.2)) ⟨c, hcU, hcU, hcS⟩ (by
        rintro x ⟨hx, hxU⟩
        refine ⟨hxU, ?_⟩
        have := mem_closure_iff_nhdsWithin_neBot.1 hx
        refine tendsto_nhds_unique_of_eventuallyEq (f := f) (g := fun _ => S)
          (l := 𝓝[{w | w ∈ U ∧ f w = S}] x)
          (((hf x hxU).1.continuousAt.tendsto).mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using hw.2)
    exact fun w hw => (h hw).2
  -- but it is small near a boundary point
  obtain ⟨ζ, hζ, hζU⟩ : ∃ ζ ∈ closure U, ζ ∉ U := by
    by_contra h
    push Not at h
    have hcl : IsClosed U := isClosed_of_closure_subset h
    exact hUne (IsClopen.eq_univ ⟨hcl, hUo⟩ ⟨w0, hw0⟩)
  have := mem_closure_iff_nhdsWithin_neBot.1 hζ
  obtain ⟨w, hw1, hw2⟩ := ((hbd ζ hζ hζU S hS0).and self_mem_nhdsWithin).exists
  rw [hall w hw2] at hw1
  exact lt_irrefl _ hw1

/-- The half plane Poisson kernel. -/
def pk (w : ℂ) (t : ℝ) : ℝ := w.re / (w.re ^ 2 + (w.im - t) ^ 2) / π

theorem pk_eq (w : ℂ) (t : ℝ) : pk w t = ((w - t * I)⁻¹).re / π := by
  rw [pk, inv_re, normSq_apply]
  congr 2
  · simp
  · simp; ring

theorem pk_nonneg {w : ℂ} (hw : 0 < w.re) (t : ℝ) : 0 ≤ pk w t :=
  div_nonneg (div_nonneg hw.le (by positivity)) Real.pi_pos.le

theorem continuous_pk {w : ℂ} (hw : 0 < w.re) : Continuous (pk w) := by
  refine ((continuous_const.div ?_ fun t => ?_).div_const _)
  · exact continuous_const.add ((continuous_const.sub continuous_id).pow 2)
  · have := pow_pos hw 2
    positivity

theorem integral_pk {w : ℂ} (hw : 0 < w.re) (a b : ℝ) :
    ∫ t in a..b, pk w t = (arg (w - a * I) - arg (w - b * I)) / π := by
  have harg (t : ℝ) : arg (w - t * I) = Real.arctan ((w.im - t) / w.re) := by
    have h1 : 0 < (w - t * I).re := by simpa using hw
    have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
    rw [← Real.arctan_tan h2.1 h2.2, tan_arg]
    simp
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => -Real.arctan ((w.im - t) / w.re) / π) (pk w t) t := by
    have h := ((((hasDerivAt_id t).const_sub w.im).div_const w.re).arctan.neg).div_const π
    refine h.congr_deriv ?_
    have h1 : w.re ≠ 0 := hw.ne'
    have h2 : w.re ^ 2 + (w.im - t) ^ 2 ≠ 0 := by
      have := pow_pos hw 2
      positivity
    simp only [pk, id_eq]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    ((continuous_pk hw).intervalIntegrable _ _), harg, harg]
  ring

/-- The half plane Poisson integral over an interval is harmonic. -/
theorem harmonicOnNhd_poisson {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (uIcc a b)) :
    InnerProductSpace.HarmonicOnNhd (fun w => ∫ t in a..b, pk w t * g t) {w | 0 < w.re} := by
  set H : ℂ → ℂ := fun w => ∫ t in a..b, (g t : ℂ) / (w - t * I) with hH
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hne {w : ℂ} (hw : 0 < w.re) (t : ℝ) : w - t * I ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hgc : ContinuousOn (fun t => (g t : ℂ)) (uIcc a b) := continuous_ofReal.comp_continuousOn hg
  have hint {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
      ContinuousOn (fun t : ℝ => (g t : ℂ) / (w - t * I) ^ n) (uIcc a b) :=
    hgc.div ((continuous_const.sub (continuous_ofReal.mul continuous_const)).pow n).continuousOn
      fun t _ => pow_ne_zero _ (hne hw t)
  have hint1 {w : ℂ} (hw : 0 < w.re) :
      ContinuousOn (fun t : ℝ => (g t : ℂ) / (w - t * I)) (uIcc a b) := by
    simpa only [pow_one] using hint hw 1
  have hmeas {w : ℂ} (hw : 0 < w.re) :
      AEStronglyMeasurable (fun t : ℝ => (g t : ℂ) / (w - t * I)) (volume.restrict (uIoc a b)) :=
    ((hint1 hw).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hHd : DifferentiableOn ℂ H {w | 0 < w.re} := fun w0 hw0 => by
    have hw0' : 0 < w0.re := hw0
    set s := ball w0 (w0.re / 2) with hs
    have hre : ∀ w ∈ s, w0.re / 2 < w.re := fun w hw => by
      have h := (abs_re_le_norm (w - w0)).trans_lt (mem_ball_iff_norm.1 hw)
      rw [sub_re, abs_lt] at h
      linarith [h.1]
    have hsn : s ∈ 𝓝 w0 := ball_mem_nhds _ (by linarith)
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := a) (b := b) (F := fun w (t : ℝ) => (g t : ℂ) / (w - t * I))
      (F' := fun w (t : ℝ) => -(g t : ℂ) / (w - t * I) ^ 2) (x₀ := w0) (s := s)
      (bound := fun t => |g t| / (w0.re / 2) ^ 2) hsn
      (by filter_upwards [hsn] with w hw
          exact hmeas ((half_pos hw0').trans (hre w hw)))
      (hint1 hw0').intervalIntegrable
      (by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
        refine ((hint hw0' 2).neg.mono uIoc_subset_uIcc).congr fun t _ => ?_
        simp only [Pi.neg_apply, neg_div])
      (Eventually.of_forall fun t _ w hw => by
        have h1 : w0.re / 2 ≤ ‖w - t * I‖ := by
          have h2 := (hre w hw).le.trans (le_abs_self w.re)
          have h3 := abs_re_le_norm (w - t * I)
          have h4 : (w - t * I).re = w.re := by simp
          rw [h4] at h3
          exact h2.trans h3
        rw [norm_div, norm_neg, norm_pow, norm_real, Real.norm_eq_abs]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (half_pos hw0') 2)
          (pow_le_pow_left₀ (half_pos hw0').le h1 2))
      ((hg.abs.div_const _).intervalIntegrable)
      (Eventually.of_forall fun t _ w hw => by
        have hw' : 0 < w.re := (half_pos hw0').trans (hre w hw)
        have h := ((hasDerivAt_const w (g t : ℂ)).div ((hasDerivAt_id w).sub_const (t * I))
          (hne hw' t))
        refine h.congr_deriv ?_
        simp only [id_eq]; ring)
    exact h.2.differentiableAt.differentiableWithinAt
  intro w hw
  have hHa : AnalyticAt ℂ H w := hHd.analyticAt (hopen.mem_nhds hw)
  have h := hHa.harmonicAt_re.const_smul (c := π⁻¹)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [hopen.mem_nhds hw] with z hz
  have hz' : 0 < z.re := hz
  have hre : (H z).re = ∫ t in a..b, ((g t : ℂ) / (z - t * I)).re :=
    (reCLM.intervalIntegral_comp_comm (hint1 hz').intervalIntegrable).symm
  show π⁻¹ • (H z).re = ∫ t in a..b, pk z t * g t
  rw [hre, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [pk_eq]
  rw [div_eq_mul_inv (g t : ℂ), re_ofReal_mul]
  ring

/-- The barrier: harmonic in the right half plane, at least one outside the disk of radius `σ`, and
small near zero. -/
def barrier (σ : ℝ) (w : ℂ) : ℝ := 2 - 2 * ((arg (w + σ * I) - arg (w - σ * I)) / π)

theorem harmonicOnNhd_barrier (σ : ℝ) :
    InnerProductSpace.HarmonicOnNhd (barrier σ) {w | 0 < w.re} := by
  intro w hw
  have hw' : 0 < w.re := hw
  have h (c : ℂ) (hc : c.re = 0) : InnerProductSpace.HarmonicAt (fun z => arg (z + c)) w := by
    have ha : AnalyticAt ℂ (fun z => log (z + c)) w := by
      have hz : AnalyticAt ℂ (fun z : ℂ => z + c) w := analyticAt_id.add analyticAt_const
      refine hz.clog (mem_slitPlane_iff.2 (Or.inl ?_))
      simpa [hc] using hw'
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_im
    exact Eventually.of_forall fun z => log_im _
  have h1 := h (σ * I) (by simp)
  have h2 := h (-(σ * I)) (by simp)
  have h3 := (InnerProductSpace.harmonicAt_const (x := w) (2 : ℝ)).sub
    ((h1.sub h2).const_smul (c := 2 / π))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h3
  refine Eventually.of_forall fun z => ?_
  simp only [barrier, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg]
  ring

theorem one_le_barrier {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.re) (hn : σ ≤ ‖w‖) :
    1 ≤ barrier σ w := by
  set z1 := w + σ * I with hz1
  set z2 := w - σ * I with hz2
  have h1re : 0 < z1.re := by simpa [hz1] using hw
  have h2re : 0 < z2.re := by simpa [hz2] using hw
  have h10 : z1 ≠ 0 := fun h => by rw [h] at h1re; exact lt_irrefl _ h1re
  have h20 : z2 ≠ 0 := fun h => by rw [h] at h2re; exact lt_irrefl _ h2re
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1re))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h2re))
  have hc0 : conj z2 ≠ 0 := (map_ne_zero _).2 h20
  have hargc : arg (conj z2) = -arg z2 := by
    rw [arg_conj, if_neg]
    intro h
    have := Real.pi_pos
    linarith [a2.2]
  have hprod : arg (z1 * conj z2) = arg z1 - arg z2 := by
    rw [arg_mul h10 hc0 ⟨by rw [hargc]; linarith [a1.1, a2.2], by
      rw [hargc]; linarith [a1.2, a2.1]⟩, hargc, ← sub_eq_add_neg]
  have hre : 0 ≤ (z1 * conj z2).re := by
    have hsq : σ ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by
      have h := pow_le_pow_left₀ hσ.le hn 2
      rw [← normSq_eq_norm_sq, normSq_apply] at h
      nlinarith
    have e : (z1 * conj z2).re = w.re ^ 2 + w.im ^ 2 - σ ^ 2 := by
      simp [hz1, hz2, mul_re]; ring
    rw [e]; linarith
  have h := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
  rw [hprod] at h
  have : (arg z1 - arg z2) / π ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [h.2]
  unfold barrier
  rw [← hz1, ← hz2]
  linarith

theorem continuousAt_barrier {σ : ℝ} {w : ℂ} (h1 : w + σ * I ∈ slitPlane)
    (h2 : w - σ * I ∈ slitPlane) : ContinuousAt (barrier σ) w := by
  have a1 : ContinuousAt (fun z : ℂ => arg (z + σ * I)) w :=
    (continuousAt_arg h1).comp_of_eq (continuous_add_const _).continuousAt rfl
  have a2 : ContinuousAt (fun z : ℂ => arg (z - σ * I)) w :=
    (continuousAt_arg h2).comp_of_eq (continuous_sub_right _).continuousAt rfl
  exact continuousAt_const.sub (((a1.sub a2).div_const _).const_mul _)

theorem barrier_zero {σ : ℝ} (hσ : 0 < σ) : barrier σ 0 = 0 := by
  have h1 : arg ((σ : ℂ) * I) = π / 2 := by
    rw [arg_real_mul _ hσ, arg_I]
  have h2 : arg (-((σ : ℂ) * I)) = -(π / 2) := by
    rw [← mul_neg, arg_real_mul _ hσ, arg_neg_I]
  rw [barrier, zero_add, zero_sub, h1, h2]
  field_simp
  ring

/-- **The local boundary lemma**, at the point `0`. -/
theorem tendsto_zero_of_horizontal {r M : ℝ} (hr : 0 < r) {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v {w | 0 < w.re ∧ ‖w‖ < r})
    (hM : ∀ w : ℂ, 0 < w.re → ‖w‖ < r → |v w| ≤ M) {E : Set ℝ} (hE : E.Countable)
    (hlim : ∀ y ∉ E, |y| < r → Tendsto (fun x : ℝ => v (x + y * I)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto v (𝓝[{w | 0 < w.re}] 0) (𝓝 0) := by
  set ρ := r / 2 with hρ
  set σ := r / 4 with hσ
  have hρ0 : 0 < ρ := by positivity
  have hσ0 : 0 < σ := by positivity
  have hM0 : 0 ≤ M := by
    have h := hM ((r / 2 : ℝ) : ℂ) (by rw [ofReal_re]; positivity) (by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith)
    exact (abs_nonneg _).trans h
  set H : Set ℂ := {w | 0 < w.re ∧ ‖w‖ < ρ} with hH
  have hHo : IsOpen H :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hHc : IsPreconnected H := by
    have e : H = {w : ℂ | 0 < w.re} ∩ ball 0 ρ := by ext w; simp [hH]
    rw [e]
    exact ((convex_halfSpace_re_gt 0).inter (convex_ball _ _)).isPreconnected
  have hHb : Bornology.IsBounded H :=
    (isBounded_ball (x := (0 : ℂ)) (r := ρ)).subset fun w hw => mem_ball_zero_iff.2 hw.2
  have hHne : H ≠ univ := fun h => by
    have : (0 : ℂ) ∈ H := h ▸ mem_univ _
    exact lt_irrefl _ (show (0 : ℝ) < 0 from this.1)
  have hcl : closure H ⊆ {w | 0 ≤ w.re ∧ ‖w‖ ≤ ρ} :=
    closure_minimal (fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩)
      ((isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_norm continuous_const))
  -- the comparison, for each small shift
  have hcomp : ∀ δ ∈ Ioo 0 (r - ρ), ∀ w ∈ H, ∀ s : ℝ, |s| = 1 →
      s * v (w + δ) ≤ (∫ t in (-ρ)..ρ, pk w t * |v (δ + t * I)|) + M * barrier σ w := by
    intro δ hδ w hw s hs
    have hshift : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → 0 < (z + δ).re ∧ ‖z + δ‖ < r := by
      intro z hz hzn
      refine ⟨by rw [add_re, ofReal_re]; linarith [hδ.1], ?_⟩
      have h := norm_add_le z (δ : ℂ)
      rw [norm_real, Real.norm_eq_abs, abs_of_pos hδ.1] at h
      linarith [hδ.2]
    have hBo : IsOpen {w : ℂ | 0 < w.re ∧ ‖w‖ < r} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
    have hvat : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → ContinuousAt (fun z => v (z + δ)) z := by
      intro z hz hzn
      exact ContinuousAt.comp_of_eq (hv _ (hshift z hz hzn)).1.continuousAt
        (continuous_add_const _).continuousAt rfl
    set g : ℝ → ℝ := fun t => |v (δ + t * I)| with hg
    have hseg : ∀ t ∈ Icc (-ρ) ρ, 0 < (((t : ℂ) * I) + δ).re ∧ ‖(t : ℂ) * I + δ‖ < r := by
      intro t ht
      refine hshift _ (by simp) ?_
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
      exact ht
    have hgc : ContinuousOn g (uIcc (-ρ) ρ) := by
      rw [uIcc_of_le (by linarith)]
      intro t ht
      have h1 : ContinuousAt (fun z => v (z + δ)) ((t : ℂ) * I) :=
        hvat _ (by simp) (by
          rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]; exact ht)
      have h2 : ContinuousAt (fun t : ℝ => v ((t : ℂ) * I + δ)) t :=
        ContinuousAt.comp_of_eq (f := fun t : ℝ => (t : ℂ) * I) h1
          (continuous_ofReal.mul continuous_const).continuousAt rfl
      refine (h2.abs.congr ?_).continuousWithinAt
      exact Eventually.of_forall fun u => by simp only [hg, add_comm]
    have hg0 : ∀ t, 0 ≤ g t := fun t => abs_nonneg _
    have hgM : ∀ t ∈ Icc (-ρ) ρ, g t ≤ M := fun t ht => by
      have h := hseg t ht
      rw [add_comm] at h
      exact hM _ h.1 h.2
    set h : ℂ → ℝ := fun z => ∫ t in (-ρ)..ρ, pk z t * g t with hh
    have hint {z : ℂ} (hz : 0 < z.re) {a b : ℝ} (hab : uIcc a b ⊆ uIcc (-ρ) ρ) :
        IntervalIntegrable (fun t => pk z t * g t) volume a b :=
      ((continuous_pk hz).continuousOn.mul (hgc.mono hab)).intervalIntegrable
    have hh0 : ∀ z : ℂ, 0 < z.re → 0 ≤ h z := fun z hz =>
      intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (pk_nonneg hz t) (hg0 t)
    set f : ℂ → ℝ := fun z => s * v (z + δ) - h z - M * barrier σ z with hf
    have hfh : InnerProductSpace.HarmonicOnNhd f H := by
      intro z hz
      have h1 : InnerProductSpace.HarmonicAt (fun z => v (z + δ)) z := by
        have hzs := hshift z hz.1.le hz.2.le
        obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hBo _ hzs
        have hvt : InnerProductSpace.HarmonicOnNhd v (ball (z + δ) t) := fun u hu => hv u (hsub hu)
        obtain ⟨F, hFa, hFe⟩ := hvt.exists_analyticOnNhd_ball_re_eq
        have ha : AnalyticAt ℂ (fun u => F (u + δ)) z :=
          AnalyticAt.comp_of_eq (f := fun u : ℂ => u + δ) (hFa _ (mem_ball_self ht))
            (analyticAt_id.add analyticAt_const) rfl
        refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
        have hev : ∀ᶠ u : ℂ in 𝓝 z, u + (δ : ℂ) ∈ ball (z + (δ : ℂ)) t :=
          (continuous_id.add (continuous_const (y := (δ : ℂ)))).continuousAt.eventually_mem
            (ball_mem_nhds _ ht)
        filter_upwards [hev] with u hu using hFe hu
      have h2 := (harmonicOnNhd_poisson hgc) z hz.1
      have h3 := (harmonicOnNhd_barrier σ) z hz.1
      exact ((h1.const_smul (c := s)).sub h2).sub (h3.const_smul (c := M))
    have key := harmonic_nonpos hHo hHc hHb hHne hfh (fun ζ hζ hζH ε hε => by
      obtain ⟨hζre, hζn⟩ := hcl hζ
      have hsv : Tendsto (fun z => s * v (z + δ)) (𝓝[H] ζ) (𝓝 (s * v (ζ + δ))) :=
        ((hvat ζ hζre hζn).tendsto.mono_left nhdsWithin_le_nhds).const_mul s
      have hsM : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → s * v (z + δ) ≤ M := fun z hz hzn => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hs, one_mul]
        exact hM _ (hshift z hz hzn).1 (hshift z hz hzn).2
      rcases hζn.eq_or_lt with hn | hn
      -- on the circle
      · have h1 : ζ + σ * I ∈ slitPlane ∧ ζ - σ * I ∈ slitPlane := by
          rcases hζre.eq_or_lt with h0 | h0
          · have him : |ζ.im| = ρ := by
              rw [← hn]; exact (abs_im_eq_norm.2 h0.symm)
            have hne : |ζ.im| ≠ σ := by rw [him, hρ, hσ]; intro h; linarith
            have h3 : ζ.im + σ ≠ 0 := fun h => hne (by
              rw [show ζ.im = -σ by linarith, abs_neg, abs_of_pos hσ0])
            have h4 : ζ.im - σ ≠ 0 := fun h => hne (by
              rw [show ζ.im = σ by linarith, abs_of_pos hσ0])
            exact ⟨mem_slitPlane_iff.2 (Or.inr (by simpa using h3)),
              mem_slitPlane_iff.2 (Or.inr (by simpa using h4))⟩
          · exact ⟨mem_slitPlane_iff.2 (Or.inl (by simpa using h0)),
              mem_slitPlane_iff.2 (Or.inl (by simpa using h0))⟩
        have hb := (continuousAt_barrier h1.1 h1.2).tendsto.mono_left
          (nhdsWithin_le_nhds (s := H))
        have hb1 : 1 ≤ barrier σ ζ := by
          rcases hζre.eq_or_lt with h0 | h0
          · have := mem_closure_iff_nhdsWithin_neBot.1 hζ
            refine ge_of_tendsto hb ?_
            have hfar : ∀ᶠ z in 𝓝[H] ζ, σ < ‖z‖ :=
              (continuous_norm.tendsto ζ).mono_left nhdsWithin_le_nhds |>.eventually_const_lt
                (by rw [hn, hρ, hσ]; linarith)
            filter_upwards [hfar, self_mem_nhdsWithin] with z hz hzH
              using one_le_barrier hσ0 hzH.1 hz.le
          · exact one_le_barrier hσ0 h0 (by rw [hn, hρ, hσ]; linarith)
        have h2 : ∀ᶠ z in 𝓝[H] ζ, M - M * barrier σ z < ε := by
          have h3 := (tendsto_const_nhds (x := M)).sub (hb.const_mul M)
          refine h3.eventually_lt_const (lt_of_le_of_lt ?_ hε)
          nlinarith [mul_le_mul_of_nonneg_left hb1 hM0]
        filter_upwards [h2, self_mem_nhdsWithin] with z hz hzH
        have h4 := hsM z hzH.1.le hzH.2.le
        have h5 := hh0 z hzH.1
        simp only [hf]; linarith
      -- on the diameter
      · have h0 : ζ.re = 0 := by
          rcases hζre.eq_or_lt with h0 | h0
          · exact h0.symm
          exact absurd ⟨h0, hn⟩ hζH
        set t0 := ζ.im with ht0
        have hζ0 : ζ = (t0 : ℂ) * I := Complex.ext (by simp [h0]) (by simp [ht0])
        have ht0ρ : |t0| < ρ := lt_of_le_of_lt (abs_im_le_norm ζ) hn
        obtain ⟨ht01, ht02⟩ := abs_lt.1 ht0ρ
        have hsv0 : s * v (ζ + δ) ≤ g t0 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, hs, one_mul, hg]
          simp only [hζ0, add_comm, le_refl]
        -- the Poisson integral is at least the boundary value
        have hlow : ∀ᶠ z in 𝓝[H] ζ, g t0 - ε / 2 < h z := by
          rcases le_or_gt (g t0 - ε / 4) 0 with hc | hc
          · filter_upwards [self_mem_nhdsWithin] with z hz
            have := hh0 z hz.1
            linarith
          have hgct : ContinuousAt g t0 := by
            have h := hgc t0 (by rw [uIcc_of_le (by linarith)]; exact ⟨ht01.le, ht02.le⟩)
            rw [uIcc_of_le (by linarith)] at h
            exact h.continuousAt (Icc_mem_nhds ht01 ht02)
          have hev : ∀ᶠ t in 𝓝 t0, g t0 - ε / 4 < g t :=
            hgct.tendsto.eventually_const_lt (by linarith)
          obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1 hev
          set e := min (η / 2) (min (ρ - t0) (t0 + ρ)) with he
          have he0 : 0 < e := lt_min (by positivity) (lt_min (by linarith) (by linarith))
          have he1 : e ≤ η / 2 := min_le_left _ _
          have he2 : e ≤ ρ - t0 := (min_le_right _ _).trans (min_le_left _ _)
          have he3 : e ≤ t0 + ρ := (min_le_right _ _).trans (min_le_right _ _)
          have hsub1 : uIcc (t0 - e) (t0 + e) ⊆ uIcc (-ρ) ρ := by
            rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
            exact Icc_subset_Icc (by linarith) (by linarith)
          have hmass : Tendsto (fun z : ℂ => (g t0 - ε / 4) *
              ((arg (z - (t0 - e : ℝ) * I) - arg (z - (t0 + e : ℝ) * I)) / π))
              (𝓝[H] ζ) (𝓝 (g t0 - ε / 4)) := by
            have a (c : ℝ) (hc : t0 - c ≠ 0) :
                ContinuousAt (fun z : ℂ => arg (z - c * I)) ζ :=
              (continuousAt_arg (mem_slitPlane_iff.2 (Or.inr (by
                simpa [← ht0] using hc)))).comp_of_eq (continuous_sub_right _).continuousAt rfl
            have h1 := ((((a (t0 - e) (by intro h; linarith)).sub
              (a (t0 + e) (by intro h; linarith))).div_const π).const_mul
              (g t0 - ε / 4)).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
            have v1 : arg (ζ - (t0 - e : ℝ) * I) = π / 2 := by
              have : ζ - (t0 - e : ℝ) * I = (e : ℂ) * I := by rw [hζ0]; push_cast; ring
              rw [this, arg_real_mul _ he0, arg_I]
            have v2 : arg (ζ - (t0 + e : ℝ) * I) = -(π / 2) := by
              have : ζ - (t0 + e : ℝ) * I = (e : ℂ) * (-I) := by rw [hζ0]; push_cast; ring
              rw [this, arg_real_mul _ he0, arg_neg_I]
            simp only [Pi.sub_apply, v1, v2] at h1
            have e1 : (π / 2 - -(π / 2)) / π = 1 := by field_simp; ring
            rwa [e1, mul_one] at h1
          filter_upwards [hmass.eventually_const_lt (show g t0 - ε / 2 < g t0 - ε / 4 by linarith),
            self_mem_nhdsWithin] with z hz hzH
          refine hz.trans_le ?_
          rw [← integral_pk hzH.1, ← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.integral_mono_on (by linarith)
            ((continuous_const.mul (continuous_pk hzH.1)).intervalIntegrable _ _)
            (hint hzH.1 hsub1) fun t ht => ?_).trans ?_
          · have h1 : g t0 - ε / 4 ≤ g t := by
              refine (hηsub ?_).le
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left h1 (pk_nonneg hzH.1 t)
          · refine intervalIntegral.integral_mono_interval (by linarith) (by linarith)
              (by linarith) (Eventually.of_forall fun t => mul_nonneg (pk_nonneg hzH.1 t) (hg0 t))
              (hint hzH.1 subset_rfl)
        have hsv' : ∀ᶠ z in 𝓝[H] ζ, s * v (z + δ) < g t0 + ε / 2 :=
          hsv.eventually_lt_const (by linarith)
        filter_upwards [hlow, hsv', self_mem_nhdsWithin] with z h1 h2 hzH
        have h3 : 0 ≤ M * barrier σ z := by
          refine mul_nonneg hM0 ?_
          have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2
            (Or.inl (show 0 < (z + σ * I).re by simpa using hzH.1)))
          have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2
            (Or.inl (show 0 < (z - σ * I).re by simpa using hzH.1)))
          have : (arg (z + σ * I) - arg (z - σ * I)) / π ≤ 1 := by
            rw [div_le_one Real.pi_pos]; linarith [a1.2, a2.1]
          unfold barrier; linarith
        simp only [hf]; linarith) w hw
    simp only [hf] at key
    linarith
  -- let the shift go to zero
  have hbound : ∀ w ∈ H, |v w| ≤ M * barrier σ w := by
    intro w hw
    have hwr : ‖w‖ < r := hw.2.trans (by rw [hρ]; linarith)
    have hIoo : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 (r - ρ) := Ioo_mem_nhdsGT (by rw [hρ]; linarith)
    have hint0 : Tendsto (fun δ : ℝ => ∫ t in (-ρ)..ρ, pk w t * |v (δ + t * I)|) (𝓝[>] 0)
        (𝓝 0) := by
      have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := volume) (a := -ρ) (b := ρ) (l := 𝓝[>] (0 : ℝ))
        (F := fun (δ : ℝ) (t : ℝ) => pk w t * |v (δ + t * I)|) (f := fun _ => (0 : ℝ))
        (fun t => pk w t * M) ?_ ?_ ((continuous_pk hw.1).mul continuous_const
          |>.intervalIntegrable _ _) ?_
      · simpa using h
      · filter_upwards [hIoo] with δ hδ
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
        refine (continuous_pk hw.1).continuousOn.mul (ContinuousOn.abs fun t ht => ?_)
        rw [uIoc_of_le (by linarith)] at ht
        have htn : ‖(δ : ℂ) + t * I‖ < r := by
          have h := norm_add_le (δ : ℂ) (t * I)
          rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hδ.1] at h
          have := abs_le.2 ⟨ht.1.le, ht.2⟩
          linarith [hδ.2]
        have h1 := (hv _ ⟨show 0 < ((δ : ℂ) + t * I).re by simpa using hδ.1, htn⟩).1.continuousAt
        exact (ContinuousAt.comp_of_eq (f := fun t : ℝ => (δ : ℂ) + t * I) h1
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
          rfl).continuousWithinAt
      · filter_upwards [hIoo] with δ hδ
        refine Eventually.of_forall fun t ht => ?_
        rw [uIoc_of_le (by linarith)] at ht
        have htn : ‖(δ : ℂ) + t * I‖ < r := by
          have h := norm_add_le (δ : ℂ) (t * I)
          rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hδ.1] at h
          have := abs_le.2 ⟨ht.1.le, ht.2⟩
          linarith [hδ.2]
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
          abs_of_nonneg (pk_nonneg hw.1 t)]
        exact mul_le_mul_of_nonneg_left (hM _ (by simpa using hδ.1) htn) (pk_nonneg hw.1 t)
      · filter_upwards [hE.ae_notMem volume] with t htE ht
        rw [uIoc_of_le (by linarith)] at ht
        have htr : |t| < r :=
          lt_of_le_of_lt (abs_le.2 ⟨ht.1.le, ht.2⟩) (by rw [hρ]; linarith)
        have h := ((hlim t htE htr).abs).const_mul (pk w t)
        rwa [abs_zero, mul_zero] at h
    have hvw : Tendsto (fun δ : ℝ => v (w + δ)) (𝓝[>] 0) (𝓝 (v w)) := by
      have h1 := (hv w ⟨hw.1, hwr⟩).1.continuousAt.tendsto
      have h2 : Tendsto (fun δ : ℝ => w + δ) (𝓝[>] 0) (𝓝 w) := by
        have h : Tendsto (fun δ : ℝ => w + (δ : ℂ)) (𝓝 0) (𝓝 (w + ((0 : ℝ) : ℂ))) :=
          ((continuous_const (y := w)).add continuous_ofReal).tendsto 0
        rw [ofReal_zero, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact h1.comp h2
    have hsign (s : ℝ) (hs : |s| = 1) : s * v w ≤ M * barrier σ w := by
      have h := hint0.add_const (M * barrier σ w)
      rw [zero_add] at h
      refine le_of_tendsto_of_tendsto (hvw.const_mul s) h ?_
      filter_upwards [hIoo] with δ hδ using hcomp δ hδ w hw s hs
    have h1 := hsign 1 abs_one
    have h2 := hsign (-1) (by rw [abs_neg, abs_one])
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hb0 : Tendsto (fun w => M * barrier σ w) (𝓝[{w | 0 < w.re}] (0 : ℂ)) (𝓝 0) := by
    have hne : (σ : ℂ) * I ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simpa using hσ0.ne'))
    have hne' : -((σ : ℂ) * I) ∈ slitPlane :=
      mem_slitPlane_iff.2 (Or.inr (by simpa using hσ0.ne'))
    have h := (continuousAt_barrier (σ := σ) (w := 0) (by rwa [zero_add])
      (by rwa [zero_sub])).tendsto.const_mul M
    rw [barrier_zero hσ0, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hb0
  have hnear : ∀ᶠ w in 𝓝[{w : ℂ | 0 < w.re}] 0, ‖w‖ < ρ := by
    refine (show Tendsto (fun w : ℂ => ‖w‖) (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 0) from ?_).eventually_lt_const
      hρ0
    have h := (continuous_norm (E := ℂ)).tendsto 0
    rw [norm_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [hnear, self_mem_nhdsWithin] with w hw hwre
  rw [Real.norm_eq_abs]
  exact hbound w ⟨hwre, hw⟩

#print axioms harmonic_nonpos
#print axioms tendsto_zero_of_horizontal

end IGBlueprint.Lib.N79_2
