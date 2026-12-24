import InteractingSLE.Stochastic.ItoAdaptedStop
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Node 78.1, thin seed lines: Itô's formula with an adapted drift

`ito_adapted`: for `Z_t = z₀ + ∫₀ᵗ b_r dr + B_t e` with a bounded adapted continuous drift `b` in a space of finite dimension, and a function `g` which is `C³` near
a set `K` invariant under the direction `e` and has bounded derivatives there, `E g(Z_S) = g(z₀) + E ∫₀^S (Dg(Z) b + ½ D²g(Z)(e, e))` for a bounded
stopping time `S` up to which `Z` stays in `K`. This is `InteractingSLE.Ito.integral_mul_fieldStopped_sub_eq_zero` for the random field
`(t, x) ↦ g(z₀ + ∫₀ᵗ b + x e)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mth

open InteractingSLE InteractingSLE.Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The derivative in the direction `e`. -/
def De (e : E) (g : E → ℝ) : E → ℝ := fun z => fderiv ℝ g z e

/-- The part of bounded variation. -/
def Zf (z₀ : E) (b : ℝ≥0 → Ω → E) (t : ℝ) (ω : Ω) : E := z₀ + ∫ r in (0 : ℝ)..t, b r.toNNReal ω

/-- The process with the drift `b` and the noise `B e`. -/
def Zp (z₀ : E) (b : ℝ≥0 → Ω → E) (e : E) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : E := Zf z₀ b t ω + B t ω • e

/-- The generator. -/
def gen (g : E → ℝ) (e z v : E) : ℝ := fderiv ℝ g z v + 1 / 2 * De e (De e g) z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem De_contDiffOn {g : E → ℝ} {O : Set E} (hO : IsOpen O) {n : ℕ} (hg : ContDiffOn ℝ (n + 1 : ℕ) g O) (e : E) : ContDiffOn ℝ n (De e g) O :=
  (hg.fderiv_of_isOpen hO (by norm_cast)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasDerivAt_line {g : E → ℝ} {O : Set E} (hO : IsOpen O) {n : ℕ} (hg : ContDiffOn ℝ (n + 1 : ℕ) g O) (e a : E) (x : ℝ) (hz : a + x • e ∈ O) :
    HasDerivAt (fun x : ℝ => g (a + x • e)) (De e g (a + x • e)) x := by
  have h1 : HasFDerivAt g (fderiv ℝ g (a + x • e)) (a + x • e) :=
    ((hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => a + x • e) e x := by simpa using ((hasDerivAt_id x).smul_const e).const_add a
  exact h1.comp_hasDerivAt x h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem measurable_De [MeasurableSpace E] [OpensMeasurableSpace E] (e : E) (g : E → ℝ) : Measurable (De e g) := measurable_fderiv_apply_const ℝ g e

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasDerivAt_Zf [CompleteSpace E] {z₀ : E} {b : ℝ≥0 → Ω → E} {ω : Ω} (hbc : Continuous (b · ω)) (t : ℝ) :
    HasDerivAt (fun t => Zf z₀ b t ω) (b t.toNNReal ω) t :=
  ((hbc.comp continuous_real_toNNReal).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z₀

/-- The part of bounded variation is adapted. -/
theorem measurable_Zf {m : MeasurableSpace Ω} (z₀ : E) {b : ℝ≥0 → Ω → E} (hbc : ∀ ω, Continuous (b · ω)) {t : ℝ≥0}
    (hbm : ∀ r ≤ t, Measurable[m] (b r)) : Measurable[m] (Zf z₀ b t) := by
  have := FiniteDimensional.complete ℝ E
  have h1 : Measurable (Function.uncurry fun (r : ℝ≥0) ω => b (min r t) ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hbc ω).comp (continuous_id.min continuous_const)) fun r => hbm _ (min_le_right _ _)
  have h2 : Measurable fun p : Ω × ℝ => b (min p.2.toNNReal t) p.1 :=
    h1.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have h3 : StronglyMeasurable fun ω => ∫ r in Ioc (0 : ℝ) t, b (min r.toNNReal t) ω :=
    h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))
  have h4 : Zf z₀ b t = fun ω => z₀ + ∫ r in Ioc (0 : ℝ) t, b (min r.toNNReal t) ω := by
    funext ω
    unfold Zf
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  rw [h4]
  exact h3.measurable.const_add z₀

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_Zp [CompleteSpace E] {z₀ e : E} {b : ℝ≥0 → Ω → E} {ω : Ω} (hbc : Continuous (b · ω)) (hBc : Continuous (B · ω)) :
    Continuous (Zp z₀ b e B · ω) := by
  have h1 : Continuous fun t => Zf z₀ b t ω := continuous_iff_continuousAt.2 fun t => (hasDerivAt_Zf hbc t).continuousAt
  exact (h1.comp NNReal.continuous_coe).add (hBc.smul continuous_const)

/-- **Itô's formula with an adapted drift.** -/
theorem ito_adapted (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {e z₀ : E} {b : ℝ≥0 → Ω → E}
    (hbm : ∀ t, Measurable[𝓕 t] (b t)) (hbc : ∀ ω, Continuous (b · ω)) {M : ℝ} (hbM : ∀ t ω, ‖b t ω‖ ≤ M) {g : E → ℝ} (hgm : Measurable g) {O K : Set E}
    (hO : IsOpen O) (hKO : K ⊆ O) (hg : ContDiffOn ℝ (3 : ℕ) g O) (hKe : ∀ z ∈ K, ∀ x : ℝ, z + x • e ∈ K) {C : ℝ} (h0 : ∀ z ∈ K, |g z| ≤ C)
    (h1 : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ C) (h1' : ∀ z ∈ K, |De e g z| ≤ C) (h2 : ∀ z ∈ K, |De e (De e g) z| ≤ C) (h3 : ∀ z ∈ K, |De e (De e (De e g)) z| ≤ C)
    {T : ℝ≥0} {S : Ω → ℝ≥0} (hS : ∀ r : ℝ≥0, MeasurableSet[𝓕 r] {ω | S ω ≤ r}) (hST : ∀ ω, S ω ≤ T) (hin : ∀ ω, ∀ t ≤ S ω, Zp z₀ b e B t ω ∈ K) :
    Integrable (fun ω => g (Zp z₀ b e B (S ω) ω)) P ∧
    Integrable (fun ω => ∫ u in (0 : ℝ)..S ω, gen g e (Zp z₀ b e B u.toNNReal ω) (b u.toNNReal ω)) P ∧
    ∫ ω, g (Zp z₀ b e B (S ω) ω) ∂P =
      g z₀ + ∫ ω, (∫ u in (0 : ℝ)..S ω, gen g e (Zp z₀ b e B u.toNNReal ω) (b u.toNNReal ω)) ∂P := by
  have := FiniteDimensional.complete ℝ E
  have hP := hB.isProbabilityMeasure'
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hP.measure_univ
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
    exact zero_ne_one this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbM 0 ω₀)
  have hz0 : ∀ ω, Zp z₀ b e B 0 ω = z₀ := fun ω => by simp [Zp, Zf, hB0]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (h0 _ (hin ω₀ 0 zero_le))
  -- the bounded variation part stays in `K`
  have hf : ∀ ω, ∀ r : ℝ, 0 ≤ r → r ≤ S ω → ∀ x : ℝ, Zf z₀ b r ω + x • e ∈ K := by
    intro ω r hr hrS x
    have h4 := hKe _ (hin ω r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hrS)) (x - B r.toNNReal ω)
    simp only [Zp, Real.coe_toNNReal _ hr] at h4
    rwa [add_assoc, ← add_smul, add_sub_cancel] at h4
  have hrg : ∀ {ω} {r : ℝ}, r ∈ Icc (((0 : ℝ≥0) : ℝ)) (min (T : ℝ) (S ω)) → 0 ≤ r ∧ r ≤ S ω := fun hr => ⟨by simpa using hr.1, hr.2.trans (min_le_right _ _)⟩
  have hd1 := De_contDiffOn (n := 2) hO hg e
  have hd2 := De_contDiffOn (n := 1) hO hd1 e
  have hfd : ContinuousOn (fderiv ℝ g) O := (hg.continuousOn_fderiv_of_isOpen hO (by norm_num))
  let Φ : ℝ → Ω → ℝ → ℝ := fun r ω x => g (Zf z₀ b r ω + x • e)
  let Φ1 : ℝ → Ω → ℝ → ℝ := fun r ω x => De e g (Zf z₀ b r ω + x • e)
  let Φ2 : ℝ → Ω → ℝ → ℝ := fun r ω x => De e (De e g) (Zf z₀ b r ω + x • e)
  let Ψ : ℝ → Ω → ℝ → ℝ := fun r ω x => fderiv ℝ g (Zf z₀ b r ω + x • e) (b r.toNNReal ω)
  let C' := C * (1 + M) + C * ‖e‖
  have hCC : C ≤ C' := by
    have := mul_nonneg hC0 hM0
    have := mul_nonneg hC0 (norm_nonneg e)
    simp only [C']; nlinarith
  have hZc : ∀ ω, Continuous fun t => Zf z₀ b t ω := fun ω => continuous_iff_continuousAt.2 fun t => (hasDerivAt_Zf (hbc ω) t).continuousAt
  have hpt : ∀ ω, Continuous fun p : ℝ × ℝ => Zf z₀ b p.1 ω + p.2 • e := fun ω => ((hZc ω).comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hmaps : ∀ ω, MapsTo (fun p : ℝ × ℝ => Zf z₀ b p.1 ω + p.2 • e) (Icc (((0 : ℝ≥0) : ℝ)) (min (T : ℝ) (S ω)) ×ˢ univ) O := fun ω p hp =>
    hKO (hf ω p.1 (hrg hp.1).1 (hrg hp.1).2 p.2)
  have hZad : ∀ r : ℝ≥0, Measurable[𝓕 r] (Zp z₀ b e B r) := fun r =>
    (measurable_Zf z₀ hbc fun s hs => (hbm s).mono (𝓕.mono hs) le_rfl).add ((hB.2.1 r).smul_const e)
  have hZm : Measurable (Function.uncurry (Zp z₀ b e B)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuous_Zp (hbc ω) (hBc ω)) fun r => (hZad r).mono (𝓕.le r) le_rfl
  have hbmm : Measurable (Function.uncurry b) := measurable_uncurry_of_continuous_of_measurable hbc fun r => (hbm r).mono (𝓕.le r) le_rfl
  have hSm : Measurable S := measurable_of_Iic fun r => 𝓕.le r _ (hS r)
  have hgenm : Measurable fun p : Ω × ℝ => gen g e (Zp z₀ b e B p.2.toNNReal p.1) (b p.2.toNNReal p.1) := by
    have h5 : Measurable fun p : Ω × ℝ => (p.2.toNNReal, p.1) := (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
    have h6 : Measurable fun p : Ω × ℝ => Zp z₀ b e B p.2.toNNReal p.1 := hZm.comp h5
    have h7 : Measurable fun p : Ω × ℝ => b p.2.toNNReal p.1 := hbmm.comp h5
    refine Measurable.add ?_ (((measurable_De e (De e g)).comp h6).const_mul _)
    exact ((ContinuousLinearMap.apply ℝ ℝ).flip.continuous₂.measurable.comp (((measurable_fderiv ℝ g).comp h6).prodMk h7))
  have hgenM : ∀ σ : Ω → ℝ≥0, Measurable σ → Measurable fun ω => ∫ u in (0 : ℝ)..σ ω, gen g e (Zp z₀ b e B u.toNNReal ω) (b u.toNNReal ω) := by
    intro σ hσ
    have h5 : (fun ω => ∫ u in (0 : ℝ)..σ ω, gen g e (Zp z₀ b e B u.toNNReal ω) (b u.toNNReal ω)) =
        fun ω => ∫ u, ({p : Ω × ℝ | 0 < p.2 ∧ p.2 ≤ σ p.1}.indicator
          (fun p : Ω × ℝ => gen g e (Zp z₀ b e B p.2.toNNReal p.1) (b p.2.toNNReal p.1))) (ω, u) := by
      funext ω
      rw [intervalIntegral.integral_of_le (σ ω).coe_nonneg, ← integral_indicator measurableSet_Ioc]
      rfl
    rw [h5]
    refine (StronglyMeasurable.integral_prod_right' (ν := volume) (Measurable.stronglyMeasurable (hgenm.indicator ?_))).measurable
    exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd ((hσ.comp measurable_fst).coe_nnreal_real))
  have hfs : ∀ r : ℝ≥0, ∀ ω, fieldStopped Φ Φ2 Ψ B S 0 r ω = g (Zp z₀ b e B (min r (S ω)) ω) -
      ∫ u in (0 : ℝ)..(min r (S ω) : ℝ≥0), gen g e (Zp z₀ b e B u.toNNReal ω) (b u.toNNReal ω) := by
    intro r ω
    simp only [fieldStopped]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (min r (S ω)).coe_nonneg] at hu
    simp only [fieldGen, gen, Zp, Real.coe_toNNReal _ hu.1, Φ2, Ψ]
  have hXm : ∀ r : ℝ≥0, Measurable (fieldStopped Φ Φ2 Ψ B S 0 r) := by
    intro r
    rw [funext (hfs r)]
    have h5 : Measurable fun ω => min r (S ω) := measurable_const.min hSm
    exact (hgm.comp (hZm.comp (h5.prodMk measurable_id))).sub (hgenM _ h5)
  have key := integral_mul_fieldStopped_sub_eq_zero (Φ := Φ) (Φ1 := Φ1) (Φ2 := Φ2) (Ψ := Ψ) (C := C') (s := 0) (t := T) hB hBc zero_le hS (fun _ => zero_le)
    (fun ω r hr x => hasDerivAt_line (n := 2) hO hg e _ x (hKO (hf ω r (hrg hr).1 (hrg hr).2 x)))
    (fun ω r hr x => hasDerivAt_line (n := 1) hO hd1 e _ x (hKO (hf ω r (hrg hr).1 (hrg hr).2 x)))
    (fun ω r hr x y => by
      have h5 := abs_sub_le_of_hasDerivAt (f := Φ2 r ω) (C := C) (fun x => hasDerivAt_line (n := 0) hO hd2 e _ x (hKO (hf ω r (hrg hr).1 (hrg hr).2 x)))
        (fun x => h3 _ (hf ω r (hrg hr).1 (hrg hr).2 x)) y x
      exact h5.trans (mul_le_mul_of_nonneg_right hCC (abs_nonneg _)))
    (fun ω x a c ha hac hc => by
      have ha' : 0 ≤ a := by simpa using ha
      have h5 : ∀ u ∈ uIcc a c, HasDerivAt (fun u => Φ u ω x) (Ψ u ω x) u := by
        intro u hu
        rw [uIcc_of_le hac] at hu
        have h6 := hKO (hf ω u (ha'.trans hu.1) (hu.2.trans (hc.trans (min_le_right _ _))) x)
        have h7 : HasFDerivAt g (fderiv ℝ g (Zf z₀ b u ω + x • e)) (Zf z₀ b u ω + x • e) :=
          ((hg.contDiffAt (hO.mem_nhds h6)).differentiableAt (by simp)).hasFDerivAt
        exact h7.comp_hasDerivAt u ((hasDerivAt_Zf (hbc ω) u).add_const (x • e))
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt h5 ?_).symm
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hac]
      refine ContinuousOn.clm_apply (hfd.comp ((hZc ω).add continuous_const).continuousOn fun u hu => ?_) ((hbc ω).comp continuous_real_toNNReal).continuousOn
      exact hKO (hf ω u (ha'.trans hu.1) (hu.2.trans (hc.trans (min_le_right _ _))) x))
    (fun ω => (hfd.comp (hpt ω).continuousOn (hmaps ω)).clm_apply ((hbc ω).comp (continuous_real_toNNReal.comp continuous_fst)).continuousOn)
    (fun ω => hd2.continuousOn.comp (hpt ω).continuousOn (hmaps ω))
    (fun ω r hr x => (h0 _ (hf ω r (hrg hr).1 (hrg hr).2 x)).trans hCC)
    (fun ω r hr x => (h1' _ (hf ω r (hrg hr).1 (hrg hr).2 x)).trans hCC)
    (fun ω r hr x => (h2 _ (hf ω r (hrg hr).1 (hrg hr).2 x)).trans hCC)
    (fun ω r hr x => by
      have h5 := (fderiv ℝ g (Zf z₀ b r ω + x • e)).le_of_opNorm_le (h1 _ (hf ω r (hrg hr).1 (hrg hr).2 x)) (b r.toNNReal ω)
      refine (Real.norm_eq_abs _ ▸ h5).trans ?_
      have h6 := mul_le_mul_of_nonneg_left (hbM r.toNNReal ω) hC0
      have := mul_nonneg hC0 (norm_nonneg e)
      simp only [C']; nlinarith)
    (fun r _ _ => by
      have h5 : (fun ω => Φ1 r ω (B r ω)) = fun ω => De e g (Zp z₀ b e B r ω) := rfl
      rw [h5]; exact (measurable_De e g).comp (hZad r))
    (fun r _ _ => by
      have h5 : (fun ω => Φ2 r ω (B r ω)) = fun ω => De e (De e g) (Zp z₀ b e B r ω) := rfl
      rw [h5]; exact (measurable_De e (De e g)).comp (hZad r))
    (fun r _ _ => hXm r) (ξ := fun _ => 1) measurable_const (fun _ => by simp)
  have hgS : Integrable (fun ω => g (Zp z₀ b e B (S ω) ω)) P :=
    Integrable.of_bound (hgm.comp (hZm.comp (hSm.prodMk measurable_id))).aestronglyMeasurable C (.of_forall fun ω => h0 _ (hin ω _ le_rfl))
  have hgb : ∀ ω, ∀ u ∈ Ioc (0 : ℝ) (S ω), ‖gen g e (Zp z₀ b e B u.toNNReal ω) (b u.toNNReal ω)‖ ≤ C * M + 1 / 2 * C := by
    intro ω u hu
    have hK := hin ω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((fderiv ℝ g _).le_of_opNorm_le (h1 _ hK) _).trans (mul_le_mul_of_nonneg_left (hbM _ _) hC0)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (h2 _ hK) (by norm_num)
  have hIS : Integrable (fun ω => ∫ u in (0 : ℝ)..S ω, gen g e (Zp z₀ b e B u.toNNReal ω) (b u.toNNReal ω)) P := by
    refine Integrable.of_bound (hgenM S hSm).aestronglyMeasurable ((C * M + 1 / 2 * C) * T) (.of_forall fun ω => ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * M + 1 / 2 * C) fun u hu => ?_).trans ?_
    · rw [uIoc_of_le (S ω).coe_nonneg] at hu
      exact hgb ω u hu
    · rw [sub_zero, abs_of_nonneg (S ω).coe_nonneg]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hST ω)) (by positivity)
  refine ⟨hgS, hIS, ?_⟩
  have h5 : ∀ ω, (1 : ℝ) * (fieldStopped Φ Φ2 Ψ B S 0 T ω - fieldStopped Φ Φ2 Ψ B S 0 0 ω) =
      g (Zp z₀ b e B (S ω) ω) - (∫ u in (0 : ℝ)..S ω, gen g e (Zp z₀ b e B u.toNNReal ω) (b u.toNNReal ω)) - g z₀ := by
    intro ω
    rw [hfs, hfs, min_eq_right (hST ω), min_eq_left zero_le, hz0]
    simp
  replace key := (integral_congr_ae (.of_forall fun ω => (h5 ω).symm)).trans key
  have h6 := integral_sub (hgS.sub hIS) (integrable_const (g z₀))
  simp only [Pi.sub_apply] at h6
  rw [h6, integral_sub hgS hIS, integral_const] at key
  simp only [probReal_univ, one_smul] at key
  linarith

end IGBlueprint.Lib.N78_Mth
