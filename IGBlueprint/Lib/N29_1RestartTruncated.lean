import IGBlueprint.Lib.N29_1RestartBank
import IGBlueprint.Lib.N29_1BankTelescope

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint LQGMetric InteractingSLE.GFF

/-- On a disk restart with its absolute GFF marginal, centered mass-zero
test differences converge to zero in measure whenever their variances vanish.
This applies even if the individual test pairings have no limits. -/
theorem given_mass_zero_tendstoInMeasure {Ω X : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Window} (hVU : V ≤ U) (hV : (points V).Nonempty)
    {r : ℝ} (hr : 0 < r) {F : Ω → X} {H : Ω → ModField V r}
    {K : X → Measure (ModField V r)} (hG : Given P F H K)
    (m : X → ℂ → ℝ)
    (hK : ∀ᵐ x ∂P.map F,
      GFF (gffLaw U (m x)) id (m x) ∧
      K x = (gffLaw U (m x)).map (reduceField r ∘ restrictField V))
    (φ : ℕ → X → Test V) (hφ : ∀ n z, Measurable fun x => φ n x z)
    (hzero : ∀ n x, mass (φ n x) = 0)
    (M : ℕ → X → ℝ) (hMm : ∀ n, Measurable (M n))
    (hM : ∀ n, ∀ᵐ x ∂P.map F, M n x = ∫ z, m x z * φ n x z)
    (hlim : ∀ᵐ x ∂P.map F, Tendsto (fun n => greenCov (points U) (φ n x) (φ n x)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => (H ω).rep (φ n (F ω))-M n (F ω)) atTop (fun _ => 0) := by
  let Z := fun n (z : X × ModField V r) => z.2.rep (φ n z.1)-M n z.1
  let f := fun n z => min 1 |Z n z|
  have hEval (n : ℕ) : Measurable fun z : X × ModField V r => z.2.rep (φ n z.1) :=
    (N29_2.measurable_pairing_of_testEval (φ n) (hφ n)).comp
      (((measurable_rep_window hV hr).comp measurable_snd).prodMk measurable_fst)
  have hZ (n : ℕ) : Measurable (Z n) := (hEval n).sub ((hMm n).comp measurable_fst)
  have hf (n : ℕ) : Measurable (f n) := measurable_const.min (hZ n).abs
  have hb (n : ℕ) (z : X × ModField V r) : ‖f n z‖ ≤ 1 := by
    change |min 1 (|Z n z|)| ≤ 1
    rw [abs_of_nonneg (le_min (by norm_num) (abs_nonneg _))]
    exact min_le_left _ _
  let v := fun n x => ∫ y, f n (x,y) ∂K x
  have hI (n : ℕ) := integral_given_bounded hG (hf n) (hb n) (v := v n) (Eventually.of_forall fun _ => rfl)
  have hbounds (n : ℕ) : ∀ᵐ x ∂P.map F, 0 ≤ v n x ∧
      v n x ≤ min 1 (Real.sqrt (greenCov (points U) (φ n x) (φ n x))) := by
    filter_upwards [hK,hM n] with x ⟨hLaw,hKx⟩ hMx
    dsimp [v]
    have hmap : Measurable (reduceField r ∘ (restrictField (U := U) V)) :=
      (show Measurable (reduceField (U := V) r) from fun _ h => h).comp (N25_2.measurable_restrictField hVU)
    have hfun : Measurable fun y : ModField V r => f n (x,y) :=
      (hf n).comp (show Measurable (fun y : ModField V r => (x,y)) from measurable_const.prodMk measurable_id)
    rw [hKx,integral_map hmap.aemeasurable hfun.aestronglyMeasurable]
    let ψ := testIncl V U (φ n x)
    have hval (g : Fld U) : (reduceField r (restrictField V g)).rep (φ n x) = g ψ := by
      rw [rep_reduce_apply_mass_zero hV hr _ (hzero n x),N25_2.restrictField_eq hVU]
      rfl
    have hψ : (ψ : ℂ → ℝ) = φ n x := coe_testIncl hVU _
    simpa only [f,Z,Function.comp_apply,hval,hMx,hψ] using gff_centered_truncated_bound hLaw ψ
  have hlimit : ∀ᵐ x ∂P.map F, Tendsto (fun n => v n x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 hbounds,hlim] with x hb hv
    have hs := (Real.continuous_sqrt.tendsto 0).comp hv
    have hs' := (tendsto_const_nhds (x := (1 : ℝ))).min hs
    simp only [Real.sqrt_zero,min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hs'
    exact squeeze_zero (fun n => (hb n).1) (fun n => (hb n).2) hs'
  have hVlim : ∀ᵐ ω ∂P, Tendsto (fun n => v n (F ω)) atTop (𝓝 0) :=
    ae_of_ae_map hG.1 (p := fun x => Tendsto (fun n => v n x) atTop (𝓝 0)) hlimit
  have hVb : ∀ n, ∀ᵐ ω ∂P, ‖v n (F ω)‖ ≤ 1 := by
    intro n
    have hh := ae_of_ae_map hG.1 (p := fun x => 0 ≤ v n x ∧
      v n x ≤ min 1 (Real.sqrt (greenCov (points U) (φ n x) (φ n x)))) (hbounds n)
    filter_upwards [hh] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
    exact hw.2.trans (min_le_left _ _)
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hI n).1.aestronglyMeasurable) (integrable_const _) hVb hVlim
  simp only [integral_zero] at hconv
  apply tendstoInMeasure_zero_of_truncated (fun n => (hZ n).comp_aemeasurable (hG.1.prodMk hG.2.1))
  change Tendsto (fun n => ∫ ω, f n (F ω,H ω) ∂P) atTop (𝓝 0)
  have he : (fun n => ∫ ω, f n (F ω,H ω) ∂P) = fun n => ∫ ω, v n (F ω) ∂P :=
    funext fun n => (hI n).2
  rw [he]
  exact hconv

end IGBlueprint.Lib.N29_1
