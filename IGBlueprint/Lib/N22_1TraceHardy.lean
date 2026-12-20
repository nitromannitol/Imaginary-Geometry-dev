import IGBlueprint.Lib.N21_2BanksAll
import IGBlueprint.Lib.N21_3Kern
import QuantumZipper.Proofs.GFF.K3.BubbleHardy

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 QuantumZipper QuantumZipper.K3 InteractingSLE

/-- A generated plane trace meets all sufficiently small positive
circles about its entrance point. -/
theorem trace_meets_small_circles_to {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) :
    ∃ R : ℝ,0<R ∧ ∀ r : ℝ,0 < r → r < R →∃ z∈e.trace t,‖z‖=r := by
  have hf := (he.2.2.2 t le_rfl).2.1.1
  obtain ⟨z,hz,hz0⟩ := exists_ne_zero_of_reciprocalDisk hf (zero_mem_trace e t)
  obtain ⟨u,hu,rfl⟩ := (mem_insert_iff.1 hz).resolve_left hz0
  refine ⟨‖e.η u‖,norm_pos_iff.2 hz0,fun r hr hR=>?_⟩
  have hlim := ((continuous_norm.tendsto (0:ℂ)).comp he.1)
  rw [norm_zero] at hlim
  obtain ⟨v,hvr⟩ := (eventually_atBot.1 (hlim.eventually (gt_mem_nhds hr)))
  let w := min v u
  have hw : w≤u := min_le_right _ _
  have hwr : ‖e.η w‖≤r := (hvr _ (min_le_left _ _)).le
  have hcont : ContinuousOn (fun x=>‖e.η x‖) (Icc w u) :=
    (he.2.2.1.norm).mono (fun x hx=>hx.2.trans hu)
  obtain ⟨x,hx,hEq⟩ := intermediate_value_Icc hw hcont ⟨hwr,hR.le⟩
  exact ⟨e.η x,mem_insert_of_mem _ ⟨x,hx.2.trans hu,rfl⟩,hEq⟩

/-- An annulus Hardy bound controls the square integral on the entire
small interior ball for tests vanishing on the trace. -/
theorem trace_small_ball_L2_to {e : PlaneRay} {t : ℝ} (he : e.geometricTo t) :
    ∃ R : ℝ,0<R ∧ ∀ r : ℝ,0 < r → r ≤ R →∀ f : ℂ→ℝ,
      f∈zeroSpace (e.outside t) →
      (∫ z in ball 0 r,f z^2)≤4*Real.pi^2*r^2*(∫ z,‖fderiv ℝ f z‖^2) := by
  obtain ⟨R,hR,hTrace⟩ := trace_meets_small_circles_to he
  refine ⟨R,hR,fun r hr hrR f hf=>?_⟩
  let a (n : ℕ) := r/((n:ℝ)+2)
  have ha (n : ℕ) : 0<a n := by unfold a;positivity
  have har (n : ℕ) : a n<r := by
    unfold a
    exact div_lt_self hr (by have h : (0:ℝ)≤n := Nat.cast_nonneg _;linarith)
  let S (n : ℕ) : Set ℂ := {z|a n<‖z‖ ∧ ‖z‖<r}
  have hSm (n : ℕ) : MeasurableSet (S n) := (measurableSet_lt measurable_const continuous_norm.measurable).inter (measurableSet_lt continuous_norm.measurable measurable_const)
  have hSmono : Monotone S := by
    intro n m hnm z hz
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)) hz.1,hz.2⟩
  have hS : ⋃ n,S n=ball 0 r\{0} := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨mem_ball_zero_iff.2 hn.2,fun hz=>by have hh := hn.1;rw [mem_singleton_iff.1 hz,norm_zero] at hh;exact (not_lt_of_ge (ha n).le) hh⟩
    · intro hz
      have hz0 : 0<‖z‖ := norm_pos_iff.2 hz.2
      obtain ⟨n,hn⟩ := exists_nat_gt (r/‖z‖)
      refine ⟨n,?_,mem_ball_zero_iff.1 hz.1⟩
      exact (div_lt_iff₀ (by positivity)).2 (by
        have h := (div_lt_iff₀ hz0).1 hn
        nlinarith)
  have hfint : Integrable (fun z=>f z^2) := (hf.1.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hf.2.1.mul_left (f:=f))
  have hDint : Integrable (fun z=>‖fderiv ℝ f z‖^2) :=
    (hf.1.continuous_fderiv (by simp)).norm.pow 2 |>.integrable_of_hasCompactSupport (by simpa [pow_two] using (hf.2.1.fderiv ℝ).norm.mul_left (f:=fun z=>‖fderiv ℝ f z‖))
  have hbound (n : ℕ) : (∫ z in S n,f z^2)≤4*Real.pi^2*r^2*(∫ z,‖fderiv ℝ f z‖^2) := by
    have hZ (ρ : ℝ) (hρ : ρ∈Ioo (a n) r) : ∃ z,‖z-0‖=ρ ∧ f z=0 := by
      obtain ⟨z,hz,hz'⟩ := hTrace ρ ((ha n).trans hρ.1) (hρ.2.trans_le hrR)
      exact ⟨z,by simpa using hz',image_eq_zero_of_notMem_tsupport (fun h=>((hf.2.2 h):z∈e.outside t) hz)⟩
    have h := hardy_annulus (hf.1.of_le (by simp)) hf.2.1 0 (ha n) (har n) hZ
    simp only [sub_zero] at h
    have hInt : IntegrableOn (fun z=>f z^2/‖z‖^2) (S n) := by
      refine Integrable.mono' ((hfint.const_mul ((a n)⁻¹^2)).integrableOn)
        ((hf.1.continuous.pow 2).measurable.div (continuous_norm.pow 2).measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hSm n)] with z hz
      change |f z^2/‖z‖^2|≤(a n)⁻¹^2*f z^2
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),mul_comm ((a n)⁻¹^2)]
      rw [div_eq_mul_inv,← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _))
        (inv_anti₀ (ha n) hz.1.le) 2) (sq_nonneg _)
    calc
      (∫ z in S n,f z^2) ≤ ∫ z in S n,r^2*(f z^2/‖z‖^2) := by
        apply integral_mono_ae hfint.integrableOn (hInt.const_mul _)
        filter_upwards [ae_restrict_mem (hSm n)] with z hz
        have hz0 := (ha n).trans hz.1
        rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hz0)]
        rw [mul_comm (r^2) (f z^2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.2.le 2) (sq_nonneg _)
      _ = r^2*(∫ z in S n,f z^2/‖z‖^2) := integral_const_mul ..
      _ ≤ r^2*(4*Real.pi^2*(∫ z in S n,‖fderiv ℝ f z‖^2)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ _ := by
        have hh := setIntegral_le_integral hDint (ae_of_all _ fun z=>sq_nonneg _) (s:=S n)
        calc _≤r^2*(4*Real.pi^2*(∫ z,‖fderiv ℝ f z‖^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (sq_nonneg _)
             _=_ := by ring
  have hlim : Tendsto (fun n=>∫ z in S n,f z^2) atTop (𝓝 (∫ z in ⋃ n,S n,f z^2)) :=
    tendsto_setIntegral_of_monotone hSm hSmono hfint.integrableOn
  have h := le_of_tendsto' hlim hbound
  rw [hS,setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton (0:ℂ)))] at h
  exact h

end IGBlueprint.Lib.N22_1
