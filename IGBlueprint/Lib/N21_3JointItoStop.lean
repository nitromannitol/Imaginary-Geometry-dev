import IGBlueprint.Lib.N21_3ModeItoLocalize
import IGBlueprint.Lib.SemimartExit

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_3
open Semimart

/-- Add a continuous scalar martingale with known mixed brackets to the
bounded vector, localizing the extra coordinate at a finite stopping time. -/
theorem joint_ItoData_stop {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : ι → ℝ≥0 → Ω → ℝ} {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ}
    (h : ItoData P F (Mv M) M (fun _ _ _=>0) a K)
    {B : ℝ≥0 → Ω → ℝ} {d : ℝ → Ω → ℝ} {v : ι → ℝ → Ω → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hB : Martingale B F P) (hBc : ∀ x,Continuous fun t=>B t x)
    (hds : Martingale (fun t x=>B t x*B t x-∫ u in (0:ℝ)..t,d u x) F P)
    (hvs : ∀ i,Martingale (fun t x=>M i t x*B t x-∫ u in (0:ℝ)..t,v i u x) F P)
    (hd : ∀ u x,0 ≤ d u x ∧ |d u x|≤R) (hv : ∀ i u x,|v i u x|≤R)
    (hdm : ∀ x,Measurable fun u=>d u x) (hvm : ∀ i x,Measurable fun u=>v i u x)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun x=>(τ x:WithTop ℝ≥0)))
    (hBb : ∀ t x,|B (min t (τ x)) x|≤R) :
    let N : Option ι → ℝ≥0 → Ω → ℝ := fun i=>i.elim B M
    let A : Option ι → Option ι → ℝ → Ω → ℝ := fun i j=>
      match i,j with
      | none,none=>d
      | some i,none=>v i
      | none,some j=>v j
      | some i,some j=>a i j
    ItoData P F (Mv (fun i t x=>N i (min t (τ x)) x)) (fun i t x=>N i (min t (τ x)) x)
      (fun _ _ _=>0) (fun i j u x=>trunc (τ x) (fun w=>A i j w x) u) (max K R) := by
  intro N A
  have hKR : 0 ≤ max K R := le_trans h.K_nonneg (le_max_left _ _)
  have hNb (i : Option ι) (t : ℝ≥0) (x : Ω) : |N i (min t (τ x)) x| ≤ max K R := by
    cases i with
    | none => exact (hBb t x).trans (le_max_right _ _)
    | some i => exact (h.bdd i _ x).trans (le_max_left _ _)
  have hNm (i : Option ι) : Martingale (N i) F P := by cases i <;> first | exact hB | exact h.mart _
  have hNc (i : Option ι) (x : Ω) : Continuous fun t=>N i t x := by cases i <;> first | exact hBc x | exact h.cont _ x
  have hAb (i j : Option ι) (u : ℝ) (x : Ω) : |A i j u x| ≤ max K R := by
    cases i <;> cases j <;> first | exact (hd u x).2.trans (le_max_right _ _) | exact (hv _ u x).trans (le_max_right _ _) | exact (h.a_bdd _ _ u x).trans (le_max_left _ _)
  have hAm (i j : Option ι) (x : Ω) : Measurable fun u=>A i j u x := by
    cases i <;> cases j <;> first | exact hdm x | exact hvm _ x | exact h.a_meas _ _ x
  have hAn (i : Option ι) (u : ℝ) (x : Ω) : 0 ≤ A i i u x := by
    cases i <;> first | exact (hd u x).1 | exact h.a_nonneg _ u x
  have hAs (i j : Option ι) : Martingale (fun t x=>N i t x*N j t x-Semimart.Ab A i j t x) F P := by
    cases i <;> cases j
    · exact hds
    · simpa [N,A,Semimart.Ab,mul_comm] using hvs _
    · exact hvs _
    · exact h.bracket _ _
  refine ⟨hKR,fun i=>martingale_stopE (hNm i) (hNc i) hτ,hNb,
    fun i x=>(hNc i x).comp (continuous_id.min continuous_const),?_,
    fun i j u x=>abs_trunc_le (τ x) hKR (fun w=>hAb i j w x) u,?_,
    fun i j x=>measurable_trunc (τ x) (hAm i j x),fun _ _ _=>by simp [hKR],
    fun _ _=>measurable_const,?_,?_⟩
  · intro i j
    have hc (x : Ω) : Continuous fun t : ℝ≥0=>Semimart.Ab A i j t x := by
      unfold Semimart.Ab
      exact (intervalIntegral.continuous_primitive (fun p q=>intervalIntegrable_of_bdd (hAm i j x) (hAb i j · x) p q) 0).comp NNReal.continuous_coe
    have hs := martingale_stopE (hAs i j) (fun x=>((hNc i x).mul (hNc j x)).sub (hc x)) hτ
    convert hs using 1
    funext t x
    unfold Semimart.Ab
    rw [integral_trunc (τ x) (hAm i j x) hKR (fun w=>hAb i j w x) t]
  · intro i u x
    unfold trunc
    split_ifs
    · exact hAn i u x
    · exact le_rfl
  · intro t x
    ext i
    simp [Mv,Dv]
  · intro t
    letI := F t
    exact (measurable_pi_iff.2 (fun i=>((martingale_stopE (hNm i) (hNc i) hτ).1 t).measurable)).stronglyMeasurable

end IGBlueprint.Lib.N21_3
