import IGBlueprint.Lib.N29_4FlatMart
import IGBlueprint.Lib.N21_3HitBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint.Lib Semimart InteractingSLE MathFin MathFin.LevyQuadraticSums

/-- Quantitative version of flat-bracket constancy: a martingale increment
on an event where its bracket increment is small has small truncated
second moment. -/
theorem small_bracket_increment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) (hM2 : Martingale (fun t x=>M t x^2-A t x) F P)
    (hMc : ∀ x,Continuous (M · x)) (hAc : ∀ x,Continuous (A · x)) (hAm : ∀ x,Monotone (A · x))
    {K L ε : ℝ} (hK : ∀ t x,|M t x|≤K) (hL : ∀ t x,|A t x|≤L) (hε : 0<ε)
    {s t : ℝ≥0} (hst : s≤t) :
    (∫ x,({x : Ω| A t x-A s x<ε}).indicator (fun x=>(M t x-M s x)^2) x∂P)≤ε := by
  let B (v : ℝ≥0) (x : Ω) := A v x-A (min v s) x
  have hAa := stronglyAdapted_of_martingale_sq_sub hM hM2
  have hBc (x : Ω) : Continuous fun v=>B v x := (hAc x).sub ((hAc x).comp (continuous_id.min continuous_const))
  have hBa (v : ℝ≥0) : Measurable[F v] (B v) := ((hAa v).sub ((hAa (min v s)).mono (F.mono (min_le_left _ _)))).measurable
  have hB0 (x : Ω) : B 0 x=0 := by simp [B]
  let Y (v : ℝ≥0) (x : Ω) := B v x/ε
  let τ := hitTime Y t
  have hτ : IsStoppingTime F (fun x=>(τ x:WithTop ℝ≥0)) := isStoppingTime_hitTime (fun v=>(hBa v).div_const ε) (fun x=>(hBc x).div_const ε) t
  have hτT (x : Ω) : τ x≤t := hitTime_le _ _ _
  have hτs (x : Ω) : s≤τ x := by
    have he : ¬ MathFin.exitTime Y 1 x ≤ (s:WithTop ℝ≥0) := by
      intro he
      obtain ⟨v,hv,hh⟩ := (MathFin.exitTime_le_iff (fun x=>(hBc x).div_const ε) 1 s x).1 he
      have hz : B v x=0 := by simp [B,min_eq_left hv.2]
      simp [hz] at hh
      norm_num at hh
    apply WithTop.coe_le_coe.1
    rw [coe_hitTime]
    exact le_min (le_of_lt (lt_of_not_ge he)) (WithTop.coe_le_coe.2 hst)
  have hτD (x : Ω) (hx : A t x-A s x<ε) : τ x=t := by
    apply hitTime_eq_cap_of_bound hBc hε t x
    intro v hv
    change |B v x|<ε
    rw [abs_of_nonneg (sub_nonneg.2 (hAm x (min_le_left _ _)))]
    by_cases h : v≤s
    · simpa [B,min_eq_left h] using hε
    · simp [B,min_eq_right (le_of_not_ge h)]
      exact (sub_le_sub_right (hAm x hv) _).trans_lt hx
  have hstep (x : Ω) : A (τ x) x-A s x≤ε := by
    have hh := abs_at_capped_hit hBc hB0 hε t t x
    rw [min_eq_right (hτT x),abs_of_nonneg (sub_nonneg.2 (hAm x (min_le_left _ _)))] at hh
    simpa [B,min_eq_right (hτs x)] using hh
  let M' (v : ℝ≥0) (x : Ω) := M (min v (τ x)) x
  let A' (v : ℝ≥0) (x : Ω) := A (min v (τ x)) x
  have hM' : Martingale M' F P := martingale_stopE hM hMc hτ
  have hM2' : Martingale (fun v x=>M' v x^2-A' v x) F P := martingale_stopE hM2 (fun x=>((hMc x).pow 2).sub (hAc x)) hτ
  have hK' (v : ℝ≥0) (x : Ω) := hK (min v (τ x)) x
  have he := integral_mul_sq_increment_sub hM' hM2' hK' hst (V:=fun _=>(1:ℝ)) stronglyMeasurable_const (C:=1) (by simp)
  simp only [one_mul,M',A',min_eq_left (hτs _),min_eq_right (hτT _)] at he
  have hsq : Integrable (fun x=>(M (τ x) x-M s x)^2) P := by
    have hh := (memLp_of_abs_le (P:=P) (((hM'.1 t).mono (F.le t)).sub ((hM.1 s).mono (F.le s))).aestronglyMeasurable
      (fun x=>abs_sub_le_two_mul hK _ _ x) 2).integrable_sq
    simpa [M',min_eq_right (hτT _)] using hh
  have hAi : Integrable (fun x=>A (τ x) x-A s x) P := by
    have hh := stronglyAdapted_of_martingale_sq_sub hM' hM2'
    have hi := Integrable.of_bound (μ:=P) ((hh t).mono (F.le t)).aestronglyMeasurable L (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs,A'] using hL (min t (τ x)) x)
    have hi' : Integrable (fun x=>A (τ x) x) P := by
      have he : A' t = fun x=>A (τ x) x := by funext x;simp [A',min_eq_right (hτT x)]
      rw [he] at hi
      exact hi
    have hj : Integrable (A s) P := Integrable.of_bound (μ:=P) ((hAa s).mono (F.le s)).aestronglyMeasurable L (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hL s x)
    exact hi'.sub hj
  have he' : (∫ x,(M (τ x) x-M s x)^2-(A (τ x) x-A s x)∂P)=0 := by simpa [M',A',min_eq_left (hτs _),min_eq_right (hτT _)] using he
  rw [integral_sub hsq hAi,sub_eq_zero] at he'
  let D := {x : Ω|A t x-A s x<ε}
  have hDm : MeasurableSet D := measurableSet_lt (((hAa t).mono (F.le t)).measurable.sub ((hAa s).mono (F.le s)).measurable) measurable_const
  have hfi := ((memLp_of_abs_le (P:=P) ((((hM.1 t).mono (F.le t)).sub ((hM.1 s).mono (F.le s))).aestronglyMeasurable) (fun x=>abs_sub_le_two_mul hK _ _ x) 2).integrable_sq).indicator hDm
  calc
    _ ≤ ∫ x,(M (τ x) x-M s x)^2∂P := by
      apply integral_mono hfi hsq
      intro x
      by_cases hx:x∈D
      · simp [D,hx,hτD x hx]
      · simp [D,hx,sq_nonneg]
    _ = ∫ x,A (τ x) x-A s x∂P := he'
    _ ≤ ε := by simpa using integral_mono hAi (integrable_const ε) hstep

end IGBlueprint.Lib.N21_3
