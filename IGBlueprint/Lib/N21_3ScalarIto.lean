import IGBlueprint.Lib.N21_3SmoothBounded

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Classical
namespace IGBlueprint.Lib.N21_3
open Semimart

theorem scalar_ItoData_bounds {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
    {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P F X M b a K) {T : ℝ≥0}
    (hbT : ∀ i u x,(T:ℝ)<u→b i u x=0) (haT : ∀ i j u x,(T:ℝ)<u→a i j u x=0)
    (hpsd : ∀ u x (v : ι→ℝ),0≤∑ i,∑ j,a i j u x*(v i*v j))
    {R : ℝ} (hR : 0≤R) (hX : ∀ t x,‖X t x‖≤R) {g : (ι→ℝ)→ℝ} (hg : ContDiff ℝ 3 g) :
    let N := itoProc g X b a
    let α (u : ℝ) (x : Ω) := brGen g g (X u.toNNReal x) (fun i j=>a i j u x)
    let A (t : ℝ≥0) (x : Ω) := ∫ u in (0:ℝ)..t,α u x
    Martingale N F P ∧ Martingale (fun t x=>N t x^2-A t x) F P ∧
    (∀ x,Continuous (N · x)) ∧ (∀ x,Continuous (A · x)) ∧ (∀ x,Monotone (A · x)) ∧
    ∃ C D,(∀ t x,|N t x|≤C) ∧ ∀ t x,|A t x|≤D := by
  intro N α A
  obtain ⟨K',h'⟩ := ItoData_comp_smooth_bdd h hbT haT hpsd hR hX (κ:=Fin 1) (f:=fun _=>g) (fun _=>hg)
  have hαm (x : Ω) : Measurable fun u=>α u x := h'.a_meas 0 0 x
  have hαb (u : ℝ) (x : Ω) : |α u x|≤K' := h'.a_bdd 0 0 u x
  have hα0 (u : ℝ) (x : Ω) : 0≤α u x := h'.a_nonneg 0 u x
  have hαT (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : α u x=0 := by simp [α,brGen,haT,hu]
  have hi (x : Ω) (s t : ℝ) : IntervalIntegrable (fun u=>α u x) volume s t := intervalIntegrable_of_bdd (hαm x) (fun u=>hαb u x) s t
  refine ⟨h'.mart 0,?_,h'.cont 0,?_,?_,K',K'*T,h'.bdd 0,?_⟩
  · simpa [sq,A,N,α,Ab] using h'.bracket 0 0
  · intro x
    exact (intervalIntegral.continuous_primitive (hi x) 0).comp NNReal.continuous_coe
  · intro x s t hst
    have he := intervalIntegral.integral_add_adjacent_intervals (hi x 0 s) (hi x s t)
    have hn := intervalIntegral.integral_nonneg (μ:=volume) (NNReal.coe_le_coe.2 hst) (fun u _=>hα0 u x)
    change (∫ u in (0:ℝ)..s,α u x)≤∫ u in (0:ℝ)..t,α u x
    linarith
  · intro t x
    exact abs_integral_le_of_vanish (hαm x) (fun u=>hαb u x) (fun u hu=>hαT u x hu) t

end IGBlueprint.Lib.N21_3
