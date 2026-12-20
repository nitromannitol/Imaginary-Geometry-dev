import IGBlueprint.Lib.N22_1CommonGaussian
import IGBlueprint.Lib.N22_1GaussianReader

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Shared collar tests with convergent mean difference and equal
independent Gaussian residuals give the same conditional law in the
two Gaussian experiments. -/
theorem common_conditional_gaussian_retained_reader {Ω Ξ Y A : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Y] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {H : Ω→A} {G : Ξ→A}
    (res : A→Y) (hres : Measurable res) (hH : Measurable H) (hG : Measurable G)
    {f : ℕ→Y→ℝ} (hf : ∀ n,Measurable (f n))
    (a b : ℕ→ℝ) (m n : ℝ) {X E F : Ω→ℝ} {Z D L : Ξ→ℝ}
    (hX : TendstoInMeasure P (fun k ω=>f k (res (H ω))-a k) atTop X)
    (hZ : TendstoInMeasure Q (fun k ω=>f k (res (G ω))-b k) atTop Z)
    (hDiff : Tendsto (fun k=>b k-a k) atTop (𝓝 (n-m)))
    (hE : Measurable E) (hD : Measurable D) (hEI : IndepFun H E P) (hDI : IndepFun G D Q)
    (v : ℝ≥0) (hEL : P.map E=gaussianReal 0 v) (hDL : Q.map D=gaussianReal 0 v)
    (hF : F=ᵐ[P] fun ω=>X ω+E ω+m)
    (hL : L=ᵐ[Q] fun ω=>Z ω+D ω+n) :
    ∃ r : Y→ℝ,Measurable r ∧
      Given P H F (fun y=>gaussianReal (r (res y)) v) ∧
      Given Q G L (fun y=>gaussianReal (r (res y)) v) := by
  obtain ⟨r,hr,hP,hQ⟩ := common_predictor_read (H:=res∘H) (G:=res∘G) hf a b hX hZ hDiff
  let R (y : Y) := r y+m
  have hR : Measurable R := hr.add_const _
  refine ⟨R,hR,?_,?_⟩
  · apply given_gaussian_of_reader hH hE hEI hEL (hR.comp hres)
    filter_upwards [hP,hF] with ω hr' hf'
    change F ω=r (res (H ω))+m+E ω
    simp only [Function.comp_apply] at hr'
    rw [hr',hf']
    ring
  · apply given_gaussian_of_reader hG hD hDI hDL (hR.comp hres)
    filter_upwards [hQ,hL] with ω hr' hl'
    change L ω=r (res (G ω))+m+D ω
    simp only [Function.comp_apply] at hr'
    rw [hr',hl']
    ring

end IGBlueprint.Lib.N22_1
