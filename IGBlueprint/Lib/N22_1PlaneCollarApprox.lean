import IGBlueprint.Lib.N22_1PlaneCollarRange

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω→PlaneField}

/-- Every element of the plane collar Gaussian span has approximating
individual smooth mean-zero tests supported in that collar. -/
theorem exists_plane_collar_approx (hh : IsWholePlaneGFF h P) {X : Set ℂ}
    {v : Lp ℝ 2 P} (hv : v∈germSpan hh X) :
    ∃ φ : ℕ→TestC0,(∀ n,tsupport ((φ n).1 : ℂ→ℝ)⊆X) ∧
      Tendsto (fun n=>(memLp_pair hh (φ n)).toLp (pairProc h (φ n))) atTop (𝓝 v) := by
  let E (φ : TestC0) := (memLp_pair hh φ).toLp (pairProc h φ)
  let S := Submodule.span ℝ (E '' {φ : TestC0|tsupport (φ.1:ℂ→ℝ)⊆X})
  have hs (w : Lp ℝ 2 P) (hw : w∈S) : ∃ φ : TestC0,tsupport (φ.1:ℂ→ℝ)⊆X ∧ E φ=w := by
    apply Submodule.span_induction (p:=fun w _=>∃ φ : TestC0,tsupport (φ.1:ℂ→ℝ)⊆X ∧ E φ=w) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨φ,hφ,rfl⟩
      exact ⟨φ,hφ,rfl⟩
    · let φ : TestC0 := ⟨0,by simp⟩
      refine ⟨φ,by simp [φ],?_⟩
      change (memLp_pair hh φ).toLp (pairProc h φ)=0
      apply Lp.ext
      filter_upwards [(memLp_pair hh φ).coeFn_toLp,Lp.coeFn_zero ℝ 2 P] with ω hw hz
      rw [hw,hz]
      exact map_zero (h ω)
    · rintro x y hx hy ⟨φ,hφ,rfl⟩ ⟨ψ,hψ,rfl⟩
      let χ : TestC0 := ⟨φ.1+ψ.1,by
        change ∫ z,φ.1 z+ψ.1 z=0
        rw [integral_add (φ.1.continuous.integrable_of_hasCompactSupport φ.1.hasCompactSupport)
          (ψ.1.continuous.integrable_of_hasCompactSupport ψ.1.hasCompactSupport),φ.2,ψ.2,add_zero]⟩
      refine ⟨χ,(tsupport_add _ _).trans (union_subset hφ hψ),?_⟩
      apply Lp.ext
      filter_upwards [(memLp_pair hh χ).coeFn_toLp,(memLp_pair hh φ).coeFn_toLp,
        (memLp_pair hh ψ).coeFn_toLp,Lp.coeFn_add (E φ) (E ψ)] with ω hχ hφ' hψ' hadd
      change E χ ω= (E φ+E ψ) ω
      rw [hχ,hadd]
      change E φ ω=pairProc h φ ω at hφ'
      change E ψ ω=pairProc h ψ ω at hψ'
      change pairProc h χ ω=E φ ω+E ψ ω
      rw [hφ',hψ']
      exact map_add (h ω) φ.1 ψ.1
    · rintro c x hx ⟨φ,hφ,rfl⟩
      let χ : TestC0 := ⟨c • φ.1,by
        change ∫ z,c*φ.1 z=0
        rw [integral_const_mul,φ.2,mul_zero]⟩
      refine ⟨χ,(tsupport_smul_subset_right (fun _ : ℂ=>c) (⇑φ.1)).trans hφ,?_⟩
      apply Lp.ext
      filter_upwards [(memLp_pair hh χ).coeFn_toLp,(memLp_pair hh φ).coeFn_toLp,
        Lp.coeFn_smul c (E φ)] with ω hχ hφ' hsmul
      change E χ ω=(c • E φ) ω
      rw [hχ,hsmul]
      change E φ ω=pairProc h φ ω at hφ'
      change pairProc h χ ω=c*E φ ω
      rw [hφ']
      exact map_smul (h ω) c φ.1
  obtain ⟨g,hg,hLim⟩ := mem_closure_iff_seq_limit.1 hv
  choose φ hφ hE using fun n=>hs (g n) (hg n)
  refine ⟨φ,hφ,?_⟩
  change Tendsto (fun n=>E (φ n)) atTop (𝓝 v)
  simpa only [hE] using hLim

end IGBlueprint.Lib.N22_1
