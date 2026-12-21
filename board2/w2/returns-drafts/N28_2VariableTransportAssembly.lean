import IGBlueprint.Lib.N28_2VariableMarkedTransport
import IGBlueprint.Lib.N28_2VariableClockRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N20_0
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- One jointly Borel output code works for the variable charts
whenever the actual fixed-chart construction supplies its capacity
and relative boundary values. The frozen postterminal coordinates
are transported by the same inverse clock as the two real marks. -/
theorem exists_variable_transport {X : Type*} [MeasurableSpace X]
    (f : X×ℂ→ℂ) (hf : Measurable f)
    (K K' : X×(PlaneRay×ℝ)→NonemptyCompacts ℂ) (hK : Measurable K) (hK' : Measurable K')
    (B : X×((NonemptyCompacts ℂ×NonemptyCompacts ℂ)×ℂ)→ℝ) (hB : Measurable B)
    (θ : X×(PlaneRay×ℝ)→ℝ) (hθ : Measurable θ) :
    ∃ R : X×(PlaneRay×ℝ)→PlaneCode,Measurable R ∧
      ∀ x e T (σ : ℝ≃oℝ) (y : PlaneRay),e∈planeCont → y∈planeCont →
        (∀ s≤T,θ (x,e,s)=σ s) →
        y.absolute (σ T)=y →
        (∀ u,y.η u=f (x,e.η (min T (σ.symm u)))) →
        (∀ s≤T,let ell := fun v=>v+B (x,(K (x,e,s),K' (x,e,s)),cis v)
          y.U (σ s)=-ell (-e.U s) ∧
            y.X (σ s)=ell (-e.U s)-ell (-e.U s-e.X s)) →
        decodePlane (R (x,e,T))=y := by
  obtain ⟨τ,hτ,hClock⟩ := exists_variable_inverse_clock θ hθ
  obtain ⟨R,hR,hEq⟩ := exists_variable_marked_transport f hf K K' hK hK' B hB τ hτ
  refine ⟨R,hR,?_⟩
  intro x e T σ y he hy hσ hStop hη hMark
  let s := fun u=>τ ((x,e,T),u)
  let ell := fun u v=>v+B (x,(K (x,e,s u),K' (x,e,s u)),cis v)
  let y₀ : PlaneRay := ⟨fun u=>-ell u (-(e.U (s u))),
    fun u=>ell u (-(e.U (s u)))-ell u (-(e.U (s u))-e.X (s u)),
    fun u=>f (x,e.η (s u))⟩
  have hs (u : ℝ) : s u=min T (σ.symm u) := hClock x e T σ hσ u
  have hsT (u : ℝ) : s u≤T := by rw [hs];exact min_le_left _ _
  have hImageTime (u : ℝ) : σ (s u)=min (σ T) u := by
    rw [hs,σ.monotone.map_min,σ.apply_symm_apply]
  have hU (u : ℝ) : y.U (σ (s u))=y.U u := by
    rw [hImageTime]
    exact congrArg (fun r : PlaneRay=>r.U u) hStop
  have hX (u : ℝ) : y.X (σ (s u))=y.X u := by
    rw [hImageTime]
    exact congrArg (fun r : PlaneRay=>r.X u) hStop
  have hYu : y₀.U=y.U := funext fun u=>((hMark (s u) (hsT u)).1).symm.trans (hU u)
  have hYx : y₀.X=y.X := funext fun u=>((hMark (s u) (hsT u)).2).symm.trans (hX u)
  have hYη : y₀.η=y.η := by
    funext u
    change f (x,e.η (s u))=y.η u
    rw [hs,hη]
  have hY : y₀=y := by
    cases y
    simp only [y₀,PlaneRay.mk.injEq]
    exact ⟨hYu,hYx,hYη⟩
  have h := hEq x e T he (hY.symm ▸ hy)
  exact h.trans hY

end IGBlueprint.Lib.N28_2
