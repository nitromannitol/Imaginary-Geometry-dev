import IGBlueprint.Lib.N22_1FutureNoiseReadGeneral
import IGBlueprint.Lib.N21_3FiniteInnovation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- The full innovation observation reads the exact real Brownian
increment through every intermediate time. This uses continuity of
the completed noise and the existing Borel lift reader. -/
theorem measurable_real_innovation {Ω : Type} [mΩ : MeasurableSpace Ω]
    (G : Filtration ℝ mΩ) (B : ℝ→Ω→ℝ) (hB : ∀ x,Continuous (B · x))
    {r : ℝ} [Fact (0<r)] {s t : ℝ} (hst : s≤t) (u : ℝ) :
    Measurable[allInnovation G (fun v x=>(B v x:AddCircle r)) s t]
      (fun x=>B (max s (min t u)) x-B s x) := by
  let C (v : ℝ) (x : Ω) : AddCircle r := B v x
  let H (x : Ω) (v : Icc s t) := circleIncrement C s v x
  let A := allInnovation G C s t
  have hH : Measurable[A] H := by
    apply Measurable.of_eval
    intro v
    exact Measurable.of_comap_le ((le_iSup (fun v : Icc s t=>observed (circleIncrement C s v)) v).trans le_sup_right)
  have hread := (measurable_futureNoiseRead (r:=r) hst u).comp hH
  have he : (fun x=>futureNoiseRead hst (H x) u)=fun x=>B (max s (min t u)) x-B s x := by
    funext x
    have hC : H x=(fun v : Icc s t=>((B v x-B s x:ℝ):AddCircle r)) := by
      funext v
      simp [H,C,circleIncrement,AddCircle.coe_sub]
    rw [hC,futureNoiseRead_continuous hst (B · x) (hB x) u]
  rw [←he]
  exact hread

end IGBlueprint.Lib.N22_1
