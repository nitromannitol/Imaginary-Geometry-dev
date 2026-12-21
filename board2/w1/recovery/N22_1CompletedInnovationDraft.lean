import IGBlueprint.Lib.N21_3FiniteInnovation
import IGBlueprint.Lib.N22_1BrownianRealChar

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 InteractingSLE

/-- Reindex the nonnegative completed Brownian filtration on all real
times by clamping at zero. -/
def realFiltration {Ω : Type} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) : Filtration ℝ mΩ where
  seq t := F t.toNNReal
  mono' _ _ h := F.mono (Real.toNNReal_le_toNNReal h)
  le' t := F.le t.toNNReal

/-- The real completed-increment conditional identities extend to
the whole observed Brownian prefix through the strict finite
innovation theorem. -/
theorem completed_innovation_condExp {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal F B P) (D : ℝ≥0→Ω→ℝ)
    (hD : StronglyAdapted F D) (hi : ∀ t,Integrable (D t) P)
    (hstep : ∀ s t,s≤t→P[D t|F s⊔observed (fun x=>B t x-B s x)]=ᵐ[P] D s)
    {r : ℝ} [Fact (0<r)] {s t : ℝ} (hst : s≤t) :
    P[D t.toNNReal|allInnovation (realFiltration F)
      (fun u x=>(B u.toNNReal x:AddCircle r)) s t]=ᵐ[P] D s.toNNReal := by
  let G := realFiltration F
  let C (u : ℝ) (x : Ω) : AddCircle r := B u.toNNReal x
  let E (u : ℝ) := D u.toNNReal
  have hc (a b : ℝ) (hab : a≤b) : Measurable[G b] (circleIncrement C a b) := by
    unfold circleIncrement C
    exact (AddCircle.measurable_mk'.comp (hB.2.1 b.toNNReal)).sub
      (AddCircle.measurable_mk'.comp ((hB.2.1 a.toNNReal).mono (F.mono (Real.toNNReal_le_toNNReal hab)) le_rfl))
  have hInd (a b : ℝ) (hab : a≤b) : Indep (observed (circleIncrement C a b)) (G a) P := by
    have h := hB.2.2 a.toNNReal b.toNNReal (Real.toNNReal_le_toNNReal hab)
    have he : circleIncrement C a b=fun x=>((B b.toNNReal x-B a.toNNReal x:ℝ):AddCircle r) := by
      funext x
      simp [circleIncrement,C,AddCircle.coe_sub]
    rw [he]
    exact indep_of_indep_of_le_left h
      (AddCircle.measurable_mk'.comp (Measurable.of_comap_le le_rfl)).comap_le
  have hstep' (a b : ℝ) (hab : a≤b) :
      P[E b|G a⊔observed (circleIncrement C a b)]=ᵐ[P] E a := by
    let n (x : Ω) := B b.toNNReal x-B a.toNNReal x
    have hn : Measurable n :=
      ((hB.2.1 _).mono (F.le _) le_rfl).sub ((hB.2.1 _).mono (F.le _) le_rfl)
    have he : circleIncrement C a b=fun x=>(n x:AddCircle r) := by
      funext x
      simp [circleIncrement,C,n,AddCircle.coe_sub]
    have hm : G a⊔observed (circleIncrement C a b)≤G a⊔observed n := by
      rw [he]
      exact sup_le_sup_left (AddCircle.measurable_mk'.comp (Measurable.of_comap_le le_rfl)).comap_le _
    have hM := sup_le (G.le a) hn.comap_le
    have hCE := hstep a.toNNReal b.toNNReal (Real.toNNReal_le_toNNReal hab)
    exact (condExp_condExp_of_le hm hM).symm.trans
      ((condExp_congr_ae hCE).trans
        (condExp_of_stronglyMeasurable (hm.trans hM) ((hD a.toNNReal).mono le_sup_left) (hi a.toNNReal)).eventuallyEq)
  exact allInnovation_condExp G C E hc (fun u=>hD u.toNNReal) (fun u=>hi u.toNNReal) hInd hstep' hst

end IGBlueprint.Lib.N22_1
