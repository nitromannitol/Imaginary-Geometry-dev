import IGBlueprint.Lib.N22_1AbsoluteSlabForce

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The force equation on normalized center slabs is an almost-sure
equation of the full sigma-finite absolute intensity. -/
theorem absolute_force {p : Seed} (hp : p.good) (hu : uu p≠0)
    {V : Window} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {s : ℝ} (hs : ∀ᵐ x∂J,s≤x.1.exitTime V)
    (hCenter : J.map (fun x=>centerValue x.1 p s)=volume)
    (hV : 0∈points V) {B δ : ℝ} (hB : 0<B) (hVB : points V⊆closedBall 0 B)
    (hδ : 0≤δ) (hδB : δ<B⁻¹)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ z,δ<‖z‖→a z=0) (har : ∀ (c : Circle) z,a (c*z)=a z)
    (hfr : ∀ z,f z=a z*z.re) (hgi : ∀ z,g z=a z*z.im)
    (hC : (∫ z,a z*‖z‖^2)≠0) :
    ∀ᵐ x∂J,noCollisionTime (fun t=>x.1.X (s+t)) (x.1.exitTime V-s).toNNReal ∧
      ∀ t : ℝ≥0,t≤(x.1.exitTime V-s).toNNReal→
        x.1.V (s+t)-x.1.V s=cotInt (fun u=>x.1.X (s+u)) t := by
  let C (x : PlaneRay×PlaneField) := centerValue x.1 p s
  let E (n : ℕ) := C ⁻¹' Icc (-(n+1:ℝ)) (n+1)
  have hCmeas : Measurable C := (measurable_centerValue p s).comp measurable_fst
  have hE (n : ℕ) : MeasurableSet (E n) := hCmeas measurableSet_Icc
  have hU : ⋃ n,E n=univ := by
    ext x
    simp only [mem_iUnion,mem_preimage,mem_Icc,mem_univ,iff_true,E]
    obtain ⟨n,hn⟩ := exists_nat_gt |C x|
    exact ⟨n,by linarith [neg_abs_le (C x)],by linarith [le_abs_self (C x)]⟩
  rw [←Measure.restrict_univ (μ:=J),←hU,ae_restrict_iUnion_iff]
  intro n
  let c := ENNReal.ofReal ((n+1:ℝ)-(-(n+1:ℝ)))
  have hn : (0:ℝ)≤(n:ℝ) := by positivity
  have hc0 : c≠0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hct : c≠∞ := ENNReal.ofReal_ne_top
  have h := absolute_slab_force hp hu hJ hs hCenter hV hB hVB hδ hδB a f g ha has har hfr hgi hC
    (show -(n+1:ℝ)<n+1 by linarith)
  have hEq : J.restrict (E n)=c • (c⁻¹ • J.restrict (E n)) := by
    rw [smul_smul,ENNReal.mul_inv_cancel hc0 hct,one_smul]
  rw [hEq]
  exact Measure.smul_absolutelyContinuous.ae_le h

end IGBlueprint.Lib.N22_1
