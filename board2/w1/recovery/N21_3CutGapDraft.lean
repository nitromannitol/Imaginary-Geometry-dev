import IGBlueprint.Lib.N21_3CutNoise

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0 N24_4 OneRad

theorem ae_actual_gap_cut {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) (s : ℝ) :
    ∀ᵐ x∂J, GoodGap p.q p.ρ p.μ (x.1.X s)
      (fun t : ℝ≥0=>actualNoise p (s+t) x-actualNoise p s x) (fun t=>x.1.X (s+t)) ∧
      ∀ t : ℝ≥0,x.1.U (s+t)-x.1.U s=
        Real.sqrt p.q*(actualNoise p (s+t) x-actualNoise p s x)+p.q*p.μ*t-
          p.ρ/2*cotInt (fun u=>x.1.X (s+u)) t := by
  have hQ := prescription_view_admissible hp s hJ
  have hT := rescale_preserving hp s J
  obtain ⟨L,_,_,_,hL⟩ := exists_actual_goodGap hp hu hQ
  filter_upwards [hJ.2.2.1,hT.quasiMeasurePreserving.ae hL] with x hx hy
  have hB (t : ℝ≥0) : L t (rescale p s x)-L 0 (rescale p s x)=
      actualNoise p (s+t) x-actualNoise p s x := by
    rw [hy.2.1 t t.2]
    change centerValue (x.1.viewedAt s) p t-centerValue (x.1.viewedAt s) p 0=_
    rw [centerValue_view_increment]
    simp [actualNoise,planeContinuous_eq_of_admissible hx]
  have hG := hy.2.2.1
  rw [show (fun t : ℝ≥0=>L t (rescale p s x)-L 0 (rescale p s x)) = _ from funext hB] at hG
  constructor
  · simpa [rescale,PlaneRay.viewedAt,add_comm] using hG
  · intro t
    have h := hy.2.2.2 t
    rw [hB] at h
    simp only [rescale,PlaneRay.viewedAt,zero_add,sub_self,add_zero] at h
    simp_rw [add_comm (↑t : ℝ) s,add_comm _ s] at h
    linarith only [h]

end IGBlueprint.Lib.N21_3
