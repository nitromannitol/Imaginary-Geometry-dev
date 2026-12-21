import IGBlueprint.Lib.N62_4EndChartGerm
import IGBlueprint.Lib.N62_4CapacityMatch

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (Hbar)

/-- The original common reference coordinate at two retained capacity
tips is precisely equality under the centered physical transition. -/
theorem matched_physical_tips {F G : EndChart} {r δ x y : ℝ}
    {R T : ℂ→ℂ}
    (hRead : ∀ z∈exterior δ∩Hbar,pt (R z)∈EndChart.base r ∧
      F.f (pt (R z))=pt z ∧ G.f (pt (R z))=pt (T z) ∧
      F.inv r (pt z)=pt (R z) ∧ G.inv r (pt (T z))=pt (R z))
    {a b : Stage} {P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hA : ∀ t∈Icc 0 P,a.η t+x∈exterior δ∩Hbar)
    (hB : ∀ t∈Icc 0 Q,pt (b.η t+y)∈G.f '' EndChart.base r)
    (hφ : MapsTo φ (Icc 0 P) (Icc 0 Q))
    (he : ∀ t∈Icc 0 P,(F.inv r ∘ translate x) (pt (a.η t))=
      (G.inv r ∘ translate y) (pt (b.η (φ t)))) :
    ∀ t∈Icc 0 P,T (a.η t+x)-y=b.η (φ t) := by
  intro t ht
  obtain ⟨hR,hF,hG,hFi,hGi⟩ := hRead _ (hA t ht)
  have h := he t ht
  change F.inv r (pt (a.η t+x))=G.inv r (pt (b.η (φ t)+y)) at h
  rw [hFi] at h
  have hPhys := congrArg G.f h
  change G.f (pt (R (a.η t+x)))=G.f (InverseOn G.f (pt '' closure (halfDisk r)) (pt (b.η (φ t)+y))) at hPhys
  rw [hG,(inv_spec (hB _ (hφ ht))).2] at hPhys
  have he' := OnePoint.coe_injective hPhys
  exact sub_eq_iff_eq_add.mpr he'

end IGBlueprint.Lib.N62_4
