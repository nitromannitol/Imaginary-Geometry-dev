import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- Closed half plane with the opposite physical ray removed. -/
def Allowed8 (s : Side) : Set Sph := closure half \ s.opp.physicalRay

theorem AllowedChart {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : CursorGeom k s u h c) (hl : c.done = false) :
    ContinuousOn c.chart (closure half) ∧ InjOn c.chart (Allowed8 s) ∧
    MapsTo c.chart half half ∧
    ∀ z ∈ Allowed8 s, c.chart z ∈ c.past.trace → z = pt 0 := by
  have hfin : c.past.finish = c.chart (pt 0) := by simpa [hl] using hc.finish_eq
  have hfin_mem : c.past.finish ∈ c.past.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨y, α, -, hcont, -, -, hinj, hdom, hpole, -, -, -, hs_ray, hs_disj, hs_mono, -⟩ :=
    hc.chart_spec hl
  have hpt : ∀ w ∈ QuantumZipper.H, c.chart (pt w) = pt (localCoord c.chart w) ∧
      localCoord c.chart w ∈ QuantumZipper.H \ InteractingSLE.fillH c.past.finiteTrace :=
    fun w hw => ⟨(N17_2Chart.pt_value (hc.finite_on_cl hl w (le_of_lt hw))).symm,
      hdom ▸ mem_image_of_mem _ hw⟩
  have hcases : ∀ z ∈ Allowed8 s,
      z = pole ∨ z = pt 0 ∨ (∃ w ∈ QuantumZipper.H, z = pt w) ∨ z ∈ s.physicalRay := by
    intro z hz
    rcases N7_3.closure_half_cases s hz.1 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact (hz.2 h).elim
  have havoid : ∀ z ∈ Allowed8 s, c.chart z ∈ c.past.trace → z = pt 0 := by
    intro z hz hmem
    rcases hcases z hz with h | h | ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h, hpole] at hmem
      exact (hc.pole_not_mem hl hmem).elim
    · exact h
    · obtain ⟨he, hm⟩ := hpt w hw
      rw [he] at hmem
      exact (hm.2 (N7_3Base.mem_fillH_of_mem ⟨hm.1, hmem⟩)).elim
    · exact (Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ hmem).elim
  have hne_pole : ∀ z ∈ Allowed8 s, z ≠ pole → c.chart z ≠ pole := by
    intro z hz hzp
    rcases hcases z hz with h | h | ⟨w, hw, rfl⟩ | ⟨x, _, rfl⟩
    · exact (hzp h).elim
    · rw [h]; exact hc.finite_on_cl hl 0 (by simp)
    · exact hc.finite_on_cl hl w (le_of_lt hw)
    · exact hc.finite_on_cl hl x (by simp)
  refine ⟨hcont, ?_, ?_, havoid⟩
  · intro z1 h1 z2 h2 heq
    by_cases h10 : z1 = pt 0
    · have : c.chart z2 ∈ c.past.trace := by rw [← heq, h10, ← hfin]; exact hfin_mem
      rw [h10, havoid z2 h2 this]
    by_cases h20 : z2 = pt 0
    · have : c.chart z1 ∈ c.past.trace := by rw [heq, h20, ← hfin]; exact hfin_mem
      exact (h10 (havoid z1 h1 this)).elim
    by_cases h1p : z1 = pole
    · by_contra hne
      exact hne_pole z2 h2 (fun h => hne (h1p.trans h.symm)) (by rw [← heq, h1p, hpole])
    by_cases h2p : z2 = pole
    · exact (hne_pole z1 h1 h1p (by rw [heq, h2p, hpole])).elim
    have hnotray : ∀ w ∈ QuantumZipper.H, c.chart (pt w) ∉ s.physicalRay := by
      intro w hw ⟨x, _, hx⟩
      obtain ⟨he, hm⟩ := hpt w hw
      have h3 : (x : ℂ) = localCoord c.chart w := OnePoint.coe_injective (hx.trans he)
      have h4 := hm.1
      rw [← h3] at h4
      simp [QuantumZipper.H] at h4
    rcases hcases z1 h1 with h | h | ⟨w1, hw1, e1⟩ | ⟨x1, hx1, e1⟩
    · exact (h1p h).elim
    · exact (h10 h).elim
    · rcases hcases z2 h2 with h | h | ⟨w2, hw2, e2⟩ | ⟨x2, hx2, e2⟩
      · exact (h2p h).elim
      · exact (h20 h).elim
      · subst e1; subst e2
        rw [(hpt w1 hw1).1, (hpt w2 hw2).1] at heq
        rw [hinj hw1 hw2 (OnePoint.coe_injective heq)]
      · subst e1; subst e2
        exact (hnotray w1 hw1 (heq ▸ hs_ray x2 hx2)).elim
    · rcases hcases z2 h2 with h | h | ⟨w2, hw2, e2⟩ | ⟨x2, hx2, e2⟩
      · exact (h2p h).elim
      · exact (h20 h).elim
      · subst e1; subst e2
        exact (hnotray w2 hw2 (heq ▸ hs_ray x1 hx1)).elim
      · subst e1; subst e2
        have hsq : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
        have e : ∀ x : ℝ, s.sign * (s.sign * x) = x := fun x => by
          rw [← mul_assoc, hsq, one_mul]
        have hx1' : s.sign * x1 ∈ Ioi (0 : ℝ) := hx1
        have hx2' : s.sign * x2 ∈ Ioi (0 : ℝ) := hx2
        have : s.sign * x1 = s.sign * x2 :=
          hs_mono.injOn hx1' hx2' (by simp only [e, heq])
        have : x1 = x2 := by rw [← e x1, ← e x2, this]
        rw [this]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨he, hm⟩ := hpt w hw
    exact he ▸ ⟨_, hm.1, rfl⟩

end IGBlueprint.Lib.N8_1StageAlign
