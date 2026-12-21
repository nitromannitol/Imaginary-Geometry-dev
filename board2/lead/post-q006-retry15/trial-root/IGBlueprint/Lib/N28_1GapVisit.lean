import IGBlueprint.Lib.N20_1Level
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N20_0UnboundedStop
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N20_2Land
import IGBlueprint.Lib.N23_1HarmonicRestart

/-! The next antipodal gap is reached almost surely after every
finite actual record stop of the stationary plane law. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N28_1GapVisit

open IGBlueprint IGBlueprint.Lib.RadTransfer
open IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneRad

/-- On the measurable continuous-coordinate carrier, detect a visit
to the reciprocal signed level by countably many compact intervals. -/
def gapRead (r : Radial) (t : ℝ≥0) : ℝ :=
  if r∈RadTransfer.Cont then r.oneGap t+Real.pi else 1

def piVisit : Set Radial := {r | ∃ t : ℝ≥0,gapRead r t=0}

theorem measurableSet_piVisit : MeasurableSet piVisit := by
  have hc (r : Radial) : Continuous (gapRead r) := by
    by_cases hr : r∈RadTransfer.Cont
    · simpa [gapRead,hr,Radial.oneGap] using ((hr.2 0).sub hr.1).add continuous_const
    · simpa [gapRead,hr] using (continuous_const : Continuous (fun _ : ℝ≥0=> (1:ℝ)))
  have hm (t : ℝ≥0) : Measurable (fun r=>gapRead r t) :=
    (((measurable_V 0 t).sub (measurable_W t)).add_const Real.pi).ite measurableSet_cont measurable_const
  have hE : piVisit=⋃ n : ℕ,{r | ∃ t≤(n:ℝ≥0),gapRead r t=0} := by
    ext r
    simp only [piVisit,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact ⟨n,t,hn,ht⟩
    · rintro ⟨n,t,ht,he⟩
      exact ⟨t,he⟩
  rw [hE]
  exact MeasurableSet.iUnion fun n=>N20_2.measurableSet_exists_zero_le hc hm n

theorem piVisit_spec {r : Radial} (h : r∈piVisit) : ∃ t : ℝ≥0,r.oneGap t= -Real.pi := by
  obtain ⟨t,ht⟩ := h
  have hr : r∈RadTransfer.Cont := by
    by_contra hn
    simp [gapRead,hn] at ht
  refine ⟨t,?_⟩
  have he : r.oneGap t+Real.pi=0 := by simpa [gapRead,hr] using ht
  linarith

/-- The reciprocal one-force law reaches the signed antipodal gap. -/
theorem ae_reciprocal_piVisit {q ρ μ w v : ℝ} (hq : 0<q) (hρ : -2<ρ)
    (hx : v+2*Real.pi-w∈Icc 0 (2*Real.pi)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ),r∈piVisit := by
  have hC : ∀ᵐ r ∂OneRadial q ρ μ w (v+2*Real.pi-w),r∈RadTransfer.Cont := by
    obtain ⟨P,hP,hB,hP0⟩ := exists_wiener
    letI := hP
    exact ae_radial_of_ae (μ:=μ) (w:=w) hq hρ hx hB hP0
      (p:=fun r=>r∈RadTransfer.Cont) (Eventually.of_forall fun f=>continuous_radProc continuous_canonBM0 hρ f)
  rw [N20_0.reciprocal_radial_eq_map q ρ μ w v hρ hx]
  refine (ae_map_iff (N20_1R.measurable_Sh _).aemeasurable measurableSet_piVisit).2 ?_
  filter_upwards [hC,N20_1.ae_visits_pi (μ:=μ) (w:=w) hq hρ hx] with r hc ⟨t,ht⟩
  have hSh : N20_1R.Sh (-(2*Real.pi)) r∈RadTransfer.Cont := by
    refine ⟨hc.1,fun i=>?_⟩
    by_cases hi : i=0
    · subst i
      simpa [N20_1R.Sh] using (hc.2 0).add continuous_const
    · simpa [N20_1R.Sh,hi] using hc.2 i
  refine ⟨t,?_⟩
  rw [gapRead,if_pos hSh]
  unfold Radial.oneGap at ht ⊢
  simp only [N20_1R.Sh,if_pos rfl]
  linarith

/-- Every actual finite record restart of the plane law has a later
antipodal separator. No future conditioning is used for the restart. -/
theorem ae_plane_visits_pi {p : Seed} (hp : p.good) {τ : PlaneRay→ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∀ᵐ a ∂p.rayLaw,∃ t≥τ a,a.X t=Real.pi := by
  have hPL := N21_3.rayLaw_planeLaw p hp
  letI : IsProbabilityMeasure p.rayLaw := hPL.1
  letI : IsProbabilityMeasure (N20_0.wpLaw p.q p.ρ p.μ) := hPL.1
  have hR := N20_0.wpLaw_restart hp.1 hp.2 hτ
  have hker : ∀ᵐ a ∂p.rayLaw,
      ∀ᵐ r ∂radial p.q (-p.μ) (a.record p.ρ (τ a)).2.2,r∈piVisit := by
    filter_upwards [hPL.2.1] with a ha
    have hg := ((ha.1 (τ a)).2.2.2 (τ a) le_rfl).1
    have hx : a.v (τ a)+2*Real.pi-a.w (τ a)∈Icc 0 (2*Real.pi) := by
      change a.X (τ a)∈Icc 0 (2*Real.pi) at hg
      unfold PlaneRay.v
      exact ⟨by linarith [hg.2],by linarith [hg.1]⟩
    exact ae_reciprocal_piVisit hp.1 hp.2 hx
  have hE := N23_1.ae_of_given_on_samples hR
    (measurableSet_piVisit.preimage measurable_snd) hker
  filter_upwards [hE] with a ha
  obtain ⟨t,ht⟩ := piVisit_spec ha
  refine ⟨τ a+t,le_add_of_nonneg_right t.coe_nonneg,?_⟩
  change ((a.inward (τ a)).V 0 t-(a.inward (τ a)).W t) = -Real.pi at ht
  simp only [PlaneRay.inward,ite_true] at ht
  linarith

end IGBlueprint.Lib.N28_1GapVisit

#print axioms IGBlueprint.Lib.N28_1GapVisit.measurableSet_piVisit
#print axioms IGBlueprint.Lib.N28_1GapVisit.piVisit_spec
#print axioms IGBlueprint.Lib.N28_1GapVisit.ae_reciprocal_piVisit
#print axioms IGBlueprint.Lib.N28_1GapVisit.ae_plane_visits_pi
