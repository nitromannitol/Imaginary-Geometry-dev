import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N25_6GroundedRepresentative

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The explicit finite circle word is globally bounded, including
near its finitely many boundary jumps. -/
theorem circle_word_mean_bounded (a : CircleWord) (q C : ℝ) :
    ∃ M : ℝ,∀ z : ℂ,|a.harmonic q C z|≤M := by
  let c:=C-(a.w+(∑ i,a.ρ i*a.v i)/2)/Real.sqrt q
  refine ⟨|c|+|2/Real.sqrt q| *Real.pi+(∑ i,|a.ρ i/Real.sqrt q| *Real.pi),?_⟩
  intro z
  unfold CircleWord.harmonic
  change |c-(2/Real.sqrt q)*(1-z*cis (-a.w)).arg-
    ∑ i,a.ρ i/Real.sqrt q*(1-z*cis (-a.v i)).arg|≤_
  calc
    _ ≤ |c-(2/Real.sqrt q)*(1-z*cis (-a.w)).arg|+
        |∑ i,a.ρ i/Real.sqrt q*(1-z*cis (-a.v i)).arg| := abs_sub _ _
    _ ≤ |c|+|(2/Real.sqrt q)*(1-z*cis (-a.w)).arg|+
        ∑ i,|a.ρ i/Real.sqrt q*(1-z*cis (-a.v i)).arg| := by
      exact add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      gcongr with i
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)

/-- At launch the calibrated exterior phase cancels exactly from the
corrected original mean. The remaining harmonic word and continuous
local angles have a common finite bound up to the tip. -/
theorem launch_corrected_bounded {k : ℝ} (hk : 0<k) {e : PlaneRay} {s : ℝ}
    {F : ℂ→ℂ} {z : ℂ} {α δ θ : ℂ→ℝ}
    (hmap : MapsTo (fun w=>F w-z) H (e.exterior s))
    (hα : EqOn α (fun w=>exteriorPhase e s (F w-z)-2*δ w+θ w) H)
    {d b : ℝ} (hd : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 d))
    (hb : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 b)) :
    ∃ M : ℝ,∀ᶠ w in 𝓝[H] (0:ℂ),
      |e.mean (Seed.flow k 0 0) s (F w-z)-chi k*α w|≤M := by
  let p:=Seed.flow k 0 0
  obtain ⟨M,hM⟩:=circle_word_mean_bounded (e.lifted p.ρ s) p.q p.C
  refine ⟨M+|2*chi k| *(|d|+1)+|chi k| *(|b|+1),?_⟩
  have hd' := hd.abs.eventually (gt_mem_nhds (by linarith : |d| < |d|+1))
  have hb' := hb.abs.eventually (gt_mem_nhds (by linarith : |b| < |b|+1))
  filter_upwards [self_mem_nhdsWithin,hd',hb'] with w hw hδ hθ
  rw [hα hw,flow_corrected_mean k hk e s F δ θ z w (hmap hw)]
  change |(e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s (F w-z))+
    2*chi k*δ w-chi k*θ w|≤_
  calc
    _ ≤ |(e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s (F w-z))+2*chi k*δ w|+
      |chi k*θ w| := abs_sub _ _
    _ ≤ |(e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s (F w-z))|+
      |2*chi k*δ w|+|chi k*θ w| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      gcongr
      all_goals first | exact hM _ | exact hδ.le | exact hθ.le | (rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθ.le (abs_nonneg _)) | (rw [abs_mul]; exact mul_le_mul_of_nonneg_left hδ.le (abs_nonneg _))

end IGBlueprint.Lib.N25_6
