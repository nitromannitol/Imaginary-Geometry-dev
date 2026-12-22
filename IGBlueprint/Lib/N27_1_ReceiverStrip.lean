import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def arcStrip (a : Passage) (f : Flattening) (T l r : ℝ) : Prop :=
  Icc l r ⊆ a.I ∩ Iio T ∧ ContinuousOn a.pos (Icc l r) ∧ InjOn a.pos (Icc l r) ∧
  liftedSecants (Icc l r) a.pos a.arg ∧ StrictMonoOn (fun t => (f.F (a.pos t)).re) (Icc l r) ∧
  ∀ t ∈ Icc l r, (f.F (a.pos t)).im = 0

theorem ReceiverStrip {a : Passage} {s T : ℝ} {f : Flattening}
    (ha : a.isolatedIn (a.I ∩ Iic T) s) (ht : s < T) (hf : f.straight a s) :
    ∃ l r, s ∈ Ioo l r ∧ arcStrip a f T l r := by
  obtain ⟨⟨d, hd, hdI, hcont, hinj, hlift⟩, -, -⟩ := ha
  obtain ⟨-, -, N, hN, hmono, him⟩ := hf
  have hM : Ioo (s-d) (s+d) ∩ Iio T ∩ N ∈ 𝓝 s :=
    inter_mem (inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (Iio_mem_nhds ht)) hN
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hM
  rw [Real.closedBall_eq_Icc] at hsub
  have h1 : Icc (s-ε) (s+ε) ⊆ Icc (s-d) (s+d) := fun u hu =>
    Ioo_subset_Icc_self (hsub hu).1.1
  have h2 : secantDomain (Icc (s-ε) (s+ε)) ⊆ secantDomain (Icc (s-d) (s+d)) :=
    fun p hp => ⟨h1 hp.1, h1 hp.2.1, hp.2.2⟩
  exact ⟨s-ε, s+ε, ⟨by linarith, by linarith⟩, fun u hu => ⟨hdI (h1 hu), (hsub hu).1.2⟩,
    hcont.mono h1, hinj.mono h1, ⟨hlift.1.mono h2, fun p hp => hlift.2 p (h2 hp)⟩,
    hmono.mono fun u hu => (hsub hu).2, fun u hu => him u (hsub hu).2⟩

end IGBlueprint.Lib.N27_1
