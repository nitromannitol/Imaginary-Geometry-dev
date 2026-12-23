import IGBlueprint.Lib.N48_3FinKrg

/-!
# Node 48.3, `KernStep`

The kernels of the marked graph at the labels, in the half path along the graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_1Fin (pairG)

theorem force_congr {b c : HalfPath} {s t : ℝ≥0} (h : b.track s = c.track t) (q : ℝ) (w : Word) (v W e : ℝ) :
    b.forceMean q w v s W e = c.forceMean q w v t W e := by
  obtain ⟨-, -, h3, -, h5, h6⟩ := N44_2Fin.data_congr h
  funext z
  unfold HalfPath.forceMean HalfPath.weightedArgs
  simp only [h3, h5, h6, (data_congr' h).2]

/-- **`KernStep`.** -/
theorem kernStep : KernStep := by
  intro K G z X τ T F hK hG hz hp hO
  have hK0 : 0 < K := by linarith [hK.1]
  have hf : ∀ᵐ g ∂JJ K, ∀ i, (pairG K G g).firstTime {pt (z i)} ∈ unitInterval ∧ (pairG K G g).run ((pairG K G g).firstTime {pt (z i)}) = pt (z i) := by
    filter_upwards [hz.2.1] with g h1 i using N36_2Fin.first_mem (h1.1 i)
  -- the piece in the half path
  have hd : ∀ᵐ g ∂JJ K, ∀ i, (tl (cutAt K G z i g)).valid ∧ (cutAt K G z i g).halfCut.track 1 = (X g).track (T i g) := by
    filter_upwards [hf, hO.path, pair_ae hK hG] with g h1 h2 h3 i
    have h4 : 0 < T i g := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h5 := (h1 i).2
      rw [← h2.2 i, h0, h2.1.zero, show (pairG K G g).run 0 = pt 0 from h3.1] at h5
      have h6 : z i ∈ H := hz.1.1.1 (mem_range_self i)
      rw [← OnePoint.coe_injective h5] at h6
      exact absurd h6 (by show ¬ (0:ℝ) < (0:ℂ).im; simp)
    have h7 := h2.1.piece h4
    rw [h2.2 i] at h7
    exact h7
  have hP : ∀ i, markedAt (pairG K G) (JJ K) (z i) = JJ K := fun i => by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [hO.path, hp] with g h2 h3
    have h4 : (pairG K G g).firstTime {pole} = 1 := by
      show sInf (insert 1 ((pairG K G g).times pole)) = 1
      rw [h3, insert_eq_of_mem (mem_singleton _), csInf_singleton]
    show (pairG K G g).firstTime _ < (pairG K G g).firstTime _
    rw [h4, ← h2.2 i]
    exact (h2.1.mem _).2
  choose W n h1 h2 h3 _ h3p using hz.2.2
  simp only [hP] at h1 h2 h3 h3p
  have hA : ∀ i, Measurable (cutAt K G z i) := fun i => meas_cutAt hG i
  refine ⟨W, n, ⟨fun i => ?_, ?_, fun i φ => ?_, fun i => ?_, ?_⟩⟩
  · obtain ⟨a1, f, a2, a3⟩ := h1 i
    exact ⟨a1, fun c => (f c).2.2, (measurable_snd.comp measurable_snd).comp a2, a3.mono fun g hg => congrArg (fun p : ℝ × ℝ × ℝ × ℤ => p.2.2) hg⟩
  · filter_upwards [hd, ae_all_iff.2 h2] with g a1 a2 i
    obtain ⟨-, a3, -⟩ := a2 i
    have h5 := (N44_2Fin.data_congr (a1 i).2).2.2.2.2.1
    rw [← h5, ← h5]; exact a3
  · have hv : ∀ᵐ g ∂JJ K, (tl (cutAt K G z i g)).valid ∧ W i g ∈ Icc ((cutAt K G z i g).endImage .left) ((cutAt K G z i g).endImage .right) := by
      filter_upwards [hd, h2 i] with g a1 a2 using ⟨(a1 i).1, a2.2.1⟩
    have ht : ∀ᵐ g ∂JJ K, (tl (cutAt K G z i g)).track 1 = (X g).track (T i g) := by
      filter_upwards [hd] with g a1 using (tl_track _).trans (a1 i).2
    have : IsProbabilityMeasure (JJ K) := N7_1F.isProb_word K _
    have h5 := kern_cond hK0 (hA i) (h3 i) hv φ
    rw [sig_eq (h1 i).2] at h5
    filter_upwards [h5, ht] with g a1 a2 a3
    rw [(N44_2Fin.data_congr a2).1] at a1
    refine (a1 a3).trans ?_
    unfold fm
    rw [force_congr a2]
  · intro m v hv u
    filter_upwards [h3p i m v hv u, hd] with g a1 a2 a3
    refine a1 fun j => ?_
    rw [(N44_2Fin.data_congr (a2 i).2).1]; exact a3 j
  · filter_upwards [hd, ae_all_iff.2 h2] with g a1 a2 i s
    obtain ⟨-, -, a3⟩ := a2 i
    have h5 := (N44_2Fin.data_congr (a1 i).2).2.2.2.2.1
    have h6 := (data_congr' (a1 i).2).1
    have h7 := a3 s
    unfold Curve.colorOn Curve.imageArc Curve.endImage Curve.hydroChart at h7
    unfold Colored
    rw [← h5, ← h6]
    exact h7

end IGBlueprint.Lib.N48_3Fin
