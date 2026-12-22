import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn

/-! 27.1: the old angle is a continuous argument on a right interval. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem OldLiftInterval {a : Passage} {s : ℝ} {f : Flattening}
    (ha : a.localArc s) (hf : f.straight a s) :
    ∃ d : ℝ, s < d ∧ ContinuousOn (f.angle a s) (Ioo s d) ∧
      ∀ u ∈ Ioo s d, (f.F (a.pos u)).im = 0 ∧ 0 < (f.F (a.pos u)).re ∧
        ArgOf (f.angle a s u) (f.F (a.pos u)) := by

  obtain ⟨ε, hε, hsub, hcont, hinj, hlift⟩ := ha
  obtain ⟨hL, h0, N, hN, hmono, him⟩ := hf
  have hN' : N ∩ Ioo (s-ε) (s+ε) ∈ 𝓝 s :=
    inter_mem hN (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨d, hd, hsub'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (nhdsWithin_le_nhds (s := Ioi s) hN')
  have hs : s ∈ Icc (s-ε) (s+ε) := ⟨by linarith, by linarith⟩
  have hu : ∀ u ∈ Ioo s d, u ∈ Icc (s-ε) (s+ε) := fun u hu =>
    Ioo_subset_Icc_self (hsub' hu).2
  have hsec : ∀ u ∈ Ioo s d, (s, u) ∈ secantDomain (Icc (s-ε) (s+ε)) := fun u h =>
    ⟨hs, hu u h, h.1⟩
  have hne : ∀ u ∈ Ioo s d, a.pos s ≠ a.pos u := fun u h heq =>
    h.1.ne (hinj hs (hu u h) heq)
  refine ⟨d, hd, ?_, fun u h => ?_⟩
  · have h1 : ContinuousOn (fun u => a.arg s u) (Ioo s d) :=
      hlift.1.comp (continuousOn_const.prodMk continuousOn_id) fun u h => hsec u h
    have h2 : ContinuousOn (fun u => f.L (a.pos s) (a.pos u)) (Ioo s d) :=
      hL.1.comp (continuousOn_const.prodMk (hcont.mono fun u h => hu u h)) fun u h =>
        ⟨mem_univ _, mem_univ _, hne u h⟩
    exact h1.add h2
  · refine ⟨him u (hsub' h).1, ?_, ?_⟩
    · have := hmono (mem_of_mem_nhds hN) (hsub' h).1 h.1
      simpa [h0] using this
    · have h1 := N27_2.arg_mul (hlift.2 (s, u) (hsec u h))
        (hL.2 _ (mem_univ _) _ (mem_univ _) (hne u h)).1
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hne u h).symm), h0, sub_zero] at h1
      exact h1

end IGBlueprint.Lib.N27_1
