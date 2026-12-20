import IGBlueprint.Lib.N5_3PairPatchKernel
import IGBlueprint.Lib.N5_3SampledPair

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The two actual angle experiments have the prescribed conditional
reads in either order, using the reviewed path-pair rectangles. -/
theorem two_angle_reads {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k d : ℝ) (hk : ordinary k) (hd : 0 < d) (w v : Word)
    (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    (h4 : k = 4 → Raywise w ∧ Raywise v)
    (H : Ω → HField) (L R : Ω → Curve) (hL : PathOf k w P H L)
    (hR : PathOf k v P (fun ω => shift (H ω) (-d)) R) :
    Conditional P L (fun ω => (R ω,shift (H ω) (-d))) (ReadsSecond k .right v (d/lam k-2)) ∧
      Conditional P R (fun ω => (L ω,H ω)) (ReadsSecond k .left w (d/lam k-2)) := by
  letI := hP
  obtain ⟨F,G,hF,hG,hFc,hFg,hGc,hGg,hFb,hGb⟩ := sampled_both_explicit hk hd hw hv h
  have hpair : (paired k w).map (fun z => (z.1,F z)) =
      (paired k v).map (fun z => (G z,z.1)) := by
    apply sampled_pair_eq_of hk hw hv hFg hGg
    intro A B hA hB
    rcases hk.2.lt_or_eq with hlt | heq
    · exact all_word_rectangle ⟨hk.1,hlt⟩ hd hw hv h hA hB
    · subst k
      exact level_rectangle hd hw hv (h4 rfl).1 (h4 rfl).2 h hA hB
  have hfull := sampled_full_law hk hd hw hv h hF hG hFg hGg hFb hGb hpair
  exact actual_reads_of_full_law hk hw hv hL hR hF hG hFc hGc hfull

end IGBlueprint.Lib.N5_3
