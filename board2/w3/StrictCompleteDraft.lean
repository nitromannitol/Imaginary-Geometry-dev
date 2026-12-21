import IGBlueprint.Lib.N5_3PairPatchKernel
import IGBlueprint.Lib.N5_3PairOrder

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The two actual angle experiments have the prescribed conditional
reads in either order, using the reviewed path-pair rectangles. -/
theorem two_angle_reads_given_rectangle {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k d : ℝ) (hk : ordinary k) (hd : 0 < d) (w v : Word)
    (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    (hrect : ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
      (∫⁻ c in A, holderDraw k v .right (d/lam k-2) c B ∂chordal k w) =
        ∫⁻ c in B, holderDraw k w .left (d/lam k-2) c A ∂chordal k v)
    (H : Ω → HField) (L R : Ω → Curve) (hL : PathOf k w P H L)
    (hR : PathOf k v P (fun ω => shift (H ω) (-d)) R) :
    Conditional P L (fun ω => (R ω,shift (H ω) (-d))) (ReadsSecond k .right v (d/lam k-2)) ∧
      Conditional P R (fun ω => (L ω,H ω)) (ReadsSecond k .left w (d/lam k-2)) := by
  letI := hP
  obtain ⟨F,G,hF,hG,hFc,hFg,hGc,hGg,hFb,hGb⟩ := sampled_both_explicit hk hd hw hv h
  have hpair := sampled_pair_eq_of hk hw hv hFg hGg hrect
  have hfull := sampled_full_law hk hd hw hv h hF hG hFg hGg hFb hGb hpair
  exact actual_reads_of_full_law hk hw hv hL hR hF hG hFc hGc hfull

end IGBlueprint.Lib.N5_3
