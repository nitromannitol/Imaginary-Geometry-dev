import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N5_2Q
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N9_2Path
import InteractingSLE.Spec.Supplement.GB7aCmp
import InteractingSLE.Spec.Supplement.FlowLocal

/-! The simultaneous closed-lifetime boundary avoidance for every labelled
ordinary word, by reducing to its canonical boundary heights and using the
already proved GB7a comparison. Passive and coincident marks are preserved
in the asserted exclusion. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Avoid

open InteractingSLE

/-- The canonical force word of the original heights, coupled on the actual
sample space, is a zero-angle flow line of the original height data. -/
theorem normalized_flow {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    ∃ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
      CompletedCoupling k (N7_1N.fw k w) e.law X h ∧
      IsGFFWithBoundaryData e.law h (w.heights k) w.marks ∧
      IsFlowLine k (w.heights k) (N7_1H.marksF w) 0 0 e.law h
        (fun ω => (X ω).η) (fun ω => (X ω).life) := by
  let v := N7_1N.fw k w
  obtain ⟨hv,hcum,_⟩ := N7_1N.norm_word hk hw
  obtain ⟨e,X,h,hC,_,_⟩ := N4_1.coupled_spec hk hv
  have hC' := hC
  obtain ⟨hm,⟨F,B,hP,hHull,hgen⟩,hae⟩ := hC
  letI : IsProbabilityMeasure e.law := hP
  have he : v.heights k = w.heights k :=
    N14_1.heights_eq_of_cum hv hw fun s r _ => hcum s r
  have hg : IsGFFWithBoundaryData e.law h (w.heights k) w.marks := by
    refine ⟨hHull.2.1,fun u hu => ?_⟩
    have hvmean := N7_1F.mean_spec k v
    have hvmean' : IsBoundedHarmonicExtension (w.heights k) (w.marks ∪ v.marks) (v.mean k) := by
      rw [← he]
      exact RLC.isBoundedHarmonicExtension_mono hvmean subset_union_right
    have hue := RLC.isBoundedHarmonicExtension_mono hu (subset_union_left : w.marks ⊆ w.marks ∪ v.marks)
    have heq := Impl.eqOn_of_isBoundedHarmonicExtension
      ((N7_1H.finite_marks w).union (N7_1H.finite_marks v)) hue hvmean'
    have heval : (fun φ (ω : e.space) => h ω φ - ∫ z, u z * φ z) =
        fun φ ω => h ω φ - ∫ z, v.mean k z * φ z := by
      funext φ ω
      rw [N7_1F.integral_congr_H heq φ]
    rw [heval]
    exact hHull.2.2.1 _ hvmean
  refine ⟨e,X,h,hC',hg,h,F,(fun t ω => (X ω).W t),
    (fun i t ω => (X ω).toDrive.left v (Fin.cast (N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0).symm i) t),
    (fun i t ω => (X ω).toDrive.right v (Fin.cast (N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0).symm i) t),B,?_,?_,?_⟩
  · intro ω φ φ' hφ
    have eφ : φ' = φ := DFunLike.ext _ _ fun z => by rw [hφ z, Complex.ofReal_zero,add_zero]
    rw [eφ,zero_mul,zero_mul,add_zero]
  · have hCast := N5_2.hull_cast (N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0).symm
      (N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0).symm hHull
    convert hCast using 1 <;> first
      | rfl
      | (funext i; dsimp only [v,N7_1N.fw]; rw [N5_2.word_xL]; rfl)
      | (funext i; dsimp only [v,N7_1N.fw]; rw [N5_2.word_xR]; rfl)
      | (funext i; dsimp only [v,N7_1N.fw]; rw [N5_2.word_ρL]; rfl)
      | (funext i; dsimp only [v,N7_1N.fw]; rw [N5_2.word_ρR]; rfl)
  · filter_upwards [hgen] with ω hη
    simpa only [Complex.ofReal_zero,sub_zero] using hη

/-- All protected unmarked real points form an open subset of the real line. -/
def protectedReal (k : ℝ) (w : Word) : Set ℝ :=
  {x | x ∉ w.marks ∧ ((0 < x ∧ avoid k ≤ Sec4.cumWeightRight k (w.heights k x)) ∨
    (x < 0 ∧ avoid k ≤ Sec4.cumWeightLeft k (w.heights k x)))}

theorem isOpen_protectedReal (k : ℝ) (w : Word) : IsOpen (protectedReal k w) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hxJ : x ∉ N7_1H.marksF w := by
    change x ∉ (N7_1H.marksF w : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact hx.1
  have hconst := N7_1H.stepsOf_valid k w x hxJ
  have hmarks := (N7_1H.finite_marks w).isClosed.isOpen_compl.mem_nhds hx.1
  rcases hx.2 with ⟨hs,hv⟩|⟨hs,hv⟩
  · filter_upwards [hconst,hmarks,Ioi_mem_nhds hs] with y hy hyJ hys
    change w.heights k y = w.heights k x at hy
    exact ⟨hyJ,Or.inl ⟨hys,by change avoid k ≤ Sec4.cumWeightRight k (w.heights k y); rw [hy]; exact hv⟩⟩
  · filter_upwards [hconst,hmarks,Iio_mem_nhds hs] with y hy hyJ hys
    change w.heights k y = w.heights k x at hy
    exact ⟨hyJ,Or.inr ⟨hys,by change avoid k ≤ Sec4.cumWeightLeft k (w.heights k y); rw [hy]; exact hv⟩⟩

/-- The image of any open real set is exhausted by compact rational intervals.
Consequently avoiding it is a measurable curve event. -/
theorem measurableSet_avoid_real {A : Set ℝ} (hA : IsOpen A) :
    MeasurableSet {c : Curve | Disjoint c.trace (realPt '' A)} := by
  have he : {c : Curve | Disjoint c.trace (realPt '' A)} =
      ⋂ q : ℚ × ℚ, {c : Curve | Icc (q.1:ℝ) (q.2:ℝ) ⊆ A →
        Disjoint c.trace (realPt '' Icc (q.1:ℝ) (q.2:ℝ))} := by
    ext c
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h q hq
      exact h.mono_right (image_mono hq)
    · intro h
      rw [Set.disjoint_left]
      rintro _ hc ⟨x,hx,rfl⟩
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hA x hx
      obtain ⟨l,hl,hxL⟩ := exists_rat_btwn (show x-ε<x by linarith)
      obtain ⟨r,hxR,hr⟩ := exists_rat_btwn (show x<x+ε by linarith)
      have hq : Icc (l:ℝ) (r:ℝ) ⊆ A := by
        intro y hy
        apply hball
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      exact Set.disjoint_left.1 (h (l,r) hq) hc ⟨x,⟨hxL.le,hxR.le⟩,rfl⟩
  rw [he]
  apply MeasurableSet.iInter
  intro q
  by_cases h : Icc (q.1:ℝ) (q.2:ℝ) ⊆ A
  · simpa only [h,true_implies] using N4_1.measurableSet_disjoint_trace
      (isCompact_Icc.image N61_1.continuous_realPt : IsCompact (realPt '' Icc (q.1:ℝ) (q.2:ℝ)))
  · simp [h]

/-- The chordal law of every ordered word avoids all the protected points
on both real rays, including the terminal point. -/
theorem ae_avoid_chord {k : ℝ} {w : Word} (hk : flowing k) (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, Disjoint c.trace (realPt '' protectedReal k w) := by
  obtain ⟨e,X,h,hC,hG,hFlow⟩ := normalized_flow hk.1 hw
  let v := N7_1N.fw k w
  obtain ⟨hv,_,hLaw⟩ := N7_1N.norm_word hk.1 hw
  obtain ⟨hm,⟨F,B,hP,hHull,_⟩,hae⟩ := hC
  letI : IsProbabilityMeasure e.law := hP
  have hG' : IsGFFWithBoundaryData e.law h (w.heights k) (N7_1H.marksF w : Set ℝ) := by
    rw [N7_1H.coe_marksF]; exact hG
  have hAvoid := Supp8.gb7aFlowStatement.ae_forall hk.1 hk.2 (N7_1H.stepsOf_valid k w) hG' hFlow
  have hR : Runs k v e.law X := ⟨hm,⟨F,B,hP,hHull.1⟩,hae⟩
  have hCm : AEMeasurable (fun ω => (X ω).path) e.law :=
    (PathMeasurable.measurable_path'.comp hm).aemeasurable.congr
      (hae.mono fun ω hh => (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh.2)).symm)
  have hpath : e.law.map (fun ω => (X ω).path) = chordal k w := by
    rw [← hLaw,N6_3.chordal_eq_raw hk.1 hv hR]
    apply Measure.map_congr
    exact hae.mono fun ω hh => PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh.2)
  rw [← hpath]
  apply N4_1.ae_map_of_ae hCm (measurableSet_avoid_real (isOpen_protectedReal k w))
  filter_upwards [hAvoid,hae] with ω hh hg
  rw [Set.disjoint_left]
  rintro _ hc ⟨x,hx,rfl⟩
  have hJ : x ∉ N7_1H.marksF w := by
    change x ∉ (N7_1H.marksF w : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact hx.1
  have hη (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ (X ω).life) : (X ω).η t ≠ (x:ℂ) := by
    rcases hx.2 with ⟨hs,hv⟩|⟨hs,hv⟩
    · exact (hh t ht x hJ).1 hs (by simpa [avoid,N7_1H.stepsOf] using hv)
    · exact (hh t ht x hJ).2 hs (by simpa [avoid,N7_1H.stepsOf] using hv)
  rw [N9_2Path.trace_path hg.2] at hc
  obtain ⟨r,hr,he⟩ := hc
  unfold Stage.fromTime at he
  split_ifs at he with hlt
  · let t := (r/(1-r)).toNNReal
    by_cases hT : (t:ℝ≥0∞) ≤ (X ω).life
    · exact hη t hT (OnePoint.coe_injective he)
    · have hlife : (X ω).life ≠ ⊤ := fun htop => hT (by rw [htop]; exact le_top)
      rw [hg.2.2.2.1 t (le_of_not_ge hT)] at he
      exact hη _ (ENNReal.coe_toNNReal hlife).le (OnePoint.coe_injective he)
  · unfold Stage.endPoint at he
    split_ifs at he with ht
    · exact OnePoint.infty_ne_coe _ he
    · exact hη _ (ENNReal.coe_toNNReal ht).le (OnePoint.coe_injective he)

end IGBlueprint.Lib.N42_1Avoid

#print axioms IGBlueprint.Lib.N42_1Avoid.normalized_flow
#print axioms IGBlueprint.Lib.N42_1Avoid.isOpen_protectedReal
#print axioms IGBlueprint.Lib.N42_1Avoid.measurableSet_avoid_real
#print axioms IGBlueprint.Lib.N42_1Avoid.ae_avoid_chord
