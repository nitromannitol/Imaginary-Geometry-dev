import IGBlueprint.Lib.N4_6Zip
import InteractingSLE.Spec.Supplement.GB7aCmpPath
import InteractingSLE.Foundations.Loewner.TraceClose
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N5_2Q
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N9_2Path
import InteractingSLE.Spec.Supplement.GB7aCmp
import InteractingSLE.Spec.Supplement.FlowLocal


/-! The inverse chart at a closed positive horizon, including the natural
lifetime. Its continuous extension reads the actual terminal trace tip. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedChart

open InteractingSLE N6_3Inv
open QuantumZipper (Hbar fwdMapInv)

/-- Boundary limits and the bounded displacement of the inverse map give
continuity of the same spherical chart used at strictly alive times. -/
theorem continuous_uzChart_of_bdry {W : ℝ → ℝ} {t : ℝ}
    (hW : Continuous W) (h0 : W 0 = 0) (ht : 0 ≤ t)
    (hb : InteractingSLE.HasBdryLimits (fwdMapInv W t)) : Continuous (uzChart W t) := by
  let F := extendFrom QuantumZipper.H (fwdMapInv W t)
  have hFc : ContinuousOn F Hbar := hb.continuousOn
  obtain ⟨C,hC⟩ := InteractingSLE.exists_norm_fwdMapInv_sub_le hW h0 ht
  have hbound (z : ℂ) (hz : z ∈ Hbar) : ‖F z-z‖ ≤ C := by
    have hzc : z ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hz
    haveI : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
    refine le_of_tendsto (((hb.tendsto hz).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm) ?_
    exact eventually_nhdsWithin_of_forall fun u hu => hC u hu
  refine OnePoint.continuous_map (hFc.comp_continuous continuous_foldI foldI_mem) ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  refine tendsto_comap_iff.2 ?_
  have hlow : Tendsto (fun z : ℂ => ‖z‖ - C) (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ (-C) tendsto_comap
  refine tendsto_atTop_mono (fun z => ?_) hlow
  show ‖z‖ - C ≤ ‖F (foldI z)‖
  have h1 := hbound (foldI z) (foldI_mem z)
  have h2 := norm_sub_norm_le (foldI z) (F (foldI z))
  rw [norm_sub_rev,norm_foldI] at h2
  linarith

/-- At a finite closed positive horizon the actual stage has the same
selected chart, including the terminal tip and the pole. -/
theorem zipChart_closed {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) {t : ℝ≥0} (ht : 0 < t) (hl : (t:ℝ≥0∞) ≤ a.life) :
    ContinuousOn (a.zipChart t) (closure half) ∧
    MapsTo (a.zipChart t) (closure half) (closure half) ∧
    (∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) ∧
    a.zipChart t (pt 0) = pt (a.η t) ∧ a.zipChart t pole = pole ∧
    EqOn (a.zipChart t) (uzChart a.toDrive.realDriver t) (closure half) := by
  let W := a.toDrive.realDriver
  have hc : Continuous W := hW.comp continuous_real_toNNReal
  have hz : W 0 = 0 := by simpa [W,Drive.realDriver] using h0
  have hη := GB7a.isLoewnerTraceLT_of_agree hg.1 hl (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun s : ℝ => a.η s.toNNReal) (Icc 0 (t:ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hl
  have htp : 0 < (t:ℝ) := NNReal.coe_pos.2 ht
  have hb := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hc hz htp hηc
  have hcontinuous := continuous_uzChart_of_bdry hc hz htp.le hb
  have he : ∃ f : SphereMap, ContinuousOn f (closure half) ∧
      ∀ z ∈ H, f (pt z) = pt (a.unzip t z) :=
    ⟨uzChart W t,hcontinuous.continuousOn,fun z hz' => uzChart_pt hc hz htp.le hz'⟩
  have hh : ContinuousOn (a.zipChart t) (closure half) ∧
      ∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z) := Classical.epsilon_spec he
  have hEq : EqOn (a.zipChart t) (uzChart W t) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hh.1 hcontinuous.continuousOn subset_closure le_rfl
    rintro _ ⟨z,hz',rfl⟩
    rw [hh.2 z hz',uzChart_pt hc hz htp.le hz']
    rfl
  have hm : MapsTo (a.zipChart t) half half := by
    rintro _ ⟨z,hz',rfl⟩
    rw [hh.2 z hz']
    exact ⟨_,QuantumZipper.RS.fwdMapInv_mem_H hc hz htp.le hz',rfl⟩
  have hzero : pt (0:ℂ) ∈ closure half := N1_1.pt_mem_cl (by simp)
  refine ⟨hh.1,hm.closure_of_continuousOn hh.1,hh.2,?_,?_,hEq⟩
  · rw [hEq hzero,N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (0:ℂ) ∈ Hbar),
      TraceClose.extendFrom_zero_eq hη hc hz htp hηc]
    simp only [Real.toNNReal_coe]
  · rw [hEq N1_1.pole_mem_closure_half]
    rfl

end IGBlueprint.Lib.N42_1ClosedChart

#print axioms IGBlueprint.Lib.N42_1ClosedChart.continuous_uzChart_of_bdry
#print axioms IGBlueprint.Lib.N42_1ClosedChart.zipChart_closed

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
    change IsOptionalHullCoupling k _ _ _ _ e.law F _ _ _ _ _ at hCast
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
