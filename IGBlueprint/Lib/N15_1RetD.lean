import IGBlueprint.Lib.N15_1Early
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N6_3Germ

/-!
# Node 15.1 (A): returns after rational times with positive gaps

IG.tex 7095-7099: "take such a rational time with positive gaps … in its own chart the future
… hits the real line arbitrarily soon". This file gives the probabilistic part.

* `E1`: the real segment `[-1, 1]` on the sphere. Early visits to the closure of the real line
  by a curve from `0` are early visits to `E1` (`earlyIn_E1_of`). Unlike `realClosure`, `E1`
  misses `pole`, so the constant curve at `pole` does not visit it.
* `ae_early_E1`: chords of a ready word with no mark at `0` visit `E1` arbitrarily early, a.s.,
  for `K > 4`.
* `gapEvent`, `pastMeasurable_gapEvent`: positive gaps at a fixed time form a past event.
* `ae_rpath_early`: a.s., at every positive rational time before the lifetime with positive
  gaps, the restarted path visits `E1` arbitrarily early.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint IGBlueprint.Lib.StageMarkov

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The real segment `[-1, 1]` -/

/-- The real segment `[-1, 1]` on the sphere. -/
def E1 : Set Sph := realPt '' Icc (-1) 1

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem isClosed_E1 : IsClosed E1 :=
  (isCompact_Icc.image continuous_realPt).isClosed

theorem E1_nonempty : E1.Nonempty := ⟨realPt 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩

theorem E1_subset : E1 ⊆ realClosure := by
  rintro _ ⟨x, -, rfl⟩
  exact subset_closure ⟨x, rfl⟩

/-- A point of the closure of the real line in the unit disk is in `E1`. -/
theorem mem_E1_of {z : ℂ} (hz : ‖z‖ < 1) (hc : pt z ∈ realClosure) : pt z ∈ E1 := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hR : range realPt = (↑) '' range ((↑) : ℝ → ℂ) := by
    ext p
    simp [realPt, pt]
  have hcl : z ∈ closure (range ((↑) : ℝ → ℂ)) := by
    rw [hind.closure_eq_preimage_closure_image, ← hR]
    exact hc
  have hclosed : IsClosed (range ((↑) : ℝ → ℂ)) := by
    have : range ((↑) : ℝ → ℂ) = {w : ℂ | w.im = 0} := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        simp
      · intro hw
        exact ⟨w.re, Complex.ext (by simp) (by simp [hw.symm])⟩
    rw [this]
    exact isClosed_eq Complex.continuous_im continuous_const
  rw [hclosed.closure_eq] at hcl
  obtain ⟨x, rfl⟩ := hcl
  refine ⟨x, ?_, rfl⟩
  have : |x| < 1 := by simpa using hz
  exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- Early visits to the closure of the real line, by a curve from `0`, are early visits to `E1`. -/
theorem earlyIn_E1_of {c : Curve} (hs : c.start = realPt 0) (h : EarlyIn realClosure c) :
    EarlyIn E1 c := by
  set O : Set Sph := pt '' Metric.ball (0 : ℂ) 1 with hO
  have hOo : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have h0 : c.run 0 ∈ O := by
    rw [show c.run 0 = c.start from rfl, hs]
    exact ⟨0, Metric.mem_ball_self one_pos, by simp [realPt]⟩
  have hcw : ContinuousWithinAt c.run (Icc 0 1) 0 :=
    N1_2.continuousOn_run c 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcw (hOo.mem_nhds h0))
  intro ε hε
  obtain ⟨t, ht, htE⟩ := h (min ε (min δ 1)) (lt_min hε (lt_min hδ one_pos))
  have ht1 : t < min δ 1 := ht.2.trans_le (min_le_right _ _)
  have htO : c.run t ∈ O := hball ⟨show dist t 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht1.trans_le (min_le_left _ _),
    ht.1.le, (ht1.trans_le (min_le_right _ _)).le⟩
  obtain ⟨z, hz, hzt⟩ := htO
  refine ⟨t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, ?_⟩
  rw [← hzt] at htE ⊢
  exact mem_E1_of (by simpa using hz) htE

/-- **Unforced chords visit `E1` arbitrarily early.** -/
theorem ae_early_E1 {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready) (h0 : ∀ s, w.cum s 0 = 0) :
    ∀ᵐ c ∂chordal K w, EarlyIn E1 c := by
  have hK0 : 0 < K := by linarith
  have hav : (0 : ℝ) < avoid K := by unfold avoid; linarith
  filter_upwards [ae_early_real hK0 hw (by rw [h0]; exact hav) (by rw [h0]),
    N4_3Start.ae_start hK0 hw.1 (PathMeasurable.aemeasurable_path hK0 hw.1)] with c hc hs
  exact earlyIn_E1_of hs hc

/-! ### Positive gaps -/

/-- Positive gaps at a fixed time, before the lifetime. -/
def gapEvent (w : Word) (t : ℝ≥0) : Set Stage :=
  {a | (t : ℝ≥0∞) < a.life ∧ (a.W t, fun i => a.toDrive.left w i t,
    fun j => a.toDrive.right w j t) ∈
    {p : ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) |
      (∀ i, p.2.1 i ≠ p.1) ∧ ∀ j, p.2.2 j ≠ p.1}}

theorem measurableSet_gapA (n m : ℕ) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) × (Fin m → ℝ) |
      (∀ i, p.2.1 i ≠ p.1) ∧ ∀ j, p.2.2 j ≠ p.1} := by
  have e : {p : ℝ × (Fin n → ℝ) × (Fin m → ℝ) | (∀ i, p.2.1 i ≠ p.1) ∧ ∀ j, p.2.2 j ≠ p.1} =
      (⋂ i, {p : ℝ × (Fin n → ℝ) × (Fin m → ℝ) | p.2.1 i = p.1}ᶜ) ∩
        ⋂ j, {p : ℝ × (Fin n → ℝ) × (Fin m → ℝ) | p.2.2 j = p.1}ᶜ := by
    ext p
    simp
  rw [e]
  refine (MeasurableSet.iInter fun i => (measurableSet_eq_fun ?_ measurable_fst).compl).inter
    (MeasurableSet.iInter fun j => (measurableSet_eq_fun ?_ measurable_fst).compl)
  · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)

theorem pastMeasurable_gapEvent (w : Word) (t : ℝ≥0) : PastMeasurable w t (gapEvent w t) :=
  MeasurableSpace.measurableSet_generateFrom
    ⟨t, le_rfl, _, measurableSet_gapA w.left.length w.right.length, rfl⟩

/-- With positive gaps the restarted word has no mark at `0`. -/
theorem cum_reword_zero {w : Word} {t : ℝ≥0} {a : Stage}
    (hL : ∀ i, a.toDrive.left w i t ≠ a.W t) (hR : ∀ j, a.toDrive.right w j t ≠ a.W t)
    (s : Side) : (a.reword w t).cum s 0 = 0 := by
  cases s
  · show (∑ i : Fin (a.reword w t).left.length,
      if |((a.reword w t).left.get i).1| ≤ 0 then ((a.reword w t).left.get i).2 else 0) = 0
    refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
    have hx : (a.reword w t).xL i = 0 := abs_nonpos_iff.1 h
    rw [N15_1M.xL_rw, sub_eq_zero] at hx
    exact hL _ hx
  · show (∑ i : Fin (a.reword w t).right.length,
      if |((a.reword w t).right.get i).1| ≤ 0 then ((a.reword w t).right.get i).2 else 0) = 0
    refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
    have hx : (a.reword w t).xR i = 0 := abs_nonpos_iff.1 h
    rw [N15_1M.xR_rw, sub_eq_zero] at hx
    exact hR _ hx

/-! ### The Markov step -/

/-- **Early visits after a time with positive gaps.** -/
theorem ae_rpath_early_at {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready) {t : ℝ≥0}
    (ht : 0 < t) :
    ∀ᵐ a ∂stageLaw K w, a ∈ gapEvent w t → EarlyIn E1 (rpath w t a) := by
  have hK0 : 0 < K := by linarith
  set P : Set Curve := {c | EarlyQ E1 c} with hP
  have hPm : MeasurableSet P := measurableSet_earlyQ E1
  have h := stage_markov_restart hK0 hw.1 ht (pastMeasurable_gapEvent w t) hPm.compl
  have hS : MeasurableSet {a : Stage | a ∈ gapEvent w t ∧ (t : ℝ≥0∞) < a.life} :=
    (measurableSet_of_past (X := id)
      (N2_1.adapted_const (X := fun s (a : Stage) => a.W s) PathMeasurable.measurable_life
        fun s => stW s)
      (fun i => N2_1.adapted_const PathMeasurable.measurable_life fun s => stV .left i.val s)
      (fun j => N2_1.adapted_const PathMeasurable.measurable_life fun s => stV .right j.val s)
      (pastMeasurable_gapEvent w t)).inter
      (measurableSet_lt measurable_const PathMeasurable.measurable_life)
  have hae : (fun a : Stage => chordal K (a.reword w t) Pᶜ) =ᵐ[(stageLaw K w).restrict
      {a : Stage | a ∈ gapEvent w t ∧ (t : ℝ≥0∞) < a.life}] 0 := by
    refine (ae_restrict_iff' hS).2 ?_
    filter_upwards [N15_1M.ae_ready_reword hK0 hw.1 t] with a ha hmem
    have hg := hmem.1.2
    have h0 := cum_reword_zero (w := w) (t := t) (a := a) hg.1 hg.2
    have hE := ae_early_E1 hK (ha hmem.2) h0
    exact ae_iff.1 (hE.mono fun c hc => earlyQ_of_earlyIn hc)
  have hzero : ∫⁻ a in {a : Stage | a ∈ gapEvent w t ∧ (t : ℝ≥0∞) < a.life},
      chordal K (a.reword w t) Pᶜ ∂stageLaw K w = 0 :=
    (lintegral_congr_ae hae).trans lintegral_zero
  rw [hzero] at h
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) h
  simp only [mem_setOf_eq, not_imp] at ha
  refine ⟨ha.1, ha.1.1, fun hq => ha.2 ?_⟩
  exact earlyIn_of_earlyQ isClosed_E1 E1_nonempty hq

/-- **Early visits after every positive rational time with positive gaps** (sub-step 1). -/
theorem ae_rpath_early {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw K w, ∀ r : ℚ, 0 < r → a ∈ gapEvent w (r : ℝ).toNNReal →
      EarlyIn E1 (rpath w (r : ℝ).toNNReal a) := by
  refine ae_all_iff.2 fun r => ?_
  by_cases hr : 0 < r
  · have hr' : 0 < (r : ℝ).toNNReal := Real.toNNReal_pos.2 (by exact_mod_cast hr)
    filter_upwards [ae_rpath_early_at hK hw hr'] with a ha _ hg
    exact ha hg
  · exact Eventually.of_forall fun a h => absurd h hr

/-! ### Dense rational times with positive gaps (sub-step 3) -/

/-- **A rational time with positive gaps in every live interval**: the collision sets are null and
the gaps are continuous. -/
theorem exists_rat_gap {w : Word} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i))
    (hcL : ∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧
      a.W s.toNNReal = a.toDrive.left w i s.toNNReal} = 0)
    (hcR : ∀ j, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧
      a.W s.toNNReal = a.toDrive.right w j s.toNNReal} = 0)
    {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ < s₂) (hl : (s₂.toNNReal : ℝ≥0∞) < a.life) :
    ∃ r : ℚ, s₁ < r ∧ (r : ℝ) < s₂ ∧ a ∈ gapEvent w (r : ℝ).toNNReal := by
  set C : Set ℝ := (⋃ i, {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧
      a.W s.toNNReal = a.toDrive.left w i s.toNNReal}) ∪
    ⋃ j, {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧
      a.W s.toNNReal = a.toDrive.right w j s.toNNReal} with hC
  have hC0 : volume C = 0 :=
    measure_union_null (measure_iUnion_null hcL) (measure_iUnion_null hcR)
  have hne : (Ioo s₁ s₂ \ C).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, diff_eq_empty] at h
    have := measure_mono_null h hC0
    rw [Real.volume_Ioo] at this
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 h12)).ne' this
  obtain ⟨s, hs, hsC⟩ := hne
  have hlt : ∀ x : ℝ, x < s₂ → ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun x hx =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hx.le)) hl
  set O : Set ℝ := (⋂ i : Fin w.left.length, {x : ℝ | a.toDrive.left w i x.toNNReal ≠
      a.W x.toNNReal}) ∩ ⋂ j : Fin w.right.length, {x : ℝ | a.toDrive.right w j x.toNNReal ≠
      a.W x.toNNReal} with hO
  have hWr : Continuous fun x : ℝ => a.W x.toNNReal := hW.comp continuous_real_toNNReal
  have hOo : IsOpen O := by
    refine (isOpen_iInter_of_finite fun i => isOpen_ne_fun ?_ hWr).inter
      (isOpen_iInter_of_finite fun j => isOpen_ne_fun ?_ hWr)
    · exact (hV .left i.val).comp continuous_real_toNNReal
    · exact (hV .right j.val).comp continuous_real_toNNReal
  have hsO : s ∈ O := by
    have hs0 : 0 ≤ s := h0.trans hs.1.le
    refine ⟨mem_iInter.2 fun i h => hsC (Or.inl (mem_iUnion.2 ⟨i, hs0, hlt s hs.2, h.symm⟩)),
      mem_iInter.2 fun j h => hsC (Or.inr (mem_iUnion.2 ⟨j, hs0, hlt s hs.2, h.symm⟩))⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hOo.inter isOpen_Ioo) s ⟨hsO, hs⟩
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show s < s + ε by linarith)
  have hrmem := hball (show dist (r : ℝ) s < ε by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  refine ⟨r, hrmem.2.1, hrmem.2.2, hlt r hrmem.2.2, fun i => ?_, fun j => ?_⟩
  · exact mem_iInter.1 hrmem.1.1 i
  · exact mem_iInter.1 hrmem.1.2 j

/-! ### A real shifted tip is a return (sub-step 2c) -/

section RealTip

open QuantumZipper QuantumZipper.RS InteractingSLE

/-- A point of the hull on the frontier of its complement lies on the trace, before the horizon
(Leo's `ZhanGT4.mem_image_of_mem_fwdHull_of_mem_closure`, with the finite-horizon trace). -/
theorem mem_image_of_mem_closure_LT {W : ℝ → ℝ} {T : ℝ} {η : ℝ → ℂ}
    (hη : IsLoewnerTraceLT W T η) {t : ℝ} (ht : 0 ≤ t) (htT : t < T)
    {z : ℂ} (hz : z ∈ fwdHull W t) (hzc : z ∈ closure (QuantumZipper.H \ fwdHull W t)) : z ∈ η '' Icc 0 t := by
  by_contra hzA
  set A := η '' Icc 0 t with hA
  have hAc : IsCompact A := hη.isCompact_image htT
  have hzK := hz
  rw [hη.2.2 t ht htT] at hzK
  obtain ⟨hzH, hzF⟩ := hzK
  rw [hAc.isClosed.closure_eq] at hzF
  have hbdd : Bornology.IsBounded (connectedComponentIn (QuantumZipper.H \ A) z) := hzF.resolve_left hzA
  have hAne : A.Nonempty := ⟨η 0, mem_image_of_mem _ ⟨le_rfl, ht⟩⟩
  have hd : 0 < Metric.infDist z A := (hAc.isClosed.notMem_iff_infDist_pos hAne).1 hzA
  set r : ℝ := min (Metric.infDist z A) z.im with hr
  have hr0 : 0 < r := lt_min hd hzH
  have hball : Metric.ball z r ⊆ QuantumZipper.H \ A := by
    intro w hw
    rw [Metric.mem_ball] at hw
    refine ⟨?_, fun hwA => ?_⟩
    · show 0 < w.im
      have := Complex.abs_im_le_norm (w - z)
      rw [Complex.sub_im, ← dist_eq_norm] at this
      have h2 : dist w z < z.im := hw.trans_le (min_le_right _ _)
      linarith [(abs_le.1 this).1]
    · have := Metric.infDist_le_dist_of_mem hwA (x := z)
      rw [dist_comm] at this
      linarith [min_le_left (Metric.infDist z A) z.im]
  have hballK : Metric.ball z r ⊆ fwdHull W t := by
    intro w hw
    have hsub : Metric.ball z r ⊆ connectedComponentIn (QuantumZipper.H \ A) z :=
      (convex_ball z r).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hr0) hball
    have hwC := hsub hw
    rw [hη.2.2 t ht htT, ← hA]
    refine ⟨(hball hw).1, Or.inr ?_⟩
    rw [hAc.isClosed.closure_eq, ← connectedComponentIn_eq hwC]
    exact hbdd
  obtain ⟨w, hw, hwb⟩ := Metric.mem_closure_iff.1 hzc r hr0
  exact hw.2 (hballK (by rw [Metric.mem_ball, dist_comm]; exact hwb))

/-- **A real boundary value of the inverse map** is on the trace or real, before the horizon. -/
theorem extendFrom_real_LT {W : ℝ → ℝ} {T : ℝ} {η : ℝ → ℂ} (hη : IsLoewnerTraceLT W T η)
    (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) (htT : t < T) (v : ℝ) :
    extendFrom QuantumZipper.H (fwdMapInv W t) v ∈ η '' Icc 0 t ∨ (extendFrom QuantumZipper.H (fwdMapInv W t) v).im = 0 := by
  set z := extendFrom QuantumZipper.H (fwdMapInv W t) v with hz
  have hlim : Tendsto (fwdMapInv W t) (𝓝[QuantumZipper.H] (v : ℂ)) (𝓝 z) :=
    (hη.hasBdryLimits hW hW0 ht htT).tendsto (ofReal_mem_Hbar v)
  haveI : (𝓝[QuantumZipper.H] (v : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real v
  have hev : ∀ᶠ y in 𝓝[QuantumZipper.H] (v : ℂ), fwdMapInv W t y ∈ QuantumZipper.H \ fwdHull W t :=
    eventually_nhdsWithin_of_forall fun y hy => fwdMapInv_mem_compl_fwdHull hW hW0 ht hy
  by_cases hzH : z ∈ QuantumZipper.H
  · left
    have hnot := hη.extendFrom_not_mem hW hW0 ht htT (x := (v : ℂ)) (by simp)
    have hzK : z ∈ fwdHull W t := by_contra fun h => hnot ⟨hzH, h⟩
    exact mem_image_of_mem_closure_LT hη ht htT hzK (mem_closure_of_tendsto hlim hev)
  · right
    have hge : 0 ≤ z.im := ge_of_tendsto ((Complex.continuous_im.tendsto z).comp hlim)
      (hev.mono fun y hy => le_of_lt (show 0 < (fwdMapInv W t y).im from hy.1))
    have hle : z.im ≤ 0 := not_lt.1 hzH
    linarith

end RealTip

/-- **A real shifted tip after `t` is a return** to the trace up to `t` or to the real line. -/
theorem stage_return {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t u : ℝ≥0} (h : ((t + u : ℝ≥0) : ℝ≥0∞) < a.life)
    (hreal : (InteractingSLE.Zhan.shiftTip a.W t u).im = 0) :
    pt (a.η (t + u)) ∈ (fun s : ℝ≥0 => pt (a.η s)) '' Icc 0 t ∪ realClosure := by
  obtain ⟨t₂, hut₂, ht₂T⟩ := InteractingSLE.exists_real_btwn_of_lt h
  have hau' : (t : ℝ) + u < t₂ := by simpa using hut₂
  have ht₂ : 0 ≤ t₂ := by linarith [t.coe_nonneg, u.coe_nonneg]
  have hL := hg.1.isLoewnerTraceLT ht₂T
  have hWc : Continuous (InteractingSLE.frozenDrive a.W t₂) :=
    InteractingSLE.continuous_frozenDrive hW.continuousOn
  have hW0' : InteractingSLE.frozenDrive a.W t₂ 0 = 0 := by
    show a.W (min (0 : ℝ) t₂).toNNReal = 0
    rw [min_eq_left ht₂, Real.toNNReal_zero, hW0]
  have htt₂ : (t : ℝ) < t₂ := by linarith [u.coe_nonneg]
  have hfwd : QuantumZipper.fwdMapInv (InteractingSLE.frozenDrive a.W t₂) t = a.unzip t :=
    InteractingSLE.fwdMapInv_eq_of_eqOn t.coe_nonneg htt₂
      fun r hr => by simp only [InteractingSLE.frozenDrive, min_eq_left hr.2]; rfl
  have he := stage_extendFrom_shiftTip hg hW hW0 h
  set v : ℝ := (InteractingSLE.Zhan.shiftTip a.W t u).re with hv
  have hsv : InteractingSLE.Zhan.shiftTip a.W t u = (v : ℂ) :=
    Complex.ext (by simp [hv]) (by simp [hreal])
  rw [hsv, ← hfwd] at he
  rcases extendFrom_real_LT hL hWc hW0' t.coe_nonneg htt₂ v with h1 | h1
  · left
    rw [he] at h1
    obtain ⟨s, hs, hse⟩ := h1
    refine ⟨s.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, ?_⟩
    show pt (a.η s.toNNReal) = pt (a.η (t + u))
    exact congrArg pt hse
  · right
    rw [he] at h1
    refine subset_closure ⟨(a.η (t + u)).re, ?_⟩
    show pt (((a.η (t + u)).re : ℝ) : ℂ) = pt (a.η (t + u))
    congr 1
    exact Complex.ext (by simp) (by simp [h1])

/-! ### From the curve back to the stage (sub-step 2a) -/

local notation "I" => unitInterval

/-- **Early visits of a constant-clock curve pass back to a matched raw curve**, for a closed set. -/
theorem earlyStage_of_match {p q : RawCurve} {E : Set Sph} (hE : IsClosed E)
    (hm : matchCost q p = 0) (hq : ∀ t, Curve.clock q t = (t : ℝ) * Curve.clock q 1)
    (hA : ∀ ε : ℝ, 0 < ε → ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < ε ∧ q t ∈ E) :
    ∀ δ : ℝ, 0 < δ → ∃ s : I, 0 < (s : ℝ) ∧ (s : ℝ) < δ ∧ p s ∈ E := by
  obtain ⟨e, he⟩ := N6_2.match_seq hm
  have hq0 : q 0 = p 0 := N1_2.eq_at_of_match hm 0 fun e => N1_2.orderIso_zero e
  have hqE : q 0 ∈ E := by
    by_contra hn
    have hc : ContinuousAt q 0 := q.continuous.continuousAt
    obtain ⟨U, hU, hUo, h0U⟩ := mem_nhds_iff.1 (hc.preimage_mem_nhds (hE.isOpen_compl.mem_nhds hn))
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hUo 0 h0U
    obtain ⟨t, ht0, htρ, htE⟩ := hA ρ hρ
    have htU : t ∈ U := hball (show dist t 0 < ρ by
      show dist (t : ℝ) ((0 : I) : ℝ) < ρ
      rw [Set.Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htρ)
    exact hU htU htE
  intro δ hδ
  by_contra hcon
  push_neg at hcon
  set s₀ : I := ⟨min (δ / 2) (1 / 2), le_min (by linarith) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩ with hs₀
  have hs₀0 : (0 : ℝ) < s₀ := lt_min (by linarith) (by norm_num)
  have hs₀δ : (s₀ : ℝ) < δ := (min_le_left _ _).trans_lt (by linarith)
  have hs0E : p s₀ ∉ E := fun h => hcon s₀ hs₀0 hs₀δ h
  obtain ⟨x, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e k).symm s₀) (fun _ => mem_univ _)
  have hqx : q x = p s₀ := symm_lim he hφ hlim
  have hx0 : 0 < (x : ℝ) := by
    rcases x.2.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hx : x = 0 := Subtype.ext h.symm
      rw [hx] at hqx
      exact hs0E (hqx ▸ hqE)
  obtain ⟨t, ht0, htx, htE⟩ := hA x hx0
  obtain ⟨σ, -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => e (φ k) t) (fun _ => mem_univ _)
  have hΦ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hqt : q t = p σ := eq_of_subseq he hΦ hlim'
  have hσs : σ ≤ s₀ := by
    have hx' : Tendsto (fun k => (e (φ (ψ k))).symm s₀) atTop (𝓝 x) := hlim.comp hψ.tendsto_atTop
    refine le_of_tendsto hlim' ?_
    filter_upwards [hx'.eventually (eventually_gt_nhds (show t < x from htx))] with k hk
    exact ((OrderIso.lt_symm_apply _).1 hk).le
  rcases σ.2.1.lt_or_eq with hσ | hσ
  · exact hcon σ hσ (lt_of_le_of_lt hσs hs₀δ) (hqt ▸ htE)
  · have hσ0 : σ = 0 := Subtype.ext hσ.symm
    have hconst : ∀ u : I, u ≤ t → q u = q 0 := by
      intro u hu
      have hr : Tendsto (fun k => ((e ((φ ∘ ψ) k) t : I) : ℝ)) atTop (𝓝 0) := by
        have := (continuous_subtype_val.tendsto _).comp hlim'
        rw [hσ0] at this
        exact this
      have hr' : Tendsto (fun k => ((e ((φ ∘ ψ) k) u : I) : ℝ)) atTop (𝓝 0) :=
        squeeze_zero (fun k => (e ((φ ∘ ψ) k) u).2.1)
          (fun k => show ((e ((φ ∘ ψ) k) u : I) : ℝ) ≤ e ((φ ∘ ψ) k) t from
            (e ((φ ∘ ψ) k)).monotone hu) hr
      have hu0 : Tendsto (fun k => e ((φ ∘ ψ) k) u) atTop (𝓝 0) := tendsto_subtype_rng.2 hr'
      rw [eq_of_subseq he hΦ hu0, hq0]
    have h1 := N6_2.clock_eq_zero_of_const hconst
    rw [hq t] at h1
    have h2 : Curve.clock q 1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h ht0.ne'
      · exact h
    rw [N6_2.const_of_clock_one h2 x] at hqx
    exact hs0E (hqx ▸ hqE)

/-- **Early visits of the path of a good stage are early visits of its trace.** -/
theorem early_of_good {b : Stage} (hb : b ∈ PathMeasurable.good) {E : Set Sph} (hE : IsClosed E)
    (h : EarlyIn E b.path) :
    ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (b.η v) ∈ E := by
  obtain ⟨p, hp, hm, hqc⟩ := path_setup (PathMeasurable.fromTime_continuousOn_good hb)
  have hA : ∀ ε : ℝ, 0 < ε → ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) < ε ∧ b.path.rep t ∈ E := by
    intro ε hε
    obtain ⟨t, ht, htE⟩ := h (min ε 1) (lt_min hε one_pos)
    have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
    refine ⟨⟨t, ht.1.le, ht1.le⟩, ht.1, ht.2.trans_le (min_le_left _ _), ?_⟩
    rw [← N1_2.run_eq_rep]
    exact htE
  intro δ hδ
  have hδ' : 0 < min (δ / (1 + δ)) (1 / 2) := lt_min (div_pos hδ (by linarith)) (by norm_num)
  obtain ⟨s, hs0, hsδ, hsE⟩ := earlyStage_of_match hE hm hqc hA _ hδ'
  have hs1 : (s : ℝ) < 1 := hsδ.trans_le ((min_le_right _ _).trans (by norm_num))
  have hsd : (s : ℝ) < δ / (1 + δ) := hsδ.trans_le (min_le_left _ _)
  have h1s : 0 < 1 - (s : ℝ) := by linarith
  refine ⟨((s : ℝ) / (1 - s)).toNNReal, Real.toNNReal_pos.2 (div_pos hs0 h1s), ?_, ?_⟩
  · rw [Real.coe_toNNReal _ (div_nonneg hs0.le h1s.le), div_lt_iff₀ h1s]
    rw [lt_div_iff₀ (by linarith)] at hsd
    linarith
  · rw [hp, N6_2.fromTime_of_lt hs1] at hsE
    exact hsE

/-! ### The restarted trace (sub-step 2b) -/

/-- The restarted stage at `t`. -/
def rStage (w : Word) (t : ℝ≥0) (a : Stage) : Stage := N61_1.mkStage (N2_1.Ψ w (stSh w t a))

theorem rpath_eq {w : Word} {t : ℝ≥0} {a : Stage} (h : rStage w t a ∈ PathMeasurable.good) :
    rpath w t a = (rStage w t a).path :=
  (PathMeasurable.path_eq_raw h).symm

/-- **The restarted trace is the shifted tip** (the identification needed in sub-step 2): the
restarted stage is good and, before its lifetime `life - t`, its trace is the tip of the chain
driven by `W(t + ·) − W(t)`. -/
def RestartTraceAt (w : Word) (t : ℝ≥0) (a : Stage) : Prop :=
  rStage w t a ∈ PathMeasurable.good ∧
    ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life - t → (rStage w t a).η v = InteractingSLE.Zhan.shiftTip a.W t v

/-- `RestartTraceAt` on every regular stage. -/
def RestartTrace (w : Word) : Prop :=
  ∀ (a : Stage) (t : ℝ≥0), a.generated → a.toDrive.frozen w → a.W 0 = 0 → 0 < t →
    (t : ℝ≥0∞) < a.life → RestartTraceAt w t a

/-- **The case of an infinite lifetime**, from `N6_3.rstage`. -/
theorem restartTraceAt_top {w : Word} {t : ℝ≥0} {a : Stage} (hg : a.generated)
    (hf : a.toDrive.frozen w) (hW0 : a.W 0 = 0) (hl : a.life = ⊤) : RestartTraceAt w t a := by
  obtain ⟨hgen, -, hη⟩ := N6_3.rstage (w := w) (t := t) hf.1 hf.2.1 hW0 hg hl
  refine ⟨PathMeasurable.good_of_generated hgen, fun v _ => ?_⟩
  show (N61_1.mkStage (N2_1.Ψ w (stSh w t a))).η v = _
  rw [hη]
  show extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv
      (QuantumZipper.RS.shiftDrive a.toDrive.realDriver t) v) 0 =
    extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv
      (fun s : ℝ => InteractingSLE.Sec7.shiftNN a.W t s.toNNReal) v) 0
  rw [InteractingSLE.fwdMapInv_eq_of_eqOn (t₂ := (v : ℝ) + 1) v.coe_nonneg (by linarith)
    fun r hr => ?_]
  show a.W ((t : ℝ) + r).toNNReal - a.W (t : ℝ).toNNReal = a.W (t + r.toNNReal) - a.W t
  rw [Real.toNNReal_add t.coe_nonneg hr.1, Real.toNNReal_coe]

/-- **`RestartTrace` from its finite-lifetime case.** -/
theorem restartTrace_of_fin {w : Word}
    (hfin : ∀ (a : Stage) (t : ℝ≥0), a.generated → a.toDrive.frozen w → a.W 0 = 0 → 0 < t →
      (t : ℝ≥0∞) < a.life → a.life ≠ ⊤ → RestartTraceAt w t a) : RestartTrace w := by
  intro a t hg hf hW0 ht htl
  by_cases hl : a.life = ⊤
  · exact restartTraceAt_top hg hf hW0 hl
  · exact hfin a t hg hf hW0 ht htl hl

/-! ### Assembly of the stage returns -/

theorem phi_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : x / (1 + x) < y / (1 + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem phi_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x / (1 + x) ≤ y / (1 + y) := by
  rcases hxy.lt_or_eq with h | h
  · exact (phi_lt hx h).le
  · rw [h]

theorem phi_tau {u : ℝ} (hu : u < 1) : u / (1 - u) / (1 + u / (1 - u)) = u := by
  have h1 : 1 - u ≠ 0 := by linarith
  field_simp
  ring

theorem phi_lt_one {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

theorem fromTime_phi (a : Stage) {x : ℝ≥0} :
    a.fromTime ((x : ℝ) / (1 + x)) = pt (a.η x) := by
  rw [N6_2.fromTime_of_lt (phi_lt_one x.coe_nonneg), tau_inv x.coe_nonneg, Real.toNNReal_coe]

theorem phi_add_sub {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) :
    (x + v) / (1 + (x + v)) - x / (1 + x) ≤ v := by
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have h2 : (0 : ℝ) < 1 + (x + v) := by linarith
  rw [div_sub_div _ _ h2.ne' h1.ne', div_le_iff₀ (mul_pos h2 h1)]
  nlinarith [mul_nonneg hv hx, mul_nonneg (mul_nonneg hv hx) hx, mul_nonneg hv hv,
    mul_nonneg (mul_nonneg hv hv) hx]

theorem im_of_mem_E1 {z : ℂ} (h : pt z ∈ E1) : z.im = 0 := by
  obtain ⟨x, -, hx⟩ := h
  have : ((x : ℝ) : ℂ) = z := OnePoint.coe_injective hx
  rw [← this]
  simp

/-- **Stage returns after a dense set of rational times**, from the pathwise inputs. -/
theorem retD_of {w : Word} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0)
    (hcL : ∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧
      a.W s.toNNReal = a.toDrive.left w i s.toNNReal} = 0)
    (hcR : ∀ j, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life ∧
      a.W s.toNNReal = a.toDrive.right w j s.toNNReal} = 0)
    (hearly : ∀ r : ℚ, 0 < r → a ∈ gapEvent w (r : ℝ).toNNReal →
      EarlyIn E1 (rpath w (r : ℝ).toNNReal a))
    (htrace : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → RestartTraceAt w t a) :
    RetD realClosure a := by
  intro α β hα hαβ hβ
  obtain ⟨hβ1, hβl⟩ := live_of_lt_ell (hα.trans hαβ.le) hβ
  have hα1 : α < 1 := hαβ.trans hβ1
  set s₁ : ℝ := α / (1 - α) with hs₁
  set s₂ : ℝ := β / (1 - β) with hs₂
  have hs₁0 : 0 ≤ s₁ := div_nonneg hα (by linarith)
  have hs12 : s₁ < s₂ := by
    rw [hs₁, hs₂, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨r, hr1, hr2, hgap⟩ := exists_rat_gap (w := w) hW hV hcL hcR hs₁0 hs12 hβl
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt hs₁0 hr1
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr0
  set t : ℝ≥0 := (r : ℝ).toNNReal with htdef
  have htr : (t : ℝ) = r := Real.coe_toNNReal _ hr0.le
  have ht0 : 0 < t := Real.toNNReal_pos.2 hr0
  have htl : (t : ℝ≥0∞) < a.life := hgap.1
  refine ⟨r / (1 + r), ?_, ?_, fun ε hε => ?_⟩
  · have h := phi_lt hs₁0 hr1
    rw [phi_tau hα1] at h
    push_cast
    exact h
  · have h := phi_lt hr0.le hr2
    rw [phi_tau hβ1] at h
    push_cast
    exact h
  obtain ⟨hgood, hη⟩ := htrace t ht0 htl
  have hE : EarlyIn E1 (rStage w t a).path := by
    rw [← rpath_eq hgood]
    exact hearly r hrq hgap
  obtain ⟨ρ, htρ, hρl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htl
  have hρ : (0 : ℝ) < (ρ : ℝ) - t := sub_pos.2 (by exact_mod_cast htρ)
  obtain ⟨v, hv0, hvδ, hvE⟩ := early_of_good hgood isClosed_E1 hE (min ε ((ρ : ℝ) - t))
    (lt_min hε hρ)
  have hvε : (v : ℝ) < ε := hvδ.trans_le (min_le_left _ _)
  have hvρ : (t : ℝ) + v < ρ := by linarith [min_le_right ε ((ρ : ℝ) - t)]
  have htvρ : t + v < ρ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]
    exact hvρ
  have htvl : ((t + v : ℝ≥0) : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 htvρ).trans hρl
  have hvl : (v : ℝ≥0∞) < a.life - t := by
    rw [lt_tsub_iff_left, ← ENNReal.coe_add]
    exact htvl
  rw [hη v hvl] at hvE
  have hret := stage_return hg hW hW0 htvl (im_of_mem_E1 hvE)
  have hq : ((t : ℝ) / (1 + t)) = (((r / (1 + r) : ℚ)) : ℝ) := by rw [htr]; push_cast; rfl
  refine ⟨((t + v : ℝ≥0) : ℝ) / (1 + (t + v : ℝ≥0)), ⟨?_, ?_⟩, ?_⟩
  · rw [← hq]
    exact phi_lt t.coe_nonneg (by rw [NNReal.coe_add]; linarith [NNReal.coe_pos.2 hv0])
  · rw [← hq, NNReal.coe_add]
    linarith [phi_add_sub t.coe_nonneg v.coe_nonneg]
  · rw [fromTime_phi]
    rcases hret with ⟨s, hs, hse⟩ | hR
    · left
      refine ⟨(s : ℝ) / (1 + s), ⟨div_nonneg s.coe_nonneg (by positivity), ?_⟩, ?_⟩
      · rw [← hq]
        exact phi_le s.coe_nonneg (NNReal.coe_le_coe.2 hs.2)
      · rw [fromTime_phi]
        exact hse
    · right
      exact hR

/-! ### The runs and the chordal law -/

/-- `RetD` on every run with the stage law as its law. -/
def RunRetD (K : ℝ) (w : Word) : Prop :=
  ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X → e.law.map X = stageLaw K w →
    ∀ᵐ ω ∂e.law, RetD realClosure (X ω)

/-- **`runs_retD` from the restart trace.** -/
theorem runRetD_of {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready) (htr : RestartTrace w) :
    RunRetD K w := by
  intro e X hR hlaw
  have h1 := ae_of_ae_map hR.1.aemeasurable (hlaw ▸ ae_rpath_early hK hw)
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae, h1] with ω hp hfg h1ω
  obtain ⟨hpW0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcL, hcR, -⟩ := hp
  exact retD_of hfg.2 hfg.1.1 hfg.1.2.1 hpW0 hcL hcR h1ω
    fun t ht0 htl => htr (X ω) t hfg.2 hfg.1 hpW0 ht0 htl

/-- **(A) from `RetD` on the runs with the stage law.** -/
theorem ae_noSimplePiece_of_runRetD (K : ℝ) (hK : 0 < K) (w : Word) (hw : w.ready)
    (hret : RunRetD K w) : ∀ᵐ c ∂chordal K w, NoSimplePiece c := by
  have hne : realClosure.Nonempty := ⟨realPt 0, subset_closure ⟨0, rfl⟩⟩
  obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw.1)
  have e1 : stageLaw K w = e.law.map X := hmap.symm
  have hC := runs_retC e X hR (hret e X hR hmap)
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [← e1]; exact PathMeasurable.aemeasurable_path hK hw.1
  have hQ : ∀ᵐ c ∂chordal K w, RetQ realClosure c := by
    show ∀ᵐ c ∂(stageLaw K w).map Stage.path, RetQ realClosure c
    rw [e1, AEMeasurable.map_map_of_aemeasurable hpath hX,
      ae_map_iff (hpath.comp_aemeasurable hX) (measurableSet_retQ _)]
    exact hC.mono fun ω h => retQ_of_retC h
  filter_upwards [ae_growsOff K hK w hw, hQ] with c hG hR'
  exact noSimplePiece_of_retC isClosed_closure hG (retC_of_retQ isClosed_closure hne hR')

/-- **(A) from the restart trace.** -/
theorem ae_noSimplePiece_of_restartTrace (K : ℝ) (hK : 4 < K) (w : Word) (hw : w.ready)
    (htr : RestartTrace w) : ∀ᵐ c ∂chordal K w, NoSimplePiece c :=
  ae_noSimplePiece_of_runRetD K (by linarith) w hw (runRetD_of hK hw htr)

end IGBlueprint.Lib.N15_1
