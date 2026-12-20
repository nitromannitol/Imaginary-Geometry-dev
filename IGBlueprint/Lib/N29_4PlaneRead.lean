import IGBlueprint.Lib.N29_4HighPlane
import IGBlueprint.Lib.N29_4HighMoments

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Finset
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem high_read_continuous_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im) :
    ContinuousOn (fun t => a.g t z) (Iic T) ∧
      ContinuousOn (fun t => a.argDeriv t z) (Iic T) := by
  have hr0 : 0 < z.im := (by positivity : 0 < 8*R).trans hr
  have hzN : z.im ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have hzH : z ∈ H := hr0
  have hb (t : ℝ≥0) (ht : t ≤ T) : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
    (fillH_mono (image_mono (Set.Icc_subset_Icc_right ht))).trans hK
  have hE (t : ℝ≥0) (ht : t ≤ T) : z ∈ a.exterior t := by
    rw [exterior_eq_fill ha]
    exact ⟨hzH,ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hb t ht)
      (by rw [ofReal_zero,sub_zero]; linarith)⟩
  have hseq (t : ℝ≥0) (ht : t ≤ T) (s : ℕ → ℝ≥0) (hs : Tendsto s atTop (𝓝 t))
      (hsT : ∀ n, s n ≤ T) :
      Tendsto (fun n => a.g (s n) z) atTop (𝓝 (a.g t z)) ∧
        Tendsto (fun n => a.argDeriv (s n) z) atTop (𝓝 (a.argDeriv t z)) := by
    have h := actual_kernel_seq ha ht hs hsT
    refine ⟨h.2.1.tendsto_at (hE t ht),?_⟩
    have h1 := h.2.2.tendsto_at (hE t ht)
    have hp : 0 < (deriv (a.g t) z).re := by
      have hh := abs_re_le_norm (deriv (a.g t) z-1)
      rw [sub_re,one_re,abs_le] at hh
      have hbound := high_deriv_bound_at ha t hR (hb t ht) hr
      have hsmall : 2*R/z.im < 1 := (div_lt_iff₀ hr0).2 (by linarith)
      change ‖deriv (a.g t) z-1‖ ≤ 2*R/z.im at hbound
      linarith [hh.1]
    have h2 := (continuousAt_arg (Or.inl hp)).tendsto.comp h1
    rw [high_arg_eq_at ha t hR (hb t ht) hr]
    refine h2.congr ?_
    intro n
    exact (high_arg_eq_at ha (s n) hR (hb _ (hsT n)) hr).symm
  constructor <;> intro t ht
  · rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
    rw [ContinuousAt,tendsto_iff_seq_tendsto]
    intro s hs
    exact (hseq t ht (fun n => (s n : ℝ≥0)) ((continuous_subtype_val.tendsto _).comp hs) (fun n => (s n).2)).1
  · rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
    rw [ContinuousAt,tendsto_iff_seq_tendsto]
    intro s hs
    exact (hseq t ht (fun n => (s n : ℝ≥0)) ((continuous_subtype_val.tendsto _).comp hs) (fun n => (s n).2)).2


theorem high_mark_arg_continuous_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im)
    {v : ℝ≥0 → ℝ} (hv : ContinuousOn v (Iic T)) :
    ContinuousOn (fun t => (a.g t z-v t).arg) (Iic T) := by
  have hr0 : 0 < z.im := (by positivity : 0 < 8*R).trans hr
  refine continuousOn_arg.comp ((high_read_continuous_at ha hR hK hr).1.sub
    (continuous_ofReal.comp_continuousOn hv)) fun t ht => Or.inr ?_
  have hb : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
    (fillH_mono (image_mono (Set.Icc_subset_Icc_right ht))).trans hK
  have hE : z ∈ H \ fillH (a.track t) := by
    refine ⟨hr0,?_⟩
    apply ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hb)
    simp
    linarith [(le_abs_self z.im).trans (abs_im_le_norm z)]
  have h := (actual_mapOut ha t).1.2.mapsTo hE
  simpa using ne_of_gt (show 0 < (a.g t z).im from h)


theorem high_weightedArgs_continuous_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im)
    {w : Word} (hw : w.legal) (s : Side) :
    ContinuousOn (fun t => a.weightedArgs w s t (a.g t z)) (Iic T) := by
  unfold HalfPath.weightedArgs
  refine continuousOn_finset_sum _ fun i _ => continuousOn_const.mul
    (high_mark_arg_continuous_at ha hR hK hr (mark_continuous ha ?_).continuousOn)
  cases s
  · simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
  · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i


theorem high_force_time_continuous_at {a : HalfPath} (ha : a.valid) (q : ℝ) {w : Word} (hw : w.legal)
    (b e : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im) :
    ContinuousOn (fun t => a.forceMean q w b t (W t) e z) (Iic T) := by
  have harg := high_mark_arg_continuous_at ha hR hK hr hW.continuousOn
  have hA := (high_weightedArgs_continuous_at ha hR hK hr hw .left).add
    (high_weightedArgs_continuous_at ha hR hK hr hw .right)
  have hB := (high_mark_arg_continuous_at ha hR hK hr (edge_continuous ha .right).continuousOn).sub
    (high_mark_arg_continuous_at ha hR hK hr (edge_continuous ha .left).continuousOn)
  have hD := (high_read_continuous_at ha hR hK hr).2
  unfold HalfPath.forceMean
  exact (continuousOn_const.sub (continuousOn_const.mul
    (((continuousOn_const.mul harg).add hA).add (continuousOn_const.mul hB)))).sub (continuousOn_const.mul hD)


theorem highGreenDiff_continuous_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z y : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R)
    (hr : 8*R+2 < z.im) (hs : 8*R+2 < y.im) :
    ContinuousOn (fun t => actualGreenDiff a t z y) (Iic T) := by
  have hz (t : ℝ≥0) (ht : t ≤ T) : z ∈ a.exterior t := high_survives_at ha hR hK hr ht (mem_closedBall_self zero_le_one)
  have hy (t : ℝ≥0) (ht : t ≤ T) : y ∈ a.exterior t := high_survives_at ha hR hK hs ht (mem_closedBall_self zero_le_one)
  have hg := (high_read_continuous_at ha hR hK (show 8*R < z.im by linarith)).1
  have hh := (high_read_continuous_at ha hR hK (show 8*R < y.im by linarith)).1
  have hz' (t : ℝ≥0) (ht : t ≤ T) : z ∈ QuantumZipper.H \ fillH (a.track t) := by
    change z ∈ H \ fillH (a.track t)
    rw [←exterior_eq_fill ha]
    exact hz t ht
  have hy' (t : ℝ≥0) (ht : t ≤ T) : y ∈ QuantumZipper.H \ fillH (a.track t) := by
    change y ∈ H \ fillH (a.track t)
    rw [←exterior_eq_fill ha]
    exact hy t ht
  have hgH (t : ℝ≥0) (ht : t ≤ T) : 0 < (a.g t z).im :=
    (actual_mapOut ha t).1.2.mapsTo (hz' t ht)
  have hhH (t : ℝ≥0) (ht : t ≤ T) : 0 < (a.g t y).im :=
    (actual_mapOut ha t).1.2.mapsTo (hy' t ht)
  by_cases he : z = y
  · have hd := surviving_deriv_continuous ha (hz T le_rfl)
    have hn (t : ℝ≥0) (ht : t ∈ Iic T) : deriv (a.g t) z ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn (prefix_hull ha t).isOpen (actual_mapOut ha t).1.1
        (actual_mapOut ha t).1.2.injOn (hz' t ht)
    have h1 : ContinuousOn (fun t => Real.log (a.g t z).im) (Iic T) :=
      Real.continuousOn_log.comp (continuous_im.comp_continuousOn hg) (fun t ht => (hgH t ht).ne')
    have h2 : ContinuousOn (fun t => Real.log ‖deriv (a.g t) z‖) (Iic T) :=
      Real.continuousOn_log.comp hd.norm (fun t ht => norm_ne_zero_iff.2 (hn t ht))
    refine (((continuousOn_const : ContinuousOn (fun _ : ℝ≥0 => Real.log z.im) (Iic T)).sub h1).add h2).congr fun t ht => ?_
    change actualGreenDiff a t z y = _
    rw [←he,actualGreenDiff_diagonal ha t (hz t ht)]
    rfl
  · have hn (t : ℝ≥0) (ht : t ∈ Iic T) : a.g t z-a.g t y ≠ 0 := sub_ne_zero.2
      (fun h => he ((actual_mapOut ha t).1.2.injOn (hz' t ht)
        (hy' t ht) h))
    have hn' (t : ℝ≥0) (ht : t ∈ Iic T) : a.g t z-conj (a.g t y) ≠ 0 := by
      intro h
      have h' := congrArg im h
      rw [sub_im,conj_im,zero_im] at h'
      linarith [hgH t ht,hhH t ht]
    have h1 : ContinuousOn (fun t => Real.log ‖a.g t z-conj (a.g t y)‖) (Iic T) :=
      Real.continuousOn_log.comp (hg.sub (continuous_conj.comp_continuousOn hh)).norm
        (fun t ht => norm_ne_zero_iff.2 (hn' t ht))
    have h2 : ContinuousOn (fun t => Real.log ‖a.g t z-a.g t y‖) (Iic T) :=
      Real.continuousOn_log.comp (hg.sub hh).norm (fun t ht => norm_ne_zero_iff.2 (hn t ht))
    refine ((continuousOn_const : ContinuousOn (fun _ : ℝ≥0 => QuantumZipper.greenH z y) (Iic T)).sub (h1.sub h2)).congr fun t ht => ?_
    exact actualGreenDiff_eq ha t (hz t ht) (hy t ht) he


end IGBlueprint.Lib.N29_4
