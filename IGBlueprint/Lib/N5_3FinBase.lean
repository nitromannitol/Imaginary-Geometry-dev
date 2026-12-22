import IGBlueprint.Lib.N5_3FinDisk
import IGBlueprint.Lib.N5_3LiftLocalBase
import IGBlueprint.Lib.N5_3LiftReflection
import IGBlueprint.Lib.N4_5J

/-! The genuine base of a pocket chart, and the divided-difference lift on it. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint IGBlueprint.Lib.N4_2
open IGBlueprint.Lib.N5_3LiftBase IGBlueprint.Lib.N5_3LiftDivide

variable {c : Curve} {p : Pocket}

theorem chart_cont (hp : p.ofChord c) : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
theorem chart_inj (hp : p.ofChord c) : InjOn p.chart (closure half) := hp.2.2.2.2.1.2
theorem chart_zero (hp : p.ofChord c) : p.chart (pt 0) = c.run p.first := hp.2.2.2.2.1.1.2.1
theorem chart_pole (hp : p.ofChord c) : p.chart pole = c.run p.last := hp.2.2.2.2.1.1.2.2

theorem coord_base (hp : p.ofChord c) {u : ℝ} (hu : u ∈ p.side.ray) :
    p.chart (realPt u) = realPt (p.atReal u) ∧ localCoord p.chart (u:ℂ) = (p.atReal u : ℂ) ∧
      p.atReal u ∈ p.side.ray := by
  obtain ⟨x,hx,he⟩ := hp.2.2.2.2.2.1 (show p.chart (realPt u) ∈ p.base from ⟨_,⟨u,hu,rfl⟩,rfl⟩)
  have h1 : p.atReal u = x := by unfold Pocket.atReal; rw [← he]; simp [value,realPt,pt]
  refine ⟨by rw [h1,he],?_,h1 ▸ hx⟩
  change value (p.chart (realPt u)) = _
  rw [← he,h1]; rfl

theorem base_coord (hp : p.ofChord c) {u : ℝ} (hu : u ∈ p.side.ray) :
    realPt (p.atReal u) ∈ p.base := by
  rw [← (coord_base hp hu).1]; exact ⟨_,⟨u,hu,rfl⟩,rfl⟩

theorem ray_convex (s : Side) : Convex ℝ s.ray := by
  cases s
  · have h : Side.left.ray = Iio 0 := by ext x; simp [Side.ray,Side.sign]
    rw [h]; exact convex_Iio 0
  · have h : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray,Side.sign]
    rw [h]; exact convex_Ioi 0

theorem ray_isOpen (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem atReal_mono (hp : p.ofChord c) : StrictMonoOn p.atReal p.side.ray := by
  have h {u : ℝ} (hu : u ∈ p.side.ray) := N6_6.realDerivatives hp hu (coord_base hp hu).1
  refine strictMonoOn_of_deriv_pos (ray_convex _) (fun u hu => ?_) fun u hu => ?_
  · obtain ⟨d,-,hd,-⟩ := h hu
    exact hd.continuousAt.continuousWithinAt
  · rw [(ray_isOpen _).interior_eq] at hu
    obtain ⟨d,hd0,hd,-⟩ := h hu
    rwa [hd.deriv]

theorem coord_cont (hp : p.ofChord c) {z : ℂ} (hz : 0 ≤ z.im) (hn : p.chart (pt z) ≠ pole) :
    ContinuousWithinAt (localCoord p.chart) {w | 0 ≤ w.im} z := by
  have h1 : ContinuousWithinAt (fun w : ℂ => p.chart (pt w)) {w | 0 ≤ w.im} z :=
    ((chart_cont hp) _ (N6_1.pt_mem_closure_half' hz)).comp
      OnePoint.continuous_coe.continuousWithinAt fun w hw => N6_1.pt_mem_closure_half' hw
  exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => p.chart (pt w)) (g := value)
    (N4_5.continuousAt_value hn) h1

theorem upper_finite (hp : p.ofChord c) {z : ℂ} (hz : z ∈ IGBlueprint.H) : p.chart (pt z) ≠ pole := by
  intro h
  have := N9_8.image_half hp ▸ mem_image_of_mem p.chart (show pt z ∈ half from ⟨z,hz,rfl⟩)
  rw [h] at this
  obtain ⟨w,-,hw⟩ := this
  exact OnePoint.coe_ne_infty w hw

theorem base_finite (hp : p.ofChord c) {u : ℝ} (hu : u ∈ p.side.ray) : p.chart (pt u) ≠ pole := by
  have h := (coord_base hp hu).1
  intro he
  exact OnePoint.coe_ne_infty _ (h.symm.trans he)

/-- The divided-difference lift is symmetric. -/
theorem dd_lift_symm {D : Set ℂ} (hD : Convex ℝ D) {f : ℂ → ℂ} {b : ℂ × ℂ → ℝ}
    (hb : ContinuousOn b (D ×ˢ D)) (hb' : ∀ q ∈ D ×ˢ D, ArgOf (b q) (dd f q.1 q.2))
    {q : ℂ × ℂ} (hq : q ∈ D ×ˢ D) : b q.swap = b q := by
  refine arg_lifts_eqOn (hD.prod hD).isPreconnected (f := fun q => dd f q.1 q.2)
    (a := fun q => b q.swap) (b := b)
    (hb.comp continuous_swap.continuousOn fun q hq => ⟨hq.2,hq.1⟩) hb ?_ hb'
    (z₀ := (q.1,q.1)) ⟨hq.1,hq.1⟩ rfl hq
  intro r hr
  have h := hb' r.swap ⟨hr.2,hr.1⟩
  convert h using 1
  unfold dd
  by_cases e : r.1 = r.2
  · simp [e]
  · rw [ite_eq_right e,ite_eq_right (show ¬ r.swap.1 = r.swap.2 from fun h => e h.symm)]
    simp only [Prod.fst_swap,Prod.snd_swap]
    rw [← neg_sub (f r.2),← neg_sub r.2,neg_div_neg_eq]

/-- On the genuine base the divided-difference lift vanishes at every distinct pair. -/
theorem base_dd_limit (hp : p.ofChord c) {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (IGBlueprint.H ×ˢ IGBlueprint.H))
    (hb' : ∀ q ∈ IGBlueprint.H ×ˢ IGBlueprint.H, ArgOf (b q) (dd (localCoord p.chart) q.1 q.2))
    (hd : ∀ z ∈ IGBlueprint.H, b (z,z) = p.arg z) {s t : ℝ} (hs : s ∈ p.side.ray) (ht : t ∈ p.side.ray)
    (hst : s < t) : Tendsto b (𝓝[IGBlueprint.H ×ˢ IGBlueprint.H] ((s:ℂ),(t:ℂ))) (𝓝 0) := by
  obtain ⟨hf,hm,hi,-,-⟩ := N4_5J.pocket_facts hp
  obtain ⟨l,hl,hls⟩ : ∃ l ∈ p.side.ray, l < s := by
    obtain ⟨δ,hδ,hh⟩ := Metric.isOpen_iff.1 (ray_isOpen p.side) s hs
    exact ⟨s-δ/2,hh (by rw [Metric.mem_ball,Real.dist_eq]; simp [abs_of_pos (half_pos hδ),half_lt_self hδ]),
      by linarith⟩
  obtain ⟨r,hr,htr⟩ : ∃ r ∈ p.side.ray, t < r := by
    obtain ⟨δ,hδ,hh⟩ := Metric.isOpen_iff.1 (ray_isOpen p.side) t ht
    exact ⟨t+δ/2,hh (by rw [Metric.mem_ball,Real.dist_eq]; simp [abs_of_pos (half_pos hδ),half_lt_self hδ]),
      by linarith⟩
  have hsub : Icc l r ⊆ p.side.ray := (ray_convex p.side).ordConnected.out hl hr
  have hset : IGBlueprint.H ∪ (fun u : ℝ => (u:ℂ)) '' Icc l r ⊆ {w : ℂ | 0 ≤ w.im} := by
    rintro z (hz|⟨u,_,rfl⟩)
    · exact (show 0 < z.im from hz).le
    · simp
  have hfin : ∀ z ∈ IGBlueprint.H ∪ (fun u : ℝ => (u:ℂ)) '' Icc l r, p.chart (pt z) ≠ pole := by
    rintro z (hz|⟨u,hu,rfl⟩)
    · exact upper_finite hp hz
    · exact base_finite hp (hsub hu)
  have hre {u : ℝ} (hu : u ∈ p.side.ray) : (localCoord p.chart (u:ℂ)).re = p.atReal u := by
    rw [(coord_base hp hu).2.1,ofReal_re]
  have him {u : ℝ} (hu : u ∈ p.side.ray) : (localCoord p.chart (u:ℂ)).im = 0 := by
    rw [(coord_base hp hu).2.1,ofReal_im]
  have hmono : StrictMonoOn (fun u : ℝ => (localCoord p.chart (u:ℂ)).re) p.side.ray := by
    intro x hx y hy hxy
    simp only [hre hx,hre hy]
    exact atReal_mono hp hx hy hxy
  obtain ⟨x,hx⟩ := exists_between hst
  have hxr : x ∈ p.side.ray := hsub ⟨hls.le.trans hx.1.le,hx.2.le.trans htr.le⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (ray_isOpen p.side) x hxr
  have hray : Ioo (x-δ) (x+δ) ⊆ p.side.ray := by rwa [← Real.ball_eq_Ioo]
  have hdiag := N5_3LiftReflection.dd_genuine_diagonal_limit hb hb' hd (x := x) (δ := δ) hδ
    (fun z hz => by
      refine (coord_cont hp hz.2 ?_).mono inter_subset_right
      rcases (show 0 ≤ z.im from hz.2).lt_or_eq with h|h
      · exact upper_finite hp h
      · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
        rw [e]
        refine base_finite hp (hball ?_)
        rw [Metric.mem_ball,Real.dist_eq]
        have := abs_re_le_norm (z-x)
        rw [sub_re,ofReal_re] at this
        exact this.trans_lt (by simpa [Complex.dist_eq] using hz.1))
    (hf.mono inter_subset_right) (fun z _ hz => hm hz) (fun u hu => him (hray hu))
    (hmono.mono hray) (hp.2.2.2.2.2.2.2.2.2.2 x hxr)
  refine N5_3LiftLocalBase.genuine_segment_dd_limit hf hb hb' (l := l) (u := s) (v := t) (r := r) hls htr
    (fun z hz => (coord_cont hp (hset hz) (hfin z hz)).mono hset) ?_
    (fun u hu => him (hsub ⟨hls.le.trans hu.1,hu.2.trans htr.le⟩))
    (hmono.mono fun u hu => hsub ⟨hls.le.trans hu.1,hu.2.trans htr.le⟩) hx hdiag
    (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst
  intro z hz w hw he
  have h1 : p.chart (pt z) = p.chart (pt w) := by
    have a := N6_1.pt_mem_closure_half' (hset hz)
    have e1 : pt (value (p.chart (pt z))) = p.chart (pt z) := by
      have := hfin z hz
      generalize p.chart (pt z) = q at this ⊢
      induction q using OnePoint.rec with
      | infty => exact (this rfl).elim
      | coe z => rfl
    have e2 : pt (value (p.chart (pt w))) = p.chart (pt w) := by
      have := hfin w hw
      generalize p.chart (pt w) = q at this ⊢
      induction q using OnePoint.rec with
      | infty => exact (this rfl).elim
      | coe z => rfl
    rw [← e1,← e2]
    exact congrArg pt he
  exact OnePoint.coe_injective (chart_inj hp (N6_1.pt_mem_closure_half' (hset hz))
    (N6_1.pt_mem_closure_half' (hset hw)) h1)

/-- The same limit without ordering the pair. -/
theorem base_dd_limit' (hp : p.ofChord c) {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (IGBlueprint.H ×ˢ IGBlueprint.H))
    (hb' : ∀ q ∈ IGBlueprint.H ×ˢ IGBlueprint.H, ArgOf (b q) (dd (localCoord p.chart) q.1 q.2))
    (hd : ∀ z ∈ IGBlueprint.H, b (z,z) = p.arg z) {s t : ℝ} (hs : s ∈ p.side.ray) (ht : t ∈ p.side.ray)
    (hst : s ≠ t) : Tendsto b (𝓝[IGBlueprint.H ×ˢ IGBlueprint.H] ((s:ℂ),(t:ℂ))) (𝓝 0) := by
  rcases lt_or_gt_of_ne hst with h|h
  · exact base_dd_limit hp hb hb' hd hs ht h
  · have h1 := base_dd_limit hp hb hb' hd ht hs h
    have h2 : Tendsto Prod.swap (𝓝[IGBlueprint.H ×ˢ IGBlueprint.H] ((s:ℂ),(t:ℂ)))
        (𝓝[IGBlueprint.H ×ˢ IGBlueprint.H] ((t:ℂ),(s:ℂ))) :=
      (continuous_swap.continuousAt.continuousWithinAt).tendsto_nhdsWithin fun q hq => ⟨hq.2,hq.1⟩
    refine (h1.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact dd_lift_symm InteractingSLE.convex_H hb hb' hq

end IGBlueprint.Lib.N5_3Fin
