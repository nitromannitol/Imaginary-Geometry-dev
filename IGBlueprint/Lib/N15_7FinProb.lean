import IGBlueprint.Lib.N15_7FinArc
import IGBlueprint.Lib.N3_2Closed

/-!
# Node 15.7: contacts of a chord with adjacent weights with the positive axis

* `near_ae`, `far_ae`: a right weight below `κ/2 - 2` gives contacts in `(0,1)` and in `(1,∞)`.
* `miss_one`: the point `1` is missed.
* **`avoid_pos`**: a compact interval of positive reals is missed with positive probability. The chord
  lands beyond the interval, inside the complement of the interval (node 5.4), and does not come back.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N15_7Fin

open IGBlueprint IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k l r : ℝ}

theorem ready_adj (hl : -2 < l) (hr : -2 < r) : (Word.adjacent l r).ready :=
  N5_2.ready_of_legal (N7_1.legal_adj hl hr)

/-- Contacts close to `0`. -/
theorem early_ae (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (s : Side)
    (hs : s.select l r < avoid k) :
    ∀ᵐ c ∂adjLaw k l r, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x ∈ s.ray, |x| < 1 ∧ c.run t = realPt x := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have h := N6_2Germ.n6_2_full k (Word.adjacent l r) s ho (ready_adj hl hr) (by
    rw [cum_adjacent_side _ _ _ le_rfl]; exact hs)
  filter_upwards [h, good_adjacent ho hl hr] with c hc hg
  have hcont : ContinuousAt c.run 0 := (N17_2Window.continuous_run c).continuousAt
  have hnb : pt '' Metric.ball (0 : ℂ) 1 ∈ 𝓝 (c.run 0) := by
    rw [show c.run 0 = pt 0 from hg.2.1]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hcont hnb)
  obtain ⟨t, ht, x, hx, e⟩ := hc ε hε
  obtain ⟨z, hz, hze⟩ := hb (show t ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_right _ _))
  refine ⟨t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, x, hx, ?_, e.symm⟩
  have hzx : z = (x : ℂ) := OnePoint.coe_injective (hze.trans e.symm)
  rw [hzx, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
  exact hz

theorem near_ae (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : r < avoid k) :
    ∀ᵐ c ∂adjLaw k l r, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) 1, c.run t = realPt x := by
  filter_upwards [early_ae hk hl hr .right h] with c ⟨t, ht, x, hx, hx1, e⟩
  have hx0 : 0 < (1 : ℝ) * x := hx
  rw [one_mul] at hx0
  exact ⟨t, ht, x, ⟨hx0, by rwa [abs_of_pos hx0] at hx1⟩, e⟩

/-- Contacts close to `∞`, by reversal. -/
theorem far_ae (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : r < avoid k) :
    ∀ᵐ c ∂adjLaw k l r, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, 1 < x ∧ c.run t = realPt x := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hrev := (Closed.n3_2 k l r hk hl hr).1
  have hN : MeasurableSet {c : Curve | Disjoint c.realTrace (Ioi 1)} :=
    N5_1.measurableSet_disjoint isOpen_Ioi
  have hme : Measurable fun c : Curve => c.map exchange :=
    N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hmr : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have h1 : ∀ᵐ d ∂inChart exchange (adjLaw k r l), ¬Disjoint d.realTrace (Ioi 1) := by
    refine (ae_map_iff hme.aemeasurable hN.compl).2 ?_
    filter_upwards [early_ae hk hr hl .left h] with c ⟨t, ht, x, hx, hx1, e⟩
    have hx0 : 0 < (-1 : ℝ) * x := hx
    have hxn : x < 0 := by linarith
    rw [abs_of_neg hxn] at hx1
    refine not_disjoint_iff.2 ⟨-x⁻¹, ?_, ?_⟩
    · show realPt (-x⁻¹) ∈ (c.map exchange).trace
      rw [N6_3Fin.map_trace_of N17_2Rev.continuous_exchange]
      refine ⟨c.run t, N9_8.run_mem_trace c t, ?_⟩
      rw [e]
      show exchange (pt (x : ℂ)) = pt ((-x⁻¹ : ℝ) : ℂ)
      rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 hxn.ne)]
      push_cast
      rfl
    · show 1 < -x⁻¹
      rw [← inv_neg]
      exact (one_lt_inv₀ (by linarith)).2 hx1
  rw [← hrev] at h1
  filter_upwards [ae_of_ae_map hmr.aemeasurable h1, good_adjacent ho hl hr] with c hc hg
  obtain ⟨x, hx, hx1⟩ := not_disjoint_iff.1 hc
  have hx' : realPt x ∈ c.trace := by rw [← N14_1.trace_rev_eq]; exact hx
  obtain ⟨t, ht, e⟩ := hx'
  have hx1' : 1 < x := hx1
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h0 => ?_⟩, x, hx1', e⟩
  · rw [← h0, show c.run 0 = pt 0 from hg.2.1] at e
    have : (0 : ℂ) = x := OnePoint.coe_injective e
    have := Complex.ofReal_eq_zero.1 this.symm
    linarith
  · rw [h0, show c.run 1 = pole from hg.2.2.1] at e
    exact OnePoint.coe_ne_infty _ e.symm

/-- A negative point is missed. -/
theorem miss_neg (hk : flowing k) (hl : -2 < l) (hr : -2 < r) {x : ℝ} (hx : x < 0) :
    ∀ᵐ c ∂adjLaw k l r, realPt x ∉ c.trace := by
  let w : Word := ⟨[(0,l),(x,0)],[(0,r)]⟩
  have hw : w.ordered := by
    rw [N7_1K.ordered_iff]
    simp [w,hx.le]
  have he (s : Side) (ρ : ℝ) (hρ : 0 ≤ ρ) :
      w.cum s ρ = (Word.adjacent l r).cum s ρ := by
    rw [cum_adjacent_side _ _ _ hρ]
    cases s
    · change (∑ i : Fin 2, if |([(0,l),(x,0)].get i).1| ≤ ρ then ([(0,l),(x,0)].get i).2 else 0) = l
      simp [Fin.sum_univ_two,hρ]
    · change (∑ i : Fin 1, if |([((0:ℝ),r)].get i).1| ≤ ρ then ([((0:ℝ),r)].get i).2 else 0) = r
      simp [hρ]
  let j : Fin w.left.length := ⟨1,by change 1 < 2;decide⟩
  have hj : w.xL j = x := rfl
  have hcum {ρ : ℝ} (hρ : 0 ≤ ρ) : w.cum .left ρ = l := by
    rw [he _ _ hρ,cum_adjacent_side _ _ _ hρ];rfl
  have h := N15_2.novisit_left hk.1 hw j (by rwa [hj])
    (fun ρ hρ _ => by rw [hcum hρ];exact hl)
    (by rw [hcum (abs_nonneg _)];unfold crit;linarith [hk.2])
  rw [N14_1.chordal_eq_of_cum hk.1 hw (ordered_adj _ _) he,hj] at h
  filter_upwards [h,good_adjacent ⟨hk.1,hk.2.le⟩ hl hr] with c h' hc
  exact h' hc.2.2.1

/-- The point `1` is missed. -/
theorem miss_one (hk : flowing k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, realPt 1 ∉ c.trace := by
  have hm : Measurable fun c : Curve => c.map mirror := N61_1.measurable_cmap continuous_mirror
  have hM : MeasurableSet {c : Curve | realPt 1 ∉ c.trace} := by
    convert N6_3Fin.measurableSet_miss (isClosed_singleton (x := realPt 1)) using 1
    ext c
    exact (disjoint_singleton_right).symm
  rw [← adj_mirror k l r hk.1, inChart]
  refine (ae_map_iff hm.aemeasurable hM).2 ?_
  filter_upwards [miss_neg hk hr hl (show (-1 : ℝ) < 0 by norm_num)] with c hc h
  refine hc ?_
  rw [N6_3Fin.map_trace_of continuous_mirror] at h
  obtain ⟨z, hz, e⟩ := h
  have : z = realPt (-1) := by
    rw [← N1_1.mirror_mirror z, e, N5_4.mirror_realPt]
  exact this ▸ hz

/-- **A compact interval of positive reals is missed with positive probability.** -/
theorem avoid_pos (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : r < avoid k) {u v : ℝ}
    (hu : 0 < u) (huv : u < v) :
    0 < adjLaw k l r {y | ∀ x ∈ Icc u v, realPt x ∉ y.trace} := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hv : 0 < v := hu.trans huv
  set T : Set Sph := (realPt '' Icc u v)ᶜ with hT
  have hTo : IsOpen T := (isCompact_Icc.image N6_6.isEmbedding_realPt.continuous).isClosed.isOpen_compl
  obtain ⟨a, ha, ha0, ha1, -⟩ := N15_4Fin.exists_thin_cut (ζ := v + 1) (ε := 1) (by linarith) one_pos
  have hrealT : ∀ x : ℝ, x ∉ Icc u v → realPt x ∈ T := fun x hx => by
    rintro ⟨x', hx', e⟩
    exact hx (N4_5D.realPt_inj e ▸ hx')
  have haT : a.trace ⊆ T := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with h0 | h0
    · rcases ht.2.lt_or_eq with h1 | h1
      · rintro ⟨x, -, e⟩
        exact N15_6P.realPt_not_half x (e ▸ ha.2.1 ⟨t, ⟨h0, h1⟩, rfl⟩)
      · rw [h1, show a.run 1 = realPt (v + 1) from ha1]
        exact hrealT _ fun hh => by linarith [hh.2]
    · rw [← h0, show a.run 0 = pt 0 from ha0, ← show realPt 0 = pt 0 by simp [realPt]]
      exact hrealT _ fun hh => by linarith [hh.1]
  have hread : OpenReading (Word.adjacent l r) .right (Ioo v (v + 2)) r := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x hx => ?_, fun x _ => ?_⟩
    · show 0 < (1 : ℝ) * x
      linarith [hx.1]
    · exact cum_adjacent_side l r .right (abs_nonneg x)
  obtain ⟨B, -, hB, hpos⟩ := N5_4Fin.n5_4 k _ hk (ready_adj hl hr) .right _ r hread
    (disjoint_left.2 fun x hx hm => by
      have := N15_5Fin.adjacent_marks l r hm
      rw [mem_singleton_iff] at this
      linarith [hx.1]) ⟨by unfold crit; linarith [hk.2], h⟩ a ha ha0
    ⟨v + 1, ⟨by linarith, by linarith⟩, ha1.symm⟩ T T hTo haT (hTo.mem_nhds (by
      rw [← show realPt 0 = pt 0 by simp [realPt]]
      exact hrealT _ fun hh => by linarith [hh.1]))
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [good_adjacent ho hl hr] with y hy hyB
  obtain ⟨t, ht, ⟨w, hw, hwe⟩, hin, -⟩ := hB hyB
  rintro x hx ⟨m, hm, e⟩
  rcases le_or_gt m t with hmt | hmt
  · exact hin ⟨m, ⟨hm.1, hmt⟩, rfl⟩ (e ▸ mem_image_of_mem _ hx)
  · have hx0 : 0 < x := hu.trans_le hx.1
    have hw0 : 0 < w := hv.trans hw.1
    have hsh : ∀ z : ℝ, 0 < z → realPt z ∈ N5_3Fin.shore .right := fun z hz =>
      subset_closure ⟨z, by show 0 < (1 : ℝ) * z; linarith, rfl⟩
    have c1 : t ∈ N5_3Fin.contacts .right y := ⟨⟨ht.1.le, ht.2⟩, by
      rw [mem_preimage, ← hwe]; exact hsh w hw0⟩
    have c2 : m ∈ N5_3Fin.contacts .right y := ⟨hm, by
      rw [mem_preimage, e]; exact hsh x hx0⟩
    have hlt := N5_3Fin.contact_order (σ := .right) (c := y) hy c1 c2 hmt
    simp only [Function.comp_apply, e, ← hwe] at hlt
    have := (N15_5Fin.height_lt_iff hw0.le hx0.le).1 hlt
    linarith [hw.1, hx.2]

end IGBlueprint.Lib.N15_7Fin
