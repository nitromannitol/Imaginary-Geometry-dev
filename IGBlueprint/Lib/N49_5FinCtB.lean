import IGBlueprint.Lib.N49_5FinCtA

/-!
# Node 49.5, `CutStep`: the measurable event and the cut

`Evw.cv`: the measurable event gives a cut in the window. `ev_of`: a cut in the open window gives the measurable event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N23_1 (radialCoverTip_exp)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N28_1Fin (liftZ liftZ_eq)

variable {r : Radial} {δ η : ℝ}

/-- The size of a lifted point is the size of the tip. -/
theorem exp_lc (hA : AllGen r.W) (t : ℝ≥0) : Real.exp (-(lc r t).im) = ‖r.tip t‖ := by
  show _ = ‖radialTip r.W t‖
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), N23_1Fin.norm_exp_I_mul]
  unfold lc; simp

theorem lz_lc (hA : AllGen r.W) (t : ℝ≥0) : liftZ t r.W = lc r t := liftZ_eq hA t

theorem sz_lc (hA : AllGen r.W) (t : ℝ≥0) : sz t r = Real.exp (-(lc r t).im) := by unfold sz; rw [lz_lc hA]

theorem expc (hA : AllGen r.W) : Continuous fun t => Real.exp (-(lc r t).im) :=
  Real.continuous_exp.comp (Complex.continuous_im.comp (lc_cont hA)).neg

theorem exp_lim (h : Whole r) (hA : AllGen r.W) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℝ≥0, ∀ t, N ≤ t → Real.exp (-(lc r t).im) < ε := by
  have h1 := (h.lim.norm).eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < ε by rwa [norm_zero]))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  exact ⟨N, fun t ht => by rw [exp_lc hA]; exact hN t ht⟩

/-- **The measurable event gives a cut.** -/
theorem Evw.cv (h : Whole r) (hA : AllGen r.W) (hδ : 0 < δ) (hr : r ∈ Evw δ η) : Cv δ η r := by
  choose a b hab hb m h1 h2 h3 using hr
  simp only [lz_lc hA, sz_lc hA] at h1 h2 h3
  obtain ⟨N, hN⟩ := exp_lim h hA hδ
  have ha : ∀ k, qt (a k) ∈ Icc 0 N := fun k => ⟨bot_le, le_of_lt (not_le.1 fun h4 => absurd (h3 k) (not_le.2 (hN _ h4)))⟩
  obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq ha
  have ht' : Tendsto (fun k => qt (b (φ k))) atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe] at ht ⊢
    have h5 : Tendsto (fun k => (qt (a (φ k)) : ℝ) + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (t + 0)) :=
      ht.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    rw [add_zero] at h5
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht h5 (fun k => (hab _).le) fun k => hb _
  have hc := expc hA
  have hl := lc_cont hA
  have h2' : ∀ k u, qt (a k) ≤ u → Real.exp (-(lc r u).im) ≤ η := fun k u hu =>
    qt_ge (p := fun u => Real.exp (-(lc r u).im) ≤ η) (isClosed_le hc continuous_const) (h2 k) u hu
  have h1' : ∀ k s u, s ≤ qt (a k) → qt (b k) ≤ u → 1 / ((m k : ℝ) + 1) ≤ ‖lc r s - lc r u‖ := fun k s u hs hu =>
    qt_le (p := fun s => 1 / ((m k : ℝ) + 1) ≤ ‖lc r s - lc r u‖) (isClosed_le continuous_const (by fun_prop))
      (fun q hq => qt_ge (p := fun u => 1 / ((m k : ℝ) + 1) ≤ ‖lc r (qt q) - lc r u‖) (isClosed_le continuous_const (by fun_prop))
        (fun q' hq' => h1 k q q' hq hq') u hu) s hs
  refine ⟨t, fun s hs u hu e => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨k, h4, h5⟩ := ((ht.eventually (lt_mem_nhds hs)).and (ht'.eventually (gt_mem_nhds hu))).exists
    have h6 := h1' _ s u h4.le h5.le
    rw [e, sub_self, norm_zero] at h6
    have : (0:ℝ) < 1 / ((m (φ k) : ℝ) + 1) := by positivity
    linarith
  · rcases hu.eq_or_lt with rfl | hlt
    · exact le_of_tendsto (hc.continuousAt.tendsto.comp ht) (Eventually.of_forall fun k => h2' _ _ le_rfl)
    · obtain ⟨k, h4⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
      exact h2' _ u h4.le
  · exact ge_of_tendsto (hc.continuousAt.tendsto.comp ht) (Eventually.of_forall fun k => h3 _)

/-- The past and the future of a cut have a positive distance. -/
theorem gap_pos (h : Whole r) (hA : AllGen r.W) {a b t : ℝ≥0} (ha : a < t) (hb : t < b) (hd : ∀ s < t, ∀ u, t < u → lc r s ≠ lc r u) :
    ∃ m : ℕ, ∀ s u, s ≤ a → b ≤ u → 1 / ((m : ℝ) + 1) ≤ ‖lc r s - lc r u‖ := by
  have hl := lc_cont hA
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ≥0) a) hl.continuousOn
  obtain ⟨N, hN⟩ := exp_lim h hA (Real.exp_pos (-(M + 1)))
  have hfar : ∀ s u, s ≤ a → N ≤ u → 1 ≤ ‖lc r s - lc r u‖ := fun s u hs hu => by
    have h1 := Real.exp_lt_exp.1 (hN u hu)
    have h2 := (Complex.abs_im_le_norm (lc r s)).trans (hM s ⟨bot_le, hs⟩)
    have h3 := Complex.abs_im_le_norm (lc r s - lc r u)
    rw [Complex.sub_im] at h3
    have h4 := (abs_le.1 h2).2
    have h5 := (abs_le.1 h3).1
    linarith
  have hK : IsCompact (Icc (0:ℝ≥0) a ×ˢ Icc b (max b N)) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0:ℝ≥0) a ×ˢ Icc b (max b N)).Nonempty := ⟨(0, b), ⟨le_rfl, bot_le⟩, le_rfl, le_max_left _ _⟩
  obtain ⟨p, ⟨hp1, hp2⟩, hmin⟩ := hK.exists_isMinOn hne (f := fun p : ℝ≥0 × ℝ≥0 => ‖lc r p.1 - lc r p.2‖) (by fun_prop)
  have hpos : 0 < ‖lc r p.1 - lc r p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 (hd _ (hp1.2.trans_lt ha) _ (hb.trans_le hp2.1)))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hpos one_pos)
  refine ⟨m, fun s u hs hu => ?_⟩
  rcases le_or_gt u (max b N) with h1 | h1
  · exact (hm.le.trans (min_le_left _ _)).trans (hmin (show (s, u) ∈ _ from ⟨⟨bot_le, hs⟩, hu, h1⟩))
  · exact (hm.le.trans (min_le_right _ _)).trans (hfar s u hs ((le_max_right _ _).trans h1.le))

/-- **A cut in the open window gives the measurable event.** -/
theorem ev_of (h : Whole r) (hA : AllGen r.W) {t : ℝ≥0} (ht : 0 < t) (hd : ∀ s < t, ∀ u, t < u → lc r s ≠ lc r u)
    (hη : ∀ u, t ≤ u → Real.exp (-(lc r u).im) < η) (hδ : δ < Real.exp (-(lc r t).im)) : r ∈ Evw δ η := by
  intro k
  have hc := expc hA
  have h1 : ∀ᶠ s in 𝓝 t, δ < Real.exp (-(lc r s).im) ∧ Real.exp (-(lc r s).im) < η :=
    (hc.continuousAt.eventually (lt_mem_nhds hδ)).and (hc.continuousAt.eventually (gt_mem_nhds (hη t le_rfl)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have hk : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
  set κ : ℝ := min ε (1 / ((k:ℝ) + 1)) / 2 with hκ
  have hκ0 : 0 < κ := half_pos (lt_min hε hk)
  have hκ1 : κ < ε := (half_lt_self (lt_min hε hk)).trans_le (min_le_left _ _)
  have hκ2 : κ + κ ≤ 1 / ((k:ℝ) + 1) := by rw [hκ, add_halves]; exact min_le_right _ _
  let κ' : ℝ≥0 := ⟨κ, hκ0.le⟩
  have hκ' : 0 < κ' := hκ0
  obtain ⟨a, ha1, ha2⟩ := qt_between (tsub_lt_self ht hκ')
  obtain ⟨b, hb1, hb2⟩ := qt_between (lt_add_of_pos_right t hκ')
  have ha1' : (t:ℝ) - κ < qt a := by
    have h2 : t < qt a + κ' := lt_add_of_tsub_lt_right ha1
    have h3 : (t:ℝ) < qt a + κ := h2
    linarith
  have hb2' : (qt b : ℝ) < t + κ := hb2
  obtain ⟨m, hm⟩ := gap_pos h hA ha2 hb1 hd
  have hnear : ∀ u, qt a ≤ u → u ≤ t → δ < Real.exp (-(lc r u).im) ∧ Real.exp (-(lc r u).im) < η := fun u h2 h3 => hball (by
    rw [NNReal.dist_eq, abs_lt]
    have h2' : (qt a : ℝ) ≤ u := h2
    have h3' : (u : ℝ) ≤ t := h3
    constructor <;> linarith)
  refine ⟨a, b, ha2.trans hb1, by linarith, m, ?_, fun u hu => ?_, ?_⟩
  · intro s u hs hu
    rw [lz_lc hA, lz_lc hA]; exact hm _ _ hs hu
  · rw [sz_lc hA]
    rcases le_total (qt u) t with h2 | h2
    · exact (hnear _ hu h2).2.le
    · exact (hη _ h2).le
  · rw [sz_lc hA]; exact (hnear _ le_rfl ha2.le).1.le

end IGBlueprint.Lib.N49_5Fin
