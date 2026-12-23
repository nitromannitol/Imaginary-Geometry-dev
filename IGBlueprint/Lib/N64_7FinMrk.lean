import IGBlueprint.Lib.N64_7FinBox
import IGBlueprint.Lib.N64_7FinLab
import IGBlueprint.Lib.N67_2FinLog

/-!
# Node 64.7: the mark of the root branch, and the time at which a point is separated (deterministic)

`ye_label`: a real point at a cut is a point of the lifted path or of the lap at its start. `cov_ph`: the projection of the lifted inverse chart.
`mark_near`: two charts of one cut agree near the mark, up to a scale. `mark_dom`: points near a real point outside the box are not separated.
`swl_dead`: at the time `swl` the point is separated.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ComplexConjugate

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N49_2Fin (FineR ix gq bk)
open IGBlueprint.Lib.N49_1Fin (Cu FF ff)
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem hd_dh dh_hd one_sub_ne sub_star_ne sub_star_ne')
open IGBlueprint.Lib.N57_2Fin (wp lc ph wp_ne wc_wp)
open IGBlueprint.Lib.N67_2Fin (prj cover_prj prj_lift)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N36_2Fin (swl)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.RadSew (shiftW)

variable {s : Side} {v ζ : ℂ} {r : Radial}

/-! ### The labels -/

theorem gq_zero (F : FineR s v r) : gq (ix s) r 0 = gate s := by
  have h1 := F.mark 0
  have h2 : cotInt (gq (ix s) r) 0 = 0 := by unfold cotInt; simp
  unfold gq at *
  rw [h2, add_zero] at h1
  rw [h1, F.start]; unfold gate; ring

theorem force_of (F : FineR s v r) : ForceEq r.W (gq (ix s) r) where
  cont := (F.cV _).sub F.cW
  mem := F.gap
  coll := F.free
  eqn t := by
    have h1 := F.mark t
    have h2 : r.W t + gq (ix s) r t = r.V (ix s) t := by unfold gq; ring
    rw [h2, h1, F.start, gq_zero F]; rfl

/-- **The labels at a cut.** -/
theorem ye_label (F : FineR s v r) (hA : AllGen r.W) {t : ℝ≥0} {y : ℝ} (h1 : r.W t + gq (ix s) r t - 2 * π < y)
    (h2 : y < r.W t + gq (ix s) r t) : radialCoverInv r.W t y - r.W 0 ∈ Ye s r := by
  rcases label hA (force_of F) h1 h2 with ⟨u, -, h⟩ | ⟨x, hx, h⟩
  · exact Or.inl ⟨u, by rw [h]; rfl⟩
  · refine Or.inr ⟨x - r.W 0, ?_, by rw [h]; push_cast; ring⟩
    rw [gq_zero F] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-! ### The projection of the lifted path -/

theorem out_eq (x : Sph) : coverOut v x = exchange (coverIn v x) := rfl

theorem cov_ph (hA : AllGen r.W) (h0 : r.W 0 = 2 * v.arg) {t : ℝ≥0} {y : ℂ} (hy : 0 ≤ y.im) :
    coverIn v (wp (ph r.W t y)) = toH v (r.inv t (Complex.exp (Complex.I * (y + r.W t)))) := by
  show diskToHalf v (coverDisk v _) = diskToHalf v (pt _)
  rw [cover_prj v (wp_ne _)]; unfold prj; rw [wc_wp]
  have h1 := (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.1 (y + r.W t) (by simpa using hy)
  have h2 : r.inv t (Complex.exp (Complex.I * (y + r.W t))) = Complex.exp (Complex.I * radialCoverInv r.W t (y + r.W t)) := h1.symm
  rw [h2]
  unfold ph cis
  rw [← Complex.exp_add, h0]
  congr 4; push_cast; ring

theorem cov_lc (hA : AllGen r.W) (h0 : r.W 0 = 2 * v.arg) (t : ℝ≥0) : coverIn v (wp (lc r t)) = toH v (r.tip t) := by
  show diskToHalf v (coverDisk v _) = diskToHalf v (pt _)
  rw [cover_prj v (wp_ne _), prj_lift hA h0]

/-! ### Two charts of one cut near the mark -/

theorem hd_scale {u u' : ℂ} (hu : u ∈ H) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℂ => hd u' (c * dh u p)) (𝓝[≠] 1) (𝓝 1) := by
  have h0 := sub_star_ne hu
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have h1 : ContinuousAt (fun p : ℂ => (c * (u - p * star u) - u' * (1 - p)) / (c * (u - p * star u) - star u' * (1 - p))) 1 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using ⟨hc.ne', h0⟩
  have h2 : (c * (u - 1 * star u) - u' * (1 - 1)) / (c * (u - 1 * star u) - star u' * (1 - 1)) = 1 := by
    rw [sub_self, mul_zero, mul_zero, sub_zero, one_mul]
    exact div_self (mul_ne_zero hc' h0)
  have h3 := h1.tendsto
  rw [h2] at h3
  refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp1 : (1 : ℂ) - p ≠ 0 := sub_ne_zero.2 (Ne.symm hp)
  unfold hd dh
  symm
  rw [← mul_div_mul_right _ _ hp1]
  congr 1
  · rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hp1]
  · rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hp1]

/-- **Two charts, equal up to a scale, near the mark.** -/
theorem mark_near {a b : OneCut} (ha : Cu a) (hb : Cu b) {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 (cis b.V), p ∈ D → ∃ z ∈ H, FF b z = p ∧ FF a (c * z) ∈ D ∧ ‖FF a (c * z) - cis a.V‖ < η := by
  have hT : Tendsto (fun p : ℂ => cis (-b.V) * p) (𝓝 (cis b.V)) (𝓝 1) := by
    have : ContinuousAt (fun p : ℂ => cis (-b.V) * p) (cis b.V) := by fun_prop
    have h := this.tendsto
    rwa [mul_comm, N49_1Fin.cis_mul_neg] at h
  have h1 := Metric.tendsto_nhds.1 (hd_scale (u' := a.v) hb.v_mem hc) η hη
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [hT.eventually h1] with p hp hpD
  have h2 : cis (-b.V) * p ∈ D := by
    refine mem_ball_zero_iff.2 ?_
    rw [norm_mul, N64_8Fin.cis_norm, one_mul]; exact mem_ball_zero_iff.1 hpD
  have h3 : cis (-b.V) * p ≠ 1 := fun e => one_sub_ne h2 (by rw [e, sub_self])
  have h4 := hp h3
  have hz := dh_mem hb.v_mem h2
  refine ⟨_, hz, ?_, ha.FF_mem (N49_2Fin.smul_H hc hz), ?_⟩
  · unfold FF
    rw [hd_dh hb.v_mem (one_sub_ne h2), ← mul_assoc, N49_1Fin.cis_mul_neg, one_mul]
  · have e : FF a (c * dh b.v (cis (-b.V) * p)) - cis a.V = cis a.V * (hd a.v (c * dh b.v (cis (-b.V) * p)) - 1) := by
      unfold FF; ring
    rw [e, norm_mul, N64_8Fin.cis_norm, one_mul, ← dist_eq_norm]; exact h4

/-! ### Points near the mark are not separated -/

theorem mark_dom (hw : Whole r) (hA : AllGen r.W) {a δ : ℝ} {T : ℝ≥0} (hb : ∀ u ≤ T, radialCoverTip r.W u ∈ Bx a δ) {V : ℝ}
    (h1 : a + δ < V) (h2 : V < a + 2 * π - δ) : ∀ᶠ p in 𝓝 (cis V), p ∈ D → p ∈ r.dom T := by
  set m := min (V - (a + δ)) (a + 2 * π - δ - V) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have e0 : cis V * cis (-V) = 1 := N49_1Fin.cis_mul_neg V
  have hc : ContinuousAt (fun p : ℂ => ((V : ℂ) - Complex.I * Complex.log (p * cis (-V))).re) (cis V) := by
    refine Complex.continuous_re.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul (ContinuousAt.clog (by fun_prop) ?_)))
    rw [e0]; exact Complex.one_mem_slitPlane
  have h3 := Metric.continuousAt_iff.1 hc m hm0
  obtain ⟨η, hη, h4⟩ := h3
  filter_upwards [Metric.ball_mem_nhds _ hη, isOpen_ne.mem_nhds (N49_1Fin.cis_ne V)] with p hp hp0 hpD
  have h5 := h4 (mem_ball.1 hp)
  rw [e0, Complex.log_one, mul_zero, sub_zero, Complex.ofReal_re, Real.dist_eq] at h5
  set z : ℂ := V - Complex.I * Complex.log (p * cis (-V)) with hz
  have e1 : Complex.exp (Complex.I * z) = p := by
    have h6 : p * cis (-V) ≠ 0 := mul_ne_zero hp0 (N49_1Fin.cis_ne _)
    rw [hz, mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add, Complex.exp_add, Complex.exp_log h6, mul_comm Complex.I]
    show cis V * (p * cis (-V)) = p
    rw [mul_left_comm, e0, mul_one]
  have hi : 0 < z.im := by
    have h1 := norm_expI z
    rw [e1] at h1
    have h2 := mem_ball_zero_iff.1 hpD
    rw [h1, Real.exp_lt_one_iff] at h2; linarith
  rw [← e1]
  refine far_dom hw hA hb hi fun k hk => ?_
  have h7 := abs_le.1 hk.2
  have h8 := abs_lt.1 h5
  have h9 : (z + 2 * π * k).re = z.re + 2 * π * k := by simp
  rw [h9] at h7
  have hp3 := Real.pi_gt_three
  have m1 : m ≤ V - (a + δ) := min_le_left _ _
  have m2 : m ≤ a + 2 * π - δ - V := min_le_right _ _
  rcases lt_or_ge k 0 with h | h
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith [h7.1, h8.2]
  · have : (0 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith [h7.2, h8.1]

/-! ### The time of the separation -/

theorem alive_of_lt {t : ℝ≥0} (h : t < swl r ζ) : ζ ∈ r.dom t := by
  by_contra hn; exact (csInf_le (OrderBot.bddBelow _) hn).not_gt h

/-- At the time `swl` the point is separated. -/
theorem swl_dead (hw : Whole r) (h : ∃ t, ζ ∉ r.dom t) : ζ ∉ r.dom (swl r ζ) := by
  intro hz
  set σ := swl r ζ with hσ
  have hO := N67_2Fin.dom_open hw σ
  have hpc : IsPathConnected (r.dom σ) := (hO.isConnected_iff_isPathConnected).1 ⟨⟨_, hz⟩, N67_2Fin.dom_pre hw σ⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (N64_8Fin.zero_dom hw σ) _ hz
  have hK : IsClosed (range γ) := (isCompact_range γ.continuous).isClosed
  have hKs : range γ ⊆ r.dom σ := by rintro _ ⟨x, rfl⟩; exact hγ x
  have h1 : r.tip σ ∉ range γ := fun h => (N67_2Fin.dom_sub hw σ (hKs h)).2 ⟨σ, ⟨bot_le, le_rfl⟩, rfl⟩
  have h2 := hw.tip_cont.continuousAt.eventually (hK.isOpen_compl.mem_nhds h1)
  obtain ⟨l, hl, h3⟩ := (mem_nhdsGE_iff_exists_Icc_subset (a := σ)).1 (mem_nhdsWithin_of_mem_nhds h2)
  obtain ⟨t, ht, htl⟩ := exists_lt_of_csInf_lt h (show sInf {t | ζ ∉ r.dom t} < l from hl)
  have h6 : ∀ x ∈ range γ, ∀ u ≤ l, r.tip u ≠ x := fun x hx u hu e => by
    rcases le_or_gt u σ with h4 | h4
    · exact (N67_2Fin.dom_sub hw σ (hKs hx)).2 ⟨u, ⟨bot_le, h4⟩, e⟩
    · exact h3 ⟨h4.le, hu⟩ (show r.tip u ∈ range γ by rw [e]; exact hx)
  refine N49_1Fin.dead_mono (W := r.W) htl.le ht ?_
  show ζ ∈ r.dom l
  rw [N64_8Fin.dom_comp hw]
  have h5 : range γ ⊆ D \ r.trace l := by
    refine fun x hx => ⟨(N67_2Fin.dom_sub hw σ (hKs hx)).1, ?_⟩
    rintro ⟨u, hu, e⟩
    exact h6 x hx u hu.2 e
  exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ h5 ⟨1, γ.target⟩

end IGBlueprint.Lib.N64_7Fin
