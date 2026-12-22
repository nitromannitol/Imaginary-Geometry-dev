import IGBlueprint.Lib.N27_6FinSct
import IGBlueprint.Lib.N27_6FinPoc
import IGBlueprint.WallArrivalData

/-!
# Node 27.6: step 1, the terminal index and the incident sectors
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {W : WallCollar} {U : Window} {γ : Ray} {s x : ℝ} {p : Seed} {j : ℤ} {m : ℂ → ℝ}

theorem atPoint_zero (t : ℝ) : Ray.atPoint U 0 γ t = posAt U γ t := by
  show (Ray.atClock (around U 0) γ t).η t + 0 = _
  rw [N25_6Fin.around_zero, add_zero]; rfl

theorem range_zero (h : Fine U γ) {w : ℂ} (hw : w ∈ Ray.rangeAt U 0 γ) : w = 0 ∨ ∃ t ∈ Alive U γ, w = posAt U γ t := by
  have hw' := h.walks
  obtain ⟨i, hi⟩ := mem_iUnion.1 hw
  have h1 : (Ray.geometry U 0 γ i).finiteTrace = (· + (0 : ℂ)) '' (γ i).trace (Ray.endTime U γ i) := by
    have := N25_1Fin.finiteTrace_prefix (hw'.frozen i) (hw'.continuous_η i) (hw'.geo i).1 0
    unfold Ray.geometry
    rw [N25_6Fin.around_zero]
    exact this
  rw [h1] at hi
  obtain ⟨y, hy, rfl⟩ := hi
  rcases hy with rfl | ⟨t, ht, rfl⟩
  · exact Or.inl (add_zero _)
  · refine Or.inr ⟨t, ⟨i, ht⟩, ?_⟩
    show (γ i).η t + 0 = _
    rw [add_zero, (hw'.read ht).2]

/-- After the cut each time is fresh. -/
theorem Cut.fresh (C : Cut W U γ s x) (h : Fine U γ) (hW : bankChart (points U) W.r W.f)
    (hbc : ContinuousOn W.branch (halfDisk W.r)) (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) {s₂ : ℝ}
    (hs : s₂ ∈ Alive U γ) (hss : s ≤ s₂) : Ray.fresh U 0 γ s₂ := by
  have hw := h.walks
  have hfree := fun {t u : ℝ} (ht : t ∈ Alive U γ) (hst : s < t) (hut : u < t) => C.free h hW hbc hba ht hst hut
  unfold Ray.fresh
  have e : around U 0 = U := N25_6Fin.around_zero U
  refine ⟨by rw [e]; exact hs, ?_, ?_⟩
  · rintro t ⟨ht1, ht2⟩ u ⟨hu1, hu2⟩ he
    rw [e] at ht2 hu2
    rw [atPoint_zero, atPoint_zero] at he
    rcases lt_trichotomy t u with h1 | h1 | h1
    · exact (hfree hu2 ((hss.trans ht1).trans_lt h1) h1 he).elim
    · exact h1
    · exact (hfree ht2 ((hss.trans hu1).trans_lt h1) h1 he.symm).elim
  · rintro t ⟨ht1, ht2⟩ hst hmem
    rw [e] at ht2
    have h4 : s₂ ≤ Ray.endTime U γ (N30_2Cpl.clockLevel U γ s₂) := N30_1SelectedCut.selected_level_live hs
    have h1 := N30_2Cpl.front_finiteTrace (U := U) (z := 0) (g := γ) (s := s₂) (hw.continuous_η _) (hw.geo _).1
    rw [h1, atPoint_zero, e] at hmem
    obtain ⟨y, hy, he⟩ := hmem
    have he : y + 0 = posAt U γ t := he
    rw [add_zero] at he
    rcases hy with rfl | ⟨u, hu, rfl⟩
    · exact h.ne_zero ht2 he.symm
    · rw [← (hw.read (le_trans hu h4)).2] at he
      exact hfree ht2 (hss.trans_lt hst) (lt_of_le_of_lt hu hst) he

/-- **The sector on each side of the landing ray.** -/
theorem Cut.sector (C : Cut W U γ s x) (h : Fine U γ) (h0 : (0 : ℂ) ∈ points U) (hW : bankChart (points U) W.r W.f)
    (hbc : ContinuousOn W.branch (halfDisk W.r)) (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) (e : Side) (j : ℤ) :
    ∃ S α, W.sector U p γ j x e S α := by
  have hw := h.walks
  obtain ⟨n, hn⟩ := hw.level C.mem
  have hK := (hull_trace (hw.geo n) hn.le).comp
  have hKe := trace_past_eq h hn.le
  have hKU : (γ n).trace s ⊆ points U := by
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact h0
    · exact hw.inside n u ((mem_Iic.1 hu).trans hn.le)
  obtain ⟨ε₀, hε₀, q₀, -, hnext⟩ := exists_next hW hK hKU C.hx
  have hnext' : ∀ z ∈ H ∩ ball (x : ℂ) ε₀, z ∈ halfDisk W.r ∧ W.f z ∉ (γ n).trace s := fun z hz =>
    ⟨(hnext z hz).1, (connectedComponentIn_subset _ _ (hnext z hz).2).2⟩
  obtain ⟨q, d, τ, hd, hdr, hqc, hqi, hqw, hτa, hτm, hτs, hqp⟩ := C.arc' h hW hbc hba e
  set σ := e.sign with hσ
  have hss : σ * σ = 1 := sgn_sq e
  have hsa : |σ| = 1 := sgn_abs e
  have hmul : ∀ t : ℝ, σ * (σ * t) = t := fun t => by rw [← mul_assoc, hss, one_mul]
  have habs : ∀ t : ℝ, |σ * t| = |t| := fun t => by rw [abs_mul, hsa, one_mul]
  have hβ : ∀ t ∈ Alive U γ, s ≤ t → W.inv (posAt U γ t) ∈ halfDisk W.r ∧ W.f (W.inv (posAt U γ t)) = posAt U γ t :=
    fun t ht hst => winv_mem (C.inn t ht hst)
  have hqH : ∀ u ∈ Icc (-d) d, 0 < σ * u → q u ∈ H := fun u hu hu0 => by
    obtain ⟨h1, h2⟩ := hqp u hu hu0
    rw [h2]; exact (hβ _ (hτm h1).1 (hτm h1).2).1.1
  obtain ⟨r, φ, g, hr, hφc, hφi, hφd, hg, hg0, hgm, hφ, hgd, hnear, hφH, hoff⟩ := corner_off e hd hqc hqi hqw hqH hε₀
  have h0m : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hsg : ∀ t ∈ Icc (-r) r, 0 < σ * t → 0 < σ * g t := fun t ht h => by
    cases e
    · simp only [Side.sign] at hσ
      rw [hσ] at h ⊢
      have := hgm ht h0m (by linarith); rw [hg0] at this; linarith
    · simp only [Side.sign] at hσ
      rw [hσ] at h ⊢
      have := hgm h0m ht (by linarith); rw [hg0] at this; linarith
  have hsg' : ∀ t ∈ Icc (-r) r, σ * t < 0 → σ * g t < 0 := fun t ht h => by
    cases e
    · simp only [Side.sign] at hσ
      rw [hσ] at h ⊢
      have := hgm h0m ht (by linarith); rw [hg0] at this; linarith
    · simp only [Side.sign] at hσ
      rw [hσ] at h ⊢
      have := hgm ht h0m (by linarith); rw [hg0] at this; linarith
  have hlt : ∀ a ∈ Icc (-r) r, ∀ b ∈ Icc (-r) r, σ * a < σ * b → σ * g a < σ * g b := fun a ha b hb h => by
    cases e
    · simp only [Side.sign] at hσ
      rw [hσ] at h ⊢
      have := hgm hb ha (by linarith); linarith
    · simp only [Side.sign] at hσ
      rw [hσ] at h ⊢
      have := hgm ha hb (by linarith); linarith
  -- the chart of radius three
  set c : ℝ := r / 3 with hc
  have hc0 : 0 < c := by positivity
  let f : ℂ → ℂ := fun z => φ ((c : ℂ) * z)
  have hf : ∀ t : ℝ, f t = φ ((c * t : ℝ) : ℂ) := fun t => by show φ _ = _; rw [Complex.ofReal_mul]
  have hmh : MapsTo (fun z : ℂ => (c : ℂ) * z) (halfDisk 3) (halfDisk r) := fun z hz => by
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · have h1 : 0 < z.im := hz.1
      show 0 < ((c : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      positivity
    · have h1 := mem_ball_zero_iff.1 hz.2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      calc c * ‖z‖ < c * 3 := by gcongr
        _ = r := by rw [hc]; ring
  have hmc : MapsTo (fun z : ℂ => (c : ℂ) * z) (closure (halfDisk 3)) (closure (halfDisk r)) := fun z hz =>
    map_mem_closure (by fun_prop) hz hmh
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hfc : ContinuousOn f (closure (halfDisk 3)) := hφc.comp (by fun_prop) hmc
  have hfi : InjOn f (closure (halfDisk 3)) := fun z hz w hw he => mul_left_cancel₀ hcC (hφi (hmc hz) (hmc hw) he)
  have hfd : DifferentiableOn ℂ f (halfDisk 3) := hφd.comp (by fun_prop) hmh
  have hct : ∀ y : ℝ, |y| < 3 → c * y ∈ Icc (-r) r := fun y hy => by
    have h1 := abs_lt.1 hy
    have h2 : r = c * 3 := by rw [hc]; ring
    rw [h2]; constructor <;> nlinarith
  have hq0 : q 0 = (x : ℂ) := by have := hqw 0 ⟨by linarith, hd.le⟩ (by simp); simpa using this
  have hf0 : f 0 = x := by
    have := hf 0; rw [Complex.ofReal_zero, mul_zero] at this
    rw [this, hφ, hg0, hq0]
  have hσc : ∀ y, σ * (c * y) = c * (σ * y) := fun y => by ring
  have hopp : e.opp.sign = -σ := by rw [hσ]; cases e <;> simp [Side.opp, Side.sign]
  have hopp' : ∀ y ∈ e.opp.ray, |y| < 3 → σ * g (c * y) < 0 ∧ f y = ((x + g (c * y) : ℝ) : ℂ) := fun y hy h3 => by
    have h1 : 0 < e.opp.sign * y := hy
    rw [hopp] at h1
    have h2 : σ * g (c * y) < 0 := hsg' _ (hct y h3) (by rw [hσc]; nlinarith)
    exact ⟨h2, by rw [hf, hφ, hqw _ (hgd _ (hct y h3)) h2.le]⟩
  have hray : ∀ y ∈ e.ray, |y| < 3 → 0 < σ * g (c * y) := fun y hy h3 =>
    hsg _ (hct y h3) (by rw [hσc]; exact mul_pos hc0 hy)
  -- the turning
  have hne : ((1 / 2 : ℝ) * Complex.I) ∈ halfDisk 3 := by
    refine ⟨by show 0 < (_ : ℂ).im; simp, ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I]; norm_num
  have hcv : Convex ℝ (halfDisk 3) := N27_1Fin.convex_H.inter (convex_ball _ _)
  obtain ⟨L₀, hL₀⟩ := N27_2.lift_convex (isOpen_halfDisk 3) hcv hne hfc hfi hfd
  set J : Set ℝ := {y | y ∈ e.opp.ray ∧ |y| < 3} with hJ
  have hJe : J = e.select (Ioo 0 3) (Ioo (-3) 0) := by
    ext y
    show 0 < e.opp.sign * y ∧ |y| < 3 ↔ _
    rw [abs_lt]
    cases e
    · simp only [Side.opp, Side.sign, Side.select, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, h2⟩
    · simp only [Side.opp, Side.sign, Side.select, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, by linarith⟩
  have hJp : IsPreconnected J := by rw [hJe]; cases e; exacts [isPreconnected_Ioo, isPreconnected_Ioo]
  have hJn : J.Nonempty := by
    rw [hJe]; cases e; exacts [nonempty_Ioo.2 (by norm_num), nonempty_Ioo.2 (by norm_num)]
  obtain ⟨L, hL, hLJ⟩ := norm_lift hL₀ (mem_clHalf (by simp) (by simp)) hJp hJn (fun y hy => by
    refine ⟨fun h1 => ?_, mem_clHalf (by simp) (by rw [Complex.norm_real]; exact hy.2)⟩
    have h2 : 0 < e.opp.sign * y := hy.1
    rw [h1, mul_zero] at h2; exact lt_irrefl _ h2) fun y hy => by
      obtain ⟨h1, h2⟩ := hopp' y hy.1 hy.2
      have h3 : 0 < e.opp.sign * y := hy.1
      rw [hopp] at h3
      refine ⟨g (c * y) / y, ?_, by rw [h2, hf0]; push_cast; ring⟩
      have h4 : g (c * y) / y = (σ * g (c * y)) / (σ * y) := by
        rw [mul_div_mul_left _ _ (left_ne_zero_of_mul_eq_one hss)]
      rw [h4]; exact div_pos_of_neg_of_neg h1 (by linarith)
  obtain ⟨α, hα, hαt⟩ := diag_lift (isOpen_halfDisk 3) hfd (hfi.mono subset_closure) (N27_4Fin.PairLift.mono' hL subset_closure)
  have hrm : σ * r ∈ Icc (-r) r := abs_le.1 (by rw [habs, abs_of_pos hr])
  have hu₂ := hqp _ (hgd _ hrm) (hsg _ hrm (by rw [hmul]; exact hr))
  set u₂ := σ * g (σ * r) / d with hu₂e
  have hs₂ := hτm hu₂.1
  refine ⟨⟨3, f, L⟩, α, by norm_num, ⟨hα, hαt⟩, hL, hfi, hfc, hf0, hfd, fun z hz => ?_, ?_, fun y hy h3 => ?_, τ u₂, ?_, ?_, ?_, ?_⟩
  · exact (hnext' _ ⟨hφH (hmh hz), hnear _ (subset_closure (hmh hz))⟩).1
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hin
    obtain ⟨h1, h2⟩ := hnext' _ ⟨hφH (hmh hz), hnear _ (subset_closure (hmh hz))⟩
    have h3 : W.f (f z) ∉ insert 0 (posAt U γ '' Iic s) := by rw [← hKe]; exact h2
    rcases range_zero h hin with h4 | ⟨t, ht, h4⟩
    · exact h3 (Or.inl h4)
    · rcases le_or_gt t s with h5 | h5
      · exact h3 (Or.inr ⟨t, h5, h4.symm⟩)
      · obtain ⟨u, hu, rfl⟩ := hτs t ht h5.le
        have h6 : σ * (σ * (u * d)) = u * d := hmul _
        have h7 : σ * (u * d) ∈ Icc (-d) d := abs_le.1 (by
          rw [habs, abs_of_pos (mul_pos hu.1 hd)]; nlinarith [hu.2])
        have h8 := (hqp _ h7 (by rw [h6]; exact mul_pos hu.1 hd)).2
        rw [h6, mul_div_cancel_right₀ _ hd.ne', ← h4] at h8
        refine hoff _ (hmh hz) ⟨_, h7, h8.trans ?_⟩
        exact winv_f hW.2.2.1 h1
  · obtain ⟨h1, h2⟩ := hopp' y hy h3
    show (f y).im = 0 ∧ ‖f y‖ < W.r ∧ L 0 y = 0
    refine ⟨by rw [h2, Complex.ofReal_im], ?_, hLJ y ⟨hy, h3⟩⟩
    rw [h2, Complex.norm_real]
    have h4 := abs_le.2 (hgd _ (hct y h3))
    exact (abs_add_le _ _).trans_lt (by linarith)
  · rw [arm_I]; exact hs₂.1
  · exact C.fresh h hW hbc hba hs₂.1 hs₂.2
  · rw [arm_I]
    show f '' _ = _
    ext w
    constructor
    · rintro ⟨_, ⟨y, ⟨hy, h3⟩, rfl⟩, rfl⟩
      have h1 := hqp _ (hgd _ (hct y h3)) (hray y hy h3)
      have h2 := hτm h1.1
      refine ⟨_, ⟨h2.1, hτa h1.1 hu₂.1 ?_⟩, ?_⟩
      · refine div_lt_div_of_pos_right (hlt _ (hct y h3) _ hrm ?_) hd
        rw [hmul, hσc]
        have h4 : σ * y < 3 := lt_of_le_of_lt ((le_abs_self _).trans_eq (habs y)) h3
        calc c * (σ * y) < c * 3 := by gcongr
          _ = r := by rw [hc]; ring
      · rw [arm_pos h h2.1, hf, hφ, h1.2]
    · rintro ⟨t, ⟨ht, ht2⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hτs t ht (hs₂.2.trans (le_of_lt ht2))
      have hu3 : u < u₂ := by
        by_contra h1
        exact absurd (hτa.antitoneOn hu₂.1 hu (not_lt.1 h1)) (not_le.2 ht2)
      have hG : ContinuousOn (fun v => σ * g (σ * v)) (Icc 0 r) := by fun_prop
      have h1 := intermediate_value_Icc hr.le hG
      have h2 : u * d ∈ Icc (σ * g (σ * 0)) (σ * g (σ * r)) := by
        rw [mul_zero, hg0, mul_zero]
        refine ⟨(mul_pos hu.1 hd).le, ?_⟩
        rw [hu₂e, lt_div_iff₀ hd] at hu3; exact hu3.le
      obtain ⟨v, hv, h3⟩ := h1 h2
      have h3 : σ * g (σ * v) = u * d := h3
      have hv0 : v ≠ 0 := by
        rintro rfl; rw [mul_zero, hg0, mul_zero] at h3
        exact (mul_pos hu.1 hd).ne h3
      have hvr : v ≠ r := by
        rintro rfl
        rw [hu₂e, h3, mul_div_cancel_right₀ _ hd.ne'] at hu3; exact lt_irrefl _ hu3
      have hv1 : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
      have hv2 : v < r := lt_of_le_of_ne hv.2 hvr
      have h4 : c * (σ * v / c) = σ * v := by field_simp
      have h5 : |σ * v / c| < 3 := by
        rw [abs_div, habs, abs_of_pos hv1, abs_of_pos hc0, div_lt_iff₀ hc0, hc]; linarith
      refine ⟨_, ⟨σ * v / c, ⟨?_, h5⟩, rfl⟩, ?_⟩
      · show 0 < σ * (σ * v / c)
        rw [← mul_div_assoc, hmul]; exact div_pos hv1 hc0
      · have h6 := hct _ h5
        rw [h4] at h6
        have h7 := hqp _ (hgd _ h6) (by rw [h3]; exact mul_pos hu.1 hd)
        rw [hf, h4, hφ, h7.2, h3, mul_div_cancel_right₀ _ hd.ne', arm_pos h ht]
  · intro t ht hst
    rw [arm_I] at ht
    rw [arm_pos h ht, atPoint_zero]
    exact hβ t ht (hs₂.2.trans hst.le)

end IGBlueprint.Lib.N27_6Fin
