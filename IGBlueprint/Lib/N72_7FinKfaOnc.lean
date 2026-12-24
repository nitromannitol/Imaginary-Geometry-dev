import IGBlueprint.Lib.N72_7FinKfaSta

/-!
# Node 72.7, `FlankA`: `1 + q` is visited once

After the first visit `t₁` of `1 + q` an excursion of the gap begins (`start_gap`). In it the path is not at this point of the circle (`Mis`). It ends at the mark (`Lnd`): with gap `0` the tip is at
`1 + q` and goes beyond it (`no_rise`); so the gap is `2π` and the tip is at `q`. This is its only access (`two_acc`), so a later visit of `1 + q` is a return to the tip, against `Leave`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverInv_step continuous_coverTip traceSet_disjoint)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_bij)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order Rfo)
open IGBlueprint.Lib.N72_7Fin.Flk (Free Dense pocket tip_cv em_val em_zero')
open IGBlueprint.Lib.N72_7Fin.Fkr (LanP Flanks)
open IGBlueprint.Lib.N72_7Fin.Kfl (Later)
open IGBlueprint.Lib.RadSew (shiftW)

variable {r : Radial} {t : ℝ≥0} {q y : ℝ}

theorem tip_of (hA : AllGen r.W) {n : ℤ} (h : cv r t = ((y + n : ℝ) : ℂ)) : r.tip t = cis (r.W 0 + 2 * π * y) := by
  show radialTip r.W t = _
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), tip_cv, h, N23_1Fin.cis_eq_exp]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩

theorem of_tip (hA : AllGen r.W) (h : r.tip t = cis (r.W 0 + 2 * π * y)) : ∃ n : ℤ, cv r t = ((y + n : ℝ) : ℂ) := by
  have h1 : radialTip r.W t = cis (r.W 0 + 2 * π * y) := h
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), N23_1Fin.cis_eq_exp] at h1
  obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h1
  refine ⟨n, mul_left_cancel₀ tpi_ne ?_⟩
  rw [tip_cv] at hn
  push_cast at hn ⊢; linear_combination hn

/-- **The line just to the right of `1 + q` is free** at the first visit of `1 + q`. -/
theorem free_right (h : Bas r) (hD : Dense r) {t₁ : ℝ≥0} (hN : Neu r t₁ (1 + q)) (hR : ∀ u ≤ t₁, ∀ y' : ℝ, cv r u = y' → q ≤ y' ∧ y' ≤ 1 + q) :
    ∃ ε > 0, ∀ φ ∈ Ioo (1 + q) (1 + q + ε), Free r t₁ φ := by
  have hp := Real.pi_pos
  have hA := h.gen
  obtain ⟨ε, hε, haw⟩ := away hA hN.no_foot
  obtain ⟨θ₀, h0, h1⟩ := right_real h (gap_eq_zero h hN) hN.val (fun u hu e => hN.no_foot u hu (by rw [e]; push_cast; ring)) one_pos
  obtain ⟨z, hz, hz1, hzv⟩ := h1 θ₀ ⟨h0.1, le_rfl⟩
  have hzy : 1 + q < z := lt_of_le_of_ne hz.1 fun e => by
    have h2 := inj_at h hD hN (show 0 ≤ ((0 : ℝ) : ℂ).im by simp) (show 0 ≤ (θ₀ : ℂ).im by simp) (by rw [em_val θ₀, hzv, em_val 0, ← e, mul_zero, add_zero, tip_val hA hN.val])
    exact h0.1.ne (Complex.ofReal_injective h2)
  refine ⟨min ε (z - (1 + q)), lt_min hε (by linarith), fun φ hφ => ?_⟩
  have f1 : φ < 1 + q + ε := hφ.2.trans_le (by linarith [min_le_left ε (z - (1 + q))])
  have f2 : φ < z := hφ.2.trans_le (by linarith [min_le_right ε (z - (1 + q))])
  constructor
  · obtain ⟨θ, hθ, e⟩ := intermediate_value_Icc h0.1.le (Complex.continuous_re.comp (em_real (t := t₁) hA)).continuousOn (show r.W 0 + 2 * π * φ ∈ Icc _ _ from by
      constructor
      · show (em r.W t₁ ((0 : ℝ) : ℂ)).re ≤ _
        rw [em_val, mul_zero, add_zero, tip_val hA hN.val, Complex.ofReal_re]; nlinarith [hφ.1]
      · show _ ≤ (em r.W t₁ (θ₀ : ℂ)).re
        rw [em_val, hzv, Complex.ofReal_re]; nlinarith)
    have e : (em r.W t₁ (θ : ℂ)).re = r.W 0 + 2 * π * φ := e
    have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 fun e2 => by
      rw [← e2, em_val, mul_zero, add_zero, tip_val hA hN.val, Complex.ofReal_re] at e; nlinarith [hφ.1]
    obtain ⟨v, -, -, hv⟩ := h1 θ ⟨hθ0, hθ.2⟩
    rw [em_val, hv, Complex.ofReal_re] at e
    have h3 := (N23_1.radialCoverInv_spec hA.cont (hA.gen0 t₁)).2.2.2.2.2.1 ((r.W t₁ + 2 * π * θ : ℝ) : ℂ) (by simp)
    rw [hv, e, ← N23_1Fin.cis_eq_exp, ← N23_1Fin.cis_eq_exp] at h3
    rw [h3]
    have := h.whole.inv_mem_closure t₁ (N47_2Fin.cis_mem (r.W t₁ + 2 * π * θ))
    rw [← h.whole.dom_eq, show r.inv t₁ '' D = radialInv r.W t₁ '' D from rfl, (h.whole.gen t₁).2.2.1.image_eq] at this
    exact this
  · rintro ⟨u, hu, e⟩
    obtain ⟨n, hn⟩ := of_tip hA e
    obtain ⟨c1, c2⟩ := hR u hu.2 _ hn
    have hn1 : n = -1 := by
      have a1 : (n : ℝ) < 0 := by linarith [hφ.1]
      have a2 : (-2 : ℝ) < n := by linarith [hN.mem.1]
      have a1' : n < 0 := by exact_mod_cast a1
      have a2' : -2 < n := by exact_mod_cast a2
      omega
    subst hn1
    have h4 := haw u hu.2
    rw [hn, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_of_pos (by push_cast; linarith [hφ.1])] at h4
    push_cast at h4; linarith

/-- **The only access of `q` at its first visit `w`**, if before the circle point of `q` was visited only once, at `1 + q`. -/
theorem two_acc (h : Bas r) {t₁ w : ℝ≥0} (h0 : 0 < t₁) (h1 : t₁ < w) (e1 : cv r t₁ = ((1 + q : ℝ) : ℂ)) (ew : cv r w = (q : ℂ))
    (hvis : ∀ u ≤ w, ∀ n : ℤ, cv r u = ((1 + q + n : ℝ) : ℂ) → u = t₁ ∨ u = w) {a b : ℝ} (hab : a < b) (ha : em r.W w a = ((r.W 0 + 2 * π * q : ℝ) : ℂ))
    (hb : em r.W w b = ((r.W 0 + 2 * π * q : ℝ) : ℂ)) : False := by
  have hA := h.gen
  obtain ⟨G, hGo, hGb, hGH, hfr, hin⟩ := pocket hA hab (ha.trans hb.symm)
  rw [ha] at hfr
  have hcop : ∀ (u : ℝ≥0) (m : ℤ), radialCoverTip r.W u + 2 * π * m = r.W 0 + 2 * π * (cv r u + m) := fun u m => by rw [tip_cv]; ring
  have hr : ∀ (u : ℝ≥0) (y : ℝ) (m : ℤ), cv r u = y → radialCoverTip r.W u + 2 * π * m ∉ G := fun u y m hu hx => by
    have := hGH _ hx
    rw [hcop, hu, show (r.W 0 + 2 * π * ((y : ℂ) + m) : ℂ) = ((r.W 0 + 2 * π * (y + m) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im] at this
    exact lt_irrefl _ this
  -- a copy on the edge of the pocket is at the value `q`
  have hedge : ∀ u ≤ w, ∀ m : ℤ, radialCoverTip r.W u + 2 * π * m ∈ frontier G → (m = 0 ∧ u = w) ∨ (m = -1 ∧ u = t₁) := fun u hu m hf => by
    rcases hfr _ hf with e | e
    · have h3 : cv r u = ((1 + q + (-1 - m : ℤ) : ℝ) : ℂ) := by
        rw [hcop] at e
        refine mul_left_cancel₀ tpi_ne ?_
        push_cast at e ⊢; linear_combination e
      rcases hvis u hu _ h3 with rfl | rfl
      · rw [e1] at h3
        have h4 : (1 + q : ℝ) = 1 + q + (-1 - m : ℤ) := by exact_mod_cast h3
        have h5 : ((-1 - m : ℤ) : ℝ) = 0 := by linarith
        have h6 : -1 - m = 0 := by exact_mod_cast h5
        exact Or.inr ⟨by omega, rfl⟩
      · rw [ew] at h3
        have h4 : (q : ℝ) = 1 + q + (-1 - m : ℤ) := by exact_mod_cast h3
        have h5 : ((-1 - m : ℤ) : ℝ) = -1 := by linarith
        have h6 : -1 - m = -1 := by exact_mod_cast h5
        exact Or.inl ⟨by omega, rfl⟩
    · exact (tip_nmem h hu m e).elim
  have hpc : ∀ (m : ℤ) (S : Set ℝ≥0), IsPreconnected S → (∀ u ∈ S, radialCoverTip r.W u + 2 * π * m ∉ frontier G) → ∀ u₀ ∈ S, radialCoverTip r.W u₀ + 2 * π * m ∉ G →
      ∀ u ∈ S, radialCoverTip r.W u + 2 * π * m ∉ G := fun m S hS hf u₀ hu₀ h0 u hu hG => by
    obtain ⟨_, ⟨v, hv, rfl⟩, hvf⟩ := N21_3.inter_frontier_nonempty_of_isPreconnected (hS.image _ ((continuous_coverTip hA).add continuous_const).continuousOn) ⟨u, hu, rfl⟩ hG ⟨u₀, hu₀, rfl⟩ h0
    exact hf v hv hvf
  have hoff : ∀ (m : ℤ) (u : ℝ≥0), u ≤ w → radialCoverTip r.W u + 2 * π * m ∉ G := fun m u hu => by
    have hz := hr 0 0 m (cv_zero hA)
    rcases hu.eq_or_lt with rfl | hu'
    · exact hr u _ m ew
    by_cases hm : m = -1
    · subst hm
      rcases lt_trichotomy u t₁ with h3 | rfl | h3
      · refine hpc (-1) (Iio t₁) isPreconnected_Iio (fun v hv hf => ?_) 0 h0 hz u h3
        have hv : v < t₁ := hv
        rcases hedge v (hv.trans h1).le (-1) hf with ⟨h4, -⟩ | ⟨-, h4⟩
        · omega
        · exact hv.ne h4
      · exact hr u _ (-1) e1
      · refine hpc (-1) (Ioc t₁ w) isPreconnected_Ioc (fun v hv hf => ?_) w ⟨h1, le_rfl⟩ (hr w _ (-1) ew) u ⟨h3, hu⟩
        rcases hedge v hv.2 (-1) hf with ⟨h4, -⟩ | ⟨-, h4⟩
        · omega
        · exact hv.1.ne' h4
    · refine hpc m (Iio w) isPreconnected_Iio (fun v hv hf => ?_) 0 (h0.trans h1) hz u hu'
      have hv : v < w := hv
      rcases hedge v hv.le m hf with ⟨-, h4⟩ | ⟨h4, -⟩
      · exact hv.ne h4
      · exact hm h4
  refine QuantumZipper.CA.Car.not_forall_eq_const_Ioo (em_diff (T := w) hA) (em_bij hA).injOn (fun _ _ => rfl) (em_cont hA) hab (((r.W 0 + 2 * π * q : ℝ)) : ℂ) fun τ hτ => ?_
  have k1 := N23_1Fin.real_mem_liftSet hA.cont (hA.gen0 w) hA.tip0.continuousOn (r.W w + 2 * π * τ)
  rw [← em_val] at k1
  have k2 : em r.W w τ ∉ G := by
    rcases k1 with k1 | ⟨s, hs, e⟩
    · intro h3; have := hGH _ h3; rw [N23_1Fin.exp_mem_circle_iff.1 k1] at this; exact lt_irrefl _ this
    · rw [← radialCoverTip_exp hA.cont (hA.gen0 s)] at e
      obtain ⟨m, hm⟩ := N23_1.deck_eq_of_cover_exp_eq e.symm
      rw [hm]; exact hoff m s hs.2
  rcases hfr _ ⟨hin τ hτ, by rwa [hGo.interior_eq]⟩ with e | e
  · exact e
  · exact (traceSet_disjoint (hA.gen0 w) k1 e).elim

/-- **`1 + q` is visited once.** -/
theorem once (h : Bas r) (hD : Dense r) (hM : Mis r) (hE : Lnd r) (hR : Rise r) (hC : Leave r) (hq : Rfo r q) {t₁ σ : ℝ≥0} (hN : Neu r t₁ (1 + q))
    (hup : ∀ u ≤ t₁, ∀ y' : ℝ, cv r u = y' → q ≤ y' ∧ y' ≤ 1 + q) (hσ : cv r σ = ((1 + q : ℝ) : ℂ)) : σ = t₁ := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hF := force h
  rcases lt_trichotomy σ t₁ with h1 | h1 | h1
  · exact (hN.new σ h1 0 (by rw [hσ]; push_cast; ring)).elim
  · exact h1
  exfalso
  have hg0 := gap_eq_zero h hN
  have hfr := free_right h hD hN hup
  have htip : ∀ u, ∀ n : ℤ, cv r u = ((1 + q + n : ℝ) : ℂ) → r.tip u = r.tip t₁ := fun u n e =>
    (tip_of hA e).trans (tip_of hA (n := 0) (by rw [hN.val]; push_cast; ring)).symm
  -- the first closing
  obtain ⟨η, hη, hst⟩ := start_gap h hR hq hN
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ≥0, t₁ < c ∧ c < min σ (t₁ + η.toNNReal) := exists_between (lt_min h1 (lt_add_of_pos_right _ (Real.toNNReal_pos.2 hη)))
  have hcσ : c < σ := hc2.trans_le (min_le_left _ _)
  have hsm : ∀ s, t₁ < s → s ≤ c → r.oneGap s ∈ Ioo 0 (2 * π) := fun s hs hsc => by
    refine hst s hs ?_
    have b1 := NNReal.coe_lt_coe.2 hs
    have b2 := NNReal.coe_lt_coe.2 (hsc.trans_lt (hc2.trans_le (min_le_right _ _)))
    rw [NNReal.coe_add, Real.coe_toNNReal _ hη.le] at b2
    rw [NNReal.dist_eq, abs_of_pos (by linarith)]; linarith
  let S : Set ℝ≥0 := {s ∈ Icc c σ | r.oneGap s = 0 ∨ r.oneGap s = 2 * π}
  have hS : IsClosed S := isClosed_Icc.inter ((isClosed_eq hF.cont continuous_const).union (isClosed_eq hF.cont continuous_const))
  have hin : ∀ s, r.oneGap s ≠ 0 → r.oneGap s ≠ 2 * π → r.oneGap s ∈ Ioo 0 (2 * π) := fun s a1 a2 => ⟨lt_of_le_of_ne (h.rng s).1 (Ne.symm a1), lt_of_le_of_ne (h.rng s).2 a2⟩
  have hSn : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    refine hM t₁ σ (1 + q) h1 hN.mem hN.val hg0 hfr (fun s hs => ?_) (htip σ 0 (by rw [hσ]; push_cast; ring))
    rcases le_total s c with h2 | h2
    · exact hsm s hs.1 h2
    · refine hin s (fun e => ?_) fun e => ?_
      · have : s ∈ S := ⟨⟨h2, hs.2⟩, Or.inl e⟩; rw [hn] at this; exact this
      · have : s ∈ S := ⟨⟨h2, hs.2⟩, Or.inr e⟩; rw [hn] at this; exact this
  have hm := hS.csInf_mem hSn (OrderBot.bddBelow _)
  set s₀ := sInf S
  have hcs : c < s₀ := lt_of_le_of_ne hm.1.1 fun e => by
    have h2 := hsm c hc1 le_rfl
    rcases hm.2 with h3 | h3 <;> rw [← e] at h3
    · exact h2.1.ne' h3
    · exact h2.2.ne h3
  have hex : ∀ s, t₁ < s → s < s₀ → r.oneGap s ∈ Ioo 0 (2 * π) := fun s hs hs2 => by
    rcases le_total s c with h2 | h2
    · exact hsm s hs h2
    · refine hin s (fun e => ?_) fun e => ?_
      · exact absurd (csInf_le (OrderBot.bddBelow _) (show s ∈ S from ⟨⟨h2, hs2.le.trans hm.1.2⟩, Or.inl e⟩)) (not_le.2 hs2)
      · exact absurd (csInf_le (OrderBot.bddBelow _) (show s ∈ S from ⟨⟨h2, hs2.le.trans hm.1.2⟩, Or.inr e⟩)) (not_le.2 hs2)
  -- no visit of this point of the circle in between
  have hcirc : ∀ u, t₁ < u → u < s₀ → ∀ n : ℤ, cv r u ≠ ((1 + q + n : ℝ) : ℂ) := fun u h2 h3 n e =>
    hM t₁ u (1 + q) h2 hN.mem hN.val hg0 hfr (fun s hs => hex s hs.1 (hs.2.trans_lt h3)) (htip u n e)
  -- the value at the closing
  have hval : radialCoverInv r.W s₀ (r.W s₀ : ℂ) = ((r.W 0 + 2 * π * (1 + q) - r.oneGap s₀ : ℝ) : ℂ) := by
    have h2 := mark_val h hN.val hg0 hc1 fun s hs => hsm s hs.1 hs.2
    have h3 := hE c s₀ hcs (fun s hs => hex s (hc1.trans_le hs.1) hs.2) hm.2
    rw [coverInv_step hA hcs.le (by simp), h3]
    rcases hm.2 with h4 | h4
    · rw [h4, sub_zero, h2, sub_zero]
    · have h5 := (N23_1.radialCoverInv_spec hA.cont (hA.gen0 c)).2.2.2.2.2.2 ((r.W c + r.oneGap c : ℝ) : ℂ) (-1)
      rw [h4, show ((r.W c + r.oneGap c - 2 * π : ℝ) : ℂ) = ((r.W c + r.oneGap c : ℝ) : ℂ) + 2 * π * ((-1 : ℤ) : ℂ) by push_cast; ring, h5, h2]
      push_cast; ring
  rw [inv_tip hA] at hval
  rcases hm.2 with h4 | h4
  · -- gap `0`
    have e0 : cv r s₀ = ((1 + q : ℝ) : ℂ) := mul_left_cancel₀ tpi_ne (by rw [h4] at hval; push_cast at hval ⊢; linear_combination hval)
    refine no_rise h hR hq hcs (fun s hs => (hex s (hc1.trans_le hs.1) hs.2).1.ne') h4 e0 fun s hs e => ?_
    rcases le_or_gt s t₁ with h5 | h5
    · exact hN.no_foot s h5 e
    · rcases hs.eq_or_lt with rfl | h6
      · rw [e0] at e; have : 1 + q = q := by exact_mod_cast e
        linarith
      · exact hcirc s h5 h6 (-1) (by rw [e]; push_cast; ring)
  · -- gap `2π`
    have e0 : cv r s₀ = (q : ℂ) := mul_left_cancel₀ tpi_ne (by rw [h4] at hval; push_cast at hval ⊢; linear_combination hval)
    have hlt : s₀ < σ := lt_of_le_of_ne hm.1.2 fun e => by
      rw [e, hσ] at e0; have : 1 + q = q := by exact_mod_cast e0
      linarith
    have ht₁ : t₁ < s₀ := hc1.trans hcs
    have hvis : ∀ u ≤ s₀, ∀ n : ℤ, cv r u = ((1 + q + n : ℝ) : ℂ) → u = t₁ ∨ u = s₀ := fun u hu n e => by
      rcases lt_trichotomy u t₁ with h5 | h5 | h5
      · exact (hN.new u h5 n e).elim
      · exact Or.inl h5
      · rcases hu.eq_or_lt with h6 | h6
        · exact Or.inr h6
        · exact (hcirc u h5 h6 n e).elim
    -- the return seen from `s₀`
    obtain ⟨z1, z2⟩ := bk_real hA (tip_val hA hσ) hlt.le
    set z := bk r σ (r.W σ) s₀
    have ez : em r.W s₀ (((z - r.W s₀) / (2 * π) - 1 : ℝ) : ℂ) = ((r.W 0 + 2 * π * q : ℝ) : ℂ) := by
      have h5 := (N23_1.radialCoverInv_spec hA.cont (hA.gen0 s₀)).2.2.2.2.2.2 (z : ℂ) (-1)
      rw [em_val, show r.W s₀ + 2 * π * ((z - r.W s₀) / (2 * π) - 1) = z - 2 * π by field_simp; ring,
        show ((z - 2 * π : ℝ) : ℂ) = (z : ℂ) + 2 * π * ((-1 : ℤ) : ℂ) by push_cast; ring, h5, z2]
      push_cast; ring
    have ew : em r.W s₀ ((0 : ℝ) : ℂ) = ((r.W 0 + 2 * π * q : ℝ) : ℂ) := by rw [em_val, mul_zero, add_zero, tip_val hA e0]
    have h6 : (z - r.W s₀) / (2 * π) - 1 = 0 := by
      rcases lt_trichotomy ((z - r.W s₀) / (2 * π) - 1) 0 with h7 | h7 | h7
      · exact (two_acc h (hN.pos h) ht₁ hN.val e0 hvis h7 ez ew).elim
      · exact h7
      · exact (two_acc h (hN.pos h) ht₁ hN.val e0 hvis h7 ew ez).elim
    have h7 : z = r.W s₀ + 2 * π * (1 : ℤ) := by
      have h8 : (z - r.W s₀) / (2 * π) = 1 := by linarith
      rw [div_eq_one_iff_eq (by positivity)] at h8; push_cast; linarith
    refine hC c s₀ hcs (fun s hs => (hex s (hc1.trans_le hs.1) hs.2).2.ne) h4 (σ - s₀) (tsub_pos_of_lt hlt) ?_
    have hWc : Continuous (shiftW r.W s₀) := hA.cont.comp (continuous_const.add continuous_id)
    have h9 : radialCoverTip (shiftW r.W s₀) (σ - s₀) = coverStep r.W s₀ σ (r.W σ : ℂ) := by
      unfold coverStep radialCoverTip; congr 2; show r.W (s₀ + (σ - s₀)) = _; rw [add_tsub_cancel_of_le hlt.le]
    rw [← radialCoverTip_exp hWc (hA.gen s₀ _), h9, z1, h7, N23_1Fin.cis_eq_exp]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩

/-- **`Flanks` for one path.** -/
theorem flanks_of (h : Bas r) (hD : Dense r) (hM : Mis r) (hE : Lnd r) (hR : Rise r) (hC : Leave r) (hq : Rfo r q) (hv : ∃ t, cv r t = ((1 + q : ℝ) : ℂ)) (hL : Later r q) : Flanks r q := by
  have hA := h.gen
  have hcv : Continuous (cv r) := ((continuous_coverTip hA).sub continuous_const).div_const _
  have hcl : IsClosed {t | cv r t = ((1 + q : ℝ) : ℂ)} := isClosed_eq hcv continuous_const
  have hm := hcl.csInf_mem hv (OrderBot.bddBelow _)
  set t₁ := sInf {t | cv r t = ((1 + q : ℝ) : ℂ)}
  have hm : cv r t₁ = ((1 + q : ℝ) : ℂ) := hm
  have hfst : ∀ u < t₁, cv r u ≠ ((1 + q : ℝ) : ℂ) := fun u hu e => absurd (csInf_le (OrderBot.bddBelow _) (show u ∈ {t | cv r t = ((1 + q : ℝ) : ℂ)} from e)) (not_le.2 hu)
  have h01 : 1 + q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  -- up to `t₁` no real value is beyond `1 + q`
  have hup : ∀ u ≤ t₁, ∀ y' : ℝ, cv r u = y' → y' ≤ 1 + q := fun u hu y' e => by
    by_contra! hlt
    obtain ⟨w, hw, e2⟩ := before hA hu e hm h01.1 hlt
    rcases (hw.trans hu).eq_or_lt with h2 | h2
    · have h3 : u = w := le_antisymm (hu.trans h2.ge) hw
      rw [h3, e2] at e; have : 1 + q = y' := by exact_mod_cast e
      linarith
    · exact hfst w h2 e2
  have hneu : ∀ (t : ℝ≥0) (y : ℝ), t ≤ t₁ → 0 < y → y ≤ 1 + q → cv r t = y → (∀ u < t, ∀ y' : ℝ, cv r u = y' → y' < y) → Neu r t y := fun t y ht h0 hy e hlt => by
    refine ⟨⟨h0, hy.trans_lt h01.2⟩, e, fun u hu n e2 => ?_⟩
    have h1 := hlt u hu _ e2
    have h2 := (hq.2.2 u _ e2).1
    have hn : n = -1 := by
      have a1 : (n : ℝ) < 0 := by linarith
      have a2 : (-2 : ℝ) < n := by linarith
      have a1' : n < 0 := by exact_mod_cast a1
      have a2' : -2 < n := by exact_mod_cast a2
      omega
    subst hn
    push_cast at h2 e2
    have hy2 : y = 1 + q := by linarith
    obtain ⟨t', ht', e3⟩ := hL u (by rw [e2, hy2]; push_cast; ring)
    exact hfst t' (ht'.trans (hu.trans_le ht)) e3
  have hN : Neu r t₁ (1 + q) := hneu t₁ _ le_rfl h01.1 le_rfl hm fun u hu y' e => lt_of_le_of_ne (hup u hu.le y' e) fun e2 => hfst u hu (by rw [e, e2])
  refine ⟨⟨t₁, hm, fun σ hσ => once h hD hM hE hR hC hq hN (fun u hu y' e => ⟨by linarith [(hq.2.2 u y' e).1], hup u hu y' e⟩) hσ⟩, ?_⟩
  obtain ⟨l, hl, h1⟩ := one_len h hD hN fun u hu y' e => ⟨by linarith [(hq.2.2 u y' e).1], hup u hu y' e⟩
  refine ⟨l, hl, fun s hs t ⟨⟨y, hsy, hy⟩, hb⟩ => ?_⟩
  have ht : t ≤ t₁ := by
    by_contra! hlt
    linarith [hb t₁ hlt _ hm, hs.2]
  exact h1 t ht y (hneu t y ht (hs.1.trans_le hsy) (hup t ht y hy) hy fun u hu y' e => (hb u hu y' e).trans_le hsy)

end IGBlueprint.Lib.N72_7Fin.Kfa
