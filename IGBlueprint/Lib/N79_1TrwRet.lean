import IGBlueprint.Lib.N79_1ForceTip
import IGBlueprint.Lib.N79_1ForceSide

/-!
# The path of the word `forceWord` does not return to its start

`tip_ne_start`: for `α, β > -2` and `w - v ∈ (0, 2π)` the path of `forceWord w v α β` in the disk, which starts at `v`, never comes back to the point `v`.

At a contact over the start the lifted tip is an earlier one moved by one full turn, at a positive earlier time (`back_one`): the contact lies strictly beyond one of the two marks at the
start, and `high_pos`, `low_pos` trace it back. So there are such contacts at arbitrarily small times, where the lifted tip is near `v`; but two of them differ by a full turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N79_1S
open IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N21_1Pair RadSew
open IGBlueprint.Lib.N79_1F (forceWord forceWord_ends forceWord_gap ae_forceWord)
open IGBlueprint.Lib.N79_1ForceSide (birth gap_back cot_half_antitone side_low side_high)

variable {W X X₀ X₂ : Angle}

theorem inv_turn (hA : AllGen W) (s : ℝ≥0) (y : ℝ) : radialCoverInv W s ((y + 2 * π : ℝ) : ℂ) = radialCoverInv W s y + 2 * π := by
  have := (radialCoverInv_spec hA.cont (hA.gen0 s)).2.2.2.2.2.2 (y : ℂ) 1
  push_cast at this ⊢
  simpa using this

/-- **Beyond the last mark at the start** a boundary point comes from the tip at a positive time, on the upper side. -/
theorem high_pos (hA : AllGen W) (hF : ForceEq W X) (hX : X 0 = 2 * π) {t : ℝ≥0} {θ : ℝ} (h1 : W t + X t < θ) (h2 : θ < W t + 2 * π) :
    ∃ s ≤ t, 0 < s ∧ radialCoverInv W t θ = radialCoverTip W s + 2 * π := by
  obtain ⟨s, hst, him, hin, hcl, h0⟩ := birth hA (show W t < θ by linarith [(hF.mem t).1]) h2
  have hg := gap_back hA hF (σ := -1) him hin hst
    (fun x y hx hy h => by
      have := cot_half_antitone hy hx (show x < y by linarith)
      linarith) (by linarith)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [hX] at hg; linarith [hcl.2]
  have h : (coverStep W s t θ).re - W s = 2 * π := by
    by_contra hn
    exact hs0 (h0 ⟨by linarith [(hF.mem s).1], lt_of_le_of_ne hcl.2 hn⟩)
  have hre : coverStep W s t θ = (((coverStep W s t θ).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using him s le_rfl hst)
  have hstep : radialCoverInv W t θ = radialCoverInv W s (coverStep W s t θ) := coverInv_step hA hst (z := θ) (by simp)
  refine ⟨s, hst, pos_iff_ne_zero.2 hs0, ?_⟩
  rw [hstep, hre, show (coverStep W s t θ).re = W s + 2 * π by linarith, inv_turn hA]
  rfl

/-- **Before the first mark at the start** a boundary point comes from the tip at a positive time, on the lower side. -/
theorem low_pos (hA : AllGen W) (hF : ForceEq W X) (hX : X 0 = 0) {t : ℝ≥0} {θ : ℝ} (h1 : W t < θ) (h2 : θ < W t + X t) :
    ∃ s ≤ t, 0 < s ∧ radialCoverInv W t θ = radialCoverTip W s := by
  obtain ⟨s, hst, him, hin, hcl, h0⟩ := birth hA h1 (h2.trans_le (by linarith [(hF.mem t).2]))
  have hg := gap_back hA hF (σ := 1) him hin hst
    (fun x y hx hy h => by
      have := cot_half_antitone hx hy (show y < x by linarith)
      linarith) (by linarith)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [hX] at hg; linarith [hcl.1]
  have h : (coverStep W s t θ).re - W s = 0 := by
    by_contra hn
    exact hs0 (h0 ⟨lt_of_le_of_ne hcl.1 (Ne.symm hn), by linarith [(hF.mem s).2]⟩)
  have hre : coverStep W s t θ = (((coverStep W s t θ).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using him s le_rfl hst)
  have hstep : radialCoverInv W t θ = radialCoverInv W s (coverStep W s t θ) := coverInv_step hA hst (z := θ) (by simp)
  refine ⟨s, hst, pos_iff_ne_zero.2 hs0, ?_⟩
  rw [hstep, hre, show (coverStep W s t θ).re = W s by linarith]
  rfl

/-- **A contact over the start is an earlier one**, at a positive time, moved by one full turn. -/
theorem back_one (hA : AllGen W) (h0 : ForceEq W X₀) (h2 : ForceEq W X₂) (hz0 : X₀ 0 = 0) (hz2 : X₂ 0 = 2 * π) (hinj : Function.Injective (radialCoverTip W))
    (hC : Contact W X₀ X₂) {t : ℝ≥0} (ht : 0 < t) {n : ℤ} (hn : radialCoverTip W t = ((W 0 + 2 * π * n : ℝ) : ℂ)) :
    ∃ s < t, 0 < s ∧ (radialCoverTip W t = radialCoverTip W s + 2 * π ∨ radialCoverTip W t = radialCoverTip W s - 2 * π) := by
  have hpi := Real.pi_pos
  -- there is no such point in the open turn from the start
  have hno : ∀ m : ℤ, ¬ (W 0 < W 0 + 2 * π * m ∧ W 0 + 2 * π * m < W 0 + 2 * π) := by
    rintro m ⟨a, b⟩
    have a' : (0 : ℝ) < m := by by_contra! h; nlinarith
    have b' : (m : ℝ) < 1 := by by_contra! h; nlinarith
    have a'' : 0 < m := by exact_mod_cast a'
    have b'' : m < 1 := by exact_mod_cast b'
    omega
  obtain ⟨s, δ, h3, -, h4, hR, -⟩ := hC t 1 one_pos
  have hst : s < t := h3.resolve_left fun h => ht.ne' h.2
  have hreal : (radialCoverTip (shiftW W s) (t - s)).im = 0 := by
    rw [tip_step s t hst.le]
    refine back_real_of_circle hA ?_ hst.le
    rw [← radialCoverTip_exp hA.cont (hA.gen0 t), hn]
    show _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  set y := (radialCoverTip (shiftW W s) (t - s)).re with hy
  have hyc : radialCoverTip (shiftW W s) (t - s) = (y : ℂ) := Complex.ext (by simp [hy]) (by simpa using hreal)
  have e : radialCoverTip W t = radialCoverInv W s y := by rw [coverTip_step hA hst.le, hyc]
  have hdeck : radialCoverInv W s ((y + 2 * π : ℝ) : ℂ) = radialCoverTip W t + 2 * π := by rw [inv_turn hA, e]
  rcases hR.2 (t - s) (tsub_pos_of_lt hst) (tsub_le_iff_left.2 h4.le) y hyc with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · have hy0 : W s < y := by linarith [(h0.mem s).1]
    rcases lt_or_gt_of_ne a3 with h | h
    · rcases side_low hA h2 (t := s) (θ := y) hy0 h with ⟨s', c1, c2⟩ | ⟨a, c1, c2, c3⟩
      · exact absurd (hinj (e.trans c2)) (c1.trans_lt hst).ne'
      · rw [← e, hn] at c3
        have c3 : W 0 + 2 * π * n = a := by exact_mod_cast c3
        exact absurd ⟨by linarith, by linarith⟩ (hno n)
    · obtain ⟨s', c1, c2, c3⟩ := high_pos hA h2 hz2 (t := s) (θ := y) h (by linarith)
      exact ⟨s', c1.trans_lt hst, c2, .inl (e.trans c3)⟩
  · have hy0 : W s < y + 2 * π := by linarith
    have hy1 : y + 2 * π < W s + 2 * π := by linarith [(h2.mem s).2]
    rcases lt_or_gt_of_ne (show y + 2 * π ≠ W s + X₀ s from fun h => a3 (by linarith)) with h | h
    · obtain ⟨s', c1, c2, c3⟩ := low_pos hA h0 hz0 (t := s) (θ := y + 2 * π) hy0 h
      rw [hdeck] at c3
      exact ⟨s', c1.trans_lt hst, c2, .inr (by rw [← c3]; ring)⟩
    · rcases side_high hA h0 (t := s) (θ := y + 2 * π) h hy1 with ⟨s', c1, c2⟩ | ⟨a, c1, c2, c3⟩
      · rw [hdeck] at c2
        exact absurd (hinj (add_right_cancel c2)) (c1.trans_lt hst).ne'
      · rw [hdeck, hn] at c3
        have c3 : W 0 + 2 * π * n + 2 * π = a := by exact_mod_cast c3
        exact absurd (show _ ∧ _ from ⟨by push_cast; linarith, by push_cast; linarith⟩) (hno (n + 1))

/-- **No return to the start**, for one path. -/
theorem no_start (hA : AllGen W) (hc : Continuous (radialCoverTip W)) (h0 : ForceEq W X₀) (h2 : ForceEq W X₂) (hz0 : X₀ 0 = 0) (hz2 : X₂ 0 = 2 * π)
    (hinj : Function.Injective (radialCoverTip W)) (hC : Contact W X₀ X₂) : ∀ t : ℝ≥0, 0 < t → radialTip W t ≠ cis (W 0) := by
  have hpi := Real.pi_pos
  have lift : ∀ t : ℝ≥0, radialTip W t = cis (W 0) → ∃ n : ℤ, radialCoverTip W t = ((W 0 + 2 * π * n : ℝ) : ℂ) := fun t ht => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, radialCoverTip W t = W 0 + 2 * π * n := by
      refine N23_1.deck_eq_of_cover_exp_eq ?_
      rw [radialCoverTip_exp hA.cont (hA.gen0 t), ht]; unfold cis; rw [mul_comm]
    exact ⟨n, by rw [hn]; push_cast; ring⟩
  have turn : ∀ z : ℂ, Complex.exp (Complex.I * (z + 2 * π)) = Complex.exp (Complex.I * z) := fun z => by
    rw [mul_add, show Complex.I * (2 * π) = 2 * π * Complex.I by ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have step : ∀ t : ℝ≥0, 0 < t → radialTip W t = cis (W 0) → ∃ s < t, 0 < s ∧ radialTip W s = cis (W 0) ∧
      ‖radialCoverTip W t - radialCoverTip W s‖ = 2 * π := fun t ht h => by
    obtain ⟨n, hn⟩ := lift t h
    obtain ⟨s, hs, hs0, e⟩ := back_one hA h0 h2 hz0 hz2 hinj hC ht hn
    have nr : ‖((2 : ℂ) * π)‖ = 2 * π := by
      rw [show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨s, hs, hs0, ?_, ?_⟩
    · rw [← h, ← radialCoverTip_exp hA.cont (hA.gen0 t), ← radialCoverTip_exp hA.cont (hA.gen0 s)]
      rcases e with e | e
      · rw [e, turn]
      · rw [← turn (radialCoverTip W t), e, sub_add_cancel]
    · rcases e with e | e
      · rw [e, add_sub_cancel_left, nr]
      · rw [e, show radialCoverTip W s - 2 * π - radialCoverTip W s = -(2 * π) by ring, norm_neg, nr]
  intro t₀ ht₀ hr₀
  -- the lifted tip near the time 0
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) π hpi
  have hT : IsClosed {t : ℝ≥0 | radialTip W t = cis (W 0)} := isClosed_eq hA.tip0 continuous_const
  set T : Set ℝ≥0 := {t | 0 < t ∧ radialTip W t = cis (W 0)} with hTd
  have hbdd : BddBelow T := OrderBot.bddBelow _
  have hne : T.Nonempty := ⟨t₀, ht₀, hr₀⟩
  set t := sInf T with ht
  have hmem : radialTip W t = cis (W 0) := by
    have h1 : t ∈ closure T := csInf_mem_closure hne hbdd
    exact hT.closure_subset_iff.2 (fun u hu => hu.2) h1
  rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with h | h
  · obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hne (show sInf T < (⟨δ, hδ.le⟩ : ℝ≥0) by rw [← ht, ← h]; exact hδ)
    obtain ⟨s, hs, -, -, e⟩ := step u hu.1 hu.2
    have near : ∀ x : ℝ≥0, x ≤ u → dist (radialCoverTip W x) (radialCoverTip W 0) < π := fun x hx => hball (by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg x.coe_nonneg]
      exact (NNReal.coe_le_coe.2 hx).trans_lt (show (u : ℝ) < δ from hut))
    have h5 := dist_triangle_right (radialCoverTip W u) (radialCoverTip W s) (radialCoverTip W 0)
    rw [dist_eq_norm, e] at h5
    linarith [near u le_rfl, near s hs.le]
  · obtain ⟨s, hs, hs0, e, -⟩ := step t h hmem
    exact absurd (csInf_le hbdd (show s ∈ T from ⟨hs0, e⟩)) (not_le.2 hs)

/-! ### The law -/

variable {q μ : ℝ} {a : CircleWord} {r : Radial}

/-- **The rule of the contacts**, seen from the two extreme marks. It is a step of the proof of `N79_1S.ae_simple2`. -/
theorem ae_contact (hq : ordinary q) (h : N79_1S.Ends a) (μ : ℝ) :
    ∀ᵐ r ∂radial q μ a, AllGen r.W ∧ (∀ i : a.Idx, ForceEq r.W (r.gap a i)) ∧
      Contact r.W (r.gap a (N79_1S.lo h)) (r.gap a (N79_1S.hi h)) := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  have hC : ∀ᵐ r ∂radial q μ a, ∀ t, N79_1S.Ends (r.atCut a t) ∧
      (∀ hl : N79_1S.Ends (r.atCut a t), (r.atCut a t).offset (N79_1S.lo hl) = a.offset (N79_1S.lo h) ∧
        (r.atCut a t).offset (N79_1S.hi hl) = a.offset (N79_1S.hi h)) ∧
      (r.atCut a t).data.length = a.data.length := by
    filter_upwards [ae_rg (μ := μ) hq.1 hε hcl] with r hr t
    refine ⟨h.cut (hr.good.cut t).ord, fun hl => ⟨?_, ?_⟩, cutWord_length _ _ _⟩
    · have e : N79_1S.lo hl = cutLabel r a t (N79_1S.lo h) := by
        ext; rw [cutLabel_val]; rfl
      rw [e, cutLabel_offset]
    · have e : N79_1S.hi hl = cutLabel r a t (N79_1S.hi h) := by
        ext; rw [cutLabel_val]
        change (r.atCut a t).data.length - 1 = a.data.length - 1
        rw [cutWord_length]
      rw [e, cutLabel_offset]
  have hev : ∀ᵐ r ∂radial q μ a, ∀ s : ℚ, r.rest (s : ℝ).toNNReal ∈
      WinEvent2 0 (a.data.length - 1) (a.offset (N79_1S.lo h)) (a.offset (N79_1S.hi h)) := by
    refine ae_all_iff.2 fun s => ae_rest (C := fun b => N79_1S.Ends b ∧
      (∀ hl : N79_1S.Ends b, b.offset (N79_1S.lo hl) = a.offset (N79_1S.lo h) ∧
        b.offset (N79_1S.hi hl) = a.offset (N79_1S.hi h)) ∧ b.data.length = a.data.length)
      hq.1 h.legal (measurableSet_winEvent2 _ _ _ _) hC ?_ _
    rintro b ⟨hb, hoff, hlen⟩
    filter_upwards [ae_forces hq hb μ, ae_short2 hq hb μ] with r h1 h2
    refine mem_winEvent2 (Xl := r.gap b (N79_1S.lo hb)) (Xu := r.gap b (N79_1S.hi hb)) h1.1 ?_ ?_
      ((h1.2.1 _).mem 0) ((h1.2.1 _).mem 0) h2
    · rw [← (hoff hb).1]; rfl
    · rw [← (hoff hb).2, ← hlen]; rfl
  filter_upwards [ae_forces hq h μ, hev] with r h1 h2
  obtain ⟨hA, hF, hle⟩ := h1
  have hFl := hF (N79_1S.lo h)
  have hFu := hF (N79_1S.hi h)
  refine ⟨hA, hF, ?_⟩
  exact contact_of_events2 hA (c := a.offset (N79_1S.lo h)) (c' := a.offset (N79_1S.hi h)) (j := 0)
    (k := a.data.length - 1) (fun t => rfl) (fun t => rfl) hFl.mem hFu.mem hFl.cont hFu.cont
    (sep_of_le hFl hFu hle) h2

/-- **The path of the word `forceWord` does not return to its start.** -/
theorem tip_ne_start {α β w v : ℝ} (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t : ℝ≥0, 0 < t → radialTip r.W t ≠ cis v := by
  have hE := forceWord_ends hα hβ hx
  obtain ⟨g0, -, g2⟩ := forceWord_gap w v α β
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hE.legal
  filter_upwards [ae_contact ⟨hq.1, hq.2.le⟩ hE 0, ae_forceWord hq hα hβ hx, ae_rg (μ := 0) hq.1 hε hcl] with r k1 k2 hrg
  obtain ⟨hA, hF, hC⟩ := k1
  obtain ⟨-, hc, hinj, -, -, hW0⟩ := k2
  have key (j : (forceWord w v α β).Idx) : r.gap (forceWord w v α β) j 0 = (forceWord w v α β).gap j := by
    have aux : ∀ b, r.atCut (forceWord w v α β) 0 = b → ∀ hl : j.val < b.data.length, r.gap (forceWord w v α β) j 0 = b.gap ⟨j.val, hl⟩ := by
      rintro _ rfl hl
      exact (N21_1Pair.cutLabel_gap r (forceWord w v α β) 0 j).symm
    exact aux _ hrg.start j.isLt
  have h := no_start hA hc (hF _) (hF _) ((key _).trans g0) ((key _).trans g2) hinj hC
  rwa [hW0] at h

end IGBlueprint.Lib.N79_1Trw
