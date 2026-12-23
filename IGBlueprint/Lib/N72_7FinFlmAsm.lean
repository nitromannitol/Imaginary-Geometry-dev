import IGBlueprint.Lib.N72_7FinFlmFlo
import IGBlueprint.Lib.N72_7FinFljAsm
import IGBlueprint.Lib.N72_3FinRooNeb

/-!
# Node 72.7, `MarkStep`: the mark and the free line at a landing

`gap_ne_two`, `gap_ne_zero`: a gap `2π` or `0` would give two real points of the path which differ by one turn. `free_val`: the flow of `y` ends at the time `t` at the driver,
from the left (`dies`), so it passes every access between the copy of the mark and the tip, and the values of these are real (`under`). `back_order` gives the order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Flk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverTip_exp radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep continuous_coverTip continuousOn_backre)
open IGBlueprint.Lib.N47_2Fin (IsChar cont_real)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont em_int)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order)
open IGBlueprint.Lib.N64_7Fin (label_left label_right real_ext value_at step_self)

variable {r : Radial} {t : ℝ≥0} {y : ℝ}

theorem gap_zero (h : Nic r) : r.oneGap 0 = 0 := by
  have := (h.mark 0).2
  rw [show cotInt r.oneGap 0 = 0 by unfold cotInt; simp, add_zero] at this
  unfold Radial.oneGap; rw [this, sub_self]

theorem force (h : Nic r) : ForceEq r.W r.oneGap where
  cont := (h.cset.2 0).sub h.cset.1
  mem := h.rng
  coll t := (h.mark t).1
  eqn t := by
    rw [gap_zero h, add_zero, ← (h.mark t).2]; unfold Radial.oneGap; ring

theorem em_val (θ : ℝ) : Lap.em r.W t θ = radialCoverInv r.W t ((r.W t + 2 * π * θ : ℝ) : ℂ) := by unfold Lap.em; push_cast; rfl

theorem em_zero' : Lap.em r.W t ((0 : ℝ) : ℂ) = radialCoverTip r.W t := by rw [em_val]; simp; rfl

theorem em_line (h : Nic r) : Continuous fun θ : ℝ => Lap.em r.W t θ :=
  continuousOn_univ.1 ((em_cont (T := t) h.gen).comp Complex.continuous_ofReal.continuousOn fun θ _ => by simp)

theorem past_closed (h : Nic r) : IsClosed (radialCoverTip r.W '' Icc 0 t) := (isCompact_Icc.image (continuous_coverTip h.gen)).isClosed

/-- **The gap is not a full turn.** -/
theorem gap_ne_two (h : Nic r) (hN : New r t y) : r.oneGap t ≠ 2 * π := fun e => by
  have hp := Real.pi_pos
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have h2 : Lap.em r.W t ((1 : ℝ) : ℂ) ∈ radialCoverTip r.W '' Icc 0 t := by
    rw [← (past_closed h).closure_eq]
    refine map_mem_closure (f := fun θ : ℝ => Lap.em r.W t θ) (em_line h) h1 fun θ hθ => ?_
    show Lap.em r.W t θ ∈ _
    rw [em_val]
    rcases label_left h.gen (force h) (t := t) (y := r.W t + 2 * π * θ) (by nlinarith [hθ.1]) (by rw [e]; nlinarith [hθ.2]) with ⟨u, hu, e1⟩ | ⟨x, x1, x2, -⟩
    · rw [e1]; exact ⟨u, ⟨bot_le, hu⟩, rfl⟩
    · rw [gap_zero h] at x2; linarith
  obtain ⟨u, -, hu⟩ := h2
  have h3 := em_int (T := t) h.gen 0 1
  rw [zero_add, show Lap.em r.W t 0 = radialCoverTip r.W t by simpa using em_zero' (r := r) (t := t)] at h3
  have h4 : radialCoverTip r.W u = radialCoverTip r.W t + 2 * π * ((1 : ℤ) : ℂ) := by rw [← h3, hu]; simp
  have h5 := cv_of_tip h4
  rw [hN.2.1] at h5
  exact one_ne_zero (h.apart t u y 1 hN.1 hN.2.1 h5)

/-- **The gap is not zero.** -/
theorem gap_ne_zero (h : Nic r) (hN : New r t y) : r.oneGap t ≠ 0 := fun e => by
  have hp := Real.pi_pos
  have h1 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have hc : IsClosed ((fun z : ℂ => z + 2 * π) '' (radialCoverTip r.W '' Icc 0 t) ∪ Complex.ofReal '' Icc (r.W 0) (r.W 0 + 2 * π)) :=
    ((isCompact_Icc.image (continuous_coverTip h.gen)).image (by fun_prop)).isClosed.union (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have h2 : Lap.em r.W t ((0 : ℝ) : ℂ) ∈ (fun z : ℂ => z + 2 * π) '' (radialCoverTip r.W '' Icc 0 t) ∪ Complex.ofReal '' Icc (r.W 0) (r.W 0 + 2 * π) := by
    rw [← hc.closure_eq]
    refine map_mem_closure (f := fun θ : ℝ => Lap.em r.W t θ) (em_line h) h1 fun θ hθ => ?_
    show Lap.em r.W t θ ∈ _
    rw [em_val]
    rcases label_right h.gen (force h) (t := t) (y := r.W t + 2 * π * θ) (by rw [e]; nlinarith [hθ.1]) (by nlinarith [hθ.2]) with ⟨u, hu, e1⟩ | ⟨x, x1, x2, e1⟩
    · rw [e1]; exact Or.inl ⟨_, ⟨u, ⟨bot_le, hu⟩, rfl⟩, rfl⟩
    · rw [gap_zero h] at x1; rw [e1]; exact Or.inr ⟨x, ⟨by linarith, x2.le⟩, rfl⟩
  rw [em_zero'] at h2
  rcases h2 with ⟨_, ⟨u, -, rfl⟩, hu⟩ | ⟨x, hx, hxe⟩
  · have h4 : radialCoverTip r.W u = radialCoverTip r.W t + 2 * π * ((-1 : ℤ) : ℂ) := by
      have hu : radialCoverTip r.W u + 2 * π = radialCoverTip r.W t := hu
      rw [← hu]; push_cast; ring
    have h5 := cv_of_tip h4
    rw [hN.2.1] at h5
    have := h.apart t u y (-1) hN.1 hN.2.1 h5
    omega
  · rw [tip_cv, hN.2.1] at hxe
    have : x = r.W 0 + 2 * π * y := by exact_mod_cast hxe
    nlinarith [hx.1, hN.1]

theorem gap_mem (h : Nic r) (hN : New r t y) : r.oneGap t ∈ Ioo 0 (2 * π) :=
  ⟨lt_of_le_of_ne (h.rng t).1 (gap_ne_zero h hN).symm, lt_of_le_of_ne (h.rng t).2 (gap_ne_two h hN)⟩

/-- **The accesses between the mark and the next copy of the tip have real values.** -/
theorem free_val (h : Nic r) (hN : New r t y) (hI : InjOn (Lap.em r.W t) {z | 0 ≤ z.im}) {z : ℝ} (h1 : r.W t + r.oneGap t < z) (h2 : z < r.W t + 2 * π) :
    ∃ b : ℝ, radialCoverInv r.W t z = b := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hF := force h
  have hy := h.low t y hN.2.1
  have ht : 0 < t := by
    refine pos_iff_ne_zero.2 fun e => ?_
    have h3 := hN.2.1
    rw [e] at h3
    unfold cv at h3
    rw [N23_1.radialCoverTip_zero hA.cont (hA.gen0 0), sub_self, zero_div] at h3
    exact hN.1.ne' (by exact_mod_cast h3)
  set β : ℝ := r.W 0 + 2 * π * y + 2 * π with hβ
  have hβm : β - r.W 0 ∈ Ioo 0 (2 * π) := by rw [hβ]; constructor <;> nlinarith [hN.1]
  have hcis : cis β = cis (r.W 0 + 2 * π * y) := by
    rw [N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp, hβ, show (Complex.I * ((r.W 0 + 2 * π * y + 2 * π : ℝ) : ℂ)) = Complex.I * ((r.W 0 + 2 * π * y : ℝ) : ℂ) + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hch : ∀ s < t, ∃ θ : ℝ → ℝ, θ 0 = β ∧ IsChar r.W 0 s θ := fun s hs => by
    obtain ⟨ε, hε, he⟩ := free_near h hN hs
    obtain ⟨h3, h4⟩ := he y (by rw [sub_self, abs_zero]; exact hε)
    refine char_of_free hA hβm (fun u hu e => h4 ⟨u, ⟨bot_le, hu⟩, ?_⟩) (by rw [hcis]; exact h3)
    rw [← hcis, ← e]; rfl
  have hno : ¬ ∃ θ : ℝ → ℝ, θ 0 = β ∧ IsChar r.W 0 t θ := by
    rintro ⟨θ, e0, hθ⟩
    have h3 := hθ.inv_eq hA.cont (hA.gen0 t)
    have h4 := (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.1 (θ t : ℂ) (by simp)
    rw [← N23_1Fin.cis_eq_exp, h3, N23_1Fin.cis_eq_exp, e0] at h4
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h4
    have h5 := em_int (T := t) hA 0 (n + 1)
    rw [zero_add, show Lap.em r.W t 0 = radialCoverTip r.W t by simpa using em_zero' (r := r) (t := t), tip_cv, hN.2.1] at h5
    have h6 : Lap.em r.W t (((θ t - r.W t) / (2 * π) : ℝ) : ℂ) = Lap.em r.W t ((n + 1 : ℤ) : ℂ) := by
      rw [h5, em_val, show r.W t + 2 * π * ((θ t - r.W t) / (2 * π)) = θ t by field_simp; ring, hn, hβ]; push_cast; ring
    have h7 := hI (show 0 ≤ (((θ t - r.W t) / (2 * π) : ℝ) : ℂ).im from (Complex.ofReal_im _).ge) (show 0 ≤ (((n + 1 : ℤ) : ℂ)).im by simp) h6
    have h8 : (θ t - r.W t) / (2 * π) = ((n + 1 : ℤ) : ℝ) := by exact_mod_cast h7
    have h9 := (hθ t ⟨t.2, le_rfl⟩).2
    rw [Real.toNNReal_coe] at h9
    have a1 : (0 : ℝ) < ((n + 1 : ℤ) : ℝ) := by rw [← h8]; exact div_pos h9.1 (by linarith)
    have a2 : ((n + 1 : ℤ) : ℝ) < 1 := by rw [← h8]; exact (div_lt_one (by linarith)).2 h9.2
    have a1' : 0 < n + 1 := by exact_mod_cast a1
    have a2' : n + 1 < 1 := by exact_mod_cast a2
    omega
  have hgap := gap_mem h hN
  set ε := min (r.oneGap t / 2) ((r.W t + 2 * π - z) / 2) with hεd
  have hε : 0 < ε := lt_min (half_pos hgap.1) (half_pos (by linarith))
  have hε1 : ε ≤ r.oneGap t / 2 := min_le_left _ _
  have hε2 : ε ≤ (r.W t + 2 * π - z) / 2 := min_le_right _ _
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have et := step_self hA t z
  have hz : (coverStep r.W (t : ℝ).toNNReal t z).re = z := by rw [Real.toNNReal_coe, et, Complex.ofReal_re]
  -- close to the time `t`
  have hWc := cont_real hA.cont
  have hXc := cont_real hF.cont
  have hrc : ContinuousWithinAt (fun u : ℝ => (coverStep r.W u.toNNReal t z).re) (Iic (t : ℝ)) t :=
    (continuousOn_backre hA t z (a := 0) (b := t) le_rfl t ⟨ht'.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ht')
  have hev : ∀ᶠ u in 𝓝[Iic (t : ℝ)] (t : ℝ), (coverStep r.W u.toNNReal t z).im = 0 ∧ r.W u.toNNReal + r.oneGap u.toNNReal < (coverStep r.W u.toNNReal t z).re ∧
      (coverStep r.W u.toNNReal t z).re < r.W u.toNNReal + 2 * π - ε ∧ ε < r.oneGap u.toNNReal := by
    refine (real_ext hA t z ⟨ht', le_rfl⟩ (by rw [Real.toNNReal_coe, et]; simp) (by rw [hz, Real.toNNReal_coe]; constructor <;> linarith [hgap.1])).and
      (((hWc.add hXc).continuousWithinAt.eventually_lt hrc ?_).and ((hrc.eventually_lt ((hWc.add continuous_const).sub continuous_const).continuousWithinAt ?_).and
        (continuousWithinAt_const.eventually_lt hXc.continuousWithinAt ?_)))
    · show r.W (t : ℝ).toNNReal + r.oneGap (t : ℝ).toNNReal < (coverStep r.W (t : ℝ).toNNReal t z).re
      rw [hz, Real.toNNReal_coe]; exact h1
    · show (coverStep r.W (t : ℝ).toNNReal t z).re < r.W (t : ℝ).toNNReal + 2 * π - ε
      rw [hz, Real.toNNReal_coe]; linarith
    · simp only [Real.toNNReal_coe]; linarith [hgap.1]
  obtain ⟨l, hl, hlP⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' ht').1 hev
  obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hl ht')
  have hm0 : 0 ≤ m := (le_max_right _ _).trans hm1.le
  have hmc : (m.toNNReal : ℝ) = m := Real.coe_toNNReal _ hm0
  have hP : ∀ s : ℝ≥0, m.toNNReal ≤ s → s < t → (coverStep r.W s t z).im = 0 ∧ r.W s + r.oneGap s < (coverStep r.W s t z).re ∧
      (coverStep r.W s t z).re < r.W s + 2 * π - ε ∧ ε < r.oneGap s := fun s h3 h4 => by
    have h5 := hlP (show (s : ℝ) ∈ Ioc l (t : ℝ) from ⟨((le_max_left _ _).trans_lt hm1).trans_le (by rw [← hmc]; exact NNReal.coe_le_coe.2 h3), (NNReal.coe_lt_coe.2 h4).le⟩)
    simpa only [mem_ofPred_eq, Real.toNNReal_coe] using h5
  obtain ⟨s, h3, h4, θ, e0, hθ, h5⟩ := dies hA.cont ht hch hno hε (s₀ := m.toNNReal) ((Real.toNNReal_lt_iff_lt_coe hm0).2 hm2) fun s h3 h4 θ e0 hθ => by
    refine (hP s h3 h4).2.2.2.le.trans ?_
    by_contra! h6
    have h7 := hθ.force_sep hF hA.cont le_rfl s.2 (by rw [Real.toNNReal_coe]; exact h6)
    rw [Real.toNNReal_coe, Real.toNNReal_zero, gap_zero h, e0] at h7
    linarith [hβm.1]
  obtain ⟨p1, p2, p3, -⟩ := hP s h3 h4
  obtain ⟨b, hb⟩ := under hA hF hθ p2 (by linarith)
  refine ⟨b, ?_⟩
  have h6 := value_at hA (T := t) (y := z) (a := s) (NNReal.coe_le_coe.2 h4.le) (by rw [Real.toNNReal_coe]; exact p1)
  rw [h6, Real.toNNReal_coe, hb]

/-- **Part 3 of `FlankStep`.** -/
theorem markStep : MarkStep := by
  intro r h t y hN hI
  have hp := Real.pi_pos
  have hA := h.gen
  have hgap := gap_mem h hN
  have hy := h.low t y hN.2.1
  have hft : fullTurn = 2 * π := rfl
  have hx : r.oneGap t / fullTurn ∈ Ioo (0 : ℝ) 1 := by
    rw [hft]; exact ⟨div_pos hgap.1 (by linarith), (div_lt_one (by linarith)).2 hgap.2⟩
  have hxm : 2 * π * (r.oneGap t / fullTurn) = r.oneGap t := by rw [hft]; field_simp
  have hval : ∀ θ ∈ Ioc (r.oneGap t / fullTurn - 1) 0, ∃ v : ℝ, Lap.em r.W t θ = r.W 0 + 2 * π * v ∧ v ∈ Ioo (-1 : ℝ) 0 := fun θ hθ => by
    rcases hθ.2.eq_or_lt with e | hθ0
    · exact ⟨y, by rw [e, em_zero', tip_cv, hN.2.1], hy, hN.1⟩
    have h1 : r.W t + r.oneGap t < r.W t + 2 * π * (θ + 1) := by nlinarith [hθ.1]
    have h2 : r.W t + 2 * π * (θ + 1) < r.W t + 2 * π := by nlinarith
    have h3 : radialCoverInv r.W t ((r.W t + 2 * π * (θ + 1) : ℝ) : ℂ) = Lap.em r.W t θ + 2 * π := by
      have := em_int (T := t) hA (θ : ℂ) 1
      rw [← em_val]; push_cast at this ⊢; rw [this]; ring
    obtain ⟨b, hb⟩ := free_val h hN hI h1 h2
    have hv : Lap.em r.W t θ = r.W 0 + 2 * π * (((b - 2 * π - r.W 0) / (2 * π) : ℝ) : ℂ) := by
      rw [hb] at h3
      have h5 : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      push_cast; rw [mul_div_cancel₀ _ h5]; linear_combination -h3
    refine ⟨_, hv, ?_⟩
    rcases label_right hA (force h) h1 h2 with ⟨u, hu, e⟩ | ⟨x, x1, x2, e⟩
    · have h6 : cv r u = (((b - 2 * π - r.W 0) / (2 * π) : ℝ) : ℂ) := by
        have h7 : radialCoverTip r.W u = Lap.em r.W t θ := by rw [h3] at e; exact (add_right_cancel e).symm
        rw [tip_cv, hv] at h7
        exact mul_left_cancel₀ (show (2 * π : ℂ) ≠ 0 by simp [Real.pi_ne_zero]) (add_left_cancel h7)
      refine ⟨h.low u _ h6, ?_⟩
      -- `θ` is to the left of the tip, so by `back_order` its value is not to the right of `y`
      by_contra! h8
      have hbig : r.W 0 + 2 * π * y + 2 * π < b := by
        have : 0 ≤ b - 2 * π - r.W 0 := by
          by_contra! h9; exact absurd h8 (not_le.2 (div_neg_of_neg_of_pos h9 (by linarith)))
        nlinarith [hN.1]
      have h10 : radialCoverInv r.W t ((r.W t + 2 * π : ℝ) : ℂ) = ((r.W 0 + 2 * π * y + 2 * π : ℝ) : ℂ) := by
        have := em_int (T := t) hA 0 1
        rw [zero_add, show Lap.em r.W t 0 = radialCoverTip r.W t by simpa using em_zero' (r := r) (t := t), tip_cv, hN.2.1] at this
        rw [show r.W t + 2 * π = r.W t + 2 * π * (1 : ℝ) by ring, ← em_val]; push_cast at this ⊢; rw [this]; ring
      exact absurd (back_order hA h10 hb hbig) (not_lt.2 h2.le)
    · rw [hb] at e
      have e' : b = x := by exact_mod_cast e
      rw [gap_zero h] at x1
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  choose! ν hν using hval
  refine ⟨hx, ν, fun a ha b hb hab => ?_, hν⟩
  have va : ∀ θ ∈ Ioc (r.oneGap t / fullTurn - 1) 0, radialCoverInv r.W t ((r.W t + 2 * π * θ : ℝ) : ℂ) = ((r.W 0 + 2 * π * ν θ : ℝ) : ℂ) := fun θ hθ => by
    rw [← em_val, (hν θ hθ).1]; push_cast; rfl
  rcases lt_trichotomy (ν a) (ν b) with h1 | h1 | h1
  · exact h1
  · have h2 := hI (show 0 ≤ (a : ℂ).im by simp) (show 0 ≤ (b : ℂ).im by simp) (by rw [(hν a ha).1, (hν b hb).1, h1])
    exact absurd (Complex.ofReal_injective h2) hab.ne
  · have := back_order hA (va b hb) (va a ha) (by nlinarith)
    nlinarith

end IGBlueprint.Lib.N72_7Fin.Flk
