import IGBlueprint.Lib.N72_7FinKfaInj
import IGBlueprint.Lib.N72_7FinFlmAsm

/-!
# Node 72.7, `FlankA`: the free line right of a new real point, of one length

`right_real`: if the mark is at the tip `y` and `y - 1` is not visited, the accesses just to the right of the tip have real values. `bk_char`: a backward flow which does not meet the
driver is a characteristic. `one_len`: the flow of a free point `z > y₁` up to the visit of `y₁` bounds the length of the free line at all new points before from below.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep continuous_coverTip back_integral continuousOn_backcot)
open IGBlueprint.Lib.N47_2Fin (IsChar cont_real)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont em_int)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order)
open IGBlueprint.Lib.N64_7Fin (label_right)
open IGBlueprint.Lib.N72_7Fin.Flk (Dense tip_cv full_ne em_val em_zero' under)
open IGBlueprint.Lib.N72_7Fin.Fkr (LanP FlankAt)

variable {r : Radial} {t : ℝ≥0} {y z v : ℝ}

theorem em_real (hA : AllGen r.W) : Continuous fun θ : ℝ => N72_3Fin.Lap.em r.W t θ :=
  continuousOn_univ.1 ((em_cont (T := t) hA).comp Complex.continuous_ofReal.continuousOn fun θ _ => by simp)

/-- **Accesses just to the right of the tip have real values.** -/
theorem right_real (h : Bas r) (hg : r.oneGap t = 0) (hy : cv r t = y) (hno : ∀ u ≤ t, cv r u ≠ ((y - 1 : ℝ) : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ₀ ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioc 0 θ₀, ∃ v ∈ Ico y (y + ε), v < 1 ∧ radialCoverInv r.W t ((r.W t + 2 * π * θ : ℝ) : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hc : IsClosed ((fun z : ℂ => z + 2 * π) '' (radialCoverTip r.W '' Icc 0 t)) :=
    ((isCompact_Icc.image (continuous_coverTip hA)).image (by fun_prop)).isClosed
  have h0 : N72_3Fin.Lap.em r.W t ((0 : ℝ) : ℂ) ∉ (fun z : ℂ => z + 2 * π) '' (radialCoverTip r.W '' Icc 0 t) := by
    rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
    rw [em_zero'] at e
    have e : radialCoverTip r.W u + 2 * π = radialCoverTip r.W t := e
    rw [tip_cv, tip_cv, hy] at e
    refine hno u hu.2 ?_
    have h2 : (2 * π : ℂ) * cv r u = 2 * π * ((y - 1 : ℝ) : ℂ) := by push_cast; linear_combination e
    exact mul_left_cancel₀ tpi_ne h2
  have h1 : ∀ᶠ θ : ℝ in 𝓝 0, N72_3Fin.Lap.em r.W t θ ∉ (fun z : ℂ => z + 2 * π) '' (radialCoverTip r.W '' Icc 0 t) :=
    (em_real hA).continuousAt.eventually (hc.isOpen_compl.mem_nhds h0)
  have h2 : ∀ᶠ θ : ℝ in 𝓝 0, (N72_3Fin.Lap.em r.W t θ).re < r.W 0 + 2 * π * (y + ε) := by
    refine (Complex.continuous_re.comp (em_real hA)).continuousAt.eventually_lt continuousAt_const ?_
    show (N72_3Fin.Lap.em r.W t ((0 : ℝ) : ℂ)).re < _
    rw [em_zero', tip_cv, hy, show (r.W 0 + 2 * π * y : ℂ) = ((r.W 0 + 2 * π * y : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    nlinarith
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨min (δ / 2) (1 / 2), ⟨lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, fun θ hθ => ?_⟩
  have hθ1 : θ ≤ 1 / 2 := hθ.2.trans (min_le_right _ _)
  obtain ⟨b1, b2⟩ := hb (y := θ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]; linarith [hθ.2.trans (min_le_left _ _)])
  rw [em_val] at b1 b2
  rcases label_right hA (force h) (t := t) (y := r.W t + 2 * π * θ) (by rw [hg]; nlinarith [hθ.1]) (by nlinarith) with ⟨u, hu, e⟩ | ⟨x, x1, x2, e⟩
  · exact (b1 ⟨_, ⟨u, ⟨bot_le, hu⟩, rfl⟩, e.symm⟩).elim
  · have hx : r.W 0 + 2 * π * ((x - r.W 0) / (2 * π)) = x := by field_simp; ring
    refine ⟨(x - r.W 0) / (2 * π), ⟨?_, ?_⟩, ?_, by rw [hx, e]⟩
    · by_contra! hlt
      have := back_order hA e (tip_val hA hy) (by rw [div_lt_iff₀ (by linarith)] at hlt; linarith)
      nlinarith [hθ.1]
    · rw [e, Complex.ofReal_re] at b2
      rw [div_lt_iff₀ (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith

/-- **A backward flow which does not meet the driver is a characteristic.** -/
theorem bk_char (hA : AllGen r.W) (hv : radialCoverInv r.W t (z : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ))
    (hin : ∀ u ∈ Icc (0 : ℝ) t, bk r t z u - r.W u.toNNReal ∈ Ioo 0 (2 * π)) : IsChar r.W 0 t (bk r t z) := by
  have hc := continuousOn_backcot hA t z (a := 0) (b := t) le_rfl hin
  have hint : ∀ u ∈ Icc (0 : ℝ) t, bk r t z u = bk r t z 0 + ∫ w in (0 : ℝ)..u, Real.cot ((bk r t z w - r.W w.toNNReal) / 2) := fun u hu => by
    have := back_integral hA t z le_rfl hu.1 hu.2 (fun w hw => by
      rw [(bk_real hA hv (Real.toNNReal_le_iff_le_coe.2 (hw.2.trans hu.2))).1]; simp) fun w hw => hin w ⟨hw.1, hw.2.trans hu.2⟩
    unfold bk; rw [this]; ring
  exact fun u hu => ⟨((SW.hasDerivWithinAt_integral_Icc hc hu).const_add _).congr_of_mem hint hu, hin u hu⟩

/-- **One length of the free line** at all new points up to the visit of `y₁`. -/
theorem one_len (h : Bas r) (hD : Dense r) {t₁ : ℝ≥0} {y₁ : ℝ} (hN : Neu r t₁ y₁) (hR : ∀ u ≤ t₁, ∀ y' : ℝ, cv r u = y' → y₁ - 1 ≤ y' ∧ y' ≤ y₁) :
    ∃ l > 0, ∀ t ≤ t₁, ∀ y, Neu r t y → FlankAt r t l := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hno : ∀ u ≤ t₁, cv r u ≠ ((y₁ - 1 : ℝ) : ℂ) := fun u hu e => by
    rcases hu.eq_or_lt with rfl | hu
    · rw [hN.val] at e; have : y₁ = y₁ - 1 := by exact_mod_cast e
      linarith
    · exact hN.new u hu (-1) (by rw [e]; push_cast; ring)
  -- the path keeps away from `y₁ - 1`
  have hcv : Continuous (cv r) := ((continuous_coverTip hA).sub continuous_const).div_const _
  have hK : IsClosed (cv r '' Icc 0 t₁) := (isCompact_Icc.image hcv).isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl ((y₁ - 1 : ℝ) : ℂ) (by rintro ⟨u, hu, e⟩; exact hno u hu.2 e)
  obtain ⟨θ₀, h0, h1⟩ := right_real h (gap_eq_zero h hN) hN.val hno hε
  obtain ⟨z, hz, hz1, hzv⟩ := h1 θ₀ ⟨h0.1, le_rfl⟩
  have hzy : y₁ < z := lt_of_le_of_ne hz.1 fun e => by
    have h2 := inj_at h hD hN (show 0 ≤ ((0 : ℝ) : ℂ).im by simp) (show 0 ≤ (θ₀ : ℂ).im by simp) (by rw [em_val θ₀, hzv, em_val 0, ← e, mul_zero, add_zero, tip_val hA hN.val])
    exact h0.1.ne (Complex.ofReal_injective h2)
  have hzn : ∀ u : ℝ≥0, (u : ℝ) ≤ t₁ → ∀ n : ℤ, cv r u ≠ ((z + n : ℝ) : ℂ) := fun u hu n e => by
    have hu' : u ≤ t₁ := NNReal.coe_le_coe.1 hu
    obtain ⟨c1, c2⟩ := hR u hu' _ e
    have hn : n = -1 := by
      have a1 : (n : ℝ) < 0 := by linarith
      have a2 : (-2 : ℝ) < n := by linarith [hN.mem.1]
      have a1' : n < 0 := by exact_mod_cast a1
      have a2' : -2 < n := by exact_mod_cast a2
      omega
    subst hn
    refine hb (a := cv r u) ?_ ⟨u, ⟨bot_le, hu'⟩, rfl⟩
    rw [e, Metric.mem_ball, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_lt]
    push_cast; constructor <;> linarith [hz.2]
  set a : ℝ := r.W t₁ + 2 * π * θ₀ with ha
  have hin := bk_in hA hzv ⟨hN.mem.1.trans hzy, hz1⟩ le_rfl hzn
  have hch := bk_char hA hzv hin
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 t₁.2) (bk_cont hA (t := t₁) (z := a) le_rfl)
  refine ⟨(bk r t₁ a x₀ - r.W x₀.toNNReal) / (2 * π), div_pos (hin x₀ hx₀).1 (by linarith), fun t ht y hNt => ?_⟩
  have htI : (t : ℝ) ∈ Icc (0 : ℝ) t₁ := ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  have hl : bk r t₁ a x₀ - r.W x₀.toNNReal ≤ bk r t₁ a t - r.W t := by
    have := hmin htI
    have h2 : bk r t₁ a x₀ - r.W x₀.toNNReal ≤ bk r t₁ a t - r.W (t : ℝ).toNNReal := this
    rwa [Real.toNNReal_coe] at h2
  have hg := gap_eq_zero h hNt
  have hI := inj_at h hD hNt
  have hE : ∀ ζ : ℂ, Fnr.Et r t (pt ζ) = pt ((N72_3Fin.Lap.em r.W t ζ - r.W 0) / fullTurn) := fun ζ => by
    unfold Fnr.Et; rw [ite_eq_right (show pt ζ ≠ pole from OnePoint.coe_ne_infty _), N59_2Fin.value_pt]
  have hval : ∀ θ ∈ Ico 0 ((bk r t₁ a x₀ - r.W x₀.toNNReal) / (2 * π)), ∃ v ∈ Ioo (0 : ℝ) 1,
      radialCoverInv r.W t ((r.W t + 2 * π * θ : ℝ) : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ) := fun θ hθ => by
    rcases hθ.1.eq_or_lt with e | hθ0
    · exact ⟨y, hNt.mem, by rw [← e, mul_zero, add_zero, tip_val hA hNt.val]⟩
    have h3 : 2 * π * θ < bk r t₁ a x₀ - r.W x₀.toNNReal := by have := hθ.2; rw [lt_div_iff₀ (by linarith)] at this; linarith
    have h4 : r.W t + 2 * π * θ < bk r t₁ a t := by linarith
    obtain ⟨b, hb⟩ := under hA (force h) (hch.mono le_rfl htI.2) (y := r.W t + 2 * π * θ) (by rw [hg]; nlinarith) h4
    have hx : r.W 0 + 2 * π * ((b - r.W 0) / (2 * π)) = b := by field_simp; ring
    refine ⟨(b - r.W 0) / (2 * π), ⟨div_pos ?_ (by linarith), (div_lt_one (by linarith)).2 ?_⟩, by rw [hx, hb]⟩
    · by_contra! h5
      have := back_order hA hb (tip_val hA hNt.val) (by nlinarith [hNt.mem.1])
      nlinarith
    · by_contra! h5
      have := back_order hA (bk_real hA hzv ht).2 hb (by nlinarith)
      linarith
  choose! ν hν hνv using hval
  refine ⟨hg, ?_, ν, fun θ hθ θ' hθ' hlt => ?_, fun θ hθ => ⟨?_, hν θ hθ⟩⟩
  · rintro _ ⟨ζ, rfl, hζ⟩ _ ⟨ξ, rfl, hξ⟩ e
    rw [hE, hE] at e
    rw [hI hζ hξ (sub_left_inj.1 ((div_left_inj' full_ne).1 (OnePoint.coe_injective e)))]
  · rcases lt_trichotomy (ν θ) (ν θ') with h1 | h1 | h1
    · exact h1
    · have h2 := hI (show 0 ≤ (θ : ℂ).im by simp) (show 0 ≤ (θ' : ℂ).im by simp) (by rw [em_val, em_val, hνv θ hθ, hνv θ' hθ', h1])
      exact absurd (Complex.ofReal_injective h2) hlt.ne
    · have := back_order hA (hνv θ' hθ') (hνv θ hθ) (by nlinarith)
      nlinarith
  · show Fnr.Et r t (pt (θ : ℂ)) = pt ((ν θ : ℝ) : ℂ)
    rw [hE, em_val, hνv θ hθ]
    congr 1
    rw [div_eq_iff full_ne]; unfold fullTurn; push_cast; ring

end IGBlueprint.Lib.N72_7Fin.Kfa
