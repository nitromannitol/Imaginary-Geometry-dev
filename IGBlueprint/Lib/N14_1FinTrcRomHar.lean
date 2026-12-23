import IGBlueprint.Lib.N14_1FinTrcRomCir
import LQGMetric.Dimension.GMCMomentPosGreen

/-!
# Node 14.1, room at a tip: Harnack chains

* `har`: all holomorphic maps of an open connected set `O` into the half-plane have comparable values on a compact subset of `O`.
* `con`: a holomorphic map of the half-plane into itself contracts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N14_1FinTrcRom
open QuantumZipper (H)

/-- One step in a disk. -/
theorem har_step {f : ℂ → ℂ} {p q : ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball p R)) (hm : ∀ z ∈ ball p R, 0 < (f z).im)
    (hq : ‖q - p‖ ≤ R / 5) : ‖f q - f p‖ ≤ (f p).im / 2 := by
  have hp : 0 < (f p).im := hm p (mem_ball_self hR)
  set G : ℂ → ℂ := fun ζ => (f (p + R * ζ) - f p) / (f (p + R * ζ) - conj (f p)) with hG
  have hin : ∀ ζ ∈ ball (0 : ℂ) 1, p + R * ζ ∈ ball p R := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  have hne : ∀ ζ ∈ ball (0 : ℂ) 1, f (p + R * ζ) - conj (f p) ≠ 0 := fun ζ hζ h => by
    have := congrArg Complex.im h
    rw [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith [hm _ (hin ζ hζ)]
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun ζ : ℂ => f (p + R * ζ)) (ball 0 1) := hd.comp (by fun_prop) hin
    exact (h1.sub_const _).div (h1.sub_const _) hne
  have hGm : MapsTo G (ball 0 1) (ball 0 1) := fun ζ hζ => by
    rw [mem_ball_zero_iff, hG]
    show ‖_ / _‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne ζ hζ))]
    have h1 := hm _ (hin ζ hζ)
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_pos h1 hp]
  have hG0 : G 0 = 0 := by simp [hG]
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hζn : ‖(q - p) / R‖ ≤ 1 / 5 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]; linarith
  have hζ : (q - p) / R ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hS := (Complex.norm_le_norm_of_mapsTo_ball hGd (hGm.mono_right ball_subset_closedBall) hG0 (mem_ball_zero_iff.1 hζ)).trans hζn
  have e : p + R * ((q - p) / R) = q := by field_simp; ring
  have hne' := hne _ hζ
  simp only [hG] at hS
  rw [e] at hS hne'
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hne')] at hS
  have h2 : ‖f q - conj (f p)‖ ≤ ‖f q - f p‖ + 2 * (f p).im := by
    have h3 : ‖f p - conj (f p)‖ = 2 * (f p).im := by
      rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc _ = ‖(f q - f p) + (f p - conj (f p))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by rw [h3])
  linarith

/-- The two values are comparable, for all maps of `O` into the half-plane. -/
def Cmpb (O : Set ℂ) (C : ℝ) (p q : ℂ) : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f O → (∀ z ∈ O, 0 < (f z).im) →
  ‖f p - f q‖ ≤ C * (f q).im ∧ (f p).im ≤ C * (f q).im ∧ (f q).im ≤ C * (f p).im

variable {O : Set ℂ} {C C' : ℝ} {p q r : ℂ}

theorem Cmpb.symm (hq : q ∈ O) (hp : p ∈ O) (hC : 0 ≤ C) (h : Cmpb O C p q) : Cmpb O (C * C) q p ∧ Cmpb O C q p ∨ Cmpb O (C * C + C) q p :=
  .inr fun f h1 h2 => by
    obtain ⟨a, b, c⟩ := h f h1 h2
    have i1 := h2 p hp
    have i2 := h2 q hq
    have i3 := mul_nonneg hC i1.le
    have i4 := mul_le_mul_of_nonneg_left c hC
    have i5 := mul_nonneg (mul_nonneg hC hC) i1.le
    have i6 : C * (f p).im ≤ (C * C + C) * (f p).im := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_sub_rev]; nlinarith
    · linarith
    · nlinarith [mul_nonneg hC i2.le, mul_nonneg (mul_nonneg hC hC) i2.le]

theorem Cmpb.trans (hp : p ∈ O) (hq : q ∈ O) (hr : r ∈ O) (hC : 0 ≤ C) (hC' : 0 ≤ C') (h : Cmpb O C p q) (h' : Cmpb O C' q r) :
    Cmpb O (C * C' + C') p r := fun f h1 h2 => by
  obtain ⟨a, b, c⟩ := h f h1 h2
  obtain ⟨a', b', c'⟩ := h' f h1 h2
  have i1 := (h2 p hp).le
  have i2 := (h2 q hq).le
  have i3 := (h2 r hr).le
  have j1 := mul_le_mul_of_nonneg_left b' hC
  have j2 := mul_le_mul_of_nonneg_left c hC'
  have j3 := mul_nonneg hC' i3
  have j4 := mul_nonneg hC' i1
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ ‖f p - f q‖ + ‖f q - f r‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by nlinarith
  · nlinarith
  · nlinarith

theorem cmpb_near {R : ℝ} (hR : 0 < R) (hb : ball p R ⊆ O) (hq : ‖q - p‖ ≤ R / 5) : Cmpb O 2 q p := fun f h1 h2 => by
  have h := har_step hR (h1.mono hb) (fun z hz => h2 z (hb hz)) hq
  have hp := h2 p (hb (mem_ball_self hR))
  have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h))
  rw [Complex.sub_im] at h3
  exact ⟨by linarith, by linarith [h3.2], by linarith [h3.1]⟩

/-- **Harnack chains.** -/
theorem har (hO : IsOpen O) (hc : IsPreconnected O) {K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ K, ∀ q ∈ K, Cmpb O C p q := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, le_rfl, fun p hp => absurd hp (notMem_empty p)⟩
  have hp0 := hKO hp₀
  have mono : ∀ {C C' p q}, p ∈ O → q ∈ O → C ≤ C' → Cmpb O C p q → Cmpb O C' p q := fun hp hq hle h f h1 h2 => by
    obtain ⟨a, b, c⟩ := h f h1 h2
    have i1 := mul_le_mul_of_nonneg_right hle (h2 _ hp).le
    have i2 := mul_le_mul_of_nonneg_right hle (h2 _ hq).le
    exact ⟨a.trans i2, b.trans i2, c.trans i1⟩
  have sy : ∀ {C p q}, p ∈ O → q ∈ O → 0 ≤ C → Cmpb O C p q → Cmpb O (C * C + C) q p := fun {C p q} hp hq hC h => by
    rcases h.symm hq hp hC with h | h
    · exact mono hq hp (by nlinarith) h.1
    · exact h
  have near : ∀ p ∈ O, ∃ ρ > 0, ball p ρ ⊆ O ∧ ∀ q ∈ ball p ρ, Cmpb O 2 q p := fun p hp => by
    obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.1 hO p hp
    refine ⟨R / 5, by positivity, (ball_subset_ball (by linarith)).trans hb, fun q hq => cmpb_near hR hb ?_⟩
    rw [mem_ball, dist_eq_norm] at hq; exact hq.le
  -- all points of `O` are comparable to `p₀`
  have hall : ∀ q ∈ O, ∃ C : ℝ, 1 ≤ C ∧ Cmpb O C q p₀ := by
    set S : Set ℂ := {q | q ∈ O ∧ ∃ C : ℝ, 1 ≤ C ∧ Cmpb O C q p₀}
    set T : Set ℂ := {q | q ∈ O ∧ ¬ ∃ C : ℝ, 1 ≤ C ∧ Cmpb O C q p₀}
    have hS : IsOpen S := Metric.isOpen_iff.2 fun q hq => by
      obtain ⟨ρ, hρ, hb, h⟩ := near q hq.1
      obtain ⟨C, hC, h2⟩ := hq.2
      exact ⟨ρ, hρ, fun q' hq' => ⟨hb hq', 2 * C + C, by linarith, (h q' hq').trans (hb hq') hq.1 hp0 (by norm_num) (by linarith) h2⟩⟩
    have hT : IsOpen T := Metric.isOpen_iff.2 fun q hq => by
      obtain ⟨ρ, hρ, hb, h⟩ := near q hq.1
      refine ⟨ρ, hρ, fun q' hq' => ⟨hb hq', fun ⟨C, hC, h2⟩ => hq.2 ⟨(2 * 2 + 2) * C + C, by linarith, ?_⟩⟩⟩
      exact (sy (hb hq') hq.1 (by norm_num) (h q' hq')).trans hq.1 (hb hq') hp0 (by norm_num) (by linarith) h2
    intro q hq
    by_contra hn
    have hself : p₀ ∈ S := ⟨hp0, 1, le_rfl, fun f _ h2 => by
      have := h2 p₀ hp0; rw [sub_self, norm_zero, one_mul]; exact ⟨this.le, le_rfl, le_rfl⟩⟩
    obtain ⟨x, -, hx, hx'⟩ := hc S T hS hT (fun x hx => by by_cases h : ∃ C : ℝ, 1 ≤ C ∧ Cmpb O C x p₀; exacts [.inl ⟨hx, h⟩, .inr ⟨hx, h⟩])
      ⟨p₀, hp0, hself⟩ ⟨q, hq, hq, hn⟩
    exact hx'.2 hx.2
  -- uniformly on the compact set
  have hun : ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∈ K, Cmpb O C q p₀ := by
    refine hK.induction_on (p := fun S => ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∈ S ∩ O, Cmpb O C q p₀) ⟨1, le_rfl, fun q hq => absurd hq.1 (notMem_empty q)⟩
      (fun S S' h ⟨C, a, b⟩ => ⟨C, a, fun q hq => b q ⟨h hq.1, hq.2⟩⟩) (fun S S' ⟨C, a, b⟩ ⟨C', a', b'⟩ => ⟨max C C', a.trans (le_max_left _ _),
        fun q hq => hq.1.elim (fun h => mono hq.2 hp0 (le_max_left _ _) (b q ⟨h, hq.2⟩)) fun h => mono hq.2 hp0 (le_max_right _ _) (b' q ⟨h, hq.2⟩)⟩)
      (fun q hq => ?_) |> fun ⟨C, a, b⟩ => ⟨C, a, fun q hq => b q ⟨hq, hKO hq⟩⟩
    obtain ⟨ρ, hρ, hb, h⟩ := near q (hKO hq)
    obtain ⟨C, hC, h2⟩ := hall q (hKO hq)
    exact ⟨ball q ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hρ), 2 * C + C, by linarith, fun q' hq' =>
      (h q' hq'.1).trans hq'.2 (hKO hq) hp0 (by norm_num) (by linarith) h2⟩
  obtain ⟨C, hC, h⟩ := hun
  exact ⟨C * (C * C + C) + (C * C + C), by nlinarith [mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ C)], fun p hp q hq =>
    (h p hp).trans (hKO hp) hp0 (hKO hq) (by linarith) (by nlinarith) (sy (hKO hq) hp0 (by linarith) (h q hq))⟩

/-- **Contraction.** -/
theorem con {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hm : MapsTo Φ H H) {z z' : ℂ} {η : ℝ} (hη : η ≤ 1 / 2) (hz : 0 < z.im)
    (h : ‖z' - z‖ ≤ η * z.im) : 0 < z'.im ∧ ‖Φ z' - Φ z‖ ≤ 4 * η * (Φ z).im := by
  have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h)).1
  rw [Complex.sub_im] at h1
  have hz' : 0 < z'.im := by nlinarith
  have hη0 : 0 ≤ η := by by_contra hn; have := (norm_nonneg _).trans h; nlinarith
  have hΦ : 0 < (Φ z).im := hm hz
  refine ⟨hz', ?_⟩
  have h2 := LQGMetric.GMCPos.pseudoHyp_le hd hm (a := z) (u := z') hz hz'
  have h3 : z.im ≤ ‖z' - conj z‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.conj_im]
    exact le_trans (by linarith) (le_abs_self _)
  have h4 : ‖Φ z' - conj (Φ z)‖ ≤ ‖Φ z' - Φ z‖ + 2 * (Φ z).im := by
    have h3 : ‖Φ z - conj (Φ z)‖ = 2 * (Φ z).im := by
      rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc _ = ‖(Φ z' - Φ z) + (Φ z - conj (Φ z))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by rw [h3])
  set d := ‖Φ z' - Φ z‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have h5 : d * z.im ≤ η * z.im * (d + 2 * (Φ z).im) :=
    (mul_le_mul_of_nonneg_left h3 hd0).trans (h2.trans (mul_le_mul h h4 (norm_nonneg _) (by positivity)))
  have h6 : d ≤ η * (d + 2 * (Φ z).im) := by
    by_contra hn
    have := mul_lt_mul_of_pos_right (not_le.1 hn) hz
    linarith
  nlinarith

end IGBlueprint.Lib.N14_1FinTrcRom
