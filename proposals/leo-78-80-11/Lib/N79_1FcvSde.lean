import IGBlueprint.Lib.N79_1FcvBnk

/-!
# `HeightStep` of 79.1, part 7: the two banks of the second line

On the lower bank of the path the times of birth decrease along the circle, on the upper bank they increase. By `Arc.left` and `Arc.right` of 29.7 the limits of `GG` lie on
the bank of the second line after its tip, or before its tip and one turn higher. So the mean of the second line has the limits `λ` or `-λ` with the turn (`line_low`,
`line_high`), and the word of the path has the same limits (`word_low`, `word_high`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fbi
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip)
open IGBlueprint.Lib.N79_1Fsl (Along)

variable {p : PairParameters} {v : ℝ} {k : Smp p} {r : Radial} {T : ℝ≥0 → ℝ} {n : ℤ} {t : ℝ≥0} {a : ℝ}

/-- The part of the mean of the second line with a limit on the banks. -/
def lpt (p : PairParameters) (k : Smp p) (a : ℝ) (y : ℂ) : ℝ :=
  ((two p k).lifted (ps p).ρ a).harmonic (ps p).q (ps p).C (cexp (I * y)) + slo p * y.re

theorem lpt_right (hp : p.good) (hg : (two p k).generated) {θ : ℝ} (h : θ + (two p k).U a ∈ Ioo 0 (2 * π - (two p k).X a)) :
    Tendsto (lpt p k a) (𝓝 (θ : ℂ)) (𝓝 (lam p.q + π * chi p.q / 2)) := by
  have hX := N29_6Fin.X_mem hg a
  have h1 := N29_8Fin.mean_limit (e := two p k) (ps_good hp) a (θ := θ) (i := 0) (Or.inl rfl)
    ⟨by linarith [h.1], by linarith [h.2, hX.1]⟩ ⟨by unfold PlaneRay.V; linarith [h.1, hX.1], by unfold PlaneRay.V; linarith [h.2]⟩
  have h2 := h1.add_const (π * (ps p).σ / 2)
  have hb : (ps p).b = 0 := rfl
  have e : (ps p).q = p.q := rfl
  have e' : (ps p).σ = chi p.q := rfl
  rw [e, e', mul_zero, sub_zero, mul_one] at h2
  refine h2.congr fun y => ?_
  rw [hb]; unfold lpt slo; rw [e, e']; ring

theorem lpt_left (hp : p.good) (hg : (two p k).generated) {θ : ℝ} (h : θ + (two p k).U a ∈ Ioo (-(two p k).X a) 0) :
    Tendsto (lpt p k a) (𝓝 (θ : ℂ)) (𝓝 (-lam p.q + π * chi p.q / 2)) := by
  have hX := N29_6Fin.X_mem hg a
  have h1 := N29_8Fin.mean_limit (e := two p k) (ps_good hp) a (θ := θ) (i := 1) (Or.inr rfl)
    ⟨by linarith [h.1, hX.2], by linarith [h.2]⟩ ⟨by unfold PlaneRay.V; linarith [h.1], by unfold PlaneRay.V; linarith [h.2, hX.2]⟩
  have h2 := h1.add_const (π * (ps p).σ / 2)
  have hb : (ps p).b = 0 := rfl
  have e : (ps p).q = p.q := rfl
  have e' : (ps p).σ = chi p.q := rfl
  rw [e, e', show lam p.q * (1 - 2 * 1) = -lam p.q by ring] at h2
  refine h2.congr fun y => ?_
  rw [hb]; unfold lpt slo; rw [e, e']; ring

/-- One turn adds `r`. -/
theorem lpt_turn (y : ℂ) : lpt p k a (y - 2 * π) = lpt p k a y - (ps p).r := by
  have h1 := exp_period (y - 2 * π) 1
  rw [show y - 2 * π + 2 * π * ((1 : ℤ) : ℂ) = y by push_cast; ring] at h1
  have e : (y - 2 * π).re = y.re - 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.sub_re, Complex.ofReal_re]
  unfold lpt
  rw [h1, e, slo_eq]
  have := Real.pi_pos
  field_simp
  ring

section
variable (h : Along p v k r T n)
include h

/-- The arc of the second line which belongs to a piece of a bank. -/
theorem arc_of {ρ θ : ℝ} {y : ℝ → ℝ} {S : ℝ → ℝ≥0} {m : ℤ} (hS0 : ∀ x ∈ Ioo (θ - ρ) (θ + ρ), 0 < S x) (hSc : ContinuousOn S (Ioo (θ - ρ) (θ + ρ)))
    (hSi : InjOn S (Ioo (θ - ρ) (θ + ρ))) (hyc : ContinuousOn y (Ioo (θ - ρ) (θ + ρ))) (hym : StrictMonoOn y (Ioo (θ - ρ) (θ + ρ)))
    (hv : ∀ x ∈ Ioo (θ - ρ) (θ + ρ), T (S x) ≤ a ∧ Vis (two p k) a (y x : ℂ) ∧ Psi (two p k) a (y x : ℂ) = deck (-m) ((two p k).tipLog (T (S x)))) :
    Arc (two p k) a (1 - m) (θ - ρ) (θ + ρ) (fun x => y x - 2 * π * (1 : ℤ)) (fun x => T (S x)) where
  pos := hyc.sub continuousOn_const
  mono := fun x hx x' hx' hlt => sub_lt_sub_right (hym hx hx' hlt) _
  time := h.cont.comp hSc fun x hx => hS0 x hx
  inj := fun x hx x' hx' he => hSi hx hx' (h.mono.injOn (hS0 x hx) (hS0 x' hx') he)
  le := fun x hx => (hv x hx).1
  vis := fun x hx => vis_shift (hv x hx).2.1 1
  val := fun x hx => by rw [psi_shift, (hv x hx).2.2, deck_deck, ← sub_eq_add_neg]

/-- The births on a piece of a bank are different. -/
theorem births_inj {ρ θ : ℝ} {y : ℝ → ℝ} {S : ℝ → ℝ≥0} {m : ℤ} (hm : MonotoneOn S (Ioo (θ - ρ) (θ + ρ)) ∨ AntitoneOn S (Ioo (θ - ρ) (θ + ρ)))
    (hyc : ContinuousOn y (Ioo (θ - ρ) (θ + ρ))) (hym : StrictMonoOn y (Ioo (θ - ρ) (θ + ρ)))
    (hv : ∀ x ∈ Ioo (θ - ρ) (θ + ρ), T (S x) ≤ a ∧ Vis (two p k) a (y x : ℂ) ∧ Psi (two p k) a (y x : ℂ) = deck (-m) ((two p k).tipLog (T (S x)))) :
    InjOn S (Ioo (θ - ρ) (θ + ρ)) := by
  have key : ∀ x ∈ Ioo (θ - ρ) (θ + ρ), ∀ x' ∈ Ioo (θ - ρ) (θ + ρ), x < x' → S x ≠ S x' := fun x hx x' hx' hlt he => by
    have hI : Icc x x' ⊆ Ioo (θ - ρ) (θ + ρ) := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hx'.2⟩
    refine not_const_at (s := a) h.two.gen (hym hx hx' hlt) (deck (-m) ((two p k).tipLog (T (S x)))) fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hlt.le (hyc.mono hI) (Ioo_subset_Icc_self hw)
    have hzS : S z = S x := by
      rcases hm with hm | hm
      · exact le_antisymm (he ▸ hm (hI hz) hx' hz.2) (hm hx (hI hz) hz.1)
      · exact le_antisymm (hm hx (hI hz) hz.1) (he ▸ hm (hI hz) hx' hz.2)
    obtain ⟨-, a2, a3⟩ := hv z (hI hz)
    exact ⟨a2, by rw [a3, hzS]⟩
  intro x hx x' hx' he
  rcases lt_trichotomy x x' with h1 | h1 | h1
  · exact absurd he (key x hx x' hx' h1)
  · exact h1
  · exact absurd he.symm (key x' hx' x hx h1)

/-- **The mean of the second line on the lower bank.** -/
theorem line_low (hp : p.good) (ho : Out p v k r t a) {B : Set ℝ} (hBo : IsOpen B) {S : ℝ → ℝ≥0}
    (hS : ∀ x ∈ B, 0 < S x ∧ S x < t ∧ radialCoverInv r.W t (x : ℂ) = radialCoverTip r.W (S x) + 2 * π * ((0 : ℤ) : ℂ)) (hm : AntitoneOn S B)
    {θ : ℝ} (hθ : θ ∈ B) (ha : T (S θ) < a) :
    Tendsto (fun x => lpt p k a (GG p v k r t n a x)) (𝓝[H] (θ : ℂ)) (𝓝 (lam p.q + π * chi p.q / 2)) ∧ Tendsto (argA p v k r t n a) (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  obtain ⟨ρ, hρ, y, d1, d2, d3, d4, d5, d6, d7⟩ := bank_data h ho hBo hS hθ ha
  have hi := births_inj h (Or.inr (hm.mono d1)) d3 d4 d5
  have hθI : θ ∈ Ioo (θ - ρ) (θ + ρ) := ⟨by linarith, by linarith⟩
  have A := arc_of h (fun x hx => (hS x (d1 hx)).1) d2 hi d3 d4 d5
  have hs : StrictAntiOn (fun x => T (S x)) (Ioo (θ - ρ) (θ + ρ)) := fun x hx x' hx' hlt =>
    h.mono (hS _ (d1 hx')).1 (hS _ (d1 hx)).1 (lt_of_le_of_ne (hm (d1 hx) (d1 hx') hlt.le) fun he => hlt.ne' (hi hx' hx he))
  have h1 := A.left h.two hs hθI
  simp only [Int.cast_one, mul_one] at h1
  refine ⟨(lpt_right hp h.two.gen ⟨by linarith [h1.1], ?_⟩).comp d6, d7⟩
  have := h1.2
  unfold PlaneRay.V at this
  linarith

/-- **The mean of the second line on the upper bank.** -/
theorem line_high (hp : p.good) (ho : Out p v k r t a) {B : Set ℝ} (hBo : IsOpen B) {S : ℝ → ℝ≥0}
    (hS : ∀ x ∈ B, 0 < S x ∧ S x < t ∧ radialCoverInv r.W t (x : ℂ) = radialCoverTip r.W (S x) + 2 * π * ((1 : ℤ) : ℂ)) (hm : MonotoneOn S B)
    {θ : ℝ} (hθ : θ ∈ B) (ha : T (S θ) < a) :
    Tendsto (fun x => lpt p k a (GG p v k r t n a x)) (𝓝[H] (θ : ℂ)) (𝓝 (-lam p.q + π * chi p.q / 2 + (ps p).r)) ∧
      Tendsto (argA p v k r t n a) (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  obtain ⟨ρ, hρ, y, d1, d2, d3, d4, d5, d6, d7⟩ := bank_data h ho hBo hS hθ ha
  have hi := births_inj h (Or.inl (hm.mono d1)) d3 d4 d5
  have hθI : θ ∈ Ioo (θ - ρ) (θ + ρ) := ⟨by linarith, by linarith⟩
  have A := arc_of h (fun x hx => (hS x (d1 hx)).1) d2 hi d3 d4 d5
  have hs : StrictMonoOn (fun x => T (S x)) (Ioo (θ - ρ) (θ + ρ)) := fun x hx x' hx' hlt =>
    h.mono (hS _ (d1 hx)).1 (hS _ (d1 hx')).1 (lt_of_le_of_ne (hm (d1 hx) (d1 hx') hlt.le) fun he => hlt.ne (hi hx hx' he))
  have h1 := A.right h.two hs hθI
  simp only [Int.cast_one, mul_one] at h1
  have h2 := h1.1
  unfold PlaneRay.V at h2
  have h3 := lpt_left hp h.two.gen (a := a) (θ := y θ - 2 * π) ⟨by linarith, by linarith [h1.2]⟩
  have h4 : Tendsto (fun x => GG p v k r t n a x - 2 * π) (𝓝[H] (θ : ℂ)) (𝓝 ((y θ - 2 * π : ℝ) : ℂ)) := by
    have := d6.sub_const (2 * π : ℂ)
    push_cast; exact this
  refine ⟨((h3.comp h4).add_const (ps p).r).congr fun x => ?_, d7⟩
  simp only [Function.comp_apply]
  rw [lpt_turn]; ring

end

/-! ### The word of the path -/

/-- The boundary value of the word, from the numbers of turns. -/
theorem val_of {q : ℝ} (hq : 0 < q) (C : ℝ) {a b c d α β x : ℝ} (nb nc nd : ℤ) (ha : x - a ∈ Ioo (2 * π * ((0 : ℤ) : ℝ)) (2 * π * (((0 : ℤ) : ℝ) + 1)))
    (hb : x - b ∈ Ioo (2 * π * nb) (2 * π * (nb + 1))) (hc : x - c ∈ Ioo (2 * π * nc) (2 * π * (nc + 1))) (hd : x - d ∈ Ioo (2 * π * nd) (2 * π * (nd + 1))) :
    Tendsto (fun z : ℂ => (wrd a b c d α β).harmonic q C (cexp (I * z)) + (2 + (α + 2 + β)) / (2 * Real.sqrt q) * z.re) (𝓝 (x : ℂ))
      (𝓝 (C + lam q + (lam q * α * (1 / 2 + nb) + lam q * 2 * (1 / 2 + nc) + lam q * β * (1 / 2 + nd)))) := by
  have h1 : cis x ≠ cis (wrd a b c d α β).w := cis_ne 0 ha
  have h2 : ∀ i : (wrd a b c d α β).Idx, cis x ≠ cis ((wrd a b c d α β).v i) := fun i => by
    change Fin 3 at i
    fin_cases i
    · exact cis_ne nb hb
    · exact cis_ne nc hc
    · exact cis_ne nd hd
  have h := N24_1.circleWord_harmonic_cis_eq (wrd a b c d α β) hq C x h1 h2
  rw [wrd_strength, add_sub_cancel_left] at h
  have hs : ∑ i : (wrd a b c d α β).Idx, lam q * (wrd a b c d α β).ρ i * (1 / 2 + (⌊(x - (wrd a b c d α β).v i) / (2 * π)⌋ : ℝ)) =
      lam q * α * (1 / 2 + (⌊(x - b) / (2 * π)⌋ : ℝ)) + lam q * 2 * (1 / 2 + (⌊(x - c) / (2 * π)⌋ : ℝ)) + lam q * β * (1 / 2 + (⌊(x - d) / (2 * π)⌋ : ℝ)) :=
    (Fin.sum_univ_three (fun i : Fin 3 => lam q * (wrd a b c d α β).ρ i * (1 / 2 + (⌊(x - (wrd a b c d α β).v i) / (2 * π)⌋ : ℝ)))).trans rfl
  rw [hs, show (wrd a b c d α β).w = a from rfl, floor_of 0 ha, floor_of nb hb, floor_of nc hc, floor_of nd hd] at h
  have e : cexp (I * (x : ℂ)) = cis x := by unfold cis; rw [mul_comm]
  have hc1 : Tendsto (fun z : ℂ => cexp (I * z)) (𝓝 (x : ℂ)) (𝓝 (cis x)) := by
    rw [← e]; exact (by fun_prop : Continuous fun z : ℂ => cexp (I * z)).tendsto _
  have h3 := ((harm_cont (wrd a b c d α β) q C h1 h2).tendsto.comp hc1).add ((Complex.continuous_re.tendsto (x : ℂ)).const_mul ((2 + (α + 2 + β)) / (2 * Real.sqrt q)))
  rw [Complex.ofReal_re, h] at h3
  have e2 : C + lam q * (1 + 2 * (((0 : ℤ) : ℝ))) = C + lam q := by push_cast; ring
  rw [e2] at h3
  exact h3

end IGBlueprint.Lib.N79_1Fcv
