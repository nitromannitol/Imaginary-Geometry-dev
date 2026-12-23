import IGBlueprint.Lib.N40_4FinMkl
import IGBlueprint.Lib.N40_4FinBrn
import IGBlueprint.Lib.N29_1HarmonicBank

/-!
# Node 40.4: the word of the run at a fresh point of its bank

`word_side`: at a point of the circle with all marks on one side, the harmonic function of a word depends only on the total
weight and the weighted sum of the turns. `flank`: so at a fresh point of the bank of the run, the word with all marks and the
word of the ray alone have the same boundary value.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N21_1 (A A_eq_of harmonic_cis)

/-- The weighted sum of the turns. -/
def turnTot (a : CircleWord) : ℝ := ∑ i, a.ρ i * (a.turns i : ℝ)

/-- **A word seen from one side of all its marks.** Here `s = 1` if the marks are beyond `θ` and `s = -1` if they are before. -/
theorem word_side {a : CircleWord} {q C θ s : ℝ}
    (h : (s = 1 ∧ ∀ i, θ - a.w < a.gap i ∧ a.gap i < θ - a.w + 2 * π) ∨
      (s = -1 ∧ ∀ i, a.gap i < θ - a.w ∧ θ - a.w < a.gap i + 2 * π)) :
    a.harmonic q C (cis θ) = C - a.w / Real.sqrt q - 2 / Real.sqrt q * A (θ - a.w) -
      (a.total * θ / 2 - π * turnTot a + s * (π / 2) * a.total) / Real.sqrt q := by
  have h1 := congrFun (harmonic_cis a q C) θ
  simp only [Function.comp_apply] at h1
  have h2 : ∀ i, A (θ - a.v i) = (θ - a.v i) / 2 - π * a.turns i + s * (π / 2) := fun i => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have h3 := h i
      unfold CircleWord.gap CircleWord.offset at h3
      rw [A_eq_of (k := a.turns i - 1) (by push_cast; constructor <;> linarith [h3.1, h3.2])]
      push_cast; ring
    · have h3 := h i
      unfold CircleWord.gap CircleWord.offset at h3
      rw [A_eq_of (k := a.turns i) (by constructor <;> linarith [h3.1, h3.2])]
      ring
  rw [h1]
  have h4 : ∑ i, a.ρ i / Real.sqrt q * A (θ - a.v i) =
      (a.total * θ / 2 - (∑ i, a.ρ i * a.v i) / 2 - π * turnTot a + s * (π / 2) * a.total) / Real.sqrt q := by
    unfold turnTot CircleWord.total
    rw [Finset.sum_mul, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [h2 i]; ring
  rw [h4]; ring

/-- The words `m` of the ray `e` after the time `a`: the driver is the driver of `e`, and all gaps follow the equation of the
forces. -/
def MkAt (e : PlaneRay) (ρ a : ℝ) (m : ℝ → CircleWord) : Prop :=
  ∃ (ι : Type) (Z : ι → Angle), (∀ i, ForceEq (e.inward a).W (Z i)) ∧ ∀ t : ℝ≥0,
    (m (a + t)).w = -e.U (a + t) ∧ (m (a + t)).total = ρ ∧ turnTot (m (a + t)) = ρ ∧ ∀ k, ∃ i, (m (a + t)).gap k = Z i t

variable {e : PlaneRay} {ρ a c t q C : ℝ} {m : ℝ → CircleWord}

theorem MkAt.later (h : MkAt e ρ a m) {b : ℝ} (hab : a ≤ b) : MkAt e ρ b m := by
  obtain ⟨ι, Z, h1, h2⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, b = a + r := ⟨⟨b - a, sub_nonneg.2 hab⟩, by change b = a + (b - a); ring⟩
  refine ⟨ι, fun i => shiftW (Z i) r, fun i => force_later (h1 i) r, fun t => ?_⟩
  have h3 := h2 (r + t)
  rw [NNReal.coe_add, ← add_assoc] at h3
  exact h3

theorem lifted_data (e : PlaneRay) (ρ t : ℝ) : (e.lifted ρ t).w = -e.U t ∧ (e.lifted ρ t).total = ρ ∧
    turnTot (e.lifted ρ t) = ρ ∧ ∀ k, (e.lifted ρ t).gap k = 2 * π - e.X t := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact Fin.sum_univ_one fun _ : Fin 1 => ρ
  · refine (Fin.sum_univ_one fun _ : Fin 1 => ρ * ((1 : ℤ) : ℝ)).trans ?_
    push_cast; ring
  · intro k
    have hk : k = (⟨0, by simp [PlaneRay.lifted, CircleWord.reciprocal]⟩ : (e.lifted ρ t).Idx) := by
      apply Fin.ext
      have := k.2
      simp only [PlaneRay.lifted, CircleWord.reciprocal, List.length_cons, List.length_nil] at this
      show k.val = 0
      omega
    rw [hk]
    show -e.V t + 2 * π * ((1 : ℤ) : ℝ) - -e.U t = _
    unfold PlaneRay.V; push_cast; ring

/-- The word of the ray alone. -/
theorem mkAt_lifted (h : GoodPlane e) (ρ a : ℝ) : MkAt e ρ a (e.lifted ρ) :=
  ⟨Unit, fun _ => gapOf e a, fun _ => inward_forceEq (h.passive a), fun t =>
    ⟨(lifted_data e ρ _).1, (lifted_data e ρ _).2.1, (lifted_data e ρ _).2.2.1, fun k => ⟨(), (lifted_data e ρ _).2.2.2 k⟩⟩⟩

/-- The places on the circle at the time `t` of the marks of the words `m`. -/
def places (e : PlaneRay) (t : ℝ) (a : CircleWord) : Set ℝ := {θ | ∃ k, θ + e.U t = a.gap k}

theorem places_finite (e : PlaneRay) (t : ℝ) (a : CircleWord) : (places e t a).Finite := by
  refine (finite_range fun k => a.gap k - e.U t).subset ?_
  rintro θ ⟨k, hk⟩
  exact ⟨k, by simp only; linarith⟩

theorem own_place {θ : ℝ} (hθ : θ + e.U t ∈ Ioo 0 (2 * π - e.X t) ∨ θ + e.U t ∈ Ioo (2 * π - e.X t) (2 * π)) :
    θ ∉ places e t (e.lifted ρ t) := by
  rintro ⟨k, hk⟩
  rw [(lifted_data e ρ t).2.2.2 k] at hk
  rcases hθ with h | h
  · exact h.2.ne hk
  · exact h.1.ne' hk

section
variable (h : Fine e) (hm : MkAt e ρ a m) {θ : ℝ} (hv : Vis e t (θ : ℂ)) (hc : Last e t c)
    (hcz : e.η c = Complex.exp (Psi e t (θ : ℂ))) (hac : a ≤ c) (hpl : θ ∉ places e t (m t))
    (hθ : θ + e.U t ∈ Ioo 0 (2 * π - e.X t) ∨ θ + e.U t ∈ Ioo (2 * π - e.X t) (2 * π))
include h hm hv hc hcz hac hpl hθ

/-- The place of the marks at the time `t`, seen from `θ`. -/
theorem marks_side : (m t).w = -e.U t ∧ (m t).total = ρ ∧ turnTot (m t) = ρ ∧ ∃ s : ℝ,
    ((s = 1 ∧ θ + e.U t ∈ Ioo 0 (2 * π - e.X t) ∧ ∀ i, θ - (m t).w < (m t).gap i ∧ (m t).gap i < θ - (m t).w + 2 * π) ∨
      (s = -1 ∧ θ + e.U t ∈ Ioo (2 * π - e.X t) (2 * π) ∧
        ∀ i, (m t).gap i < θ - (m t).w ∧ θ - (m t).w < (m t).gap i + 2 * π)) := by
  obtain ⟨ι, Z, h1, h2⟩ := hm.later hac
  have hct := hc.1
  obtain ⟨d, rfl⟩ : ∃ d : ℝ≥0, t = c + d := ⟨⟨t - c, by linarith⟩, by change t = c + (t - c); ring⟩
  obtain ⟨h4, h5, h6, h7⟩ := h2 d
  have hd : (c + (d : ℝ) - c).toNNReal = d := by rw [add_sub_cancel_left, Real.toNNReal_coe]
  refine ⟨h4, h5, h6, ?_⟩
  rcases hθ with hθ | hθ
  · refine ⟨1, Or.inl ⟨rfl, hθ, fun k => ?_⟩⟩
    obtain ⟨i, hi⟩ := h7 k
    have h8 := mark_left h hv hc hcz (h1 i) hθ
    have h9 := (h1 i).mem d
    rw [hd, ← hi] at h8
    rw [h4, sub_neg_eq_add]
    exact ⟨lt_of_le_of_ne h8 fun h0 => hpl ⟨k, h0⟩, by rw [hi]; linarith [hθ.1, h9.2]⟩
  · refine ⟨-1, Or.inr ⟨rfl, hθ, fun k => ?_⟩⟩
    obtain ⟨i, hi⟩ := h7 k
    have h8 := mark_right h hv hc hcz (h1 i) hθ
    have h9 := (h1 i).mem d
    rw [hd, ← hi] at h8
    rw [h4, sub_neg_eq_add]
    exact ⟨lt_of_le_of_ne h8 fun h0 => hpl ⟨k, h0.symm⟩, by rw [hi]; linarith [hθ.2, h9.1]⟩

/-- The harmonic function is continuous at the point. -/
theorem word_cont (q C : ℝ) : ContinuousAt ((m t).harmonic q C) (cis θ) := by
  obtain ⟨h1, -, -, s, h2⟩ := marks_side h hm hv hc hcz hac hpl hθ
  have hX := X_mem h.gen t
  have key : ∀ y : ℝ, θ - y ∈ Ioo 0 (2 * π) → cis θ ≠ cis y := fun y hy he => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have h3 : θ = y + 2 * π * k := by
      have : (θ : ℂ) = y + 2 * π * k := mul_right_cancel₀ Complex.I_ne_zero (hk.trans (by push_cast; ring))
      exact_mod_cast this
    rw [h3] at hy
    have hpi := Real.pi_pos
    have a1 : (0 : ℝ) < k := by by_contra hn; nlinarith [hy.1, not_lt.1 hn]
    have a2 : (k : ℝ) < 1 := by by_contra hn; nlinarith [hy.2, not_lt.1 hn]
    have a3 : 0 < k := by exact_mod_cast a1
    have a4 : k < 1 := by exact_mod_cast a2
    omega
  refine N29_1.harmonic_continuousAt_cis _ q C θ (key _ ?_) fun i => ?_
  · rw [h1, sub_neg_eq_add]
    rcases hθ with hθ | hθ
    · exact ⟨hθ.1, by linarith [hθ.2, hX.1]⟩
    · exact ⟨by linarith [hθ.1, hX.2], hθ.2⟩
  · have hturn : ∀ n : ℤ, cis ((m t).v i + 2 * π * n) = cis ((m t).v i) := fun n => cis_add_turn _ _
    rcases h2 with ⟨-, -, h2⟩ | ⟨-, -, h2⟩
    · have h3 := h2 i
      unfold CircleWord.gap CircleWord.offset at h3
      rw [← hturn ((m t).turns i - 1)]
      refine key _ ?_
      push_cast
      constructor <;> linarith [h3.1, h3.2]
    · have h3 := h2 i
      unfold CircleWord.gap CircleWord.offset at h3
      rw [← hturn ((m t).turns i)]
      refine key _ ?_
      constructor <;> linarith [h3.1, h3.2]

/-- **At a point of the bank which is no place of a mark the other marks are not seen.** -/
theorem flank (q C : ℝ) : (m t).harmonic q C (cis θ) = (e.lifted ρ t).harmonic q C (cis θ) := by
  obtain ⟨h1, h2, h3, s, h4⟩ := marks_side h hm hv hc hcz hac hpl hθ
  obtain ⟨h1', h2', h3', s', h4'⟩ := marks_side h (mkAt_lifted h.good ρ a) hv hc hcz hac (own_place hθ) hθ
  have hs : s = s' := by
    rcases h4 with h4 | h4 <;> rcases h4' with h4' | h4'
    · rw [h4.1, h4'.1]
    · linarith [h4.2.1.2, h4'.2.1.1]
    · linarith [h4.2.1.1, h4'.2.1.2]
    · rw [h4.1, h4'.1]
  rw [word_side (s := s) (h4.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩),
    word_side (s := s') (h4'.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩), h1, h2, h3, h1', h2', h3', hs]

/-- The difference of the two harmonic functions in the coordinate of the cover. -/
theorem flank_lim (q C : ℝ) :
    Tendsto (fun v : ℂ => (m t).harmonic q C (Complex.exp (Complex.I * v)) -
      (e.lifted ρ t).harmonic q C (Complex.exp (Complex.I * v))) (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  have h1 := word_cont h hm hv hc hcz hac hpl hθ q C
  have h2 := word_cont h (mkAt_lifted h.good ρ a) hv hc hcz hac (own_place hθ) hθ q C
  have h3 : Tendsto (fun v : ℂ => Complex.exp (Complex.I * v)) (𝓝[H] (θ : ℂ)) (𝓝 (cis θ)) := by
    rw [show cis θ = Complex.exp (Complex.I * (θ : ℂ)) from (exp_real θ).symm]
    exact ((by fun_prop : Continuous fun v : ℂ => Complex.exp (Complex.I * v)).tendsto _).mono_left nhdsWithin_le_nhds
  have h4 := (h1.tendsto.comp h3).sub (h2.tendsto.comp h3)
  rw [flank h hm hv hc hcz hac hpl hθ q C, sub_self] at h4
  exact h4

end

end IGBlueprint.Lib.N40_4Fin
