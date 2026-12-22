import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N4_5

/-!
# Node 29.5: the uniformization of a cell

`exists_disk`: the closed cell in diamond coordinates is the injective image of the closed unit disk
under a continuous map which is conformal in the log coordinates. A hyperbolic tangent with period
`4πi` makes the cell bounded; `no_period` shows that it stays one-to-one on the closed cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1 N29_2

variable {f : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

theorem deck_add (m n : ℤ) (z : ℂ) : deck m (deck n z) = deck (m + n) z := by
  simp only [deck]; push_cast; ring

theorem deck_ne {m n : ℤ} (h : m ≠ n) (z : ℂ) : deck m z ≠ deck n z := by
  intro he
  have h1 := congrArg Complex.im he
  have h2 : fullTurn * ((m : ℝ) - n) = 0 := by
    simp [deck, Complex.mul_im] at h1
    rcases h1 with h1 | h1
    · rw [h1]; ring
    · rw [h1, zero_mul]
  have hP : fullTurn ≠ 0 := by unfold fullTurn; positivity
  exact h (by exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hP))

theorem Adm_iff {f g : ℝ → ℂ} {z : ℂ} (h : pk z ∈ Adm f g) : z ∉ upSet g ∧ z ∉ downSet f :=
  ⟨fun hz => h.2.1 ⟨z, hz, rfl⟩, fun hz => h.2.2 ⟨z, hz, rfl⟩⟩

/-- **Two points of a closed cell never differ by more than one sheet.** -/
theorem Cell.no_period (h : Cell f (deck 1 ∘ f) s₀ s₁ t₀ t₁) (hf : ProperLine f)
    (hfg : Below f (deck 1 ∘ f)) {z : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (hz : pk z ∈ closure (jordanIn (loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁)))
    (hz' : pk (deck n z) ∈ closure (jordanIn (loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁))) : False := by
  have hg := properLine_deck hf 1
  have z1 := Adm_iff (h.closed_adm hf hg hfg hz)
  have z2 := Adm_iff (h.closed_adm hf hg hfg hz')
  -- all intermediate translates lie on the line
  have hr : ∀ i : ℕ, i < n → ∃ σ ∈ Ioo (0 : ℝ) 1, f (lt σ) = deck i z := by
    intro i hi
    have a1 : deck n z ∉ upSet (deck ((n : ℤ) - i) ∘ f) := fun h3 =>
      z2.1 ((below_deck hf hfg (show (1 : ℤ) ≤ (n : ℤ) - i by omega)).2 h3)
    have a2 : deck n z ∉ downSet (deck ((n : ℤ) - i) ∘ f) := fun h3 => by
      have h4 := (below_deck hf hfg (show (n : ℤ) - i ≤ n by omega)).1 h3
      have h5 := (side_deck hf 0 n z).2
      rw [zero_add, deck_zero_comp] at h5
      exact z1.2 (h5.1 h4)
    obtain ⟨x, hx⟩ := mem_range_of_notMem (properLine_deck hf _) a1 a2
    obtain ⟨σ, hσ, rfl⟩ := exists_lt x
    refine ⟨σ, hσ, ?_⟩
    have h3 := congrArg (deck (-((n : ℤ) - i))) hx
    rw [Function.comp_apply, deck_add, deck_add] at h3
    have e1 : -((n : ℤ) - i) + ((n : ℤ) - i) = 0 := by ring
    have e2 : -((n : ℤ) - i) + n = i := by ring
    rw [e1, e2] at h3
    rw [← h3]; simp [deck]
  choose! σ hσ hσz using hr
  have hI : ∀ i < n, σ i ∈ Icc (0 : ℝ) 1 := fun i hi => Ioo_subset_Icc_self (hσ i hi)
  have hc : ∀ i, i + 1 < n → lineArc f (σ (i + 1)) = lineArc (deck 1 ∘ f) (σ i) := by
    intro i hi
    rw [lineArc_mid (hσ _ hi), lineArc_mid (hσ i (by omega)), hσz _ hi, Function.comp_apply,
      hσz i (by omega), deck_add]
    congr 2; push_cast; ring
  have hstep : ∀ i, i + 2 < n → (σ (i + 1) < σ (i + 2) ↔ σ i < σ (i + 1)) := fun i hi =>
    contact_lt_iff hf hg hfg (hI _ (by omega)) (hI _ (by omega)) (hI _ hi) (hI _ (by omega))
      (hc i (by omega)) (hc (i + 1) hi)
  have hne : ∀ i, i + 1 < n → σ i ≠ σ (i + 1) := by
    intro i hi he
    have h1 := hσz i (by omega)
    rw [he, hσz _ hi] at h1
    exact deck_ne (by push_cast; omega) z h1
  have hsame : ∀ i, i + 1 < n → (σ i < σ (i + 1) ↔ σ 0 < σ 1) := by
    intro i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih => intro hi; exact (hstep i hi).trans (ih (by omega))
  have hup : σ 0 < σ 1 → ∀ i, i + 1 < n → σ 0 < σ (i + 1) := by
    intro h01 i
    induction i with
    | zero => intro _; exact h01
    | succ i ih => intro hi; exact (ih (by omega)).trans ((hsame _ hi).2 h01)
  have hdn : σ 1 < σ 0 → ∀ i, i + 1 < n → σ (i + 1) < σ 0 := by
    intro h01 i
    induction i with
    | zero => intro _; exact h01
    | succ i ih =>
      intro hi
      refine lt_trans ?_ (ih (by omega))
      exact lt_of_le_of_ne (not_lt.1 fun h3 => absurd ((hsame _ hi).1 h3) h01.asymm) (hne _ hi).symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hZ : σ 0 ∈ Icc s₀ s₁ := by
    refine h.mem_times hf hf hg (Below.refl f) hfg h.s0I h.s1I h.slt rfl rfl (hI 0 (by omega)) ?_
    rw [lineArc_mid (hσ 0 (by omega)), hσz 0 (by omega)]
    simpa [deck] using hz
  have hT : σ (m + 1) ∈ Icc t₀ t₁ := by
    refine h.mem_times hf hg hg hfg (Below.refl _) h.t0I h.t1I h.tlt h.opening.symm h.closing.symm
      (hI _ (by omega)) ?_
    rw [lineArc_mid (hσ _ (by omega)), Function.comp_apply, hσz _ (by omega), deck_add]
    have : (1 : ℤ) + ((m + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact hz'
  have c0 := contact_le_iff hf hg hfg (hI 1 (by omega)) (hI 0 (by omega)) h.s0I h.t0I
    (hc 0 (by omega)) h.opening
  have c1 := contact_le_iff hf hg hfg h.s1I h.t1I (hI 1 (by omega)) (hI 0 (by omega)) h.closing
    (hc 0 (by omega))
  rcases le_or_gt (σ 1) s₀ with h3 | h3
  · have h4 := c0.1 h3
    have h5 : σ 1 < σ 0 := lt_of_le_of_ne (h3.trans hZ.1) (hne 0 (by omega)).symm
    have h6 := hdn h5 m (by omega)
    linarith [hT.1]
  · have h7 : s₁ ≤ σ 1 := by
      by_contra hcon
      exact h.free (σ 1) ⟨h3, not_le.1 hcon⟩ (σ 0) (hI 0 (by omega)) (hc 0 (by omega))
    have h4 := c1.1 h7
    have h5 : σ 0 < σ 1 := lt_of_le_of_ne (hZ.2.trans h7) (hne 0 (by omega))
    have h6 := hup h5 m (by omega)
    linarith [hT.2]

/-- Other translates of a point of the gap are far from the closed cell. -/
theorem translate_not_adm (hf : ProperLine f) (hfg : Below f (deck 1 ∘ f)) {z : ℂ}
    (hz : z ∈ Gap f (deck 1 ∘ f)) {n : ℤ} (hn : n ≠ 0) : pk (deck n z) ∉ Adm f (deck 1 ∘ f) := by
  intro ha
  obtain ⟨a1, a2⟩ := Adm_iff ha
  rcases lt_or_gt_of_ne hn with h | h
  · apply a2
    have h1 := (side_deck hf 1 n z).2.2 hz.2
    have h2 := (below_deck hf hfg (show 1 + n ≤ 0 by omega)).1 h1
    rwa [deck_zero_comp] at h2
  · apply a1
    have h1 := (side_deck hf 0 n z).1
    rw [deck_zero_comp, zero_add] at h1
    exact (below_deck hf hfg (show (1 : ℤ) ≤ n by omega)).2 (h1.2 hz.1)

/-! ### The hyperbolic tangent -/

/-- `tanh ((z - z₀) / 4)`. -/
def th (z₀ z : ℂ) : ℂ := (Complex.exp ((z - z₀) / 2) - 1) / (Complex.exp ((z - z₀) / 2) + 1)

theorem exp_half {z w z₀ : ℂ} (h : Complex.exp ((z - z₀) / 2) = Complex.exp ((w - z₀) / 2)) :
    ∃ k : ℤ, z = deck (2 * k) w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  simp only [deck, fullTurn]; push_cast
  linear_combination 2 * hn

theorem pole_half {z z₀ : ℂ} (h : Complex.exp ((z - z₀) / 2) + 1 = 0) :
    ∃ k : ℤ, z = deck (2 * k + 1) z₀ := by
  have h1 : Complex.exp ((z - z₀) / 2) = Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_pi_mul_I]; linear_combination h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  simp only [deck, fullTurn]; push_cast
  linear_combination 2 * hn

theorem th_inj {z w z₀ : ℂ} (hz : Complex.exp ((z - z₀) / 2) + 1 ≠ 0)
    (hw : Complex.exp ((w - z₀) / 2) + 1 ≠ 0) (h : th z₀ z = th z₀ w) :
    Complex.exp ((z - z₀) / 2) = Complex.exp ((w - z₀) / 2) := by
  rw [th, th, div_eq_div_iff hz hw] at h
  linear_combination h / 2

theorem th_ne_one {z z₀ : ℂ} (hz : Complex.exp ((z - z₀) / 2) + 1 ≠ 0) : th z₀ z ≠ 1 := by
  intro h
  rw [th, div_eq_one_iff_eq hz] at h
  have : (2 : ℂ) = 0 := by linear_combination -h
  norm_num at this

theorem th_ne_neg_one {z z₀ : ℂ} (hz : Complex.exp ((z - z₀) / 2) + 1 ≠ 0) : th z₀ z ≠ -1 := by
  intro h
  rw [th, div_eq_iff hz] at h
  exact Complex.exp_ne_zero ((z - z₀) / 2) (by linear_combination h / 2)

theorem norm_exp_half (z z₀ : ℂ) : ‖Complex.exp ((z - z₀) / 2)‖ = Real.exp ((z.re - z₀.re) / 2) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem tendsto_th_right {α : Type*} {l : Filter α} {g : α → ℂ} (z₀ : ℂ)
    (hg : Tendsto (fun t => (g t).re) l atTop) : Tendsto (fun t => th z₀ (g t)) l (𝓝 1) := by
  have h1 : Tendsto (fun t => Complex.exp ((g t - z₀) / 2)) l (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_exp_half]
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_atTop_add_const_right _ (-z₀.re) hg).atTop_div_const two_pos)
  have h2 : Tendsto (fun t => Complex.exp ((g t - z₀) / 2) + 1) l (cobounded ℂ) :=
    (tendsto_add_const_cobounded 1).comp h1
  have h3 : Tendsto (fun t => 1 - 2 * (Complex.exp ((g t - z₀) / 2) + 1)⁻¹) l (𝓝 1) := by
    simpa using ((tendsto_inv₀_cobounded.comp h2).const_mul 2).const_sub (1 : ℂ)
  refine h3.congr' ?_
  filter_upwards [h2.eventually (eventually_ne_cobounded (0 : ℂ))] with t ht
  rw [th]; field_simp; ring

theorem tendsto_th_left {α : Type*} {l : Filter α} {g : α → ℂ} (z₀ : ℂ)
    (hg : Tendsto (fun t => (g t).re) l atBot) : Tendsto (fun t => th z₀ (g t)) l (𝓝 (-1)) := by
  have h1 : Tendsto (fun t => Complex.exp ((g t - z₀) / 2)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp_half]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_atBot_add_const_right _ (-z₀.re) hg).atBot_div_const two_pos)
  have h2 := (h1.sub_const 1).div (h1.add_const 1) (by norm_num)
  have h3 : Tendsto (fun t => th z₀ (g t)) l (𝓝 ((0 - 1) / (0 + 1))) := h2
  rwa [show ((0 : ℂ) - 1) / (0 + 1) = -1 by norm_num] at h3

end IGBlueprint.Lib.N29_5Fin
