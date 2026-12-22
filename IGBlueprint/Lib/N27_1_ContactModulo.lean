import IGBlueprint.Lib.N27_1_ContactAngle

/-! 27.1: the projected contact argument up to a full turn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ContactModulo {b : Passage} {s : ℝ} (hs : s ∈ b.I)
    {x' : ℝ} {c : ℝ → ℂ} (hcH : ∀ r ∈ b.I ∩ Ioi s, c r ∈ IGBlueprint.H)
    {V : ℂ → ℂ} (hV : ContinuousOn V (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (he : ∀ r ∈ b.I ∩ Ici s, b.pos r = V (c r))
    {T : ℂ × ℂ → ℝ} (hT : ContinuousOn T ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (x' : ℂ) IGBlueprint.H)) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (x' : ℂ) IGBlueprint.H), z ≠ w →
        ArgOf (T (z,w)) ((V w - V z) / (w-z)))
    {l : Filter ℝ} (htail : ∀ u ∈ b.I, b.I ∩ Ioi u ∈ l)
    (hc : Tendsto c l (𝓝 (x' : ℂ)))
    {Δ : ℝ → ℝ} (hΔ : ∀ r, Δ r = T (c r,x') + expTurn (b.pos r) (V x'))
    {x : ℝ} (hx : Complex.exp (V x') + Complex.I = (x : ℂ))
    (hh : ∀ᶠ r in l, (b.project Complex.I).pos r ∈ IGBlueprint.H) :
    ∀ᶠ u in l, ∃ n : ℤ,
      ((x : ℂ) - (b.project Complex.I).pos u).arg =
        ((x' : ℂ) - c u).arg + Δ u + n * fullTurn := by
  have hpos := (ContactAngle hs hcH hV he hT htail hc hΔ).1
  have hev := (hpos.prodMk_nhds (tendsto_const_nhds (x := V x'))).eventually (ExpDiagonal (V x'))
  filter_upwards [hev, hh, htail s hs] with u h1 h2 hu
  have hcuH : c u ∈ IGBlueprint.H := hcH u hu
  have hcu : 0 < (c u).im := hcuH
  have hPim : 0 < ((b.project Complex.I).pos u).im := h2
  have hproj : (b.project Complex.I).pos u = Complex.exp (b.pos u) + Complex.I := rfl
  have hcx : c u ≠ (x' : ℂ) := fun e => by
    rw [e] at hcu
    simp at hcu
  have hxc : (x' : ℂ) - c u ≠ 0 := sub_ne_zero.2 (Ne.symm hcx)
  have hxP : (x : ℂ) - (b.project Complex.I).pos u ≠ 0 := by
    intro e
    rw [← sub_eq_zero.1 e] at hPim
    simp at hPim
  have hpV : b.pos u ≠ V x' := by
    intro e
    apply hxP
    rw [hproj, e, hx, sub_self]
  have hcJ : c u ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) := Or.inr (Or.inr hcuH)
  have h3 := hT.2 (c u) hcJ (x' : ℂ) (Or.inl rfl) hcx
  have h4 := N4_5X.argOf_mul (argOf_arg hxc) h3
  rw [mul_div_cancel₀ _ hxc, show V (c u) = b.pos u from (he u ⟨hu.1, mem_Ici.2 (le_of_lt (mem_Ioi.1 hu.2))⟩).symm] at h4
  have h5 := N4_5X.argOf_mul h4 h1.2
  have e : (V x' - b.pos u) * dd Complex.exp (b.pos u) (V x')
      = (x : ℂ) - (b.project Complex.I).pos u := by
    rw [show dd Complex.exp (b.pos u) (V x')
        = (Complex.exp (b.pos u) - Complex.exp (V x')) / (b.pos u - V x') from if_neg hpV,
      hproj, ← hx]
    have h6 : b.pos u - V x' ≠ 0 := sub_ne_zero.2 hpV
    field_simp
    ring
  rw [e] at h5
  have h7 := exp_eq_unit h5
  have h8 := exp_eq_unit (argOf_arg hxP)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h8.trans h7.symm)
  refine ⟨n, ?_⟩
  rw [hn, hΔ]
  unfold fullTurn
  ring

end IGBlueprint.Lib.N27_1
