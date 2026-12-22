import IGBlueprint.Lib.N27_1_ContactAngle

/-! 27.1: the terminal limits of the projected arguments. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ContactTerminal {b : Passage} {s : ℝ} (hs : s ∈ b.I)
    {x' : ℝ} {c : ℝ → ℂ} (hcH : ∀ r ∈ b.I ∩ Ioi s, c r ∈ IGBlueprint.H)
    {V : ℂ → ℂ} (hV : ContinuousOn V (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (he : ∀ r ∈ b.I ∩ Ici s, b.pos r = V (c r))
    {T : ℂ × ℂ → ℝ} (hT : ContinuousOn T ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (x' : ℂ) IGBlueprint.H)) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (x' : ℂ) IGBlueprint.H), z ≠ w →
        ArgOf (T (z,w)) ((V w - V z) / (w-z)))
    {l : Filter ℝ} (htail : ∀ u ∈ b.I, b.I ∩ Ioi u ∈ l)
    (hc : Tendsto c l (𝓝 (x' : ℂ)))
    {Δ : ℝ → ℝ} (hΔ : ∀ r, Δ r = T (c r,x') + expTurn (b.pos r) (V x'))
    {ε : ℤ} (hr : ∀ u ∈ b.I ∩ Ioi s, Tendsto (b.arg u) l
      (𝓝 (((x' : ℂ) - c u).arg + T (c u,x') + (ε : ℝ)*fullTurn))) :
    ∀ᶠ u in l, Tendsto ((b.project Complex.I).arg u) l
      (𝓝 (((x' : ℂ) - c u).arg + Δ u + (ε : ℝ) * fullTurn)) := by
  have hpos := (ContactAngle hs hcH hV he hT htail hc hΔ).1
  have hev := (hpos.prodMk_nhds (tendsto_const_nhds (x := V x'))).eventually (ExpDiagonal (V x'))
  filter_upwards [hev, htail s hs] with u h1 hu
  have h2 : Tendsto (fun t => expTurn (b.pos u) (b.pos t)) l (𝓝 (expTurn (b.pos u) (V x'))) :=
    h1.1.tendsto.comp (tendsto_const_nhds.prodMk_nhds hpos)
  rw [show ((x' : ℂ) - c u).arg + Δ u + (ε : ℝ) * fullTurn
      = (((x' : ℂ) - c u).arg + T (c u, (x' : ℂ)) + (ε : ℝ) * fullTurn)
        + expTurn (b.pos u) (V x') by rw [hΔ]; ring]
  exact (hr u hu).add h2

end IGBlueprint.Lib.N27_1
