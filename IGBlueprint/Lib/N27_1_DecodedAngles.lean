import IGBlueprint.Lib.N27_1_ReadTerminalLog
import IGBlueprint.Lib.N27_1_ContactModulo
import IGBlueprint.Lib.N27_1_ContactTerminal

/-! 27.1: the five angle clauses from the decoded chart data. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem DecodedAngles {k : ℝ} {e : Side} {y : Ray × Fld (around hWin Complex.I)}
    {x x' : ℝ} {c : ℝ → ℂ} {Δ : ℝ → ℝ} {s : ℝ}
    {b : Passage} (hb : b = Passage.logLine (around hWin Complex.I) y.1 (.flow k 0 0) 0 0)
    (hs : s ∈ b.I) (hdown : ∀ t ∈ b.I, Iic t ⊆ b.I)
    (hl : liftedSecants b.I b.pos b.arg)
    (hcs : c s = 0) (hcc : ContinuousOn c (b.I ∩ Ici s))
    (hcH : ∀ r ∈ b.I ∩ Ioi s, c r ∈ IGBlueprint.H)
    {V : ℂ → ℂ} (hV : ContinuousOn V (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (he : ∀ r ∈ b.I ∩ Ici s, b.pos r = V (c r))
    {T : ℂ × ℂ → ℝ} (hT : ContinuousOn T ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (x' : ℂ) IGBlueprint.H)) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (x' : ℂ) IGBlueprint.H), z ≠ w →
        ArgOf (T (z,w)) ((V w - V z) / (w-z)))
    (hlaunch : ∀ t ∈ b.I ∩ Ioi s, b.arg s t = (c t).arg + T (0,c t))
    (hSide : x' ∈ e.ray)
    (hc : Tendsto c (late b.I) (𝓝 (x' : ℂ)))
    (hh : ∀ᶠ r in late b.I, (b.project Complex.I).pos r ∈ IGBlueprint.H)
    (hx : Complex.exp (V x') + Complex.I = (x : ℂ))
    (hturn : T (x',x') + (V x').im = (e.select (-1 : ℤ) 1 : ℤ) * fullTurn)
    (hΔ : ∀ r, Δ r = T (c r,x') + expTurn (b.pos r) (V x')) :
    Tendsto (Passage.ray hWin Complex.I y.1 k 0).pos
        (late (Passage.ray hWin Complex.I y.1 k 0).I) (𝓝 (x : ℂ)) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I,
        (Passage.ray hWin Complex.I y.1 k 0).pos u ∈ IGBlueprint.H ∧ c u ∈ IGBlueprint.H) ∧
      Tendsto Δ (late (Passage.ray hWin Complex.I y.1 k 0).I)
        (𝓝 ((e.select (-1 : ℤ) 1 : ℤ) * fullTurn)) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I, ∃ n : ℤ,
        ((x : ℂ) - (Passage.ray hWin Complex.I y.1 k 0).pos u).arg =
          ((x' : ℂ) - c u).arg + Δ u + n * fullTurn) ∧
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I,
        Tendsto ((Passage.ray hWin Complex.I y.1 k 0).arg u)
          (late (Passage.ray hWin Complex.I y.1 k 0).I)
          (𝓝 (((x' : ℂ) - c u).arg + Δ u + (e.select (1 : ℤ) 0 : ℤ) * fullTurn))) := by
  have htail : ∀ u ∈ b.I, b.I ∩ Ioi u ∈ late b.I := fun u hu =>
    mem_iInf_of_mem u (mem_iInf_of_mem hu (mem_principal_self _))
  have hside : (0 < x' ∧ e.select (1 : ℤ) 0 = 0) ∨ (x' < 0 ∧ e.select (1 : ℤ) 0 = 1) := by
    cases e <;> simp [Side.ray, Side.sign, Side.select] at hSide ⊢ <;> exact hSide
  have hrl := ReadTerminalLog hs hdown hl hcs hcc hcH hV he hT hlaunch htail hc hside
  have hCT := ContactTerminal hs hcH hV he hT htail hc hΔ hrl
  have hCM := ContactModulo hs hcH hV he hT htail hc hΔ hx hh
  have hCA := ContactAngle hs hcH hV he hT htail hc hΔ
  have hΔlim := hCA.2
  rw [hturn] at hΔlim
  have hposx : Tendsto (b.project Complex.I).pos (late b.I) (𝓝 (x : ℂ)) := by
    have h := ((Complex.continuous_exp.tendsto _).comp hCA.1).add_const Complex.I
    rw [hx] at h
    exact h
  have hup : ∀ᶠ u in late b.I,
      (b.project Complex.I).pos u ∈ IGBlueprint.H ∧ c u ∈ IGBlueprint.H := by
    filter_upwards [hh, htail s hs] with r h hr
    exact ⟨h, hcH r hr⟩
  subst hb
  exact ⟨hposx, hup, hΔlim, hCM, hCT⟩

end IGBlueprint.Lib.N27_1
