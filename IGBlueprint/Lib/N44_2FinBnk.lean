import IGBlueprint.Lib.N44_2FinIdx
import IGBlueprint.Lib.N43_5FinRgC

/-!
# Node 44.2, step `EdgeStep`: the value on the west bank of the first arc

`west_value`: in the slit chart of the first arc, translated to a positive landing point, the mean of the field given this arc,
corrected by the argument, has the limit `lam K - (1 - j) * period` on the bank `(0, sd)`, with the terminal index `j`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Rst IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
local notation "QH" => QuantumZipper.H

variable {a : ArmInput} {k : ℝ} {b : Steps} {z : ℂ} {γ : Ray} {c : Curve} {x : ℝ} {m : ℂ → ℝ}

theorem index_shift {θ : ℝ} {j : ℤ} (h : (Passage.ray hWin z γ k θ).terminalIndex x j) (r : ℝ) :
    (Passage.ray hWin (z + r) γ k θ).terminalIndex (x + r) j := by
  have e1 : (Passage.ray hWin (z + r) γ k θ).I = (Passage.ray hWin z γ k θ).I := by
    show Alive (around hWin (z + r)) γ = Alive (around hWin z) γ
    rw [around_shift]
  have e2 : ∀ u, (Passage.ray hWin (z + r) γ k θ).pos u = (Passage.ray hWin z γ k θ).pos u + r := fun u => by
    show Complex.exp (deck 0 (Ray.logPath (around hWin (z + r)) γ u)) + (z + r) = Complex.exp (deck 0 (Ray.logPath (around hWin z) γ u)) + z + r
    rw [around_shift]; ring
  have e3 : (Passage.ray hWin (z + r) γ k θ).arg = (Passage.ray hWin z γ k θ).arg := by
    unfold Passage.ray Passage.fromRay; rw [around_shift]; rfl
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [e1]
    have h3 := h1.add_const (r : ℂ)
    push_cast
    exact h3.congr fun u => (e2 u).symm
  · rw [e1]
    filter_upwards [h2] with u ⟨h3, h4⟩
    refine ⟨by rw [e2]; exact (shift_H r).2 h3, ?_⟩
    rw [e3, e2, show (((x + r : ℝ) : ℂ) - ((Passage.ray hWin z γ k θ).pos u + r)) = (x : ℂ) - (Passage.ray hWin z γ k θ).pos u by push_cast; ring]
    exact h4

/-- **The value on the west bank.** -/
theorem west_value (hk : flowing k) (hr : Run z γ c x) (hP : Post k b z γ c m) {r : ℝ} {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot θ : ℝ}
    (hA : ArcC (c.map (translate r)) (z + r) (x + r)) (P : PlnC (c.map (translate r)) (z + r) (x + r) Φ τ op sd ot) {j : ℤ}
    (hj : (Passage.ray hWin z γ k θ).terminalIndex x j) {t : ℝ} (ht : t ∈ Ioo 0 sd) :
    Tendsto (fun y => m (Φ y - r) - chi k * τ y) (𝓝[H] (t : ℂ)) (𝓝 (lam k - π / 2 * chi k - (1 - j) * (2 * π * chi k))) := by
  have hr' := run_shift hr r
  set l : ArmSlit := ⟨atInfinity Φ, τ, op, sd, ot⟩ with hl
  have hG : Rst.Good l (c.map (translate r)) := good_of_plnC hA P
  have hF0 : localCoord l.f = Φ := rfl
  have hbk := bank_shift hP r
  have hpath := N43_2Fin.path_of_fine hr'.fine
  obtain ⟨s₁, hs₁⟩ := hpath.ne
  obtain ⟨q₁, hq₁, -⟩ := Rst.exists_rat hr' hs₁ hs₁
  obtain ⟨⟨τ', hC⟩, hconf⟩ := Rst.exists_cut hG hr' hA.seed (by obtain ⟨e, h1, h2, -⟩ := hbk q₁ hq₁; exact ⟨q₁, e, h1, h2⟩)
  obtain ⟨Λ, hΛ⟩ := hC.near.exists_secArg
  have hdiag := Rst.diag_eq hΛ hG.2.2.2.1 hG.2.2.2.2.1
  obtain ⟨n, hn⟩ := Rst.side_all hk hC hr' hΛ hconf.2.mapsTo hbk .right θ
  have h1 := side_index hC hr' hA.seed hΛ (fun q hq => by obtain ⟨e, h1, h2, -⟩ := hbk q hq; exact ⟨e, h1, h2⟩)
    (fun t₀ ht₀ => (hn t₀ ht₀).1) (index_shift hj r)
  have h2 := (hn t ht).2.sub_const (π / 2 * chi k)
  rw [h1] at h2
  have e : (Side.right.select (-lam k) (lam k) - ((Side.right.select (-j) (1 - j) : ℤ) : ℝ) * (2 * π * chi k) - π / 2 * chi k) =
      lam k - π / 2 * chi k - (1 - j) * (2 * π * chi k) := by
    show lam k - ((1 - j : ℤ) : ℝ) * (2 * π * chi k) - π / 2 * chi k = _
    push_cast; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [hdiag y hy]
  show m (Φ y - r) + π / 2 * chi k - chi k * τ y - π / 2 * chi k = _
  ring

end IGBlueprint.Lib.N44_2Fin
