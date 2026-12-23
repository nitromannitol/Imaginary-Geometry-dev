import IGBlueprint.Lib.N72_7FinKsiWrd

/-!
# Node 72.7, `SideP`: the parts

`CutP`: the path of `Wc` touches its past at once after the last new point of the line (law of the path only). `LineP`: after its first visit of the line of its side the left
program runs along the line. The other parts are proved: the order of the visits (`Fil`), the right side contains no segment of the line (`Thn`), the picture (`Pic`, `Nea`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (lc)
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc cp ExtremeP)

/-- **After the last new point `Q` of the line the path touches its past at once** (law of the path): the visit of `Q` does not split it. -/
def CutP : Prop := ∀ K : ℝ, 4 < K → ∀ᵐ g ∂(Wc K).field K, ∀ Q v₀ v₁ : ℝ, ExtremeP (cp K g) Q v₀ v₁ →
  (∀ s ∈ Ico (0 : ℝ) v₀, (cp K g).run s ≠ realPt Q) → ∃ s ∈ Ico (0 : ℝ) v₀, ∃ t ∈ Ioc v₀ v₁, (cp K g).run s = (cp K g).run t

/-- `L` stays on the line beyond `m` once it is at `m < 0`, after the time `c₀`. -/
def Runs (L : Curve) (x c₀ : ℝ) : Prop := ∀ κ ∈ Ioo c₀ 1, ∀ m : ℝ, m < 0 → m + x < 0 → L.run κ = realPt m →
  ∀ t ∈ Icc κ 1, L.run t = pole ∨ ∃ y ≤ m, L.run t = realPt y

/-- **After its landing the left program runs along the line.** The time `c₀` is the end of the slit. -/
def LineP : Prop := N72_2Fin.Open42_2L → ∀ K : ℝ, 4 < K → ∀ d : Candidate, d.e = pole → d.valid K (Wc K) → ∀ᵐ g ∂(Wc K).field K, d.available K (Wc K) g →
  ∀ c₀ ∈ Ico (0 : ℝ) 1, (lc d K (Wc K) g .left).part 0 c₀ = (d.slit K (Wc K) g).state.past → Runs (lc d K (Wc K) g .left) d.x c₀

end IGBlueprint.Lib.N72_7Fin.Ksi
