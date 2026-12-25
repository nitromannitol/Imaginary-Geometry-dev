import MoT.S13C2H
import MoT.S13C2I
import MoT.S13C0

/-!
# 13.C2: the ordered chain of the pieces between two walls is a Borel function of the labelled chain
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint
open MoT.S05M2 (cpt Lead)
open scoped Classical

namespace MoT.S13C2

variable {γ : ℝ} {V : Window} {n : ℕ} {A : (Fin n → Curve) → Side → Curve} {G : Set (Fin n → Curve)}

/-- **The chain of the pieces is a Borel function of the labelled chain**, on the chains with different labels whose curves lie in a
Borel set `G` of good walls. `V` is any window; `hne` is trivial for the half-plane. -/
theorem measurable_cut (γ : ℝ) (hA : ∀ s, Measurable fun c => A c s) (hG : MeasurableSet G)
    (hgood : ∀ c ∈ G, S13C0.GoodWalls (A c)) (hne : ∀ c ∈ G, points (gap V (A c)) ≠ univ) :
    Measurable fun r : {r : RawChain (Dec V n) // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G} =>
      cut γ (onSphere V) A r.1 := by
  obtain ⟨S⟩ := exists_Sel (V := V) γ hA hG hgood
  have h := ((measurable_plainBeads γ).comp (S.meas_out hA)).comp (measurable_subtype_coe
    (p := fun r : RawChain (Dec V n) => S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G))
  convert h using 1
  funext r
  exact ((S13C0.pieces_chain (γ := γ) (Lib.N34_4.OfChordMeas.isOpen_onSphere V) Subset.rfl r.2.1
    fun i l h c hi => hgood c (r.2.2 i l h c hi)).2.2 _ (S.data_of r.2.1 r.2.2 hne))

/-- The walls of a sector are Borel functions of the curves. -/
theorem measurable_walls {n : ℕ} (i : Fin (n + 1)) (s : Side) : Measurable fun c : Fin n → Curve => walls i c s := by
  cases s
  · by_cases h : 0 < i.1
    · have e : (fun c : Fin n → Curve => walls i c .left) = fun c => c ⟨i.1 - 1, by omega⟩ := by
        funext c; simp [walls, Side.select, h]
      rw [e]; exact measurable_pi_apply _
    · have e : (fun c : Fin n → Curve => walls i c .left) = fun _ => rayCurve .left := by
        funext c; simp [walls, Side.select, h]
      rw [e]; exact measurable_const
  · by_cases h : i.1 < n
    · have e : (fun c : Fin n → Curve => walls i c .right) = fun c => c ⟨i.1, h⟩ := by
        funext c; simp [walls, Side.select, h]
      rw [e]; exact measurable_pi_apply _
    · have e : (fun c : Fin n → Curve => walls i c .right) = fun _ => rayCurve .right := by
        funext c; simp [walls, Side.select, h]
      rw [e]; exact measurable_const

/-- **The sectors are Borel** on every Borel set of curves with good walls. Deterministic. -/
theorem measurable_sector (γ : ℝ) {n : ℕ} {G : Set (Fin n → Curve)} (hG : MeasurableSet G)
    (hgood : ∀ c ∈ G, ∀ i, S13C0.GoodWalls (walls i c)) (i : Fin (n + 1)) :
    Measurable fun r : {r : RawChain (Dec hWin n) // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G} =>
      sector γ i r.1 :=
  measurable_cut (V := hWin) γ (measurable_walls i) hG (fun c hc => hgood c hc i) fun c _ h => by
    have h0 : (0 : ℂ) ∈ points (gap hWin (walls i c)) := h ▸ mem_univ _
    have h1 : 0 < (0 : ℂ).im := h0.1
    simp at h1

end MoT.S13C2
