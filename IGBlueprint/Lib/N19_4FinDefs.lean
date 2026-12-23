import IGBlueprint.Lib.N19_5
import IGBlueprint.Lib.N3_2Cancel
import IGBlueprint.Lib.N16_1FinThr
import IGBlueprint.Lib.N15_8FinCouple

/-!
# Nodes 19.4 and 19.5: the steps and the assembly

`Sym K l r`: the chord of weights `(l; r)` is invariant under the reversal followed by the reflection in the unit
circle. Three steps: weights above the critical one may be lowered to it (`Lower`); a negative weight breaks the
symmetry (`Neg`); between `0` and the critical weight only the half of it is symmetric (`Band`). `truncated`: they
give the truncated form of 19.4, hence both nodes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)

/-- Invariance under the reversed reflection. -/
def Sym (K l r : ℝ) : Prop := (adjLaw K l r).map starPath = adjLaw K l r

/-- Weights above the critical one act as the critical one. -/
def Lower : Prop := ∀ K l r : ℝ, 4 < K → -2 < l → -2 < r →
  (Sym K l r ↔ Sym K (min l (crit K)) (min r (crit K)))

/-- A negative weight breaks the symmetry. -/
def Neg : Prop := ∀ K l r : ℝ, 8 ≤ K → -2 < l → -2 < r → l ≤ crit K → r ≤ crit K → l < 0 → ¬ Sym K l r

/-- The weights between `0` and the critical one. -/
def Band : Prop := ∀ K l r : ℝ, 8 ≤ K → 0 ≤ l → 0 ≤ r → l ≤ crit K → r ≤ crit K →
  (Sym K l r ↔ l = crit K / 2 ∧ r = crit K / 2)

theorem anti_dil {a : ℝ} (ha : 0 < a) (c : Curve) :
    c.map (dilation a ∘ antiExchange) = (c.map antiExchange).map (dilation a) :=
  (N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _)
    N3_2.continuous_antiExchange.continuousOn (mapsTo_univ _ _)
    (N17_2Rev.continuous_dilation ha).continuousOn).symm

theorem anti_iff {K : ℝ} (hK : 0 < K) (l r : ℝ) : antiSymmetric (adjLaw K l r) ↔ Sym K l r := by
  have hS := N3_2.measurable_starPath
  have hr : Measurable Curve.rev := N15_8Fin.measurable_rev
  have key : ∀ a : ℝ, 0 < a → inChart (dilation a ∘ antiExchange) (backwards (adjLaw K l r)) =
      ((adjLaw K l r).map starPath).map fun c => c.map (dilation a) := fun a ha => by
    have hd : Measurable fun c : Curve => c.map (dilation a) :=
      N61_1.measurable_cmap (N17_2Rev.continuous_dilation ha)
    have hda : Measurable fun c : Curve => c.map (dilation a ∘ antiExchange) :=
      N61_1.measurable_cmap ((N17_2Rev.continuous_dilation ha).comp N3_2.continuous_antiExchange)
    rw [inChart, backwards, Measure.map_map hda hr, Measure.map_map hd hS]
    congr 1
    funext c
    exact anti_dil ha _
  constructor
  · intro h
    have h1 := h 1 one_pos
    rw [key 1 one_pos] at h1
    have e : (fun c : Curve => c.map (dilation 1)) = id := by
      funext c
      have : dilation 1 = id := by
        funext z
        induction z using OnePoint.rec with
        | infty => rfl
        | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]
      rw [this]; exact N1_1.map_id c
    rwa [e, Measure.map_id] at h1
  · intro h a ha
    rw [key a ha, h]; exact N16_1Fin.adj_dil hK ha

/-- **The assembly of the steps.** -/
theorem truncated (hm : ∀ {K : ℝ}, 0 < K → ∀ {a b : ℝ}, Sym K a b → Sym K b a) (h1 : Lower) (h2 : Neg) (h3 : Band) :
    N19_5.TruncatedForm := by
  intro K a b hK ha hb
  have hK0 : 0 < K := by linarith
  have hd : 0 ≤ crit K := by unfold crit; linarith
  rw [anti_iff hK0, h1 K a b (by linarith) ha hb]
  set l := min a (crit K) with hl
  set r := min b (crit K) with hr
  have l1 : l ≤ crit K := min_le_right _ _
  have r1 : r ≤ crit K := min_le_right _ _
  have l2 : -2 < l := lt_min ha (by linarith)
  have r2 : -2 < r := lt_min hb (by linarith)
  by_cases hl0 : l < 0
  · exact ⟨fun h => absurd h (h2 K l r hK l2 r2 l1 r1 hl0), fun h => absurd h.1 (by linarith)⟩
  by_cases hr0 : r < 0
  · exact ⟨fun h => absurd (hm hK0 h) (h2 K r l hK r2 l2 r1 l1 hr0), fun h => absurd h.2 (by linarith)⟩
  · exact h3 K l r hK (not_lt.1 hl0) (not_lt.1 hr0) l1 r1

end IGBlueprint.Lib.N19_4Fin
