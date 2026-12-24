import IGBlueprint.Lib.N79_1FbiBck
import IGBlueprint.Lib.N79_1FobTxt

/-!
# Node 79.1, second line: the marks of the second line

The three marks of the word `forceWord` satisfy the equation of `ForceEq`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fbi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F

variable {r : Radial} {w v α β : ℝ}

theorem order (h : Marked r (forceWord w v α β)) (t : ℝ≥0) :
    r.W t ≤ r.V 0 t ∧ r.V 0 t ≤ r.V 1 t ∧ r.V 1 t ≤ r.V 2 t + 2 * π ∧ r.V 2 t + 2 * π ≤ r.W t + 2 * π := by
  obtain ⟨-, -, -, h4⟩ := h
  have ho := (h4 t).1
  have e0 : (r.atCut (forceWord w v α β) t).gap (0 : Fin 3) = r.V 0 t - r.W t := by
    show r.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _
    push_cast; ring
  have e1 : (r.atCut (forceWord w v α β) t).gap (1 : Fin 3) = r.V 1 t - r.W t := by
    show r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _
    push_cast; ring
  have e2 : (r.atCut (forceWord w v α β) t).gap (2 : Fin 3) = r.V 2 t + 2 * π - r.W t := by
    show r.V 2 t + 2 * π * ((1 : ℤ) : ℝ) - r.W t = _
    push_cast; ring
  have a1 := ho.1 (show (0 : Fin 3) ≤ (1 : Fin 3) by decide)
  have a2 := ho.1 (show (1 : Fin 3) ≤ (2 : Fin 3) by decide)
  have b0 := (ho.2 (0 : Fin 3)).1
  have b2 := (ho.2 (2 : Fin 3)).2
  rw [e0] at a1 b0
  rw [e1] at a1 a2
  rw [e2] at a2 b2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- One mark, given its place `c` at the time 0 with the turn. -/
theorem force_of (h : Marked r (forceWord w v α β)) (i : Fin 3) (o c : ℝ)
    (ho : ∀ t, r.gap (forceWord w v α β) i t = r.V i.val t + o - r.W t) (hc : (forceWord w v α β).v i = c)
    (hm : ∀ t, r.V i.val t + o - r.W t ∈ Icc 0 (2 * π)) :
    ForceEq r.W (fun t => r.V i.val t + o - r.W t) ∧ r.V i.val 0 = c := by
  have e : r.gap (forceWord w v α β) i = fun t => r.V i.val t + o - r.W t := funext ho
  obtain ⟨h1, -, -, h4⟩ := h
  have hv : ∀ t, noCollisionTime (fun t => r.V i.val t + o - r.W t) t ∧ r.V i.val t = c + cotInt (fun t => r.V i.val t + o - r.W t) t := fun t => by
    have h5 := (h4 t).2.2 i
    rw [e, hc] at h5
    exact h5
  have h0 : r.V i.val 0 = c := by
    rw [(hv 0).2]
    simp [cotInt]
  refine ⟨⟨((h1.2.1 i.val).add continuous_const).sub h1.1, hm, fun t => (hv t).1, fun t => ?_⟩, h0⟩
  have := (hv t).2
  rw [h0]
  linarith

theorem force0 (h : Marked r (forceWord w v α β)) : ForceEq r.W (fun t => r.V 0 t + 0 - r.W t) ∧ r.V 0 0 = v :=
  force_of h 0 0 v (fun t => by show r.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = r.V 0 t + 0 - r.W t; push_cast; ring) rfl
    fun t => by
      obtain ⟨a, b, c, d⟩ := order h t
      constructor <;> simp only [Fin.val_zero] <;> linarith

theorem force1 (h : Marked r (forceWord w v α β)) : ForceEq r.W (fun t => r.V 1 t + 0 - r.W t) ∧ r.V 1 0 = w :=
  force_of h 1 0 w (fun t => by show r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = r.V 1 t + 0 - r.W t; push_cast; ring) rfl
    fun t => by
      obtain ⟨a, b, c, d⟩ := order h t
      constructor <;> simp only [Fin.val_one] <;> linarith

theorem force2 (h : Marked r (forceWord w v α β)) : ForceEq r.W (fun t => r.V 2 t + 2 * π - r.W t) ∧ r.V 2 0 = v :=
  force_of h 2 (2 * π) v (fun t => by show r.V 2 t + 2 * π * ((1 : ℤ) : ℝ) - r.W t = r.V 2 t + 2 * π - r.W t; push_cast; ring) rfl
    fun t => by
      obtain ⟨a, b, c, d⟩ := order h t
      constructor <;> simp only [Fin.val_two] <;> linarith

variable {t s : ℝ≥0} {Θ : ℝ → ℝ}

/-- Below a mark. -/
theorem keep_lt {o : ℝ} {i : ℕ} (hW : Continuous r.W) (hF : ForceEq r.W (fun t => r.V i t + o - r.W t)) (hB : Back r.W s t Θ) (h : Θ t < r.V i t + o) :
    ∀ u ∈ Icc s t, r.V i t + o - Θ t ≤ r.V i u + o - Θ u := fun u hu => by
  have := gap_keep hW hF hB (σ := 1) (Or.inl rfl) (by linarith) u hu
  linarith

/-- Above a mark. -/
theorem keep_gt {o : ℝ} {i : ℕ} (hW : Continuous r.W) (hF : ForceEq r.W (fun t => r.V i t + o - r.W t)) (hB : Back r.W s t Θ) (h : r.V i t + o < Θ t) :
    ∀ u ∈ Icc s t, Θ t - (r.V i t + o) ≤ Θ u - (r.V i u + o) := fun u hu => by
  have := gap_keep hW hF hB (σ := -1) (Or.inr rfl) (by linarith) u hu
  linarith

end IGBlueprint.Lib.N79_1Fbi
