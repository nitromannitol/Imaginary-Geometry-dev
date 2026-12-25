import MoT.Anc12Weld

/-!
# 12-E1, words: the three arcs of a configuration of §12.2, and what it means that two of them match by length
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint MoT.Anc

namespace MoT.S12E1

/-- The union of the three arcs: the chord and the two closed real rays, with the ends `0` and `∞`. -/
def arcs (x : Weld) : Set Sph := x.c.trace ∪ insert pole (range realPt)

/-- `p` is a piece of the configuration `x` on the side `s`. -/
def PieceOf (x : Weld) (s : Side) (p : Piece) : Prop := IsPiece half (walls (sideOf s) fun _ => x.c) p

/-- **The map of the three arcs which preserves the lengths.** `φ` is one homeomorphism of the union of the arcs
of `x` onto that of `y`; it is `τ` in the times of the chords, and `ρ` on the real line. -/
structure ArcMatch (x y : Weld) (φ : SphereMap) (τ ρ : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (arcs x)
  bij : BijOn φ (arcs x) (arcs y)
  zero : φ (pt 0) = pt 0
  top : φ pole = pole
  /-- on the chord -/
  time_mono : StrictMonoOn τ (Icc 0 1)
  time_cont : ContinuousOn τ (Icc 0 1)
  time_onto : τ '' Icc 0 1 = Icc 0 1
  chord : ∀ t ∈ Icc (0 : ℝ) 1, φ (x.c.run t) = y.c.run (τ t)
  seam : ∀ t ∈ Icc (0 : ℝ) 1,
    y.seam (pt ⁻¹' (y.c.run '' Ioo 0 (τ t))) = x.seam (pt ⁻¹' (x.c.run '' Ioo 0 t))
  /-- on the two rays -/
  real_mono : StrictMono ρ
  real_cont : Continuous ρ
  real_onto : Function.Surjective ρ
  real_zero : ρ 0 = 0
  real : ∀ a : ℝ, φ (realPt a) = realPt (ρ a)
  ray : ∀ s : Side, ∀ a : ℝ, 0 ≤ a →
    y.ray (raySet s (Ioc 0 |ρ (s.sign * a)|)) = x.ray (raySet s (Ioc 0 a))
  /-- the same for the whole measures -/
  seam_map : x.seam.map (localCoord φ) = y.seam
  ray_map : x.ray.map ρ = y.ray

/-- **The components correspond.** On each side both configurations have lists of the pieces, each component once,
such that pieces with one number have the same field in their charts, and the map `φ` of the arcs is on the whole
boundary the change from the first chart to the second one. -/
def PieceMatch (γ : ℝ) (x y : Weld) (φ : SphereMap) : Prop :=
  ∀ s : Side, ∃ (J : Set ℕ) (p q : ℕ → Piece),
    (∀ m ∈ J, PieceOf x s (p m) ∧ PieceOf y s (q m) ∧
      chg γ hWin (localCoord (p m).F) x.h = chg γ hWin (localCoord (q m).F) y.h ∧
      ∀ r : ℝ, φ ((p m).F (realPt r)) = (q m).F (realPt r)) ∧
    (∀ p', PieceOf x s p' → ∃ m ∈ J, (p m).U = p'.U) ∧ (∀ q', PieceOf y s q' → ∃ m ∈ J, (q m).U = q'.U) ∧
    InjOn (fun m => (p m).U) J ∧ InjOn (fun m => (q m).U) J

end MoT.S12E1
