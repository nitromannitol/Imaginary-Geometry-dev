import IGBlueprint.Lib.N34_4OfChordMeas
import MoT.S05M2Def
import MoT.SrfCut

/-!
# 13.C2, words: a piece between two walls as a point of a Polish space

The sectors are measurable because the pieces are Borel functions of the walls. A piece with the point `z` in its
domain is written as a `Code`: its chart on the closed half-plane and the times on the two walls, with the chart
normalized by `|F⁻¹(z)| = 1`. `IsCode` is a Borel relation, and between good walls the code is unique (13.C0).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel
open MoT.S05M2 (cpt Disky rmap)
open scoped ComplexConjugate

namespace MoT.S13C2

attribute [local instance] sphMetric sph_secondCountable

instance compact_cl : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- What is left of the window `V` between the two walls. -/
def gap (V : Window) (A : Side → Curve) : Window :=
  ⟨points V ∩ pt ⁻¹' ((A .left).trace ∪ (A .right).trace)ᶜ, V.isOpen.inter
    (((Lib.N9_8.isClosed_trace _).union (Lib.N9_8.isClosed_trace _)).isOpen_compl.preimage OnePoint.continuous_coe)⟩

/-- The Moebius map of the half-plane onto the disk which takes `w` to `0`. -/
def mob (w v : ℂ) : ℂ := (v - w) / (v - conj w)

/-- The real ray on the side `s`, from `0` to `∞`, with times in `[0,1]`. -/
def rayPt (s : Side) (t : unitInterval) : Sph := if (t : ℝ) < 1 then realPt (s.sign * (t / (1 - t))) else pole

theorem rayPt_mem (s : Side) (t : unitInterval) : rayPt s t ∈ closure half := by
  unfold rayPt; split_ifs
  · exact Lib.N34_4.OfChordMeas.real_mem_cl _
  · exact Lib.N34_4.OfChordMeas.pole_mem_cl

theorem pt_mem_cl {v : ℂ} (hv : v ∈ H) : pt v ∈ closure half := subset_closure ⟨v, hv, rfl⟩

/-- The point `F⁻¹(z)` of the half-plane, a rotation, the chart, and the times on the two walls. -/
abbrev Code : Type := ℂ × ℂ × C(closure half, Sph) × (Side → C(unitInterval, ℝ))

/-- `q` is the code of a piece of `V` between the walls `A` whose domain contains `z`. -/
structure IsCode (V : Window) (A : Side → Curve) (z : ℂ) (q : Code) : Prop where
  disky : Disky (gap V A) z
  base : q.1 ∈ H
  unit : ‖q.1‖ = 1
  rot : ‖q.2.1‖ = 1
  chart : ∀ v (hv : v ∈ H), q.2.2.1 ⟨pt v, pt_mem_cl hv⟩ = pt (rmap (gap V A) z (q.2.1 * mob q.1 v))
  wall : ∀ s t, q.2.2.1 ⟨rayPt s t, rayPt_mem s t⟩ = (A s).rep (projIcc 0 1 zero_le_one (q.2.2.2 s t))
  mono : ∀ s, StrictMono (q.2.2.2 s)
  low : ∀ s, 0 ≤ q.2.2.2 s 0
  high : ∀ s, q.2.2.2 s 1 ≤ 1

open scoped Classical in
/-- The chart as a map of the sphere. -/
def Code.map (q : Code) : SphereMap := fun y => if h : y ∈ closure half then q.2.2.1 ⟨y, h⟩ else pole

/-- The piece with the code `q`. -/
def Code.piece (q : Code) (V : Window) (A : Side → Curve) (z : ℂ) : Piece where
  U := onSphere (cpt (gap V A) z)
  F := q.map
  a s := q.2.2.2 s 0
  b s := q.2.2.2 s 1
  u s x := q.2.2.2 s (projIcc 0 1 zero_le_one (x / (1 + x)))

theorem Code.map_eq (q : Code) {y : Sph} (h : y ∈ closure half) : q.map y = q.2.2.1 ⟨y, h⟩ := dite_eq_left h

end MoT.S13C2
