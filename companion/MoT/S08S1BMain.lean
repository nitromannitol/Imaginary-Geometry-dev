import MoT.S09H
import MoT.S16C4
import MoT.Sk08d
import MoT.S08E2A

/-!
# Piece 8.S1b: each component of the slit plane is a piece

Text: `paper/parts/12-inward.tex`, lines 1 to 13 ("Cut along the curve and order the marked components from zero to infinity").
(The file name `S08S1B.lean` belongs to part B of piece 8.S1, therefore this file is `S08S1BMain.lean`.)

* Outward curve: `S16C4.comps_are_pieces`.
* Inward curve read backwards, for one ray: `thick` (`w ≥ k/2`, the strip chart and the walls of 8g; the slit plane is connected) and
  `thin` (`w < k/2`, each component belongs to a gap by 8d, and the lens chart of the gap gives the piece). Both use the charts of piece 9h.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S08S1B

open Anc7 Anc8 S08C S08D S08S1 S09H Sk09

/-- Each component of the plane without the curve is a piece. -/
def AllPieces (c : Curve) : Prop :=
  ∀ U, IsComp (planeRegion \ c.trace) U → ∃ p, IsPiece planeRegion (slitWalls fun _ => c) p ∧ p.U = U

section
variable {a : PlaneRay} {τ : ℝ → ℝ} (c : Clock a τ)
include c

/-- `w ≥ k/2`, one ray: the slit plane is connected, and it is a piece. -/
theorem thick {ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (hψ : S08G.SlitChart a ψ) (hw : S08G.Walls a ψ x₁ x₂) : AllPieces (inwardCurve a) := by
  intro U hU
  obtain ⟨w, sp⟩ := thick_piece c hψ hw
  obtain ⟨P, hP, -, hp, -⟩ := sp.exists_piece
  refine ⟨P, hp, ?_⟩
  have h1 : P.U = planeRegion \ (inwardCurve a).trace := by
    rw [hP, ← slitReg_inward c, slitReg, union_self]
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨z', -, e⟩ := hp.1
  have e' : P.U = connectedComponentIn (planeRegion \ (inwardCurve a).trace) z' :=
    e.trans (congrArg (fun A : Region => connectedComponentIn (planeRegion \ A) z') (union_self (inwardCurve a).trace))
  have h2 : z ∈ connectedComponentIn (planeRegion \ (inwardCurve a).trace) z' := by rw [← e', h1]; exact hz
  rw [e']; exact connectedComponentIn_eq h2

/-- `w < k/2`, one ray: each component is the one of a gap, and this is a piece. -/
theorem thin (G : GapGeom a) : AllPieces (inwardCurve a) := by
  intro U hU
  have hc := G.ln.fine.cont
  have he := G.ln.fine.exp
  obtain ⟨V, hV, rfl⟩ := comp_of_sphere c (show IsComp (slitReg (inwardCurve a)) U by rwa [slitReg, union_self])
  obtain ⟨z, ⟨z1, z2, z3, z4⟩, -⟩ := G.all _ (comp_slit hV)
  let g : SlitGap a := ⟨(max z.1.1 z.1.2, max z.2.1 z.2.2), (collisions_eq G).symm ▸ z3⟩
  obtain ⟨f, hf⟩ := exists_field G 1 0 g
  obtain ⟨x, hx, y, hy, mx, my, P, hP, -, hp, -⟩ := gap_piece G c g hf
  have inj : ∀ {p q : ℝ × ℝ}, p ∈ contactPairs a.tipLog → q ∈ contactPairs a.tipLog → max p.1 p.2 = max q.1 q.2 → p = q :=
    fun hp hq h => S08E2.pair_of_max G.ln hc he hp hq h
  refine ⟨P, hp, ?_⟩
  have h1 : Inv.inv '' (Inv.inv '' V) = V := by rw [image_image]; simp
  rw [hP, inj hx z1 mx, inj hy z2 my, cell, z4, h1]

end

/-- Almost surely each component of the plane without the inward curve is a piece. -/
theorem ae_inward {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) : ∀ᵐ a ∂wpLaw k (w - 2) 0, AllPieces (inwardCurve a) := by
  rcases le_or_gt (k / 2) w with h | h
  · filter_upwards [ae_clock hk0 hk hw, (S08G.noncolliding hk0 hk h).1] with a ⟨_, τ, c⟩ ⟨⟨ψ, hψ⟩, h2⟩
    obtain ⟨x₁, x₂, hx⟩ := (h2 ψ hψ).2.1
    exact thick c hψ hx
  · filter_upwards [ae_clock hk0 hk hw, ae_gapGeom hk0 hk hw h] with a ⟨_, τ, c⟩ G using thin c G

section
attribute [-instance] curveTopology

/-- The same for the law of the curve of 9.1. -/
theorem ae_oriented {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∀ᵐ c ∂zipperOrientedLaw γ w, AllPieces c := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hprob : IsProbabilityMeasure (wpLaw (γ ^ 2) (w - 2) 0) := (N73_1Fin.wp_law (ρ := w - 2) 0 hk (by linarith)).1
  have hs : IsProbabilityMeasure (wpTrace (γ ^ 2) (w - 2) 0) := by
    have := (N73_1Fin.wp_law (ρ := w - 2) 0 hk (by linarith)).1
    unfold wpTrace; infer_instance
  have m1 : Measurable fun A : Curve => A.map invert := (N17_2Chart.continuous_mapCurve SphereTopology.continuous_invert).measurable
  have m2 : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hp : (⟨γ ^ 2, w - 2, 0⟩ : Seed).good := ⟨hk, by show -2 < w - 2; linarith⟩
  have h1 := S08C.ae_ln hp hk4
  have h2 := N24_5.planeLaw_rayLaw hp
  rw [show (⟨γ ^ 2, w - 2, 0⟩ : Seed).rayLaw = wpLaw (γ ^ 2) (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at h1 h2
  have h2' : PlaneLaw (γ ^ 2) (w - 2) 0 (wpLaw (γ ^ 2) (w - 2) 0) := by simpa [Seed.μ] using h2
  have h := N76_7Fin.ae_path (S := {e : PlaneRay | AllPieces (inwardCurve e)}) (P := wpLaw (γ ^ 2) (w - 2) 0) (by
    filter_upwards [h1, ae_inward hk hk4 hw, h2'.2.1] with e he hX hg
    exact ⟨hX, ⟨he.fine.gen, S12R4.tendsto_ray he⟩, hg.2.1⟩)
  unfold zipperOrientedLaw thinInwardLaw
  rw [Measure.map_map m2 m1]
  refine N78_Mhd.ae_map_of_ae _ (m2.comp m1) _ ?_
  unfold wpTrace
  filter_upwards [h] with c ⟨e, he, hec⟩
  exact hec ▸ he

end

/-- **8.S1b.** For both laws of the slit (outward whole-plane `SLE_{γ²}(w-2)`, and the inward curve of 9.1 read from `0` to `∞`), all `γ ∈ (0,2)`, `w > 0`:
almost surely every component of the plane without the slit is a piece. So `coneCut` misses no component. -/
theorem comps_are_pieces {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (b : Bool) :
    ∀ᵐ c ∂Sk08.slitLaw γ w b, ∀ U, IsComp (planeRegion \ c.trace) U →
      ∃ p, IsPiece planeRegion (slitWalls fun _ => c) p ∧ p.U = U := by
  cases b
  · exact S16C4.comps_are_pieces (by have := hγ.1; positivity) (by nlinarith [hγ.1, hγ.2]) hw
  · exact ae_oriented hγ hw

end MoT.S08S1B
