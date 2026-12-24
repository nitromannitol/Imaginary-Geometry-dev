import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.S2_N11_4FirstChord
import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N6_3PieceCoupling

/-!
# Node 11.4: the arcs of two middle chords with the same record

Under an equal record the heights, the flanks, the crossing and the tip agree, so every clause of
`MidChord.Arc` but `inside` passes from one chord to the other.  `inside` follows from two facts,
which are not proved here: the arc misses the other path, and it meets the other region.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

variable {J₀ J₁ : Junction} {κ : Shape} {x y : MidChord}
  {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem heights_of_record (h : x.record J₀ κ = y.record J₀ κ) :
    x.height₀ J₀ κ = y.height₀ J₀ κ ∧ x.height₁ J₁ κ = y.height₁ J₁ κ ∧ x.c = y.c ∧
      x.cross J₀ κ = y.cross J₀ κ := by
  have h0 : x.D₀ = y.D₀ := congrArg (fun z => z.1.1) h
  have h1 : x.D₁ = y.D₁ := congrArg (fun z => z.1.2) h
  refine ⟨?_, ?_, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩
  · simp only [MidChord.height₀, h0]
  · simp only [MidChord.height₁, h1]

/-- The crossing ends at the tip of the path, in the coordinates of the box. -/
theorem cross_finish (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) :
    (x.cross J₀ κ).finish =
      dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) x.P.finish := by
  have hf : (x.past J₀ κ).finish = ((J₀.box κ).F.box.crossing (x.past J₀ κ)).finish := by
    have e : (J₀.box κ).F.box.toW (x.past J₀ κ) = x.past J₀ κ := hx.front.1.symm
    unfold EndBox.crossing
    rw [e]
    show _ = (Curve.part _ 1 0).finish
    rw [Lib.N31_6.finish_part]
    show _ = (((x.past J₀ κ).rev).through _).start
    rw [Lib.N27_4.start_through_eq]
    show _ = (Curve.part _ 1 0).start
    rw [Lib.N31_6.start_part]
    rfl
  show ((J₀.box κ).F.box.crossing (x.past J₀ κ)).finish = _
  rw [← hf]
  exact Lib.N6_3PieceCoupling.map_finish x.P (N17_2Rev.continuous_dilation (Real.exp_pos _))

theorem launch_of_record (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hy : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (h : x.record J₀ κ = y.record J₀ κ) : x.d.launch = y.d.launch := by
  obtain ⟨h0, -, -, hc⟩ := heights_of_record (J₁ := J₁) h
  have e := congrArg Curve.finish hc
  rw [cross_finish hx, cross_finish hy, h0] at e
  rw [hx.tip, hy.tip]
  exact (Lib.N14_2.dilationHomeo (Real.exp_pos _)).injective e

/-- All of `Arc` but `inside` passes to a chord with the same record. -/
theorem arc_of_record (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hy : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (h : x.record J₀ κ = y.record J₀ κ) {m : Curve} (hm : x.Arc J₀ J₁ κ m)
    (hin : m.openTrace ⊆ y.d.region) : y.Arc J₀ J₁ κ m := by
  obtain ⟨h0, h1, -, hc⟩ := heights_of_record (J₁ := J₁) h
  exact
    { simple := hm.simple
      start := hm.start.trans (launch_of_record hx hy h)
      inside := hin
      finish := h1 ▸ hm.finish
      first := h1 ▸ hm.first
      central₀ := by rw [← hc, ← h0]; exact hm.central₀
      central₁ := h1 ▸ hm.central₁
      crossing₁ := h1 ▸ hm.crossing₁
      center₀ := h0 ▸ hm.center₀
      center₁ := h1 ▸ hm.center₁ }

/-- What `inside` asks: the arc misses the other path and meets the other region. -/
theorem inside_of_meets (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hy : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (h : x.record J₀ κ = y.record J₀ κ) {m : Curve} (hm : x.Arc J₀ J₁ κ m)
    (hpre : IsPreconnected m.openTrace) (hmiss : Disjoint m.openTrace y.P.trace)
    (hmeet : (m.openTrace ∩ y.d.region).Nonempty) : m.openTrace ⊆ y.d.region := by
  obtain ⟨-, -, hc, -⟩ := heights_of_record (J₁ := J₁) h
  obtain ⟨zx, -, ex⟩ := hx.region
  obtain ⟨zy, -, ey⟩ := hy.region
  have hsub : m.openTrace ⊆ half \ ((⋃ t, (y.c t).trace) ∪ y.P.trace) := by
    intro p hp
    have h1 := hm.inside hp
    rw [ex] at h1
    have h2 := connectedComponentIn_subset _ _ h1
    refine ⟨h2.1, ?_⟩
    rintro (h3 | h3)
    · exact h2.2 (Or.inl (by rw [hc]; exact h3))
    · exact hmiss.le_bot ⟨hp, h3⟩
  obtain ⟨p, hp, hpr⟩ := hmeet
  rw [ey] at hpr ⊢
  rw [connectedComponentIn_eq hpr]
  exact hpre.subset_connectedComponentIn hp hsub

end Lib.N11_4F
end IGBlueprint
