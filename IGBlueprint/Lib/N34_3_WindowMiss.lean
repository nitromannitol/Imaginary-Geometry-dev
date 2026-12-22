import IGBlueprint.Lib.N34_4SideRead
import IGBlueprint.Lib.N34_3_Parameters
import IGBlueprint.Lib.N2_3Obs

/-! Node 34.3, card 14 (input of the reading of the left side): on the event that
`w` lies in the right open side, the closure of the window of the disk lens at `w`
misses the left open side, so the left side is read off the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem window_misses_left (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    ∀ᵐ x ∂J, Disjoint (closure (points ((l x).window z))) (points ((c x).openSide z .left)) := by
  intro c d J l
  have hflow : flowing k := (Parameters k hk hu).1
  have hF := IGBlueprint.Lib.N34_4.ae_atArea k hflow P z h L (π/2) h32_2 hl
  have hJ : J ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hA : AEMeasurable (fun x => (c x).openSide z .right) P := by
    obtain ⟨hZ, f, hf, hfe⟩ := hs.1 .right
    exact (hf.comp_aemeasurable hZ).congr hfe
  have hS : MeasurableSet {V : Window | w ∈ points V} := by
    have := N2_3.measurableSet_subset_window (K := {w}) isCompact_singleton
    simpa only [singleton_subset_iff] using this
  have hmem : ∀ᵐ x ∂J, w ∈ points ((c x).openSide z .right) :=
    ae_restrict_mem₀ (hA.nullMeasurable hS)
  filter_upwards [hJ.ae_le hg, hJ.ae_le hF, hmem] with x hx1 hx2 hx3
  obtain ⟨⟨l', hl1, hl2⟩, hall⟩ := hx1
  have hw : w - z ∈ l'.physical := by
    have h1 : w ∈ points (l'.window z) := by rw [(hall l' hl1).1]; exact hx3
    have h2 : w ∈ (fun y => y + z) '' l'.physical :=
      interior_subset (s := (fun y => y + z) '' l'.physical) h1
    obtain ⟨y, hy, rfl⟩ := h2
    simpa using hy
  have hspec : (l x).atWalls k (d x) .right ∧ (l x).scaled ∧ w - z ∈ (l x).physical :=
    Classical.epsilon_spec (p := fun m : Lens => m.atWalls k (d x) .right ∧ m.scaled ∧
      w - z ∈ m.physical) ⟨l', hl1, hl2, hw⟩
  rw [(hall _ hspec.1).1]
  exact (IGBlueprint.Lib.N34_4.openSides_disjoint hx2 z).symm.closure_left
    ((c x).openSide z .left).isOpen

/-- The left side curve is read from the walls and the field off the right disk. -/
theorem side_read (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    ∃ f : Walls × Patch → Curve, Measurable f ∧
      (fun x => (c x).side z .left) =ᵐ[J]
        (fun x => f (d x, offDisk (l x) z (wallSection k L h x))) := by
  intro c d J l
  have hsep := window_misses_left k P z h L R h32_2 hk hu hp hl hr hg hs w
  refine IGBlueprint.Lib.N34_4.side_off k P z h L R hs J
    Measure.restrict_le_self.absolutelyContinuous l ?_
  filter_upwards [hsep] with x hx
  exact hx.symm

end IGBlueprint.Lib.N34_3
