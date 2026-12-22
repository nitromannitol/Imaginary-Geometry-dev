import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N2_3Obs

/-! Node 34.3, card 14 (input of the reading of the left side): on the event that
`w` lies in the right open side, the closure of the window of the disk lens at `w`
misses the left open side. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

/-- Two curves whose traces meet only in the common frontier have disjoint open sides. -/
theorem open_sides_disjoint {c : Contour} {z : ℂ} {A B : Curve} (h : c.commonBoundary z A B) :
    Disjoint (points (c.openSide z .right)) (points (c.openSide z .left)) := by
  rw [disjoint_left]
  intro p hr hl
  have hr' : p ∈ interior (pt ⁻¹' (c.side z .right).trace) := hr
  have hl' : p ∈ interior (pt ⁻¹' (c.side z .left).trace) := hl
  have hopen : IsOpen (pt '' interior (pt ⁻¹' (c.side z .right).trace)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  have hsub : pt '' interior (pt ⁻¹' (c.side z .right).trace) ⊆ (c.side z .right).trace := by
    rintro q ⟨y, hy, rfl⟩
    have := interior_subset (s := pt ⁻¹' (c.side z .right).trace) hy
    exact this
  have hint : pt p ∈ interior (c.side z .right).trace :=
    interior_maximal hsub hopen ⟨p, hr', rfl⟩
  have hS : pt p ∈ insert pole (A.trace ∪ B.trace) := by
    rw [← h.2.2]
    exact ⟨interior_subset (s := pt ⁻¹' (c.side z .left).trace) hl',
      interior_subset (s := pt ⁻¹' (c.side z .right).trace) hr'⟩
  rw [← h.2.1 .right] at hS
  exact hS.2 hint

variable {Ω : Type} [MeasurableSpace Ω]

theorem window_misses_left (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (h32_3 : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
      (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray), flowing k →
      IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      let H₀ := reduceField (period k) ∘ h
      let c := planeContour k ∘ H₀
      let Z := fun x => ((L x).ground,(L x).companion (R x))
      let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
      (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
      Recovers P (fun x => (c x).side z .left)
        (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
      Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    ∀ᵐ x ∂J, Disjoint (closure (points ((l x).window z))) (points ((c x).openSide z .left)) := by
  intro c d J l
  have hflow : flowing k := (Parameters k hk hu).1
  have hW := (h32_3 k P z h L R hflow hp hl hr).2.2.2.2
  have hF := Future k P z h L R h32_2 h32_3 hk hu hp hl hr
  have hJ : J ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hA : AEMeasurable (fun x => (c x).openSide z .right) P := by
    obtain ⟨hZ, f, hf, hfe⟩ := hW.1 .right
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
  exact (open_sides_disjoint hx2.2.2.1).closure_left ((c x).openSide z .left).isOpen

end IGBlueprint.Lib.N34_3
