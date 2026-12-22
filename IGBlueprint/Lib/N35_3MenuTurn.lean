import IGBlueprint.Lib.N35_3MenuHalf
import IGBlueprint.Lib.N35_3DiskTurn
/-!
# Node 35.3: the menu from the two statements on interior targets
`menu35_of_disks` derives the words of `menu35` from two statements that are not proved here and
stand as hypotheses: `DiskDisk35` (two interior targets) and `ChordDisk35` (the pole and an interior
target).  The change of target, `disk_turn35`, is proved.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

/-- The branches to two interior targets go on together while the targets are together. -/
def DiskDisk35 : Prop :=
  ∀ (K : ℝ) (w : Word) (_ : 4 < K) (_ : w.branching K)
    (v u : ℂ) (_ : v ∈ H) (_ : u ∈ H) (_ : u ≠ v)
    (_ : interiorGraph K w v) (_ : interiorGraph K w u),
    ∀ᵐ h ∂w.field K, Advance35 half (pt v) (pt u)
      (interiorTarget K w v h) (interiorTarget K w u h)

/-- The branch to the pole and the branch to an interior target go on together while the targets
are together. -/
def ChordDisk35 : Prop :=
  ∀ (K : ℝ) (w : Word) (_ : 4 < K) (_ : w.legal)
    (_ : FieldGraph K w (graphPath K w)) (u : ℂ) (_ : u ∈ H) (_ : interiorGraph K w u),
    ∀ᵐ h ∂w.field K, Advance35 half pole (pt u) (graphPath K w h) (interiorTarget K w u h)

/-- The menu, in the words of the node, from the two statements on interior targets. -/
theorem menu35_of_disks (hdd : DiskDisk35) (hcd : ChordDisk35)
    (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (hg : FieldGraph K w (graphPath K w))
    (hi : ∀ u ∈ H, Inside35 K w f u)
    (hb : ∀ e, e ≠ 0 → boundaryGraph K w e)
    (v u : Sph) (hv : v ∈ closure half) (hu : u ∈ closure half) (hne : u ≠ v) :
    ∃ M : Menu35, ∀ᵐ h ∂w.field K,
      let a := (targetBranch K w v h).map f
      let b := (targetBranch K w u h).map f
      a.start = b.start ∧ Predict35 M h a ∧ Predict35 M h b ∧
        Covers35 M U (f v) (f u) a b := by
  refine menu35_of_half K w hK hw U x y f hf hg hi hb ?_ ?_ ?_ v u hv hu
  · exact fun v hv u hu huv =>
      hdd K w hK hw v u hv hu huv (hi v hv).1 (hi u hu).1
  · exact fun u hu => hcd K w hK hw.1 hg u hu (hi u hu).1
  · intro e he u hu
    obtain ⟨u', hu', hm, hi', ht⟩ := disk_turn35 K w hK hw e he (hb e he) u hu (hi u hu).1
    exact edge_of_chord K (by linarith) w e he (hb e he) u u' hu' hm hi' ht
      (hcd K _ hK (hb e he).1 (hb e he).2.1 u' hu' hi')

end IGBlueprint.Lib.N35_3
