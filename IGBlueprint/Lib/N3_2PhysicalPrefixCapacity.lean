import IGBlueprint.Lib.N3_2CompactPrefixExtension
import InteractingSLE.Spec.Sec5.CrossRestartLawMeas
import InteractingSLE.Spec.Restart.ClockMeasCap
import InteractingSLE.Spec.ZhanGT4.A1EightSeedExit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4

/-- Countable path samples suffice to read the half-plane capacity
of a continuous physical prefix. This read is Borel even for a
candidate path that has not yet been shown continuous. -/
def physicalSampleTimes (u : ℝ≥0) : Set ℝ≥0 := range (fun q : ℚ=>min u (q:ℝ).toNNReal)

def physicalPrefixCapacity (γ : ℝ≥0→ℂ) (u : ℝ≥0) : ℝ≥0∞ :=
  WholeField.hcapHit (γ '' physicalSampleTimes u)

theorem measurable_physicalPrefixCapacity {Ω : Type} [MeasurableSpace Ω]
    {γ : Ω→ℝ≥0→ℂ} (hm : ∀ t,Measurable (fun ω=>γ ω t)) (u : ℝ≥0) :
    Measurable (fun ω=>physicalPrefixCapacity (γ ω) u) :=
  Sec5.CrossRestart.measurable_hcapHit_image_of_countable (countable_range _) hm

/-- The countable grid hit capacity agrees exactly with the actual
entire continuous prefix; each open excluded grid region is hit by
the dense samples iff it is hit by the full path. -/
theorem physicalPrefixCapacity_eq_full {γ : ℝ≥0→ℂ} {u : ℝ≥0}
    (hγ : ContinuousOn γ (Icc 0 u)) :
    physicalPrefixCapacity γ u=WholeField.hcapHit (γ '' Icc 0 u) := by
  let C (r : ℝ) := min u r.toNNReal
  have hC : Continuous C := continuous_const.min Real.continuous_toNNReal
  have hMaps : MapsTo C univ (Icc 0 u) := fun r _=>⟨bot_le,min_le_left _ _⟩
  have hFull : Continuous (fun r : ℝ=>γ (C r)) := hγ.comp_continuous hC (fun r=>hMaps (mem_univ r))
  have hAvoid (V : Set ℂ) (hV : IsOpen V) :
      Disjoint (γ '' physicalSampleTimes u) V ↔ Disjoint (γ '' Icc 0 u) V := by
    constructor
    · intro h
      apply Set.disjoint_left.2
      rintro z ⟨s,hs,rfl⟩ hsV
      have hr (q : ℚ) : γ (C q)∉V :=
        fun hq=>Set.disjoint_left.1 h ⟨C q,⟨q,rfl⟩,rfl⟩ hq
      have hAll : γ (C (s:ℝ))∉V := Rat.denseRange_cast.induction_on
        (p:=fun r : ℝ=>γ (C r)∉V) s (hV.isClosed_compl.preimage hFull) hr
      exact hAll (by simpa [C,hs.2] using hsV)
    · intro h
      exact h.mono_left (image_mono fun t ht=>by
        obtain ⟨q,rfl⟩ := ht
        exact ⟨bot_le,min_le_left _ _⟩)
  unfold physicalPrefixCapacity WholeField.hcapHit
  have he (n : ℕ) (s : Finset (ℤ×ℕ)) :
      Disjoint (γ '' physicalSampleTimes u) (H\WholeField.gridUnion n s) ↔
      Disjoint (γ '' Icc 0 u) (H\WholeField.gridUnion n s) :=
    hAvoid _ (isOpen_H.sdiff (WholeField.isClosed_gridUnion n s))
  simp only [he]

/-- On a genuine simple source trace, the recovered physical
capacity is twice the original own time. The zero seed point has
no effect on the filled half-plane hull. -/
theorem physicalPrefixCapacity_eq_own {w : ℝ→ℝ} (hw : Continuous w) (hw0 : w 0=0)
    {γ : ℝ≥0→ℂ} {u s : ℝ≥0} (hγ : ContinuousOn γ (Icc 0 u)) (hγ0 : γ 0=0)
    (hγH : ∀ t∈Ioc 0 u,γ t∈H)
    (hHull : γ '' Ioc 0 u=fwdHull w s) :
    physicalPrefixCapacity γ u=ENNReal.ofReal (2*(s:ℝ)) := by
  rw [physicalPrefixCapacity_eq_full hγ]
  have he : WholeField.hcapHit (γ '' Icc 0 u)=WholeField.hcapHit (γ '' Ioc 0 u) := by
    unfold WholeField.hcapHit
    have hh (n : ℕ) (t : Finset (ℤ×ℕ)) :
        Disjoint (γ '' Icc 0 u) (H\WholeField.gridUnion n t) ↔
        Disjoint (γ '' Ioc 0 u) (H\WholeField.gridUnion n t) := by
      constructor
      · exact fun h=>h.mono_left (image_mono Ioc_subset_Icc_self)
      · intro h
        apply Set.disjoint_left.2
        rintro z ⟨r,hr,rfl⟩ hz
        rcases hr.1.eq_or_lt with he|he
        · rw [←he,hγ0] at hz
          exact (by simpa [H] using hz.1)
        · exact Set.disjoint_left.1 h ⟨r,⟨he,hr.2⟩,rfl⟩ hz
    simp only [hh]
  rw [he,hHull,WholeField.hcapHit_fwdHull hw hw0 s.coe_nonneg]

/-- A relative-closed enclosure contains every point of a genuine
interior simple prefix iff it contains its positive rational samples.
The test, paired with the recovered capacity and cap, selects exactly
the rectangles whose actual stop has reached that prefix. -/
theorem physicalPrefix_inside_iff_sample {γ : ℝ≥0→ℂ} {u : ℝ≥0}
    (hγ : ContinuousOn γ (Icc 0 u)) {E : Set ℂ}
    (hE : IsOpen (H\E)) (hγ0 : γ 0=0) (hγH : ∀ t∈Ioc 0 u,γ t∈H) :
    γ '' Ioc 0 u⊆E ↔ ∀ q : ℚ,0<min u (q:ℝ).toNNReal→γ (min u (q:ℝ).toNNReal)∈E := by
  constructor
  · intro h q hq
    exact h ⟨_,⟨hq,min_le_left _ _⟩,rfl⟩
  · intro h
    rintro z ⟨t,ht,rfl⟩
    have hC : Continuous (fun r : ℝ=>min u r.toNNReal) := continuous_const.min Real.continuous_toNNReal
    have hc : Continuous (fun r : ℝ=>γ (min u r.toNNReal)) :=
      hγ.comp_continuous hC fun _=>⟨bot_le,min_le_left _ _⟩
    have hR (q : ℚ) : γ (min u (q:ℝ).toNNReal)∉H\E := by
      by_cases hq : 0<min u (q:ℝ).toNNReal
      · exact fun hn=>hn.2 (h q hq)
      · have he : min u (q:ℝ).toNNReal=0 := le_antisymm (le_of_not_gt hq) bot_le
        rw [he,hγ0]
        simp [H]
    have he := Rat.denseRange_cast.induction_on (p:=fun r : ℝ=>γ (min u r.toNNReal)∉H\E)
      (t:ℝ) (hE.isClosed_compl.preimage hc) hR
    have hnot : γ t∉H\E := by simpa [min_eq_right ht.2] using he
    by_contra hn
    exact hnot ⟨hγH t ht,hn⟩

end IGBlueprint.Lib.N3_2
