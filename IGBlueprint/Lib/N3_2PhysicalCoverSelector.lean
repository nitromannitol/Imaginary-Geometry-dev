import IGBlueprint.Lib.N3_2ActualColumnSampleHull
import IGBlueprint.Lib.N3_2ActualFiniteTargetCoupling

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4 A1EightSeed

/-- A covering rectangle is read from the physical curve prefix
itself, via the actual capacity and containment of dense trace
samples. This is a Borel predicate on any sample record. -/
def physicalPrefixCovered (γ : ℝ≥0→ℂ) (u : ℝ≥0) (E : Set ℂ) (N : ℝ≥0) : Prop :=
    physicalPrefixCapacity γ u≤ENNReal.ofReal (2*N) ∧
    ∀ q : ℚ,0<min u (q:ℝ).toNNReal→γ (min u (q:ℝ).toNNReal)∈E

theorem measurableSet_physicalPrefixCovered {Ω : Type} [MeasurableSpace Ω]
    {γ : Ω→ℝ≥0→ℂ} (hm : ∀ t,Measurable (fun ω=>γ ω t))
    (u N : ℝ≥0) {E : Set ℂ} (hE : MeasurableSet E) :
    MeasurableSet {ω | physicalPrefixCovered (γ ω) u E N} := by
  unfold physicalPrefixCovered
  rw [setOf_and,setOf_forall]
  refine (measurableSet_le (measurable_physicalPrefixCapacity hm u) measurable_const).inter
    (MeasurableSet.iInter fun q=>?_ )
  by_cases hq : 0<min u (q:ℝ).toNNReal
  · simpa [hq] using (hE.preimage (hm (min u (q:ℝ).toNNReal)))
  · simp [hq]

/-- For the simple original trace before its actual lifetime, the
Borel capacity/containment predicate is exactly the event the
lifetime-capped enclosure stop has reached that physical prefix.
The stop itself remains in the enclosure by the existing protection
theorem. -/
theorem physicalPrefixCovered_iff_exit {w : ℝ≥0→ℝ} {ζ : ℝ≥0∞} {E : Set ℂ} {N s u : ℝ≥0}
    (hs : (s:ℝ≥0∞)<ζ) {γ : ℝ≥0→ℂ} (hγ : ContinuousOn γ (Icc 0 u))
    (hγ0 : γ 0=0) (hγH : ∀ t∈Ioc 0 u,γ t∈H) (hE : IsOpen (H\E))
    (hHull : γ '' Ioc 0 u=fwdHull (Strip.extPath w) s)
    (hCap : physicalPrefixCapacity γ u=ENNReal.ofReal (2*s))
    (hStop : fwdHull (Strip.extPath w) (lifeExit w ζ E N)⊆E) :
    physicalPrefixCovered γ u E N ↔ s≤lifeExit w ζ E N := by
  unfold physicalPrefixCovered
  rw [hCap,←physicalPrefix_inside_iff_sample hγ hE hγ0 hγH,hHull]
  have hCapEq : ENNReal.ofReal (2*(s:ℝ))≤ENNReal.ofReal (2*(N:ℝ)) ↔ s≤N := by
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity),mul_le_mul_left (show (0:ℝ)<2 by norm_num),NNReal.coe_le_coe]
  rw [hCapEq]
  constructor
  · rintro ⟨hsN,hK⟩
    exact le_lifeExit hsN (fun t ht=>⟨(ENNReal.coe_lt_coe.2 ht).trans hs,
      ((fwdHull_mono).1 (NNReal.coe_le_coe.2 ht.le)).trans hK⟩)
  · intro he
    exact ⟨he.trans lifeExit_le,((fwdHull_mono).1 (NNReal.coe_le_coe.2 he)).trans hStop⟩

/-- Least covering index is a countable Borel selector. Minimality
ensures that different rectangle choices are disjoint. -/
def leastCoverEvent {Ω : Type} (C : ℕ→Set Ω) (m : ℕ) : Set Ω :=
  C m\⋃ j∈Iio m,C j

theorem measurableSet_leastCoverEvent {Ω : Type} [MeasurableSpace Ω]
    {C : ℕ→Set Ω} (hC : ∀ m,MeasurableSet (C m)) (m : ℕ) :
    MeasurableSet (leastCoverEvent C m) :=
  (hC m).diff (MeasurableSet.biUnion (Set.to_countable _) (fun j _=>hC j))

theorem leastCoverEvent_pairwise {Ω : Type} (C : ℕ→Set Ω) :
    Pairwise (Disjoint on leastCoverEvent C) := by
  intro m n hmn
  apply Set.disjoint_left.2
  intro ω hm hn
  rcases lt_or_gt_of_ne hmn with h|h
  · exact hn.2 (mem_iUnion.2 ⟨m,mem_iUnion.2 ⟨h,hm.1⟩⟩)
  · exact hm.2 (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨h,hn.1⟩⟩)

theorem iUnion_leastCoverEvent {Ω : Type} (C : ℕ→Set Ω) :
    (⋃ m,leastCoverEvent C m)=⋃ m,C m := by
  ext ω
  constructor
  · rintro ⟨m,hm⟩
    exact mem_iUnion.2 ⟨m,hm.1⟩
  · intro h
    have he : ∃ m,ω∈C m := mem_iUnion.1 h
    let m := Nat.find he
    refine mem_iUnion.2 ⟨m,Nat.find_spec he,?_⟩
    intro h'
    obtain ⟨j,hj⟩ := mem_iUnion.1 h'
    obtain ⟨hjm,hj⟩ := mem_iUnion.1 hj
    exact (Nat.find_min' he hj).not_gt hjm

end IGBlueprint.Lib.N3_2
