import IGBlueprint.Lib.N30_2BoundaryUniqueness
import InteractingSLE.Spec.Sobolev.ThinRange

/-! A deterministic countable family of exterior cutoffs suffices for
all compact trace neighborhoods. This is the countable choice needed
for a simultaneous almost-sure positive-part argument. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N30_2CountableCutoffs

open N30_2ExteriorCutoff N30_2BoundaryUniqueness N30_2CompletedMultiplier N30_2EnergyTesting

/-- The closure of a finite union of rational balls is compact. -/
theorem isCompact_closure_ratUnion (S : Finset (ℚ × ℚ × ℚ)) : IsCompact (closure (ratUnion S : Set ℂ)) := by
  let C := ⋃ p ∈ S, closedBall (⟨p.1,p.2.1⟩ : ℂ) p.2.2
  have hC : IsCompact C := S.isCompact_biUnion (fun p _ => isCompact_closedBall _ _)
  have hsub : (ratUnion S : Set ℂ) ⊆ C := by
    intro z hz
    obtain ⟨p,hp,hz'⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨p,hp,ball_subset_closedBall hz'⟩
  exact hC.of_isClosed_subset isClosed_closure (closure_minimal hsub hC.isClosed)

/-- Every compact subset of an open set has a finite rational ball
neighborhood with its closure still in that open set. -/
theorem exists_ratNeighborhood {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ S : Finset (ℚ × ℚ × ℚ), K ⊆ (ratUnion S : Set ℂ) ∧ closure (ratUnion S : Set ℂ) ⊆ O := by
  obtain ⟨W,hWo,hKW,hWO⟩ := normal_exists_closure_subset hK.isClosed hO hKO
  choose p hpW hpsub using fun z : W => exists_ratBall_subset hWo z.2
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover (fun z : W => ratBall (p z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z,hKW hz⟩,hpW _⟩)
  classical
  let S := T.image p
  refine ⟨S,fun z hz => ?_,(closure_mono ?_).trans hWO⟩
  · obtain ⟨z',hz'T,hz'⟩ := mem_iUnion₂.1 (hT hz)
    exact mem_iUnion₂.2 ⟨p z',Finset.mem_image.2 ⟨z',hz'T,rfl⟩,hz'⟩
  · intro z hz
    obtain ⟨p',hp',hz'⟩ := mem_iUnion₂.1 hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.1 hp'
    exact hpsub x hz'

/-- Indices for a fixed countable family of actual exterior cutoffs. -/
def CutoffIdx := {p : Finset (ℚ × ℚ × ℚ) × Finset (ℚ × ℚ × ℚ) //
  closure (ratUnion p.1 : Set ℂ) ⊆ (ratUnion p.2 : Set ℂ)}

instance : Countable CutoffIdx := by unfold CutoffIdx; infer_instance

/-- Choose a cutoff once for each countable rational index. -/
def fixedCutoff (i : CutoffIdx) : ExteriorCutoff (closure (ratUnion i.1.1 : Set ℂ)) (ratUnion i.1.2 : Set ℂ) :=
  Classical.choice (exists_exterior_cutoff (isCompact_closure_ratUnion _) (ratUnion i.1.2).isOpen i.2)

/-- Any existing exterior cutoff can be used at a smaller trace and
larger surrounding neighborhood, preserving the actual energy support. -/
def retargetCutoff {K O K' O' : Set ℂ} (c : ExteriorCutoff K O)
    (hK : K' ⊆ interior c.F) (hO : O ⊆ O') : ExteriorCutoff K' O' where
  F := c.F
  compact := c.compact
  inside := hK
  subset := c.subset.trans hO
  ψ := c.ψ
  smooth := c.smooth
  bounds := c.bounds
  supported := c.supported
  gradCompact := c.gradCompact
  outside := c.outside.mono (compl_subset_compl.2 hO)

/-- For every compact trace and open neighborhood at least one member
of the single countable family has its excluded compact interior
containing that trace and its outer neighborhood contained there. -/
theorem exists_cutoff_index {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ i : CutoffIdx, K ⊆ interior (fixedCutoff i).F ∧ (ratUnion i.1.2 : Set ℂ) ⊆ O := by
  obtain ⟨S,hKS,hSO⟩ := exists_ratNeighborhood hK hO hKO
  obtain ⟨T,hST,hTO⟩ := exists_ratNeighborhood (isCompact_closure_ratUnion S) hO hSO
  let i : CutoffIdx := ⟨(S,T),hST⟩
  exact ⟨i,hKS.trans (subset_closure.trans (fixedCutoff i).inside),subset_closure.trans hTO⟩

/-- The positive-level boundary estimate needs local energy only for
members of the fixed countable cutoff family. -/
theorem le_level_of_countable_energy {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsCompact K) {q : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd q ((U : Set ℂ) \ K)) {a : ℝ} (ha : 0 < a)
    {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) (hOU : O ⊆ U)
    (hnear : ∀ z ∈ ((U : Set ℂ) \ K) ∩ O, q z ≤ a)
    (hloc : ∀ i : CutoffIdx, K ⊆ interior (fixedCutoff i).F → (ratUnion i.1.2 : Set ℂ) ⊆ U →
      ∃ v : supportedEnergy U (fixedCutoff i).Fᶜ, EnergyRep v.1 (fun z => (fixedCutoff i).ψ z*q z)) :
    ∀ z ∈ (U : Set ℂ) \ K, q z ≤ a := by
  obtain ⟨i,hiK,hiO⟩ := exists_cutoff_index hK hO hKO
  let θ := retargetCutoff (fixedCutoff i) hiK hiO
  obtain ⟨j,hjK,hjO⟩ := exists_cutoff_index hK isOpen_interior θ.inside
  let ψ := retargetCutoff (fixedCutoff j) hjK hjO
  obtain ⟨v,hv⟩ := hloc j hjK (hjO.trans (interior_subset.trans (θ.subset.trans hOU)))
  exact le_level_of_nested_cutoffs hUne hU hh ha hnear θ ψ v hv

/-- Pointwise deterministic uniqueness with energy localized only on the
fixed countable family of rational exterior cutoffs. -/
theorem harmonic_zero_of_countable_energy {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsCompact K) {q : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd q ((U : Set ℂ) \ K))
    (hnear : ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ ((U : Set ℂ) \ K) ∩ O, |q z| ≤ a)
    (hloc : ∀ i : CutoffIdx, K ⊆ interior (fixedCutoff i).F → (ratUnion i.1.2 : Set ℂ) ⊆ U →
      ∃ v : supportedEnergy U (fixedCutoff i).Fᶜ, EnergyRep v.1 (fun z => (fixedCutoff i).ψ z*q z)) :
    ∀ z ∈ (U : Set ℂ) \ K, q z = 0 := by
  have hupper (a : ℝ) (ha : 0 < a) : ∀ z ∈ (U : Set ℂ) \ K, q z ≤ a := by
    obtain ⟨O,hO,hKO,hOU,hb⟩ := hnear a ha
    exact le_level_of_countable_energy hUne hU hK hh ha hO hKO hOU
      (fun z hz => (le_abs_self _).trans (hb z hz)) hloc
  have hlocNeg (i : CutoffIdx) (hiK : K ⊆ interior (fixedCutoff i).F) (hiU : (ratUnion i.1.2 : Set ℂ) ⊆ U) :
      ∃ v : supportedEnergy U (fixedCutoff i).Fᶜ, EnergyRep v.1 (fun z => (fixedCutoff i).ψ z*(-q z)) := by
    obtain ⟨v,hv⟩ := hloc i hiK hiU
    refine ⟨-v,fun φ => ?_⟩
    change ⟪N30_2MultiplierRiesz.testVector φ,-v.1⟫ = _
    rw [inner_neg_right,hv φ,← integral_neg]
    congr 1
    funext z
    ring
  have hlower (a : ℝ) (ha : 0 < a) : ∀ z ∈ (U : Set ℂ) \ K, -q z ≤ a := by
    obtain ⟨O,hO,hKO,hOU,hb⟩ := hnear a ha
    exact le_level_of_countable_energy hUne hU hK hh.neg ha hO hKO hOU
      (fun z hz => (neg_le_abs _).trans (hb z hz)) hlocNeg
  intro z hz
  have hp : q z ≤ 0 := by
    by_contra h
    have hq : 0 < q z := lt_of_not_ge h
    linarith [hupper (q z/2) (by positivity) z hz]
  have hn : 0 ≤ q z := by
    by_contra h
    have hq : 0 < -q z := neg_pos.2 (lt_of_not_ge h)
    linarith [hlower (-q z/2) (by positivity) z hz]
  exact le_antisymm hp hn

/-- The almost-sure form requires one exceptional null set per fixed
cutoff, and the countability of the family makes the deterministic
positive-part argument simultaneous on the random compact trace. -/
theorem ae_harmonic_zero_of_countable_energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {K : Ω → Set ℂ} {q : Ω → ℂ → ℝ}
    (hK : ∀ᵐ ω ∂P, IsCompact (K ω)) (hh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (q ω) ((U : Set ℂ) \ K ω))
    (hnear : ∀ᵐ ω ∂P, ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K ω ⊆ O ∧ O ⊆ U ∧
      ∀ z ∈ ((U : Set ℂ) \ K ω) ∩ O, |q ω z| ≤ a)
    (hloc : ∀ i : CutoffIdx, ∀ᵐ ω ∂P, K ω ⊆ interior (fixedCutoff i).F → (ratUnion i.1.2 : Set ℂ) ⊆ U →
      ∃ v : supportedEnergy U (fixedCutoff i).Fᶜ, EnergyRep v.1 (fun z => (fixedCutoff i).ψ z*q ω z)) :
    ∀ᵐ ω ∂P, ∀ z ∈ (U : Set ℂ) \ K ω, q ω z = 0 := by
  have hlocs := ae_all_iff.2 hloc
  filter_upwards [hK,hh,hnear,hlocs] with ω hk hhw hn hl
  exact harmonic_zero_of_countable_energy hUne hU hk hhw hn hl

end IGBlueprint.Lib.N30_2CountableCutoffs
