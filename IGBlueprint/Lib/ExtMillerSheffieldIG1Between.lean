import InteractingSLE.Frozen.Spec.betweenComponents
import InteractingSLE.Frozen.Spec.IsComponentChart
import InteractingSLE.Frozen.Spec.counterflowCompletedRange
import InteractingSLE.Spec.Supplement.GW4FillDetProof
import IGBlueprint.Lib.ExtMillerSheffieldIG1Map

/-!
# IG I, Proposition 7.30: the components between the two outer boundaries

* `etaR`, `etaL`: the two outer boundaries of the counterflow range as functions of the driver.
* `WalkBridge`: the relations of IG I (`frontierBridge_holds`) between the range and its two boundary
  walks. The outer boundaries are functions of the walks (`WalkBridge.etaR_eq`), and the components
  between the outer boundaries are components between the walks (`WalkBridge.between_subset`), off the two
  outer regions (`WalkBridge.disjoint_right`, `WalkBridge.disjoint_left`).
* `CompLaw`: the law of a driver gives the relative drivers of the components the product of the laws
  `μ`; **`CompLaw.mixture`**: this passes to mixtures.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerSheffieldIG1

open InteractingSLE

/-- The right outer boundary of the range of the counterflow driven by `w`. -/
def etaR (w : ℝ≥0 → ℝ) : Set ℂ :=
  frontier (rightSideOf (counterflowCompletedRange w)) ∩ counterflowCompletedRange w

/-- The left outer boundary of the range of the counterflow driven by `w`. -/
def etaL (w : ℝ≥0 → ℝ) : Set ℂ :=
  frontier (leftSideOf (counterflowCompletedRange w)) ∩ counterflowCompletedRange w

/-! ### The walks and the outer boundaries -/

/-- The relations between the range `K` and its boundary walks `R`, `L`. -/
structure WalkBridge (K R L : Set ℂ) : Prop where
  closed : IsClosed K
  right : rightSideOf K = rightSideOf R
  left : leftSideOf K = leftSideOf L
  interR : frontier (rightSideOf K) ∩ QuantumZipper.H = R ∩ QuantumZipper.H
  interL : frontier (leftSideOf K) ∩ QuantumZipper.H = L ∩ QuantumZipper.H
  eqR : R = (frontier (rightSideOf K) ∩ K) ∪ (K ∩ ((↑) : ℝ → ℂ) '' Ici 0)
  eqL : L = (frontier (leftSideOf K) ∩ K) ∪ (K ∩ ((↑) : ℝ → ℂ) '' Iic 0)

namespace WalkBridge

variable {K R L : Set ℂ}

theorem subR (h : WalkBridge K R L) : frontier (rightSideOf K) ∩ K ⊆ R := by
  conv_rhs => rw [h.eqR]
  exact subset_union_left

theorem subL (h : WalkBridge K R L) : frontier (leftSideOf K) ∩ K ⊆ L := by
  conv_rhs => rw [h.eqL]
  exact subset_union_left

theorem R_sub (h : WalkBridge K R L) : R ⊆ K := by
  rw [h.eqR]
  exact union_subset inter_subset_right inter_subset_left

theorem L_sub (h : WalkBridge K R L) : L ⊆ K := by
  rw [h.eqL]
  exact union_subset inter_subset_right inter_subset_left

/-- **The right outer boundary is a function of the right walk.** -/
theorem etaR_eq (h : WalkBridge K R L) :
    frontier (rightSideOf K) ∩ K = frontier (rightSideOf R) ∩ R := by
  rw [← h.right]
  exact subset_antisymm (fun z hz => ⟨hz.1, h.subR hz⟩) fun z hz => ⟨hz.1, h.R_sub hz.2⟩

/-- **The left outer boundary is a function of the left walk.** -/
theorem etaL_eq (h : WalkBridge K R L) :
    frontier (leftSideOf K) ∩ K = frontier (leftSideOf L) ∩ L := by
  rw [← h.left]
  exact subset_antisymm (fun z hz => ⟨hz.1, h.subL hz⟩) fun z hz => ⟨hz.1, h.L_sub hz.2⟩

theorem closedR (h : WalkBridge K R L) : IsClosed R := by
  rw [h.eqR]
  exact (isClosed_frontier.inter h.closed).union
    (h.closed.inter (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici))

theorem closedL (h : WalkBridge K R L) : IsClosed L := by
  rw [h.eqL]
  exact (isClosed_frontier.inter h.closed).union
    (h.closed.inter (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Iic))

theorem memR_iff (h : WalkBridge K R L) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    z ∈ frontier (rightSideOf K) ∩ K ↔ z ∈ R := by
  refine ⟨fun hzR => h.subR hzR, fun hzR => ⟨?_, h.R_sub hzR⟩⟩
  exact ((h.interR.symm ▸ ⟨hzR, hz⟩ : z ∈ frontier (rightSideOf K) ∩ QuantumZipper.H)).1

theorem memL_iff (h : WalkBridge K R L) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    z ∈ frontier (leftSideOf K) ∩ K ↔ z ∈ L := by
  refine ⟨fun hzR => h.subL hzR, fun hzR => ⟨?_, h.L_sub hzR⟩⟩
  exact ((h.interL.symm ▸ ⟨hzR, hz⟩ : z ∈ frontier (leftSideOf K) ∩ QuantumZipper.H)).1

theorem diffR (h : WalkBridge K R L) :
    QuantumZipper.H \ (frontier (rightSideOf K) ∩ K) = QuantumZipper.H \ R := by
  ext z
  exact and_congr_right fun hz => not_congr (h.memR_iff hz)

theorem diffL (h : WalkBridge K R L) :
    QuantumZipper.H \ (frontier (leftSideOf K) ∩ K) = QuantumZipper.H \ L := by
  ext z
  exact and_congr_right fun hz => not_congr (h.memL_iff hz)

theorem diff (h : WalkBridge K R L) :
    QuantumZipper.H \ ((frontier (rightSideOf K) ∩ K) ∪ (frontier (leftSideOf K) ∩ K)) =
      QuantumZipper.H \ (R ∪ L) := by
  ext z
  refine and_congr_right fun hz => not_congr ?_
  rw [mem_union, mem_union, h.memR_iff hz, h.memL_iff hz]

theorem right_sub (h : WalkBridge K R L) :
    rightSideOf R ⊆ rightSideOf (frontier (rightSideOf K) ∩ K) := by
  rintro z ⟨hz, x, hx, hxR, hcl⟩
  refine ⟨h.diffR ▸ hz, x, hx, fun hxK => hxR (h.subR hxK), ?_⟩
  rw [h.diffR]
  exact hcl

theorem left_sub (h : WalkBridge K R L) :
    leftSideOf L ⊆ leftSideOf (frontier (leftSideOf K) ∩ K) := by
  rintro z ⟨hz, x, hx, hxR, hcl⟩
  refine ⟨h.diffL ▸ hz, x, hx, fun hxK => hxR (h.subL hxK), ?_⟩
  rw [h.diffL]
  exact hcl

/-- **Components between the outer boundaries are components between the walks.** -/
theorem between_subset (h : WalkBridge K R L) :
    betweenComponents (frontier (rightSideOf K) ∩ K) (frontier (leftSideOf K) ∩ K) ⊆
      betweenComponents R L := by
  rintro C ⟨z, hz, hzR, hzL, hC⟩
  rw [h.diff] at hz hC
  exact ⟨z, hz, fun h1 => hzR (h.right_sub h1), fun h1 => hzL (h.left_sub h1), hC⟩

theorem chart (h : WalkBridge K R L) {C : Set ℂ} {c : Chart}
    (hc : IsComponentChart (frontier (rightSideOf K) ∩ K) (frontier (leftSideOf K) ∩ K) C c) :
    IsComponentChart R L C c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h1, h2, h3, h4, fun x => ?_, h6⟩
  obtain ⟨p, hp, hR, hL⟩ := h5 x
  exact ⟨p, hp, fun hx => h.subR (hR hx), fun hx => h.subL (hL hx)⟩

theorem isOpen (h : WalkBridge K R L) {C : Set ℂ} (hC : C ∈ betweenComponents R L) : IsOpen C :=
  Theorem14.GW4Reg.isOpen_of_mem_betweenComponents h.closedR h.closedL hC

end WalkBridge

theorem subset_H_of_mem_between {R L C : Set ℂ} (hC : C ∈ betweenComponents R L) :
    C ⊆ QuantumZipper.H := by
  obtain ⟨z, -, -, -, rfl⟩ := hC
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem disjoint_right_of_mem_between {R L C : Set ℂ} (hC : C ∈ betweenComponents R L) :
    Disjoint C (rightSideOf R) := by
  obtain ⟨z, hz, hzR, -, rfl⟩ := hC
  refine disjoint_left.2 fun w hw hwR => hzR ?_
  have hsub : connectedComponentIn (QuantumZipper.H \ (R ∪ L)) z ⊆ QuantumZipper.H \ R :=
    (connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right subset_union_left)
  have hzm := mem_connectedComponentIn hz
  have e : connectedComponentIn (QuantumZipper.H \ R) w = connectedComponentIn (QuantumZipper.H \ R) z :=
    connectedComponentIn_eq
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hw hsub hzm)
  obtain ⟨-, x, hx, hxR, hcl⟩ := hwR
  exact ⟨hsub hzm, x, hx, hxR, e ▸ hcl⟩

theorem disjoint_left_of_mem_between {R L C : Set ℂ} (hC : C ∈ betweenComponents R L) :
    Disjoint C (leftSideOf L) := by
  obtain ⟨z, hz, -, hzL, rfl⟩ := hC
  refine disjoint_left.2 fun w hw hwL => hzL ?_
  have hsub : connectedComponentIn (QuantumZipper.H \ (R ∪ L)) z ⊆ QuantumZipper.H \ L :=
    (connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right subset_union_right)
  have hzm := mem_connectedComponentIn hz
  have e : connectedComponentIn (QuantumZipper.H \ L) w = connectedComponentIn (QuantumZipper.H \ L) z :=
    connectedComponentIn_eq
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hw hsub hzm)
  obtain ⟨-, x, hx, hxL, hcl⟩ := hwL
  exact ⟨hsub hzm, x, hx, hxL, e ▸ hcl⟩

/-! ### The maps of the components and their joint law -/

/-- `G` gives the relative driver of the component of the chart `c` on the Borel set `D`, and every
relative driver is given by it. -/
def CompMap (c : Chart) (G : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)) (D : Set C(ℝ≥0, ℝ)) : Prop :=
  Measurable G ∧ MeasurableSet D ∧ (∀ w ∈ D, IsComponentTraversal c.2.1 w (G w)) ∧
    ∀ w w' : C(ℝ≥0, ℝ), ∀ γ γ' : ℝ≥0 → ℂ, Traced w γ → Traced w' γ' → (∀ s, 0 < s → γ' s ≠ 0) →
      IsComponentTraversal c.2.1 w w' → w ∈ D ∧ G w = w'

/-- Under `ρ` the relative drivers of the components of `S` exist and are independent with law `μ`. -/
def CompLaw (S : Set (Set ℂ)) (G : Set ℂ → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)) (D : Set ℂ → Set C(ℝ≥0, ℝ))
    (μ ρ : Measure C(ℝ≥0, ℝ)) : Prop :=
  (∀ C ∈ S, ρ (D C)ᶜ = 0) ∧ ∀ s : Finset (Set ℂ), (∀ C ∈ s, C ∈ S) →
    ∀ A : Set ℂ → Set C(ℝ≥0, ℝ), (∀ C, MeasurableSet (A C)) →
      ρ (⋂ C ∈ s, G C ⁻¹' A C) = ∏ C ∈ s, μ (A C)

/-- **The joint law of the components passes to mixtures.** -/
theorem CompLaw.mixture {S : Set (Set ℂ)} {G : Set ℂ → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)}
    {D : Set ℂ → Set C(ℝ≥0, ℝ)} {μ ρ : Measure C(ℝ≥0, ℝ)} (hG : ∀ C ∈ S, Measurable (G C))
    (hD : ∀ C ∈ S, MeasurableSet (D C)) {T : Type*} [MeasurableSpace T] {θ : Measure T}
    [IsProbabilityMeasure θ] {r : T → Measure C(ℝ≥0, ℝ)} (h : ∀ᵐ t ∂θ, CompLaw S G D μ (r t))
    (hρ : ∀ E, MeasurableSet E → ρ E = ∫⁻ t, r t E ∂θ) : CompLaw S G D μ ρ := by
  refine ⟨fun C hC => ?_, fun s hs A hA => ?_⟩
  · rw [hρ _ (hD C hC).compl, lintegral_congr_ae (g := fun _ => 0) (by
      filter_upwards [h] with t ht using ht.1 C hC), lintegral_zero]
  · rw [hρ _ (s.measurableSet_biInter fun C hC => hG C (hs C hC) (hA C)),
      lintegral_congr_ae (g := fun _ => ∏ C ∈ s, μ (A C)) (by
        filter_upwards [h] with t ht using ht.2 s hs A hA), lintegral_const, measure_univ, mul_one]

theorem CompLaw.map_eq {S : Set (Set ℂ)} {G : Set ℂ → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)}
    {D : Set ℂ → Set C(ℝ≥0, ℝ)} {μ ρ : Measure C(ℝ≥0, ℝ)} (h : CompLaw S G D μ ρ) {C : Set ℂ}
    (hC : C ∈ S) (hG : Measurable (G C)) : ρ.map (G C) = μ := by
  ext A hA
  have := h.2 {C} (by simpa using hC) (fun _ => A) fun _ => hA
  simpa [Measure.map_apply hG hA] using this

theorem CompLaw.iIndepFun {S : Set (Set ℂ)} {G : Set ℂ → C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)}
    {D : Set ℂ → Set C(ℝ≥0, ℝ)} {μ ρ : Measure C(ℝ≥0, ℝ)} (h : CompLaw S G D μ ρ)
    (hG : ∀ C ∈ S, Measurable (G C)) : iIndepFun (fun C : S => G C) ρ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A hA
  let A' : Set ℂ → Set C(ℝ≥0, ℝ) := fun C => if hC : ∃ h : C ∈ S, (⟨C, h⟩ : S) ∈ s then
    A ⟨C, hC.choose⟩ else univ
  have hA'm : ∀ C, MeasurableSet (A' C) := fun C => by
    by_cases hC : ∃ h : C ∈ S, (⟨C, h⟩ : S) ∈ s
    · simp only [A', dite_eq_left hC]
      exact hA _ hC.choose_spec
    · simp only [A', dite_eq_right hC]
      exact MeasurableSet.univ
  have hA'e : ∀ C ∈ s, A' C.1 = A C := fun C hC => by
    have hC' : ∃ h : C.1 ∈ S, (⟨C.1, h⟩ : S) ∈ s := ⟨C.2, hC⟩
    simp only [A', dite_eq_left hC']
  have h1 := h.2 (s.map (Function.Embedding.subtype _)) (fun C hC => by
    obtain ⟨C', -, rfl⟩ := Finset.mem_map.1 hC
    exact C'.2) A' hA'm
  rw [Finset.prod_map] at h1
  have e1 : (⋂ C ∈ s.map (Function.Embedding.subtype _), G C ⁻¹' A' C) = ⋂ C ∈ s, G C.1 ⁻¹' A C := by
    ext w
    simp only [mem_iInter, Finset.mem_map, mem_preimage]
    constructor
    · intro hw C hC
      have := hw C.1 ⟨C, hC, rfl⟩
      rwa [hA'e C hC] at this
    · rintro hw _ ⟨C, hC, rfl⟩
      show G C.1 w ∈ A' C.1
      rw [hA'e C hC]
      exact hw C hC
  rw [e1] at h1
  rw [h1]
  refine Finset.prod_congr rfl fun C hC => ?_
  show μ (A' C.1) = _
  rw [hA'e C hC, ← h.map_eq C.2 (hG C.1 C.2), Measure.map_apply (hG C.1 C.2) (hA C hC)]

end IGBlueprint.Lib.ExtMillerSheffieldIG1
