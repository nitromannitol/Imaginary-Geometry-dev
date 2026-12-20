import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N4_6BankNhd
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.GFF.LocalSets.Prop38Geom

/-! Observable components of common physical windows. The rational-ball
compact-inclusion tests give measurable Riemann maps of an observed component;
if the local past sets coincide then the same normalized chart is obtained. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ComplexOrder

namespace IGBlueprint.Lib.N4_6Component

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_1
open SupercriticalConformalCovariance

/-- Compact inclusion in a specified component of a measurable family of open
sets is detectable by finite connected rational-ball unions. -/
theorem measurable_compact_component {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Set ℂ}
    (ho : ∀ ω, IsOpen (U ω))
    (hobs : ∀ K : Set ℂ, IsCompact K → MeasurableSet {ω | K ⊆ U ω})
    (a : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {ω | K ⊆ connectedComponentIn (U ω) a} := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · simp
  have he : {ω | K ⊆ connectedComponentIn (U ω) a} =
      ⋃ s : Finset (ℚ × ℚ × ℚ), {ω | K ⊆ Kc s ∧ a ∈ Kc s ∧ IsPreconnected (Kc s) ∧ Kc s ⊆ U ω} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro h
      have ha : a ∈ U ω := connectedComponentIn_nonempty_iff.1 ⟨y,h hy⟩
      obtain ⟨s,h1,h2,h3,h4⟩ := exists_Kc (ho ω).connectedComponentIn
        isPreconnected_connectedComponentIn (mem_connectedComponentIn ha) hK h
      exact ⟨s,h1,h4,h3,h2.trans (connectedComponentIn_subset _ _)⟩
    · rintro ⟨s,h1,h2,h3,h4⟩
      exact h1.trans (h3.subset_connectedComponentIn h2 h4)
  rw [he]
  exact MeasurableSet.iUnion fun s => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hobs (Kc s) (isCompact_Kc s))))

/-- In a fixed physical window, the chart-pulled complement of a stopped trace. -/
def localOff (V : Set ℂ) (A : BankView) (c : Curve) : Set ℂ :=
  V ∩ (A.f ∘ pt) ⁻¹' c.traceᶜ

/-- Local trace complements are open inside a genuine chart. -/
theorem localOff_open {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hsub : V ⊆ points C.inside) (c : Curve) :
    IsOpen (localOff V A c) := by
  have hcont : ContinuousOn (A.f ∘ pt) V := hA.2.1.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => subset_closure ⟨z,hsub hz,rfl⟩)
  exact hcont.isOpen_inter_preimage hV (N37_3.isCompact_trace c).isClosed.isOpen_compl

/-- The local components read from a measurable stopped curve have measurable
compact-inclusion tests, expressed in the common physical coordinates. -/
theorem measurable_localOff {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hsub : V ⊆ points C.inside)
    {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {c : Curve | K ⊆ localOff V A c} := by
  by_cases hKV : K ⊆ V
  · have hc : ContinuousOn (A.f ∘ pt) K := hA.2.1.comp OnePoint.continuous_coe.continuousOn
      (fun z hz => subset_closure ⟨z,hsub (hKV hz),rfl⟩)
    have he : {c : Curve | K ⊆ localOff V A c} =
        {c : Curve | Disjoint c.trace ((A.f ∘ pt) '' K)} := by
      ext c
      simp only [mem_setOf_eq,disjoint_left,mem_image]
      constructor
      · intro h z hz
        rintro ⟨w,hw,rfl⟩
        exact (h hw).2 hz
      · intro h z hz
        exact ⟨hKV hz,fun ht => h ht ⟨z,hz,rfl⟩⟩
    rw [he]
    exact measurableSet_disjoint_trace (hK.image_of_continuousOn hc)
  · have he : {c : Curve | K ⊆ localOff V A c} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun c h => hKV (h.trans inter_subset_left)
    rw [he]
    exact MeasurableSet.empty

/-- Agreement of the pulled-back earlier traces on a physical window implies
agreement of every local component therein, without reference to the rest of
either curve. -/
theorem component_eq {V : Set ℂ} {A B : BankView} {c d : Curve} (a : ℂ)
    (he : ∀ z ∈ V, A.f (pt z) ∈ c.trace ↔ B.f (pt z) ∈ d.trace) :
    connectedComponentIn (localOff V A c) a = connectedComponentIn (localOff V B d) a := by
  congr 1
  ext z
  constructor
  · intro hz
    exact ⟨hz.1,fun h => hz.2 ((he z hz.1).2 h)⟩
  · intro hz
    exact ⟨hz.1,fun h => hz.2 ((he z hz.1).1 h)⟩

/-- Every component of the intersection of two simply connected open sets in
the upper half-plane is simply connected. -/
theorem simplyConnected_inter_component {U V : Set ℂ} (hoU : IsOpen U) (hoV : IsOpen V)
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V) (hUH : U ⊆ H)
    {a : ℂ} (ha : a ∈ U ∩ V) : IsSimplyConnected (connectedComponentIn (U ∩ V) a) := by
  let D := U ∩ V
  have hDH : D ⊆ H := fun z hz => hUH hz.1
  have he : QuantumZipper.H \ Dᶜ = D := by
    ext z
    simp only [Set.mem_sdiff,mem_compl_iff,not_not]
    exact ⟨fun hz => hz.2,fun hz => ⟨hDH hz,hz⟩⟩
  have hf : LocalSets.lowerUnion Dᶜ = Dᶜ := by
    rw [← LocalSets.compl_H_diff_eq,he]
  change IsSimplyConnected (connectedComponentIn D a)
  rw [← he]
  refine LocalSets.isSimplyConnected_connectedComponentIn_compl
    (S := Dᶜ) (by rw [he]; exact hoU.inter hoV) ?_ (show a ∈ QuantumZipper.H \ Dᶜ by rwa [he])
  rw [hf]
  intro z hz
  by_cases hzU : z ∈ U
  · have hzV : z ∉ V := fun h => hz ⟨hzU,h⟩
    exact fun hb => not_isBounded_connectedComponentIn_compl_of_isSimplyConnected hoV hV hzV
      (hb.subset (connectedComponentIn_mono z (compl_subset_compl.2 inter_subset_right)))
  · exact fun hb => not_isBounded_connectedComponentIn_compl_of_isSimplyConnected hoU hU hzU
      (hb.subset (connectedComponentIn_mono z (compl_subset_compl.2 inter_subset_left)))

/-- A measurable family of locally observed components containing the same
probe has normalized measurable charts to the disk. The simply connected
component and the probe determine the chart uniquely. -/
theorem exists_normalized_local_chart {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hsub : V ⊆ points C.inside)
    {Ω : Type} [MeasurableSpace Ω] {c : Ω → Curve} (hc : Measurable c) (a : ℂ)
    (ha : ∀ ω, a ∈ localOff V A (c ω)) (hsc : ∀ ω, IsSimplyConnected
      (connectedComponentIn (localOff V A (c ω)) a))
    (hproper : V ≠ univ) :
    ∃ Φ : Ω → ℂ → ℂ,
      (∀ ω, IsConformalBijection (Φ ω) (connectedComponentIn (localOff V A (c ω)) a) (ball 0 1) ∧
        Φ ω a = 0 ∧ 0 < deriv (Φ ω) a) ∧
      (∀ ω, ∀ z ∉ connectedComponentIn (localOff V A (c ω)) a, Φ ω z = 0) ∧
      ∀ z, Measurable fun ω => Φ ω z := by
  apply exists_measurable_normalizedChart
  · exact fun ω => (localOff_open hA hV hsub (c ω)).connectedComponentIn
  · exact fun ω => isConnected_connectedComponentIn_iff.2 (ha ω)
  · exact hsc
  · intro ω he
    apply hproper
    exact univ_subset_iff.1 (he ▸ (connectedComponentIn_subset (localOff V A (c ω)) a).trans inter_subset_left)
  · exact fun ω => mem_connectedComponentIn (ha ω)
  · intro z r
    exact hc (measurable_compact_component (fun d => localOff_open hA hV hsub d)
      (fun _ hK => measurable_localOff hA hsub hK) a (isCompact_closedBall z r))

end IGBlueprint.Lib.N4_6Component
