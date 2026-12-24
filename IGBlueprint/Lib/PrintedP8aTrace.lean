import IGBlueprint.Curves
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N11_4GateMarkov
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N42_2_Avoid
import InteractingSLE.Frozen.Spec.hittingSigma

/-!
# A simple curve is a measurable function of what it explores in the half plane

A simple curve from a fixed point, whose trace is the closure of its part in the open half plane, is determined
by that part.  So a random curve with these properties is almost surely a function of the random set, measurable
for the hitting sigma-field.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- The basic open sets of the half plane which a set meets. -/
def hitCode (A : Set ℂ) : countableBasis ℂ → Prop := fun U => (A ∩ ((U : Set ℂ) ∩ QuantumZipper.H)).Nonempty

theorem measurable_hitCode : Measurable[InteractingSLE.hittingSigma] hitCode := by
  let _ : MeasurableSpace (Set ℂ) := InteractingSLE.hittingSigma
  refine measurable_pi_iff.2 fun U => measurableSet_setOfPred.1 ?_
  refine MeasurableSpace.measurableSet_generateFrom ⟨(U : Set ℂ) ∩ QuantumZipper.H, ?_, inter_subset_right, rfl⟩
  exact (isOpen_of_mem_countableBasis U.2).inter (isOpen_lt continuous_const Complex.continuous_im)

theorem isClosed_curve_trace (c : Curve) : IsClosed c.trace := by
  rw [IGBlueprint.Lib.N17_2Ends.trace_eq_range]
  exact (isCompact_range c.rep.continuous).isClosed

theorem measurableSet_hits {V : Set Sph} (hV : IsOpen V) : MeasurableSet {c : Curve | (c.trace ∩ V).Nonempty} := by
  have e : {c : Curve | (c.trace ∩ V).Nonempty} = {c : Curve | c.trace ⊆ Vᶜ}ᶜ := by
    ext c
    simp only [mem_compl_iff, mem_ofPred_eq, subset_compl_iff_disjoint_right, not_disjoint_iff_nonempty_inter]
  rw [e]
  exact (IGBlueprint.Lib.N42_2.measurableSet_trace_closed hV.isClosed_compl).compl

theorem measurable_hitCode_curve : Measurable fun c : Curve => hitCode (c.finiteTrace ∩ QuantumZipper.H) := by
  refine measurable_pi_iff.2 fun U => measurableSet_setOfPred.1 ?_
  have hO : IsOpen ((U : Set ℂ) ∩ QuantumZipper.H) :=
    (isOpen_of_mem_countableBasis U.2).inter (isOpen_lt continuous_const Complex.continuous_im)
  have e : {c : Curve | hitCode (c.finiteTrace ∩ QuantumZipper.H) U}
      = {c : Curve | (c.trace ∩ pt '' ((U : Set ℂ) ∩ QuantumZipper.H)).Nonempty} := by
    ext c
    constructor
    · rintro ⟨z, ⟨hz, -⟩, hzU⟩
      exact ⟨pt z, hz, z, hzU, rfl⟩
    · rintro ⟨_, hc, z, hzU, rfl⟩
      exact ⟨z, ⟨hc, hzU.2⟩, hzU⟩
  rw [e]
  exact measurableSet_hits (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO)

/-- Equal codes give the same part in the half plane. -/
theorem finiteTrace_eq_of_hitCode {a b : Curve}
    (h : hitCode (a.finiteTrace ∩ QuantumZipper.H) = hitCode (b.finiteTrace ∩ QuantumZipper.H)) :
    a.finiteTrace ∩ QuantumZipper.H ⊆ b.finiteTrace ∩ QuantumZipper.H := by
  intro z hz
  have hcl : IsClosed b.finiteTrace := (isClosed_curve_trace b).preimage OnePoint.continuous_coe
  refine ⟨?_, hz.2⟩
  rw [← hcl.closure_eq]
  refine (isBasis_countableBasis ℂ).mem_closure_iff.2 fun o ho hzo => ?_
  have h1 : hitCode (a.finiteTrace ∩ QuantumZipper.H) ⟨o, ho⟩ := ⟨z, hz, hzo, hz.2⟩
  rw [h] at h1
  obtain ⟨y, ⟨hy, -⟩, hyo, -⟩ := h1
  exact ⟨y, hyo, hy⟩

/-- A simple curve from a fixed point is determined by its part in the half plane, if that part is dense in
the trace. -/
theorem curve_eq_of_hitCode {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hst : a.start = b.start)
    (had : a.trace ⊆ closure (a.trace ∩ pt '' QuantumZipper.H))
    (hbd : b.trace ⊆ closure (b.trace ∩ pt '' QuantumZipper.H))
    (h : hitCode (a.finiteTrace ∩ QuantumZipper.H) = hitCode (b.finiteTrace ∩ QuantumZipper.H)) : a = b := by
  have hsub : ∀ c d : Curve, c.trace ⊆ closure (c.trace ∩ pt '' QuantumZipper.H) →
      c.finiteTrace ∩ QuantumZipper.H ⊆ d.finiteTrace ∩ QuantumZipper.H → c.trace ⊆ d.trace := by
    intro c d hcd hle
    refine hcd.trans (closure_minimal ?_ (isClosed_curve_trace d))
    rintro _ ⟨hc, z, hz, rfl⟩
    exact (hle ⟨hc, hz⟩).1
  exact IGBlueprint.Lib.N11_4Gate.eq_of_trace ha hb hst
    (Subset.antisymm (hsub a b had (finiteTrace_eq_of_hitCode h))
      (hsub b a hbd (finiteTrace_eq_of_hitCode h.symm)))

/-- The curves which are simple, start at `x`, and whose part in the half plane is dense in the trace. -/
def exploredBy (x : Sph) : Set Curve :=
  {c | c.Simple ∧ c.start = x ∧ c.trace ⊆ closure (c.trace ∩ pt '' QuantumZipper.H)}

theorem measurableSet_dense_half :
    MeasurableSet {c : Curve | c.trace ⊆ closure (c.trace ∩ pt '' QuantumZipper.H)} := by
  have : SecondCountableTopology Sph := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have : Countable (countableBasis Sph) := (countable_countableBasis Sph).to_subtype
  have hH : IsOpen (pt '' QuantumZipper.H) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)
  have e : {c : Curve | c.trace ⊆ closure (c.trace ∩ pt '' QuantumZipper.H)}
      = ⋂ V : countableBasis Sph, {c : Curve | (c.trace ∩ (V : Set Sph)).Nonempty}ᶜ
        ∪ {c : Curve | (c.trace ∩ ((V : Set Sph) ∩ pt '' QuantumZipper.H)).Nonempty} := by
    ext c
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h V
      rw [or_iff_not_imp_left, not_not]
      rintro ⟨y, hy, hyV⟩
      obtain ⟨z, hzV, hz, hzH⟩ := (isBasis_countableBasis Sph).mem_closure_iff.1 (h hy) V V.2 hyV
      exact ⟨z, hz, hzV, hzH⟩
    · intro h y hy
      refine (isBasis_countableBasis Sph).mem_closure_iff.2 fun V hV hyV => ?_
      rcases h ⟨V, hV⟩ with h1 | ⟨z, hz, hzV, hzH⟩
      · exact absurd ⟨y, hy, hyV⟩ h1
      · exact ⟨z, hzV, hz, hzH⟩
  rw [e]
  refine MeasurableSet.iInter fun V => (measurableSet_hits (isOpen_of_mem_countableBasis V.2)).compl.union ?_
  exact measurableSet_hits ((isOpen_of_mem_countableBasis V.2).inter hH)

theorem measurableSet_exploredBy (x : Sph) : MeasurableSet (exploredBy x) := by
  have : BorelSpace Sph := ⟨rfl⟩
  have h1 : MeasurableSet {c : Curve | c.start = x} :=
    IGBlueprint.Lib.N1_1.measurable_start (measurableSet_singleton x)
  exact IGBlueprint.Lib.N4_5I.measurableSet_simple.inter (h1.inter measurableSet_dense_half)

/-- **The curve is a function of what it explores.** -/
theorem exists_curve_of_explored {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → Curve) (x : Sph) (hgood : ∀ᵐ ω ∂P, X ω ∈ exploredBy x)
    (AX : Ω → Set ℂ) (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H) :
    ∃ Φ : Set ℂ → Curve, Measurable[InteractingSLE.hittingSigma] Φ ∧ ∀ᵐ ω ∂P, X ω = Φ (AX ω) := by
  have : StandardBorelSpace (exploredBy x) := (measurableSet_exploredBy x).standardBorel
  have : Countable (countableBasis ℂ) := (countable_countableBasis ℂ).to_subtype
  obtain ⟨ω₀, hω₀⟩ := hgood.exists
  have : Nonempty Curve := ⟨X ω₀⟩
  set code : exploredBy x → (countableBasis ℂ → Prop) :=
    fun c => hitCode ((c : Curve).finiteTrace ∩ QuantumZipper.H) with hcode
  have hinj : Function.Injective code := by
    intro a b h
    obtain ⟨a1, a2, a3⟩ := a.2
    obtain ⟨b1, b2, b3⟩ := b.2
    exact Subtype.ext (curve_eq_of_hitCode a1 b1 (a2.trans b2.symm) a3 b3 h)
  have hemb : MeasurableEmbedding code :=
    (measurable_hitCode_curve.comp measurable_subtype_coe).measurableEmbedding hinj
  obtain ⟨g, hg, hge⟩ := hemb.exists_measurable_extend (g := fun c => (c : Curve)) measurable_subtype_coe
    fun _ => ⟨X ω₀⟩
  refine ⟨fun A => g (hitCode A), hg.comp measurable_hitCode, ?_⟩
  filter_upwards [hgood, hAXX] with ω h1 h2
  have h3 : hitCode (AX ω) = code ⟨X ω, h1⟩ := by rw [h2]
  show X ω = g (hitCode (AX ω))
  rw [h3]
  exact (congrFun hge ⟨X ω, h1⟩).symm

end IGBlueprint.PrintedIV
