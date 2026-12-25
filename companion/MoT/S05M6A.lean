import MoT.S05M6Def

/-!
# 5.M6, part A: functions known up to null sets

`star 𝒟 P` is the σ-algebra of the events which are known from `𝒟` up to a null set. A function into a
standard Borel space is measurable for it exactly if it is almost surely equal to a `𝒟`-measurable function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M6

/-- A function which is measurable up to a filter `l` agrees along `l` with a measurable function. -/
theorem exists_version {X β : Type*} {m : MeasurableSpace X} {l : Filter X} [CountableInterFilter l]
    [MeasurableSpace β] [StandardBorelSpace β] {f : X → β}
    (hf : Measurable[eventuallyMeasurableSpace m l] f) : ∃ g : X → β, Measurable[m] g ∧ f =ᶠ[l] g := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨f, fun s _ => by rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]; exact @MeasurableSet.empty _ m, .rfl⟩
  have : Nonempty β := ⟨f x₀⟩
  let e : β → ℕ → Bool := MeasurableSpace.mapNatBool β
  have he : MeasurableEmbedding e :=
    (MeasurableSpace.measurable_mapNatBool β).measurableEmbedding (MeasurableSpace.injective_mapNatBool β)
  have h1 : ∀ n, ∃ t, MeasurableSet[m] t ∧ (f ⁻¹' {b | e b n = true} : Set X) =ᶠ[l] t := fun n =>
    hf (((measurable_pi_apply n).comp he.measurable) (measurableSet_singleton true))
  choose t ht hft using h1
  refine ⟨fun x => he.invFun fun n => decide (x ∈ t n), ?_, ?_⟩
  · refine he.measurable_invFun.comp (measurable_pi_iff.2 fun n => ?_)
    exact measurable_to_bool (by
      convert ht n using 1
      ext x; simp)
  · filter_upwards [eventually_countable_forall.2 hft] with x hx
    have h2 : (fun n => decide (x ∈ t n)) = e (f x) := by
      funext n
      have h3 : (e (f x) n = true) = (x ∈ t n) := hx n
      rw [Bool.eq_iff_iff, decide_eq_true_iff, h3]
    show f x = he.invFun _
    rw [h2, he.leftInverse_invFun]

variable {Ω : Type}

/-- The events known from `𝒟` up to a null set of `P`. -/
@[reducible] def star (𝒟 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) : MeasurableSpace Ω :=
  eventuallyMeasurableSpace 𝒟 (ae P)

section
variable {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem le_star : 𝒟 ≤ star 𝒟 P := le_eventuallyMeasurableSpace

theorem star_of_ae {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∈ s) : MeasurableSet[star 𝒟 P] s :=
  eventuallyMeasurableSet_of_mem_filter hs

theorem KnownBy.star {α : Type} [MeasurableSpace α] {f : Ω → α} (hf : KnownBy 𝒟 P f) :
    Measurable[star 𝒟 P] f := by
  obtain ⟨g, hg, h⟩ := hf
  exact fun s hs => ⟨g ⁻¹' s, hg hs, h.preimage s⟩

theorem knownBy_of_star {α : Type} [MeasurableSpace α] [StandardBorelSpace α] {f : Ω → α}
    (hf : Measurable[S05M6.star 𝒟 P] f) : KnownBy 𝒟 P f := exists_version hf

/-- Two functions which agree almost surely are known together. -/
theorem KnownBy.congr {α : Type} [MeasurableSpace α] {f g : Ω → α} (hf : KnownBy 𝒟 P f) (h : f =ᵐ[P] g) :
    KnownBy 𝒟 P g := by
  obtain ⟨k, hk, hk'⟩ := hf
  exact ⟨k, hk, h.symm.trans hk'⟩

theorem KnownBy.of_measurable {α : Type} [MeasurableSpace α] {f : Ω → α} (hf : Measurable[𝒟] f) :
    KnownBy 𝒟 P f := ⟨f, hf, .rfl⟩

theorem KnownBy.aemeasurable {α : Type} [MeasurableSpace α] {f : Ω → α} (hm : 𝒟 ≤ mΩ)
    (hf : KnownBy 𝒟 P f) : AEMeasurable f P := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨g, hg.mono hm le_rfl, h⟩

/-- A patch is known if its code is. -/
theorem knownBy_patch_of_star {f : Ω → Patch} (hf : Measurable[S05M6.star 𝒟 P] f) : KnownBy 𝒟 P f := by
  have := Lib.N2_3.standardBorelSpace_pcode
  obtain ⟨g, hg, h⟩ := exists_version (Lib.N2_3.measurable_pcode.comp hf)
  refine ⟨Lib.N2_3.pdec ∘ g, Lib.N2_3.measurable_pdec.comp hg, ?_⟩
  filter_upwards [h] with ω hω
  show f ω = Lib.N2_3.pdec (g ω)
  rw [← hω]; exact (Lib.N2_3.pdec_pcode (f ω)).symm

end

/-- A function of `(ω, y)` which is known in `ω` up to null sets has a version which is measurable in both. -/
theorem prod_version {Y β : Type} {𝒟 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [mY : MeasurableSpace Y] [MeasurableSpace β] [StandardBorelSpace β] {f : Ω × Y → β}
    (hf : Measurable[(S05M6.star 𝒟 P).prod mY] f) :
    ∃ g : Ω × Y → β, Measurable[𝒟.prod mY] g ∧ ∀ᵐ ω ∂P, ∀ y, f (ω, y) = g (ω, y) := by
  have hle : (S05M6.star 𝒟 P).prod mY ≤
      eventuallyMeasurableSpace (𝒟.prod mY) ((ae P).comap (Prod.fst : Ω × Y → Ω)) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨s, ⟨t, ht, hst⟩, rfl⟩
      exact ⟨Prod.fst ⁻¹' t, (@measurable_fst _ _ 𝒟 mY) ht, hst.comp_tendsto tendsto_comap⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, (@measurable_snd _ _ 𝒟 mY) hs, .rfl⟩
  obtain ⟨g, hg, h⟩ := exists_version (hf.mono hle le_rfl)
  refine ⟨g, hg, ?_⟩
  obtain ⟨s, hs, hs'⟩ := mem_comap.1 h
  filter_upwards [hs] with ω hω y
  exact hs' (show (ω, y).1 ∈ s from hω)

end MoT.S05M6
