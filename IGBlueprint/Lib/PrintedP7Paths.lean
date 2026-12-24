import IGBlueprint.S30Observation
import IGBlueprint.Lib.PrintedP7

/-!
# IG IV, Theorem 1.8 for complete interior lines of the whole plane, given the paths alone

`r.Z` is the record of the paths and labels without the integers, `r.J` the integers. 30.5 (`n30_5`) says that the
law of the integers given `r.Z` sits on a translate of the lattice and that the lattice is `{0}` in the plane. So the
integers are a function of the paths, and the mixture of `complete_lines` has one term.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.PrintedP7Paths
open IGBlueprint

/-- A kernel on a countable set which gives its mass to one point, chosen in a measurable way, recovers that point. -/
theorem recovers_of_atoms {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [Nonempty Y] [MeasurableSingletonClass Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hF : AEMeasurable F P) (hK : AEMeasurable K (P.map F))
    (h : ∀ᵐ x ∂P, K (F x) {G x} = 1 ∧ ∀ b, b ≠ G x → K (F x) {b} = 0) : Recovers P F G := by
  obtain ⟨e, he⟩ := exists_surjective_nat Y
  set K' := hK.mk K with hK'
  have hm : ∀ n, MeasurableSet {z | (1 : ENNReal) / 2 < K' z {e n}} := fun n =>
    measurableSet_lt measurable_const
      ((Measure.measurable_coe (measurableSet_singleton (e n))).comp hK.measurable_mk)
  let p : X → ℕ → Prop := fun z n => (1 : ENNReal) / 2 < K' z {e n} ∨ ∀ k, ¬(1 : ENNReal) / 2 < K' z {e k}
  have hp : ∀ z, ∃ n, p z n := fun z => by
    by_cases hz : ∀ k, ¬(1 : ENNReal) / 2 < K' z {e k}
    · exact ⟨0, Or.inr hz⟩
    · push Not at hz
      obtain ⟨k, hk⟩ := hz
      exact ⟨k, Or.inl hk⟩
  have hfind : Measurable fun z => Nat.find (hp z) := by
    refine measurable_find hp fun n => ?_
    refine (hm n).union ?_
    show MeasurableSet {z | ∀ k, ¬(1 : ENNReal) / 2 < K' z {e k}}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k => (hm k).compl
  refine ⟨hF, fun z => e (Nat.find (hp z)), (measurable_from_top (f := e)).comp hfind, ?_⟩
  filter_upwards [h, ae_of_ae_map hF hK.ae_eq_mk] with x hx hxK
  have heq : K' (F x) = K (F x) := hxK.symm
  have hhalf : (1 : ENNReal) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  obtain ⟨k, hk⟩ := he (G x)
  have hbig : (1 : ENNReal) / 2 < K' (F x) {e k} := by rw [heq, hk, hx.1]; exact hhalf
  rcases Nat.find_spec (hp (F x)) with h1 | h1
  · by_contra hne
    generalize Nat.find (hp (F x)) = N at h1 hne
    rw [heq, hx.2 _ hne] at h1
    exact not_lt_zero h1
  · exact absurd hbig (h1 k)

/-- If the second variable is a function of the first, every conditional law of it is the point mass there. -/
theorem atoms_of_recovers {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hK : Given P F G K) (hG : Recovers P F G) :
    ∀ᵐ x ∂P, ∀ a, K (F x) {a} = if a = G x then 1 else 0 := by
  obtain ⟨hF, hGm, hKm, -, hint⟩ := hK
  obtain ⟨-, f, hf, hfG⟩ := hG
  have key : ∀ a, ∀ᵐ z ∂P.map F, K z {a} = (f ⁻¹' {a}).indicator 1 z := by
    intro a
    have hfa : MeasurableSet (f ⁻¹' {a}) := hf (measurableSet_singleton a)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      ((Measure.measurable_coe (measurableSet_singleton a)).comp_aemeasurable hKm)
      (measurable_one.indicator hfa).aemeasurable fun A hA _ => ?_
    rw [lintegral_indicator_one hfa, Measure.restrict_apply hfa, Measure.map_apply_of_aemeasurable hF (hfa.inter hA)]
    have hres := Measure.restrict_map_of_aemeasurable hF hA
    have hmeas : AEMeasurable (fun z => K z {a}) ((P.restrict (F ⁻¹' A)).map F) :=
      AEMeasurable.mono_measure ((Measure.measurable_coe (measurableSet_singleton a)).comp_aemeasurable hKm)
        (hres ▸ Measure.restrict_le_self)
    rw [hres, lintegral_map' hmeas hF.restrict]
    rw [← hint A {a} hA (measurableSet_singleton a)]
    refine measure_congr ?_
    filter_upwards [hfG] with x hx
    refine propext ?_
    change F x ∈ A ∧ G x = a ↔ f (F x) = a ∧ F x ∈ A
    rw [hx, and_comm]
  filter_upwards [ae_of_ae_map hF (ae_all_iff.2 key), hfG] with x hx hfx a
  rw [hx a]
  by_cases h : a = G x
  · simp [h, hfx]
  · have hc : F x ∉ f ⁻¹' {a} := fun hc => h (Eq.symm (hfx.symm.trans hc))
    simp [h, hc]

end IGBlueprint.Lib.PrintedP7Paths

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib.PrintedP7Paths

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- In the plane, for ordinary lines, a schedule read from the paths alone and every line followed to the end,
the integers are a function of the paths. -/
theorem complete_lines_index (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤)
    (ho : d.ordinary) (hg : r.geometric P) (ha : r.allLabels P) :
    Recovers (P.restrict r.positive) r.Z r.J := by
  obtain ⟨-, h⟩ := n30_5 P r hr (Or.inl hU)
  obtain ⟨-, -, h⟩ := h ho
  obtain ⟨⟨K, hK, hl⟩, h0⟩ := h hg ha
  refine recovers_of_atoms hK.1 hK.2.2.1 ?_
  filter_upwards [hl, ae_restrict_of_ae (h0 hU)] with x hx hx0
  obtain ⟨hprob, hsupp, -⟩ := hx
  rw [hx0] at hsupp
  have hzero : ∀ b, b ≠ r.J x → K (r.Z x) {b} = 0 := by
    intro b hb
    have h := hsupp (b - r.J x)
    rw [add_sub_cancel, mem_singleton_iff, sub_eq_zero] at h
    exact nonpos_iff_eq_zero.1 (not_lt.1 fun hc => hb (h.1 hc))
  refine ⟨?_, hzero⟩
  have hc : K (r.Z x) {r.J x}ᶜ = 0 := by
    have hu : ({r.J x}ᶜ : Set (Charges m)) = ⋃ b ∈ ({r.J x}ᶜ : Set (Charges m)), {b} :=
      (biUnion_of_singleton _).symm
    rw [hu, measure_biUnion_null_iff (to_countable _)]
    exact fun b hb => hzero b hb
  exact (prob_compl_eq_zero_iff (measurableSet_singleton _)).1 hc

/-- **P7, given the paths alone.** One mean, a function of the paths, which is the marked mean, takes the flow line
values at both banks, and with which the field given the paths is one Gaussian free field. -/
theorem complete_lines_paths (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤)
    (ho : d.ordinary) (hg : r.geometric P) (ha : r.allLabels P) :
    ∃ M, r.marked P M ∧ r.prescriptions P M ∧ Recovers (P.restrict r.positive) r.Z M ∧
      GreenGiven (P.restrict r.positive) (readSigma (P.restrict r.positive) r.Z) r.field M
        (fun x => points (r.complement x)) := by
  have hprob : IsProbabilityMeasure P := hr.1.2.2.2.2.1
  obtain ⟨M, hM, hp, hmix⟩ := complete_lines P r hr (Or.inl hU)
  obtain ⟨K, N, hK, hN, hMN, hchar⟩ := hmix
  have hJ := complete_lines_index P r hr hU ho hg ha
  obtain ⟨hZ, f, hf, hfJ⟩ := id hJ
  have hMf : ∀ᵐ x ∂P.restrict r.positive, N (r.Z x, f (r.Z x)) = M x := by
    filter_upwards [hMN, hfJ] with x h1 h2
    rw [h1, h2]
  have hg' : Measurable fun z => N (z, f z) := hN.comp (measurable_id.prodMk hf)
  have hrec : Recovers (P.restrict r.positive) r.Z M := ⟨hZ, _, hg', hMf⟩
  refine ⟨M, hM, hp, hrec, ?_, ?_, ?_⟩
  · exact (hg'.comp_aemeasurable hZ).congr hMf
  · intro B hB
    refine ⟨(fun x => N (hZ.mk r.Z x, f (hZ.mk r.Z x))) ⁻¹' B, ?_, ?_⟩
    · refine MeasurableSpace.measurableSet_generateFrom ⟨(hg'.comp hZ.measurable_mk) hB,
        r.Z ⁻¹' ((fun z => N (z, f z)) ⁻¹' B), ⟨_, hg' hB, rfl⟩, ?_⟩
      filter_upwards [hZ.ae_eq_mk] with x hx
      change N (hZ.mk r.Z x, f (hZ.mk r.Z x)) ∈ B ↔ N (r.Z x, f (r.Z x)) ∈ B
      rw [← hx]
    · filter_upwards [hZ.ae_eq_mk, hMf] with x hx h1
      change M x ∈ B ↔ N (hZ.mk r.Z x, f (hZ.mk r.Z x)) ∈ B
      rw [← hx, h1]
  · intro φ
    filter_upwards [hchar φ, atoms_of_recovers hK hJ, hMN] with x h1 h2 h3
    rw [h1, tsum_eq_single (r.J x)]
    · have h1' : K (r.Z x) {r.J x} = 1 := by simp [h2]
      rw [h1', ENNReal.toReal_one, Complex.ofReal_one, one_mul, ← h3]
    · intro a haJ
      have h0' : K (r.Z x) {a} = 0 := by simp [h2, haJ]
      rw [h0', ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]

end IGBlueprint.PrintedIV
