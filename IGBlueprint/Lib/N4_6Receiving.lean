import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N4_1Loc

/-! Conditional comparison with receiving geometry read from the stopped past.
A Borel test may depend on a past-measurable parameter. Its section need only
have full paired measure at the actual parameter; the set of geometrically
valid parameters itself need not be Borel. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N4_6Receiving

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_1

/-- Even without measurability of the admissibility condition, a Borel test
whose section has conditional probability one holds at the sampled pair. -/
theorem ae_mem_of_full_section {Ω S Z : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) [TopologicalSpace S]
    [SecondCountableTopology S] [T1Space S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace Z] {d : Ω → S} (hd : Measurable[m] d) {Y : Ω → Z} (hY : @Measurable Ω Z mΩ _ Y)
    {D : Set (S × Z)} (hD : MeasurableSet D) :
    ∀ᵐ ω ∂P, (∀ᵐ ω' ∂condExpKernel P m ω, (d ω,Y ω') ∈ D) → (d ω,Y ω) ∈ D := by
  let E : Set Ω := {ω | (d ω,Y ω) ∈ D}
  have hE : @MeasurableSet Ω mΩ E := ((hd.mono hm le_rfl).prodMk hY) hD
  let F : Set Ω := {ω | condExpKernel P m ω Eᶜ = 0}
  have hF : MeasurableSet[m] F := (measurable_condExpKernel hE.compl) (measurableSet_singleton 0)
  have h := Sec5.Lemma56Stages.ae_imp_of_ae_condExpKernel hm hF hE
    (Eventually.of_forall fun ω hω => ae_iff.2 (show condExpKernel P m ω Eᶜ = 0 from hω))
  filter_upwards [h,Sec7.Aux122Disint.ae_ae_condExpKernel_eq (P := P) hm hd] with ω hω hfix hfull
  apply hω
  apply ae_iff.1
  filter_upwards [hfull,hfix] with ω' hω' he
  change (d ω',Y ω') ∈ D
  rw [he]
  exact hω'

/-- A randomly selected receiving test of the restarted pair can be imposed at
all stops in a countable family. The full-section premise refers only to the
ordinary paired law for the actual word, so no measurable enumeration of all
valid receiving charts is required. -/
theorem ae_receiving_tests {k : ℝ} {nL nR : ℕ} {Ω S ι : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace S] [SecondCountableTopology S] [T1Space S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [Countable ι] {m : ι → MeasurableSpace Ω}
    (R : ∀ i, Restart k nL nR (m i) P) (d : ι → Ω → S)
    (hd : ∀ i, Measurable[m i] (d i)) (D : ι → Set (S × (Curve × HField)))
    (hD : ∀ i, MeasurableSet (D i)) :
    ∀ᵐ ω ∂P, ∀ i, ω ∈ (R i).F → ((R i).u ω).ordered →
      (∀ᵐ z ∂paired k ((R i).u ω), (d i ω,z) ∈ D i) → (d i ω,(R i).Y ω) ∈ D i := by
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [ae_mem_of_full_section (R i).le (hd i) (R i).mY (hD i),(R i).law]
    with ω ht hl hF ho ha
  apply ht
  have hs : MeasurableSet (Prod.mk (d i ω) ⁻¹' D i) := measurable_prodMk_left (hD i)
  rw [← hl hF ho] at ha
  exact (ae_map_iff (R i).mY.aemeasurable hs).1 ha

/-- A single measurable cap graph works for every valid launch matching one
fixed reference launch. -/
theorem reference_graph {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) {N : Nest} (hN : N.valid)
    {A : Launch} (hA : A.valid N) (hself : A.matchesOn N k A) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ B : Launch, B.valid N → A.matchesOn N k B →
        ∀ᵐ z ∂paired k B.word, G (B.localField N k z.2) = B.segment N z.1 := by
  obtain ⟨-,G,hG,hGa,-⟩ := h41 N A A hN hA hA hself
  refine ⟨G,hG,fun B hB hmatch => ?_⟩
  let E : Set (Curve × Fld N.middle.inside) := {p | G p.2 = p.1}
  have hE : MeasurableSet E := measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
  have hmeas (L : Launch) (hL : L.valid N) : AEMeasurable
      (fun z : Curve × HField => (L.segment N z.1,L.localField N k z.2)) (paired k L.word) :=
    ((aemeasurable_segment_curve hk hN hL).comp_measurable measurable_fst).prodMk
      ((measurable_localField hN hL k).comp measurable_snd).aemeasurable
  have ha : ∀ᵐ p ∂A.experiment N k, p ∈ E := (ae_map_iff (hmeas A hA) hE).2 hGa.1
  have hequiv := (h41 N A B hN hA hB hmatch).1
  exact (ae_map_iff (hmeas B hB) hE).1 (hequiv.2.ae_le ha)

end IGBlueprint.Lib.N4_6Receiving
