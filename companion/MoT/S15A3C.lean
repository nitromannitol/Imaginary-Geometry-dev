import IGBlueprint.Lib.N12_1FinEnd
import MoT.Anc15Def

/-!
# 15.A3, clause 2: from the common germ to local absolute continuity

`locAbsCont_of_germ`: let `P`, `Q` be probability laws of curves such that `P A = Q A` for every event `A` which, for each `r > 0`, is known
from the initial piece `c.stub r` up to a null set of `P + Q`. Then `P` is locally absolutely continuous at the launch with respect to `Q`,
and so is every finite law `ν ≪ P`. Proof: let `N j` carry the part of `P` which is singular to `Q` on the pieces of radius `1/(j+1)`. These events decrease
(up to null sets), their intersection is a germ event with `Q`-measure `0`, so it has `P`-measure `0`: the complements exhaust.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A3

open MoT.Anc

/-- An event carrying the part of `P` which is singular to `Q` on the pieces of radius `r`. -/
theorem exists_singular (P Q : Measure Curve) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (r : ℝ) :
    ∃ M : Set Curve, MeasurableSet M ∧ Q ((fun c => c.stub r) ⁻¹' M) = 0 ∧
      ∀ N, MeasurableSet N → Q ((fun c => c.stub r) ⁻¹' N) = 0 → P (((fun c => c.stub r) ⁻¹' M)ᶜ ∩ (fun c => c.stub r) ⁻¹' N) = 0 := by
  have hS := N6_3.measurable_stub r
  set S : Curve → Curve := fun c => c.stub r
  have : IsProbabilityMeasure (P.map S) := inferInstance
  have : IsProbabilityMeasure (Q.map S) := inferInstance
  obtain ⟨s, hs, h1, h2⟩ := (P.map S).mutuallySingular_singularPart (Q.map S)
  refine ⟨sᶜ, hs.compl, by rwa [Measure.map_apply hS hs.compl] at h2, fun N hN h0 => ?_⟩
  rw [← Measure.map_apply hS hN] at h0
  have h3 : P.map S (s ∩ N) = 0 := by
    rw [(P.map S).haveLebesgueDecomposition_add (Q.map S), Measure.add_apply]
    have h4 : (P.map S).singularPart (Q.map S) (s ∩ N) = 0 := measure_mono_null inter_subset_left h1
    have h5 : (Q.map S).withDensity ((P.map S).rnDeriv (Q.map S)) (s ∩ N) = 0 :=
      withDensity_absolutelyContinuous _ _ (measure_mono_null inter_subset_right h0)
    rw [h4, h5, add_zero]
  rw [Measure.map_apply hS (hs.inter hN)] at h3
  rwa [preimage_compl, compl_compl]

theorem locAbsCont_of_germ {P Q ν : Measure Curve} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hν : ν ≪ P)
    (h : ∀ A : Set Curve, MeasurableSet A → (∀ r : ℝ, 0 < r → ∃ M : Set Curve, MeasurableSet M ∧
      ∀ᵐ c ∂(P + Q), c ∈ A ↔ c.stub r ∈ M) → P A = Q A) : LocAbsCont ν Q := by
  choose M hM hQM hPM using exists_singular P Q
  set r : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hr
  have hr0 : ∀ j, 0 < r j := fun j => by positivity
  have hrm : ∀ i j, i ≤ j → r j ≤ r i := fun i j hij => one_div_le_one_div_of_le (by positivity) (by gcongr)
  set N : ℕ → Set Curve := fun j => (fun c => c.stub (r j)) ⁻¹' M (r j) with hNdef
  have hNm : ∀ j, MeasurableSet (N j) := fun j => N6_3.measurable_stub _ (hM _)
  have hQN : ∀ j, Q (N j) = 0 := fun j => hQM _
  -- later events are known from an earlier piece
  have hread : ∀ i j, i ≤ j → N j = (fun c => c.stub (r i)) ⁻¹' N j := fun i j hij => by
    ext c
    simp only [hNdef, mem_preimage]
    rw [N6_3.stub_stub c (hr0 j) (hrm i j hij)]
  have hPN : ∀ i j, i ≤ j → P (N j \ N i) = 0 := fun i j hij => by
    have h1 := hPM (r i) (N j) (hNm j) (by rw [← hread i j hij]; exact hQN j)
    rw [← hread i j hij] at h1
    rwa [sdiff_eq, inter_comm]
  have hA : P (⋂ j, N j) = 0 := by
    rw [h _ (MeasurableSet.iInter hNm) fun ρ hρ => ?_]
    · exact measure_mono_null (iInter_subset _ 0) (hQN 0)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
    refine ⟨⋂ j, N (m + j), MeasurableSet.iInter fun j => hNm _, ?_⟩
    have h1 : ∀ᵐ c ∂(P + Q), ∀ i j, i ≤ j → c ∈ N j → c ∈ N i := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases hij : i ≤ j
      · have h2 : (P + Q) (N j \ N i) = 0 := by
          rw [Measure.add_apply, hPN i j hij, measure_mono_null sdiff_subset (hQN j), add_zero]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with c hc _ hcj
        by_contra hci
        exact hc ⟨hcj, hci⟩
      · exact Eventually.of_forall fun c h => absurd h hij
    filter_upwards [h1] with c hc
    have h3 : ∀ j, c.stub ρ ∈ N (m + j) ↔ c ∈ N (m + j) := fun j => by
      simp only [hNdef, mem_preimage]
      rw [N6_3.stub_stub c (hr0 _) ((hrm m (m + j) (Nat.le_add_right _ _)).trans hm.le)]
    simp only [mem_iInter, h3]
    exact ⟨fun h j => h _, fun h j => (le_total m j).elim (fun hmj => by
      have := h (j - m); rwa [Nat.add_sub_cancel' hmj] at this) fun hjm => hc j m hjm (h 0)⟩
  refine ⟨fun j => ν.restrict (disjointed (fun j => (N j)ᶜ) j), r, ?_, fun j => ⟨hr0 j, fun K hK h0 => ?_⟩⟩
  · have hdm : ∀ j, MeasurableSet (disjointed (fun j => (N j)ᶜ) j) := MeasurableSet.disjointed fun j => (hNm j).compl
    rw [← Measure.restrict_iUnion (disjoint_disjointed _) hdm, iUnion_disjointed, ← compl_iInter]
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    exact measure_eq_zero_iff_ae_notMem.1 (hν hA)
  · have hKm : MeasurableSet {c : Curve | c.stub (r j) ∈ K} := N6_3.measurable_stub _ hK
    rw [Measure.restrict_apply hKm]
    refine hν (measure_mono_null (fun c hc => ?_) (hPM (r j) K hK h0))
    exact ⟨disjointed_subset (fun j => (N j)ᶜ) j hc.2, hc.1⟩

/-- The common germ of the two ends gives local absolute continuity at the first end. -/
theorem locAbsCont_of_commonGerm {P Q R ν : Measure Curve} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hν : ν ≪ P) (h : CommonGerm (twoEnds P) (Q.prod R)) : LocAbsCont ν Q := by
  refine locAbsCont_of_germ hν fun A hA hr => ?_
  have hrev : Measurable fun c : Curve => (c, c.rev) := measurable_id.prodMk N12_1Fin.measurable_rev
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (Curve × Curve)) := measurable_fst hA
  have key := (h (Prod.fst ⁻¹' A) fun r h0 => ?_).1
  · rwa [twoEnds, Measure.map_apply hrev hA', ← Measure.map_apply measurable_fst hA,
      show (Q.prod R).map Prod.fst = Q from Measure.fst_prod] at key
  obtain ⟨M, hM, hAM⟩ := hr r h0
  refine ⟨stubs r ⁻¹' (Prod.fst ⁻¹' M), ⟨_, measurable_fst hM, rfl⟩, ?_⟩
  have hs := N6_3.measurable_stub r
  have hm : MeasurableSet {c : Curve | c ∈ A ↔ c.stub r ∈ M} := by
    have : {c : Curve | c ∈ A ↔ c.stub r ∈ M} = (A ∩ (fun c : Curve => c.stub r) ⁻¹' M) ∪ (Aᶜ ∩ ((fun c : Curve => c.stub r) ⁻¹' M)ᶜ) := by
      ext c; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage]; tauto
    rw [this]
    exact (hA.inter (hs hM)).union (hA.compl.inter (hs hM).compl)
  rw [ae_add_measure_iff] at hAM ⊢
  refine ⟨?_, (Measure.quasiMeasurePreserving_fst (μ := Q) (ν := R)).ae hAM.2⟩
  exact (ae_map_iff hrev.aemeasurable (measurable_fst hm)).2 hAM.1

end MoT.S15A3
