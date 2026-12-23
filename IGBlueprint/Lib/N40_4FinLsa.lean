import IGBlueprint.Lib.N40_2RepOpen
import IGBlueprint.Lib.N40_4FinLst

/-!
# Node 40.4: a measurable absolute lift with its conditional law

`exists_lift_law`: let the conditional law of `(G, H)` given `F` be the image of a law `L` of `(d, b)` under `b ↦ red b`, and
let countably many measurable candidates `c k` recover `b` from `red b`. If the good candidate is unique for almost every
sample, then there is a measurable `J` of the sample which is the good candidate, and `(F, J)` has the law of `(z, b)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib

theorem exists_lift_law {Ω A D B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace B]
    [MeasurableSpace C] [Nonempty B] [Nonempty D] [Nonempty C] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → A} {G : Ω → D} {H : Ω → C} {L : A → Measure (D × B)} {red : B → C}
    (hr : Measurable red) (hG : Given P F (fun ω => (G ω, H ω)) fun z => (L z).map fun x => (x.1, red x.2))
    (hL : AEMeasurable L (P.map F)) (hp : ∀ᵐ z ∂P.map F, IsProbabilityMeasure (L z))
    {c : ℕ → A × (D × C) → B} (hc : ∀ k, Measurable (c k)) {S : ℕ → Set (A × (D × C))} (hS : ∀ k, MeasurableSet (S k))
    (h1 : ∀ᵐ ω ∂P, ∀ᵐ y ∂L (F ω), ∃ k, (F ω, (y.1, red y.2)) ∈ S k ∧ c k (F ω, (y.1, red y.2)) = y.2)
    (h2 : ∀ᵐ ω ∂P, ∀ k l, (F ω, (G ω, H ω)) ∈ S k → (F ω, (G ω, H ω)) ∈ S l → k = l) :
    ∃ J : A × (D × C) → B, Measurable J ∧
      (∀ᵐ ω ∂P, ∃ k, (F ω, (G ω, H ω)) ∈ S k ∧ J (F ω, (G ω, H ω)) = c k (F ω, (G ω, H ω))) ∧
      ∀ (A' : Set A) (B' : Set B), MeasurableSet A' → MeasurableSet B' →
        P {ω | F ω ∈ A' ∧ J (F ω, (G ω, H ω)) ∈ B'} = ∫⁻ ω in {ω | F ω ∈ A'}, (L (F ω)).map Prod.snd B' ∂P := by
  classical
  have hμ : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  obtain ⟨κ, hκ, hκL⟩ := N1_1.exists_markov_version hL hp
  obtain ⟨κ', hκ', hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hT : Measurable fun x : D × B => (x.1, red x.2) := measurable_fst.prodMk (hr.comp measurable_snd)
  have hFGH : AEMeasurable (fun ω => (F ω, (G ω, H ω))) P := hG.1.prodMk hG.2.1
  have hκω : ∀ᵐ ω ∂P, κ (F ω) = L (F ω) := ae_of_ae_map hG.1 hκL
  have hκω' : ∀ᵐ ω ∂P, κ' (F ω) = (κ (F ω)).map fun x => (x.1, red x.2) := by
    filter_upwards [ae_of_ae_map hG.1 hκK, hκω] with ω a1 a2
    rw [a1, a2]
  -- the first good candidate
  let n : A × (D × C) → ℕ := fun x => if h : ∃ k, x ∈ S k then Nat.find h else 0
  have hU : MeasurableSet {x | ∃ k, x ∈ S k} := by
    have : {x | ∃ k, x ∈ S k} = ⋃ k, S k := by ext; simp
    rw [this]; exact MeasurableSet.iUnion hS
  have hn : Measurable n := by
    refine measurable_to_countable' fun k => ?_
    have : n ⁻¹' {k} = ({x | ∃ k, x ∈ S k} ∩ (S k ∩ ⋂ l < k, (S l)ᶜ)) ∪ ({x | ∃ k, x ∈ S k}ᶜ ∩ {x | 0 = k}) := by
      ext x
      simp only [n, mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
      by_cases hx : ∃ k, x ∈ S k
      · rw [dite_eq_left hx, Nat.find_eq_iff]
        simp [hx]
      · rw [dite_eq_right hx]; simp [hx]
    rw [this]
    exact (hU.inter ((hS k).inter (MeasurableSet.biInter (to_countable _) fun l _ => (hS l).compl))).union
      (hU.compl.inter (MeasurableSet.const _))
  let J : A × (D × C) → B := fun x => c (n x) x
  have hJ : Measurable J := by
    refine fun s hs => ?_
    have : J ⁻¹' s = ⋃ k, n ⁻¹' {k} ∩ c k ⁻¹' s := by ext x; simp [J]
    rw [this]
    exact MeasurableSet.iUnion fun k => (hn (measurableSet_singleton k)).inter (hc k hs)
  have hJu : ∀ x k, x ∈ S k → (∀ k l, x ∈ S k → x ∈ S l → k = l) → J x = c k x := fun x k hk hu => by
    have hx : ∃ k, x ∈ S k := ⟨k, hk⟩
    have : n x = k := by
      show (if h : ∃ k, x ∈ S k then Nat.find h else 0) = k
      rw [dite_eq_left hx]; exact hu _ _ (Nat.find_spec hx) hk
    show c (n x) x = _
    rw [this]
  -- the set of the unique samples
  let U : Set (A × (D × C)) := {x | ∀ k l, x ∈ S k → x ∈ S l → k = l}
  have mU : MeasurableSet U := by
    have : U = ⋂ k, ⋂ l, ((S k ∩ S l)ᶜ ∪ {x | k = l}) := by
      ext x
      simp only [U, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, not_and]
      exact forall_congr' fun k => forall_congr' fun l => by tauto
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => ((hS k).inter (hS l)).compl.union (MeasurableSet.const _)
  have u1 : ∀ᵐ x ∂(P.map F) ⊗ₘ κ', x ∈ U := by
    rw [← hlaw]
    exact (ae_map_iff hFGH mU).2 h2
  have u2 : ∀ᵐ ω ∂P, ∀ᵐ y ∂κ (F ω), (F ω, (y.1, red y.2)) ∈ U := by
    filter_upwards [ae_of_ae_map hG.1 (Measure.ae_ae_of_ae_compProd u1), hκω'] with ω a1 a2
    rw [a2] at a1
    exact ae_of_ae_map hT.aemeasurable a1
  have key : ∀ᵐ ω ∂P, ∀ᵐ y ∂κ (F ω), J (F ω, (y.1, red y.2)) = y.2 := by
    filter_upwards [h1, u2, hκω] with ω a1 a2 a3
    rw [← a3] at a1
    filter_upwards [a1, a2] with y ⟨k, b1, b2⟩ b3
    rw [hJu _ k b1 b3, b2]
  refine ⟨J, hJ, ?_, fun A' B' hA hB' => ?_⟩
  · have e1 : ∀ᵐ ω ∂P, (F ω, (G ω, H ω)) ∈ {x | ∃ k, x ∈ S k} := by
      refine (ae_map_iff hFGH hU).1 ?_
      rw [hlaw]
      refine Measure.ae_compProd_of_ae_ae hU ?_
      refine (ae_map_iff hG.1 ((Kernel.measurable_kernel_prodMk_left hU.compl) (measurableSet_singleton 0))).2 ?_
      filter_upwards [h1, hκω, hκω'] with ω a1 a2 a3
      show κ' (F ω) _ = 0
      rw [a3, Measure.map_apply hT (measurable_prodMk_left hU.compl), a2]
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 a1)
      rintro ⟨k, hk, -⟩
      exact hy ⟨k, hk⟩
    filter_upwards [e1, h2] with ω ⟨k, hk⟩ a2
    exact ⟨k, hk, hJu _ k hk a2⟩
  · have mW : MeasurableSet {x : A × (D × C) | x.1 ∈ A' ∧ J x ∈ B'} := (measurable_fst hA).inter (hJ hB')
    have e1 : P {ω | F ω ∈ A' ∧ J (F ω, (G ω, H ω)) ∈ B'} = ((P.map F) ⊗ₘ κ') {x | x.1 ∈ A' ∧ J x ∈ B'} := by
      rw [← hlaw, Measure.map_apply_of_aemeasurable hFGH mW]; rfl
    rw [e1, Measure.compProd_apply mW, lintegral_map' (Kernel.measurable_kernel_prodMk_left mW).aemeasurable hG.1]
    have hAn : NullMeasurableSet {ω | F ω ∈ A'} P := hG.1.nullMeasurableSet_preimage hA
    rw [← lintegral_indicator₀ hAn]
    refine lintegral_congr_ae ?_
    filter_upwards [key, hκω, hκω'] with ω a1 a2 a3
    by_cases hω : F ω ∈ A'
    · rw [indicator_of_mem (show ω ∈ {ω | F ω ∈ A'} from hω), a3, Measure.map_apply hT (measurable_prodMk_left mW), ← a2,
        Measure.map_apply measurable_snd hB']
      refine measure_congr ?_
      filter_upwards [a1] with y hy
      refine propext ?_
      show (F ω ∈ A' ∧ J (F ω, (y.1, red y.2)) ∈ B') ↔ y.2 ∈ B'
      rw [hy]; exact and_iff_right hω
    · rw [indicator_of_notMem (show ω ∉ {ω | F ω ∈ A'} from hω)]
      have : Prod.mk (F ω) ⁻¹' {x : A × (D × C) | x.1 ∈ A' ∧ J x ∈ B'} = ∅ := by ext y; simp [hω]
      rw [this, measure_empty]

end IGBlueprint.Lib.N40_4Fin
