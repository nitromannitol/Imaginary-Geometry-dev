import MoT.S06P8C
import MoT.S06P8G
import MoT.S06P8A
import MoT.S06P7

/-!
# 6.P8, part H: the law of the completed list of one level

`full_law`: on `A ∈ 𝒢_{S₀}` the completed list of the level `ρ` has the law `P(A) · Q_ρ^ℕ`. From the sequential identity 6.P7 and the abstract completion of part C.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8

open Anc6 Sk06 S06P2

instance (γ w : ℝ) : IsProbabilityMeasure (thinRaw γ w) := by unfold thinRaw; infer_instance

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

theorem full_law (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) (ρ : ℝ) :
    AEMeasurable (fun p k => fullMark γ D S H ρ k p) (P.prod (thinRaw γ w)) ∧
    ∀ A, MeasurableSet[(E.stop 0).measurableSpace] A →
      ((P.prod (thinRaw γ w)).restrict (Prod.fst ⁻¹' A)).map (fun p k => fullMark γ D S H ρ k p) =
        P A • Measure.infinitePi fun _ : ℕ => hitLaw γ (-wedgeDrift γ w) ρ := by
  obtain ⟨-, -, hc⟩ := S06P8A.lists hγ hw hw'
  obtain ⟨hcm, hcl⟩ := hc ρ
  have hent := fun k => (S06P5.n6_P7b hγ hw hw' E ρ k).1
  have hmark := fun k => S06P5.aemeasurable_markOr hγ hw hw' E ρ k
  -- Borel versions
  let e : ℕ → Set Ω := fun k => ⋂ i, ⋂ (_ : i ≤ k), {ω | (hent i).mk _ ω ≠ ⊤}
  let m : ℕ → Ω → Fl := fun k => (hmark k).mk _
  let c : ℕ → RawChain HField → Fl := fun k r => hcm.mk _ r k
  have he : ∀ k, MeasurableSet (e k) := fun k => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (hent i).measurable_mk (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  have ha : Antitone e := fun k l hkl ω hω => by
    simp only [e, mem_iInter] at hω ⊢
    exact fun i hi => hω i (hi.trans hkl)
  have hm : ∀ k, Measurable (m k) := fun k => (hmark k).measurable_mk
  have hcc : ∀ k, Measurable (c k) := fun k => (measurable_pi_apply k).comp hcm.measurable_mk
  have hR : (thinRaw γ w).map (fun y k => c k y) = Measure.infinitePi fun _ : ℕ => hitLaw γ (-wedgeDrift γ w) ρ := by
    rw [← hcl]; exact Measure.map_congr hcm.ae_eq_mk.symm
  have ae1 : ∀ᵐ ω ∂P, (∀ k, ω ∈ e k ↔ ent D S H ρ k ω ≠ ⊤) ∧ ∀ k, ent D S H ρ k ω ≠ ⊤ → m k ω = mark D S H ρ k ω := by
    filter_upwards [ae_all_iff.2 fun k => (hent k).ae_eq_mk, ae_all_iff.2 fun k => (hmark k).ae_eq_mk] with ω h1 h2
    refine ⟨fun k => ?_, fun k hk => (h2 k).symm.trans (ite_eq_left hk)⟩
    simp only [e, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h; rw [h1]; exact h k le_rfl
    · intro h i hi hi'
      rw [← h1] at hi'
      exact h (nthTime_top_mono hi' hi)
  have ae2 : (fun p k => fullMark γ D S H ρ k p) =ᵐ[P.prod (thinRaw γ w)] fun p k => comp e m c k p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae1, Measure.quasiMeasurePreserving_snd.ae hcm.ae_eq_mk] with p ⟨h1, h2⟩ h3
    funext k
    unfold fullMark comp
    by_cases hk : p.1 ∈ e k
    · rw [ite_eq_left hk, ite_eq_left ((h1 k).1 hk), h2 k ((h1 k).1 hk)]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk ((h1 k).2 h))]
      obtain ⟨N, -, h4, h5⟩ := exists_len ha hk
      have h6 : {i | ent D S H ρ i p.1 ≠ ⊤} = {i | i < N} := by
        ext i; exact ((h1 i).symm.trans (h4 i))
      rw [h6, ncard_lt, h5 k (not_lt.1 fun h => hk ((h4 k).2 h))]
      exact congrFun h3 _
  refine ⟨⟨_, measurable_pi_iff.2 (measurable_comp he hm hcc), ae2⟩, fun A hA => ?_⟩
  have hA' : MeasurableSet A := (E.stop 0).measurableSpace_le _ hA
  rw [Measure.map_congr (ae_restrict_of_ae ae2)]
  refine comp_law he ha hm hcc hR hA' fun B hB k => ?_
  have h := MoT.S06P7.n6_P7 hγ hw hw' E ρ k hA (B := Set.pi univ fun i : Fin k => B i) (MeasurableSet.univ_pi fun i => hB i) (hB k)
  have hbox : ∀ ω, (∀ k, ent D S H ρ k ω ≠ ⊤ → m k ω = mark D S H ρ k ω) → ent D S H ρ k ω ≠ ⊤ →
      ((∀ i < k, m i ω ∈ B i) ↔ (fun i : Fin k => mark D S H ρ i ω) ∈ Set.pi univ fun i : Fin k => B i) := fun ω h2 hk => by
    have h3 : ∀ i < k, m i ω = mark D S H ρ i ω := fun i hi => h2 i fun ht => hk (nthTime_top_mono ht hi.le)
    rw [mem_univ_pi, Fin.forall_iff]
    exact forall₂_congr fun i hi => by rw [h3 i hi]
  refine Eq.trans (measure_congr ?_) (h.trans (congrArg (· * _) (measure_congr ?_)))
  · filter_upwards [ae1] with ω ⟨h1, h2⟩
    refine propext ?_
    show ((ω ∈ A ∧ ω ∈ e k) ∧ ∀ i < k, m i ω ∈ B i) ∧ m k ω ∈ B k ↔
      ((ω ∈ A ∧ ent D S H ρ k ω ≠ ⊤) ∧ (fun i : Fin k => mark D S H ρ i ω) ∈ Set.pi univ fun i : Fin k => B i) ∧ mark D S H ρ k ω ∈ B k
    rw [h1]
    refine ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, (hbox ω h2 a.2).1 b⟩, by rwa [h2 k a.2] at c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, (hbox ω h2 a.2).2 b⟩, by rwa [h2 k a.2]⟩⟩
  · filter_upwards [ae1] with ω ⟨h1, h2⟩
    refine propext ?_
    show ((ω ∈ A ∧ ent D S H ρ k ω ≠ ⊤) ∧ (fun i : Fin k => mark D S H ρ i ω) ∈ Set.pi univ fun i : Fin k => B i) ↔
      ((ω ∈ A ∧ ω ∈ e k) ∧ ∀ i < k, m i ω ∈ B i)
    rw [h1]
    exact ⟨fun ⟨a, b⟩ => ⟨a, (hbox ω h2 a.2).2 b⟩, fun ⟨a, b⟩ => ⟨a, (hbox ω h2 a.2).1 b⟩⟩

/-- The labels of a Poisson chain are positive and different. -/
theorem ae_goodLab (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) : ∀ᵐ r ∂thinRaw γ w, S06P8A.GoodLab r := by
  have hc : 0 < -wedgeDrift γ w := by
    have h : -wedgeDrift γ w = (γ ^ 2 / 2 - w) / γ := by have := hγ.1.ne'; unfold wedgeDrift; field_simp; ring
    rw [h]; exact div_pos (by linarith) hγ.1
  have : SigmaFinite (beadMeasure γ (-wedgeDrift γ w)) := SRO3.sigmaFinite_bead γ hc
  have entry : ∀ {r : RawChain HField} {i : ℕ}, (r i).isSome → r i = some (lab r i, fieldAt r i) := fun {r i} hi => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hi
    simp [lab, fieldAt, hq]
  have h1 := S04J0.ae_mark (beadMeasure γ (-wedgeDrift γ w)) (p := fun _ => True) (ae_of_all _ fun _ => trivial)
  have h2 := S04J0.ae_labels_ne (beadMeasure γ (-wedgeDrift γ w))
  have h3 : ∀ᵐ r ∂poissonSeq (S04J0.labelled (beadMeasure γ (-wedgeDrift γ w))), S06P8A.GoodLab r := by
    filter_upwards [h1, h2] with r a b
    exact ⟨fun i hi => (a i _ _ (entry hi)).1.le, fun i j hi hj h => b i j _ _ _ (entry hi) (by rw [h]; exact entry hj)⟩
  exact h3

/-- What holds for almost every labelled chain. -/
theorem ae_chain (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ r ∂thinRaw γ w, ∀ n : ℕ, GoodList (-(n : ℝ)) (chainMark γ (-(n : ℝ)) r) ∧
      ∀ ρ', -(n : ℝ) < ρ' → chainMark γ ρ' r = thinList ρ' (chainMark γ (-(n : ℝ)) r) := by
  obtain ⟨h1, h2, h3⟩ := S06P8A.lists hγ hw hw'
  have h4 := ae_goodLab hγ hw'
  have h5 : ∀ᵐ r ∂thinRaw γ w, ∀ n : ℕ, GoodList (-(n : ℝ)) (chainMark γ (-(n : ℝ)) r) := ae_all_iff.2 fun n => by
    obtain ⟨a, b⟩ := h3 (-(n : ℝ))
    refine ae_of_ae_map a ?_
    rw [b]; exact ae_goodList (h1 _)
  filter_upwards [h2, h4, h5] with r a b d n
  exact ⟨d n, fun ρ' hρ => chain_thin hρ b (a n) (d n)⟩

/-- **The lists of the higher levels are the thinned list of the level `-N`**, for the completed lists. -/
theorem ae_full (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) :
    ∀ᵐ p ∂P.prod (thinRaw γ w), ∀ n : ℕ, ∀ ρ', -(n : ℝ) < ρ' →
      (fun k => fullMark γ D S H ρ' k p) = thinList ρ' fun k => fullMark γ D S H (-(n : ℝ)) k p := by
  have h1 : ∀ᵐ p ∂P.prod (thinRaw γ w), ∀ n : ℕ, GoodList (-(n : ℝ)) fun k => fullMark γ D S H (-(n : ℝ)) k p := ae_all_iff.2 fun n => by
    obtain ⟨a, b⟩ := full_law hγ hw hw' E (-(n : ℝ))
    refine ae_of_ae_map a ?_
    have := b univ MeasurableSet.univ
    rw [preimage_univ, Measure.restrict_univ, measure_univ, one_smul] at this
    rw [this]; exact ae_goodList ((S06P8A.lists hγ hw hw').1 _)
  filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae (ae_path E), Measure.quasiMeasurePreserving_fst.ae (S06P5.n6_P7a hγ hw hw' E),
    Measure.quasiMeasurePreserving_snd.ae (ae_chain hγ hw hw')] with p a b d e n ρ' hρ
  exact full_thin hρ b (d _) (d _) ((e n).2 ρ' hρ) ((e n).1.infinite ρ') ((a n).infinite ρ')

end MoT.S06P8
