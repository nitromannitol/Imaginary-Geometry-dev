import IGBlueprint.Lib.N50_2FinYLaw
import IGBlueprint.Lib.N24_4Prescription
import IGBlueprint.Lib.N21_2FinCanon
import IGBlueprint.S21Entrance
import IGBlueprint.S21Entrance

/-!
# Node 50.2, step `LowStep`: the entrance law is invariant under turns

`trn_ent`: the joint law of the ray and the regular field is invariant under `trn p α`. The proof is the uniqueness 21.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib N21_3 N24_4 N24_5 N21_2

variable {p : Seed} (hp : p.good) (α : ℝ)
include hp

theorem phase_rot {P Q : Measure (PlanePair p)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {H K : Type} [MeasurableSpace H] [MeasurableSpace K] {F : PlanePair p → H} {G : PlanePair p → K} {S T : PlanePair p → PlanePair p}
    (hT : MeasurePreserving T P Q) (hS : MeasurePreserving S Q P)
    (hTm : Measurable[(readSigma P F), (readSigma Q G)] T) (hSn : Measurable[(readSigma Q G), (readSigma P F)] S) (he : ∀ᵐ x ∂P, S (T x) = x)
    {a : ℂ} (ha : a ≠ 0) (c : ℝ) (hfield : ∀ᵐ y ∂Q, y.2 = (S y).2.inChart ⊤ (fun z => a * z) (fun _ => c)) {φ : PlaneTest} (hφ : resonant p.r φ) :
    condExp (readSigma Q G) Q (fun y => y.2.character φ) =ᵐ[Q] fun y =>
      cis (c * mass φ) * condExp (readSigma P F) P (fun x => x.2.character (push ha φ)) (S y) := by
  have hr := seed_r_pos hp
  let f : PlanePair p → ℂ := fun x => x.2.character (push ha φ)
  have hp' : resonant p.r (push ha φ) := by simpa only [resonant, mass_push] using hφ
  have hf : Integrable f P := by
    refine (integrable_const (1 : ℝ)).mono' ((measurable_character hr hp').comp measurable_snd).aestronglyMeasurable ?_
    exact .of_forall fun x => (Lib.norm_cis _).le
  let b := cis (c * mass φ)
  have herr : (fun y : PlanePair p => y.2.character φ) =ᵐ[Q] b • (f ∘ S) := by
    filter_upwards [hfield] with y hy
    rw [hy, scale_character ha _ hr hφ, mul_comm]
    rfl
  refine (condExp_congr_ae herr).trans ((condExp_smul b (f ∘ S) (readSigma Q G)).trans ?_)
  filter_upwards [cond_change (N21_3.readSigma_le P F) (N21_3.readSigma_le Q G) hT hS hTm hSn he hf] with y hy
  exact congrArg (b * ·) hy

theorem green_turn {P Q : Measure (PlanePair p)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {H K : Type} [MeasurableSpace H] [MeasurableSpace K] {F : PlanePair p → H} {G : PlanePair p → K} {S T : PlanePair p → PlanePair p}
    (hT : MeasurePreserving T P Q) (hS : MeasurePreserving S Q P)
    (hTm : Measurable[(readSigma P F), (readSigma Q G)] T) (hSn : Measurable[(readSigma Q G), (readSigma P F)] S) (he : ∀ᵐ x ∂P, S (T x) = x)
    (hfield : ∀ᵐ y ∂Q, y.2 = (S y).2.inChart ⊤ (fun z => cis (-α) * z) (fun _ => tc p α)) (hray : ∀ᵐ y ∂Q, y.1 = rot α (S y).1)
    (τ : PlaneRay → ℝ) {M : PlanePair p → PlaneField}
    (hG : ModGreenGiven P (readSigma P F) Prod.snd M (fun x => x.1.outside (τ (rot α x.1)))) :
    ModGreenGiven Q (readSigma Q G) Prod.snd (fun y => pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => tc p α) (M (S y)))
      (fun y => y.1.outside (τ y.1)) := by
  have hmap := measurable_pullAdd_scale (cis_ne (-α)) (tc p α)
  refine ⟨hmap.comp_aemeasurable (hG.1.comp_quasiMeasurePreserving hS.quasiMeasurePreserving),
    fun B hB => known_comp hS hSn (hG.2.1 _ (hmap hB)), fun φ hφ => ?_⟩
  have hp' : resonant p.r (push (cis_ne (-α)) φ) := by simpa only [resonant, mass_push] using hφ
  have hq := hG.2.2 _ hp'
  refine (phase_rot hp hT hS hTm hSn he (cis_ne (-α)) (tc p α) hfield hφ).trans ?_
  filter_upwards [hray, hS.quasiMeasurePreserving.ae hq] with y hy h
  rw [h, hy, green_rot, phase_gaussian, pullAdd_scale_apply (cis_ne (-α))]

/-- **The prescription of 21.2 is kept by a turn.** -/
theorem presc_rot {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) (hC : ∀ᵐ x ∂J, x.1.canonical) (hC' : ∀ᵐ x ∂J, (rot α x.1).canonical) :
    PlanePrescription p (J.map (trn p α)) ∧ ∀ᵐ x ∂J.map (trn p α), x.1.canonical := by
  have := hJ.1
  let Q := J.map (trn p α)
  have hT := trn_pres hp α J
  have hnorm : ∀ᵐ x ∂J, x.1.normalized := hC.mono fun _ h => h.1
  have hS := trn_back hp α hnorm
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 hJ.1
  have hinv := trn_undo hp α J
  have hc : ∀ᵐ y ∂Q, y.1.canonical := by
    filter_upwards [hinv, hS.quasiMeasurePreserving.ae hC'] with y hy hx
    exact hy ▸ (show (trn p α (trn p (-α) y)).1.canonical from hx)
  refine ⟨⟨hQ, ?_, ?_, ?_⟩, hc⟩
  · rw [Measure.map_map measurable_snd hT.measurable]
    have h := isWPField_scale (cis_ne (-α)) (tc p α) (seed_r_pos hp) hJ.2.1
    rw [Measure.map_map (measurable_inChart_scale (seed_r_pos hp) (cis_ne (-α)) _) measurable_snd] at h
    exact h
  · exact hc.mono fun y hy => ⟨hy.1, fun T => ⟨(hy.2 T).1, (hy.2 T).2.1⟩⟩
  intro τ hτ G
  have hstop := stop_rot α (trn_fst hp α J) hτ
  obtain ⟨M, hM, hg⟩ := hJ.2.2.2 _ hstop
  have hray : ∀ᵐ y ∂Q, y.1 = rot α (trn p (-α) y).1 := hinv.mono fun y hy => congrArg Prod.fst hy.symm
  obtain ⟨ht, hs⟩ := trn_records hp α hnorm τ
  refine ⟨fun y => pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => tc p α) (M (trn p (-α) y)), ?_, ?_⟩
  · filter_upwards [hS.quasiMeasurePreserving.ae hM, hS.quasiMeasurePreserving.ae hC, hray] with y hy hc' hey
    obtain ⟨hb, k, hk⟩ := hy
    have he : (trn p (-α) y).1.generated := fun t => (hc'.2 t).1
    rw [hey]
    exact represents_rot he hb hk
  · exact green_turn hp α hT hS ht hs (hnorm.mono fun x hx => trn_inv hp α x hx) (hinv.mono fun y hy => congrArg Prod.snd hy.symm) hray τ hg

/-- **The joint law of the ray and the regular field is invariant under turns.** -/
theorem trn_ent : MeasurePreserving (trn p α) (entrance p) (entrance p) := by
  have hI : IsEntrance p (entrance p) := Classical.epsilon_spec (IGBlueprint.n21_2 p hp).2
  have hC := hI.2.2.1
  have hl : (entrance p).map Prod.fst = p.rayLaw := hI.1.1
  have hgood : ∀ᵐ x ∂entrance p, (rot α x.1).canonical := by
    have h1 : MeasurePreserving (fun x : PlanePair p => rot α x.1) (entrance p) p.rayLaw :=
      ⟨(measurable_rot α).comp measurable_fst, by
        rw [show (fun x : PlanePair p => rot α x.1) = rot α ∘ Prod.fst from rfl, ← Measure.map_map (measurable_rot α) measurable_fst, hl, rot_law hp]⟩
    have h2 : ∀ᵐ e ∂p.rayLaw, e.canonical := (have : Fact p.good := ⟨hp⟩; N21_2Fin.ae_canonical (p := p)).mono fun _ h => h.1
    exact h1.quasiMeasurePreserving.ae h2
  obtain ⟨h1, h2⟩ := presc_rot hp α hI.2.1 hC hgood
  exact ⟨trn_meas hp α, (IGBlueprint.n21_3 p hp _ h1).2.1 (Or.inr h2)⟩

end IGBlueprint.Lib.N50_2Fin.LowY
