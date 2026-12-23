import IGBlueprint.Lib.N69_2FinOwn
import IGBlueprint.Lib.N69_3FinRoP
import IGBlueprint.Lib.N47_2FinLawDis
import IGBlueprint.Lib.N47_2FinLawMix
import IGBlueprint.Lib.N47_2FinLawRstAsm
import IGBlueprint.Lib.N47_2FinLawChtMea
import IGBlueprint.Lib.N47_2FinLawPrdStp
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N66_3FinFbk

/-!
# Node 69.2, `GapStep`: the cells of the two walks for random boundary data

`rdm_good`: for random data `B` (`Rdm`) which are read from the record `old`, given the record and the two walks the fields in the cells have the laws of their
words, and the pieces of the chord are read from them (`N47_2FinLaw.GoodAt`). The proof is that of `N47_2FinLaw.good_ae`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (GoodAt wks tipB Cod Rel Into Btw)
open IGBlueprint.Lib.N47_2Fin (tipPlan tipSteps tipSteps_valid dual_flowing side_valid side_sub permits_mono)

attribute [-instance] curveTopology

variable {K : ℝ}

theorem meaStep : N47_2FinLaw.MeaStep := N47_2FinLaw.meaStep_of N47_2FinLaw.chtStep N47_2FinLaw.wrdStep N47_2FinLaw.restStep

theorem tip_word (hK : 4 < K) {b : Steps} (hb : b.valid) : (tipB K (b.word (dual K) 0 0, 0)).word (dual K) 0 0 = b.word (dual K) 0 0 := by
  obtain ⟨S, hS, h⟩ := N69_3Fin.tip_agree hK hb
  exact N63_6Fin.word_congr_ae (tipSteps_valid _ _) hb hS h _

/-- The walks depend on the word of the data only. -/
theorem wks_congr {b b' : Steps} (h : b.word (dual K) 0 0 = b'.word (dual K) 0 0) (ω : HField) : wks K b ω = wks K b' ω := by
  have h1 : Outward.initial (dual K) b ω = Outward.initial (dual K) b' ω := by unfold Outward.initial SwitchState.start; rw [h]
  have h2 : ∀ v, Outward.result (dual K) b v ω = Outward.result (dual K) b' v ω := fun v => by
    unfold Outward.result Outward.count Outward.atStage; rw [h1]
  unfold wks N47_2Fin.Wal.wk; simp only [h2]

theorem wks_tip (hK : 4 < K) {b : Steps} (hb : b.valid) (ω : HField) : wks K (tipB K (b.word (dual K) 0 0, 0)) ω = wks K b ω := wks_congr (tip_word hK hb) ω

theorem tip_law (hK : 4 < K) {b : Steps} (hb : b.valid) : (tipB K (b.word (dual K) 0 0, 0)).law = b.law := by
  obtain ⟨S, hS, h⟩ := N69_3Fin.tip_agree hK hb
  exact N47_2Fin.law_congr (tipSteps_valid _ _) hb hS h

theorem tip_perm (hK : 4 < K) {b : Steps} (hb : b.valid) {U : BoundaryPlan} (h : b.permits (dual K) U) : (tipB K (b.word (dual K) 0 0, 0)).permits (dual K) U :=
  N59_1Fin.permits_agree (S := insert (0 : ℝ) b.changes) (tipSteps_valid _ _) (fun y hy => by
    rw [Finset.mem_insert, not_or] at hy
    exact tip_value hK hb hy.1 hy.2) h

/-- A conditional law given `F` is the regular one of a measurable form of `F`. -/
theorem fin_reg {P : Measure HField} [IsFiniteMeasure P] {A : Type} [MeasurableSpace A] {Z Z1 : HField → A} {κ : A → Measure HField}
    (h : Given P Z id κ) (m1 : Measurable Z1) (e1 : ∀ᵐ g ∂P, Z g = Z1 g) [StandardBorelSpace HField] :
    ∀ᵐ g ∂P, κ (Z g) = condDistrib (id : HField → HField) Z1 P (Z1 g) := by
  have h2 : Given P Z id fun z => condDistrib (id : HField → HField) Z1 P z := by
    refine ⟨h.1, aemeasurable_id, (condDistrib (id : HField → HField) Z1 P).measurable.aemeasurable, ae_of_all _ fun z => inferInstance, fun B C hB hC => ?_⟩
    have a1 : (Z ⁻¹' B : Set HField) =ᵐ[P] Z1 ⁻¹' B := by
      filter_upwards [e1] with g hg
      refine propext ?_
      show Z g ∈ B ↔ Z1 g ∈ B
      rw [hg]
    have a2 : ({g | Z g ∈ B ∧ id g ∈ C} : Set HField) =ᵐ[P] Z1 ⁻¹' B ∩ id ⁻¹' C := a1.inter (ae_eq_refl _)
    rw [measure_congr a2, Measure.restrict_congr_set a1, ← setLIntegral_preimage_condDistrib m1 aemeasurable_id hC hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e1] with g hg
    rw [hg]
  filter_upwards [N27_1Fin.given_unique h h2 N66_3Fin.std_ae, e1] with g a1 a2
  rw [a1, a2]

theorem given_fib {P : Measure HField} [IsFiniteMeasure P] {A : Type} [MeasurableSpace A] {Z : HField → A} {κ : A → Measure HField}
    (h : Given P Z id κ) {q : HField → Prop} (hq : ∀ᵐ g ∂P, q g) : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (Z g), q g' :=
  have : Nonempty HField := ⟨0⟩
  ae_of_ae_map h.1 (N61_2Fin.ae_fib h hq)

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] {P : Measure HField} [IsFiniteMeasure P] {old : HField → X}
  {κ : X → Measure HField} {B : HField → Steps} {f : HField → HField} {ψ : X → Word}

omit [StandardBorelSpace X] [Nonempty X] in
theorem Rdm.wks_aem (h : Rdm P (dual K) old κ B f) (hK : 4 < K) (hG : ∀ᵐ g ∂P, (B g).permits (dual K) tipPlan) : AEMeasurable (fun g => wks K (B g) (f g)) P := by
  have hs : ∀ s : Side, ∀ᵐ g ∂P, (B g).permits (dual K) [foreverTurn s.θ s] := fun s => hG.mono fun g e => permits_mono e (side_sub s)
  exact (h.walk (dual_flowing hK) (side_valid .left) (hs .left)).prodMk (h.walk (dual_flowing hK) (side_valid .right) (hs .right))

/-- **The cells for random data, given the record and the walks.** -/
theorem Rdm.good (h : Rdm P (dual K) old κ B f) (hK : 4 < K) (hG : ∀ᵐ g ∂P, (B g).permits (dual K) tipPlan)
    (hψ : ∀ᵐ g ∂P, (B g).word (dual K) 0 0 = ψ (old g)) {κ' : X × (Curve × Curve) → Measure HField}
    (hκ' : Given P (fun g => (old g, wks K (B g) (f g))) id κ') :
    ∀ᵐ g ∂P, GoodAt K ((B g).word (dual K) 0 0, 0) (wks K (B g) (f g)).1 (wks K (B g) (f g)).2 ((κ' (old g, wks K (B g) (f g))).map f) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have hWa := h.wks_aem hK hG
  set d := h.given.1.mk old with hd
  have md : Measurable d := h.given.1.measurable_mk
  have ed : ∀ᵐ g ∂P, old g = d g := h.given.1.ae_eq_mk
  set W := hWa.mk _ with hW
  have mW : Measurable W := hWa.measurable_mk
  have eW : ∀ᵐ g ∂P, wks K (B g) (f g) = W g := hWa.ae_eq_mk
  set y := h.fld.mk f with hy
  have my : Measurable y := h.fld.measurable_mk
  have ey : ∀ᵐ g ∂P, f g = y g := h.fld.ae_eq_mk
  obtain ⟨p0, hp0, -, hp1⟩ := AeFactor.ae_factor (P := P) md h.word.measurable_mk (ψ := ψ) (by
    filter_upwards [hψ, ed, h.word.ae_eq_mk] with g a1 a2 a3
    rw [← a3, a1, a2])
  have ep : ∀ᵐ g ∂P, (B g).word (dual K) 0 0 = p0 (d g) := by
    filter_upwards [hp1, h.word.ae_eq_mk] with g a1 a2; rw [a2, a1]
  let p : X → Word × ℝ := fun x => (p0 x, 0)
  have hp : Measurable p := hp0.prodMk measurable_const
  -- the law of the field given the record
  have hlaw : ∀ᵐ g ∂P, condDistrib y d P (d g) = (tipB K (p (d g))).law ∧ (tipB K (p (d g))).permits (dual K) tipPlan := by
    have e2 := condDistrib_comp (μ := P) md.aemeasurable aemeasurable_id my
    filter_upwards [fin_reg h.given md ed, ae_of_ae_map md.aemeasurable e2, h.law, h.valid, ep, hG, given_fib h.given ey] with g a1 a2 a3 a4 a5 a6 a7
    have e3 : p (d g) = ((B g).word (dual K) 0 0, 0) := by show (p0 (d g), (0:ℝ)) = _; rw [a5]
    rw [e3]
    refine ⟨?_, tip_perm hK a4 a6⟩
    simp only [Function.comp_id] at a2
    rw [a2, Kernel.map_apply _ my, ← a1, tip_law hK a4, ← a3.2]
    exact Measure.map_congr (a7.mono fun g' b => b.symm)
  have hlive := AeFactor.ae_map_of_ae (P := P) (p := fun c => condDistrib y d P c = (tipB K (p c)).law ∧ (tipB K (p c)).permits (dual K) tipPlan) md hlaw
  have hpair := N47_2FinLaw.pair_fibre (P := P) md mW my (live := fun _ => True) (f := fun c => wks K (tipB K (p c))) (by
    filter_upwards [eW, ey, ep, h.valid] with g a1 a2 a3 a4 _
    rw [← a1, ← a2]
    show _ = wks K (tipB K (p0 (d g), 0)) (f g)
    rw [← a3, wks_tip hK a4])
  have key := N47_2FinLaw.tower (P := P) (p := fun x : X × (Curve × Curve) => GoodAt K (p x.1) x.2.1 x.2.2 (condDistrib y (fun h => (d h, W h)) P x)) md mW my
    (meaStep K hK (X := X × (Curve × Curve)) (fun x => p x.1) (fun x => x.2.1) (fun x => x.2.2) (hp.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) (condDistrib y (fun h => (d h, W h)) P) inferInstance
      (P.map fun h => (d h, W h)) inferInstance) (by
      filter_upwards [hlive, hpair] with c a1 a2 θ hθ hθe hpr
      obtain ⟨b1, b2⟩ := a1
      have hvb : (tipB K (p c)).valid := tipSteps_valid _ _
      have b3 := N47_2FinLaw.aem_wks hK hvb b2
      rw [← b1] at b3
      obtain ⟨b4, b5⟩ := a2 trivial b3
      rw [b4, b5, b1] at hpr
      have hPb : IsProbabilityMeasure (tipB K (p c)).law := N42_1Fin.prob_law (dual_flowing hK) hvb
      have b6 := N47_2FinLaw.fixStep K (p c) hK b2 θ hθ hpr
      rw [b5, b1]
      rw [b1] at b3
      refine (N47_2FinLaw.ae_map_of_ae' (p := fun g : Curve × Curve => GoodAt K (p c) g.1 g.2 (θ g)) b3 b6).mono fun g h1 => ?_
      rw [hθe] at h1; exact h1)
  have mV : Measurable fun g => (d g, W g) := md.prodMk mW
  have eV : ∀ᵐ g ∂P, (old g, wks K (B g) (f g)) = (d g, W g) := by filter_upwards [ed, eW] with g a1 a2; rw [a1, a2]
  have e2 := condDistrib_comp (μ := P) mV.aemeasurable aemeasurable_id my
  filter_upwards [key, eW, ep, fin_reg hκ' mV eV, ae_of_ae_map mV.aemeasurable e2, given_fib hκ' ey] with g a1 a2 a3 a4 a5 a6
  simp only [Function.comp_id] at a5
  rw [a5, Kernel.map_apply _ my, ← a4, ← Measure.map_congr a6] at a1
  rw [a2, a3]
  rw [a2] at a1
  exact a1

end IGBlueprint.Lib.N69_2Fin
