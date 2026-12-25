import MoT.S06P6H
import MoT.S03F5

/-!
# P6, part I: the coupling of the field beyond the cut with the bead, for fixed observations
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 S03F3 S03F5 Sk06 S03F1 S04B2 S04L2

instance (U : Window) : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _

instance : StandardBorelSpace (RadData × ModeData) := StandardBorelSpace.prod

instance : IsProbabilityMeasure mixField := by unfold mixField; infer_instance

theorem mixPaths_eq : mixPaths = mixRad.prod modesLaw := rfl

/-- A Borel function `Ψ` which reads the paths on a Borel set `W` of full measure. -/
structure Reads (Ψ : Fld rightStrip → Paths) (W : Set (Fld rightStrip)) : Prop where
  meas : Measurable Ψ
  set : MeasurableSet W
  full : ∀ᵐ G ∂mixField, G ∈ W
  law : mixField.map Ψ = mixPaths
  series : ∀ G ∈ W, HalfSeries (Ψ G).1 (Ψ G).2 G

theorem exists_reads : ∃ Ψ W, Reads Ψ W := by
  obtain ⟨Ψ, m, h1, h2⟩ := mix_modes
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  exact ⟨Ψ, Nᶜ, m, mN.compl, measure_eq_zero_iff_ae_notMem.1 h0, h1, fun G hG => by_contra fun h => hG (hN h)⟩

/-- The paths which reach the depth `a`. -/
def Down (c a : ℝ) : Set Paths := {x | fall c x.1 ∈ Hits a}

theorem measurableSet_Down (c a : ℝ) : MeasurableSet (Down c a) := ((measurable_fall c).comp measurable_fst) (measurableSet_Hits a)

/-- **Success has the probability `e^{-ca}`, and then the data have the law `radData ⊗ modesLaw`.** -/
theorem map_down {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    (mixPaths.restrict (Down c a)).map (fun x => (cutData c a x.1, x.2)) = ENNReal.ofReal (Real.exp (-(c * a))) • (radData c a).prod modesLaw := by
  have e : Down c a = (fall c ⁻¹' Hits a) ×ˢ (univ : Set (ℕ → HalfPath)) := by ext x; simp [Down]
  rw [e, mixPaths_eq, ← Measure.prod_restrict, Measure.restrict_univ]
  have h := Measure.map_prod_map (mixRad.restrict (fall c ⁻¹' Hits a)) modesLaw (measurable_cutData c a) measurable_id
  rw [map_cutData hc ha, Measure.map_id, Measure.prod_smul_left] at h
  exact h.symm

theorem prob_radData {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : IsProbabilityMeasure (radData c a) := by
  rw [← map_beadData hc ha]; have := measurable_beadData c a; infer_instance

theorem mix_down {c a : ℝ} (hc : 0 < c) (ha : 0 < a) {Ψ : Fld rightStrip → Paths} {W : Set (Fld rightStrip)} (R : Reads Ψ W) :
    mixField (Ψ ⁻¹' Down c a) = ENNReal.ofReal (Real.exp (-(c * a))) := by
  have := prob_radData hc ha
  have m1 : Measurable fun x : Paths => (cutData c a x.1, x.2) := ((measurable_cutData c a).comp measurable_fst).prodMk measurable_snd
  have h := congrArg (fun μ => μ univ) (map_down hc ha)
  simp only [Measure.map_apply m1 MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
  rw [← h, ← R.law, Measure.map_apply R.meas (measurableSet_Down c a)]

/-- The conditional law of the data given success. -/
theorem map_cond {c a : ℝ} (hc : 0 < c) (ha : 0 < a) {Ψ : Fld rightStrip → Paths} {W : Set (Fld rightStrip)} (R : Reads Ψ W) (α : ℕ → ℝ) (l : ℝ≥0) :
    (mixField[|Ψ ⁻¹' Down c a]).map (fun G => withModes α l (cutData c a (Ψ G).1, (Ψ G).2)) = ((radData c a).prod modesLaw).map (withModes α l) := by
  have m1 : Measurable fun x : Paths => (cutData c a x.1, x.2) := ((measurable_cutData c a).comp measurable_fst).prodMk measurable_snd
  have mw := measurable_withModes α l
  have m2 : Measurable fun x : Paths => withModes α l (cutData c a x.1, x.2) := mw.comp m1
  have m3 : Measurable fun G => withModes α l (cutData c a (Ψ G).1, (Ψ G).2) := m2.comp R.meas
  have e0 : ENNReal.ofReal (Real.exp (-(c * a))) ≠ 0 := by simp [Real.exp_pos]
  have e1 : (mixField.restrict (Ψ ⁻¹' Down c a)).map (fun G => withModes α l (cutData c a (Ψ G).1, (Ψ G).2)) =
      ENNReal.ofReal (Real.exp (-(c * a))) • ((radData c a).prod modesLaw).map (withModes α l) := by
    have h1 : (mixField.restrict (Ψ ⁻¹' Down c a)).map Ψ = mixPaths.restrict (Down c a) := by
      rw [← R.law, Measure.restrict_map R.meas (measurableSet_Down c a)]
    have h2 : (fun G => withModes α l (cutData c a (Ψ G).1, (Ψ G).2)) = (withModes α l ∘ fun x : Paths => (cutData c a x.1, x.2)) ∘ Ψ := rfl
    rw [h2, ← Measure.map_map (mw.comp m1) R.meas, h1, ← Measure.map_map mw m1, map_down hc ha, Measure.map_smul]
    exact mw.aemeasurable
  rw [ProbabilityTheory.cond, Measure.map_smul, e1, mix_down hc ha R, smul_smul, ENNReal.inv_mul_cancel e0 ENNReal.ofReal_ne_top, one_smul]
  exact m3.aemeasurable

/-- The law of the data of the bead. -/
theorem map_dataB {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (l : ℝ) {Ψ : HField → ℕ → C(ℝ, ℝ)} (mΨ : Measurable Ψ)
    (hl : (gaussField hWin latH).map Ψ = Measure.infinitePi (fun n : ℕ => modeLaw 2 (n + 1))) :
    (fieldSample hWin latH).map (dataB Ψ c a l) = (radData c a).prod lawS := by
  have m1 : Measurable fun (b : ℕ → C(ℝ, ℝ)) n => statMode (n + 1) (-l) (b n) :=
    measurable_pi_iff.2 fun n => (measurable_statMode (n + 1) (-l)).comp (measurable_pi_apply n)
  have h1 : (gaussField hWin latH).map (fun Y n => statMode (n + 1) (-l) (Ψ Y n)) = lawS := by
    have e : (fun (Y : HField) n => statMode (n + 1) (-l) (Ψ Y n)) = (fun (b : ℕ → C(ℝ, ℝ)) n => statMode (n + 1) (-l) (b n)) ∘ Ψ := rfl
    rw [e, ← Measure.map_map m1 mΨ, hl]
    have : ∀ n : ℕ, IsProbabilityMeasure (modeLaw 2 (n + 1)) := fun n => (gpath_mode (v := 2) zero_le_two n.succ_pos).prob
    rw [Measure.infinitePi_map_pi (fun n : ℕ => modeLaw 2 (n + 1)) fun n => measurable_statMode (n + 1) (-l)]
    unfold lawS
    congr 1
    funext n
    exact map_statMode n.succ_pos (-l)
  have h := Measure.map_prod_map twoSided (gaussField hWin latH) (measurable_beadData c a) (m1.comp mΨ)
  rw [map_beadData hc ha] at h
  exact h.symm.trans (congrArg _ h1)

theorem measurable_dataB {Ψ : HField → ℕ → C(ℝ, ℝ)} (mΨ : Measurable Ψ) (c a l : ℝ) : Measurable (dataB Ψ c a l) := by
  have m1 : Measurable fun (Y : HField) n => statMode (n + 1) (-l) (Ψ Y n) :=
    measurable_pi_iff.2 fun n => (measurable_statMode (n + 1) (-l)).comp ((measurable_pi_apply n).comp mΨ)
  exact ((measurable_beadData c a).comp measurable_fst).prodMk (m1.comp measurable_snd)

/-- **The coupling, for the data.** -/
theorem data_coupling {c a : ℝ} (hc : 0 < c) (ha : 0 < a) {Ψ : Fld rightStrip → Paths} {W : Set (Fld rightStrip)} (R : Reads Ψ W) (α : ℕ → ℝ) (l : ℝ≥0)
    {Φ : HField → ℕ → C(ℝ, ℝ)} (mΦ : Measurable Φ) (hΦ : (gaussField hWin latH).map Φ = Measure.infinitePi (fun n : ℕ => modeLaw 2 (n + 1))) :
    ∃ q : Measure (Fld rightStrip × (TwoSided × HField)), IsProbabilityMeasure q ∧ q.map Prod.fst = mixField[|Ψ ⁻¹' Down c a] ∧
      q.map Prod.snd = fieldSample hWin latH ∧ ∀ B : Set RadData, MeasurableSet B →
        q {p | cutData c a (Ψ p.1).1 ∈ B ∧ (((cutData c a (Ψ p.1).1).1.1 : ℝ) - l < 1 ∨
            withModes α l (cutData c a (Ψ p.1).1, (Ψ p.1).2) ≠ dataB Φ c a l p.2)} ≤
          ∫⁻ p in {p | cutData c a (Ψ p.1).1 ∈ B}, outErr 51 (coefSize α) (((cutData c a (Ψ p.1).1).1.1 : ℝ) - l) ∂q := by
  have := prob_radData hc ha
  obtain ⟨j, hj, h1, h2, h3⟩ := couple_data α l (radData c a)
  have mg : Measurable fun G => withModes α l (cutData c a (Ψ G).1, (Ψ G).2) :=
    (measurable_withModes α l).comp (((measurable_cutData c a).comp R.meas.fst).prodMk R.meas.snd)
  have mh := measurable_dataB mΦ c a l
  have hne : mixField (Ψ ⁻¹' Down c a) ≠ 0 := by rw [mix_down hc ha R]; simp [Real.exp_pos]
  have : IsProbabilityMeasure (mixField[|Ψ ⁻¹' Down c a]) := cond_isProbabilityMeasure hne
  obtain ⟨q, hq, q1, q2, q3⟩ := exists_glue mg mh (h1.trans (map_cond hc ha R α l).symm) (h2.trans (map_dataB hc ha l mΦ hΦ).symm)
  refine ⟨q, hq, q1, q2, fun B hB => ?_⟩
  have hd : Measurable fun e : RadData => (e.1.1 : ℝ) - l := (measurable_coe_nnreal_real.comp measurable_fst.fst).sub_const _
  have hT' : Measurable fun p : (RadData × ModeData) × (RadData × ModeData) => outErr 51 (coefSize α) ((p.1.1.1.1 : ℝ) - l) :=
    ((measurable_outErr _ _).comp hd).comp measurable_fst.fst
  have hS : MeasurableSet {p : (RadData × ModeData) × (RadData × ModeData) | p.1.1 ∈ B} := measurable_fst.fst hB
  have hN : MeasurableSet {p : (RadData × ModeData) × (RadData × ModeData) | p.1.1 ∈ B ∧ ((p.1.1.1.1 : ℝ) - l < 1 ∨ p.1 ≠ p.2)} :=
    hS.inter ((measurableSet_lt (hd.comp measurable_fst.fst) measurable_const).union (measurableSet_eq_fun measurable_fst measurable_snd).compl)
  have h4 := h3 B hB
  rw [← q3, Measure.map_apply (mg.prodMap mh) hN, setLIntegral_map hS hT' (mg.prodMap mh)] at h4
  exact h4

end MoT.S06P6
