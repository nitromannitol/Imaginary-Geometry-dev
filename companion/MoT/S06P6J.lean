import MoT.S06P6I
import MoT.S03F3

/-!
# P6, part J: the comparison for fixed observations, for the fields themselves and as an inequality of integrals
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 S03F3 S03F5 Sk06 S03F1 S04B2 S04L2

section
variable (Ψ : Fld rightStrip → Paths) (W : Set (Fld rightStrip)) (c r : ℝ) (l : ℝ≥0)

/-- Success, as a Borel set of (observations, field). -/
def Suc : Set (Obs × Fld rightStrip) := {q | Ψ q.2 ∈ Down c (r - q.1.1)}

/-- The distance to the hit. -/
def dst (q : Obs × Fld rightStrip) : ℝ := ((cutData c (r - q.1.1) (Ψ q.2).1).1.1 : ℝ)

/-- Where the field is read from the data. -/
def Good : Set (Obs × Fld rightStrip) := {q | coefSize q.1.2 ≠ ⊤ ∧ q.2 ∈ W ∧ q ∈ Suc Ψ c r ∧ (l : ℝ) ≤ dst Ψ c r q}

/-- The field beyond the cut in the chart of the hit, on `x > -l`; zero where it is not read. -/
def farC (q : Obs × Fld rightStrip) : Fld (farStrip l) :=
  if q ∈ Good Ψ W c r l then farPart l (dst Ψ c r q) (beyond q.1.1 (-c) q.1.2 q.2) else 0

end

variable {Ψ : Fld rightStrip → Paths} {W : Set (Fld rightStrip)}

theorem measurable_coefSize : Measurable coefSize := by
  unfold coefSize
  exact Measurable.ennreal_tsum fun n => ((measurable_pi_apply n).enorm).div_const _

theorem measurable_dst (R : Reads Ψ W) (c r : ℝ) : Measurable (dst Ψ c r) := by
  have h : Measurable fun q : Obs × Fld rightStrip => cutData c (r - q.1.1) (Ψ q.2).1 :=
    measurable_cutObs c (measurable_const.sub measurable_fst.fst) (R.meas.comp measurable_snd).fst
  exact measurable_coe_nnreal_real.comp h.fst.fst

theorem measurableSet_Suc (R : Reads Ψ W) (c r : ℝ) : MeasurableSet (Suc Ψ c r) := by
  have e : Suc Ψ c r = {q | fall c (Ψ q.2).1 (hit (r - q.1.1) (fall c (Ψ q.2).1)) = -(r - q.1.1)} := by
    ext q
    exact ⟨fun h => at_hit h, fun h => ⟨_, h⟩⟩
  rw [e]
  have h1 : Measurable fun q : Obs × Fld rightStrip => r - q.1.1 := measurable_const.sub measurable_fst.fst
  have h2 : Measurable fun q : Obs × Fld rightStrip => fall c (Ψ q.2).1 := (measurable_fall c).comp (R.meas.comp measurable_snd).fst
  have h3 : Measurable fun q : Obs × Fld rightStrip => hit (r - q.1.1) (fall c (Ψ q.2).1) := measurable_hit2.comp (h1.prodMk h2)
  exact measurableSet_eq_fun ((continuous_eval : Continuous fun p : HalfPath × ℝ≥0 => p.1 p.2).measurable.comp (h2.prodMk h3)) h1.neg

theorem measurable_farC (R : Reads Ψ W) (c r : ℝ) (l : ℝ≥0) : Measurable (farC Ψ W c r l) := by
  have hG : MeasurableSet (Good Ψ W c r l) :=
    ((measurable_coefSize.comp measurable_fst.snd) (measurableSet_singleton ⊤).compl).inter ((measurable_snd R.set).inter
      ((measurableSet_Suc R c r).inter (measurableSet_le measurable_const (measurable_dst R c r))))
  have mD : Measurable fun q : Obs × Fld rightStrip => dataC c r l (q.1, Ψ q.2) :=
    (measurable_dataC c r l).comp (measurable_fst.prodMk (R.meas.comp measurable_snd))
  exact measurable_of_vals (f := fun q => farPart l (dst Ψ c r q) (beyond q.1.1 (-c) q.1.2 q.2)) hG
    (v := fun φ q => vals r l φ (dataC c r l (q.1, Ψ q.2))) (fun φ => (measurable_vals r l φ).comp mD) fun q hq φ =>
      cut_vals (p := (q.1, Ψ q.2)) hq.1 (R.series _ hq.2.1) hq.2.2.1 (NNReal.coe_le_coe.1 hq.2.2.2) φ

/-- **The coupling for fixed observations** `p = (m, α)`. -/
theorem fixed (R : Reads Ψ W) {c r : ℝ} (hc : 0 < c) (l : ℝ≥0) {p : Obs} (hp : p.1 < r) (hα : coefSize p.2 ≠ ⊤) :
    ∃ q : Measure (Fld rightStrip × (TwoSided × HField)), IsProbabilityMeasure q ∧ q.map Prod.fst = mixField[|{G | (p, G) ∈ Suc Ψ c r}] ∧
      q.map Prod.snd = fieldSample hWin latH ∧ ∀ B : Set ℝ, MeasurableSet B →
        q {x | dst Ψ c r (p, x.1) ∈ B ∧ (dst Ψ c r (p, x.1) - l < 1 ∨ farC Ψ W c r l (p, x.1) ≠ restrictField (farStrip l) (beadFld c r x.2))} ≤
          ∫⁻ x in {x | dst Ψ c r (p, x.1) ∈ B}, outErr 51 (coefSize p.2) (dst Ψ c r (p, x.1) - l) ∂q := by
  obtain ⟨Φ, mΦ, h1, h2⟩ := modes_half
  have ha : 0 < r - p.1 := sub_pos.2 hp
  obtain ⟨q, hq, q1, q2, q3⟩ := data_coupling hc ha R p.2 l mΦ h1
  refine ⟨q, hq, q1, q2, fun B hB => ?_⟩
  have mB : MeasurableSet {e : RadData | ((e.1.1 : ℝ≥0) : ℝ) ∈ B} := (measurable_coe_nnreal_real.comp measurable_fst.fst) hB
  refine le_trans (measure_mono_ae ?_) (q3 _ mB)
  have a1 : ∀ᵐ x ∂q, x.1 ∈ W ∧ (p, x.1) ∈ Suc Ψ c r := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun G => G ∈ W ∧ (p, G) ∈ Suc Ψ c r) ?_
    rw [q1]
    have h3 : MeasurableSet (Ψ ⁻¹' Down c (r - p.1)) := R.meas (measurableSet_Down c _)
    filter_upwards [cond_absolutelyContinuous.ae_le R.full, ae_cond_mem h3] with G h4 h5 using ⟨h4, h5⟩
  have a2 : ∀ᵐ x ∂q, x.2.1.1 0 = 0 ∧ cp 2 c x.2.1.2.1 0 = 0 ∧ CosSeries (Φ x.2.2) x.2.2 := by
    refine ae_of_ae_map measurable_snd.aemeasurable (p := fun y : TwoSided × HField => y.1.1 0 = 0 ∧ cp 2 c y.1.2.1 0 = 0 ∧ CosSeries (Φ y.2) y.2) ?_
    rw [q2]
    filter_upwards [(measurePreserving_fst (μ := twoSided) (ν := gaussField hWin latH)).quasiMeasurePreserving.ae (ae_twoSided two_pos hc),
      (measurePreserving_snd (μ := twoSided) (ν := gaussField hWin latH)).quasiMeasurePreserving.ae h2] with y h3 h4 using ⟨h3.1, h3.2.2.1, h4⟩
  filter_upwards [a1, a2] with x h3 h4 h5
  refine ⟨h5.1, ?_⟩
  by_cases h6 : dst Ψ c r (p, x.1) - l < 1
  · exact Or.inl h6
  refine Or.inr fun h7 => h5.2.resolve_left h6 ?_
  have h8 : (l : ℝ) ≤ dst Ψ c r (p, x.1) := by linarith [not_lt.1 h6]
  have h9 : dataC c r l (p, Ψ x.1) = dataB Φ c (r - p.1) l x.2 := h7
  have hg : (p, x.1) ∈ Good Ψ W c r l := ⟨hα, h3.1, h3.2, h8⟩
  unfold farC
  rw [ite_eq_left hg]
  refine DFunLike.ext _ _ fun φ => ?_
  have e1 := cut_vals (p := (p, Ψ x.1)) hα (R.series _ h3.1) h3.2 (NNReal.coe_le_coe.1 h8) φ
  have e2 := bead_vals (Ψ := Φ) (c := c) (a := r - p.1) (r := r) (l := l) (q := x.2) h4.1 h4.2.1 h4.2.2
    (by rw [← h9]; exact NNReal.coe_le_coe.1 h8) φ
  exact e1.trans ((congrArg _ h9).trans e2.symm)

/-- The probability of success. -/
theorem mix_suc (R : Reads Ψ W) {c r : ℝ} (hc : 0 < c) {p : Obs} (hp : p.1 < r) :
    mixField {G | (p, G) ∈ Suc Ψ c r} = ENNReal.ofReal (Real.exp (-(c * (r - p.1)))) := mix_down hc (sub_pos.2 hp) R

/-- **The comparison of the laws for fixed observations.** -/
theorem fixed_tv (R : Reads Ψ W) (γ : ℝ) {c r : ℝ} (hc : 0 < c) (l : ℝ≥0) {p : Obs} (hp : p.1 < r) (hα : coefSize p.2 ≠ ⊤)
    {ψ : Fld (farStrip l) → ℝ≥0∞} (mψ : Measurable ψ) (hψ : ∀ K, ψ K ≤ 1) :
    ∫⁻ G in {G | (p, G) ∈ Suc Ψ c r}, (if dst Ψ c r (p, G) - l < 1 then 1 else ψ (farC Ψ W c r l (p, G))) ∂mixField ≤
        mixField {G | (p, G) ∈ Suc Ψ c r} * ∫⁻ K, ψ (restrictField (farStrip l) K) ∂hitLaw γ c r +
          ∫⁻ G in {G | (p, G) ∈ Suc Ψ c r}, outErr 51 (coefSize p.2) (dst Ψ c r (p, G) - l) ∂mixField ∧
      mixField {G | (p, G) ∈ Suc Ψ c r} * ∫⁻ K, ψ (restrictField (farStrip l) K) ∂hitLaw γ c r ≤
        ∫⁻ G in {G | (p, G) ∈ Suc Ψ c r}, (if dst Ψ c r (p, G) - l < 1 then 0 else ψ (farC Ψ W c r l (p, G))) ∂mixField +
          ∫⁻ G in {G | (p, G) ∈ Suc Ψ c r}, outErr 51 (coefSize p.2) (dst Ψ c r (p, G) - l) ∂mixField := by
  obtain ⟨q, hq, q1, q2, q3⟩ := fixed R hc l hp hα
  set E : Set (Fld rightStrip) := {G | (p, G) ∈ Suc Ψ c r} with hE
  have hne : mixField E ≠ 0 := by rw [hE, mix_suc R hc hp]; simp [Real.exp_pos]
  have mp : Measurable fun G : Fld rightStrip => (p, G) := measurable_prodMk_left
  have md : Measurable fun G => dst Ψ c r (p, G) := (measurable_dst R c r).comp mp
  have mf : Measurable fun G => ψ (farC Ψ W c r l (p, G)) := mψ.comp ((measurable_farC R c r l).comp mp)
  have ms : MeasurableSet {G | dst Ψ c r (p, G) - l < 1} := measurableSet_lt (md.sub_const _) measurable_const
  have mo : Measurable fun G => outErr 51 (coefSize p.2) (dst Ψ c r (p, G) - l) := (measurable_outErr _ _).comp (md.sub_const _)
  have mb : Measurable fun y : TwoSided × HField => ψ (restrictField (farStrip l) (beadFld c r y)) :=
    mψ.comp ((Lib.N2_3R.measurable_restrictField (far_le l)).comp (measurable_beadFld c r))
  have key : ∀ f : Fld rightStrip → ℝ≥0∞, Measurable f → ∫⁻ G in E, f G ∂mixField = mixField E * ∫⁻ x, f x.1 ∂q := fun f hf => by
    rw [← lintegral_map hf measurable_fst, q1, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hne (measure_ne_top _ _), one_mul]
  have law : ∫⁻ K, ψ (restrictField (farStrip l) K) ∂hitLaw γ c r = ∫⁻ x, ψ (restrictField (farStrip l) (beadFld c r x.2)) ∂q := by
    have mr : Measurable fun K : Fld quantumStrip => ψ (restrictField (farStrip l) K) := mψ.comp (Lib.N2_3R.measurable_restrictField (far_le l))
    rw [hitLaw_eq γ hc, lintegral_map mr (measurable_beadFld c r), ← q2, lintegral_map mb measurable_snd]
  set N : Set (Fld rightStrip × (TwoSided × HField)) :=
    {x | dst Ψ c r (p, x.1) - l < 1 ∨ farC Ψ W c r l (p, x.1) ≠ restrictField (farStrip l) (beadFld c r x.2)} with hN
  have h0 : ∫⁻ x, N.indicator 1 x ∂q ≤ ∫⁻ x, outErr 51 (coefSize p.2) (dst Ψ c r (p, x.1) - l) ∂q := by
    have := q3 univ MeasurableSet.univ
    simp only [mem_univ, true_and, ofPred_true, Measure.restrict_univ] at this
    exact (lintegral_indicator_one_le _).trans this
  have mo' : Measurable fun x : Fld rightStrip × (TwoSided × HField) => ψ (restrictField (farStrip l) (beadFld c r x.2)) := mb.comp measurable_snd
  have mu' : Measurable fun x : Fld rightStrip × (TwoSided × HField) => (if dst Ψ c r (p, x.1) - l < 1 then 0 else ψ (farC Ψ W c r l (p, x.1))) :=
    (Measurable.ite ms measurable_const mf).comp measurable_fst
  rw [key _ (Measurable.ite ms measurable_const mf), key _ (Measurable.ite ms measurable_const mf), key _ mo, law, ← mul_add, ← mul_add]
  constructor
  · gcongr
    refine le_trans (lintegral_mono fun x => ?_) ((lintegral_add_left mo' (N.indicator 1)).le.trans (by gcongr))
    by_cases hx : x ∈ N
    · rw [indicator_of_mem hx]
      refine le_trans ?_ le_add_self
      split_ifs
      exacts [le_rfl, hψ _]
    · obtain ⟨h1, h2⟩ := not_or.1 hx
      rw [ite_eq_right h1, not_not.1 h2]; exact le_self_add
  · gcongr
    refine le_trans (lintegral_mono fun x => ?_) ((lintegral_add_left mu' (N.indicator 1)).le.trans (by gcongr))
    by_cases hx : x ∈ N
    · rw [indicator_of_mem hx]
      exact (hψ _).trans le_add_self
    · obtain ⟨h1, h2⟩ := not_or.1 hx
      rw [ite_eq_right h1, not_not.1 h2]; exact le_self_add

end MoT.S06P6
