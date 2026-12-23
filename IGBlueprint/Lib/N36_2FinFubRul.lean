import IGBlueprint.Lib.N36_2FinRadRd
import IGBlueprint.Lib.N36_2FinRadDet
import IGBlueprint.Lib.N36_2FinFieLaw
import IGBlueprint.Lib.N36_2FinOrd
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N20_2ColD
import IGBlueprint.Lib.N14_1RecordRead

/-!
# Node 36.2, step `FubStep`: measurability of the order rule and of single visits

`RF K (y, g)`: the branch to `y` in the field `g` as one measurable function of the pair, `rf_eq`. `cts_ae`: for a fixed target it is
continuous for almost every field. `meas_rule`: the order rule is a measurable condition on the two points and the field, where the branch
is continuous. `meas_once`: a single visit is a measurable condition on the curve and the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Fub

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin.Rad (cw rcw tc Tp Rd rot tc_eq circ_eq target_field meas_Tp meas_rd ae_rd half_pt ordered_rcw cc)
open IGBlueprint.Lib.N34_5FinDsk (fx fx_mem fx_eq measurable_fx Tt meas_Tt meas_neg Psi mob bom norm_mob bom_mob mob_bom)
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N21_1Pair (decodeAngle decodeAngle_enc decodeRadial encodeRadial)

variable {K : ℝ}

/-! ### The branch as a function of the target and the field -/

/-- The branch to `p.1` in the field `p.2`. -/
def RF (K : ℝ) (p : ℂ × HField) : Radial := Tp K ((0, (fx p.1).arg), Tt (dual K) ((p.1, 0), -p.2))

theorem meas_RF (hK : 0 < K) : Measurable (RF K) := by
  have h1 : Measurable fun p : ℂ × HField => (((0 : ℝ), (fx p.1).arg) : ℝ × ℝ) :=
    measurable_const.prodMk (Complex.measurable_arg.comp (measurable_fx.comp measurable_fst))
  have h2 : Measurable fun p : ℂ × HField => (((p.1, 0), -p.2) : (ℂ × ℝ) × HField) :=
    (measurable_fst.prodMk measurable_const).prodMk (meas_neg.comp measurable_snd)
  exact (meas_Tp hK).comp (h1.prodMk ((meas_Tt (dual K)).comp h2))

theorem rf_eq (hK : 0 < K) {y : ℂ} (hy : y ∈ H) (g : HField) : radialTarget K .bare y g = RF K (y, g) := by
  unfold radialTarget RF Tp
  rw [fx_eq hy, tc_eq hy, circ_eq, target_field (θ := 0) hK rfl hy]
  show _ = IGBlueprint.jointDisk K 0 (_, rot 0 _ (Psi (dual K) (fx y) 0 (-g)))
  rw [fx_eq hy]

/-- **For a fixed target the branch is continuous**, for almost every field. -/
theorem cts_ae (hK : 4 < K) {y : ℂ} (hy : y ∈ H) : ∀ᵐ g ∂J K, RF K (y, g) ∈ Cset := by
  have hK0 : 0 < K := by linarith
  have hk : 0 < dual K := div_pos (by norm_num) hK0
  have hα : y.arg ∈ Ioo 0 π := N9_5Fin.arg_pos hy
  have hd : dual (dual K) = K := N18_1Fin.dual_dual hK0
  -- the law of the field in the disk
  have h1 : ((plainHeights K).law).map (Psi (dual K) y 0) = (diskK K 0 (cc K) (rcw 0 y.arg K)).map Prod.snd := by
    have e := N34_5FinDsk.psi_law (θ := 0) hk hy
    have ho : ordinaryInversion (dual K) = ⟨K, K - 6, 0⟩ := by unfold ordinaryInversion; rw [hd]
    rw [ho, hd] at e
    rw [e, ((RepDisk.diskKernels_diskK (b := 0) (C := cc K) hK0).2 _ (ordered_rcw hα)).1.2]
    unfold cc rcw; rw [ho]
  have hm : MeasurableSet {f : DiskField | Tp K ((0, y.arg), f) ∈ Cset} :=
    ((meas_Tp hK0).comp measurable_prodMk_left) measurableSet_Cset
  have h2 : ∀ᵐ f ∂(diskK K 0 (cc K) (rcw 0 y.arg K)).map Prod.snd, Tp K ((0, y.arg), f) ∈ Cset :=
    (ae_map_iff measurable_snd.aemeasurable hm).2 ((ae_rd hK hα).mono fun x hx => hx.1)
  rw [← h1] at h2
  have hP : Measurable (Psi (dual K) y 0) := by
    have := (meas_Tt (dual K)).comp (measurable_prodMk_left (x := ((y, 0) : ℂ × ℝ)))
    have e : (Tt (dual K) ∘ fun f : HField => (((y, 0) : ℂ × ℝ), f)) = Psi (dual K) y 0 := funext fun f => by
      show Psi (dual K) (fx y) 0 f = _
      rw [fx_eq hy]
    rwa [e] at this
  have h3 := ae_of_ae_map hP.aemeasurable h2
  rw [← Fie.law_neg K]
  refine (ae_map_iff meas_neg.aemeasurable (((meas_RF hK0).comp measurable_prodMk_left) measurableSet_Cset)).2 ?_
  filter_upwards [h3] with f hf
  show Tp K ((0, (fx y).arg), Psi (dual K) (fx y) 0 (- -f)) ∈ Cset
  rw [fx_eq hy, neg_neg]; exact hf

/-! ### The time at which a point leaves the domain -/

theorem meas_surv : MeasurableSet {x : (Radial × ℂ) × ℝ≥0 | x.1.1 ∈ Cset ∧ x.1.2 ∈ radialDomain x.1.1.W x.2} := by
  have h1 : Measurable fun x : (Radial × ℂ) × ℝ≥0 => (((encodeRadial x.1.1).1, x.2, x.1.2) : N21_1Pair.DiskFlowInput) :=
    (N21_1Pair.measurable_encodeRadial.fst.comp measurable_fst.fst).prodMk (measurable_snd.prodMk measurable_fst.snd)
  have h2 : MeasurableSet {x : (Radial × ℂ) × ℝ≥0 | x.1.1 ∈ Cset} := measurable_fst.fst measurableSet_Cset
  convert h2.inter (h1 N21_1Pair.measurableSet_diskSurvives) using 1
  ext x
  refine and_congr_right fun hx => ?_
  show _ ↔ x.1.2 ∈ radialDomain (decodeAngle (InteractingSLE.Sec2.Assembly.enc x.1.1.W)) x.2
  rw [decodeAngle_enc hx.1]

/-- The point leaves the domain at some time. -/
def Lv : Set (Radial × ℂ) := {p | p.1 ∈ Cset ∧ ∃ t, p.2 ∉ p.1.dom t}

theorem meas_gone (t : ℝ≥0) : MeasurableSet {p : Radial × ℂ | p.1 ∈ Cset ∧ p.2 ∉ p.1.dom t} := by
  have h1 : Measurable fun p : Radial × ℂ => (p, t) := measurable_id.prodMk measurable_const
  have h2 : MeasurableSet {p : Radial × ℂ | p.1 ∈ Cset} := measurable_fst measurableSet_Cset
  convert h2.diff (h1 meas_surv) using 1
  ext p
  exact ⟨fun h => ⟨h.1, fun h' => h.2 h'.2⟩, fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩⟩

theorem gone_mono {r : Radial} {ζ : ℂ} {s t : ℝ≥0} (h : s ≤ t) (hs : ζ ∉ r.dom s) : ζ ∉ r.dom t :=
  fun ht => hs (N20_2.radialDomain_anti h ht)

theorem meas_Lv : MeasurableSet Lv := by
  have : Lv = ⋃ n : ℕ, {p : Radial × ℂ | p.1 ∈ Cset ∧ p.2 ∉ p.1.dom n} := by
    ext p
    simp only [mem_iUnion, Lv, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, h1, gone_mono hn ht⟩
    · rintro ⟨n, h1, h2⟩; exact ⟨h1, n, h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun n => meas_gone n

/-- The time at which the point leaves, zero if there is none. -/
def lt (p : Radial × ℂ) : ℝ≥0 := if p ∈ Lv then swl p.1 p.2 else 0

theorem meas_lt : Measurable lt := by
  refine measurable_of_Iio fun a => ?_
  have e : lt ⁻¹' Iio a = (Lv ∩ ⋃ q : ℚ, {p : Radial × ℂ | (q : ℝ).toNNReal < a ∧ (p.1 ∈ Cset ∧ p.2 ∉ p.1.dom (q : ℝ).toNNReal)}) ∪
      (Lvᶜ ∩ {_p : Radial × ℂ | 0 < a}) := by
    ext p
    by_cases hp : p ∈ Lv
    · simp only [mem_preimage, mem_Iio, lt, hp, ite_true, mem_union, mem_inter_iff, mem_iUnion, mem_ofPred_eq, true_and, mem_compl_iff,
        not_true_eq_false, false_and, or_false]
      constructor
      · intro h
        obtain ⟨s, hs, hsa⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hp.2).1 h
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hsa)
        have hs0 : s ≤ (q : ℝ).toNNReal := (Real.le_toNNReal_iff_coe_le (s.2.trans h1.le)).2 h1.le
        exact ⟨q, (Real.toNNReal_lt_iff_lt_coe (s.2.trans h1.le)).2 h2, hp.1, gone_mono hs0 hs⟩
      · rintro ⟨q, h1, -, h2⟩
        exact (csInf_le (OrderBot.bddBelow _) h2).trans_lt h1
    · simp only [mem_preimage, mem_Iio, lt, hp, ite_false, mem_union, mem_inter_iff, false_and, mem_compl_iff, not_false_eq_true, true_and,
        false_or, mem_ofPred_eq]
  rw [e]
  refine (meas_Lv.inter (MeasurableSet.iUnion fun q => ?_)).union (meas_Lv.compl.inter (MeasurableSet.const _))
  exact (MeasurableSet.const _).inter (meas_gone _)

/-! ### The rule -/

/-- The rule read from the branch. -/
theorem rule_iff (hK : 0 < K) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) {g : HField} (hc : RF K (v, g) ∈ Cset) : Rule K v w g ↔
    (RF K (v, g), mob v w) ∈ Lv ∧ (decodeRadial (encodeRadial (RF K (v, g)))).V 1 (lt (RF K (v, g), mob v w)) -
      (decodeRadial (encodeRadial (RF K (v, g)))).W (lt (RF K (v, g), mob v w)) ∈ Ioo 0 (2*π) := by
  have hz : mob v w ∈ D := mem_ball_zero_iff.2 (norm_mob hv hw)
  rw [N21_1Pair.decodeRadial_encode hc]
  unfold Rule
  rw [rf_eq hK hv]
  constructor
  · rintro ⟨ζ, hζ, h1, h2, h3⟩
    rw [half_pt v hζ] at h1
    have h4 : ζ = mob v w := by
      rw [← OnePoint.coe_injective h1, mob_bom hv (mem_ball_zero_iff.1 hζ)]
    subst h4
    have h5 : (RF K (v, g), mob v w) ∈ Lv := ⟨hc, h2⟩
    refine ⟨h5, ?_⟩
    unfold lt; rw [ite_eq_left h5]; exact h3
  · rintro ⟨h1, h2⟩
    unfold lt at h2; rw [ite_eq_left h1] at h2
    exact ⟨mob v w, hz, by rw [half_pt v hz, bom_mob hv hw], h1.2, h2⟩

/-- **The order rule is measurable.** -/
theorem meas_rule (hK : 0 < K) : MeasurableSet {p : (ℂ × ℂ) × HField | (p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ RF K (p.1.1, p.2) ∈ Cset) ∧
    Rule K p.1.1 p.1.2 p.2} := by
  have m1 : Measurable fun p : (ℂ × ℂ) × HField => RF K (p.1.1, p.2) := (meas_RF hK).comp (measurable_fst.fst.prodMk measurable_snd)
  have m2 : Measurable fun p : (ℂ × ℂ) × HField => mob p.1.1 p.1.2 := by
    have a : Measurable fun p : (ℂ × ℂ) × HField => p.1.1 := measurable_fst.fst
    have b : Measurable fun p : (ℂ × ℂ) × HField => p.1.2 := measurable_fst.snd
    exact (b.sub a).div (b.sub (Complex.continuous_conj.measurable.comp a))
  have m3 : Measurable fun p : (ℂ × ℂ) × HField => (RF K (p.1.1, p.2), mob p.1.1 p.1.2) := m1.prodMk m2
  have m4 : Measurable fun p : (ℂ × ℂ) × HField => (encodeRadial (RF K (p.1.1, p.2)), lt (RF K (p.1.1, p.2), mob p.1.1 p.1.2)) :=
    (N21_1Pair.measurable_encodeRadial.comp m1).prodMk (meas_lt.comp m3)
  have a1 : MeasurableSet {p : (ℂ × ℂ) × HField | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ RF K (p.1.1, p.2) ∈ Cset} :=
    (measurable_fst.fst measH).inter ((measurable_fst.snd measH).inter (m1 measurableSet_Cset))
  have a2 := (m3 meas_Lv).inter (((N21_1Pair.measurable_decodeRadial_V 1).comp m4).sub
    (N21_1Pair.measurable_decodeRadial_W.comp m4) (measurableSet_Ioo (a := (0:ℝ)) (b := 2*π)))
  convert a1.inter a2 using 1
  ext p
  exact and_congr_right fun h => rule_iff hK h.1 h.2.1 h.2.2

/-! ### Single visits -/

section Visits
open CurveBorel
attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

/-- The path is at the point in the interval of time. -/
theorem meas_at (a b : ℝ) : MeasurableSet {z : Curve × Sph | ∃ t : unitInterval, a ≤ t ∧ (t : ℝ) ≤ b ∧ z.1.rep t = z.2} := by
  let C := {q : (RawCurve × Sph) × unitInterval | a ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ b ∧ q.1.1 q.2 = q.1.2}
  have hC : IsClosed C := by
    refine (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter ?_)
    exact isClosed_eq (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst)
  have hK : IsClosed {z : RawCurve × Sph | ∃ t : unitInterval, a ≤ t ∧ (t : ℝ) ≤ b ∧ z.1 t = z.2} := by
    convert isClosedMap_fst_of_compactSpace C hC using 1
    ext z
    simp only [C, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  have hrep : Measurable (fun z : Curve × Sph => (z.1.rep, z.2)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd
  exact hrep hK.measurableSet

end Visits

theorem once_iff {A : Curve} {v : ℂ} : Once A v ↔ (∃ t : unitInterval, (0:ℝ) ≤ t ∧ (t : ℝ) ≤ 1 ∧ A.rep t = pt v) ∧
    ∀ q : ℚ × ℚ, q.1 < q.2 → ¬ ((∃ t : unitInterval, (0:ℝ) ≤ t ∧ (t : ℝ) ≤ q.1 ∧ A.rep t = pt v) ∧
      ∃ t : unitInterval, (q.2 : ℝ) ≤ t ∧ (t : ℝ) ≤ 1 ∧ A.rep t = pt v) := by
  have e : ∀ t : unitInterval, (t : ℝ) ∈ A.times (pt v) ↔ A.rep t = pt v := fun t => by
    show (t : ℝ) ∈ unitInterval ∧ A.run t = pt v ↔ _
    rw [N1_2.run_eq_rep]; exact ⟨fun h => h.2, fun h => ⟨t.2, h⟩⟩
  constructor
  · rintro ⟨t, ht, hu⟩
    refine ⟨⟨⟨t, ht.1⟩, ht.1.1, ht.1.2, (e ⟨t, ht.1⟩).1 ht⟩, ?_⟩
    rintro ⟨a, b⟩ hab ⟨⟨s, -, h1, h2⟩, r, h3, -, h4⟩
    have h5 : (s : ℝ) = r := (hu s ((e s).2 h2)).trans (hu r ((e r).2 h4)).symm
    have h6 : (a : ℝ) < b := by exact_mod_cast hab
    dsimp only at h1 h3
    linarith
  · rintro ⟨⟨t, -, -, ht⟩, hu⟩
    have key : ∀ s r : unitInterval, A.rep s = pt v → A.rep r = pt v → ¬ (s : ℝ) < r := fun s r h1 h2 h3 => by
      obtain ⟨a, a1, a2⟩ := exists_rat_btwn h3
      obtain ⟨b, b1, b2⟩ := exists_rat_btwn a2
      exact hu (a, b) (by exact_mod_cast b1) ⟨⟨s, s.2.1, a1.le, h1⟩, r, b2.le, r.2.2, h2⟩
    refine ⟨t, (e t).2 ht, fun s hs => ?_⟩
    have h1 : A.rep ⟨s, hs.1⟩ = pt v := (e ⟨s, hs.1⟩).1 hs
    exact le_antisymm (not_lt.1 (key _ _ ht h1)) (not_lt.1 (key _ _ h1 ht))

/-- **A single visit is a measurable condition.** -/
theorem meas_once : MeasurableSet {p : Curve × ℂ | Once p.1 p.2} := by
  have hm : Measurable fun p : Curve × ℂ => (p.1, pt p.2) := measurable_fst.prodMk (PathMeasurable.measurable_pt.comp measurable_snd)
  have : {p : Curve × ℂ | Once p.1 p.2} = (fun p : Curve × ℂ => (p.1, pt p.2)) ⁻¹'
      ({z : Curve × Sph | ∃ t : unitInterval, (0:ℝ) ≤ t ∧ (t : ℝ) ≤ 1 ∧ z.1.rep t = z.2} ∩ ⋂ q : ℚ × ℚ, {z | q.1 < q.2 →
        ¬ ((∃ t : unitInterval, (0:ℝ) ≤ t ∧ (t : ℝ) ≤ q.1 ∧ z.1.rep t = z.2) ∧
          ∃ t : unitInterval, (q.2 : ℝ) ≤ t ∧ (t : ℝ) ≤ 1 ∧ z.1.rep t = z.2)}) := by
    ext p
    rw [mem_ofPred_eq, once_iff]
    simp only [mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [this]
  refine hm ((meas_at 0 1).inter (MeasurableSet.iInter fun q => ?_))
  by_cases hq : q.1 < q.2
  · simp only [hq, true_imp_iff]
    exact ((meas_at 0 q.1).inter (meas_at q.2 1)).compl
  · simp only [hq, false_imp_iff]
    exact MeasurableSet.univ

end IGBlueprint.Lib.N36_2Fin.Fub
