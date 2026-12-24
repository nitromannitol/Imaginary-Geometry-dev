import IGBlueprint.Lib.N72_2FinFoH
import IGBlueprint.Lib.N24_1FinRec

/-!
# Node 72.2, FollowStep: the record stops of the clock of a wide opening

As in `N24_1FinRec`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open ProbabilityTheory
open scoped Classical
open IGBlueprint.Lib.N20_1T (measurable_W)
open IGBlueprint.Lib.N42_1Fin (mem_readSigma readSigma_le measurable_readSigma_of)

attribute [local irreducible] uF dF Esc

theorem Esc_stp' {o : Wop} {r : Radial} (h : Reg o r) {t t' : ℝ≥0} (ht : t ≤ t') :
    stp t' r.W ∈ Esc o t ↔ r.W ∈ Esc o t := by
  rw [Esc]
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  refine exists_congr fun n => forall_congr' fun q => ?_
  refine imp_congr_right fun hq => ?_
  rw [h.tipM_stp (hq.trans ht), h.tipM_eq']

theorem uF_stp' {o : Wop} (hR : Geo o) {t t' : ℝ≥0} (ht : t ≤ t') {W : Angle}
    (hW : Continuous W) : uF o t (stp t' W) = uF o t W := by
  rw [← uF_stp hR (continuous_stp t' hW), stp_stp ht, uF_stp hR hW]

theorem dF_stp' {o : Wop} (hR : Geo o) {t t' : ℝ≥0} (ht : t ≤ t') {W : Angle}
    (hW : Continuous W) : dF o t (stp t' W) = dF o t W := by
  rw [← dF_stp hR (continuous_stp t' hW), stp_stp ht, dF_stp hR hW]

theorem measurableSet_Esc_joint (o : Wop) : MeasurableSet {p : ℝ≥0 × Angle | p.2 ∈ Esc o p.1} := by
  have e : {p : ℝ≥0 × Angle | p.2 ∈ Esc o p.1} = ⋃ n : ℕ, ⋂ q : ℚ≥0, {p : ℝ≥0 × Angle |
      (q : ℝ≥0) ≤ p.1 → 1 / ((n : ℝ) + 1) ≤ infDist (o.inv (IGBlueprint.Lib.N20_1T.tipM (q : ℝ≥0) p.2)) o.Vᶜ} := by
    ext p
    simp only [Esc, mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  have e2 : {p : ℝ≥0 × Angle | (q : ℝ≥0) ≤ p.1 →
      1 / ((n : ℝ) + 1) ≤ infDist (o.inv (IGBlueprint.Lib.N20_1T.tipM (q : ℝ≥0) p.2)) o.Vᶜ} =
      {p | (q : ℝ≥0) ≤ p.1}ᶜ ∪
        {p | 1 / ((n : ℝ) + 1) ≤ infDist (o.inv (IGBlueprint.Lib.N20_1T.tipM (q : ℝ≥0) p.2)) o.Vᶜ} := by
    ext p; exact imp_iff_not_or
  rw [e2]
  exact (measurableSet_le measurable_const measurable_fst).compl.union
    (measurableSet_le measurable_const ((continuous_infDist_pt _).measurable.comp (measurable_inv.comp
      ((IGBlueprint.Lib.N20_1T.measurable_tipM _).comp measurable_snd))))

/-- A good path: regular and solving the radial equation of the word. -/
structure Gd (q μ : ℝ) (o : Wop) (r : Radial) : Prop where
  reg : Reg o r
  sol : ∃ B, r.solves q μ o.a B

/-- A measurable conull set of good paths. -/
structure GSet (q μ : ℝ) (o : Wop) (J : Measure DiskPair) where
  G : Set Radial
  meas : MeasurableSet G
  ae : ∀ᵐ x ∂J, x.1 ∈ G
  good : ∀ r ∈ G, Gd q μ o r

theorem exists_gset {q μ : ℝ} {o : Wop} {J : Measure DiskPair}
    (h : ∀ᵐ r ∂J.map Prod.fst, Gd q μ o r) : Nonempty (GSet q μ o J) := by
  set N := toMeasurable (J.map Prod.fst) {r | ¬ Gd q μ o r} with hN
  have h0 : (J.map Prod.fst) N = 0 := by rw [hN, measure_toMeasurable]; exact h
  refine ⟨⟨Nᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun r hr => ?_⟩⟩
  · have h1 : ∀ᵐ r ∂J.map Prod.fst, r ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 h0
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  · by_contra hc
    exact hr (subset_toMeasurable _ _ hc)

section
variable {q μ : ℝ} {o : Wop} {J : Measure DiskPair}

/-- The radial time at capacity `v`, stopped at the exit. -/
def tt (A : GSet q μ o J) (v : ℝ≥0) (r : Radial) : ℝ≥0 := if r ∈ A.G then τo o r v else 0

/-- The frozen chordal driver. -/
def Wc (A : GSet q μ o J) (v : ℝ≥0) (r : Radial) : ℝ := if r ∈ A.G then Do o r v else 0

/-- The exit clock. -/
def ec (A : GSet q μ o J) (r : Radial) : ℝ≥0∞ := if r ∈ A.G then ENNReal.ofReal (eo o r) else 1

/-- The continuous radial driver. -/
def Wg (A : GSet q μ o J) (r : Radial) : Angle := if r ∈ A.G then r.W else 0

/-- The paths alive at `t` and with clock at least `v`, or not alive. -/
def Lv (o : Wop) (v t : ℝ≥0) : Set Angle :=
  {g | ((v : ℝ) ≤ uF o t g ∧ g ∈ Esc o t) ∨ g ∉ Esc o t}

theorem measurable_uF (hR : Geo o) (t : ℝ≥0) : Measurable (uF o t) :=
  (measurable_uF_uncurry hR).comp (measurable_const.prodMk measurable_id)

theorem measurableSet_Lv (hR : Geo o) (v t : ℝ≥0) : MeasurableSet (Lv o v t) :=
  ((measurableSet_le measurable_const (measurable_uF hR t)).inter (measurableSet_Esc t)).union
    (measurableSet_Esc t).compl

variable (A : GSet q μ o J) (g : Geo o)
include g

theorem tt_le_iff {v t : ℝ≥0} {r : Radial} (hr : r ∈ A.G) : tt A v r ≤ t ↔ r.W ∈ Lv o v t := by
  rw [tt, if_pos hr, (A.good r hr).reg.τo_le_iff g]; rfl

theorem Lv_stp {v t t' : ℝ≥0} (ht : t ≤ t') {r : Radial} (hr : r ∈ A.G) :
    stp t' r.W ∈ Lv o v t ↔ r.W ∈ Lv o v t := by
  have h := (A.good r hr).reg
  show ((v : ℝ) ≤ uF o t (stp t' r.W) ∧ stp t' r.W ∈ Esc o t) ∨ stp t' r.W ∉ Esc o t ↔ _
  rw [uF_stp' g ht h.cont, Esc_stp' h ht]; rfl

theorem measurable_tt (v : ℝ≥0) : Measurable (tt A v) := by
  refine measurable_of_Iic fun t => ?_
  have e : tt A v ⁻¹' Iic t = (A.G ∩ (fun r : Radial => r.W) ⁻¹' Lv o v t) ∪ A.Gᶜ := by
    ext r
    by_cases hr : r ∈ A.G
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hr, true_and, mem_compl_iff,
        not_true_eq_false, or_false]
      exact tt_le_iff A g hr
    · simp [mem_preimage, tt, hr]
  rw [e]
  exact (A.meas.inter (measurable_W (measurableSet_Lv g v t))).union A.meas.compl

theorem tt_mono (r : Radial) : Monotone fun v => tt A v r := by
  intro u v huv
  show tt A u r ≤ tt A v r
  unfold tt
  split_ifs with hr
  · exact (A.good r hr).reg.τo_mono g huv
  · exact le_rfl

theorem ae_fst : ∀ᵐ r ∂J.map Prod.fst, r ∈ A.G :=
  (ae_map_iff measurable_fst.aemeasurable A.meas).2 A.ae

/-- **The stops are record stops.** -/
theorem recordStop_tt (v : ℝ≥0) : RecordStop (J.map Prod.fst) Radial.past (tt A v) := by
  refine ⟨(measurable_tt A g v).aemeasurable, fun t => ?_⟩
  refine ⟨(fun r : Radial => r.past t) ⁻¹' (Prod.fst ⁻¹' Lv o v t),
    ⟨_, measurable_fst (measurableSet_Lv g v t), rfl⟩, ?_⟩
  filter_upwards [ae_fst A g] with r hr
  show tt A v r ≤ t ↔ stp t r.W ∈ Lv o v t
  rw [Lv_stp A g le_rfl hr, tt_le_iff A g hr]

omit g in
theorem measurable_Wg : Measurable (Wg A) := Measurable.ite A.meas measurable_W measurable_const

omit g in
theorem continuous_Wg (r : Radial) : Continuous (Wg A r) := by
  unfold Wg
  split_ifs with hr
  · exact (A.good r hr).reg.cont
  · exact continuous_const

/-- The recorded path of the driver. -/
def Pv (_ : Geo o) (v : ℝ≥0) (r : Radial) : Angle := stp (tt A v r) (Wg A r)

theorem measurable_Pv (v : ℝ≥0) : Measurable (Pv A g v) := by
  refine measurable_pi_iff.2 fun s => ?_
  have h1 : Measurable fun p : ℝ≥0 × Radial => Wg A p.2 p.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t r => Wg A r t)
      (fun r => continuous_Wg A r) (fun t => (measurable_pi_apply t).comp (measurable_Wg A))
  exact h1.comp (((measurable_tt A g v).min measurable_const).prodMk measurable_id)

/-- The σ-algebra of the record at the capacity time `v`. -/
def MM (_ : Geo o) (v : ℝ≥0) : MeasurableSpace DiskPair :=
  readSigma J (fun x : DiskPair => x.1.record o.a (tt A v x.1))

theorem MM_le (v : ℝ≥0) : MM A g v ≤ (inferInstance : MeasurableSpace DiskPair) := readSigma_le _

theorem meas_Pv (v : ℝ≥0) : Measurable[MM A g v] fun x : DiskPair => Pv A g v x.1 := by
  refine measurable_readSigma_of (f := fun p => p.2.1.1) measurable_snd.fst.fst
    ((measurable_Pv A g v).comp measurable_fst) ?_
  filter_upwards [A.ae] with x hx
  show stp _ (Wg A x.1) = stp _ x.1.W
  rw [Wg, if_pos hx]

theorem meas_tt {u v : ℝ≥0} (huv : u ≤ v) : Measurable[MM A g v] fun x : DiskPair => tt A u x.1 := by
  have gen : ∀ {m : MeasurableSpace DiskPair} {f : DiskPair → ℝ≥0},
      (∀ t, MeasurableSet[m] (f ⁻¹' Iic t)) → Measurable[m] f := fun h => measurable_of_Iic h
  refine gen fun t => ?_
  refine mem_readSigma.2 ⟨((measurable_tt A g u).comp measurable_fst) measurableSet_Iic, ?_⟩
  refine ⟨_, ⟨{p | p.1 ≤ t} ∪ {p | p.2.1.1 ∈ Lv o u t},
    (measurableSet_le measurable_fst measurable_const).union
      (measurable_snd.fst.fst (measurableSet_Lv g u t)), rfl⟩, ?_⟩
  filter_upwards [A.ae] with x hx
  show tt A u x.1 ≤ t ↔ tt A v x.1 ≤ t ∨ stp (tt A v x.1) x.1.W ∈ Lv o u t
  by_cases h : tt A v x.1 ≤ t
  · exact ⟨fun _ => Or.inl h, fun _ => (tt_mono A g x.1 huv).trans h⟩
  · rw [Lv_stp A g (not_le.1 h).le hx, tt_le_iff A g hx]
    exact ⟨Or.inr, fun h' => h'.resolve_left h⟩

theorem Wc_eq (u : ℝ≥0) {r : Radial} (hr : r ∈ A.G) : Wc A u r = dF o (tt A u r) r.W := by
  obtain ⟨B, hB⟩ := (A.good r hr).sol
  rw [Wc, tt, if_pos hr, if_pos hr, (A.good r hr).reg.Do_τo g hB]

theorem lt_ec (u : ℝ≥0) {r : Radial} (hr : r ∈ A.G) :
    (u : ℝ≥0∞) < ec A r ↔ r.W ∈ Esc o (tt A u r) := by
  have h := (A.good r hr).reg
  rw [ec, tt, if_pos hr, if_pos hr, h.mem_Esc g, h.τo_lt_iff g, ENNReal.lt_ofReal_iff_toReal_lt
    ENNReal.coe_ne_top, ENNReal.coe_toReal]

omit g in
theorem lt_ec' (u : ℝ≥0) {r : Radial} (hr : r ∈ A.G) : (u : ℝ≥0∞) < ec A r ↔ (u : ℝ) < eo o r := by
  rw [ec, if_pos hr, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal]

theorem measurable_Wc (u : ℝ≥0) : Measurable (Wc A u) := by
  have e : Wc A u = fun r => if r ∈ A.G then dF o (tt A u r) r.W else 0 := by
    funext r
    split_ifs with hr
    · exact Wc_eq A g u hr
    · rw [Wc, if_neg hr]
  rw [e]
  exact Measurable.ite A.meas ((measurable_dF_uncurry g).comp
    ((measurable_tt A g u).prodMk measurable_W)) measurable_const

theorem measurableSet_lt_ec (u : ℝ≥0) : MeasurableSet {r | (u : ℝ≥0∞) < ec A r} := by
  have e : {r | (u : ℝ≥0∞) < ec A r} = (A.G ∩ {r | r.W ∈ Esc o (tt A u r)}) ∪
      (A.Gᶜ ∩ {_r | (u : ℝ≥0∞) < 1}) := by
    ext r
    by_cases hr : r ∈ A.G
    · simp only [mem_ofPred_eq, mem_union, mem_inter_iff, hr, true_and, mem_compl_iff,
        not_true_eq_false, false_and, or_false]
      exact lt_ec A g u hr
    · simp [ec, hr]
  rw [e]
  exact (A.meas.inter ((measurable_tt A g u).prodMk measurable_W (measurableSet_Esc_joint o))).union
    (A.meas.compl.inter (MeasurableSet.const _))

/-- A measurable map almost surely equal to a known map is known. -/
theorem measurable_MM_of_ae {Y : Type*} [MeasurableSpace Y] {v : ℝ≥0} {f k : DiskPair → Y}
    (hf : Measurable f) (hk : Measurable[MM A g v] k) (h : ∀ᵐ x ∂J, f x = k x) :
    Measurable[MM A g v] f := by
  intro B hB
  obtain ⟨-, C, hC, hkC⟩ := mem_readSigma.1 (hk hB)
  refine mem_readSigma.2 ⟨hf hB, C, hC, ?_⟩
  filter_upwards [h, hkC] with x h1 h2
  rw [← h2, mem_preimage, mem_preimage, h1]

theorem meas_Wc {u v : ℝ≥0} (huv : u ≤ v) : Measurable[MM A g v] fun x : DiskPair => Wc A u x.1 := by
  refine measurable_MM_of_ae A g ((measurable_Wc A g u).comp measurable_fst)
    ((measurable_dF_uncurry g).comp ((meas_tt A g huv).prodMk (meas_Pv A g v))) ?_
  filter_upwards [A.ae] with x hx
  show Wc A u x.1 = dF o (tt A u x.1) (stp (tt A v x.1) (Wg A x.1))
  rw [dF_stp' g (tt_mono A g x.1 huv) (continuous_Wg A x.1), Wc_eq A g u hx, Wg, if_pos hx]

theorem meas_lt_ec {u v : ℝ≥0} (huv : u ≤ v) :
    MeasurableSet[MM A g v] {x : DiskPair | (u : ℝ≥0∞) < ec A x.1} := by
  have h1 : MeasurableSet[MM A g v] {x : DiskPair | Pv A g v x.1 ∈ Esc o (tt A u x.1)} :=
    ((meas_tt A g huv).prodMk (meas_Pv A g v)) (measurableSet_Esc_joint o)
  obtain ⟨-, C, hC, hkC⟩ := mem_readSigma.1 h1
  refine mem_readSigma.2 ⟨measurable_fst (measurableSet_lt_ec A g u), C, hC, ?_⟩
  filter_upwards [A.ae, hkC] with x hx h2
  rw [← h2]
  show (u : ℝ≥0∞) < ec A x.1 ↔ stp (tt A v x.1) (Wg A x.1) ∈ Esc o (tt A u x.1)
  rw [Wg, if_pos hx, Esc_stp' (A.good _ hx).reg (tt_mono A g x.1 huv), lt_ec A g u hx]

end

end IGBlueprint.Lib.N72_2Fin.Fo
