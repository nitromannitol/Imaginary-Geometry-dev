import IGBlueprint.Lib.N11_4RfcReb
import IGBlueprint.Lib.N11_4RfcExc
import IGBlueprint.Lib.N11_4RfcLft
import InteractingSLE.Spec.Exist.Param12LimitGiry

/-! # Node 11.4, `FacFull`: the law of the field given the record as a Borel condition

`Ok k P e c T K`: the record `e` is the path of the stage of the nice code `c` up to the time `T`, it misses the excluded gates, and `K` has the
characteristic function of the conditional law at countably many tests. It gives the clause `Law` (`Ok.law`), it follows from it on every nice
code of the record (`ok_of_law`), and for a Borel family it is a Borel condition (`meas_ok`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kme IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1Rep (Mean off Qe Tix tst law_all isOpen_offc)
open IGBlueprint.Lib.N11_1Wid (tallC)
open IGBlueprint.Lib.Wid (Tall Hh)

variable [Tall] {n N : ℕ} {k δ B : ℝ}

/-- The record in the half-plane. -/
def rec' (P : Wid.Partition n) (e : Curve) : Curve := N8_1Fin.imgB (N8_1Fin.bk P.core, e)

theorem rec_eq {P : Wid.Partition n} (hP : P.valid N B δ) {e : Curve} (he : e.trace ⊆ closure half) : rec' P e = e.map P.core := by
  unfold rec' N8_1Fin.imgB
  rw [ite_eq_left he]
  exact N17_2Chart.map_congr he (N8_1Fin.fill_bk (Wid.N11_1Rep.core_cont hP))

/-- The characteristic function of a law of the field at a test. -/
def chf (K : ProbabilityMeasure HField) (φ : HTest) : ℂ := ∫ h : HField, Complex.exp (Complex.I * ((h φ : ℝ) : ℂ)) ∂(K : Measure HField)

/-- The Borel form of the clause on the law of the field given the record. -/
structure Ok (k : ℝ) (P : Wid.Partition n) (e : Curve) (c : Cod) (T : ℝ≥0∞) (K : ProbabilityMeasure HField) : Prop where
  nice : Nice P.d.w c
  le : T ≤ (dcd c).life
  half : e.trace ⊆ closure half
  eq : rec' P e = cutC (c, T)
  off : Disjoint (rec' P e).trace P.excluded
  chr : ∀ i : Tix, Disjoint (rec' P e).trace (pt '' tsupport (tst i)) → chf K (tst i) = charGaussian (mint k (tst i) (P.d.w, c, T)) (covC (tst i) (c, T))

omit [Tall] in
theorem miss_off {φ : HTest} {c : Curve} : Disjoint c.trace (pt '' tsupport φ) ↔ tsupport φ ⊆ off c := by
  refine ⟨fun h z hz => ⟨φ.tsupport_subset hz, fun h1 => disjoint_left.1 h h1 ⟨z, hz, rfl⟩⟩, fun h => disjoint_right.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ h1
  exact (h hz).2 h1

/-- **The Borel condition gives the clause.** -/
theorem Ok.law (hk : ordinary k) {P : Wid.Partition n} (hP : P.valid N B δ) {e : Curve} {c : Cod} {T : ℝ≥0∞} {K : ProbabilityMeasure HField}
    (h : Ok k P e c T K) : ∃ m, Wid.N11_1Rep.Law k P e (K : Measure HField) m := by
  have hf := h.nice.fine
  have e1 := rec_eq hP h.half
  have e2 : e.map P.core = cutE (dcd c) T := by rw [← e1, h.eq, cutC_eq h.nice h.le]
  obtain ⟨m, hm⟩ := Wid.N11_1Rep.all.conv k P.d.w (dcd c) T hk hP.1.1 hf h.le
  refine ⟨m, K.2, h.half, e1 ▸ h.off, dcd c, T, hf, h.le, e2, hm, ?_⟩
  have hp : IsProbabilityMeasure (K : Measure HField) := K.2
  refine law_all (cont_eta c) (isOpen_offc _) (fun z hz => hz.1) (e2 ▸ hm.harm) fun i hi => ?_
  have h1 := h.chr i (by rw [e1]; exact miss_off.2 hi)
  unfold chf at h1
  rw [h1, covC_eq h.nice h.le, mint_eq hm hf h.le (e2 ▸ hi)]

/-- **The clause gives the Borel condition on every nice code of the record.** -/
theorem ok_of_law (hk : ordinary k) {P : Wid.Partition n} (hP : P.valid N B δ) {e : Curve} {K : Measure HField} {m : ℂ → ℝ}
    (h : Wid.N11_1Rep.Law k P e K m) {c : Cod} {T : ℝ≥0∞} (hc : At P e c T) : Ok k P e c T ⟨K, h.prob⟩ := by
  have e1 := rec_eq hP h.half
  obtain ⟨m', h1, h2⟩ := law_on_code hk hP h hc
  refine ⟨hc.nice, hc.le, h.half, ?_, e1 ▸ h.off, fun i hi => ?_⟩
  · rw [e1, hc.eq, cutC_eq hc.nice hc.le]
  · rw [e1] at hi
    have h3 := miss_off.1 hi
    rw [covC_eq hc.nice hc.le, mint_eq h1 hc.nice.fine hc.le (hc.eq ▸ h3)]
    exact h2 _ h3

omit [Tall] in
theorem meas_chf (φ : HTest) : Measurable fun K : ProbabilityMeasure HField => chf K φ := by
  let κ : Kernel (ProbabilityMeasure HField) HField := ⟨fun K => (K : Measure HField), measurable_subtype_coe⟩
  have : IsMarkovKernel κ := ⟨fun K => K.2⟩
  have h : StronglyMeasurable fun h : HField => Complex.exp (Complex.I * ((h φ : ℝ) : ℂ)) := by
    have h1 : Measurable fun h : HField => h φ := LQGMetric.measurable_distOn_apply φ
    exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp h1))).stronglyMeasurable
  exact (h.integral_kernel (κ := κ)).measurable

section family
variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {C : Z → Comparison n}

/-- The parameters of a law: a code, a time and a law of the field. -/
abbrev Cde := Cod × ℝ≥0∞ × ProbabilityMeasure HField

/-- **For a Borel family the condition is Borel.** -/
theorem meas_ok (hV : Ana V) (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (F : Fam V C)
    (k : ℝ) (t : Bool) : MeasurableSet {x : (V × Curve) × Cde | Ok k ((tallC (C x.1.1) δ).A t) x.1.2 x.2.1 x.2.2.1 x.2.2.2} := by
  have mw : Measurable fun x : (V × Curve) × Cde => ((tallC (C x.1.1) δ).A t).d.w := (meas_word F t).comp (measurable_fst.comp measurable_fst)
  have mc : Measurable fun x : (V × Curve) × Cde => x.2.1 := measurable_fst.comp measurable_snd
  have mT : Measurable fun x : (V × Curve) × Cde => x.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have mK : Measurable fun x : (V × Curve) × Cde => x.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have me : Measurable fun x : (V × Curve) × Cde => x.1.2 := measurable_snd.comp measurable_fst
  have mr : Measurable fun x : (V × Curve) × Cde => rec' ((tallC (C x.1.1) δ).A t) x.1.2 :=
    N8_1Fin.measurable_imgB.comp (((meas_bk hV hH hδ hC F t).comp (measurable_fst.comp measurable_fst)).prodMk me)
  have mct := mc.prodMk mT
  have s1 := (mw.prodMk mc) meas_nice
  have s2 : MeasurableSet {x : (V × Curve) × Cde | x.2.2.1 ≤ (dcd x.2.1).life} := measurableSet_le mT (meas_life.comp mc)
  have s3 := me (N11_1Rep.meas_sub (K := closure half) isClosed_closure)
  have s4 : MeasurableSet {x : (V × Curve) × Cde | rec' ((tallC (C x.1.1) δ).A t) x.1.2 = cutC (x.2.1, x.2.2.1)} :=
    measurableSet_eq_fun mr (meas_cutC.comp mct)
  have s5 := ((measurable_fst.comp measurable_fst).prodMk mr) (meas_excl hV hH hδ hC F t)
  have s6 : MeasurableSet {x : (V × Curve) × Cde | ∀ i : Tix, Disjoint (rec' ((tallC (C x.1.1) δ).A t) x.1.2).trace (pt '' tsupport (tst i)) →
      chf x.2.2.2 (tst i) = charGaussian (mint k (tst i) (((tallC (C x.1.1) δ).A t).d.w, x.2.1, x.2.2.1)) (covC (tst i) (x.2.1, x.2.2.1))} := by
    refine meas_all fun i => MeasurableSet.imp ?_ ?_
    · exact mr (N19_1Rep.meas_miss ((tst i).hasCompactSupport.isCompact.image N4_1.continuous_pt).isClosed)
    · refine measurableSet_eq_fun ((meas_chf _).comp mK) ?_
      exact N4_1Kernel.continuous_charGaussian.measurable.comp (((meas_mint k _).comp (mw.prodMk mct)).prodMk ((meas_covC _).comp mct))
  convert s1.inter (s2.inter (s3.inter (s4.inter (s5.inter s6)))) using 1
  ext x
  exact ⟨fun h => ⟨h.nice, h.le, h.half, h.eq, h.off, h.chr⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

end family

end IGBlueprint.Lib.N11_4Rfc
