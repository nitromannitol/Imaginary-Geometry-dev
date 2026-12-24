import IGBlueprint.Lib.N78_MweSem
import IGBlueprint.Lib.N77_1FinMixAna
import IGBlueprint.Lib.N78_MufTri

/-!
# Node 78.1: the gate of the lens `m` is measurable up to null sets

`meas_data`: the data of a lens are an event (the computation is that of `meas_graph` in `N78_TrlFinSed`). **`gate_ana`**: the graph of the gate is a projection of a Borel set.
**`idx_null`**, **`gate_aem`**: the index set and the gate of a random path which is `Fine`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mwe
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.SeedM hiding walls_of_data lens_of_data data_of_lens lens_eq
open IGBlueprint.Lib.N78_Muf (lensGate)
open IGBlueprint.Lib.N77_1Fin (Ana)

variable {Ω : Type} [MeasurableSpace Ω]

theorem meas_data {F G : Ω → C(ℝ, ℂ)} {D : Ω → Dt} (hf : Measurable F) (hg : Measurable G) (hd : Measurable D) (z : ℂ) :
    MeasurableSet {ω | (ProperLine (F ω) ∧ ProperLine (G ω)) ∧ Data (F ω) (G ω) z (D ω)} := by
  have hF : Measurable fun p : Ω => (D p).F := hd.fst.fst
  have hc : Measurable fun p : Ω => (D p).c := hd.fst.snd
  have hs0 : Measurable fun p : Ω => (D p).s0 := hd.snd.fst.fst
  have hs1 : Measurable fun p : Ω => (D p).s1 := hd.snd.fst.snd.fst
  have ht0 : Measurable fun p : Ω => (D p).t0 := hd.snd.fst.snd.snd.fst
  have ht1 : Measurable fun p : Ω => (D p).t1 := hd.snd.fst.snd.snd.snd
  have hτ : Measurable fun p : Ω => (D p).τ := hd.snd.snd.fst.fst
  have hσ : Measurable fun p : Ω => (D p).σ := hd.snd.snd.fst.snd
  have hu : Measurable fun p : Ω => (D p).u := hd.snd.snd.snd
  have hck : ∀ x : ℝ, Measurable fun p : Ω => (D p).c (kr x) := fun x =>
    (continuous_eval_const (F := C(Kh, Sph)) (kr x)).measurable.comp hc
  have hckp : Measurable fun p : Ω => (D p).c kp :=
    (continuous_eval_const (F := C(Kh, Sph)) kp).measurable.comp hc
  have hpt : Measurable pt := OnePoint.continuous_coe.measurable
  have hFu : Measurable fun p : Ω => (D p).F (D p).u :=
    (continuous_eval.measurable : Measurable fun q : C(Hs, ℂ) × Hs => q.1 q.2).comp (hF.prodMk hu)
  have m2 := meas_up hf (z := fun _ => z) measurable_const
  have m3 := meas_down hg (z := fun _ => z) measurable_const
  have m4 : MeasurableSet {p : Ω | DifferentiableOn ℂ (ext0 (D p).F) H} :=
    hF isClosed_diff.measurableSet
  have m5 : MeasurableSet {p : Ω | ∀ w : Hs, (D p).c (kh w) = packed ((D p).F w)} :=
    (hF.prodMk hc) isClosed_chart.measurableSet
  have m6 : MeasurableSet {p : Ω | Injective (D p).c} := hc meas_injective
  have m7 : MeasurableSet {p : Ω | ∀ w : Hs, ∀ t : ℝ,
      (D p).F w ≠ F p t ∧ (D p).F w ≠ G p t} :=
    (hF.prodMk (hf.prodMk hg)) meas_off
  have m8 : MeasurableSet {p : Ω | 0 ≤ (D p).s0 ∧ (D p).s0 < (D p).s1 ∧ (D p).s1 ≤ 1} :=
    (measurableSet_le measurable_const hs0).inter ((measurableSet_lt hs0 hs1).inter
      (measurableSet_le hs1 measurable_const))
  have m9 : MeasurableSet {p : Ω | 0 ≤ (D p).t0 ∧ (D p).t0 < (D p).t1 ∧ (D p).t1 ≤ 1} :=
    (measurableSet_le measurable_const ht0).inter ((measurableSet_lt ht0 ht1).inter
      (measurableSet_le ht1 measurable_const))
  have m10 : MeasurableSet {p : Ω |
      (D p).c (kr 0) = pt (lineArc (F p) (D p).s0) ∧
      (D p).c (kr 0) = pt (lineArc (G p) (D p).t0)} :=
    (meas_eqS (hck 0) (hpt.comp (meas_lineArc hf hs0))).inter (meas_eqS (hck 0) (hpt.comp (meas_lineArc hg ht0)))
  have m11 : MeasurableSet {p : Ω |
      (D p).c kp = pt (lineArc (F p) (D p).s1) ∧
      (D p).c kp = pt (lineArc (G p) (D p).t1)} :=
    (meas_eqS hckp (hpt.comp (meas_lineArc hf hs1))).inter (meas_eqS hckp (hpt.comp (meas_lineArc hg ht1)))
  have m12 : MeasurableSet {p : Ω | ∀ q : ℚ, 0 < q →
      (D p).τ q ∈ Icc (D p).s0 (D p).s1 ∧ (D p).c (kr q) = pt (lineArc (F p) ((D p).τ q))} := by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 < q
    · simp only [hq, forall_const]
      have hτq : Measurable fun p : Ω => (D p).τ q := (measurable_pi_apply q).comp hτ
      exact ((measurableSet_le hs0 hτq).inter (measurableSet_le hτq hs1)).inter
        (meas_eqS (hck q) (hpt.comp (meas_lineArc hf hτq)))
    · simp [hq]
  have m13 : MeasurableSet {p : Ω | ∀ q : ℚ, q < 0 →
      (D p).σ q ∈ Icc (D p).t0 (D p).t1 ∧ (D p).c (kr q) = pt (lineArc (G p) ((D p).σ q))} := by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : q < 0
    · simp only [hq, forall_const]
      have hσq : Measurable fun p : Ω => (D p).σ q := (measurable_pi_apply q).comp hσ
      exact ((measurableSet_le ht0 hσq).inter (measurableSet_le hσq ht1)).inter
        (meas_eqS (hck q) (hpt.comp (meas_lineArc hg hσq)))
    · simp [hq]
  have m14 : MeasurableSet {p : Ω | (D p).u.1.im = 1 ∧ (D p).F (D p).u = z} :=
    (measurableSet_eq_fun (Complex.measurable_im.comp (measurable_subtype_coe.comp hu)) measurable_const).inter
      (measurableSet_eq_fun hFu measurable_const)
  have key : {ω | (ProperLine (F ω) ∧ ProperLine (G ω)) ∧ Data (F ω) (G ω) z (D ω)} = ({p | ProperLine (F p) ∧ z ∈ upSet (F p)} ∩
      ({p | ProperLine (G p) ∧ z ∈ downSet (G p)} ∩
      ({p | DifferentiableOn ℂ (ext0 (D p).F) H} ∩
      ({p | ∀ w : Hs, (D p).c (kh w) = packed ((D p).F w)} ∩
      ({p | Injective (D p).c} ∩
      ({p | ∀ w : Hs, ∀ t : ℝ, (D p).F w ≠ F p t ∧ (D p).F w ≠ G p t} ∩
      ({p | 0 ≤ (D p).s0 ∧ (D p).s0 < (D p).s1 ∧ (D p).s1 ≤ 1} ∩
      ({p | 0 ≤ (D p).t0 ∧ (D p).t0 < (D p).t1 ∧ (D p).t1 ≤ 1} ∩
      ({p | (D p).c (kr 0) = pt (lineArc (F p) (D p).s0) ∧
          (D p).c (kr 0) = pt (lineArc (G p) (D p).t0)} ∩
      ({p | (D p).c kp = pt (lineArc (F p) (D p).s1) ∧
          (D p).c kp = pt (lineArc (G p) (D p).t1)} ∩
      ({p | ∀ q : ℚ, 0 < q → (D p).τ q ∈ Icc (D p).s0 (D p).s1 ∧
          (D p).c (kr q) = pt (lineArc (F p) ((D p).τ q))} ∩
      ({p | ∀ q : ℚ, q < 0 → (D p).σ q ∈ Icc (D p).t0 (D p).t1 ∧
          (D p).c (kr q) = pt (lineArc (G p) ((D p).σ q))} ∩
      {p | (D p).u.1.im = 1 ∧ (D p).F (D p).u = z})))))))))))) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.1, h2.up⟩, ⟨h1.2, h2.down⟩, h2.diff, h2.chart, h2.inj, h2.off, h2.s, h2.t, h2.e0,
        h2.e1, h2.right, h2.left, h2.seed⟩
    · rintro ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      exact ⟨⟨h2.1, h3.1⟩, ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h2.2, h3.2⟩⟩
  rw [key]
  exact (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter (m8.inter (m9.inter
    (m10.inter (m11.inter (m12.inter (m13.inter m14))))))))))))

theorem meas_expPacked : Measurable expPacked := by
  unfold expPacked
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp meas_unpack)

theorem meas_hit (z : ℂ) : Measurable fun F : C(Hs, ℂ) => z ∈ range F := by
  have hS : IsClosed {q : C(Hs, ℂ) × Hs | q.1 q.2 = z} := isClosed_eq continuous_eval continuous_const
  exact meas_ex hS

theorem meas_fw {A : Ω → Curve} (hA : Measurable A) {w : Ω → Wl} (hw : Measurable w) : MeasurableSet {ω | Fw (A ω) (w ω)} := by
  have h1 : Measurable fun ω => (w ω).1 := hw.fst
  have h := (meas_lifted hA h1 hw.snd.fst).inter ((meas_norm h1 hw.snd.snd).inter (meas_below h1 (meas_dk1.comp h1)))
  refine h.congr (Subset.antisymm ?_ ?_)
  · rintro ω ⟨a, b, -, -, c⟩; exact ⟨a, b, c⟩
  · rintro ω h'; exact ⟨h'.1, h'.2.1, h'.cor.lf, h'.cor.lg, h'.2.2⟩

theorem meas_pick {w : Ω → Wl} (hw : Measurable w) {d : Ω → Dt} (hd : Measurable d) (m : ℕ) (k : ℤ) :
    Measurable fun ω => (ProperLine (w ω).1 ∧ ProperLine (dk1 (w ω).1)) ∧ Pick (w ω) (d ω) m k := by
  have h1 : Measurable fun ω => (w ω).1 := hw.fst
  have hF : Measurable fun ω => (d ω).F := hd.fst.fst
  have a := measurableSet_setOfPred.1 (meas_data h1 (meas_dk1.comp h1) hd (lg m k))
  have b : Measurable fun ω => ∀ i < m, planeList i ≠ 0 → ∀ k', lg i k' ∉ range (d ω).F :=
    .forall fun i => .imp measurable_const (.imp measurable_const (.forall fun k' => ((meas_hit (lg i k')).comp hF).not))
  have e : (fun ω => (ProperLine (w ω).1 ∧ ProperLine (dk1 (w ω).1)) ∧ Pick (w ω) (d ω) m k) = fun ω => planeList m ≠ 0 ∧
      ((ProperLine (w ω).1 ∧ ProperLine (dk1 (w ω).1)) ∧ Data (w ω).1 (dk1 (w ω).1) (lg m k) (d ω)) ∧
        ∀ i < m, planeList i ≠ 0 → ∀ k', lg i k' ∉ range (d ω).F := by
    funext ω; unfold Pick; exact propext ⟨fun ⟨a, b, c, d⟩ => ⟨b, ⟨a, c⟩, d⟩, fun ⟨b, ⟨a, c⟩, d⟩ => ⟨a, b, c, d⟩⟩
  rw [e]
  exact measurable_const.and (a.and b)

theorem std_sph : StandardBorelSpace Sph := by
  have := CurveBorel.sph_secondCountable
  infer_instance

/-- **The graph of the gate.** -/
theorem gate_ana (m : ℕ) : Ana fun z : Curve × Sph => Fine z.1 ∧ m ∈ lensIdx z.1 ∧ lensGate z.1 m = z.2 := by
  have hw : Measurable fun y : (Curve × Sph) × (Wl × Dt) => y.2.1 := measurable_snd.fst
  have hd : Measurable fun y : (Curve × Sph) × (Wl × Dt) => y.2.2 := measurable_snd.snd
  have hc : Measurable fun y : (Curve × Sph) × (Wl × Dt) => expPacked (y.2.2.c (kr 0)) :=
    meas_expPacked.comp ((continuous_eval_const (F := C(Kh, Sph)) (kr 0)).measurable.comp hd.fst.snd)
  refine ⟨Wl × Dt, inferInstance, inferInstance, fun y => Fw y.1.1 y.2.1 ∧ ∃ k : ℤ,
    ((ProperLine y.2.1.1 ∧ ProperLine (dk1 y.2.1.1)) ∧ Pick y.2.1 y.2.2 m k) ∧ expPacked (y.2.2.c (kr 0)) = y.1.2, ?_, fun z => ?_⟩
  · exact (measurableSet_setOfPred.1 (meas_fw measurable_fst.fst hw)).and (.exists fun k => (meas_pick hw hd m k).and
      (measurableSet_setOfPred.1 (meas_eqS hc measurable_fst.snd)))
  · constructor
    · rintro ⟨⟨w, hF⟩, h⟩
      obtain ⟨k, d, a, b⟩ := (gate_iff hF).1 h
      exact ⟨(w, d), hF, k, ⟨⟨hF.cor.lf, hF.cor.lg⟩, a⟩, b⟩
    · rintro ⟨⟨w, d⟩, hF, k, ⟨-, a⟩, b⟩
      exact ⟨⟨w, hF⟩, (gate_iff hF).2 ⟨k, d, a, b⟩⟩

/-! ### A random path -/

variable {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Curve}

theorem idx_null (hf : AEMeasurable f μ) (h : ∀ᵐ x ∂μ, Fine (f x)) (m : ℕ) : NullMeasurableSet {x | m ∈ lensIdx (f x)} μ := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 := std_sph
  refine (N78_Muf.null_pull hf ((gate_ana m).ex.null (μ.map f))).congr ?_
  filter_upwards [h] with x hx
  exact propext ⟨fun ⟨q, _, h, _⟩ => h, fun h => ⟨_, hx, h, rfl⟩⟩

theorem gate_aem (hf : AEMeasurable f μ) (h : ∀ᵐ x ∂μ, Fine (f x)) (m : ℕ) : AEMeasurable (fun x => lensGate (f x) m) μ := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 := std_sph
  let z₀ : Sph := expPacked (Classical.epsilon fun _ : Lens => False).entry
  let T : Curve → Sph := fun A => if Fine A ∧ m ∈ lensIdx A then lensGate A m else z₀
  have hT : AEMeasurable T (μ.map f) := (gate_ana m).graph (z₀ := z₀)
    (fun A z hz => (ite_eq_left ⟨hz.1, hz.2.1⟩).trans hz.2.2)
    (fun A hA => ite_eq_right fun k => hA ⟨lensGate A m, k.1, k.2, rfl⟩) _
  refine (hT.comp_aemeasurable hf).congr ?_
  filter_upwards [h] with x hx
  by_cases hm : m ∈ lensIdx (f x)
  · exact ite_eq_left ⟨hx, hm⟩
  · refine (ite_eq_right fun k => hm k.2).trans ?_
    have e : stubLensAt (f x) m = fun _ => False := funext fun l => propext ⟨fun h => hm ⟨l, h⟩, False.elim⟩
    show z₀ = expPacked (lensAt (f x) m).entry
    unfold lensAt; rw [e]

/-- Both paths of the pair. -/
theorem fine_pr {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) : ∀ᵐ x ∂P, Fine (pr x j) := by
  filter_upwards [ae_good p P hP] with x hx
  cases j
  · exact (fine_of_good hx).1
  · exact (fine_of_good hx).2

end IGBlueprint.Lib.N78_Mwe
