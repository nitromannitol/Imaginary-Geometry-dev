import IGBlueprint.Lib.N78_TrlFinChe
import IGBlueprint.Lib.N78_MkvTxt

/-!
# Node 78.1, `OneField`: the side lens at a general log point

The text of `N78_TrlFinSed` (from `lineF` on) and of `chartEval` in `N78_TrlFinChe`, with the side `e : Bool` and the log point `j : ℂ` in place
of the side and the rational log point of an experiment, and for each law with almost surely ordered lifts.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function Bornology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mof.Sid
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.SeedM hiding lineF lineG core_line lensProp_iff exists_lens_iff chartSeed_eq meas_lineF meas_lineG Graph meas_graph seedMeasurable
  lens_chart_data chartEval

/-- The side lens at the log point `j`, near (`e = true`) or far. -/
def lensProp (e : Bool) (x : DirectedPair) (j : ℂ) (l : Lens) : Prop :=
  sideLensProp (sidePair (liftA x) (liftB x) e).1 (sidePair (liftA x) (liftB x) e).2 j l

def lensOf (e : Bool) (x : DirectedPair) (j : ℂ) : Lens := sideLens (sidePair (liftA x) (liftB x) e).1 (sidePair (liftA x) (liftB x) e).2 j

def chartSeed (e : Bool) (x : DirectedPair) (j : ℂ) : ℂ := sideSeed (sidePair (liftA x) (liftB x) e).1 (sidePair (liftA x) (liftB x) e).2 j

/-! ### From the passages of the pair to the lines of a witness -/

def lineF (e : Bool) (_j : ℂ) (w : Wt) : C(ℝ, ℂ) := if e then w.1.1 else w.1.2
def lineG (e : Bool) (_j : ℂ) (w : Wt) : C(ℝ, ℂ) := if e then w.1.2 else dk1 w.1.1

theorem core_line {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Bool) (j : ℂ) :
    Core (lineF e j w) (lineG e j w) := by
  have h : Core w.1.1 w.1.2 := hw.2.2.2
  cases e
  · have a : lineF false j w = w.1.2 := rfl
    have b : lineG false j w = dk1 w.1.1 := rfl
    rw [a, b, coe_dk1]
    exact ⟨h.lg, proper_deck h.lf 1, h.hi, below_trans h.lf h.lg h.lo 1, h.n2,
      fun s t hst hsub => h.n1 s t hst ((sub_trans 1).1 hsub)⟩
  · have a : lineF true j w = w.1.1 := rfl
    have b : lineG true j w = w.1.2 := rfl
    rw [a, b]; exact h

theorem lensProp_iff {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Bool) (j : ℂ) (l : Lens) :
    lensProp e x j l ↔ l.incident (pas (lineF e j w)) (pas (lineG e j w)) ∧
      (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = j) ∧ j ∈ points l.dom := by
  obtain ⟨-, o, o', ha, hb⟩ := good_of_wit hw
  have hc := core_line hw e j
  unfold lensProp
  refine and_congr_left' ?_
  cases e
  · have a : lineF false j w = w.1.2 := rfl
    have b : lineG false j w = dk1 w.1.1 := rfl
    rw [a, b] at hc ⊢
    show l.incident (liftB x) ((liftA x).translate 1) ↔ _
    refine incident_congr (a' := pas w.1.2) (c' := pas (dk1 w.1.1)) hc.lf hc.lg o' o hb ?_ l
    show deck 1 ∘ (liftA x).pos = (deck 1 ∘ w.1.1) ∘ o
    rw [ha]; rfl
  · have a : lineF true j w = w.1.1 := rfl
    have b : lineG true j w = w.1.2 := rfl
    rw [a, b] at hc ⊢
    show l.incident (liftA x) (liftB x) ↔ _
    exact incident_congr (a' := pas w.1.1) (c' := pas w.1.2) hc.lf hc.lg o o' ha hb l

theorem exists_lens_iff {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Bool) (j : ℂ) :
    (∃ l, lensProp e x j l) ↔ ∃ d : Dt, Data (lineF e j w) (lineG e j w) j d := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨hi, ⟨u, hu, h1, hz⟩, hzd⟩ := (lensProp_iff hw e j l).1 hl
    exact data_of_lens (core_line hw e j) hi hu h1 hz hzd
  · rintro ⟨d, hd⟩
    obtain ⟨l, hi, hlift, hzd⟩ := lens_of_data (core_line hw e j) hd
    exact ⟨l, (lensProp_iff hw e j l).2 ⟨hi, ⟨d.u.1, d.u.2, hd.seed.1, (hlift d.u).trans hd.seed.2⟩, hzd⟩⟩

theorem chartSeed_eq {x : DirectedPair} {w : Wt} (hw : Wit x w) {e : Bool} {j : ℂ} {d : Dt}
    (hd : Data (lineF e j w) (lineG e j w) j d) : chartSeed e x j = d.u.1 := by
  obtain ⟨l', hi', hlift, hz'⟩ := lens_of_data (core_line hw e j) hd
  have hex : ∃ l, lensProp e x j l := (exists_lens_iff hw e j).2 ⟨d, hd⟩
  have hL : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hex
  obtain ⟨hi, ⟨u, hu, h1, hz⟩, hzd⟩ := (lensProp_iff hw e j _).1 hL
  have heq := lens_eq (core_line hw e j) hi hi' hzd hz' hu d.u.2 h1 hd.seed.1 hz
    ((hlift d.u).trans hd.seed.2)
  have hlm : (lensOf e x j).liftMap d.u.1 = j := by
    have : (lensOf e x j).liftMap d.u.1 = l'.liftMap d.u.1 := by
      show unpack ((lensOf e x j).chart (pt d.u.1)) = unpack (l'.chart (pt d.u.1))
      rw [heq (subset_closure ⟨_, d.u.2, rfl⟩)]
    rw [this, hlift, hd.seed.2]
  have hcs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = j) ⟨d.u.1, d.u.2, hlm⟩
  exact (liftMap_diff hi.1).2.1 hcs.1 d.u.2 (hcs.2.trans hlm.symm)

theorem meas_lineF (e : Bool) (j : ℂ) : Measurable (lineF e j) := by
  cases e
  · have a : lineF false j = fun w => w.1.2 := rfl
    rw [a]; exact measurable_fst.snd
  · have a : lineF true j = fun w => w.1.1 := rfl
    rw [a]; exact measurable_fst.fst

theorem meas_lineG (e : Bool) (j : ℂ) : Measurable (lineG e j) := by
  cases e
  · have a : lineG false j = fun w => dk1 w.1.1 := rfl
    rw [a]; exact meas_dk1.comp measurable_fst.fst
  · have a : lineG true j = fun w => w.1.2 := rfl
    rw [a]; exact measurable_fst.snd

def Graph (e : Bool) (j : ℂ) : Set (DirectedPair × Wt × Dt) :=
  {p | Wit p.1 p.2.1 ∧ Data (lineF e j p.2.1) (lineG e j p.2.1) j p.2.2}

theorem meas_graph (e : Bool) (j : ℂ) : MeasurableSet (Graph e j) := by
  set z := j with hzd
  have hw : Measurable fun p : DirectedPair × Wt × Dt => p.2.1 := measurable_snd.fst
  have hd : Measurable fun p : DirectedPair × Wt × Dt => p.2.2 := measurable_snd.snd
  have hf : Measurable fun p : DirectedPair × Wt × Dt => lineF e j p.2.1 := (meas_lineF e j).comp hw
  have hg : Measurable fun p : DirectedPair × Wt × Dt => lineG e j p.2.1 := (meas_lineG e j).comp hw
  have hF : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.F := hd.fst.fst
  have hc : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c := hd.fst.snd
  have hs0 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.s0 := hd.snd.fst.fst
  have hs1 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.s1 := hd.snd.fst.snd.fst
  have ht0 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.t0 := hd.snd.fst.snd.snd.fst
  have ht1 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.t1 := hd.snd.fst.snd.snd.snd
  have hτ : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.τ := hd.snd.snd.fst.fst
  have hσ : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.σ := hd.snd.snd.fst.snd
  have hu : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.u := hd.snd.snd.snd
  have hck : ∀ x : ℝ, Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c (kr x) := fun x =>
    (continuous_eval_const (F := C(Kh, Sph)) (kr x)).measurable.comp hc
  have hckp : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c kp :=
    (continuous_eval_const (F := C(Kh, Sph)) kp).measurable.comp hc
  have hpt : Measurable pt := OnePoint.continuous_coe.measurable
  have hFu : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.F p.2.2.u :=
    (continuous_eval.measurable : Measurable fun q : C(Hs, ℂ) × Hs => q.1 q.2).comp (hF.prodMk hu)
  have m1 : MeasurableSet {p : DirectedPair × Wt × Dt | Wit p.1 p.2.1} := meas_wit measurable_fst hw
  have m2 := meas_up hf (z := fun _ => z) measurable_const
  have m3 := meas_down hg (z := fun _ => z) measurable_const
  have m4 : MeasurableSet {p : DirectedPair × Wt × Dt | DifferentiableOn ℂ (ext0 p.2.2.F) H} :=
    hF isClosed_diff.measurableSet
  have m5 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ w : Hs, p.2.2.c (kh w) = packed (p.2.2.F w)} :=
    (hF.prodMk hc) isClosed_chart.measurableSet
  have m6 : MeasurableSet {p : DirectedPair × Wt × Dt | Injective p.2.2.c} := hc meas_injective
  have m7 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ w : Hs, ∀ t : ℝ,
      p.2.2.F w ≠ lineF e j p.2.1 t ∧ p.2.2.F w ≠ lineG e j p.2.1 t} :=
    (hF.prodMk (hf.prodMk hg)) meas_off
  have m8 : MeasurableSet {p : DirectedPair × Wt × Dt | 0 ≤ p.2.2.s0 ∧ p.2.2.s0 < p.2.2.s1 ∧ p.2.2.s1 ≤ 1} :=
    (measurableSet_le measurable_const hs0).inter ((measurableSet_lt hs0 hs1).inter
      (measurableSet_le hs1 measurable_const))
  have m9 : MeasurableSet {p : DirectedPair × Wt × Dt | 0 ≤ p.2.2.t0 ∧ p.2.2.t0 < p.2.2.t1 ∧ p.2.2.t1 ≤ 1} :=
    (measurableSet_le measurable_const ht0).inter ((measurableSet_lt ht0 ht1).inter
      (measurableSet_le ht1 measurable_const))
  have m10 : MeasurableSet {p : DirectedPair × Wt × Dt |
      p.2.2.c (kr 0) = pt (lineArc (lineF e j p.2.1) p.2.2.s0) ∧
      p.2.2.c (kr 0) = pt (lineArc (lineG e j p.2.1) p.2.2.t0)} :=
    (meas_eqS (hck 0) (hpt.comp (meas_lineArc hf hs0))).inter (meas_eqS (hck 0) (hpt.comp (meas_lineArc hg ht0)))
  have m11 : MeasurableSet {p : DirectedPair × Wt × Dt |
      p.2.2.c kp = pt (lineArc (lineF e j p.2.1) p.2.2.s1) ∧
      p.2.2.c kp = pt (lineArc (lineG e j p.2.1) p.2.2.t1)} :=
    (meas_eqS hckp (hpt.comp (meas_lineArc hf hs1))).inter (meas_eqS hckp (hpt.comp (meas_lineArc hg ht1)))
  have m12 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ q : ℚ, 0 < q →
      p.2.2.τ q ∈ Icc p.2.2.s0 p.2.2.s1 ∧ p.2.2.c (kr q) = pt (lineArc (lineF e j p.2.1) (p.2.2.τ q))} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 < q
    · simp only [hq, forall_const]
      have hτq : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.τ q := (measurable_pi_apply q).comp hτ
      exact ((measurableSet_le hs0 hτq).inter (measurableSet_le hτq hs1)).inter
        (meas_eqS (hck q) (hpt.comp (meas_lineArc hf hτq)))
    · simp [hq]
  have m13 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ q : ℚ, q < 0 →
      p.2.2.σ q ∈ Icc p.2.2.t0 p.2.2.t1 ∧ p.2.2.c (kr q) = pt (lineArc (lineG e j p.2.1) (p.2.2.σ q))} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : q < 0
    · simp only [hq, forall_const]
      have hσq : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.σ q := (measurable_pi_apply q).comp hσ
      exact ((measurableSet_le ht0 hσq).inter (measurableSet_le hσq ht1)).inter
        (meas_eqS (hck q) (hpt.comp (meas_lineArc hg hσq)))
    · simp [hq]
  have m14 : MeasurableSet {p : DirectedPair × Wt × Dt | p.2.2.u.1.im = 1 ∧ p.2.2.F p.2.2.u = z} :=
    (measurableSet_eq_fun (Complex.measurable_im.comp (measurable_subtype_coe.comp hu)) measurable_const).inter
      (measurableSet_eq_fun hFu measurable_const)
  have key : Graph e j = {p : DirectedPair × Wt × Dt | Wit p.1 p.2.1} ∩
      ({p | ProperLine (lineF e j p.2.1) ∧ z ∈ upSet (lineF e j p.2.1)} ∩
      ({p | ProperLine (lineG e j p.2.1) ∧ z ∈ downSet (lineG e j p.2.1)} ∩
      ({p | DifferentiableOn ℂ (ext0 p.2.2.F) H} ∩
      ({p | ∀ w : Hs, p.2.2.c (kh w) = packed (p.2.2.F w)} ∩
      ({p | Injective p.2.2.c} ∩
      ({p | ∀ w : Hs, ∀ t : ℝ, p.2.2.F w ≠ lineF e j p.2.1 t ∧ p.2.2.F w ≠ lineG e j p.2.1 t} ∩
      ({p | 0 ≤ p.2.2.s0 ∧ p.2.2.s0 < p.2.2.s1 ∧ p.2.2.s1 ≤ 1} ∩
      ({p | 0 ≤ p.2.2.t0 ∧ p.2.2.t0 < p.2.2.t1 ∧ p.2.2.t1 ≤ 1} ∩
      ({p | p.2.2.c (kr 0) = pt (lineArc (lineF e j p.2.1) p.2.2.s0) ∧
          p.2.2.c (kr 0) = pt (lineArc (lineG e j p.2.1) p.2.2.t0)} ∩
      ({p | p.2.2.c kp = pt (lineArc (lineF e j p.2.1) p.2.2.s1) ∧
          p.2.2.c kp = pt (lineArc (lineG e j p.2.1) p.2.2.t1)} ∩
      ({p | ∀ q : ℚ, 0 < q → p.2.2.τ q ∈ Icc p.2.2.s0 p.2.2.s1 ∧
          p.2.2.c (kr q) = pt (lineArc (lineF e j p.2.1) (p.2.2.τ q))} ∩
      ({p | ∀ q : ℚ, q < 0 → p.2.2.σ q ∈ Icc p.2.2.t0 p.2.2.t1 ∧
          p.2.2.c (kr q) = pt (lineArc (lineG e j p.2.1) (p.2.2.σ q))} ∩
      {p | p.2.2.u.1.im = 1 ∧ p.2.2.F p.2.2.u = z})))))))))))) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have hcl := core_line h1 e j
      exact ⟨h1, ⟨hcl.lf, h2.up⟩, ⟨hcl.lg, h2.down⟩, h2.diff, h2.chart, h2.inj, h2.off, h2.s, h2.t, h2.e0,
        h2.e1, h2.right, h2.left, h2.seed⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      exact ⟨h1, ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h2.2, h3.2⟩⟩
  rw [key]
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter (m8.inter (m9.inter
    (m10.inter (m11.inter (m12.inter (m13.inter m14))))))))))))

/-! ### The theorem -/

/-- **Node 78.1, the seed part.** -/
theorem seedMeasurable (P : Measure DirectedPair) [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, Good x) (e : Bool) (j : ℂ) : (NullMeasurableSet {x : DirectedPair | ∃ l, lensProp e x j l} P ∧
    AEMeasurable (fun x => chartSeed e x j) (P.restrict {x | ∃ l, lensProp e x j l})) := by
  set S : Set DirectedPair := {x | ∃ l, lensProp e x j l} with hS
  have key : S =ᵐ[P] Prod.fst '' Graph e j := by
    filter_upwards [hP] with x hx
    obtain ⟨w, hw, -⟩ := wit_of_good hx
    apply propext
    constructor
    · intro h
      obtain ⟨d, hd⟩ := (exists_lens_iff hw e j).1 h
      exact ⟨(x, w, d), ⟨hw, hd⟩, rfl⟩
    · rintro ⟨⟨y, w', d⟩, ⟨hw', hd⟩, rfl⟩
      exact (exists_lens_iff hw' e j).2 ⟨d, hd⟩
  have h1 : NullMeasurableSet S P :=
    (InteractingSLE.analyticSet_nullMeasurableSet
      ((meas_graph e j).analyticSet_image measurable_fst) P).congr key.symm
  refine ⟨h1, ?_⟩
  · refine NullMeasurable.aemeasurable fun U hU => ?_
    have hu : Measurable fun q : DirectedPair × Wt × Dt => q.2.2.u.1 :=
      measurable_subtype_coe.comp measurable_snd.snd.snd.snd.snd
    have hB := ((meas_graph e j).inter (hu hU)).analyticSet_image (measurable_fst (α := DirectedPair) (β := Wt × Dt))
    have e2 : ((fun x => chartSeed e x j) ⁻¹' U ∩ S : Set DirectedPair) =ᵐ[P]
        Prod.fst '' (Graph e j ∩ (fun q : DirectedPair × Wt × Dt => q.2.2.u.1) ⁻¹' U) := by
      filter_upwards [hP] with x hx
      obtain ⟨w, hw, -⟩ := wit_of_good hx
      apply propext
      constructor
      · rintro ⟨hU', h⟩
        obtain ⟨d, hd⟩ := (exists_lens_iff hw e j).1 h
        refine ⟨(x, w, d), ⟨⟨hw, hd⟩, ?_⟩, rfl⟩
        show d.u.1 ∈ U
        rw [← chartSeed_eq hw hd]; exact hU'
      · rintro ⟨⟨y, w', d⟩, ⟨⟨hw', hd⟩, hmem⟩, rfl⟩
        refine ⟨?_, (exists_lens_iff hw' e j).2 ⟨d, hd⟩⟩
        show chartSeed e y j ∈ U
        rw [chartSeed_eq hw' hd]; exact hmem
    have h3 : NullMeasurableSet ((fun x => chartSeed e x j) ⁻¹' U ∩ S) P :=
      (InteractingSLE.analyticSet_nullMeasurableSet hB P).congr e2.symm
    obtain ⟨T, -, hTm, hTe⟩ := h3.exists_measurable_superset_ae_eq
    refine hTm.nullMeasurableSet.congr ?_
    refine (ae_restrict_iff'₀ h1).2 ?_
    filter_upwards [hTe] with x hx hxS
    have h4 : (x ∈ T) = (x ∈ (fun x => chartSeed e x j) ⁻¹' U ∩ S) := hx
    apply propext
    show x ∈ T ↔ x ∈ (fun x => chartSeed e x j) ⁻¹' U
    rw [h4]
    exact and_iff_left hxS

/-- The chart of the chosen lens on the closed half plane is the chart of the data. -/
theorem lens_chart_data {x : DirectedPair} {w : Wt} (hw : Wit x w) {e : Bool} {j : ℂ} {d : Dt}
    (hd : Data (lineF e j w) (lineG e j w) j d) : ∀ z : Kh, (lensOf e x j).chart z.1 = d.c z := by
  obtain ⟨l', hi', hlift, hz'⟩ := lens_of_data (core_line hw e j) hd
  have hex : ∃ l, lensProp e x j l := (exists_lens_iff hw e j).2 ⟨d, hd⟩
  have hL : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hex
  obtain ⟨hi, ⟨u, hu, h1, hz⟩, hzd⟩ := (lensProp_iff hw e j _).1 hL
  have heq := lens_eq (core_line hw e j) hi hi' hzd hz' hu d.u.2 h1 hd.seed.1 hz
    ((hlift d.u).trans hd.seed.2)
  have key : ∀ v : Hs, (lensOf e x j).chart (kh v).1 = d.c (kh v) := by
    intro v
    have hv : pt v.1 ∈ half := ⟨v.1, v.2, rfl⟩
    show (lensOf e x j).chart (pt v.1) = d.c (kh v)
    rw [heq (subset_closure hv), hd.chart v]
    obtain ⟨y, -, hy⟩ := hi'.1.2.1 hv
    have h2 : packed (unpack (l'.chart (pt v.1))) = l'.chart (pt v.1) :=
      Classical.epsilon_spec (p := fun z => packed z = l'.chart (pt v.1)) ⟨y, hy⟩
    rw [← h2]
    exact congrArg packed (hlift v)
  have hdense : Dense (range kh) := by
    rw [Subtype.dense_iff]
    intro q hq
    refine closure_mono ?_ hq
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨kh ⟨v, hv⟩, ⟨_, rfl⟩, rfl⟩
  have hc : Continuous fun z : Kh => (lensOf e x j).chart z.1 := hi.1.2.2.1.domRestrict
  have h := Continuous.ext_on hdense hc d.c.continuous (by
    rintro _ ⟨v, rfl⟩
    exact key v)
  exact fun z => congrFun h z

/-- **`ChartEval` of node 78.1.** -/
theorem chartEval (P : Measure DirectedPair) [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, Good x) (e : Bool) (j : ℂ) :
    ∀ z ∈ closure half,
      AEMeasurable (fun x => (lensOf e x j).chart z) (P.restrict {x | ∃ l, lensProp e x j l}) := by
  intro z hz
  have _ : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have h1 := (seedMeasurable P hP e j).1
  refine NullMeasurable.aemeasurable fun U hU => ?_
  have hu : Measurable fun q : DirectedPair × Wt × Dt => q.2.2.c ⟨z, hz⟩ :=
    (continuous_eval_const (F := C(Kh, Sph)) (⟨z, hz⟩ : Kh)).measurable.comp measurable_snd.snd.fst.snd
  have hB := ((meas_graph e j).inter (hu hU)).analyticSet_image (measurable_fst (α := DirectedPair) (β := Wt × Dt))
  have e2 : ((fun x => (lensOf e x j).chart z) ⁻¹' U ∩ {x | ∃ l, lensProp e x j l} : Set DirectedPair) =ᵐ[P]
      Prod.fst '' (Graph e j ∩ (fun q : DirectedPair × Wt × Dt => q.2.2.c ⟨z, hz⟩) ⁻¹' U) := by
    filter_upwards [hP] with x hx
    obtain ⟨w, hw, -⟩ := wit_of_good hx
    apply propext
    constructor
    · rintro ⟨hU', h⟩
      obtain ⟨d, hd⟩ := (exists_lens_iff hw e j).1 h
      refine ⟨(x, w, d), ⟨⟨hw, hd⟩, ?_⟩, rfl⟩
      show d.c ⟨z, hz⟩ ∈ U
      rw [← lens_chart_data hw hd ⟨z, hz⟩]; exact hU'
    · rintro ⟨⟨y, w', d⟩, ⟨⟨hw', hd⟩, hmem⟩, rfl⟩
      refine ⟨?_, (exists_lens_iff hw' e j).2 ⟨d, hd⟩⟩
      show (lensOf e y j).chart z ∈ U
      rw [lens_chart_data hw' hd ⟨z, hz⟩]; exact hmem
  have h3 : NullMeasurableSet ((fun x => (lensOf e x j).chart z) ⁻¹' U ∩ {x | ∃ l, lensProp e x j l}) P :=
    (InteractingSLE.analyticSet_nullMeasurableSet hB P).congr e2.symm
  obtain ⟨T, -, hTm, hTe⟩ := h3.exists_measurable_superset_ae_eq
  refine hTm.nullMeasurableSet.congr ?_
  refine (ae_restrict_iff'₀ h1).2 ?_
  filter_upwards [hTe] with x hx hxS
  have h4 : (x ∈ T) = (x ∈ (fun x => (lensOf e x j).chart z) ⁻¹' U ∩ {x | ∃ l, lensProp e x j l}) := hx
  apply propext
  show x ∈ T ↔ x ∈ (fun x => (lensOf e x j).chart z) ⁻¹' U
  rw [h4]
  exact and_iff_left hxS

end IGBlueprint.Lib.N78_Mof.Sid
