import IGBlueprint.Lib.N11_4RfcCnd
import IGBlueprint.Lib.N11_1WidMes
import IGBlueprint.Lib.N11_1WidRAsmB
import IGBlueprint.Lib.N11_3Rmu

/-! # Node 11.4: `FacFull` is true

The good set is the projection of a Borel set: for both sides there are a nice code of the record and a law of the field with the condition `Ok`,
and the two laws in the gates satisfy the equation with the density `g`. By `Ok.law` every pair of the set has the clause `Fac`. By
`Wid.N11_1Rep.exists_ratio`, `ok_of_law` and `ae_nice_law` almost every record is in the set, since the density is unique up to null sets. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kme IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1Wid (tallC tallC_valid tall_law)
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs initial)
open IGBlueprint.Lib.Wid.N11_1Rep (Fac Law exists_ratio)

/-- The logarithm of a density is unique up to null sets. -/
theorem density_unique {X : Type} [MeasurableSpace X] {ν μ : Measure X} [SigmaFinite μ] {g g' : X → ℝ} (h : logDensity ν μ g) (h' : logDensity ν μ g') :
    g =ᵐ[μ] g' := by
  have m1 : ∀ {g : X → ℝ}, Measurable g → Measurable fun x => ENNReal.ofReal ((Real.exp ∘ g) x) := fun hg =>
    (Real.measurable_exp.comp hg).ennreal_ofReal
  have e : μ.withDensity (fun x => ENNReal.ofReal ((Real.exp ∘ g) x)) = μ.withDensity fun x => ENNReal.ofReal ((Real.exp ∘ g') x) :=
    h.2.2.symm.trans h'.2.2
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite (m1 h.1).aemeasurable (m1 h'.1).aemeasurable).1 e] with x hx
  exact Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 hx)

theorem std_field : StandardBorelSpace (ProbabilityMeasure HField) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  exact InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace

section
variable [Tall] {n N : ℕ} {k δ B : ℝ} {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {C : Z → Comparison n}

/-- The equation of the two laws in the gates. -/
def Eqn (k : ℝ) (C : Wid.Comparison n) (g : ℝ) (K : Bool → Measure HField) : Prop :=
  af (initial k (C.A true)) ((K false).map (obs k (C.A false))) = Real.exp (g / 2) * af (initial k (C.A false)) ((K true).map (obs k (C.A true)))

/-- The law in the gates of a side. -/
def lw (k δ : ℝ) (C : Z → Comparison n) (t : Bool) (y : V × ProbabilityMeasure HField) : Measure (Row n) :=
  (y.2 : Measure HField).map (obs k ((tallC (C y.1) δ).A t))

theorem std_row : StandardBorelSpace (Row n) := by
  have := LQGMetric.standardBorelSpace_distOn Wid.N11_1FinDefs.slab
  exact StandardBorelSpace.pi_countable

omit [MeasurableSpace Z] [StandardBorelSpace Z] in
theorem prob_lw (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (k : ℝ) (t : Bool)
    (y : V × ProbabilityMeasure HField) : IsProbabilityMeasure (lw k δ C t y) := by
  have : IsProbabilityMeasure (y.2 : Measure HField) := y.2.2
  exact (Measure.isProbabilityMeasure_map_iff (Wid.N11_1FinDefs.measurable_obs (tval hH hδ hC y.1 t)).aemeasurable).2 this

omit [MeasurableSpace Z] [StandardBorelSpace Z] in
theorem prob_init (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (k : ℝ) (t : Bool) (z : V) :
    IsProbabilityMeasure (initial k ((tallC (C z) δ).A t)) := by
  have : IsProbabilityMeasure (((tallC (C z) δ).A t).d.w.field k) := N7_1F.isProb_word k _
  exact (Measure.isProbabilityMeasure_map_iff (Wid.N11_1FinDefs.measurable_obs (tval hH hδ hC z t)).aemeasurable).2 this

theorem meas_lw (hV : Ana V) (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (F : Fam V C)
    (k : ℝ) (t : Bool) : Measurable (lw (V := V) k δ C t) := by
  have mK : Measurable fun y : V × ProbabilityMeasure HField => (y.2 : Measure HField) := measurable_subtype_coe.comp measurable_snd
  have : ∀ y : V × ProbabilityMeasure HField, IsProbabilityMeasure (y.2 : Measure HField) := fun y => y.2.2
  have mF : Measurable fun p : (V × ProbabilityMeasure HField) × HField => obs k ((tallC (C p.1.1) δ).A t) p.2 :=
    Measurable.comp (g := fun p : V × HField => obs k ((tallC (C p.1) δ).A t) p.2) (f := fun p : (V × ProbabilityMeasure HField) × HField => (p.1.1, p.2))
      (meas_obs hV hH hδ hC F k t) ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact meas_map mK mF

/-- The affinity of the two laws, for a side `t` of the law before the curve. -/
theorem meas_side (hV : Ana V) (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (F : Fam V C)
    (k : ℝ) (t s : Bool) : Measurable fun y : V × ProbabilityMeasure HField => af (initial k ((tallC (C y.1) δ).A t)) (lw k δ C s y) := by
  have := std_row (n := n)
  have p1 : ∀ y : V × ProbabilityMeasure HField, IsProbabilityMeasure (initial k ((tallC (C y.1) δ).A t)) := fun y => prob_init hH hδ hC k t y.1
  have p2 := prob_lw hH hδ hC k s
  have m1 : Measurable fun y : V × ProbabilityMeasure HField => initial k ((tallC (C y.1) δ).A t) :=
    Measurable.comp (g := fun z : V => initial k ((tallC (C z) δ).A t)) (meas_initial hV hH hδ hC F k t) measurable_fst
  exact meas_af m1 (meas_lw hV hH hδ hC F k s)

theorem meas_eqn (hV : Ana V) (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (F : Fam V C)
    (k : ℝ) {g : Z × Curve → ℝ} (hg : Measurable g) :
    MeasurableSet {x : (V × Curve) × (Bool → Cde) | Eqn k (tallC (C x.1.1) δ) (g (x.1.1, x.1.2)) fun t => ((x.2 t).2.2 : Measure HField)} := by
  have mz : Measurable fun x : (V × Curve) × (Bool → Cde) => x.1.1 := measurable_fst.comp measurable_fst
  have mp : ∀ t, Measurable fun x : (V × Curve) × (Bool → Cde) => (x.1.1, (x.2 t).2.2) := fun t =>
    mz.prodMk (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply t).comp measurable_snd)))
  have a1 := (meas_side hV hH hδ hC F k true false).comp (mp false)
  have a2 := (meas_side hV hH hδ hC F k false true).comp (mp true)
  have mg : Measurable fun x : (V × Curve) × (Bool → Cde) => Real.exp (g (x.1.1, x.1.2) / 2) :=
    Real.measurable_exp.comp ((hg.comp ((measurable_subtype_coe.comp mz).prodMk (measurable_snd.comp measurable_fst))).div_const _)
  exact measurableSet_eq_fun a1 (mg.mul a2)

end

/-- **`FacFull`: the good records of a Borel family can be taken in one analytic set.** -/
theorem facFull : FacFull := by
  intro _ k δ B n N hk hδ hB hH Z _ _ V C hV hW F g hg hd
  have hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ := fun z hz => N11_3Rmu.valid'_of hδ (hW z hz)
  have := std_field
  have : StandardBorelSpace Cod := standard_cod
  have hS : Ana {x : V × Curve | ∃ q : Bool → Cde, (∀ t, Ok k ((tallC (C x.1) δ).A t) x.2 (q t).1 (q t).2.1 (q t).2.2) ∧
      Eqn k (tallC (C x.1) δ) (g (x.1, x.2)) fun t => ((q t).2.2 : Measure HField)} := by
    refine Ana.proj (S := {x : (V × Curve) × (Bool → Cde) | (∀ t, Ok k ((tallC (C x.1.1) δ).A t) x.1.2 (x.2 t).1 (x.2 t).2.1 (x.2 t).2.2) ∧
      Eqn k (tallC (C x.1.1) δ) (g (x.1.1, x.1.2)) fun t => ((x.2 t).2.2 : Measure HField)}) (MeasurableSet.ana ?_)
    refine MeasurableSet.inter (meas_all fun t => ?_) (meas_eqn hV hH hδ hC F k hg)
    have mq : Measurable fun x : (V × Curve) × (Bool → Cde) => (x.1, x.2 t) := measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)
    exact mq (meas_ok hV hH hδ hC F k t)
  refine ⟨_, push hV hS, ?_, fun z hz => ?_⟩
  · rintro ⟨z, e⟩ ⟨hz, q, h1, h2⟩
    choose m hm using fun t => (h1 t).law hk (tval hH hδ hC ⟨z, hz⟩ t)
    exact ⟨hz, fun t => (q t).2.2, m, hm, h2⟩
  · have hv := tallC_valid hH hδ (hC z hz)
    obtain ⟨g', ok, K, m, h1, -, -, h2, h3⟩ := exists_ratio Wid.N11_1Rep.all hk (div_pos hδ Wid.Hh_pos) hv
    have h4 := ae_nice_law hk (div_pos hδ Wid.Hh_pos) hv h1
    have hf : IsFiniteMeasure ((tallC (C z) δ).law k false) := by
      have := Wid.N11_1Rep.finite_records hk.1 (hv.2.2.2.1 false) (tallC (C z) δ).S
      unfold Wid.Comparison.law
      infer_instance
    have h5 : logDensity ((tallC (C z) δ).law k true) ((tallC (C z) δ).law k false) fun e => g (z, e) := by
      rw [tall_law hH hδ (hC z hz) hk true, tall_law hH hδ (hC z hz) hk false]
      exact hd z hz
    rw [← tall_law hH hδ (hC z hz) hk false]
    filter_upwards [h2, h4, density_unique h1 h5] with e e1 e2 e3
    obtain ⟨f1, f2⟩ := h3 e e1
    choose c T hc using e2
    refine ⟨hz, fun t => (c t, T t, ⟨K t e, (f1 t).prob⟩), fun t => ok_of_law hk (tval hH hδ hC ⟨z, hz⟩ t) (f1 t) (hc t), ?_⟩
    rw [e3] at f2
    exact f2

end IGBlueprint.Lib.N11_4Rfc
