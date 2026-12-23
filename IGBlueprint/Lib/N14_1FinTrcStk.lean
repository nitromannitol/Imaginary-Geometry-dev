import IGBlueprint.Lib.N14_1FinTrcDefs
import IGBlueprint.Lib.N11_3Wid
import IGBlueprint.Lib.N11_1Wid
import IGBlueprint.Lib.N11_3FinMea

/-!
# Node 11.4: one stroke, with the wide forms of 11.1 and 11.3

The abstract part of the single transition. It is the argument of `Lib/N11_4Transition.lean` of the shared repository
(`single_transition`, there with `departure`, `arrival`, `Comparison.valid`), with `departure'`, `arrival'`,
`Comparison.valid'`. One stroke starts at a departure box `F`, runs to a box `G` and arrives. The law of its record
`(s, m)` (the crossing `s` of `F`, the arc `m` up to the cut at `G`) is at most `M` times the reference
`F.base k ⊗ₘ T.R`, and at least `1 / M` times it where the input leaves room.

The structure and its integrals. The two bounds are in `N14_1FinTrcStkB.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N14_1FinTrc

open IGBlueprint
open IGBlueprint.Lib.N11_1Wid (Comparison.valid')
open IGBlueprint.Lib.N11_3Wid (departure' arrival' departures' arrivals')

/-- The data of one stroke. `u` is the observed part up to the first hit of `w` of `F`. -/
structure Stroke (n : ℕ) where
  /-- The true domain and boundary values of the stroke. -/
  d : ChordData
  /-- The departure comparison of 11.3. -/
  dep : Comparison 1
  /-- The comparison of 11.1 for the middle: slit domain after `u` against the completed one. -/
  cmp : Curve → Comparison n
  /-- The arrival comparison of 11.3, after `u` and the middle record `m`. -/
  far : Curve → Curve → Comparison 2
  /-- Records `(s,m)` after which the completed arrival domain has room. -/
  Open : Set (Curve × Curve)
  /-- The reference law of the middle record given the crossing `s`. -/
  R : Kernel Curve Curve
  /-- The continuation after `u`. -/
  L₁ : Kernel Curve Curve
  /-- The continuation after `u` and `m`. -/
  L₂ : Kernel (Curve × Curve) Curve
  /-- The middle record read from the continuation. -/
  mrec : Curve → Curve → Curve
  /-- The middle record of `cmp u` in the coordinates of the record, for instance the physical ones. It frees `R` from the choice of the core charts. -/
  ph : Curve → Curve → Curve
  /-- What is left of the continuation after the middle record. -/
  rest : Curve → Curve → Curve
  /-- The test on the middle. -/
  keep : Set (Curve × Curve)
  /-- The test on the last part, after `(u,m)`. -/
  E : Curve × Curve → Set Curve
  finR : IsFiniteKernel R
  fin₁ : IsFiniteKernel L₁
  fin₂ : IsFiniteKernel L₂

attribute [instance] Stroke.finR Stroke.fin₁ Stroke.fin₂

namespace Stroke

variable {n : ℕ} (T : Stroke n) (F G : BoxData) (k : ℝ)

/-- The law of the observed part up to the first hit of `w`. -/
def front : Measure Curve := ((T.d.law k).restrict F.startEvent).map F.box.toW

/-- The tests on the continuation. -/
def good : Set (Curve × Curve) :=
  {p | p ∈ T.keep ∧ T.rest p.1 p.2 ∈ T.E (p.1, T.mrec p.1 p.2)}

/-- The law of the middle record of the comparison `cmp u`, in the coordinates `ph u`. -/
def mid (u : Curve) (t : Bool) : Measure Curve := ((T.cmp u).law k t).map (T.ph u)

/-- The law of the central record `(s,m)` of the stroke, restricted to the tests. -/
def law : Measure (Curve × Curve) :=
  ((((T.d.law k).restrict F.startEvent).map fun c => (F.box.toW c, F.box.fromW c)).restrict
    T.good).map fun p => (F.box.crossing p.1, T.mrec p.1 p.2)

/-- The reference: the fixed opening measure on the crossing, then the stroke in the completed
domain. -/
def reference : Measure (Curve × Curve) := F.base k ⊗ₘ T.R

/-- The records at which the input leaves room at both ends. -/
def room (r : Side → ℝ) (δ : ℝ) : Set (Curve × Curve) :=
  {p | F.openRoute T.dep r δ p.1 ∧ p ∈ T.Open}

/-- What the labels have to supply. The last two clauses are the domain Markov property at the
first hit of `w` and at the cut near `G`. The forces `r` at the departure and `r₂` at the arrival are different in general:
the force of the word at the origin and its total force. -/
structure Valid (r r₂ : Side → ℝ) (N : ℕ) (B δ H : ℝ) : Prop where
  dep : departure' F T.dep r N B δ H
  dom : T.dep.before.d = T.d
  sfin_d : SFinite (T.d.law k)
  sfin_mid : ∀ u, SFinite (T.mid k u false)
  meas_ph : ∀ u, Measurable (T.ph u)
  meas_rec : Measurable fun p : Curve × Curve => T.mrec p.1 p.2
  meas_rest : Measurable fun p : Curve × Curve => T.rest p.1 p.2
  meas_keep : MeasurableSet T.keep
  meas_E : MeasurableSet {q : (Curve × Curve) × Curve | q.2 ∈ T.E q.1}
  mid : ∀ᵐ u ∂T.front F k, Comparison.valid' (T.cmp u) N B δ ∧ T.mid k u true = T.R (F.box.crossing u)
  far : ∀ᵐ u ∂T.front F k, ∀ᵐ m ∂T.mid k u false,
    arrival' G (T.far u m) r₂ N B δ H ∧ ((F.box.crossing u, m) ∈ T.Open → G.outer.room (T.far u m).alt.d r₂ δ) ∧
    (T.L₂ (u, m)).restrict (T.E (u, m)) = G.outer.complete (T.far u m).before.d k
  markov₁ : (((T.d.law k).restrict F.startEvent).map fun c => (F.box.toW c, F.box.fromW c)) =
    T.front F k ⊗ₘ T.L₁
  markov₂ : ∀ᵐ u ∂T.front F k,
    ((T.L₁ u).restrict {c | (u, c) ∈ T.keep}).map (fun c => (T.mrec u c, T.rest u c)) =
      T.mid k u false ⊗ₘ T.L₂.comap (Prod.mk u) measurable_prodMk_left

end Stroke

/-- The joint measure of a kernel is the composition product. -/
theorem joint_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] : joint μ (fun x => κ x) = μ ⊗ₘ κ := by
  unfold joint
  rw [Measure.compProd_eq_comp_prod]
  congr 1
  funext x
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]

/-- Integration of a function of the first coordinate against a tilted product. -/
theorem lintegral_tilt {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (base : Measure X) [SFinite base] (κ : Kernel X Y) [IsSFiniteKernel κ] {g : X × Y → ℝ}
    (hg : Measurable g) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(weight (base ⊗ₘ κ) (Real.exp ∘ g)).map Prod.fst =
      ∫⁻ z, ENNReal.ofReal (Real.exp (g z)) * f z.1 ∂(base ⊗ₘ κ) := by
  rw [lintegral_map hf measurable_fst]
  unfold weight
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rfl

/-- A density between `e^{-M}` and `e^{M}` compares all integrals. -/
theorem lintegral_weight_bounds {X : Type} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    {M : ℝ} {ν : Measure X} (h : logDensity ν μ g) (hb : ∀ᵐ x ∂μ, |g x| ≤ M) (e : X → ℝ≥0∞)
    (he : Measurable e) :
    ∫⁻ x, e x ∂ν ≤ ENNReal.ofReal (Real.exp M) * ∫⁻ x, e x ∂μ ∧
      ENNReal.ofReal (Real.exp (-M)) * ∫⁻ x, e x ∂μ ≤ ∫⁻ x, e x ∂ν := by
  have hg : Measurable g := h.1
  have e1 : ∫⁻ x, e x ∂ν = ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) * e x ∂μ := by
    rw [h.2.2]
    unfold weight
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) he]
    rfl
  rw [e1, ← lintegral_const_mul _ he, ← lintegral_const_mul _ he]
  constructor
  · refine lintegral_mono_ae (hb.mono fun x hx => mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 hx).2)
  · refine lintegral_mono_ae (hb.mono fun x hx => mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 hx).1)

/-- The departure half: the law of the crossing is comparable with the fixed opening measure. -/
theorem front_bounds {n : ℕ} (T : Stroke n) (F : BoxData) (k : ℝ) (hF : F.box.valid)
    {r : Side → ℝ} {N : ℕ} {B δ H p M : ℝ} (hd : departures' F k r N B δ H p M)
    (hdep : departure' F T.dep r N B δ H) (hdom : T.dep.before.d = T.d) :
    IsFiniteMeasure (F.base k) ∧
      (∀ f : Curve → ℝ≥0∞, Measurable f →
        ∫⁻ u, f (F.box.crossing u) ∂T.front F k ≤
          ENNReal.ofReal (Real.exp M) * ∫⁻ s, f s ∂F.base k) ∧
      ∀ f : Curve → ℝ≥0∞, Measurable f → (∀ s, f s ≠ 0 → F.openRoute T.dep r δ s) →
        ENNReal.ofReal (Real.exp (-M)) * (ENNReal.ofReal p * ∫⁻ s, f s ∂F.base k) ≤
          ∫⁻ u, f (F.box.crossing u) ∂T.front F k := by
  obtain ⟨hfin, E, g, ok, hA, _⟩ := hd
  obtain ⟨mE, mg, hbase, hamb, hg, hres⟩ := hA T.dep hdep
  have := hfin
  set base := F.base k with hbase_def
  set κ₀ : Kernel Curve OutsideAux := ⟨E T.dep.alt.d, mE⟩ with hκ₀
  have hS : MeasurableSet {c | E T.dep.alt.d c univ ≤ 1} :=
    measurableSet_le (κ₀.measurable_coe MeasurableSet.univ) measurable_const
  set κ : Kernel Curve OutsideAux := Kernel.piecewise hS κ₀ 0 with hκ
  have : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun c => ?_⟩⟩
    rw [hκ, Kernel.piecewise_apply]
    split_ifs with h
    · exact h
    · simp
  have hκae : ∀ᵐ c ∂base, κ c = E T.dep.alt.d c := by
    filter_upwards [hbase] with c hc
    rw [hκ, Kernel.piecewise_apply, ite_eq_left (show c ∈ {c | E T.dep.alt.d c univ ≤ 1} from hc.1)]
    rfl
  have hambient : F.ambient k T.dep E = base ⊗ₘ κ := by
    unfold BoxData.ambient
    rw [← joint_eq]
    unfold IGBlueprint.joint
    refine Measure.bind_congr_right ?_
    filter_upwards [hκae] with c hc
    rw [hc]
  rw [hambient] at hamb hres
  set ν := weight (base ⊗ₘ κ) (Real.exp ∘ g T.dep) with hν
  have hfront : T.front F k = ν.map BoxData.frontOf := by
    unfold Stroke.front
    rw [hres.1, hdom]
  have hνac : ν ≪ base ⊗ₘ κ := withDensity_absolutelyContinuous _ _
  have hcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hF
  have push : ∀ f : Curve → ℝ≥0∞, Measurable f →
      ∫⁻ u, f (F.box.crossing u) ∂T.front F k =
        ∫⁻ z, ENNReal.ofReal (Real.exp (g T.dep z)) * f z.1 ∂(base ⊗ₘ κ) := by
    intro f hf
    have e1 : ∫⁻ u, f (F.box.crossing u) ∂T.front F k = ∫⁻ x, f x ∂ν.map Prod.fst := by
      have e2 : ∫⁻ u, f (F.box.crossing u) ∂ν.map BoxData.frontOf =
          ∫⁻ z, f (F.box.crossing (BoxData.frontOf z)) ∂ν :=
        lintegral_map (f := fun u => f (F.box.crossing u)) (hf.comp hcr) N11_3Fin.meas_frontOf
      rw [hfront, e2, lintegral_map hf measurable_fst]
      refine lintegral_congr_ae ?_
      filter_upwards [hνac.ae_le hamb] with z hz
      rw [hz.2.2.1]
    rw [e1]
    exact lintegral_tilt base κ mg hf
  have total : ∀ f : Curve → ℝ≥0∞, Measurable f →
      ∫⁻ z, f z.1 ∂(base ⊗ₘ κ) = ∫⁻ c, f c * κ c univ ∂base := by
    intro f hf
    rw [Measure.lintegral_compProd (f := fun z => f z.1) (hf.comp measurable_fst)]
    simp only [lintegral_const]
  refine ⟨hfin, fun f hf => ?_, fun f hf hsupp => ?_⟩
  · have h1 : ∫⁻ z, ENNReal.ofReal (Real.exp (g T.dep z)) * f z.1 ∂(base ⊗ₘ κ) ≤
        ENNReal.ofReal (Real.exp M) * ∫⁻ z, f z.1 ∂(base ⊗ₘ κ) := by
      rw [← lintegral_const_mul _ (show Measurable fun z : Curve × OutsideAux => f z.1 from
        hf.comp measurable_fst)]
      refine lintegral_mono_ae (hamb.mono fun z hz => mul_le_mul_left ?_ _)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (hg z hz.1)).2)
    rw [push f hf]
    refine h1.trans (mul_le_mul_right ?_ _)
    rw [total f hf]
    refine lintegral_mono_ae ?_
    filter_upwards [hκae, hbase] with c hc hb
    rw [hc]
    exact mul_le_of_le_one_right' hb.1
  · have h1 : ENNReal.ofReal (Real.exp (-M)) * ∫⁻ z, f z.1 ∂(base ⊗ₘ κ) ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (g T.dep z)) * f z.1 ∂(base ⊗ₘ κ) := by
      rw [← lintegral_const_mul _ (show Measurable fun z : Curve × OutsideAux => f z.1 from
        hf.comp measurable_fst)]
      refine lintegral_mono_ae (hamb.mono fun z hz => mul_le_mul_left ?_ _)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (hg z hz.1)).1)
    rw [push f hf]
    refine le_trans (mul_le_mul_right ?_ _) h1
    rw [total f hf, ← lintegral_const_mul _ hf]
    refine lintegral_mono_ae ?_
    filter_upwards [hκae, hbase] with c hc hb
    by_cases h0 : f c = 0
    · simp [h0]
    rw [hc, mul_comm]
    refine mul_le_mul_right ?_ _
    have := hb.2 (hsupp c h0)
    have hne : E T.dep.alt.d c univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hb.1
    calc ENNReal.ofReal p ≤ ENNReal.ofReal ((E T.dep.alt.d c).real univ) :=
          ENNReal.ofReal_le_ofReal this
      _ = E T.dep.alt.d c univ := ENNReal.ofReal_toReal hne

/-- The law of the record as an iterated integral: front, middle, and the mass of the tail. -/
theorem lintegral_law {n : ℕ} (T : Stroke n) (F G : BoxData) (k : ℝ) (hF : F.box.valid)
    {r r₂ : Side → ℝ} {N : ℕ} {B δ H : ℝ} (hT : T.Valid F G k r r₂ N B δ H)
    (h : Curve × Curve → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ z, h z ∂T.law F k = ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) * T.L₂ (u, m) (T.E (u, m))
      ∂T.mid k u false ∂T.front F k := by
  have hcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hF
  have hrec := hT.meas_rec
  have hgood : MeasurableSet T.good := by
    refine hT.meas_keep.inter ?_
    exact hT.meas_E.preimage (show Measurable fun p : Curve × Curve =>
      ((p.1, T.mrec p.1 p.2), T.rest p.1 p.2) from
      (measurable_fst.prodMk hrec).prodMk hT.meas_rest)
  have hpair : Measurable fun p : Curve × Curve => h (F.box.crossing p.1, T.mrec p.1 p.2) :=
    hh.comp ((hcr.comp measurable_fst).prodMk hrec)
  have hm : Measurable fun p : Curve × Curve => (F.box.crossing p.1, T.mrec p.1 p.2) :=
    (hcr.comp measurable_fst).prodMk hrec
  have := hT.sfin_d
  have : SFinite (T.front F k) := by unfold Stroke.front; infer_instance
  unfold Stroke.law
  rw [lintegral_map hh hm, hT.markov₁,
    ← lintegral_indicator hgood, Measure.lintegral_compProd (hpair.indicator hgood)]
  refine lintegral_congr_ae ?_
  filter_upwards [hT.markov₂] with u hu
  have := hT.sfin_mid u
  have hmu : Measurable fun c => (T.mrec u c, T.rest u c) :=
    (hrec.comp measurable_prodMk_left).prodMk (hT.meas_rest.comp measurable_prodMk_left)
  have hkeep : MeasurableSet {c | (u, c) ∈ T.keep} := hT.meas_keep.preimage measurable_prodMk_left
  set V : Set (Curve × Curve) := {q | q.2 ∈ T.E (u, q.1)} with hV
  have hVm : MeasurableSet V :=
    hT.meas_E.preimage (show Measurable fun q : Curve × Curve => ((u, q.1), q.2) by fun_prop)
  set φ : Curve × Curve → ℝ≥0∞ := V.indicator fun q => h (F.box.crossing u, q.1) with hφ
  have φm : Measurable φ :=
    (hh.comp (measurable_const.prodMk measurable_fst)).indicator hVm
  have e1 : ∫⁻ c, T.good.indicator (fun p => h (F.box.crossing p.1, T.mrec p.1 p.2)) (u, c)
      ∂T.L₁ u = ∫⁻ q, φ q ∂((T.L₁ u).restrict {c | (u, c) ∈ T.keep}).map
        (fun c => (T.mrec u c, T.rest u c)) := by
    rw [lintegral_map φm hmu, ← lintegral_indicator hkeep]
    refine lintegral_congr fun c => ?_
    by_cases hk : (u, c) ∈ T.keep
    · rw [indicator_of_mem (show c ∈ {c | (u, c) ∈ T.keep} from hk)]
      by_cases hv : T.rest u c ∈ T.E (u, T.mrec u c)
      · rw [indicator_of_mem (show (u, c) ∈ T.good from ⟨hk, hv⟩), hφ,
          indicator_of_mem (show (T.mrec u c, T.rest u c) ∈ V from hv)]
      · rw [indicator_of_notMem (show (u, c) ∉ T.good from fun x => hv x.2), hφ,
          indicator_of_notMem (show (T.mrec u c, T.rest u c) ∉ V from hv)]
    · rw [indicator_of_notMem (show c ∉ {c | (u, c) ∈ T.keep} from hk),
        indicator_of_notMem (show (u, c) ∉ T.good from fun x => hk x.1)]
  rw [e1, hu, Measure.lintegral_compProd φm]
  refine lintegral_congr fun m => ?_
  rw [Kernel.comap_apply]
  have e2 : (fun t => φ (m, t)) =
      (T.E (u, m)).indicator fun _ => h (F.box.crossing u, m) := by
    funext t
    by_cases ht : t ∈ T.E (u, m)
    · rw [indicator_of_mem ht, hφ, indicator_of_mem (show (m, t) ∈ V from ht)]
    · rw [indicator_of_notMem ht, hφ, indicator_of_notMem (show (m, t) ∉ V from ht)]
  have hEm : MeasurableSet (T.E (u, m)) :=
    hT.meas_E.preimage (show Measurable fun t : Curve => ((u, m), t) from measurable_prodMk_left)
  rw [e2, lintegral_indicator_const hEm]

end IGBlueprint.Lib.N14_1FinTrc
