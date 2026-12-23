import IGBlueprint.Lib.N11_3Fin
import IGBlueprint.Lib.N11_4Glue
import IGBlueprint.S11Compare

/-! Node 11.4: the single transition inside the proof of lem:stripfactor (IG.tex 6885 uses it).

One stroke, three parts. It opens at a departure box `F` (11.3, departures), runs to an end box
`G` through a slit domain (11.1), and arrives (11.3, arrivals). The record is the pair `(s,m)` of
the crossing `s` of `F` and the middle arc `m` up to the cut at `G`. Its law is bounded above by
`M` times the reference `F.base k ⊗ R`, and below by `1/M` times the reference on any set where
the input has room. `R` is the stroke in the completed domain: it does not see the unobserved
ends. The words do not mention which side carries the input, so both sampling orders use them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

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
  /-- The completed arrival domain, read from the records `(s,m)` alone. -/
  Dref : Curve → Curve → ChordData
  /-- The reference law of the middle record given the crossing `s`. -/
  R : Kernel Curve Curve
  /-- The continuation after `u`. -/
  L₁ : Kernel Curve Curve
  /-- The continuation after `u` and `m`. -/
  L₂ : Kernel (Curve × Curve) Curve
  /-- The middle record read from the continuation. -/
  mrec : Curve → Curve → Curve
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

/-- The law of the central record `(s,m)` of the stroke, restricted to the tests. -/
def law : Measure (Curve × Curve) :=
  ((((T.d.law k).restrict F.startEvent).map fun c => (F.box.toW c, F.box.fromW c)).restrict
    T.good).map fun p => (F.box.crossing p.1, T.mrec p.1 p.2)

/-- The reference: the fixed opening measure on the crossing, then the stroke in the completed
domain. -/
def reference : Measure (Curve × Curve) := F.base k ⊗ₘ T.R

/-- The records at which the input leaves room at both ends. -/
def room (r : Side → ℝ) (δ : ℝ) : Set (Curve × Curve) :=
  {p | F.openRoute T.dep r δ p.1 ∧ G.outer.room (T.Dref p.1 p.2) r δ}

/-- What the labels have to supply. The last two clauses are the domain Markov property at the
first hit of `w` and at the cut near `G`. -/
structure Valid (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) : Prop where
  dep : F.departure T.dep r N B δ H
  dom : T.dep.before.d = T.d
  sfin_d : SFinite (T.d.law k)
  sfin_mid : ∀ u, SFinite ((T.cmp u).law k false)
  meas_rec : Measurable fun p : Curve × Curve => T.mrec p.1 p.2
  meas_rest : Measurable fun p : Curve × Curve => T.rest p.1 p.2
  meas_keep : MeasurableSet T.keep
  meas_E : MeasurableSet {q : (Curve × Curve) × Curve | q.2 ∈ T.E q.1}
  mid : ∀ᵐ u ∂T.front F k, (T.cmp u).valid N B δ ∧ (T.cmp u).law k true = T.R (F.box.crossing u)
  far : ∀ᵐ u ∂T.front F k, ∀ᵐ m ∂(T.cmp u).law k false,
    G.arrival (T.far u m) r N B δ H ∧ (T.far u m).alt.d = T.Dref (F.box.crossing u) m ∧
    (T.L₂ (u, m)).restrict (T.E (u, m)) = G.outer.complete (T.far u m).before.d k
  markov₁ : (((T.d.law k).restrict F.startEvent).map fun c => (F.box.toW c, F.box.fromW c)) =
    T.front F k ⊗ₘ T.L₁
  markov₂ : ∀ᵐ u ∂T.front F k,
    ((T.L₁ u).restrict {c | (u, c) ∈ T.keep}).map (fun c => (T.mrec u c, T.rest u c)) =
      (T.cmp u).law k false ⊗ₘ T.L₂.comap (Prod.mk u) measurable_prodMk_left

end Stroke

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

/-- A point of the box beyond the second line is not on `w`: the launch cut gives `hq`. -/
theorem launch_notMem_w {B : EndBox} (hB : B.valid) {q : Sph}
    (hq : q ∈ B.F '' {z ∈ EndBox.frame | 2 < z.re}) : q ∉ B.w := by
  rintro ⟨z, ⟨hz, hz2⟩, rfl⟩
  obtain ⟨z', ⟨hz', h2⟩, e⟩ := hq
  have := hB.2.1 hz' hz e
  have h3 : 2 < z'.re := h2
  have h4 : z.re = 2 := hz2
  rw [this] at h3
  linarith

/-- The departure half: the law of the crossing is comparable with the fixed opening measure. -/
theorem front_bounds {n : ℕ} (T : Stroke n) (F : BoxData) (k : ℝ) (hF : F.box.valid)
    {r : Side → ℝ} {N : ℕ} {B δ H p M : ℝ} (hd : F.departures k r N B δ H p M)
    (hdep : F.departure T.dep r N B δ H) (hdom : T.dep.before.d = T.d) :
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
    rw [hκ, Kernel.piecewise_apply, if_pos (show c ∈ {c | E T.dep.alt.d c univ ≤ 1} from hc.1)]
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
    {r : Side → ℝ} {N : ℕ} {B δ H : ℝ} (hT : T.Valid F G k r N B δ H)
    (h : Curve × Curve → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ z, h z ∂T.law F k = ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) * T.L₂ (u, m) (T.E (u, m))
      ∂(T.cmp u).law k false ∂T.front F k := by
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

/-- **The single transition.** The constant depends on the two boxes and the bounds, not on the
data of the stroke, hence not on the strip level or the unobserved ends. -/
theorem single_transition (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N n : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F G : BoxData) (hF : F.valid N H)
    (hG : G.valid N H) (hq : F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re}) :
    ∃ M : ℝ, 0 < M ∧ ∀ T : Stroke n, T.Valid F G k r N B δ H →
      IsFiniteMeasure (T.reference F k) ∧
      T.law F k ≤ ENNReal.ofReal M • T.reference F k ∧
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → Z ⊆ T.room F G r δ →
        (T.reference F k).restrict Z ≤ ENNReal.ofReal M • T.law F k := by
  obtain ⟨p₁, M₁, hp₁, hM₁, _, hdep'⟩ :=
    N11_3Fin.n11_3_both k δ B H hk hd hB hH N r hr F hF
  have hdep := hdep' (launch_notMem_w hF.1 hq)
  obtain ⟨p₃, M₃, hp₃, hM₃, harr, _⟩ := N11_3Fin.n11_3_both k δ B H hk hd hB hH N r hr G hG
  obtain ⟨g₃, ok₃, harr₁, _⟩ := harr
  obtain ⟨M₂, g₂, ok₂, _, hM₂, hcmp, _⟩ := IGBlueprint.n11_1 k δ B hk hd hB n N
  set c : ℝ := Real.exp M₁ * Real.exp M₂ * Real.exp M₃ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨max c (c / (p₁ * p₃)), lt_max_of_lt_left hc0, fun T hT => ?_⟩
  obtain ⟨hfin, hup, hlo⟩ := front_bounds T F k hF.1 hdep hT.dep hT.dom
  have := hfin
  have href : IsFiniteMeasure (T.reference F k) := by unfold Stroke.reference; infer_instance
  have hcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hF.1
  -- the two other comparisons, at almost every front
  have mid : ∀ᵐ u ∂T.front F k, ∀ e : Curve → ℝ≥0∞, Measurable e →
      ∫⁻ m, e m ∂T.R (F.box.crossing u) ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ m, e m ∂(T.cmp u).law k false ∧
      ∫⁻ m, e m ∂(T.cmp u).law k false ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ m, e m ∂T.R (F.box.crossing u) := by
    filter_upwards [hT.mid] with u hu e he
    obtain ⟨hlog, _, _, hok, hbd⟩ := hcmp (T.cmp u) hu.1
    have b := lintegral_weight_bounds (M := M₂) hlog (hok.mono fun x hx => hbd x hx) e he
    rw [hu.2] at b
    refine ⟨b.1, ?_⟩
    have := mul_le_mul_right b.2 (ENNReal.ofReal (Real.exp M₂))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul] at this
  have tail : ∀ᵐ u ∂T.front F k, ∀ᵐ m ∂(T.cmp u).law k false,
      T.L₂ (u, m) (T.E (u, m)) ≤ ENNReal.ofReal (Real.exp M₃) ∧
      (G.outer.room (T.Dref (F.box.crossing u) m) r δ →
        ENNReal.ofReal (Real.exp (-M₃) * p₃) ≤ T.L₂ (u, m) (T.E (u, m))) := by
    filter_upwards [hT.far] with u hu
    filter_upwards [hu] with m hm
    obtain ⟨harrival, halt, hres⟩ := hm
    obtain ⟨h1, h2, hlog, hok, hbd⟩ := harr₁ (T.far u m) harrival
    have e0 : T.L₂ (u, m) (T.E (u, m)) =
        G.outer.complete (T.far u m).before.d k univ := by
      rw [← hres, Measure.restrict_apply_univ]
    have b := lintegral_weight_bounds (M := M₃) hlog (hok.mono fun x hx => hbd x hx)
      (fun _ => 1) measurable_const
    rw [lintegral_one, lintegral_one, ← e0] at b
    refine ⟨b.1.trans (mul_le_of_le_one_right' h1), fun hroom => ?_⟩
    rw [← halt] at hroom
    refine le_trans ?_ b.2
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    have hne : G.outer.complete (T.far u m).alt.d k univ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top h1
    calc ENNReal.ofReal p₃
        ≤ ENNReal.ofReal ((G.outer.complete (T.far u m).alt.d k).real univ) :=
          ENNReal.ofReal_le_ofReal (h2 hroom)
      _ = _ := ENNReal.ofReal_toReal hne
  have key : ∀ h : Curve × Curve → ℝ≥0∞, Measurable h →
      ∫⁻ z, h z ∂T.law F k ≤ ENNReal.ofReal c * ∫⁻ z, h z ∂T.reference F k ∧
      ((∀ z, h z ≠ 0 → z ∈ T.room F G r δ) →
        ∫⁻ z, h z ∂T.reference F k ≤ ENNReal.ofReal (c / (p₁ * p₃)) * ∫⁻ z, h z ∂T.law F k) := by
    intro h hh
    set Φ : Curve → ℝ≥0∞ := fun s => ∫⁻ m, h (s, m) ∂T.R s with hΦ
    have Φm : Measurable Φ := Measurable.lintegral_kernel_prod_right' (κ := T.R) hh
    have eref : ∫⁻ z, h z ∂T.reference F k = ∫⁻ s, Φ s ∂F.base k := by
      unfold Stroke.reference
      rw [Measure.lintegral_compProd hh]
    have hs : ∀ u : Curve, Measurable fun m => h (F.box.crossing u, m) := fun u =>
      hh.comp measurable_prodMk_left
    rw [lintegral_law T F G k hF.1 hT h hh, eref]
    constructor
    · have step : ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) * T.L₂ (u, m) (T.E (u, m))
          ∂(T.cmp u).law k false ∂T.front F k ≤
          ∫⁻ u, ENNReal.ofReal (Real.exp M₃) * (ENNReal.ofReal (Real.exp M₂) *
            Φ (F.box.crossing u)) ∂T.front F k := by
        refine lintegral_mono_ae ?_
        filter_upwards [mid, tail] with u hu ht
        refine le_trans (lintegral_mono_ae (g := fun m =>
          ENNReal.ofReal (Real.exp M₃) * h (F.box.crossing u, m)) (ht.mono fun m hm => ?_)) ?_
        · rw [mul_comm]
          exact mul_le_mul_left hm.1 _
        · rw [lintegral_const_mul _ (hs u)]
          exact mul_le_mul_right (hu _ (hs u)).2 _
      refine step.trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (mul_le_mul_right (hup Φ Φm) _) _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [hc]
      ring
    · intro hsupp
      have hΦsupp : ∀ s, Φ s ≠ 0 → F.openRoute T.dep r δ s := by
        intro s hs0
        by_contra hcon
        apply hs0
        have : (fun m => h (s, m)) = 0 := by
          funext m
          by_contra hm
          exact hcon (hsupp (s, m) hm).1
        show lintegral (T.R s) (fun m => h (s, m)) = 0
        rw [this]
        exact lintegral_zero
      set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-M₃) * p₃) with ha
      have step : ∫⁻ u, a * Φ (F.box.crossing u) ∂T.front F k ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) *
            T.L₂ (u, m) (T.E (u, m)) ∂(T.cmp u).law k false ∂T.front F k := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [mid, tail] with u hu ht
        refine (mul_le_mul_right (hu _ (hs u)).1 a).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [← lintegral_const_mul _ (hs u)]
        refine lintegral_mono_ae (ht.mono fun m hm => ?_)
        by_cases h0 : h (F.box.crossing u, m) = 0
        · simp [h0]
        rw [mul_comm]
        exact mul_le_mul_right (hm.2 (hsupp _ h0).2) _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at step
      have low := (mul_le_mul_right (hlo Φ Φm hΦsupp) a).trans step
      set b : ℝ≥0∞ := ENNReal.ofReal (Real.exp M₁ * Real.exp M₃ / (p₁ * p₃)) with hb
      have e1 : b * (a * ENNReal.ofReal (Real.exp (-M₁)) * ENNReal.ofReal p₁) = 1 := by
        rw [ha, hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1
        rw [Real.exp_neg, Real.exp_neg]
        field_simp
      have := mul_le_mul_right low b
      have e2 : b * (a * (ENNReal.ofReal (Real.exp (-M₁)) * (ENNReal.ofReal p₁ *
          ∫⁻ s, Φ s ∂F.base k))) = ∫⁻ s, Φ s ∂F.base k := by
        rw [← mul_assoc (ENNReal.ofReal (Real.exp (-M₁))), ← mul_assoc a,
          ← mul_assoc a (ENNReal.ofReal (Real.exp (-M₁))), ← mul_assoc b, e1, one_mul]
      rw [e2, ← mul_assoc, hb, ← ENNReal.ofReal_mul (by positivity)] at this
      refine this.trans (le_of_eq ?_)
      congr 2
      rw [hc]
      ring
  refine ⟨href, ?_, fun Z hZ hZr => ?_⟩
  · refine Measure.le_iff.2 fun S hS => ?_
    have := (key (S.indicator 1) (measurable_one.indicator hS)).1
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS] at this
    rw [Measure.smul_apply, smul_eq_mul]
    exact this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · refine Measure.le_iff.2 fun S hS => ?_
    have := (key ((S ∩ Z).indicator 1) (measurable_one.indicator (hS.inter hZ))).2 (by
      intro z hz
      exact hZr (mem_of_indicator_ne_zero hz).2)
    rw [lintegral_indicator_one (hS.inter hZ), lintegral_indicator_one (hS.inter hZ)] at this
    rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul]
    exact this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      (measure_mono inter_subset_left))

end IGBlueprint.Lib.N11_4
