import IGBlueprint.Lib.N72_7FinKsiCut

/-!
# Node 72.7, `GridP`: the Markov property at a fixed time

`Sv`: the event of `SurvP`. For a random start `z` which depends on the path up to `a` only, and a fixed start `M` of the
other gap, `cell` bounds the probability of `Sv` for the increments after `a`. The set of starts and paths is a projection of
a Borel set (`null_sv`), so it is null measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE.Sec2.Assembly2 (pastC futC measurable_pastC measurable_futC indepFun_futC_pastC)
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksi.Kgr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_7Fin.Ksi
open IGBlueprint.Lib.ExtMillerWu (cT cD)

/-- The projection of a Borel set is null measurable. -/
theorem null_proj {A B : Type} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    {S : Set (A × B)} (hS : MeasurableSet S) (m : Measure A) [IsFiniteMeasure m] : NullMeasurableSet (Prod.fst '' S) m := by
  let _ := upgradeStandardBorel A
  exact InteractingSLE.analyticSet_nullMeasurableSet (hS.analyticSet_image measurable_fst) m

/-- The event of `SurvP`. -/
def Sv (K η t u z : ℝ) : Set CPath :=
  {f | ∃ U T : ℝ → ℝ, Gaps K u z (fun r => canonBM r f) t U T ∧ η ≤ U t ∧ η ≤ T t}

/-- The time `q`, cut at `t`. -/
def cq (t : ℝ) (q : ℚ) : ℝ := max 0 (min q t)

theorem cq_mem {t : ℝ} (ht : 0 ≤ t) (q : ℚ) : cq t q ∈ Icc 0 t := ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩

/-- A continuous function which vanishes at the cut rational times vanishes. -/
theorem zero_of_cq {t : ℝ} {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 t)) (h0 : ∀ q, h (cq t q) = 0) {s : ℝ} (hs : s ∈ Icc 0 t) : h s = 0 := by
  have ht := hs.1.trans hs.2
  have h1 : Continuous fun x : ℝ => h (max 0 (min x t)) := hc.comp_continuous (by fun_prop) fun x => ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have h2 : (fun x : ℝ => h (max 0 (min x t))) = fun _ => 0 := Rat.denseRange_cast.equalizer h1 continuous_const (funext h0)
  have h3 := congrFun h2 s
  simp only [min_eq_left hs.2, max_eq_right hs.1] at h3
  exact h3

theorem ge_of_cq {t c : ℝ} {h : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 t)) (h0 : ∀ q, c ≤ h (cq t q)) {s : ℝ} (hs : s ∈ Icc 0 t) : c ≤ h s := by
  have := zero_of_cq (h := fun r => min (h r - c) 0) ((hc.sub continuousOn_const).inf continuousOn_const)
    (fun q => min_eq_right (sub_nonneg.2 (h0 q))) hs
  linarith [min_eq_right_iff.1 this]

/-- The coded relation of `Gaps`: starts, path, and the two gaps as paths. -/
def Cod (K η t u : ℝ) : Set ((ℝ × CPath) × (CPath × CPath)) :=
  {p | (∃ n : ℕ, ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ canonBM (cq t q).toNNReal p.2.1 ∧ 1 / ((n : ℝ) + 1) ≤ canonBM (cq t q).toNNReal p.2.2) ∧
    (∀ q : ℚ, canonBM (cq t q).toNNReal p.2.2 = p.1.1 + (∫ r in (0 : ℝ)..cq t q, (crit K + 2) / canonBM r.toNNReal p.2.2) - √K * canonBM (cq t q).toNNReal p.1.2) ∧
    (∀ q : ℚ, canonBM (cq t q).toNNReal p.2.1 = u + (∫ r in (0 : ℝ)..cq t q, (2 / canonBM r.toNNReal p.2.1 - crit K / canonBM r.toNNReal p.2.2)) +
      √K * canonBM (cq t q).toNNReal p.1.2) ∧ η ≤ canonBM t.toNNReal p.2.1 ∧ η ≤ canonBM t.toNNReal p.2.2}

theorem meas_ev : Measurable fun p : CPath × ℝ => canonBM p.2.toNNReal p.1 := by
  have h : Measurable (Function.uncurry fun (s : ℝ≥0) (f : CPath) => canonBM s f) :=
    measurable_uncurry_of_continuous_of_measurable (fun f => continuous_canonBM f) measurable_canonBM
  exact h.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

theorem meas_int {A : Type} [MeasurableSpace A] {F : A × ℝ → ℝ} (hF : Measurable F) (s : ℝ) : Measurable fun x => ∫ r in (0 : ℝ)..s, F (x, r) := by
  simp only [intervalIntegral]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict _)).measurable.sub
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict _)).measurable

theorem measurableSet_setOf_all {A : Type} [MeasurableSpace A] {P : ℚ → A → Prop} (h : ∀ q, MeasurableSet {x | P q x}) : MeasurableSet {x | ∀ q, P q x} := by
  rw [show {x | ∀ q, P q x} = ⋂ q, {x | P q x} from by ext x; simp]
  exact .iInter h

theorem measurableSet_setOf_ex {A : Type} [MeasurableSpace A] {P : ℕ → A → Prop} (h : ∀ q, MeasurableSet {x | P q x}) : MeasurableSet {x | ∃ q, P q x} := by
  rw [show {x | ∃ q, P q x} = ⋃ q, {x | P q x} from by ext x; simp]
  exact .iUnion h

theorem meas_cod (K η t u : ℝ) : MeasurableSet (Cod K η t u) := by
  have e1 : ∀ s : ℝ≥0, Measurable fun p : (ℝ × CPath) × (CPath × CPath) => canonBM s p.2.1 := fun s => (measurable_canonBM s).comp (by fun_prop)
  have e2 : ∀ s : ℝ≥0, Measurable fun p : (ℝ × CPath) × (CPath × CPath) => canonBM s p.2.2 := fun s => (measurable_canonBM s).comp (by fun_prop)
  have e3 : ∀ s : ℝ≥0, Measurable fun p : (ℝ × CPath) × (CPath × CPath) => canonBM s p.1.2 := fun s => (measurable_canonBM s).comp (by fun_prop)
  have j1 : Measurable fun p : ((ℝ × CPath) × (CPath × CPath)) × ℝ => canonBM p.2.toNNReal p.1.2.1 := meas_ev.comp (f := fun p : ((ℝ × CPath) × (CPath × CPath)) × ℝ => (p.1.2.1, p.2)) (by fun_prop)
  have j2 : Measurable fun p : ((ℝ × CPath) × (CPath × CPath)) × ℝ => canonBM p.2.toNNReal p.1.2.2 := meas_ev.comp (f := fun p : ((ℝ × CPath) × (CPath × CPath)) × ℝ => (p.1.2.2, p.2)) (by fun_prop)
  refine MeasurableSet.inter ?_ (.inter ?_ (.inter ?_ (.inter (measurableSet_le measurable_const (e1 _)) (measurableSet_le measurable_const (e2 _)))))
  · refine measurableSet_setOf_ex ?_
    exact fun n => measurableSet_setOf_all fun q => (measurableSet_le measurable_const (e1 _)).inter (measurableSet_le measurable_const (e2 _))
  · refine measurableSet_setOf_all ?_
    exact fun q => measurableSet_eq_fun (e2 _) (((measurable_fst.comp measurable_fst).add
      (meas_int (measurable_const.div j2) _)).sub ((e3 _).const_mul _))
  · refine measurableSet_setOf_all ?_
    exact fun q => measurableSet_eq_fun (e1 _) ((measurable_const.add
      (meas_int ((measurable_const.div j1).sub (measurable_const.div j2)) _)).add ((e3 _).const_mul _))

/-- A continuous function on `[0,t]` as a path. -/
theorem exists_path {t : ℝ} (ht : 0 ≤ t) {X : ℝ → ℝ} (hX : ContinuousOn X (Icc 0 t)) : ∃ g : CPath, ∀ s ∈ Icc 0 t, canonBM s.toNNReal g = X s := by
  refine ⟨⟨fun s => X (max 0 (min (s : ℝ) t)), hX.comp_continuous (by fun_prop) fun x => ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩⟩, fun s hs => ?_⟩
  show X (max 0 (min ((s.toNNReal : ℝ≥0) : ℝ) t)) = X s
  rw [Real.coe_toNNReal _ hs.1, min_eq_left hs.2, max_eq_right hs.1]

theorem cont_path (g : CPath) : Continuous fun s : ℝ => canonBM s.toNNReal g := (continuous_canonBM g).comp continuous_real_toNNReal

theorem cont_prim {t : ℝ} (ht : 0 ≤ t) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 t)) : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, F r) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t) (μ := volume) (f := F)
    (by rw [uIcc_of_le ht]; exact hF.integrableOn_Icc)
  rwa [uIcc_of_le ht] at this

theorem mem_sv_iff {K η t u : ℝ} (ht : 0 ≤ t) (x : ℝ × CPath) : x.2 ∈ Sv K η t u x.1 ↔ x ∈ Prod.fst '' Cod K η t u := by
  constructor
  · rintro ⟨U, T, h, h1, h2⟩
    obtain ⟨g, hg⟩ := exists_path ht h.cU
    obtain ⟨k, hk⟩ := exists_path ht h.cT
    refine ⟨(x, (g, k)), ⟨?_, fun q => ?_, fun q => ?_, ?_, ?_⟩, rfl⟩
    · obtain ⟨a, ha, ha'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht) (h.cU.inf h.cT)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (h.pos a ha).1 (h.pos a ha).2)
      refine ⟨n, fun q => ?_⟩
      have hq := cq_mem ht q
      have h3 : min (U a) (T a) ≤ min (U (cq t q)) (T (cq t q)) := ha' hq
      rw [hg _ hq, hk _ hq]
      exact ⟨hn.le.trans (h3.trans (min_le_left _ _)), hn.le.trans (h3.trans (min_le_right _ _))⟩
    · have hq := cq_mem ht q
      show canonBM _ k = _
      rw [hk _ hq, h.eT _ hq]
      congr 2
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hq.1] at hr
      show _ = (crit K + 2) / canonBM r.toNNReal k
      rw [hk r ⟨hr.1, hr.2.trans hq.2⟩]
    · have hq := cq_mem ht q
      show canonBM _ g = _
      rw [hg _ hq, h.eU _ hq]
      congr 2
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hq.1] at hr
      show _ = 2 / canonBM r.toNNReal g - crit K / canonBM r.toNNReal k
      rw [hk r ⟨hr.1, hr.2.trans hq.2⟩, hg r ⟨hr.1, hr.2.trans hq.2⟩]
    · show η ≤ canonBM _ g
      rw [hg t ⟨ht, le_rfl⟩]; exact h1
    · show η ≤ canonBM _ k
      rw [hk t ⟨ht, le_rfl⟩]; exact h2
  · rintro ⟨⟨y, g, k⟩, ⟨⟨n, hn⟩, h2, h3, h4, h5⟩, rfl⟩
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have p1 : ∀ s ∈ Icc 0 t, 0 < canonBM s.toNNReal g := fun s hs => hp.trans_le (ge_of_cq (cont_path g).continuousOn (fun q => (hn q).1) hs)
    have p2 : ∀ s ∈ Icc 0 t, 0 < canonBM s.toNNReal k := fun s hs => hp.trans_le (ge_of_cq (cont_path k).continuousOn (fun q => (hn q).2) hs)
    have c1 : ContinuousOn (fun r : ℝ => (crit K + 2) / canonBM r.toNNReal k) (Icc 0 t) := continuousOn_const.div (cont_path k).continuousOn fun s hs => (p2 s hs).ne'
    have c2 : ContinuousOn (fun r : ℝ => 2 / canonBM r.toNNReal g - crit K / canonBM r.toNNReal k) (Icc 0 t) :=
      (continuousOn_const.div (cont_path g).continuousOn fun s hs => (p1 s hs).ne').sub
        (continuousOn_const.div (cont_path k).continuousOn fun s hs => (p2 s hs).ne')
    refine ⟨fun s => canonBM s.toNNReal g, fun s => canonBM s.toNNReal k, ⟨(cont_path g).continuousOn, (cont_path k).continuousOn, fun s hs => ⟨p1 s hs, p2 s hs⟩, fun s hs => ?_, fun s hs => ?_⟩, h4, h5⟩
    · have := zero_of_cq (t := t) (h := fun s => canonBM s.toNNReal k - (y.1 + (∫ r in (0 : ℝ)..s, (crit K + 2) / canonBM r.toNNReal k) - √K * canonBM s.toNNReal y.2))
        ((cont_path k).continuousOn.sub ((continuousOn_const.add (cont_prim ht c1)).sub (continuousOn_const.mul (cont_path y.2).continuousOn)))
        (fun q => sub_eq_zero.2 (h2 q)) hs
      exact sub_eq_zero.1 this
    · have := zero_of_cq (t := t) (h := fun s => canonBM s.toNNReal g - (u + (∫ r in (0 : ℝ)..s, (2 / canonBM r.toNNReal g - crit K / canonBM r.toNNReal k)) + √K * canonBM s.toNNReal y.2))
        ((cont_path g).continuousOn.sub ((continuousOn_const.add (cont_prim ht c2)).add (continuousOn_const.mul (cont_path y.2).continuousOn)))
        (fun q => sub_eq_zero.2 (h3 q)) hs
      exact sub_eq_zero.1 this

/-- **The set of starts and paths is null measurable.** -/
theorem null_sv {K η t u : ℝ} (ht : 0 ≤ t) (m : Measure (ℝ × CPath)) [IsFiniteMeasure m] : NullMeasurableSet {x : ℝ × CPath | x.2 ∈ Sv K η t u x.1} m := by
  have := ExtMillerWu.borel_cpath
  rw [show {x : ℝ × CPath | x.2 ∈ Sv K η t u x.1} = Prod.fst '' Cod K η t u from Set.ext fun x => mem_sv_iff ht x]
  exact null_proj (meas_cod K η t u) m

/-- The law of the past with the increments. -/
theorem map_pair {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) (a : ℝ≥0) :
    ν.map (fun f => (pastC a f, futC a f)) = (ν.map (pastC a)).prod ν := by
  have := ExtYuOne.bm_prob hν
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pastC a).aemeasurable (measurable_futC a).aemeasurable).1
    (indepFun_futC_pastC hν.toIsPreBrownianReal a).symm
  rwa [ExtYuOne.map_futC hν a] at h2

/-- **The Markov property for one cell.** -/
theorem cell (hs : SurvP) {K : ℝ} (hK : 4 < K) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) (a : ℝ≥0) {Y : CPath → ℝ} (hY : Measurable Y)
    {E : Set CPath} (hE : MeasurableSet E)
    {M η t : ℝ} (hM : 0 < M) (hη : 0 < η) (ht : 0 ≤ t) {c : ℝ≥0∞} (hc : ∀ z, 0 < z → z ≤ M → ENNReal.ofReal (Fl K M z / Fl K η η) ≤ c) :
    ν {f | (pastC a f ∈ E ∧ Y (pastC a f) ∈ Ioc 0 M) ∧ futC a f ∈ Sv K η t M (Y (pastC a f))} ≤ c * ν {f | pastC a f ∈ E} := by
  have := ExtYuOne.bm_prob hν
  have hm : Measurable fun f => (pastC a f, futC a f) := (measurable_pastC a).prodMk (measurable_futC a)
  have hp : IsProbabilityMeasure (ν.map (pastC a)) := (Measure.isProbabilityMeasure_map_iff (measurable_pastC a).aemeasurable).2 this
  set m := (ν.map (pastC a)).prod ν
  have hy : Measurable fun x : CPath × CPath => (Y x.1, x.2) := (hY.comp measurable_fst).prodMk measurable_snd
  set Q : Set (CPath × CPath) := {x | x.1 ∈ E ∧ Y x.1 ∈ Ioc 0 M} ∩ {x | x.2 ∈ Sv K η t M (Y x.1)}
  have hQ : NullMeasurableSet Q m :=
    (((hE.inter (measurableSet_Ioc.preimage hY)).preimage measurable_fst).nullMeasurableSet).inter
      ((null_sv ht (m.map fun x => (Y x.1, x.2))).preimage ⟨hy, Measure.AbsolutelyContinuous.rfl⟩)
  have e : {f | (pastC a f ∈ E ∧ Y (pastC a f) ∈ Ioc 0 M) ∧ futC a f ∈ Sv K η t M (Y (pastC a f))} = (fun f => (pastC a f, futC a f)) ⁻¹' Q := rfl
  rw [e, ← Measure.map_apply₀ hm.aemeasurable (by rw [map_pair hν a]; exact hQ), map_pair hν a]
  have h1 := hQ.toMeasurable_ae_eq
  have h2 := Measure.ae_ae_of_ae_prod h1
  rw [← measure_toMeasurable, Measure.prod_apply (measurableSet_toMeasurable _ _)]
  refine (lintegral_mono_ae (g := E.indicator fun _ => c) (h2.mono fun z hz' => ?_)).trans (by
    rw [lintegral_indicator_const hE, Measure.map_apply (measurable_pastC a) hE]; rfl)
  have h3 : ν (Prod.mk z ⁻¹' toMeasurable m Q) = ν (Prod.mk z ⁻¹' Q) := measure_congr hz'
  rw [h3]
  by_cases hz : z ∈ E ∧ Y z ∈ Ioc 0 M
  · rw [indicator_of_mem hz.1]
    exact (measure_mono fun g hg => hg.2).trans ((hs K hK ν hν M (Y z) η t hM hz.2.1 hη ht).trans (hc _ hz.2.1 hz.2.2))
  · rw [show Prod.mk z ⁻¹' Q = ∅ from eq_empty_of_forall_notMem fun g hg => hz hg.1, measure_empty]
    exact zero_le

end IGBlueprint.Lib.N72_7Fin.Ksi.Kgr
