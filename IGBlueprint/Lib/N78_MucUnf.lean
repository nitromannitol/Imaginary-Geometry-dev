import IGBlueprint.Lib.N78_CcdFinOrm
import IGBlueprint.Lib.N78_MucRef
import IGBlueprint.Geometry

/-!
# Node 78.1: codes for functions on the half plane, and limits at an edge

`HO` is the open half plane, `Cf`, `Cr`, `Ch` the continuous functions on it with values in `ℂ`, `ℝ`, `HO`. `all_imp`: a test "`0 < a ω t → b ω t ≤ 0`
for all `t`" is an event. `hol_meas`, `lift_meas`: "holomorphic" and "`α` is an argument of `Φ'`" are events. `unif`, `unif_iff`: limits at all points
of a real interval are uniform.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (H)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)
open IGBlueprint.Lib.N78_CcdFin (sigma_open)

namespace IGBlueprint.Lib.N78_Muc

/-- The open half plane as a space. -/
abbrev HO := {z : ℂ // z ∈ H}
abbrev Cf := C(HO, ℂ)
abbrev Cr := C(HO, ℝ)
abbrev Ch := C(HO, HO)

scoped instance ho_lc : LocallyCompactSpace HO := H_isOpen.locallyCompactSpace
scoped instance ho_sigma : SigmaCompactSpace HO := sigma_open (U := H) H_isOpen
scoped instance ho_ne : Nonempty HO := ⟨⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩⟩
scoped instance ho_pol : PolishSpace HO := H_isOpen.polishSpace
scoped instance : MeasurableSpace Cf := borel _
scoped instance : BorelSpace Cf := ⟨rfl⟩
scoped instance : MeasurableSpace Cr := borel _
scoped instance : BorelSpace Cr := ⟨rfl⟩
scoped instance : MeasurableSpace Ch := borel _
scoped instance : BorelSpace Ch := ⟨rfl⟩

theorem cf_std : StandardBorelSpace Cf := by
  have : PolishSpace Cf := LQGMetric.polishSpace_continuousMap _ _
  infer_instance
theorem cr_std : StandardBorelSpace Cr := by
  have : PolishSpace Cr := LQGMetric.polishSpace_continuousMap _ _
  infer_instance
theorem ch_std : StandardBorelSpace Ch := by
  have : PolishSpace Ch := LQGMetric.polishSpace_continuousMap _ _
  infer_instance

/-- The function on `ℂ` of a code. -/
def fx {Y : Type*} [TopologicalSpace Y] [Zero Y] (Φ : C(HO, Y)) (z : ℂ) : Y := by
  classical exact if h : z ∈ H then Φ ⟨z, h⟩ else 0

theorem fx_eq {Y : Type*} [TopologicalSpace Y] [Zero Y] (Φ : C(HO, Y)) (z : HO) : fx Φ z.1 = Φ z := dite_eq_left z.2

theorem fx_mem {Y : Type*} [TopologicalSpace Y] [Zero Y] (Φ : C(HO, Y)) {z : ℂ} (hz : z ∈ H) : fx Φ z = Φ ⟨z, hz⟩ := dite_eq_left hz

theorem fx_cont {Y : Type*} [TopologicalSpace Y] [Zero Y] (Φ : C(HO, Y)) : ContinuousOn (fx Φ) H := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert Φ.continuous using 1
  ext z; exact fx_eq Φ z

/-- The code of a function which is continuous on the half plane. -/
theorem fx_ex {Y : Type*} [TopologicalSpace Y] [Zero Y] {f : ℂ → Y} (hf : ContinuousOn f H) : ∃ Φ : C(HO, Y), ∀ z ∈ H, fx Φ z = f z :=
  ⟨⟨H.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩, fun _ hz => fx_mem _ hz⟩

section Tests

variable {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T]

theorem all_imp [TopologicalSpace.SeparableSpace T] {a b : Ω → T → ℝ} (ha : ∀ ω, Continuous (a ω)) (hb : ∀ ω, Continuous (b ω))
    (ha' : ∀ t, Measurable fun ω => a ω t) (hb' : ∀ t, Measurable fun ω => b ω t) : MeasurableSet {ω | ∀ t, 0 < a ω t → b ω t ≤ 0} := by
  have e : {ω | ∀ t, 0 < a ω t → b ω t ≤ 0} = {ω | ∀ t, min (a ω t) (b ω t) ≤ 0} := by
    ext ω
    refine forall_congr' fun t => ?_
    rw [min_le_iff, imp_iff_not_or, not_lt]
  rw [e]
  exact all_le (fun ω => (ha ω).min (hb ω)) fun t => (ha' t).min (hb' t)

theorem cev {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace C(HO, Y)] [BorelSpace C(HO, Y)] {Φ : Ω → C(HO, Y)}
    (h : Measurable Φ) (z : HO) : Measurable fun ω => Φ ω z := (continuous_eval_const z).measurable.comp h

theorem cev2 {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] {Φ : Ω → C(HO, Y)}
    [MeasurableSpace C(HO, Y)] [BorelSpace C(HO, Y)] (h : Measurable Φ) {z : Ω → HO} (hz : Measurable z) : Measurable fun ω => Φ ω (z ω) := by
  have h1 : Measurable fun x : HO × Ω => Φ x.2 x.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (z : HO) ω => Φ ω z) (fun ω => (Φ ω).continuous) fun z => cev h z
  exact h1.comp (hz.prodMk measurable_id)

end Tests

/-! ### Holomorphic codes -/

theorem hol_closed : IsClosed {Φ : Cf | DifferentiableOn ℂ (fx Φ) H} := by
  refine isClosed_of_closure_subset fun g hg => ?_
  have hne : (𝓝[{Φ : Cf | DifferentiableOn ℂ (fx Φ) H}] g).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hg
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := 𝓝[{Φ : Cf | DifferentiableOn ℂ (fx Φ) H}] g) (F := fun f : Cf => fx f) ?_
    (by filter_upwards [self_mem_nhdsWithin] with f hf using hf) H_isOpen
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have h1 : Tendsto (fun y : Cf × ℂ => fx y.1 y.2) (𝓝[{Φ : Cf | DifferentiableOn ℂ (fx Φ) H}] g ×ˢ 𝓝[H] z) (𝓝 (fx g z)) := by
    have h2 : Tendsto (fun y : Cf × HO => y.1 y.2) (𝓝 g ×ˢ 𝓝 ⟨z, hz⟩) (𝓝 (fx g z)) := by
      rw [fx_mem g hz, ← nhds_prod_eq]
      exact (ContinuousEval.continuous_eval (F := Cf)).tendsto (g, (⟨z, hz⟩ : HO))
    have h3 : 𝓝[H] z = map ((↑) : HO → ℂ) (𝓝 ⟨z, hz⟩) := (map_nhds_subtype_val (s := H) ⟨z, hz⟩).symm
    rw [h3]
    have h4 : 𝓝 g ×ˢ map ((↑) : HO → ℂ) (𝓝 ⟨z, hz⟩) = map (Prod.map id ((↑) : HO → ℂ)) (𝓝 g ×ˢ 𝓝 (⟨z, hz⟩ : HO)) := by
      rw [← Filter.prod_map_map_eq', Filter.map_id]
    refine Tendsto.mono_left ?_ (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    rw [h4, tendsto_map'_iff]
    refine h2.congr fun y => ?_
    exact (fx_eq y.1 y.2).symm
  have h5 : Tendsto (fun y : Cf × ℂ => fx g y.2) (𝓝[{Φ : Cf | DifferentiableOn ℂ (fx Φ) H}] g ×ˢ 𝓝[H] z) (𝓝 (fx g z)) :=
    ((fx_cont g) z hz).tendsto.comp tendsto_snd
  exact (h5.prodMk_nhds h1).mono_right (nhds_le_uniformity _)

/-- Shifting up. -/
def up (z : HO) (n : ℕ) : HO := ⟨z.1 + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I, by
  have h : (0 : ℝ) < z.1.im := z.2
  show (0 : ℝ) < (z.1 + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I).im
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  linarith⟩

/-- The derivative read on codes. -/
def dv (Φ : Cf) (z : HO) : ℂ := limUnder atTop fun n : ℕ => (Φ (up z n) - Φ z) / ((1 / ((n : ℝ) + 1) : ℝ) * Complex.I)

theorem dv_eq {Φ : Cf} (h : DifferentiableOn ℂ (fx Φ) H) (z : HO) : dv Φ z = deriv (fx Φ) z.1 := by
  have h1 : HasDerivAt (fx Φ) (deriv (fx Φ) z.1) z.1 := (h.differentiableAt (H_isOpen.mem_nhds z.2)).hasDerivAt
  have h2 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this.mul_const Complex.I
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 this.ne') Complex.I_ne_zero
  refine Tendsto.limUnder_eq ((hasDerivAt_iff_tendsto_slope_zero.1 h1).comp h2 |>.congr fun n => ?_)
  show _ • (fx Φ (z.1 + _) - fx Φ z.1) = _
  rw [fx_eq, show z.1 + _ = (up z n).1 from rfl, fx_eq, smul_eq_mul, div_eq_inv_mul]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem dv_meas {Φ : Ω → Cf} (h : Measurable Φ) (z : HO) : Measurable fun ω => dv (Φ ω) z :=
  measurable_limUnder fun n => ((cev h _).sub (cev h z)).div_const _

theorem hol_meas {Φ : Ω → Cf} (h : Measurable Φ) : MeasurableSet {ω | DifferentiableOn ℂ (fx (Φ ω)) H} := h hol_closed.measurableSet

theorem inj_iff {Φ : Cf} : InjOn (fx Φ) H ↔ ∀ z : {z : HO × HO // z.1 ≠ z.2}, 0 < dist (Φ z.1.1) (Φ z.1.2) := by
  constructor
  · rintro h ⟨⟨z, w⟩, hzw⟩
    refine dist_pos.2 fun e => hzw (Subtype.ext (h z.2 w.2 ?_))
    rw [fx_eq, fx_eq]; exact e
  · intro h z hz w hw e
    by_contra hn
    rw [fx_mem _ hz, fx_mem _ hw] at e
    exact dist_pos.1 (h ⟨(⟨z, hz⟩, ⟨w, hw⟩), fun h' => hn (congrArg Subtype.val h')⟩) e

theorem inj_meas {Φ : Ω → Cf} (h : Measurable Φ) : MeasurableSet {ω | InjOn (fx (Φ ω)) H} := by
  have s1 : SigmaCompactSpace {z : HO × HO // z.1 ≠ z.2} := sigma_open (isOpen_ne_fun continuous_fst continuous_snd)
  simp only [inj_iff]
  exact all_pos (fun ω => by fun_prop) fun z => (cev h _).dist (cev h _)

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

/-- For a univalent code the argument may be tested at the points of a dense sequence. -/
theorem lift_iff {Φ : Cf} (h : DifferentiableOn ℂ (fx Φ) H) (hi : InjOn (fx Φ) H) (α : Cr) :
    Lift H (fx Φ) (fx α) ↔ ∀ n, dv Φ (TopologicalSpace.denseSeq HO n) = (‖dv Φ (TopologicalSpace.denseSeq HO n)‖ : ℂ) * cis (α (TopologicalSpace.denseSeq HO n)) := by
  have hd : ContinuousOn (deriv (fx Φ)) H := (h.deriv H_isOpen).continuousOn
  have hd' : Continuous fun z : HO => deriv (fx Φ) z.1 := continuousOn_iff_continuous_domRestrict.1 hd
  constructor
  · intro hl n
    have := (hl.2 _ (TopologicalSpace.denseSeq HO n).2).2
    rwa [fx_eq, ← dv_eq h] at this
  · intro hl
    have hcl : IsClosed {z : HO | deriv (fx Φ) z.1 = (‖deriv (fx Φ) z.1‖ : ℂ) * cis (α z)} :=
      isClosed_eq hd' ((Complex.continuous_ofReal.comp hd'.norm).mul (cis_cont.comp α.continuous))
    have hall : ∀ z : HO, deriv (fx Φ) z.1 = (‖deriv (fx Φ) z.1‖ : ℂ) * cis (α z) := fun z =>
      hcl.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; have := hl n; rwa [dv_eq h] at this) (TopologicalSpace.denseRange_denseSeq HO z)
    exact ⟨fx_cont α, fun z hz => ⟨QuantumZipper.CA.deriv_ne_zero_of_injOn H_isOpen h hi hz, by rw [fx_mem α hz]; exact hall ⟨z, hz⟩⟩⟩

theorem lift_meas {Φ : Ω → Cf} (h : Measurable Φ) {α : Ω → Cr} (hα : Measurable α) :
    MeasurableSet {ω | (DifferentiableOn ℂ (fx (Φ ω)) H ∧ InjOn (fx (Φ ω)) H) ∧ Lift H (fx (Φ ω)) (fx (α ω))} := by
  have e : {ω | (DifferentiableOn ℂ (fx (Φ ω)) H ∧ InjOn (fx (Φ ω)) H) ∧ Lift H (fx (Φ ω)) (fx (α ω))} =
      ({ω | DifferentiableOn ℂ (fx (Φ ω)) H} ∩ {ω | InjOn (fx (Φ ω)) H}) ∩ ⋂ n, {ω | dv (Φ ω) (TopologicalSpace.denseSeq HO n) =
        (‖dv (Φ ω) (TopologicalSpace.denseSeq HO n)‖ : ℂ) * cis (α ω (TopologicalSpace.denseSeq HO n))} := by
    ext ω
    simp only [mem_inter_iff, mem_iInter]
    exact and_congr_right fun h' => lift_iff h'.1 h'.2 _
  rw [e]
  exact ((hol_meas h).inter (inj_meas h)).inter (.iInter fun n => measurableSet_eq_fun (dv_meas h _)
    ((Complex.measurable_ofReal.comp (dv_meas h _).norm).mul (cis_cont.measurable.comp (cev hα _))))

/-! ### Limits at the points of a real interval -/

/-- Limits at all points of a compact interval are uniform. -/
theorem unif {g : ℂ → ℝ} {c a b : ℝ} (h : ∀ x ∈ Icc a b, Tendsto g (𝓝[H] (x : ℂ)) (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ z ∈ H, z.re ∈ Icc a b → z.im < 1 / ((n : ℝ) + 1) → |g z - c| < ε := by
  have hS : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc a b) := isCompact_Icc.image Complex.continuous_ofReal
  have h1 : ∀ᶠ z in 𝓝ˢ ((fun x : ℝ => (x : ℂ)) '' Icc a b), z ∈ H → |g z - c| < ε := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have := (Metric.tendsto_nhds.1 (h x hx)) ε hε
    exact eventually_nhdsWithin_iff.1 this
  obtain ⟨δ, hδ, hδ'⟩ := hS.exists_thickening_subset_open isOpen_interior (subset_interior_iff_mem_nhdsSet.2 h1)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun z hz hr hi => interior_subset (hδ' (Metric.mem_thickening_iff.2 ⟨_, ⟨z.re, hr, rfl⟩, ?_⟩)) hz⟩
  have hz' : (0 : ℝ) < z.im := hz
  rw [dist_eq_norm, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hz'.le]
  linarith

/-- Points near an open condition on the line, by rational intervals. -/
theorem ev_rat {P : ℝ → Prop} {x : ℝ} (h : ∀ᶠ ξ in 𝓝 x, P ξ) : ∃ a b : ℚ, (a : ℝ) < x ∧ x < b ∧ ∀ ξ ∈ Icc (a : ℝ) b, P ξ := by
  obtain ⟨l, u, hx, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hx.1
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn hx.2
  exact ⟨a, b, ha', hb, fun ξ hξ => hs ⟨ha.trans_le hξ.1, hξ.2.trans_lt hb'⟩⟩

/-- The uniform form of "the limit is `c` at every point `x` with `Q x` near which `P` holds"; `Q` is an open condition. -/
def Ulim (P Q : ℝ → Prop) (g : HO → ℝ) (c : ℝ) : Prop :=
  ∀ a b : ℚ, (∀ ξ ∈ Icc (a : ℝ) b, P ξ ∧ Q ξ) → ∀ j k : ℕ, ∃ n : ℕ, ∀ z : HO,
    0 < min (1 / ((n : ℝ) + 1) - z.1.im) (min (z.1.re - (a + 1 / ((j : ℝ) + 1))) (b - 1 / ((j : ℝ) + 1) - z.1.re)) → |g z - c| - 1 / ((k : ℝ) + 1) ≤ 0

theorem ulim_iff {P Q : ℝ → Prop} (hQ : ∀ x, Q x → ∀ᶠ ξ in 𝓝 x, Q ξ) {g : ℂ → ℝ} {c : ℝ} :
    Ulim P Q (fun z => g z.1) c ↔ ∀ x : ℝ, Q x → (∀ᶠ ξ in 𝓝 x, P ξ) → Tendsto g (𝓝[H] (x : ℂ)) (𝓝 c) := by
  constructor
  · intro h x hx hP
    obtain ⟨a, b, ha, hb, hs⟩ := ev_rat (hP.and (hQ x hx))
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < min (x - a) (b - x) from lt_min (by linarith) (by linarith))
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h a b hs j k
    have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have o : IsOpen {z : ℂ | 0 < min (1 / ((n : ℝ) + 1) - z.im) (min (z.re - (a + 1 / ((j : ℝ) + 1))) (b - 1 / ((j : ℝ) + 1) - z.re))} :=
      isOpen_lt continuous_const (by fun_prop)
    have hx' : (x : ℂ) ∈ {z : ℂ | 0 < min (1 / ((n : ℝ) + 1) - z.im) (min (z.re - (a + 1 / ((j : ℝ) + 1))) (b - 1 / ((j : ℝ) + 1) - z.re))} := by
      have h1 := lt_min_iff.1 hj
      simp only [mem_ofPred_eq, Complex.ofReal_im, Complex.ofReal_re, sub_zero, lt_min_iff]
      exact ⟨hn0, by linarith [h1.1], by linarith [h1.2]⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds hx'), self_mem_nhdsWithin] with z h1 h2
    have := hn ⟨z, h2⟩ h1
    rw [Real.dist_eq]; linarith
  · intro h a b hs j k
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h1 : ∀ x ∈ Icc ((a : ℝ) + 1 / ((j : ℝ) + 1)) (b - 1 / ((j : ℝ) + 1)), Tendsto g (𝓝[H] (x : ℂ)) (𝓝 c) := fun x hx =>
      h x (hs x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2 (by
        filter_upwards [Ioo_mem_nhds (show (a : ℝ) < x by linarith [hx.1]) (show x < b by linarith [hx.2])] with ξ hξ using (hs ξ ⟨hξ.1.le, hξ.2.le⟩).1)
    obtain ⟨n, hn⟩ := unif h1 (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    refine ⟨n, fun z hz => ?_⟩
    simp only [lt_min_iff] at hz
    linarith [hn z.1 z.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ (by linarith [hz.1])]

theorem ulim_meas {P Q : Ω → ℝ → Prop} (hP : ∀ a b : ℚ, MeasurableSet {ω | ∀ ξ ∈ Icc (a : ℝ) b, P ω ξ ∧ Q ω ξ}) {g : Ω → HO → ℝ} (hg : ∀ ω, Continuous (g ω))
    (hg' : ∀ z, Measurable fun ω => g ω z) (c : ℝ) : MeasurableSet {ω | Ulim (P ω) (Q ω) (g ω) c} := by
  refine measurableSet_setOfPred.2 (.forall fun a => .forall fun b => .imp (measurableSet_setOfPred.1 (hP a b)) (.forall fun j => .forall fun k => .exists fun n =>
    measurableSet_setOfPred.1 (all_imp (fun ω => ?_) (fun ω => ?_) (fun z => measurable_const) fun z => ?_)))
  · fun_prop
  · exact ((hg ω).sub continuous_const).abs.sub continuous_const
  · exact (_root_.continuous_abs.measurable.comp ((hg' z).sub_const _)).sub_const _

end IGBlueprint.Lib.N78_Muc
