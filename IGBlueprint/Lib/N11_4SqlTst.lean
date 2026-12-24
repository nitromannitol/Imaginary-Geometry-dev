import IGBlueprint.Lib.N11_4SqlChr
import IGBlueprint.Lib.N11_4SqlArc
import IGBlueprint.Lib.N77_3FinFac

/-! # Node 11.4, the gates of a walk: the Borel choice (3), a good gate is a Borel condition

`good_meas`: on the pairs of simple arcs whose face at the base point has a chart, `Good` for a fixed gate `γ` of the half plane, read in this chart, is a
Borel condition. For which lengths the gate is conformal depends on `γ` only, since the chart has a holomorphic inverse (`conf_one`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sql
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Scw (long)
open IGBlueprint.Lib.N11_4 (rectA isOpen_rectA stretch_rectA rCenter_rectA)
open IGBlueprint.Lib.N11_4Tch (dst dst_nonneg dst_cont dst_zero meas_zero)
open IGBlueprint.Lib.N11_4Tfd (Hol hol_of HH HH_open pt_value rat rat_meas str_c)
open IGBlueprint.Lib.N11_4BorelChart (region)

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

variable {α : Type} [MeasurableSpace α]

/-! ## The cut -/

theorem trace_closed (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

theorem trace_meas {c : α → Curve} (hc : Measurable c) {V : Set Sph} (hV : IsOpen V) : MeasurableSet {a | ((c a).trace ∩ V).Nonempty} := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have e : {a | ((c a).trace ∩ V).Nonempty} = ⋃ u ∈ S, {a | (c a).run u ∈ V} := by
    ext a
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have ho : IsOpen {u : unitInterval | (c a).run u ∈ V} := hV.preimage ((N17_2Window.continuous_run _).comp continuous_subtype_val)
      obtain ⟨v, hv, hvS⟩ := hd.inter_open_nonempty _ ho ⟨⟨u, hu⟩, h⟩
      exact ⟨v, hvS, hv⟩
    · rintro ⟨u, -, h⟩
      exact ⟨_, ⟨u, u.2, rfl⟩, h⟩
  rw [e]
  exact .biUnion hS fun u _ => (N11_4Tch.meas_run hc u) hV.measurableSet

theorem fix_closed {N C : Set Sph} (hN : IsClosed N) (hC : IsClosed C) : IsClosed (halfᶜ ∪ N ∪ C) := (N1_1.isOpen_half.isClosed_compl.union hN).union hC

theorem cutOf_closed {N C : Set Sph} (hN : IsClosed N) (hC : IsClosed C) (a b : Curve) : IsClosed (cutOf N C a b) :=
  ((fix_closed hN hC).union (trace_closed a)).union (trace_closed b)

theorem cutOf_meas (N C : Set Sph) {V : Set Sph} (hV : IsOpen V) : MeasurableSet {z : Curve × Curve | (cutOf N C z.1 z.2 ∩ V).Nonempty} := by
  have e : {z : Curve × Curve | (cutOf N C z.1 z.2 ∩ V).Nonempty} = ({_z | ((halfᶜ ∪ N ∪ C) ∩ V).Nonempty} ∪ {z | (z.1.trace ∩ V).Nonempty}) ∪
      {z | (z.2.trace ∩ V).Nonempty} := by
    ext z
    simp only [cutOf, union_inter_distrib_right, union_nonempty, mem_union, mem_ofPred_eq]
  rw [e]
  exact ((MeasurableSet.const _).union (trace_meas measurable_fst hV)).union (trace_meas measurable_snd hV)

/-! ## The clauses on the gate -/

theorem long_cpt : IsCompact long := by
  refine (isCompact_closedBall (0 : ℂ) 5).of_isClosed_subset ((isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_Icc.preimage Complex.continuous_im)) fun z hz => mem_closedBall_zero_iff.2 ?_
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  have h2 : |z.im| ≤ 1 := abs_le.2 ⟨by linarith [hz.2.1], hz.2.2⟩
  linarith [hz.1]

instance long_space : CompactSpace long := isCompact_iff_compactSpace.1 long_cpt

section
variable {F : α → SphereMap} (hm : ∀ x, Measurable fun a => F a x) (hc : ∀ a, ContinuousOn (F a) (closure half)) {γ : ℂ → Sph}
  (hγ : ContinuousOn γ long) (hγh : MapsTo γ long (closure half))
include hm hc hγ hγh

omit [MeasurableSpace α] hm in
theorem fg_cont (a : α) : Continuous fun p : long => F a (γ p) :=
  (hc a).comp_continuous (hγ.comp_continuous continuous_subtype_val fun p => p.2) fun p => hγh p.2

theorem inj_meas : MeasurableSet {a | InjOn (F a ∘ γ) long} := by
  have cg := fg_cont hc hγ hγh
  have h : ∀ n : ℕ, MeasurableSet {a | ∃ q : long × long, 1 / ((n : ℝ) + 1) ≤ dist q.1 q.2 ∧ F a (γ q.1) = F a (γ q.2)} := fun n =>
    meas_ex (fun a (q : long × long) => ex (1 / ((n : ℝ) + 1)) (dist q.1 q.2) + dist (F a (γ q.1)) (F a (γ q.2)))
      (fun _ _ => add_nonneg (ex_nonneg _ _) dist_nonneg) (fun _ _ => by rw [add_zero_iff (ex_nonneg _ _) dist_nonneg, ex_zero, dist_eq_zero])
      (fun q => measurable_const.add ((hm _).dist (hm _)))
      fun a => (ex_cont continuous_const continuous_dist).add (((cg a).comp continuous_fst).dist ((cg a).comp continuous_snd))
  convert MeasurableSet.iInter fun n => (h n).compl using 1
  ext a
  simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
  constructor
  · intro hi n q h1 h2
    have h3 : (q.1 : ℂ) = q.2 := hi q.1.2 q.2.2 h2
    rw [show q.1 = q.2 from Subtype.ext h3, dist_self] at h1
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · intro h1 p hp q hq e
    by_contra hne
    have h2 : (0 : ℝ) < dist (⟨p, hp⟩ : long) ⟨q, hq⟩ := dist_pos.2 fun e => hne (congrArg Subtype.val e)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h2
    exact h1 n (⟨p, hp⟩, ⟨q, hq⟩) hn.le e

/-- The gate meets the arc `c a` in the rectangle, at a distance `1/(n+1)` from the rails. -/
theorem hit_arc {c : α → Curve} (hcm : Measurable c) (n : ℕ) : MeasurableSet {a | ∃ q : long × unitInterval,
    (1 / ((n : ℝ) + 1) ≤ (q.1 : ℂ).im ∧ (q.1 : ℂ).im ≤ 1 - 1 / ((n : ℝ) + 1)) ∧ (c a).run q.2 = F a (γ q.1)} := by
  have ci : Continuous fun q : long × unitInterval => (q.1 : ℂ).im := Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  exact meas_ex (fun a (q : long × unitInterval) => (ex (1 / ((n : ℝ) + 1)) (q.1 : ℂ).im + ex (q.1 : ℂ).im (1 - 1 / ((n : ℝ) + 1))) + dist ((c a).run q.2) (F a (γ q.1)))
    (fun _ _ => add_nonneg (add_nonneg (ex_nonneg _ _) (ex_nonneg _ _)) dist_nonneg)
    (fun _ _ => by rw [add_zero_iff (add_nonneg (ex_nonneg _ _) (ex_nonneg _ _)) dist_nonneg, add_zero_iff (ex_nonneg _ _) (ex_nonneg _ _), ex_zero, ex_zero, dist_eq_zero])
    (fun q => measurable_const.add ((N11_4Tch.meas_run hcm _).dist (hm _)))
    fun a => ((ex_cont continuous_const ci).add (ex_cont ci continuous_const)).add
      (((N17_2Window.continuous_run _).comp (continuous_subtype_val.comp continuous_snd)).dist ((fg_cont hc hγ hγh a).comp continuous_fst))

theorem hit_set {S : Set Sph} (hS : IsClosed S) (n : ℕ) : MeasurableSet {a | ∃ p : long,
    (1 / ((n : ℝ) + 1) ≤ (p : ℂ).im ∧ (p : ℂ).im ≤ 1 - 1 / ((n : ℝ) + 1)) ∧ F a (γ p) ∈ S} := by
  have ci : Continuous fun q : long => (q : ℂ).im := Complex.continuous_im.comp continuous_subtype_val
  exact meas_ex (fun a (q : long) => (ex (1 / ((n : ℝ) + 1)) (q : ℂ).im + ex (q : ℂ).im (1 - 1 / ((n : ℝ) + 1))) + dst S (F a (γ q)))
    (fun _ _ => add_nonneg (add_nonneg (ex_nonneg _ _) (ex_nonneg _ _)) (dst_nonneg _ _))
    (fun _ _ => by rw [add_zero_iff (add_nonneg (ex_nonneg _ _) (ex_nonneg _ _)) (dst_nonneg _ _), add_zero_iff (ex_nonneg _ _) (ex_nonneg _ _), ex_zero, ex_zero, dst_zero hS])
    (fun q => measurable_const.add ((dst_cont S).measurable.comp (hm _)))
    fun a => ((ex_cont continuous_const ci).add (ex_cont ci continuous_const)).add ((dst_cont S).comp (fg_cont hc hγ hγh a))

theorem ins_meas {N C : Set Sph} (hN : IsClosed N) (hC : IsClosed C) {A B : α → Curve} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {a | ∀ p ∈ long, p.im ∈ Ioo (0 : ℝ) 1 → (F a ∘ γ) p ∈ (cutOf N C (A a) (B a))ᶜ} := by
  convert MeasurableSet.iInter fun n => ((hit_set hm hc hγ hγh (fix_closed hN hC) n).union
    ((hit_arc hm hc hγ hγh hA n).union (hit_arc hm hc hγ hγh hB n))).compl using 1
  ext a
  simp only [mem_iInter, mem_compl_iff, mem_union, mem_ofPred_eq]
  constructor
  · intro h n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rintro (⟨p, ⟨h1, h2⟩, h3⟩ | ⟨q, ⟨h1, h2⟩, h3⟩ | ⟨q, ⟨h1, h2⟩, h3⟩)
    · exact h p p.2 ⟨hp.trans_le h1, by linarith⟩ (Or.inl (Or.inl h3))
    · exact h q.1 q.1.2 ⟨hp.trans_le h1, by linarith⟩ (Or.inl (Or.inr ⟨q.2, q.2.2, h3⟩))
    · exact h q.1 q.1.2 ⟨hp.trans_le h1, by linarith⟩ (Or.inr ⟨q.2, q.2.2, h3⟩)
  · intro h p hp hi hk
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hi.1 (sub_pos.2 hi.2))
    have h1 : 1 / ((n : ℝ) + 1) ≤ p.im := hn.le.trans (min_le_left _ _)
    have h2 : p.im ≤ 1 - 1 / ((n : ℝ) + 1) := by linarith [hn.le.trans (min_le_right _ _)]
    refine h n ?_
    rcases hk with (h3 | ⟨s, hs, h3⟩) | ⟨s, hs, h3⟩
    · exact Or.inl ⟨⟨p, hp⟩, ⟨h1, h2⟩, h3⟩
    · exact Or.inr (Or.inl ⟨(⟨p, hp⟩, ⟨s, hs⟩), ⟨h1, h2⟩, h3⟩)
    · exact Or.inr (Or.inr ⟨(⟨p, hp⟩, ⟨s, hs⟩), ⟨h1, h2⟩, h3⟩)

end

/-! ## The conformal clause -/

/-- For one length `e` (the proof of `N11_4Tfd.bound_iff`). -/
theorem conf_one {f : SphereMap} (hf : Hol f) {γ : ℂ → Sph} (hγ : MapsTo γ rect half) {δ e : ℝ} (he : 0 < e) :
    (DifferentiableOn ℂ (value ∘ (f ∘ γ) ∘ N11_4.stretch e) (rectA e) ∧
      δ ≤ ‖deriv (value ∘ (f ∘ γ) ∘ N11_4.stretch e) rCenter‖ / ‖(value ∘ (f ∘ γ) ∘ N11_4.stretch e) rCenter‖) ↔
    DifferentiableOn ℂ (value ∘ γ ∘ N11_4.stretch e) (rectA e) ∧ δ ≤ rat f (value (γ rCenter)) * ‖deriv (value ∘ γ ∘ N11_4.stretch e) rCenter‖ := by
  set φ := localCoord f with hφ
  set v := value ∘ γ ∘ N11_4.stretch e with hv
  set G := value ∘ (f ∘ γ) ∘ N11_4.stretch e with hG
  have hin : ∀ z ∈ rectA e, γ (N11_4.stretch e z) ∈ half := fun z hz => hγ (stretch_rectA he hz)
  have hvH : MapsTo v (rectA e) HH := fun z hz => (pt_value (hin z hz)).2
  have ee : EqOn G (φ ∘ v) (rectA e) := fun z hz => by
    show value (f (γ (N11_4.stretch e z))) = value (f (pt (value (γ (N11_4.stretch e z)))))
    rw [(pt_value (hin z hz)).1]
  have hd : DifferentiableOn ℂ G (rectA e) ↔ DifferentiableOn ℂ v (rectA e) := by
    constructor
    · intro h
      have h1 := N11_4BorelChart.differentiableOn_invFunOn HH_open hf.diff hf.inj
      have h2 : DifferentiableOn ℂ (Function.invFunOn φ HH ∘ G) (rectA e) := h1.comp h fun z hz => ⟨v z, hvH hz, (ee hz).symm⟩
      refine h2.congr fun z hz => ?_
      show v z = Function.invFunOn φ HH (G z)
      rw [ee hz]
      exact (hf.inj.leftInvOn_invFunOn (hvH hz)).symm
    · exact fun h => (hf.diff.comp h hvH).congr ee
  rw [hd]
  refine and_congr_right fun h => ?_
  have hc : rCenter ∈ rectA e := rCenter_rectA he
  have hm : rectA e ∈ 𝓝 rCenter := (isOpen_rectA e).mem_nhds hc
  have hw : v rCenter = value (γ rCenter) := by
    show value (γ (N11_4.stretch e rCenter)) = _
    rw [show N11_4.stretch e rCenter = rCenter from str_c e]
  have h1 : DifferentiableAt ℂ φ (v rCenter) := hf.diff.differentiableAt (HH_open.mem_nhds (hvH hc))
  have h2 : deriv G rCenter = deriv φ (v rCenter) * deriv v rCenter := by
    rw [(ee.eventuallyEq_of_mem hm).deriv_eq]
    exact deriv_comp _ h1 (h.differentiableAt hm)
  rw [h2, ee hc, norm_mul]
  show δ ≤ _ / ‖φ (v rCenter)‖ ↔ _
  rw [hw, mul_div_right_comm]
  rfl

/-- The clause `conf` of `Good`. -/
def Cf (δ : ℝ) (g : ℂ → Sph) : Prop := ∃ e ∈ Icc (min δ 1) 1, DifferentiableOn ℂ (value ∘ g ∘ N11_4.stretch e) {z : ℂ | |z.re| < 4 * e ∧ z.im ∈ Ioo 0 1} ∧
    δ ≤ ‖deriv (value ∘ g ∘ N11_4.stretch e) rCenter‖ / ‖(value ∘ g ∘ N11_4.stretch e) rCenter‖

theorem conf_meas {F : α → SphereMap} (hm : ∀ x, Measurable fun a => F a x) (hh : ∀ a, Hol (F a)) {γ : ℂ → Sph} (hγ : MapsTo γ rect half) {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet {a | Cf δ (F a ∘ γ)} := by
  set U : Set ℝ := {x | ∃ e ∈ Icc (min δ 1) 1, DifferentiableOn ℂ (value ∘ γ ∘ N11_4.stretch e) (rectA e) ∧ δ ≤ x * ‖deriv (value ∘ γ ∘ N11_4.stretch e) rCenter‖}
  have hU : MeasurableSet U := by
    have h : IsUpperSet U := fun x y hxy ⟨e, h1, h2, h3⟩ => ⟨e, h1, h2, h3.trans (mul_le_mul_of_nonneg_right hxy (norm_nonneg _))⟩
    exact h.ordConnected.measurableSet
  have e : {a | Cf δ (F a ∘ γ)} = (fun a => rat (F a) (value (γ rCenter))) ⁻¹' U := by
    ext a
    exact exists_congr fun e => and_congr_right fun he => conf_one (hh a) hγ ((lt_min hδ one_pos).trans_le he.1)
  rw [e]
  exact rat_meas hm hh (pt_value (hγ N11_4Tfa.center_rect)).2 hU

/-! ## The whole -/

theorem comp_in {A : Set Sph} {x p : Sph} (hp : p ∈ closure (connectedComponentIn A x)) (hA : p ∈ A) : p ∈ connectedComponentIn A x := by
  obtain ⟨y, hy⟩ : (connectedComponentIn A x).Nonempty := closure_nonempty_iff.1 ⟨p, hp⟩
  have h1 : IsPreconnected (insert p (connectedComponentIn A x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
  have h2 := h1.subset_connectedComponentIn (mem_insert_of_mem _ hy) (insert_subset hA (connectedComponentIn_subset _ _))
  rw [connectedComponentIn_eq hy]
  exact h2 (mem_insert _ _)

theorem region_half {N C : Set Sph} {a b : Curve} {u : ℂ} : region (cutOf N C a b) u ⊆ half := fun p hp => by
  by_contra h
  exact connectedComponentIn_subset _ _ hp (Or.inl (Or.inl (Or.inl (Or.inl h))))

/-- **A good gate is a Borel condition.** -/
theorem good_meas {N C : Set Sph} (hN : IsClosed N) (hC : IsClosed C) (hd : Disjoint N C) {u : ℂ} {Φ : Curve × Curve → SphereMap} {G : Set (Curve × Curve)}
    (hm : ∀ x, Measurable fun z => Φ z x) (hG : MeasurableSet G) (hc : ∀ z, ContinuousOn (Φ z) (closure half))
    (hE : ∀ z ∈ G, Extended (Φ z) half (region (cutOf N C z.1 z.2) u)) {γ : ℂ → Sph} (hγ : ContinuousOn γ long) (hγh : MapsTo γ long (closure half))
    {δ : ℝ} (hδ : 0 < δ) : MeasurableSet {z | z ∈ G ∧ (z.1.Simple ∧ z.2.Simple) ∧ Good N C z.1 z.2 δ (Φ z ∘ γ)} := by
  by_cases hr : MapsTo γ rect half
  · have x0 : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z, ContinuousOn (fun t : ℝ => (Φ z ∘ γ) ⟨t, y⟩) (Icc (-4) 4) := fun y hy z =>
      ((hc z).comp hγ hγh).comp (N11_4Tfd.line_cont y).continuousOn fun t ht => ⟨abs_le.2 ht, hy⟩
    have r1 := fun y hy => rl_meas hN hC hd (measurable_fst (α := Curve) (β := Curve)) (x := fun z t => (Φ z ∘ γ) ⟨t, y⟩) (fun _ => hm _) (x0 y hy)
    have r2 := fun y hy => rl_meas hN hC hd (measurable_snd (α := Curve) (β := Curve)) (x := fun z t => (Φ z ∘ γ) ⟨t, y⟩) (fun _ => hm _) (x0 y hy)
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have m1 := inj_meas hm hc hγ hγh
    have m2 := ins_meas hm hc hγ hγh hN hC (measurable_fst (α := Curve) (β := Curve)) (measurable_snd (α := Curve) (β := Curve))
    have m3 := hG.subtype_image (conf_meas (F := fun z : G => Φ z) (fun x => (hm x).comp measurable_subtype_coe)
      (fun z => hol_of (hE z z.2) region_half) hr hδ)
    convert (m1.inter (m2.inter ((r1 0 z0).inter (r2 1 z1)))).inter m3 using 1
    ext z
    constructor
    · rintro ⟨h1, ⟨ha, hb⟩, h2⟩
      have h3 := rails_iff.1 h2.rails
      exact ⟨⟨h2.inj, h2.inside, ⟨ha, h3.1⟩, hb, h3.2⟩, ⟨z, h1⟩, h2.conf, rfl⟩
    · rintro ⟨⟨h1, h2, ⟨ha, h5⟩, hb, h6⟩, ⟨z', hz'⟩, h4, rfl⟩
      exact ⟨hz', ⟨ha, hb⟩, (hc _).comp hγ hγh, h1, h2, rails_iff.2 ⟨h5, h6⟩, h4⟩
  · convert MeasurableSet.empty using 1
    refine eq_empty_of_forall_notMem fun z ⟨h1, _, h2⟩ => hr fun p hp => ?_
    have hpl : p ∈ long := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
    by_contra h3
    have hX := hE z h1
    have h4 : Φ z (γ p) ∈ closure (region (cutOf N C z.1 z.2) u) := by
      have := hX.2.image_closure (mem_image_of_mem _ (hγh hpl))
      rwa [hX.1.2.2.1.image_eq] at this
    exact N77_3Fin.Sup.ext_out hX (hγh hpl) h3 (comp_in h4 (h2.inside p hpl hp.2))

end IGBlueprint.Lib.N11_4Sql
