import IGBlueprint.Lib.N27_3SlitChartDefs
import IGBlueprint.Lib.N27_3TipFiber
import IGBlueprint.Lib.N27_3_JointCodes
import IGBlueprint.Lib.N27_3ChartLifts
import IGBlueprint.Lib.N27_3StartMobius
import IGBlueprint.Lib.N27_3_SlitRead
import IGBlueprint.Lib.N4_6Component
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 27.3: measurable normalized charts of the slit disks, with the tip at zero
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ### The domain read from a curve -/

/-- The window of the outer disk. -/
def outWindow (c : SlitCode) : Window := ⟨c.out.disk, isOpen_ball⟩

/-- A point outside the outer disk. -/
def farPoint (c : SlitCode) : ℂ := c.out.center + ((|(c.out.r : ℝ)| + 1 : ℝ) : ℂ)

theorem farPoint_notMem (c : SlitCode) : farPoint c ∉ c.out.disk := by
  intro h
  have h1 : ‖farPoint c - c.out.center‖ < (c.out.r : ℝ) := mem_ball_iff_norm.1 h
  have h2 : ‖farPoint c - c.out.center‖ = |(c.out.r : ℝ)| + 1 := by
    unfold farPoint
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self (c.out.r : ℝ)]

theorem conformalDisk_out {c : SlitCode} (hr : (0 : ℝ) < c.out.r) :
    ConformalDisk (outWindow c) := by
  have hr0 : ((c.out.r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  refine ⟨?_, fun w => c.out.center + ((c.out.r : ℝ) : ℂ) * w, ?_, ?_, ?_, ?_⟩
  · exact isBounded_ball.isCompact_closure
  · exact ((differentiableOn_const _).add (differentiableOn_id.const_mul _))
  · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  · intro a _ b _ h
    exact mul_left_cancel₀ hr0 (add_left_cancel h)
  · show _ = ball c.out.center (c.out.r : ℝ)
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hw)
    · intro hy
      refine ⟨(y - c.out.center) / ((c.out.r : ℝ) : ℂ), ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_lt_one hr]
        exact mem_ball_iff_norm.1 hy
      · show c.out.center + ((c.out.r : ℝ) : ℂ) * ((y - c.out.center) / ((c.out.r : ℝ) : ℂ)) = y
        rw [mul_div_cancel₀ _ hr0]
        ring

theorem exists_finite_path {q : Curve} (h : pole ∉ q.trace) :
    ∃ g : ℝ → ℂ, Continuous g ∧ q.finiteTrace = g '' Icc 0 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : RawCurve, Curve.ofRaw p = q := Quot.exists_rep q
  rw [N15_3G1Cut.trace_ofRaw] at h
  have hfin : ∀ u : unitInterval, p u = pt (value (p u)) := by
    intro u
    have hne : p u ≠ pole := fun e => h ⟨u, e⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    rw [← hz]
    rfl
  set g : ℝ → ℂ := fun t => value (p (projIcc 0 1 zero_le_one t)) with hg
  have hpg : ∀ t, pt (g t) = p (projIcc 0 1 zero_le_one t) := fun t => (hfin _).symm
  have hgc : Continuous g := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 ?_
    exact (p.continuous.comp continuous_projIcc).congr fun t => (hpg t).symm
  refine ⟨g, hgc, ?_⟩
  ext z
  show pt z ∈ (Curve.ofRaw p).trace ↔ _
  rw [N15_3G1Cut.trace_ofRaw]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.1, u.2, ?_⟩
    simp only [hg, projIcc_val, hu]
    rfl
  · rintro ⟨t, -, rfl⟩
    exact ⟨_, (hpg t).symm⟩

theorem isCompact_curve_trace (q : Curve) : IsCompact q.trace := by
  obtain ⟨p, rfl⟩ : ∃ p : RawCurve, Curve.ofRaw p = q := Quot.exists_rep q
  rw [N15_3G1Cut.trace_ofRaw]
  exact isCompact_range p.continuous

theorem isClosed_finiteTrace (q : Curve) : IsClosed q.finiteTrace :=
  (isCompact_curve_trace q).isClosed.preimage OnePoint.continuous_coe

/-- Curves whose finite trace cuts the outer disk and misses the side point. -/
def SlitGood (c : SlitCode) (q : Curve) : Prop :=
  pole ∉ q.trace ∧ pt c.side.center ∉ q.trace ∧ c.side.center ∈ c.out.disk ∧
    ¬ q.trace ⊆ pt '' c.out.disk

/-- The chart domain: the slit disk of the trace on good curves and a round disk otherwise. -/
def slitDomain (c : SlitCode) (q : Curve) : Set ℂ :=
  if SlitGood c q then c.dom q.finiteTrace else ball c.side.center 1

theorem SlitGood.radius {c : SlitCode} {q : Curve} (h : SlitGood c q) : (0 : ℝ) < c.out.r :=
  dist_nonneg.trans_lt (mem_ball.1 h.2.2.1)

theorem SlitGood.arms {c : SlitCode} {q : Curve} (h : SlitGood c q) :
    Arm (outWindow c) q.finiteTrace ∧ Arm (outWindow c) {farPoint c} ∧
      Lib.SphereRiemann.LocConn q.finiteTrace ∧
      Lib.SphereRiemann.LocConn ({farPoint c} : Set ℂ) ∧
      c.side.center ∈ points (outWindow c) \ (q.finiteTrace ∪ {farPoint c}) := by
  obtain ⟨g, hg, he⟩ := exists_finite_path h.1
  have hne : ∃ z ∈ q.finiteTrace, z ∉ c.out.disk := by
    obtain ⟨y, hy, hn⟩ := not_subset.1 h.2.2.2
    have hyp : y ≠ pole := fun e => h.1 (e ▸ hy)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hyp
    exact ⟨z, hy, fun hz => hn ⟨z, hz, rfl⟩⟩
  have hfar : ({farPoint c} : Set ℂ) = (fun _ : ℝ => farPoint c) '' Icc 0 1 :=
    ((nonempty_Icc.2 zero_le_one).image_const _).symm
  refine ⟨⟨?_, ?_, hne⟩, ⟨isCompact_singleton, isPreconnected_singleton,
      farPoint c, rfl, farPoint_notMem c⟩, ?_, ?_, h.2.2.1, ?_⟩
  · rw [he]
    exact isCompact_Icc.image hg
  · rw [he]
    exact isPreconnected_Icc.image _ hg.continuousOn
  · rw [he]
    exact locConn_image_Icc hg.continuousOn
  · rw [hfar]
    exact locConn_image_Icc continuousOn_const
  · rintro (hK | hf)
    · exact h.2.1 hK
    · exact farPoint_notMem c ((mem_singleton_iff.1 hf) ▸ h.2.2.1)

theorem component_far (c : SlitCode) (K : Set ℂ) :
    connectedComponentIn (points (outWindow c) \ (K ∪ {farPoint c})) c.side.center
      = c.dom K := by
  unfold SlitCode.dom
  congr 1
  show c.out.disk \ (K ∪ {farPoint c}) = c.out.disk \ K
  ext y
  simp only [Set.mem_sdiff, mem_union, mem_singleton_iff, not_or]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun e => farPoint_notMem c (e ▸ h.1)⟩⟩

theorem slitDomain_properties (c : SlitCode) (q : Curve) :
    IsOpen (slitDomain c q) ∧ IsConnected (slitDomain c q) ∧
      IsSimplyConnected (slitDomain c q) ∧ slitDomain c q ≠ univ ∧
      c.side.center ∈ slitDomain c q := by
  unfold slitDomain
  split_ifs with h
  · obtain ⟨h₀, h₁, -, -, hx⟩ := h.arms
    have hd := domain_component (conformalDisk_out h.radius) h₀ h₁ hx
    simp only [component_far] at hd
    refine ⟨hd.1, hd.2.1, hd.2.2, ?_, ?_⟩
    · intro e
      have hf : farPoint c ∈ c.dom q.finiteTrace := e ▸ mem_univ _
      exact farPoint_notMem c (dom_sub hf).1
    · rw [← component_far]
      exact mem_connectedComponentIn hx
  · have hb := convex_ball c.side.center (1 : ℝ)
    have hm : c.side.center ∈ ball c.side.center (1 : ℝ) := mem_ball_self one_pos
    have : ContractibleSpace (ball c.side.center (1 : ℝ)) := hb.contractibleSpace ⟨_, hm⟩
    refine ⟨isOpen_ball, ⟨⟨_, hm⟩, hb.isPreconnected⟩, ?_, ?_, hm⟩
    · exact (inferInstance : SimplyConnectedSpace (ball c.side.center (1 : ℝ)))
    · intro e
      have h1 : c.side.center + 1 ∈ ball c.side.center (1 : ℝ) := e ▸ mem_univ _
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_one] at h1
      exact lt_irrefl _ h1

theorem measurableSet_slitGood (c : SlitCode) : MeasurableSet {q : Curve | SlitGood c q} := by
  have hW : IsOpen (pt '' c.out.disk) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h4 : MeasurableSet {q : Curve | q.trace ⊆ pt '' c.out.disk} := by
    have h := N4_1.measurableSet_disjoint_trace hW.isClosed_compl.isCompact
    simpa only [disjoint_compl_right_iff_subset] using h
  exact (N15_3.measurableSet_mem_trace' pole).compl.inter
    ((N15_3.measurableSet_mem_trace' (pt c.side.center)).compl.inter
      ((MeasurableSet.const _).inter h4.compl))

theorem measurableSet_subset_slitDomain (c : SlitCode) {S : Set ℂ} (hS : IsCompact S) :
    MeasurableSet {q : Curve | S ⊆ slitDomain c q} := by
  have hGm := measurableSet_slitGood c
  have hcomp : MeasurableSet {q : Curve | S ⊆ c.dom q.finiteTrace} := by
    refine Lib.N4_6Component.measurable_compact_component
      (U := fun q : Curve => c.out.disk \ q.finiteTrace)
      (fun q => isOpen_ball.sdiff (isClosed_finiteTrace q)) (fun L hL => ?_) _ hS
    have he : {q : Curve | L ⊆ c.out.disk \ q.finiteTrace} =
        {_q : Curve | L ⊆ c.out.disk} ∩ {q : Curve | Disjoint q.trace (pt '' L)} := by
      ext q
      simp only [mem_setOf_eq, mem_inter_iff, subset_sdiff]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        refine disjoint_left.2 ?_
        rintro y hy ⟨z, hz, rfl⟩
        exact disjoint_left.1 h hz hy
      · intro h
        exact disjoint_left.2 fun z hz hzK => disjoint_left.1 h hzK ⟨z, hz, rfl⟩
    rw [he]
    exact (MeasurableSet.const _).inter
      (N4_1.measurableSet_disjoint_trace (hL.image OnePoint.continuous_coe))
  have he : {q : Curve | S ⊆ slitDomain c q} =
      ({q | SlitGood c q} ∩ {q : Curve | S ⊆ c.dom q.finiteTrace}) ∪
      ({q | SlitGood c q}ᶜ ∩ {_q : Curve | S ⊆ ball c.side.center 1}) := by
    ext q
    by_cases h : SlitGood c q <;> simp [slitDomain, h]
  rw [he]
  exact (hGm.inter hcomp).union (hGm.compl.inter (MeasurableSet.const _))

/-! ### The disk chart and the measurable tip preimage -/

/-- Good curves whose end is a tip of the slit reached from the chart domain. -/
def TipGood (c : SlitCode) (q : Curve) : Prop :=
  SlitGood c q ∧ value q.finish ∈ q.finiteTrace ∧ value q.finish ∈ c.out.disk ∧
    IsPreconnected (q.finiteTrace \ {value q.finish}) ∧
    value q.finish ∈ closure (c.dom q.finiteTrace)

theorem exists_tipStart (c : SlitCode) :
    ∃ (F : Curve → ℂ → ℂ) (x : Curve → ℂ),
      Measurable (fun p : Curve × ℂ => F p.1 p.2) ∧ Measurable x ∧
      (∀ q, DifferentiableOn ℂ (F q) D ∧ BijOn (F q) D (slitDomain c q)) ∧
      ∀ q, TipGood c q →
        ContinuousOn (extendFrom D (F q)) (closedBall 0 1) ∧
        EqOn (extendFrom D (F q)) (F q) D ∧
        ‖x q‖ = 1 ∧ extendFrom D (F q) (x q) = value q.finish ∧
        ∀ y ∈ closedBall (0 : ℂ) 1, extendFrom D (F q) y = value q.finish → y = x q := by
  obtain ⟨F, G, hF, -, hFG⟩ := jointCodes (U := slitDomain c) (a := c.side.center)
    (slitDomain_properties c) (fun S hS => measurableSet_subset_slitDomain c hS)
  have key : ∀ q, TipGood c q →
      ContinuousOn (extendFrom D (F q)) (closedBall 0 1) ∧
      EqOn (extendFrom D (F q)) (F q) D ∧
      (∃ y ∈ closedBall (0 : ℂ) 1, extendFrom D (F q) y = value q.finish) ∧
      (∀ y ∈ closedBall (0 : ℂ) 1, ∀ y' ∈ closedBall (0 : ℂ) 1,
        extendFrom D (F q) y = value q.finish → extendFrom D (F q) y' = value q.finish →
          y = y') := by
    intro q ⟨hg, hK, hd, hpre, hcl⟩
    obtain ⟨h₀, h₁, hl₀, hl₁, hx⟩ := hg.arms
    have hV := conformalDisk_out hg.radius
    have hdom : slitDomain c q = c.dom q.finiteTrace := if_pos hg
    obtain ⟨hFd, hFb⟩ := hFG q
    have hFb' := hFb.1
    rw [hdom, ← component_far] at hFb'
    obtain ⟨heq, hcont, -, himg⟩ := chart_extension hV h₀ h₁ hl₀ hl₁ hx hFd hFb'
    refine ⟨hcont, heq, ?_, ?_⟩
    · rw [component_far] at himg
      rw [← himg] at hcl
      exact hcl
    · refine tip_unique hV h₀ h₁ hl₀ hl₁ hx hFd hFb' hK hd (fun e => ?_) hpre
      exact farPoint_notMem c ((mem_singleton_iff.1 e) ▸ hd)
  have hvm : Measurable fun q : Curve => value q.finish :=
    N1_1.measurable_value.comp N1_1.measurable_finish
  obtain ⟨x, hxm, hx⟩ := exists_measurable_preimage (Ω := Curve) (F := F)
    (ψ := fun q => extendFrom D (F q)) (p := fun q => value q.finish) (G := {q | TipGood c q})
    (fun w => hF.comp (measurable_id.prodMk measurable_const)) hvm
    (fun q hq => (key q hq).2.1) (fun q hq => (key q hq).1)
    (fun q hq => (key q hq).2.2.1) (fun q hq => (key q hq).2.2.2)
  refine ⟨F, x, hF, hxm, fun q => ⟨(hFG q).1, (hFG q).2.1⟩, fun q hq => ?_⟩
  obtain ⟨hcont, heq, -, hun⟩ := key q hq
  obtain ⟨hmem, hv⟩ := hx q hq
  refine ⟨hcont, heq, ?_, hv, fun y hy e => hun y hy _ hmem e hv⟩
  refine (mem_closedBall_zero_iff.1 hmem).antisymm (not_lt.1 fun h => ?_)
  have hD : x q ∈ D := mem_ball_zero_iff.2 h
  have h1 := (hFG q).2.1.mapsTo hD
  rw [← heq hD, hv] at h1
  have h2 : slitDomain c q = c.dom q.finiteTrace := if_pos hq.1
  rw [h2] at h1
  exact (dom_sub h1).2 hq.2.1

/-! ### The half plane chart -/

/-- The boundary value from above. -/
def vertLim (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ((liminf (fun n : ℕ => (f (w + I / ((n : ℂ) + 1))).re) atTop : ℝ) : ℂ) +
    ((liminf (fun n : ℕ => (f (w + I / ((n : ℂ) + 1))).im) atTop : ℝ) : ℂ) * I

theorem tendsto_vert (w : ℂ) :
    Tendsto (fun n : ℕ => w + I / ((n : ℂ) + 1)) atTop (𝓝 w) := by
  have h : Tendsto (fun n : ℕ => I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (I * 0)) :=
    ((continuous_ofReal.tendsto' 0 0 ofReal_zero).comp
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul I
  have h' := h.const_add w
  rw [mul_zero, add_zero] at h'
  refine h'.congr fun n => ?_
  push_cast
  ring

theorem vert_mem (w : ℂ) (hw : 0 ≤ w.im) (n : ℕ) : w + I / ((n : ℂ) + 1) ∈ H := by
  show 0 < (w + I / ((n : ℂ) + 1)).im
  have h : I / ((n : ℂ) + 1) = (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, add_im, mul_I_im, ofReal_re]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem vertLim_eq {f : ℂ → ℂ} {w y : ℂ}
    (h : Tendsto (fun n : ℕ => f (w + I / ((n : ℂ) + 1))) atTop (𝓝 y)) : vertLim f w = y := by
  have h1 : liminf (fun n : ℕ => (f (w + I / ((n : ℂ) + 1))).re) atTop = y.re :=
    ((continuous_re.tendsto y).comp h).liminf_eq
  have h2 : liminf (fun n : ℕ => (f (w + I / ((n : ℂ) + 1))).im) atTop = y.im :=
    ((continuous_im.tendsto y).comp h).liminf_eq
  rw [vertLim, h1, h2, re_add_im]

/-- The sphere map read from a disk chart and the preimage of the tip. -/
def tipChart (F : ℂ → ℂ) (x : ℂ) : SphereMap := fun s =>
  OnePoint.elim s (pt (extendFrom D F (-x)))
    fun w => pt (vertLim (fun v => F (startMob (-x) I v)) w)

theorem localCoord_tipChart (F : ℂ → ℂ) (x w : ℂ) :
    localCoord (tipChart F x) w = vertLim (fun v => F (startMob (-x) I v)) w := rfl

theorem tipChart_spec {F : ℂ → ℂ} {x p : ℂ} {W : Set ℂ} (hFd : DifferentiableOn ℂ F D)
    (hFb : BijOn F D W) (hc : ContinuousOn (extendFrom D F) (closedBall 0 1))
    (heq : EqOn (extendFrom D F) F D) (hx : ‖x‖ = 1) (hxp : extendFrom D F x = p)
    (hun : ∀ y ∈ closedBall (0 : ℂ) 1, extendFrom D F y = p → y = x) :
    DifferentiableOn ℂ (localCoord (tipChart F x)) H ∧
      BijOn (localCoord (tipChart F x)) H W ∧
      ContinuousOn (tipChart F x) (closure half) ∧ tipChart F x (pt 0) = pt p ∧
      (∀ y ∈ closure half, tipChart F x y = pt p → y = pt 0) := by
  have hI : (0 : ℝ) < I.im := by simp
  have hnx : ‖-x‖ = 1 := by rw [norm_neg, hx]
  set m : ℂ → ℂ := startMob (-x) I with hm
  have hmb : BijOn m H D := bijOn_startMob hnx hI
  have hHo : IsOpen H := isOpen_H'
  have hDo : IsOpen D := isOpen_ball
  have hcl : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  have hmc : ContinuousOn m {z : ℂ | 0 ≤ z.im} := continuousOn_startMob hI
  have hmcl : MapsTo m {z : ℂ | 0 ≤ z.im} (closedBall 0 1) := by
    have h := MapsTo.closure_of_continuousOn hmb.mapsTo (hcl ▸ hmc)
    rw [hcl] at h
    unfold D at h
    rwa [closure_ball (0 : ℂ) one_ne_zero] at h
  -- the chart from above is the extended disk chart
  have hval : ∀ w : ℂ, 0 ≤ w.im →
      localCoord (tipChart F x) w = extendFrom D F (m w) := by
    intro w hw
    show vertLim (fun v => F (m v)) w = extendFrom D F (m w)
    refine vertLim_eq (f := fun v => F (m v)) ?_
    have hv := vert_mem w hw
    have h1 : Tendsto (fun n : ℕ => m (w + I / ((n : ℂ) + 1))) atTop
        (𝓝[closedBall 0 1] (m w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · refine (hmc w hw).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨tendsto_vert w, Eventually.of_forall fun n => ?_⟩)
        show 0 ≤ (w + I / ((n : ℂ) + 1)).im
        exact le_of_lt (hv n)
      · exact ball_subset_closedBall (hmb.mapsTo (hv n))
    refine ((hc (m w) (hmcl hw)).tendsto.comp h1).congr fun n => ?_
    exact heq (hmb.mapsTo (hv n))
  have hH : EqOn (localCoord (tipChart F x)) (F ∘ m) H := fun w hw => by
    rw [hval w (le_of_lt hw)]
    exact heq (hmb.mapsTo hw)
  have hm0 : m 0 = x := by
    simp only [hm, startMob, conj_I, zero_sub, neg_neg, neg_mul_neg]
    rw [mul_div_assoc, div_self I_ne_zero, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hFd.comp (differentiableOn_startMob hI) hmb.mapsTo).congr hH
  · exact (hFb.comp hmb).congr hH.symm
  · set M : Sph → ℂ := fun s => OnePoint.elim s (-x) m with hM
    have hsub : ∀ s ∈ closure half, ∀ w : ℂ, s = pt w → 0 ≤ w.im := by
      intro s hs w e
      have h : closure H = pt ⁻¹' closure (pt '' H) :=
        OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H
      have hw : w ∈ closure H := by
        rw [h]
        show pt w ∈ closure half
        exact e ▸ hs
      rw [hcl] at hw
      exact hw
    have hMc : ContinuousOn M (closure half) := by
      intro s hs
      refine ContinuousAt.continuousWithinAt ?_
      induction s using OnePoint.rec with
      | infty =>
        refine OnePoint.continuousAt_infty'.2 ?_
        rw [coclosedCompact_eq_cocompact]
        show Tendsto m (cocompact ℂ) (𝓝 (-x))
        have h1 : Tendsto (fun w : ℂ => w + I) (cocompact ℂ) (cocompact ℂ) :=
          (Homeomorph.addRight I).isClosedEmbedding.tendsto_cocompact
        have h2 : Tendsto (fun w : ℂ => (w + I)⁻¹) (cocompact ℂ) (𝓝 0) :=
          tendsto_inv₀_cobounded.comp (by
            rw [Metric.cobounded_eq_cocompact]
            exact h1)
        have h3 : Tendsto (fun w : ℂ => -x * (1 - 2 * I * (w + I)⁻¹)) (cocompact ℂ)
            (𝓝 (-x * (1 - 2 * I * 0))) := ((h2.const_mul (2 * I)).const_sub 1).const_mul (-x)
        rw [mul_zero, sub_zero, mul_one] at h3
        refine h3.congr' ?_
        have h4 : ∀ᶠ w : ℂ in cocompact ℂ, w ≠ -I :=
          (isCompact_singleton (x := -I)).compl_mem_cocompact
        filter_upwards [h4] with w hw
        have h5 : w + I ≠ 0 := fun e => hw (eq_neg_of_add_eq_zero_left e)
        simp only [hm, startMob, conj_I, sub_neg_eq_add]
        field_simp
        ring
      | coe w =>
        refine OnePoint.continuousAt_coe.2 ?_
        have hw : 0 ≤ w.im := hsub _ hs w rfl
        show ContinuousAt m w
        exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
          (continuousAt_id.sub continuousAt_const) (sub_conj_ne_zero hI hw)
    have hMm : MapsTo M (closure half) (closedBall 0 1) := by
      intro s hs
      induction s using OnePoint.rec with
      | infty => exact mem_closedBall_zero_iff.2 hnx.le
      | coe w => exact hmcl (hsub _ hs w rfl)
    have hcomp : ContinuousOn (fun s => pt (extendFrom D F (M s))) (closure half) :=
      OnePoint.continuous_coe.comp_continuousOn (hc.comp hMc hMm)
    refine hcomp.congr fun s hs => ?_
    induction s using OnePoint.rec with
    | infty => rfl
    | coe w => exact congrArg pt (hval w (hsub _ hs w rfl))
  · show pt (localCoord (tipChart F x) 0) = pt p
    rw [hval 0 (by simp), hm0, hxp]
  · intro y hy e
    induction y using OnePoint.rec with
    | infty =>
      have h1 : extendFrom D F (-x) = p := OnePoint.coe_injective e
      have h2 := hun _ (mem_closedBall_zero_iff.2 hnx.le) h1
      have h3 : x = 0 := by linear_combination (-(1 : ℂ) / 2) * h2
      rw [h3, norm_zero] at hx
      exact absurd hx zero_ne_one
    | coe w =>
      have hw : 0 ≤ w.im := by
        have h : closure H = pt ⁻¹' closure (pt '' H) :=
          OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H
        have hw : w ∈ closure H := by
          rw [h]
          exact hy
        rw [hcl] at hw
        exact hw
      have h1 : extendFrom D F (m w) = p := by
        rw [← hval w hw]
        exact OnePoint.coe_injective e
      have h2 := hun _ (hmcl hw) h1
      have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
      have h3 := sub_conj_ne_zero (z := w) hI hw
      simp only [hm, startMob] at h2
      rw [div_eq_iff h3, conj_I] at h2
      have h4 : x * w = 0 := by linear_combination (-(1 : ℂ) / 2) * h2
      exact congrArg pt ((mul_eq_zero.1 h4).resolve_left hx0)

/-! ### Piece A -/

theorem tipGood_piece {c : SlitCode} {a : Passage} {r : ℚ} {u τ σ : ℝ}
    (hc : Cut a c r u τ σ) :
    TipGood c (a.piece u τ) ∧ (a.piece u τ).finiteTrace = a.pos '' Icc u τ ∧
      value (a.piece u τ).finish = a.pos τ := by
  have huτ : u ≤ τ := (hc.ur.trans hc.rτ).le
  have hcont : ContinuousOn a.pos (Icc u τ) := hc.cont.mono (Icc_subset_Icc_right hc.τσ.le)
  obtain ⟨p, hp, hpa⟩ := piece_eq_ofRaw huτ hcont
  have htr : (a.piece u τ).trace = pt '' (a.pos '' Icc u τ) := by
    rw [hpa, N15_3G1Cut.trace_ofRaw, range_pieceRaw huτ hp]
  have hK : (a.piece u τ).finiteTrace = a.pos '' Icc u τ := by
    unfold Curve.finiteTrace
    rw [htr]
    exact preimage_image_eq _ OnePoint.coe_injective
  have hfin : value (a.piece u τ).finish = a.pos τ := by
    rw [hpa, N4_3Rep.finish_ofRaw, hp]
    show a.pos (seg u τ 1) = a.pos τ
    simp [seg]
  have hside : c.side.center ∈ c.side.disk := mem_ball_self hc.sideR
  have hfree := hc.sideFree hside
  have hgood : SlitGood c (a.piece u τ) := by
    refine ⟨?_, ?_, hfree.1, ?_⟩
    · rw [htr]
      rintro ⟨z, -, e⟩
      exact OnePoint.coe_ne_infty z e
    · rw [htr]
      rintro ⟨z, hz, e⟩
      exact hfree.2 (OnePoint.coe_injective e ▸ hz)
    · rw [htr]
      intro h
      obtain ⟨z, hz, e⟩ := h ⟨_, ⟨u, left_mem_Icc.2 huτ, rfl⟩, rfl⟩
      exact hc.entry (OnePoint.coe_injective e ▸ hz)
  refine ⟨⟨hgood, ?_⟩, hK, hfin⟩
  rw [hK, hfin]
  have hτσ : Icc u τ ⊆ Icc u σ := Icc_subset_Icc_right hc.τσ.le
  refine ⟨⟨τ, right_mem_Icc.2 huτ, rfl⟩, hc.outer τ (left_mem_Ico.2 hc.τσ), ?_, ?_⟩
  · have he : a.pos '' Icc u τ \ {a.pos τ} = a.pos '' Ico u τ := by
      ext z
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hne⟩
        exact ⟨t, ⟨ht.1, ht.2.lt_of_ne fun e => hne (by rw [e]; rfl)⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, Ico_subset_Icc_self ht, rfl⟩, fun e => ?_⟩
        exact ht.2.ne (hc.simple (hτσ (Ico_subset_Icc_self ht))
          (hτσ (right_mem_Icc.2 huτ)) e)
    rw [he]
    exact isPreconnected_Ico.image _ (hcont.mono Ico_subset_Icc_self)
  · have hsub : Ioo τ σ ⊆ Icc u σ := fun t ht => ⟨huτ.trans ht.1.le, ht.2.le⟩
    have h1 : ContinuousWithinAt a.pos (Ioo τ σ) τ :=
      (hc.cont τ ⟨huτ, hc.τσ.le⟩).mono hsub
    have h2 : τ ∈ closure (Ioo τ σ) := by
      rw [closure_Ioo hc.τσ.ne]
      exact left_mem_Icc.2 hc.τσ.le
    exact closure_mono hc.after (h1.mem_closure_image h2)

theorem measurable_tipChart {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ} {x : Ω → ℂ}
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2) (hx : Measurable x) :
    Measurable fun p : Ω × ℂ => localCoord (tipChart (F p.1) (x p.1)) p.2 := by
  have h : ∀ n : ℕ, Measurable fun p : Ω × ℂ =>
      F p.1 (startMob (-(x p.1)) I (p.2 + I / ((n : ℂ) + 1))) := by
    intro n
    have hx' : Measurable fun p : Ω × ℂ => -(x p.1) := (hx.comp measurable_fst).neg
    have h2 : Measurable fun p : Ω × ℂ => startMob (-(x p.1)) I (p.2 + I / ((n : ℂ) + 1)) := by
      unfold startMob
      exact (hx'.mul ((measurable_snd.add_const _).sub_const _)).div
        ((measurable_snd.add_const _).sub_const _)
    exact hF.comp (measurable_fst.prodMk h2)
  simp only [localCoord_tipChart, vertLim]
  exact (measurable_ofReal.comp (Measurable.liminf fun n => measurable_re.comp (h n))).add
    ((measurable_ofReal.comp
      (Measurable.liminf fun n => measurable_im.comp (h n))).mul_const _)

attribute [local irreducible] vertLim extendFrom

/-- The launch read from one good curve. -/
theorem slitChartOf_tipChart {c : SlitCode} {a : Passage} {u τ : ℝ} {F : ℂ → ℂ} {x : ℂ}
    (hd : DifferentiableOn ℂ (localCoord (tipChart F x)) H)
    (hb : BijOn (localCoord (tipChart F x)) H (c.dom (a.pos '' Icc u τ)))
    (hc : ContinuousOn (tipChart F x) (closure half))
    (h0 : tipChart F x (pt 0) = pt (a.pos τ))
    (ht : ∀ y ∈ closure half, tipChart F x y = pt (a.pos τ) → y = pt 0)
    (hm : Measurable fun p : Unit × ℂ => localCoord (tipChart F x) p.2) :
    ∃ α : ℂ → ℝ, SlitChartOf c ⟨Word.bare, tipChart F x, α⟩ a u τ := by
  obtain ⟨θ, L, -, -, hθ⟩ := exists_chart_lifts
    (F := fun _ : Unit => localCoord (tipChart F x)) hm
  refine ⟨fun w => θ ((), w), ⟨hd, hb, hc, h0, fun w _ => ?_, ht, 0, ?_⟩⟩
  · rfl
  · simp only [add_zero]
    exact (hθ () hd hb.injOn).1

/-- Piece A: measurable normalized charts of the slit disks. -/
theorem slitCharts : SlitCharts := by
  choose F x hF hx hFd hgood using exists_tipStart
  have hm : ∀ c, Measurable fun p : Curve × ℂ =>
      localCoord (tipChart (F c p.1) (x c p.1)) p.2 :=
    fun c => measurable_tipChart (hF c) (hx c)
  refine ⟨fun c q => tipChart (F c q) (x c q), fun c a r u τ σ hc => ?_, hm⟩
  obtain ⟨htip, hK, hfin⟩ := tipGood_piece hc
  show ∃ α : ℂ → ℝ, SlitChartOf c
    ⟨Word.bare, tipChart (F c (a.piece u τ)) (x c (a.piece u τ)), α⟩ a u τ
  have hdom : slitDomain c (a.piece u τ) = c.dom (a.pos '' Icc u τ) := by
    rw [← hK]
    exact if_pos htip.1
  generalize a.piece u τ = q at htip hfin hdom ⊢
  obtain ⟨hcont, heq, hx1, hxp, hun⟩ := hgood c _ htip
  obtain ⟨hd, hb⟩ := hFd c q
  rw [hdom] at hb
  rw [hfin] at hxp hun
  obtain ⟨h1, h2, h3, h4, h5⟩ := tipChart_spec hd hb hcont heq hx1 hxp hun
  have hmw : Measurable fun p : Unit × ℂ => localCoord (tipChart (F c q) (x c q)) p.2 :=
    measurable_tipChart (F := fun _ : Unit => F c q) (x := fun _ => x c q)
      ((hF c).comp (measurable_const.prodMk measurable_snd)) measurable_const
  exact slitChartOf_tipChart h1 h2 h3 h4 h5 hmw

end IGBlueprint.Lib.N27_3
