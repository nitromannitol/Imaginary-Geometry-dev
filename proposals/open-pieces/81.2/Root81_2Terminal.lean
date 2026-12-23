import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S81Ends
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.SphereTopology













/-!
# Root of `Domination on two ends` (node 81.2)

The node is proved from the text of 81.1, the text of 78.1 with one added clause on its
experiments (`ExperimentsEndWell`), and the pieces
`Cover`, `StubMeasurability`, `Truncation`,
`InitialGivenObservation`, `TerminalFromObservation`, `ReversedEnds`.

The argument.  Only one side is read from experiments: on a countable cover, at an early enough
level, the two stubs have a law absolutely continuous with respect to
(canonical law for the first statistic) × (some law).  The same applied to the inverted reversed
pair gives that the second stub alone is dominated by the canonical law for the second statistic,
and two measure facts give the product.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root812

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology


/-! ### Node texts, word for word -/

def T81_1 : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
    OrderedResampling p P →
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧ windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)

def T81_2 : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ) (P : Measure DirectedPair),
    fixedEnds p j P →
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair, Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧
      P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n, ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ))

example : T81_1 := n81_1
example : T81_2 := n81_2

/-! ### Pieces -/

/-- The retained data and the single-tip event are measurable up to null sets. -/
def StubMeasurability : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ s t : ℝ,
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P ∧
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P

/-- The canonical stub is the law of a measurable observation. -/
def CanonicalMeasurability : Prop := ∀ (p : PairParameters), p.good → ∀ (m : ℕ) (β : ℝ),
  AEMeasurable (fun a : PlaneRay => a.prefixTo (-(m : ℝ)))
    (wpLaw p.q p.ρ (-β/Real.sqrt p.q))

/-- An earlier stub is one measurable function of a later stub. -/
def Truncation : Prop := ∀ s t : ℝ, s ≤ t → ∃ f : Curve → Curve, Measurable f ∧
  (∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair), OrderedResampling p P →
    ∀ᵐ x ∂P, orderedPrefix x.1 s = f (orderedPrefix x.1 t)) ∧
  (∀ (p : PairParameters), p.good → ∀ β : ℝ,
    ∀ᵐ e ∂wpLaw p.q p.ρ (-β/Real.sqrt p.q), e.prefixTo s = f (e.prefixTo t))

/-- An experiment of 78.1 over the single-tip event at the two levels. -/
def baseExperiment (p : PairParameters) (P : Measure DirectedPair) (s t : ℝ)
    (R : Measure OuterTrial) : Prop :=
  0 < P {x | singleEnds x.1 s t} ∧
  R.map OuterTrial.full = P.restrict {x | singleEnds x.1 s t} ∧
  OuterTrial.observationKernel p R ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p R R' D

def onSuccess (R : Measure OuterTrial) : Measure OuterTrial := R.restrict {x | x.test = true}

/-- Given the outer observation, the initial stub at an early level is dominated by the canonical
law for the first winding statistic. -/
def InitialGivenObservation : Prop := ∀ (p : PairParameters), p.good → ∀ (j : ℝ × ℝ)
  (P : Measure DirectedPair), fixedEnds p j P →
  ∀ (s t : ℝ) (R : Measure OuterTrial), baseExperiment p P s t R →
  ∃ (D : ℕ → Set OuterTrial) (l : ℕ → ℕ), (∀ k, MeasurableSet (D k)) ∧
    onSuccess R (⋃ k, D k)ᶜ = 0 ∧
    ∀ k, ((onSuccess R).restrict (D k)).map
        (fun x => (orderedPrefix x.full.1 (-(l k : ℝ)), x.observation)) ≪
      (canonicalStub p j.1 (-(l k : ℝ))).prod
        (((onSuccess R).restrict (D k)).map OuterTrial.observation)

/-- On success the first observed line meets the end of the crossing path before it meets the
pole. The definitions of an experiment do not give this: they ask of an observed line only that it
ends at the pole. -/
def EndsBeforePole (R : Measure OuterTrial) : Prop :=
  ∀ᵐ x ∂onSuccess R,
    x.observation.paths.1.firstTime {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
      x.observation.paths.1.firstTime {pole}

/-- The inverted terminal stub at an early level is read from the outer observation. -/
def TerminalFromObservation : Prop := ∀ (p : PairParameters), p.good →
  ∀ (P : Measure DirectedPair), OrderedResampling p P →
  ∀ (s t : ℝ) (R : Measure OuterTrial), baseExperiment p P s t R → EndsBeforePole R →
  ∃ g : ℕ → OuterObservation → Curve, (∀ l, Measurable (g l)) ∧
    ∀ᵐ x ∂onSuccess R, ∃ l₀ : ℕ, ∀ l ≥ l₀,
      orderedPrefix (invertedReverse x.full.1) (-(l : ℝ)) = g l x.observation

def T77_2 : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good →
    OrderedResampling p P →
    ∀ j : Bool, let J := if j then P.map directedReverse else P
      let v := if j then p.swap else p
      (∀ᵐ x ∂J, stubGeometry x.1 ∧ stubGeometry x.2) ∧
      ∀ τ : Curve → ℝ, Measurable τ →
        let N := J.restrict {x | singleTip x.1 (τ x.1)}
        Conditional N Prod.fst Prod.snd (fun A M => prefixProduct v A (τ A) M)

end IGBlueprint.Root812

/-! ### Copies from the library, which cannot be imported here (it reads another copy of the node data) -/

section Copy_Kap
namespace IGBlueprint.P34
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray Set Filter Topology Metric
open scoped NNReal Real
variable {e : PlaneRay}

theorem sig_onto {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ t, sig t = x := by
  refine ⟨Real.log (x/(1-x)),?_⟩
  have h1 : 0 < 1-x := sub_pos.2 hx.2
  unfold sig
  rw [Real.exp_log (div_pos hx.1 h1)]
  field_simp
  ring

structure Kap (e : PlaneRay) (κ : ℝ → ℝ) : Prop where
  mono : StrictMono κ
  cont : Continuous κ
  mem : ∀ t, κ t ∈ Ioo (0 : ℝ) 1
  onto : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t, κ t = x
  run : ∀ t, e.path.run (κ t) = pt (e.η t)
  run0 : e.path.run 0 = pt 0
  run1 : e.path.run 1 = pole

theorem exists_kap (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) : ∃ κ, Kap e κ := by
  obtain ⟨E,h1,h2,h3,h4,h5⟩ := N30_1RawClock.exists_raw_clock (p := rawPath hg ht) fun a b hab => by
    by_contra! hn
    have hab' : (a : ℝ) < b := hab
    obtain ⟨x,hax,hxb⟩ := exists_between hab'
    obtain ⟨y,hxy,hyb⟩ := exists_between hxb
    obtain ⟨u,hu⟩ := sig_onto ⟨a.2.1.trans_lt hax,hxb.trans_le b.2.2⟩
    obtain ⟨v,hv⟩ := sig_onto ⟨a.2.1.trans_lt (hax.trans hxy),hyb.trans_le b.2.2⟩
    have huv : u < v := sig_strictMono.lt_iff_lt.1 (by rw [hu,hv]; exact hxy)
    have key (w : ℝ) (hw : w ∈ Icc u v) : pathFun e (sig w) = pathFun e a := by
      refine hn ⟨sig w,sig_mem w⟩ ⟨?_,?_⟩
      · change (a : ℝ) ≤ sig w
        exact hax.le.trans (hu ▸ sig_strictMono.monotone hw.1)
      · change sig w ≤ (b : ℝ)
        exact (sig_strictMono.monotone hw.2).trans (hv ▸ hyb.le)
    refine not_const_eta hg huv fun w hw => OnePoint.coe_injective (?_ : pt _ = pt _)
    rw [←pathFun_sig,←pathFun_sig,key w hw,key u ⟨le_rfl,huv.le⟩]
  rw [←path_eq_ofRaw hg ht] at h5
  have hsc : Continuous sig := by unfold sig; exact Real.continuous_exp.div (by fun_prop) fun u => by positivity
  refine ⟨fun t => (E ⟨sig t,sig_mem t⟩ : ℝ),⟨fun s t hst => h1 (sig_strictMono hst),?_,fun t => ⟨?_,?_⟩,fun x hx => ?_,
    fun t => ?_,?_,?_⟩⟩
  · exact continuous_subtype_val.comp (E.continuous.comp (hsc.subtype_mk _))
  · have := h1 (show (0 : unitInterval) < ⟨sig t,sig_mem t⟩ from sig_pos t)
    rw [h3] at this; exact this
  · have := h1 (show (⟨sig t,sig_mem t⟩ : unitInterval) < 1 from sig_lt_one t)
    rw [h4] at this; exact this
  · obtain ⟨y,hy⟩ := E.surjective ⟨x,hx.1.le,hx.2.le⟩
    have y0 : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 fun h => by
      have : y = 0 := Subtype.ext h.symm
      rw [this,h3] at hy; exact hx.1.ne (congrArg Subtype.val hy)
    have y1 : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 fun h => by
      have : y = 1 := Subtype.ext h
      rw [this,h4] at hy; exact hx.2.ne' (congrArg Subtype.val hy)
    obtain ⟨t,hty⟩ := sig_onto ⟨y0,y1⟩
    refine ⟨t,?_⟩
    have : (⟨sig t,sig_mem t⟩ : unitInterval) = y := Subtype.ext hty
    simp only [this,hy]
  · rw [h5]; exact pathFun_sig e t
  · have := h5 0; rw [h3] at this; exact this.trans (pathFun_zero e)
  · have := h5 1
    rw [h4] at this
    refine this.trans ?_
    change pathFun e 1 = pole
    unfold pathFun
    simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num,lt_irrefl,↓reduceIte]

namespace Kap
variable {κ : ℝ → ℝ} (h : Kap e κ)
include h

theorem bot : Tendsto κ atBot (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans (h.mem t).1,fun b hb => ?_⟩
  obtain ⟨t,ht⟩ := h.onto (min (b/2) (1/2)) ⟨by positivity,(min_le_right _ _).trans_lt (by norm_num)⟩
  filter_upwards [eventually_le_atBot t] with s hs
  exact (h.mono.monotone hs).trans_lt (ht ▸ (min_le_left _ _).trans_lt (by linarith))

theorem top : Tendsto κ atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => Eventually.of_forall fun t => (h.mem t).2.trans hb⟩
  obtain ⟨t,ht⟩ := h.onto (max ((a+1)/2) (1/2)) ⟨lt_max_of_lt_right (by norm_num),max_lt (by linarith) (by norm_num)⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  refine lt_of_lt_of_le ?_ (h.mono.monotone hs)
  rw [ht]; exact lt_max_of_lt_left (by linarith)

/-- **The prefix of capacity `t` is the initial piece up to the time `κ t`.** -/
theorem part_eq (t : ℝ) : e.path.part 0 (κ t) = e.prefixTo t := by
  have hκ := (h.mem t).1
  let φ : ℝ → ℝ := fun x => if x ≤ 0 then 0 else κ (t+Real.log x)/κ t
  have hφ (x : ℝ) (hx : 0 < x) : φ x = κ (t+Real.log x)/κ t := by simp only [φ,not_le.2 hx,ite_false]
  have hF : ContinuousOn (fun s => e.path.run (0+(κ t-0)*s)) unitInterval :=
    ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  have h0 : φ 0 = 0 := by simp [φ]
  have hle (x : ℝ) (hx : x ∈ unitInterval) (hx0 : 0 < x) : t+Real.log x ≤ t := by linarith [Real.log_nonpos hx.1 hx.2]
  have hmem : ∀ x ∈ unitInterval, φ x ∈ unitInterval := fun x hx => by
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [←h1,h0]; exact ⟨le_rfl,zero_le_one⟩
    · rw [hφ x h1]
      exact ⟨div_nonneg (h.mem _).1.le hκ.le,(div_le_one hκ).2 (h.mono.monotone (hle x hx h1))⟩
  have hc : ContinuousOn φ unitInterval := by
    intro x hx
    rcases hx.1.eq_or_lt with h1 | h1
    · subst h1
      have h2 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
        have h3 : Tendsto (fun x => κ (t+Real.log x)/κ t) (𝓝[>] 0) (𝓝 (0/κ t)) :=
          (h.bot.comp (tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero)).div_const _
        rw [zero_div] at h3
        exact h3.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (hφ x hx).symm)
      have h4 : ContinuousWithinAt φ (Ioi 0) 0 := by rw [ContinuousWithinAt,h0]; exact h2
      exact (continuousWithinAt_Ioi_iff_Ici.1 h4).mono fun y hy => hy.1
    · have h2 : ContinuousAt (fun x => κ (t+Real.log x)/κ t) x :=
        (h.cont.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h1.ne'))).div_const _
      exact (h2.congr (by filter_upwards [lt_mem_nhds h1] with y hy using (hφ y hy).symm)).continuousWithinAt
  have hm : MonotoneOn φ unitInterval := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [←h1,h0]; exact (hmem y hy).1
    · rw [hφ x h1,hφ y (h1.trans_le hxy)]
      exact div_le_div_of_nonneg_right (h.mono.monotone (by linarith [Real.log_le_log h1 hxy])) hκ.le
  have h1 : φ 1 = 1 := by rw [hφ 1 one_pos,Real.log_one,add_zero,div_self hκ.ne']
  unfold Curve.part PlaneRay.prefixTo
  rw [←N5_2.ofFun_comp hF hmem hc hm h0 h1]
  refine N5_2.ofFun_congr fun x hx => ?_
  simp only [Function.comp_apply]
  rcases hx.1.eq_or_lt with h2 | h2
  · rw [←h2,h0]; simp only [mul_zero,add_zero,le_refl,ite_true]; exact h.run0
  · rw [hφ x h2,zero_add,sub_zero,mul_div_cancel₀ _ hκ.ne',h.run,ite_eq_right (not_le.2 h2)]

end Kap

theorem trace_prefix (hg : e.generated) (s : ℝ) : (e.prefixTo s).trace = pt '' e.trace s := by
  have h1 : e.prefixTo s = Curve.ofFun fun x => pt (N24_5Ray.arcFun e s x) := by
    unfold PlaneRay.prefixTo N24_5Ray.arcFun
    congr 1; funext x
    split_ifs <;> rfl
  have h2 : ContinuousOn (fun x => pt (N24_5Ray.arcFun e s x)) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (N24_5Ray.continuousOn_arcFun hg s)
  rw [h1,N5_2.trace_ofFun h2,←N24_5Ray.image_arcFun e s,image_image]

end IGBlueprint.P34
end Copy_Kap

section Copy_RayCode
set_option autoImplicit false
noncomputable section Nc_Copy_RayCode
open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N77_5RayCode

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric
  CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

/-- The initial piece of a ray, with its starting point. -/
def initial (η : ℝ → ℂ) (q : ℝ) : Set ℂ := insert 0 (η '' Iic q)

/-- The paths which start at `0` and end at infinity. -/
def Ends : Set C(ℝ, ℂ) := {η | Tendsto η atBot (𝓝 0) ∧ Tendsto η atTop (Bornology.cobounded ℂ)}

theorem measurableSet_ends : MeasurableSet Ends := by
  have h1 : {η : C(ℝ, ℂ) | Tendsto η atBot (𝓝 0)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, ⋂ _ : t ≤ -(N : ℝ), {η : C(ℝ, ℂ) | ‖η t‖ ≤ 1 / ((m : ℝ) + 1)} := by
    ext η
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h m
      have h0 := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_le_const
        (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
      obtain ⟨a, ha⟩ := eventually_atBot.1 h0
      obtain ⟨N, hN⟩ := exists_nat_ge (-a)
      exact ⟨N, fun t ht => ha t (by linarith)⟩
    · intro h
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      filter_upwards [eventually_le_atBot (-(N : ℝ))] with t ht
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hN t ht) hm
  have h2 : {η : C(ℝ, ℂ) | Tendsto η atTop (Bornology.cobounded ℂ)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, ⋂ _ : (N : ℝ) ≤ t, {η : C(ℝ, ℂ) | (m : ℝ) ≤ ‖η t‖} := by
    ext η
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    rw [← tendsto_norm_atTop_iff_cobounded]
    constructor
    · intro h m
      obtain ⟨a, ha⟩ := eventually_atTop.1 (h.eventually_ge_atTop (m : ℝ))
      obtain ⟨N, hN⟩ := exists_nat_ge a
      exact ⟨N, fun t ht => ha t (le_trans hN ht)⟩
    · intro h
      rw [Filter.tendsto_atTop]
      intro b
      obtain ⟨m, hm⟩ := exists_nat_ge b
      obtain ⟨N, hN⟩ := h m
      filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
      exact le_trans hm (hN t ht)
  have hc (t : ℝ) : Continuous (fun η : C(ℝ, ℂ) => ‖η t‖) := (continuous_eval_const t).norm
  have hcl1 : ∀ m : ℕ, ∀ N : ℕ, IsClosed
      (⋂ t : ℝ, ⋂ _ : t ≤ -(N : ℝ), {η : C(ℝ, ℂ) | ‖η t‖ ≤ 1 / ((m : ℝ) + 1)}) := fun m N =>
    isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le (hc t) continuous_const
  have hcl2 : ∀ m : ℕ, ∀ N : ℕ, IsClosed
      (⋂ t : ℝ, ⋂ _ : (N : ℝ) ≤ t, {η : C(ℝ, ℂ) | (m : ℝ) ≤ ‖η t‖}) := fun m N =>
    isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const (hc t)
  show MeasurableSet ({η : C(ℝ, ℂ) | Tendsto η atBot (𝓝 0)} ∩
    {η : C(ℝ, ℂ) | Tendsto η atTop (Bornology.cobounded ℂ)})
  refine MeasurableSet.inter ?_ ?_
  · rw [h1]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => (hcl1 m N).measurableSet
  · rw [h2]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => (hcl2 m N).measurableSet

/-! ## The initial pieces as compact sets -/

/-- The initial piece run through on the unit interval. -/
def run (η : ℝ → ℂ) (q : ℝ) (u : unitInterval) : ℂ :=
  if (u : ℝ) = 0 then 0 else η (q + Real.log u)

theorem continuous_run {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    Continuous (run η q) := by
  have h : Continuous fun x : ℝ => if x ≤ 0 then (0 : ℂ) else η (q + Real.log x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [if_pos (le_of_lt hy)]
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr (fun y hy => ?_) (by simp)
        rw [if_pos (mem_Iic.1 hy)]
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have hl : Tendsto (fun y : ℝ => q + Real.log y) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ q Real.tendsto_log_nhdsGT_zero
        show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (if (0 : ℝ) ≤ 0 then (0 : ℂ) else η (q + Real.log 0)))
        rw [if_pos le_rfl]
        refine (h0.comp hl).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [if_neg (not_le.2 hy)]
        rfl
    · have : ContinuousAt (fun y => η (q + Real.log y)) x :=
        hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hx.ne'))
      refine this.congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [if_neg (not_le.2 hy)]
  refine (h.comp continuous_subtype_val).congr fun u => ?_
  unfold run
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · have : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
    simp [hu, this]

theorem range_run (η : ℝ → ℂ) (q : ℝ) : range (run η q) = initial η q := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    unfold run
    split_ifs with hu
    · exact mem_insert _ _
    · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      have := Real.log_nonpos hpos.le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, by simp [run]⟩
    · have hle : Real.exp (t - q) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mem_Iic.1 ht
        linarith
      refine ⟨⟨Real.exp (t - q), (Real.exp_pos _).le, hle⟩, ?_⟩
      unfold run
      rw [if_neg (Real.exp_pos _).ne', Real.log_exp]
      congr 1
      ring

theorem isCompact_initial {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (q : ℝ) :
    IsCompact (initial η q) := by
  rw [← range_run]
  exact isCompact_range (continuous_run hη h0 q)

/-- The initial piece as a compact set. -/
def piece (q : ℝ) (η : Ends) : NonemptyCompacts ℂ :=
  ⟨⟨initial η.1 q, isCompact_initial η.1.continuous η.2.1 q⟩, ⟨0, mem_insert _ _⟩⟩

/-- A finite stretch of the initial piece. -/
def stretch (q : ℝ) (n : ℕ) (η : C(ℝ, ℂ)) : NonemptyCompacts ℂ :=
  ⟨⟨insert 0 (η '' Icc (q - n) q), (isCompact_Icc.image η.continuous).insert 0⟩,
    ⟨0, mem_insert _ _⟩⟩

theorem continuous_stretch (q : ℝ) (n : ℕ) : Continuous (stretch q n) := by
  refine continuous_iff_continuousAt.2 fun η => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id : Tendsto id (𝓝 η) (𝓝 η))) (Icc (q - n) q) isCompact_Icc
  have h := (Metric.tendstoUniformlyOn_iff.1 hu) (ε / 2) (by positivity)
  filter_upwards [h] with ζ hζ
  have hd : dist (stretch q n ζ) (stretch q n η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · refine ⟨η t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, ?_⟩
        rw [dist_comm]
        exact (hζ t ht).le
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · exact ⟨ζ t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, (hζ t ht).le⟩
  exact lt_of_le_of_lt hd (by linarith)

theorem tendsto_stretch (q : ℝ) (η : Ends) :
    Tendsto (fun n => stretch q n η.1) atTop (𝓝 (piece q η)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h0 := Metric.tendsto_nhds.1 η.2.1 (ε / 2) (by positivity)
  obtain ⟨a, ha⟩ := eventually_atBot.1 h0
  obtain ⟨N, hN⟩ := exists_nat_ge (q - a)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hd : dist (stretch q n η.1) (piece q η) ≤ ε / 2 := by
    rw [Metric.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      refine ⟨x, ?_, by rw [dist_self]; positivity⟩
      exact insert_subset_insert (image_mono (fun t ht => mem_Iic.2 ht.2)) hx
    · rintro x (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, mem_insert _ _, by rw [dist_self]; positivity⟩
      · by_cases hq : q - n ≤ t
        · exact ⟨η.1 t, mem_insert_of_mem _ ⟨t, ⟨hq, ht⟩, rfl⟩, by rw [dist_self]; positivity⟩
        · refine ⟨0, mem_insert _ _, (ha t ?_).le⟩
          linarith [not_le.1 hq]
  exact lt_of_le_of_lt hd (by linarith)

theorem measurable_piece (q : ℝ) : Measurable (piece q) := by
  refine measurable_of_tendsto_metrizable (f := fun n (η : Ends) => stretch q n η.1)
    (fun n => ((continuous_stretch q n).comp continuous_subtype_val).measurable) ?_
  exact tendsto_pi_nhds.2 fun η => tendsto_stretch q η

/-! ## The path -/

/-- The path of a ray on the unit interval. -/
def rawFun (η : ℝ → ℂ) (u : unitInterval) : Sph :=
  if (u : ℝ) ≤ 0 then pt 0 else if (u : ℝ) < 1 then pt (η (Real.log ((u : ℝ) / (1 - u))))
    else pole

theorem continuous_rawFun {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    (h1 : Tendsto η atTop (Bornology.cobounded ℂ)) : Continuous (rawFun η) := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else if x < 1 then
    pt (η (Real.log (x / (1 - x)))) else pole with hF
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hmid : ∀ x : ℝ, 0 < x → x < 1 →
      ContinuousAt (fun y => pt (η (Real.log (y / (1 - y))))) x := by
    intro x hx hx1
    have h1x : (0 : ℝ) < 1 - x := by linarith
    have hd : ContinuousAt (fun y : ℝ => y / (1 - y)) x :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1x.ne'
    have hl : ContinuousAt (fun y : ℝ => Real.log (y / (1 - y))) x :=
      hd.log (div_pos hx h1x).ne'
    exact hpt.continuousAt.comp (hη.continuousAt.comp hl)
  have hzero : Tendsto (fun y : ℝ => pt (η (Real.log (y / (1 - y))))) (𝓝[>] 0) (𝓝 (pt 0)) := by
    have hd : Tendsto (fun y : ℝ => y / (1 - y)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun y : ℝ => y / (1 - y)) 0 :=
          continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
        exact div_pos hy.1 (by linarith [hy.2])
    exact (hpt.tendsto 0).comp (h0.comp (Real.tendsto_log_nhdsGT_zero.comp hd))
  have hone : Tendsto (fun y : ℝ => pt (η (Real.log (y / (1 - y))))) (𝓝[<] 1) (𝓝 pole) := by
    have hd : Tendsto (fun y : ℝ => y / (1 - y)) (𝓝[<] 1) atTop := by
      have hs : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun y : ℝ => 1 - y) (𝓝 1) (𝓝 (1 - 1)) :=
            tendsto_const_nhds.sub tendsto_id
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact sub_pos.2 (mem_Iio.1 hy)
      have hinv := tendsto_inv_nhdsGT_zero.comp hs
      have hid : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      exact (Filter.Tendsto.pos_mul_atTop one_pos hid hinv).congr fun y => by
        simp [div_eq_mul_inv]
    have hcob : Tendsto (fun y : ℝ => η (Real.log (y / (1 - y)))) (𝓝[<] 1) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
      exact h1.comp (Real.tendsto_log_atTop.comp hd)
    exact OnePoint.tendsto_coe_infty.comp hcob
  have h : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := pt 0)).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [hF, le_of_lt (mem_Iio.1 hy)]
    · subst hx
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · refine (continuousWithinAt_const (b := pt 0)).congr (fun y hy => ?_) (by simp [hF])
        simp [hF, mem_Iic.1 hy]
      · rw [← continuousWithinAt_Ioi_iff_Ici]
        have h00 : F 0 = pt 0 := by simp [hF]
        show Tendsto F (𝓝[>] 0) (𝓝 (F 0))
        rw [h00]
        refine hzero.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
        simp [hF, not_le.2 hy.1, hy.2]
    rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · refine (hmid x hx hx1).congr ?_
      filter_upwards [Ioo_mem_nhds hx hx1] with y hy
      simp [hF, not_le.2 hy.1, hy.2]
    · subst hx1
      have h11 : F 1 = pole := by
        simp only [hF]
        rw [if_neg (by norm_num), if_neg (by norm_num)]
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · rw [← continuousWithinAt_Iio_iff_Iic]
        show Tendsto F (𝓝[<] 1) (𝓝 (F 1))
        rw [h11]
        refine hone.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with y hy
        simp [hF, not_le.2 hy.1, hy.2]
      · refine (continuousWithinAt_const (b := pole)).congr (fun y hy => ?_) h11
        have hy' : 1 ≤ y := mem_Ici.1 hy
        simp only [hF]
        rw [if_neg (by linarith), if_neg (not_lt.2 hy')]
    · refine (continuousAt_const (y := pole)).congr ?_
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      have hy' : 1 < y := hy
      simp only [hF]
      rw [if_neg (by linarith), if_neg (not_lt.2 hy'.le)]
  exact (h.comp continuous_subtype_val).congr fun u => rfl

/-- The path as a parametrised curve. -/
def raw (η : Ends) : RawCurve :=
  ⟨rawFun η.1, continuous_rawFun η.1.continuous η.2.1 η.2.2⟩

theorem measurable_raw : Measurable raw := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  change Measurable fun η : Ends => rawFun η.1 u
  unfold rawFun
  split_ifs
  · exact measurable_const
  · exact (OnePoint.continuous_coe.comp
      ((continuous_eval_const _).comp continuous_subtype_val)).measurable
  · exact measurable_const

theorem path_eq (e : PlaneRay) (η : Ends) (he : ⇑η.1 = e.η) : e.path = Curve.ofRaw (raw η) := by
  unfold PlaneRay.path Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, raw η u = (fun t : ℝ => if t ≤ 0 then pt 0 else if t < 1 then
      pt (e.η (Real.log (t / (1 - t)))) else pole) u := by
    intro u
    change rawFun η.1 u = _
    rw [he]
    rfl
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else if t < 1 then
      pt (e.η (Real.log (t / (1 - t)))) else pole) u) ⟨raw η, hraw⟩
  exact ContinuousMap.ext fun u => (hs u).trans (hraw u).symm

/-- Curves at matching cost zero have the same initial images. -/
theorem initial_images {f g : RawCurve} (h : matchCost f g = 0) (s : unitInterval) :
    ∃ σ : unitInterval, f '' Iic s = g '' Iic σ := by
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval,
      ∀ u, sdist (f u) (g (e u)) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : matchCost f g < 1 / ((n : ℝ) + 1) := by rw [h]; positivity
    unfold matchCost at hlt
    obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
      (show {r | ∃ e : unitInterval ≃o unitInterval,
        r = sSup (range fun u => sdist (f u) (g (e u)))}.Nonempty from
        ⟨_, OrderIso.refl _, rfl⟩) hlt
    refine ⟨e, fun u => lt_of_le_of_lt (le_csSup ?_ (mem_range_self u)) hr⟩
    exact ⟨Real.pi, by rintro _ ⟨v, rfl⟩; exact CurveBorel.sdist_le_pi _ _⟩
  choose e he using hex
  obtain ⟨σ, -, φ, hφ, hσ⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n s)
    fun _ => mem_univ _
  have hlim : ∀ (u : ℕ → unitInterval) (a b : unitInterval) (ψ : ℕ → ℕ), StrictMono ψ →
      Tendsto u atTop (𝓝 a) → Tendsto (fun n => e (ψ n) (u n)) atTop (𝓝 b) → f a = g b := by
    intro u a b ψ hψ hu hv
    have h1 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop
        (𝓝 (dist (f a) (g b))) :=
      ((f.continuous.tendsto a).comp hu).dist ((g.continuous.tendsto b).comp hv)
    have h2 : Tendsto (fun n => dist (f (u n)) (g (e (ψ n) (u n)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine le_trans (CurveBorel.dist_le_sdist _ _) (le_trans (he (ψ n) (u n)).le ?_)
      have : (n : ℝ) ≤ ψ n := by exact_mod_cast hψ.id_le n
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)
  refine ⟨σ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨b, -, ψ, hψ, hb⟩ := isCompact_univ.tendsto_subseq (x := fun n => e (φ n) u)
      fun _ => mem_univ _
    have hbσ : b ≤ σ := le_of_tendsto_of_tendsto' hb (hσ.comp hψ.tendsto_atTop)
      fun n => (e (φ (ψ n))).monotone hu
    refine ⟨b, hbσ, ?_⟩
    exact (hlim (fun _ => u) u b (φ ∘ ψ) (hφ.comp hψ) tendsto_const_nhds hb).symm
  · rintro _ ⟨v, hv, rfl⟩
    rcases lt_or_eq_of_le (mem_Iic.1 hv) with hlt | heq
    · have hev : ∀ᶠ n in atTop, v ≤ e (φ n) s :=
        (hσ.eventually (Ioi_mem_nhds hlt)).mono fun _ hn => le_of_lt hn
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      set u : ℕ → unitInterval := fun n => (e (φ (n + N))).symm v with hu
      have hus : ∀ n, u n ≤ s := by
        intro n
        have := (e (φ (n + N))).symm.monotone (hN (n + N) (by omega))
        simpa [hu] using this
      obtain ⟨a, -, ψ, hψ, ha⟩ := isCompact_univ.tendsto_subseq (x := u) fun _ => mem_univ _
      have has : a ≤ s := le_of_tendsto' ha fun n => hus _
      refine ⟨a, has, ?_⟩
      refine hlim (u ∘ ψ) a v (fun n => φ (ψ n + N)) (fun i j hij => hφ ?_) ha ?_
      · have := hψ hij; omega
      · refine tendsto_const_nhds.congr fun n => ?_
        simp [hu]
    · subst heq
      exact ⟨s, mem_Iic.2 le_rfl, hlim (fun _ => s) s v φ hφ tendsto_const_nhds hσ⟩

/-! ## The parametrisation is pinned down by the capacities -/

/-- A Borel version of the capacity. -/
def cap : NonemptyCompacts ℂ → ℝ := Classical.choose N24_3.exists_measurable_hullCapacity

theorem measurable_cap : Measurable cap :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).1

theorem cap_eq {K : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull) :
    cap K = N23_1.hullCapacity K :=
  (Classical.choose_spec N24_3.exists_measurable_hullCapacity).2 hK

/-- Rays which leave `0` at once, with each rational initial piece of the right capacity. -/
def Clocked : Set Ends :=
  {η | ∀ q : ℚ, (∃ t : ℚ, (t : ℝ) ≤ q ∧ η.1 t ≠ 0) ∧ cap (piece q η) = q}

theorem measurableSet_clocked : MeasurableSet Clocked := by
  have h : Clocked = ⋂ q : ℚ, (⋃ t : ℚ, ⋃ _ : (t : ℝ) ≤ q, {η : Ends | η.1 t ≠ 0}) ∩
      {η : Ends | cap (piece q η) = q} := by
    ext η
    simp [Clocked]
  rw [h]
  refine MeasurableSet.iInter fun q => MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_
    exact (isOpen_ne_fun ((continuous_eval_const _).comp continuous_subtype_val)
      continuous_const).measurableSet
  · exact measurableSet_eq_fun (measurable_cap.comp (measurable_piece q)) measurable_const

theorem piece_mem {η : Ends} {q : ℝ} (hn : ∃ t : ℝ, t ≤ q ∧ η.1 t ≠ 0) :
    piece q η ∈ N23_1.ExteriorHull := by
  have hc := continuous_run η.1.continuous η.2.1 q
  have hcp : Continuous fun u => (pt (run η.1 q u) : Sph) := OnePoint.continuous_coe.comp hc
  have himg : pt '' (piece q η : Set ℂ) = range fun u => pt (run η.1 q u) := by
    change pt '' initial η.1 q = _
    rw [← range_run, ← range_comp]
    rfl
  refine N23_1.mem_exteriorHull_of_continuum (mem_insert _ _) ?_ ?_ ?_
  · rw [himg]
    exact isConnected_range hcp
  · obtain ⟨t, ht, h0⟩ := hn
    refine ⟨pt 0, ⟨0, mem_insert _ _, rfl⟩, pt (η.1 t), ⟨_, mem_insert_of_mem _ ⟨t, ht, rfl⟩, rfl⟩,
      fun h => h0 (OnePoint.coe_injective h).symm⟩
  · rw [himg]
    have hq : IsQuotientMap (rangeFactorization fun u => pt (run η.1 q u)) :=
      IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
        (hcp.subtype_mk _)
    haveI : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact hq.locallyConnectedSpace

theorem capacity_mono {K L : NonemptyCompacts ℂ} (hK : K ∈ N23_1.ExteriorHull)
    (hL : L ∈ N23_1.ExteriorHull) (h : (K : Set ℂ) ⊆ L) :
    N23_1.hullCapacity K ≤ N23_1.hullCapacity L := by
  have hsub : unboundedComp (L : Set ℂ) ⊆ unboundedComp (K : Set ℂ) :=
    connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono h))
  rcases hsub.eq_or_ssubset with he | hs
  · have h1 := N23_1.reciprocal_hullChart hK
    have h2 := N23_1.reciprocal_hullChart hL
    have h1' : reciprocalDisk (L : Set ℂ) (N23_1.hullCapacity K) (N23_1.hullChart K) := by
      unfold reciprocalDisk at h1 ⊢
      rwa [he]
    exact (N26_1.reciprocalDisk_time_unique hL.1 h1' h2).le
  · exact (N24_3.hullCapacity_lt hK hL hs).le

theorem eq_of_path_eq {η ζ : Ends} (hη : η ∈ Clocked) (hζ : ζ ∈ Clocked)
    (h : Curve.ofRaw (raw η) = Curve.ofRaw (raw ζ)) : η = ζ := by
  have hm : ∀ (ξ : Ends), ξ ∈ Clocked → ∀ q : ℚ, piece q ξ ∈ N23_1.ExteriorHull ∧
      N23_1.hullCapacity (piece q ξ) = q := by
    intro ξ hξ q
    obtain ⟨⟨t, ht, h0⟩, hc⟩ := hξ q
    have hmem := piece_mem (η := ξ) (q := q) ⟨t, ht, h0⟩
    exact ⟨hmem, (cap_eq hmem).symm.trans hc⟩
  have himg : ∀ (ξ : Ends) (q : ℝ) (u : unitInterval),
      (u : ℝ) = Real.exp q / (1 + Real.exp q) → raw ξ '' Iic u = pt '' initial ξ.1 q := by
    intro ξ q u hu
    have he := Real.exp_pos q
    have hu1 : (u : ℝ) < 1 := by rw [hu, div_lt_one (by positivity)]; linarith
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      change rawFun ξ.1 v ∈ _
      have hvu : (v : ℝ) ≤ u := hv
      unfold rawFun
      split_ifs with h0 h1
      · exact ⟨0, mem_insert _ _, rfl⟩
      · have hv0 : (0 : ℝ) < v := not_le.1 h0
        refine ⟨_, mem_insert_of_mem _ ⟨_, ?_, rfl⟩, rfl⟩
        have h1v : (0 : ℝ) < 1 - v := by linarith
        have hle : (v : ℝ) / (1 - v) ≤ Real.exp q := by
          rw [div_le_iff₀ h1v]
          rw [hu, le_div_iff₀ (by positivity)] at hvu
          nlinarith
        have := Real.log_le_log (div_pos hv0 h1v) hle
        rw [Real.log_exp] at this
        exact this
      · exact absurd (lt_of_le_of_lt hvu hu1) h1
    · rintro _ ⟨z, (rfl | ⟨t, ht, rfl⟩), rfl⟩
      · refine ⟨0, u.2.1, ?_⟩
        change rawFun ξ.1 0 = pt 0
        simp [rawFun]
      · have het := Real.exp_pos t
        have hle : Real.exp t ≤ Real.exp q := Real.exp_le_exp.2 ht
        have hv1 : Real.exp t / (1 + Real.exp t) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have hv0 : 0 < Real.exp t / (1 + Real.exp t) := by positivity
        refine ⟨⟨Real.exp t / (1 + Real.exp t), hv0.le, hv1.le⟩, ?_, ?_⟩
        · change Real.exp t / (1 + Real.exp t) ≤ (u : ℝ)
          rw [hu, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · change rawFun ξ.1 _ = _
          unfold rawFun
          rw [if_neg (not_le.2 hv0), if_pos hv1]
          have h2 : (Real.exp t / (1 + Real.exp t)) / (1 - Real.exp t / (1 + Real.exp t)) =
              Real.exp t := by
            have : (1 : ℝ) + Real.exp t ≠ 0 := by positivity
            field_simp
            ring
          change pt (ξ.1 (Real.log ((Real.exp t / (1 + Real.exp t)) /
            (1 - Real.exp t / (1 + Real.exp t))))) = pt (ξ.1 t)
          rw [h2, Real.log_exp]
  have hmc := matchCost_eq_zero_of_ofRaw_eq h
  have hsame : ∀ q : ℚ, initial η.1 q = initial ζ.1 q := by
    intro q
    have he := Real.exp_pos (q : ℝ)
    set u : unitInterval := ⟨Real.exp q / (1 + Real.exp q), by positivity,
      by rw [div_le_one (by positivity)]; linarith⟩ with hu
    obtain ⟨v, hv⟩ := initial_images hmc u
    rw [himg η q u rfl] at hv
    have hv1 : (v : ℝ) < 1 := by
      refine lt_of_le_of_ne v.2.2 fun h1 => ?_
      have : (pole : Sph) ∈ raw ζ '' Iic v := by
        refine ⟨v, mem_Iic.2 le_rfl, ?_⟩
        change rawFun ζ.1 v = pole
        unfold rawFun
        rw [h1, if_neg (by norm_num), if_neg (by norm_num)]
      rw [← hv] at this
      obtain ⟨z, -, hz⟩ := this
      exact OnePoint.coe_ne_infty z hz
    have hv0 : 0 < (v : ℝ) := by
      refine lt_of_le_of_ne v.2.1 fun h0 => ?_
      obtain ⟨⟨t, ht, hne⟩, -⟩ := hη q
      have : pt (η.1 t) ∈ raw ζ '' Iic v := by
        rw [← hv]
        exact ⟨_, mem_insert_of_mem _ ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwz⟩ := this
      have hw0 : (w : ℝ) ≤ 0 := by
        have : (w : ℝ) ≤ v := hw
        linarith
      change rawFun ζ.1 w = _ at hwz
      unfold rawFun at hwz
      rw [if_pos hw0] at hwz
      exact hne (OnePoint.coe_injective hwz).symm
    have h1v : (0 : ℝ) < 1 - v := by linarith
    set σ := Real.log ((v : ℝ) / (1 - v)) with hσ
    have hvσ : (v : ℝ) = Real.exp σ / (1 + Real.exp σ) := by
      rw [hσ, Real.exp_log (div_pos hv0 h1v)]
      have : (1 : ℝ) - v ≠ 0 := h1v.ne'
      field_simp
      ring
    rw [himg ζ σ v hvσ] at hv
    have hK : initial η.1 q = initial ζ.1 σ :=
      OnePoint.coe_injective.image_injective hv
    have hσq : σ = q := by
      obtain ⟨hmem, hc⟩ := hm η hη q
      refine le_antisymm ?_ ?_
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r
        have hsub : (piece r ζ : Set ℂ) ⊆ piece q η := by
          change initial ζ.1 r ⊆ initial η.1 q
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr2.le))
        have := capacity_mono hmr hmem hsub
        rw [hc, hcr] at this
        exact absurd hr1 (not_lt.2 this)
      · by_contra hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 hlt)
        obtain ⟨hmr, hcr⟩ := hm ζ hζ r
        have hsub : (piece q η : Set ℂ) ⊆ piece r ζ := by
          change initial η.1 q ⊆ initial ζ.1 r
          rw [hK]
          exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hr1.le))
        have := capacity_mono hmem hmr hsub
        rw [hc, hcr] at this
        exact absurd hr2 (not_lt.2 this)
    rw [hK, hσq]
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hη' := Metric.continuousAt_iff.1 (η.1.continuous.continuousAt (x := s)) (ε / 2) (by positivity)
  have hζ' := Metric.continuousAt_iff.1 (ζ.1.continuous.continuousAt (x := s)) (ε / 2) (by positivity)
  obtain ⟨d1, hd1, h1⟩ := hη'
  obtain ⟨d2, hd2, h2⟩ := hζ'
  have hd : 0 < min d1 d2 := lt_min hd1 hd2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - min d1 d2 < s by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s < s + min d1 d2 by linarith)
  have hne : ¬ initial η.1 b ⊆ initial η.1 a := by
    intro hsub
    have h3 := capacity_mono (hm η hη b).1 (hm η hη a).1 hsub
    rw [(hm η hη b).2, (hm η hη a).2] at h3
    have : (b : ℝ) ≤ a := h3
    linarith
  obtain ⟨z, hzb, hza⟩ := not_subset.1 hne
  have hfind : ∀ ξ : Ends, z ∈ initial ξ.1 b → z ∉ initial ξ.1 a →
      ∃ t : ℝ, (a : ℝ) < t ∧ t ≤ b ∧ ξ.1 t = z := by
    intro ξ hb ha
    rcases hb with rfl | ⟨t, ht, rfl⟩
    · exact absurd (mem_insert _ _) ha
    · exact ⟨t, not_le.1 fun hle => ha (mem_insert_of_mem _ ⟨t, hle, rfl⟩), ht, rfl⟩
  obtain ⟨t, hta, htb, htz⟩ := hfind η hzb hza
  obtain ⟨t', hta', htb', htz'⟩ := hfind ζ (hsame b ▸ hzb) (hsame a ▸ hza)
  have hclose : ∀ r : ℝ, (a : ℝ) < r → r ≤ b → dist r s < min d1 d2 := by
    intro r hr1 hr2
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have e1 := h1 (lt_of_lt_of_le (hclose t hta htb) (min_le_left _ _))
  have e2 := h2 (lt_of_lt_of_le (hclose t' hta' htb') (min_le_right _ _))
  rw [htz, dist_comm] at e1
  rw [htz'] at e2
  calc dist (η.1 s) (ζ.1 s) ≤ dist (η.1 s) z + dist z (ζ.1 s) := dist_triangle _ _ _
    _ ≤ ε := by linarith

/-! ## Generated rays -/

theorem continuous_of_generated {e : PlaneRay} (he : e.generated) : Continuous e.η :=
  continuous_iff_continuousAt.2 fun s =>
    ((he (s + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))

theorem reciprocal_of_generated {e : PlaneRay} (he : e.generated) (s : ℝ) :
    reciprocalDisk (initial e.η s) s (exteriorInverse (initial e.η s) s) :=
  ((he s).2.2.2 s le_rfl).2.1.1

theorem clocked_of_generated {e : PlaneRay} (he : e.generated) (η : Ends) (hη : ⇑η.1 = e.η) :
    η ∈ Clocked := by
  have hrec : ∀ s : ℝ, reciprocalDisk (piece s η : Set ℂ) s
      (exteriorInverse (piece s η : Set ℂ) s) := by
    intro s
    change reciprocalDisk (initial η.1 s) s (exteriorInverse (initial η.1 s) s)
    rw [hη]
    exact reciprocal_of_generated he s
  intro q
  have hmem : piece q η ∈ N23_1.ExteriorHull := ⟨mem_insert _ _, q, hrec q⟩
  refine ⟨?_, (cap_eq hmem).trans (N27_1.hullCapacity_eq (hrec q) (mem_insert _ _))⟩
  by_contra hno
  push Not at hno
  have hzero : ∀ s : ℝ, s ≤ q → initial η.1 s = {0} := by
    intro s hs
    have hz : ∀ t : ℝ, t ≤ q → η.1 t = 0 := by
      have hcl : IsClosed {t : ℝ | η.1 t = 0} := isClosed_eq η.1.continuous continuous_const
      intro t ht
      have hsub : Iio (q : ℝ) ⊆ closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
      have h2 : closure (Iio (q : ℝ) ∩ range ((↑) : ℚ → ℝ)) ⊆ {t : ℝ | η.1 t = 0} := by
        refine hcl.closure_subset_iff.2 ?_
        rintro _ ⟨hx, r, rfl⟩
        exact hno r (le_of_lt hx)
      have h3 := closure_mono (hsub.trans h2)
      rw [closure_Iio, hcl.closure_eq] at h3
      exact h3 ht
    apply Subset.antisymm
    · rintro z (rfl | ⟨t, ht, rfl⟩)
      · rfl
      · exact hz t (le_trans ht hs)
    · rintro z rfl
      exact mem_insert _ _
  have h1 : reciprocalDisk ({0} : Set ℂ) q (exteriorInverse (piece q η : Set ℂ) q) := by
    have := hrec q
    change reciprocalDisk (initial η.1 q) q _ at this
    rwa [hzero q le_rfl] at this
  have h2 : reciprocalDisk ({0} : Set ℂ) ((q : ℝ) - 1)
      (exteriorInverse (piece ((q : ℝ) - 1) η : Set ℂ) ((q : ℝ) - 1)) := by
    have := hrec ((q : ℝ) - 1)
    change reciprocalDisk (initial η.1 ((q : ℝ) - 1)) _ _ at this
    rwa [hzero _ (by linarith)] at this
  have := N26_1.reciprocalDisk_time_unique (mem_singleton 0) h1 h2
  linarith

/-- **The capacity parametrisation of a ray is a Borel function of its path.** -/
theorem exists_measurable_capRay :
    ∃ ψ : Curve → C(ℝ, ℂ), Measurable ψ ∧ ∀ e : PlaneRay, e.generated →
      Tendsto e.η atTop (Bornology.cobounded ℂ) → ⇑(ψ e.path) = e.η := by
  haveI : StandardBorelSpace Ends := measurableSet_ends.standardBorel
  haveI : StandardBorelSpace Clocked := measurableSet_clocked.standardBorel
  have hf : Measurable fun η : Clocked => Curve.ofRaw (raw η.1) :=
    CurveBorel.continuous_ofRaw.measurable.comp (measurable_raw.comp measurable_subtype_coe)
  have hinj : Function.Injective fun η : Clocked => Curve.ofRaw (raw η.1) := fun η ζ h =>
    Subtype.ext (eq_of_path_eq η.2 ζ.2 h)
  have hemb := hf.measurableEmbedding hinj
  obtain ⟨ψ, hψ, hcomp⟩ := hemb.exists_measurable_extend
    (g := fun η : Clocked => (η.1.1 : C(ℝ, ℂ)))
    (measurable_subtype_coe.comp measurable_subtype_coe) (fun _ => ⟨0⟩)
  refine ⟨ψ, hψ, fun e he hinf => ?_⟩
  let η : Ends := ⟨⟨e.η, continuous_of_generated he⟩, (he 0).1, hinf⟩
  have hη : η ∈ Clocked := clocked_of_generated he η rfl
  have h := congrFun hcomp ⟨η, hη⟩
  rw [path_eq e η rfl]
  change ⇑(ψ (Curve.ofRaw (raw η))) = e.η
  rw [show ψ (Curve.ofRaw (raw η)) = η.1 from h]
  rfl

end IGBlueprint.Lib.N77_5RayCode

end Nc_Copy_RayCode
end Copy_RayCode

section Copy_RayMeas
set_option autoImplicit false
noncomputable section Nc_Copy_RayMeas
open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N77_5RayMeas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ## The ray -/

/-- Every level has a time of the curve where the initial piece of the ray ends. -/
theorem prefix_nonempty {A : Curve} (h : stubGeometry A) (s : ℝ) :
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s}.Nonempty := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have hpos : 0 < (coordinateRay A).capTime A s := (h0 (s - 1)).trans_lt (hm (by linarith))
  rcases Set.eq_empty_or_nonempty
    {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s} with he | hne
  · rw [PlaneRay.capTime, he, Real.sInf_empty] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hne

/-- The ray of a proper curve runs off to infinity. -/
theorem tendsto_ray {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) :
    Tendsto (coordinateRay A).η atTop (Bornology.cobounded ℂ) := by
  have hg : (coordinateRay A).generated := h.2.1
  have hlim : Tendsto ((coordinateRay A).capTime A) atTop (𝓝 1) := h.2.2.2.2.2.2.1
  choose τ hτ using prefix_nonempty h
  have hle : ∀ s, (coordinateRay A).capTime A s ≤ τ s := fun s =>
    csInf_le ⟨0, fun t ht => ht.1.1⟩ (hτ s)
  have hτ1 : Tendsto τ atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hle fun s => (hτ s).1.2
  have hrun : ∀ s, A.run (τ s) = pt ((coordinateRay A).η s) := by
    intro s
    rw [← N31_6.finish_part A 0 (τ s), (hτ s).2, N27_1.PrefixState.finish_prefixTo hg]
  have h1 : Tendsto (fun s => pt ((coordinateRay A).η s)) atTop (𝓝 (A.run 1)) :=
    (((N17_2Window.continuous_run A).tendsto 1).comp hτ1).congr hrun
  have h2 : A.run 1 = pole := hA.2.1
  rw [h2] at h1
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty,
    tendsto_comap_iff]
  exact h1

/-- The capacity ray as a Borel function of the curve. -/
def rayη : Curve → C(ℝ, ℂ) := Classical.choose exists_measurable_capRay

theorem measurable_rayη : Measurable rayη := (Classical.choose_spec exists_measurable_capRay).1

theorem rayη_eq {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) :
    ⇑(rayη A) = (coordinateRay A).η := by
  have h1 := (Classical.choose_spec exists_measurable_capRay).2 (coordinateRay A) h.2.1
    (tendsto_ray hA h)
  have h2 : (coordinateRay A).path = A := h.1
  rw [h2] at h1
  exact h1

theorem rayη_mem {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) : rayη A ∈ N77_5RayCode.Ends := by
  have he := rayη_eq hA h
  have hg : (coordinateRay A).generated := h.2.1
  refine ⟨?_, ?_⟩
  · rw [he]; exact (hg 0).1
  · rw [he]; exact tendsto_ray hA h

/-! ## The initial pieces -/

/-- The initial piece of a ray as a parametrised curve. -/
def prefRaw (η : N77_5RayCode.Ends) (s : ℝ) : RawCurve :=
  ⟨fun u => pt (N77_5RayCode.run η.1 s u),
    OnePoint.continuous_coe.comp (continuous_run η.1.continuous η.2.1 s)⟩

/-- The initial piece, for all continuous maps. -/
def pref (s : ℝ) (η : C(ℝ, ℂ)) : Curve :=
  if h : η ∈ N77_5RayCode.Ends then Curve.ofRaw (prefRaw ⟨η, h⟩ s) else default

theorem measurable_pref (s : ℝ) : Measurable (pref s) := by
  refine Measurable.dite (s := N77_5RayCode.Ends) (f := fun η : N77_5RayCode.Ends => Curve.ofRaw (prefRaw η s))
    (g := fun _ => default) ?_ measurable_const measurableSet_ends
  refine CurveBorel.continuous_ofRaw.measurable.comp ?_
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  change Measurable fun η : N77_5RayCode.Ends => (pt (N77_5RayCode.run η.1 s u) : Sph)
  unfold N77_5RayCode.run
  split_ifs
  · exact measurable_const
  · exact (OnePoint.continuous_coe.comp
      ((continuous_eval_const _).comp continuous_subtype_val)).measurable

theorem pref_eq (s : ℝ) (e : PlaneRay) (η : C(ℝ, ℂ)) (hη : η ∈ N77_5RayCode.Ends) (he : ⇑η = e.η) :
    pref s η = e.prefixTo s := by
  unfold pref
  rw [dif_pos hη]
  unfold PlaneRay.prefixTo Curve.ofFun
  congr 1
  have hraw : ∀ u : unitInterval, prefRaw ⟨η, hη⟩ s u = (fun t : ℝ => if t ≤ 0 then pt 0 else
      pt (e.η (s + Real.log t))) u := by
    intro u
    change pt (N77_5RayCode.run η s u) = _
    unfold N77_5RayCode.run
    by_cases hu : (u : ℝ) = 0
    · simp [hu]
    · have h0 : ¬ (u : ℝ) ≤ 0 := fun hle => hu (le_antisymm hle u.2.1)
      simp [hu, h0, he]
  have hs := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u =
    (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) u) ⟨_, hraw⟩
  exact ContinuousMap.ext fun u => (hraw u).trans (hs u).symm

/-- The initial piece as a Borel function of the curve. -/
def prefMap (s : ℝ) (A : Curve) : Curve := pref s (rayη A)

theorem measurable_prefMap (s : ℝ) : Measurable (prefMap s) :=
  (measurable_pref s).comp measurable_rayη

theorem prefMap_eq {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (s : ℝ) :
    prefMap s A = orderedPrefix A s :=
  pref_eq s _ _ (rayη_mem hA h) (rayη_eq hA h)

end IGBlueprint.Lib.N77_5RayMeas
end Nc_Copy_RayMeas
end Copy_RayMeas
/-! ### Initial pieces of curves, reversal, the rays of two curves with a common initial piece -/

section P34_Curves
namespace IGBlueprint.P34
open IGBlueprint IGBlueprint.Lib MeasureTheory Set Filter Topology

/-- An initial piece of `ofFun F` is `F` on `[0, c]`, for any `c`. -/
theorem part_initial {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {c : ℝ} (hc : c ∈ unitInterval) :
    ∃ u ∈ unitInterval, (Curve.ofFun F).part 0 u = Curve.ofFun fun x => F (c * x) := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := F) hF
  set H := Curve.ofFun F with hH
  have hmul : ∀ x ∈ unitInterval, c * x ∈ unitInterval := fun x hx => unitInterval.mul_mem hc hx
  have hg : ContinuousOn (fun x => F (c * x)) unitInterval :=
    hF.comp (by fun_prop : Continuous fun x : ℝ => c * x).continuousOn hmul
  have hgH : ContinuousOn (fun x => H.run (φ c * x)) unitInterval :=
    ((N17_2Window.continuous_run H).comp (by fun_prop)).continuousOn
  have h1 : H.part 0 (φ c) = Curve.ofFun fun x => H.run (φ c * x) := by
    unfold Curve.part
    congr 1; funext x; congr 1; ring
  refine ⟨φ c, hφ.maps hc, ?_⟩
  rw [h1]
  rcases (hφ.maps hc).1.eq_or_lt with h0 | h0
  · refine N62_7Fin.ofFun_congr hg fun x hx => ?_
    have h2 : φ (c * x) = 0 := by
      refine le_antisymm ?_ (hφ.maps (hmul x hx)).1
      rw [h0]
      exact hφ.mono (hmul x hx) hc (mul_le_of_le_one_right hc.1 hx.2)
    rw [← h0, zero_mul]
    have h3 := hφ.run (c * x) (hmul x hx)
    rw [h2] at h3
    exact h3.symm
  · set ψ : ℝ → ℝ := fun x => φ (c * x) / φ c with hψ
    have hψm : ∀ x ∈ unitInterval, ψ x ∈ unitInterval := fun x hx =>
      ⟨div_nonneg (hφ.maps (hmul x hx)).1 h0.le,
        (div_le_one h0).2 (hφ.mono (hmul x hx) hc (mul_le_of_le_one_right hc.1 hx.2))⟩
    have hψc : ContinuousOn ψ unitInterval :=
      (hφ.cont.comp (by fun_prop : Continuous fun x : ℝ => c * x).continuousOn hmul).div_const _
    have hψmono : MonotoneOn ψ unitInterval := fun x hx y hy hxy =>
      div_le_div_of_nonneg_right
        (hφ.mono (hmul x hx) (hmul y hy) (mul_le_mul_of_nonneg_left hxy hc.1)) h0.le
    have hψ0 : ψ 0 = 0 := by simp only [hψ, mul_zero, hφ.zero, zero_div]
    have hψ1 : ψ 1 = 1 := by simp only [hψ, mul_one]; exact div_self h0.ne'
    rw [← N5_2.ofFun_comp hgH hψm hψc hψmono hψ0 hψ1]
    refine N5_2.ofFun_congr fun x hx => ?_
    simp only [Function.comp_apply, hψ, mul_div_cancel₀ _ h0.ne']
    exact hφ.run (c * x) (hmul x hx)

/-- The function whose curve is the inverted reversal. -/
def revF (f : ℝ → Sph) (y : ℝ) : Sph := invert (f (1 - y))

theorem revF_cont {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) : ContinuousOn (revF f) unitInterval :=
  Lib.SphereTopology.continuous_invert.comp_continuousOn
    (hf.comp (by fun_prop : Continuous fun y : ℝ => 1 - y).continuousOn fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩)

theorem invertedReverse_ofFun {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) :
    invertedReverse (Curve.ofFun f) = Curve.ofFun (revF f) := by
  have h1 : ContinuousOn (fun u => f (1 - u)) unitInterval :=
    hf.comp (by fun_prop : Continuous fun y : ℝ => 1 - y).continuousOn fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
  unfold invertedReverse
  rw [N77_4Stubs.rev_ofFun hf, N77_4Stubs.map_ofFun h1 Lib.SphereTopology.continuous_invert.continuousOn]
  rfl

theorem run_cont (c : Curve) : ContinuousOn c.run unitInterval := (N17_2Window.continuous_run c).continuousOn

theorem revF_initial {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) {c : ℝ} (hc : c ∈ unitInterval)
    {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) (he : ∀ x ∈ unitInterval, revF f (c * x) = revF g x) :
    ∃ u ∈ unitInterval, (invertedReverse (Curve.ofFun f)).part 0 u = invertedReverse (Curve.ofFun g) := by
  obtain ⟨u, hu, h⟩ := part_initial (revF_cont hf) hc
  refine ⟨u, hu, ?_⟩
  rw [invertedReverse_ofFun hf, invertedReverse_ofFun hg, h]
  exact N5_2.ofFun_congr he

theorem start_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) : (Curve.ofFun F).start = F 0 := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := F) hF
  have h := hφ.run 0 ⟨le_rfl, zero_le_one⟩
  rwa [hφ.zero] at h

theorem finish_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) : (Curve.ofFun F).finish = F 1 := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := F) hF
  have h := hφ.run 1 ⟨zero_le_one, le_rfl⟩
  rwa [hφ.one] at h

theorem invert_eq_zero_iff (x : Sph) : invert x = pt 0 ↔ x = pole := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change (if z = 0 then pole else pt z⁻¹) = pt 0 at h
    split_ifs at h with hz
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd (inv_eq_zero.1 (OnePoint.coe_injective h)) hz

theorem part_zero_pos {H : Curve} {u : ℝ} (hu : u ∈ unitInterval) {E : Curve} (h : H.part 0 u = E)
    (hne : E.start ≠ E.finish) : 0 < u := by
  refine lt_of_le_of_ne hu.1 fun h0 => hne ?_
  rw [← h, N31_6.start_part, N31_6.finish_part, ← h0]

/-- The deterministic step: a curve which ends in a piece of a second curve. -/
theorem share_of_tail {X Y A : Curve} {τa τp t : ℝ} (h0 : 0 ≤ τa) (h1 : τa < τp) (h2 : τp ≤ 1)
    (hp : Y.run τp = pole) (ha : Y.run τa = A.finish) (hne : A.finish ≠ pole) (ht : t ∈ unitInterval)
    (hX : X.part t 1 = A.join (Y.part τa τp)) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
      (invertedReverse X).part 0 u = (invertedReverse (Y.part 0 τp)).part 0 v := by
  have hτp : 0 < τp := h0.trans_lt h1
  set e : ℝ → Sph := fun x => Y.run (τa + (τp - τa) * x) with he
  set E := Y.part τa τp with hE
  have hEe : E = Curve.ofFun e := rfl
  have hec : ContinuousOn e unitInterval := ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have hXf : ContinuousOn (fun x => X.run (t + (1 - t) * x)) unitInterval :=
    ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have hXX : X = Curve.ofFun X.run := (N62_7Fin.ofFun_run X).symm
  -- the last part of `X`
  obtain ⟨u1, hu1, k1⟩ : ∃ u ∈ unitInterval, (invertedReverse X).part 0 u = invertedReverse (X.part t 1) := by
    have h3 : X.part t 1 = Curve.ofFun (fun x => X.run (t + (1 - t) * x)) := rfl
    rw [h3]
    conv in invertedReverse X => rw [hXX]
    refine revF_initial (run_cont X) (c := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hXf
      fun x _ => ?_
    unfold revF
    congr 2; ring
  -- the second half of the join
  have hinc : A.finish = E.start := by
    rw [hE, N31_6.start_part, ha]
  have hj : ContinuousOn (N1_1J.joinF A E) unitInterval := (N1_1J.continuous_joinF hinc).continuousOn
  have hE' : E = Curve.ofFun E.run := (N62_7Fin.ofFun_run E).symm
  obtain ⟨w, hw, k2⟩ : ∃ w ∈ unitInterval, (invertedReverse (A.join E)).part 0 w = invertedReverse E := by
    have h3 : invertedReverse E = invertedReverse (Curve.ofFun E.run) := congrArg _ hE'
    rw [N1_1J.join_eq, h3]
    refine revF_initial hj (c := 1 / 2) ⟨by norm_num, by norm_num⟩ (run_cont E) fun x hx => ?_
    unfold revF N1_1J.joinF
    congr 1
    split_ifs with h
    · have hx1 : x = 1 := le_antisymm hx.2 (by linarith)
      subst hx1
      rw [show (2 : ℝ) * (1 - 1 / 2 * 1) = 1 by norm_num, sub_self]
      exact hinc
    · congr 1; ring
  -- the same curve read on `Y`
  have hGf : ContinuousOn (fun x => Y.run (τp * x)) unitInterval :=
    ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have hG : Y.part 0 τp = Curve.ofFun (fun x => Y.run (τp * x)) := by
    unfold Curve.part
    congr 1; funext x; congr 1; ring
  obtain ⟨v, hv, k3⟩ : ∃ v ∈ unitInterval,
      (invertedReverse (Y.part 0 τp)).part 0 v = invertedReverse E := by
    rw [hG]
    rw [hEe]
    refine revF_initial hGf (c := (τp - τa) / τp)
      ⟨div_nonneg (by linarith) hτp.le, (div_le_one hτp).2 (by linarith)⟩ hec fun x _ => ?_
    unfold revF
    simp only [he]
    congr 2
    field_simp
    ring
  have hEne : (invertedReverse E).start ≠ (invertedReverse E).finish := by
    have h3 : invertedReverse E = Curve.ofFun (revF E.run) :=
      (congrArg _ hE').trans (invertedReverse_ofFun (run_cont E))
    have h4 : E.start = A.finish := hinc.symm
    have h5 : E.finish = pole := by rw [hE, N31_6.finish_part, hp]
    rw [h3, start_ofFun (revF_cont (run_cont E)), finish_ofFun (revF_cont (run_cont E))]
    unfold revF
    rw [sub_zero, sub_self]
    change invert E.finish ≠ invert E.start
    rw [h4, h5]
    exact fun h => hne ((invert_eq_zero_iff _).1 h.symm)
  have k4 : (invertedReverse X).part 0 (u1 * w) = invertedReverse E := by
    rw [← N1_1.part_part _ hu1 hw, k1, hX, k2]
  have huw := unitInterval.mul_mem hu1 hw
  exact ⟨u1 * w, ⟨part_zero_pos huw k4 hEne, huw.2⟩, v, ⟨part_zero_pos hv k3 hEne, hv.2⟩,
    k4.trans k3.symm⟩

/-- Two proper curves with stub geometry and a common initial piece have the same early prefixes. -/
theorem early_prefix {B B' : Curve} (hB : B ∈ properCurves) (hB' : B' ∈ properCurves) (h : stubGeometry B)
    (h' : stubGeometry B') {u u' : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hu' : u' ∈ Ioc (0 : ℝ) 1)
    (heq : B.part 0 u = B'.part 0 u') : ∀ᶠ s in atBot, orderedPrefix B s = orderedPrefix B' s := by
  set e := coordinateRay B with he
  set e' := coordinateRay B' with he'
  have hg : e.generated := h.2.1
  have hg' : e'.generated := h'.2.1
  obtain ⟨κ, hκ⟩ := exists_kap hg (N77_5RayMeas.tendsto_ray hB h)
  obtain ⟨κ', hκ'⟩ := exists_kap hg' (N77_5RayMeas.tendsto_ray hB' h')
  have hpB : e.path = B := h.1
  have hpB' : e'.path = B' := h'.1
  filter_upwards [hκ.bot.eventually (eventually_lt_nhds hu.1)] with t ht
  have hu0 := hu.1
  have hκt := (hκ.mem t).1
  have hx : κ t / u ∈ unitInterval := ⟨div_nonneg hκt.le hu0.le, (div_le_one hu0).2 ht.le⟩
  have hx1 : κ t / u < 1 := (div_lt_one hu0).2 ht
  have hux : u' * (κ t / u) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hu'.1 (div_pos hκt hu0), ?_⟩
    exact (mul_le_of_le_one_left hx.1 hu'.2).trans_lt hx1
  obtain ⟨t', ht'⟩ := hκ'.onto _ hux
  have h2 : e.prefixTo t = e'.prefixTo t' := by
    rw [← hκ.part_eq t, ← hκ'.part_eq t', ht', hpB, hpB']
    have h3 : B.part 0 (κ t) = (B.part 0 u).part 0 (κ t / u) := by
      rw [N1_1.part_part B ⟨hu0.le, hu.2⟩ hx, mul_div_cancel₀ _ hu0.ne']
    rw [h3, heq, N1_1.part_part B' ⟨hu'.1.le, hu'.2⟩ hx]
  have h3 : e.trace t = e'.trace t' := by
    have := congrArg Curve.trace h2
    rw [trace_prefix hg, trace_prefix hg'] at this
    exact OnePoint.coe_injective.image_injective this
  have h4 := (N24_5Ray.atTip_of_generated hg t).1
  have h5 := (N24_5Ray.atTip_of_generated hg' t').1
  rw [← h3] at h5
  have h0 : (0 : ℂ) ∈ e.trace t := Or.inl rfl
  have h6 := N24_5Ray.exp_le_of_reciprocalDisk h0 h4 h5
  have h7 := N24_5Ray.exp_le_of_reciprocalDisk h0 h5 h4
  have htt : t = t' := by
    have := Real.exp_injective (le_antisymm h6 h7); linarith
  change e.prefixTo t = e'.prefixTo t
  rw [h2, ← htt]

end IGBlueprint.P34
end P34_Curves
/-! ### The measure step: a variable which two independent copies read alike is a function -/

section P34_Measure
namespace IGBlueprint.P34
open IGBlueprint MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- The point carrying more than half of the law of `F` under `κ a`, read through the reals. -/
theorem exists_atom_reader {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ] (κ : Kernel α β) [IsMarkovKernel κ] {F : β → γ}
    (hF : Measurable F) : ∃ g : α → γ, Measurable g ∧
      ∀ a c, (1 / 2 : ℝ≥0∞) < κ a {y | F y = c} → g a = c := by
  classical
  obtain ⟨j, hj⟩ := exists_measurableEmbedding_real γ
  obtain ⟨i, hi, hij⟩ := hj.exists_measurable_extend (g := id) measurable_id fun _ => ‹Nonempty γ›
  have hm : ∀ q : ℚ, Measurable fun a => κ a {y | j (F y) ≤ q} := fun q =>
    κ.measurable_coe (measurableSet_le (hj.measurable.comp hF) measurable_const)
  set r : α → EReal := fun a =>
    ⨅ q : ℚ, if (1 / 2 : ℝ≥0∞) < κ a {y | j (F y) ≤ q} then ((q : ℝ) : EReal) else ⊤ with hr
  have hrm : Measurable r := by
    refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const (hm q)
  refine ⟨fun a => i (r a).toReal, hi.comp (measurable_ereal_toReal.comp hrm), fun a c hc => ?_⟩
  have key : r a = (j c : EReal) := by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun z hz => ?_
      obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hz
      have h3 : j c ≤ (q : ℝ) := (EReal.coe_lt_coe_iff.1 h1).le
      refine (iInf_le _ q).trans ?_
      rw [ite_cond_eq_true]
      · exact h2.le
      · refine eq_true (hc.trans_le (measure_mono fun y hy => ?_))
        change j (F y) ≤ q
        rw [show F y = c from hy]; exact h3
    · split_ifs with h
      · refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun hlt => ?_)
        have hd : Disjoint {y | j (F y) ≤ q} {y | F y = c} := by
          refine disjoint_left.2 fun y h1 h2 => ?_
          change j (F y) ≤ q at h1
          rw [show F y = c from h2] at h1
          exact absurd (h1.trans_lt hlt) (lt_irrefl _)
        have h4 := measure_union (μ := κ a) hd (hF (measurableSet_singleton c))
        have h5 : κ a ({y | j (F y) ≤ q} ∪ {y | F y = c}) ≤ 1 := prob_le_one
        have h6 := ENNReal.add_lt_add h hc
        rw [ENNReal.add_halves] at h6
        rw [h4] at h5
        exact absurd (h6.trans_le h5) (lt_irrefl _)
      · exact le_top
  show i (r a).toReal = c
  rw [key, EReal.toReal_coe]
  exact congrFun hij c

/-- If two independent draws of `y` eventually give the same values, then most draws agree with `y`. -/
theorem eventually_majority {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {m : Measure β} [IsProbabilityMeasure m] {F : ℕ → β → γ}
    {y : β} (h : ∀ᵐ y' ∂m, ∀ᶠ l in atTop, F l y' = F l y) :
    ∀ᶠ l in atTop, (1 / 2 : ℝ≥0∞) < m {y' | F l y' = F l y} := by
  set A : ℕ → Set β := fun L => {y' | ∀ l ≥ L, F l y' = F l y} with hA
  have hmono : Monotone A := fun L L' hL y' hy l hl => hy l (hL.trans hl)
  have hU : m (⋃ L, A L) = 1 := by
    have h1 : ∀ᵐ y' ∂m, y' ∈ ⋃ L, A L := by
      filter_upwards [h] with y' hy
      obtain ⟨L, hL⟩ := eventually_atTop.1 hy
      exact mem_iUnion.2 ⟨L, hL⟩
    refine le_antisymm prob_le_one ?_
    rw [← measure_univ (μ := m)]
    exact measure_mono_ae (h1.mono fun y' hy _ => hy)
  have h2 : (1 / 2 : ℝ≥0∞) < m (⋃ L, A L) := by
    rw [hU]; exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  rw [hmono.measure_iUnion, lt_iSup_iff] at h2
  obtain ⟨L, hL⟩ := h2
  filter_upwards [eventually_ge_atTop L] with l hl
  exact hL.trans_le (measure_mono fun y' hy => hy l hl)

end IGBlueprint.P34
end P34_Measure

/-! ### Facts on experiments -/

section P34_Final
namespace IGBlueprint.P34
open IGBlueprint IGBlueprint.Lib MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem measurable_invertedReverse : Measurable invertedReverse :=
  ((N17_2Chart.continuous_mapCurve Lib.SphereTopology.continuous_invert).comp
    N17_2Rev.continuous_rev).measurable

theorem proper_inv {A : Curve} (hA : A ∈ properCurves) : invertedReverse A ∈ properCurves := by
  have h1 : invertedReverse A = Curve.ofFun (revF A.run) :=
    (congrArg _ (N62_7Fin.ofFun_run A).symm).trans (invertedReverse_ofFun (run_cont A))
  have hc := revF_cont (run_cont A)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, start_ofFun hc]
    unfold revF
    rw [sub_zero, show A.run 1 = pole from hA.2.1]
    rfl
  · rw [h1, finish_ofFun hc]
    unfold revF
    rw [sub_self, show A.run 0 = pt 0 from hA.1]
    change (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = pole
    simp only [↓reduceIte]
  · rw [h1]
    refine disjoint_left.2 ?_
    rintro q ⟨u, hu, rfl⟩ hq
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := revF A.run) hc
    obtain ⟨v, hv, hvu⟩ := hφ.surj (show u ∈ Icc (0 : ℝ) 1 from ⟨hu.1.le, hu.2.le⟩)
    have hv0 : 0 < v := by
      refine lt_of_le_of_ne hv.1 fun h => ?_
      rw [← h, hφ.zero] at hvu
      exact hu.1.ne hvu
    have hv1 : v < 1 := by
      refine lt_of_le_of_ne hv.2 fun h => ?_
      rw [h, hφ.one] at hvu
      exact hu.2.ne' hvu
    have hr : (Curve.ofFun (revF A.run)).run u = invert (A.run (1 - v)) := by
      rw [← hvu]
      exact hφ.run v hv
    have hm : A.run (1 - v) ∈ A.openTrace := ⟨1 - v, ⟨by linarith, by linarith⟩, rfl⟩
    refine disjoint_left.1 hA.2.2 hm ?_
    rcases hq with hq | hq
    · exact Or.inr ((invert_eq_zero_iff _).1 (hr.symm.trans hq))
    · refine Or.inl ?_
      have h2 : invert (A.run (1 - v)) = pole := hr.symm.trans hq
      have h3 := congrArg invert h2
      rwa [Lib.SphereTopology.invert_invert] at h3

theorem firstTime_mem (c : Curve) (A : Set Sph) : c.firstTime A ∈ unitInterval := by
  have hb : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ A}) := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.1
  refine ⟨le_csInf (insert_nonempty _ _) fun x hx => ?_, csInf_le hb (mem_insert _ _)⟩
  rcases hx with rfl | hx
  · exact zero_le_one
  · exact hx.1.1

theorem run_firstTime (c : Curve) (x : Sph) (h : c.run 1 = x ∨ c.firstTime {x} < 1) :
    c.run (c.firstTime {x}) = x := by
  set S : Set ℝ := insert 1 {t ∈ unitInterval | c.run t ∈ ({x} : Set Sph)} with hS
  have hcl : IsClosed S := by
    refine isClosed_singleton.union (isClosed_Icc.inter
      (isClosed_singleton.preimage (N17_2Window.continuous_run c)))
  have hb : BddBelow S := by
    refine ⟨0, fun y hy => ?_⟩
    rcases hy with rfl | hy
    · exact zero_le_one
    · exact hy.1.1
  have hm : sInf S ∈ S := hcl.csInf_mem (insert_nonempty _ _) hb
  change c.run (sInf S) = x
  rcases hm with h1 | h1
  · rcases h with h | h
    · rw [h1]; exact h
    · exact absurd h1 (ne_of_lt h)
  · exact h1.2

/-- The observed line up to the pole, inverted and reversed. -/
def lineG (M : OuterObservation) : Curve :=
  invertedReverse (M.paths.1.part 0 (M.paths.1.firstTime {pole}))

theorem measurable_paths : Measurable fun M : OuterObservation => M.paths :=
  (comap_measurable fun M : OuterObservation =>
    (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)).fst

theorem measurable_tauP : Measurable fun M : OuterObservation => M.paths.1.firstTime {pole} := by
  have h1 : Measurable fun M : OuterObservation => (M.paths.1, pole) :=
    measurable_paths.fst.prodMk measurable_const
  have h := N14_1.measurable_firstTime_point.comp h1
  exact h

theorem measurable_lineG : Measurable lineG := by
  have h1 : Measurable fun M : OuterObservation => M.paths.1 := measurable_paths.fst
  have h3 := CurveMeas.measurable_part.comp
    (h1.prodMk ((measurable_const (a := (0 : ℝ))).prodMk measurable_tauP))
  have h4 := measurable_invertedReverse.comp h3
  exact h4

def trialT (x : OuterTrial) := (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test)

theorem measurable_trial_observation : Measurable fun x : OuterTrial => x.observation :=
  (comap_measurable trialT).fst

theorem measurable_trial_full : Measurable fun x : OuterTrial => x.full :=
  (comap_measurable trialT).snd.snd.snd.snd.fst

theorem measurable_trial_test : Measurable fun x : OuterTrial => x.test :=
  (comap_measurable trialT).snd.snd.snd.snd.snd.snd

/-- On success the two inverted curves have a common initial piece. -/
theorem share_of_success {x : OuterTrial} (hs : x.success)
    (hend : x.observation.paths.1.firstTime {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
      x.observation.paths.1.firstTime {pole}) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
      (invertedReverse x.full.1).part 0 u = (lineG x.observation).part 0 v := by
  set A := x.crossing.1.map (x.data.logPoint ∘ value) with hA
  set Y := x.observation.paths.1 with hY
  have hfin : Y.run 1 = pole := by
    have h : x.data.outer.paths.1.finish = pole := hs.2.1.1.1
    rw [← hs.1] at h
    exact h
  have hC : A.join (Y.between A.finish pole) = x.full.1.after (x.full.1.through {A.start}) :=
    hs.2.2.2.2.2.2.2.2.2.2.1
  have hex : ∃ c : Curve, ∃ t ∈ unitInterval, x.full.1.part 0 t = x.full.1.through {A.start} ∧
      x.full.1.part t 1 = c :=
    ⟨_, _, firstTime_mem _ _, rfl, rfl⟩
  have haft : ∃ t ∈ unitInterval, x.full.1.part 0 t = x.full.1.through {A.start} ∧
      x.full.1.part t 1 = x.full.1.after (x.full.1.through {A.start}) := Classical.epsilon_spec hex
  obtain ⟨t, ht, -, h1⟩ := haft
  have hp : Y.run (Y.firstTime {pole}) = pole := run_firstTime Y pole (Or.inl hfin)
  have hτp := (firstTime_mem Y {pole}).2
  have ha : Y.run (Y.firstTime {A.finish}) = A.finish :=
    run_firstTime Y _ (Or.inr (hend.trans_le hτp))
  have hne : A.finish ≠ pole := by
    intro h
    rw [h] at hend
    exact lt_irrefl _ hend
  exact share_of_tail (firstTime_mem Y {A.finish}).1 hend hτp hp ha hne ht (h1.trans hC.symm)

/-- Two curves with a common initial piece with the same third curve have the same early prefixes. -/
theorem early_prefix_of_share {B B' G : Curve} (hB : B ∈ properCurves) (hB' : B' ∈ properCurves)
    (h : stubGeometry B) (h' : stubGeometry B')
    (hs : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, B.part 0 u = G.part 0 v)
    (hs' : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, B'.part 0 u = G.part 0 v) :
    ∀ᶠ s in atBot, orderedPrefix B s = orderedPrefix B' s := by
  obtain ⟨u, hu, v, hv, e⟩ := hs
  obtain ⟨u', hu', v', hv', e'⟩ := hs'
  set w := min v v' with hw
  have hw0 : 0 < w := lt_min hv.1 hv'.1
  have key : ∀ (C : Curve) (a b : ℝ), a ∈ Ioc (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 → w ≤ b →
      C.part 0 a = G.part 0 b → a * (w / b) ∈ Ioc (0 : ℝ) 1 ∧ C.part 0 (a * (w / b)) = G.part 0 w := by
    intro C a b ha hb hwb he
    have hx : w / b ∈ unitInterval := ⟨(div_pos hw0 hb.1).le, (div_le_one hb.1).2 hwb⟩
    refine ⟨⟨mul_pos ha.1 (div_pos hw0 hb.1), mul_le_one₀ ha.2 hx.1 hx.2⟩, ?_⟩
    rw [← N1_1.part_part C ⟨ha.1.le, ha.2⟩ hx, he, N1_1.part_part G ⟨hb.1.le, hb.2⟩ hx,
      mul_div_cancel₀ _ hb.1.ne']
  obtain ⟨k1, k2⟩ := key B u v hu hv (min_le_left _ _) e
  obtain ⟨k3, k4⟩ := key B' u' v' hu' hv' (min_le_right _ _) e'
  exact early_prefix hB hB' h h' k1 k3 (k2.trans k4.symm)

def shareSet : Set (Curve × Curve) :=
  {q | ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, q.2.part 0 u = q.1.part 0 v}

theorem analytic_shareSet : AnalyticSet shareSet := by
  set W : Set ((Curve × Curve) × (ℝ × ℝ)) := {z | z.2.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2.2 ∈ Ioc (0 : ℝ) 1 ∧
    z.1.2.part 0 z.2.1 = z.1.1.part 0 z.2.2} with hW
  have hm : MeasurableSet W := by
    refine (measurable_snd.fst measurableSet_Ioc).inter
      ((measurable_snd.snd measurableSet_Ioc).inter (measurableSet_eq_fun ?_ ?_))
    · exact CurveMeas.measurable_part.comp
        (measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd.fst))
    · exact CurveMeas.measurable_part.comp
        (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_snd.snd))
  have h : shareSet = Prod.fst '' W := by
    ext q
    constructor
    · rintro ⟨u, hu, v, hv, e⟩
      exact ⟨(q, u, v), ⟨hu, hv, e⟩, rfl⟩
    · rintro ⟨⟨q', u, v⟩, ⟨hu, hv, e⟩, rfl⟩
      exact ⟨u, hu, v, hv, e⟩
  rw [h]
  exact hm.analyticSet.image_of_continuous continuous_fst

end IGBlueprint.P34
end P34_Final

namespace IGBlueprint.Root812
attribute [-instance] curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- PIECE of 81.2: the early terminal stubs are read from the outer observation. 77.2 may be used. -/
theorem terminalFromObservation (h77 : T77_2) : TerminalFromObservation := by
  intro p hp P hP s t R hbase hends
  haveI := hP.1
  have hmap := hbase.2.1
  have htest := hbase.2.2.1.2.1
  have hfull := IGBlueprint.P34.measurable_trial_full
  have hobs := IGBlueprint.P34.measurable_trial_observation
  have htm := IGBlueprint.P34.measurable_trial_test
  haveI : IsFiniteMeasure R := ⟨by
    have h : (R.map OuterTrial.full) univ = R univ := by
      rw [Measure.map_apply hfull MeasurableSet.univ, preimage_univ]
    rw [← h, hmap]
    exact measure_lt_top _ _⟩
  set μ := onSuccess R with hμ
  haveI : IsFiniteMeasure μ := by rw [hμ]; unfold onSuccess; infer_instance
  -- the paths
  have hPgood : ∀ᵐ y ∂P, y.1 ∈ properCurves ∧ stubGeometry (invertedReverse y.1) := by
    have h2 : ∀ᵐ x ∂P.map directedReverse, stubGeometry x.1 ∧ stubGeometry x.2 :=
      (h77 p P hp hP true).1
    have hm : Measurable directedReverse :=
      (IGBlueprint.P34.measurable_invertedReverse.comp measurable_fst).prodMk
        (IGBlueprint.P34.measurable_invertedReverse.comp measurable_snd)
    filter_upwards [hP.2.1, ae_of_ae_map hm.aemeasurable h2] with y h1 h3
    exact ⟨h1.1, h3.1⟩
  obtain ⟨N0, hN0, hN0m, hN00⟩ := exists_measurable_superset_of_null (ae_iff.1 hPgood)
  set T : Set DirectedPair := N0ᶜ with hT
  have hTm : MeasurableSet T := hN0m.compl
  have hTgood : ∀ y ∈ T, y.1 ∈ properCurves ∧ stubGeometry (invertedReverse y.1) :=
    fun y hy => by_contra fun h => hy (hN0 h)
  have hle : μ.map OuterTrial.full ≤ P := by
    refine (Measure.map_mono Measure.restrict_le_self hfull).trans ?_
    rw [hmap]
    exact Measure.restrict_le_self
  have hfullT : μ (OuterTrial.full ⁻¹' N0) = 0 := by
    rw [← Measure.map_apply hfull hN0m]
    exact le_antisymm ((hle N0).trans hN00.le) zero_le'
  -- success
  have hsucc : ∀ᵐ x ∂μ, (IGBlueprint.P34.lineG x.observation, invertedReverse x.full.1) ∈
      IGBlueprint.P34.shareSet := by
    have h1 : ∀ᵐ x ∂μ, x.test = true ↔ x.success := ae_restrict_of_ae htest
    have h2 : ∀ᵐ x ∂μ, x.test = true := ae_restrict_mem (htm (measurableSet_singleton true))
    filter_upwards [h1, h2, hends] with x a b c
    exact IGBlueprint.P34.share_of_success (a.1 b) c
  -- the joint law of the observation and the paths
  set J : OuterTrial → OuterObservation × DirectedPair := fun x => (x.observation, x.full) with hJ
  have hJm : Measurable J := hobs.prodMk hfull
  set ρ := μ.map J with hρ
  set f : OuterObservation × DirectedPair → Curve × Curve :=
    fun z => (IGBlueprint.P34.lineG z.1, invertedReverse z.2.1) with hf
  have hfm : Measurable f := (IGBlueprint.P34.measurable_lineG.comp measurable_fst).prodMk
    (IGBlueprint.P34.measurable_invertedReverse.comp measurable_snd.fst)
  have hfJ : Measurable (f ∘ J) := hfm.comp hJm
  have hnull : NullMeasurableSet IGBlueprint.P34.shareSet (μ.map (f ∘ J)) :=
    IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ IGBlueprint.P34.analytic_shareSet
  have h0 : μ.map (f ∘ J) IGBlueprint.P34.shareSetᶜ = 0 := by
    rw [Measure.map_apply₀ hfJ.aemeasurable hnull.compl]
    exact ae_iff.1 hsucc
  obtain ⟨N1, hN1, hN1m, hN10⟩ := exists_measurable_superset_of_null h0
  set W : Set (OuterObservation × DirectedPair) := (Prod.snd ⁻¹' N0 ∪ f ⁻¹' N1)ᶜ with hW
  have hWm : MeasurableSet W := ((measurable_snd hN0m).union (hfm hN1m)).compl
  have hWae : ∀ᵐ z ∂ρ, z ∈ W := by
    rw [ae_iff]
    change ρ Wᶜ = 0
    rw [hW, compl_compl]
    refine measure_union_null ?_ ?_
    · rw [hρ, Measure.map_apply hJm (measurable_snd hN0m)]
      exact hfullT
    · rw [hρ, Measure.map_apply hJm (hfm hN1m)]
      rw [Measure.map_apply hfJ hN1m] at hN10
      exact hN10
  have hWgood : ∀ M y, (M, y) ∈ W → y.1 ∈ properCurves ∧ stubGeometry (invertedReverse y.1) ∧
      (IGBlueprint.P34.lineG M, invertedReverse y.1) ∈ IGBlueprint.P34.shareSet := by
    intro M y h
    have h1 : y ∈ T := fun c => h (Or.inl c)
    refine ⟨(hTgood y h1).1, (hTgood y h1).2, by_contra fun c => h (Or.inr ?_)⟩
    exact hN1 c
  -- disintegration
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have h2 : ∀ᵐ M ∂ρ.fst, ∀ᵐ y ∂ρ.condKernel M, (M, y) ∈ W := by
    rw [← hdis] at hWae
    exact Measure.ae_ae_of_ae_compProd hWae
  set F : ℕ → DirectedPair → Curve := fun l y =>
    IGBlueprint.Lib.N77_5RayMeas.prefMap (-(l : ℝ)) (invertedReverse y.1) with hF
  have hFm : ∀ l, Measurable (F l) := fun l =>
    (IGBlueprint.Lib.N77_5RayMeas.measurable_prefMap _).comp
      (IGBlueprint.P34.measurable_invertedReverse.comp measurable_fst)
  choose g hgm hg using fun l => IGBlueprint.P34.exists_atom_reader ρ.condKernel (hFm l)
  refine ⟨g, hgm, ?_⟩
  set V : Set (OuterObservation × DirectedPair) := {z | ∀ᶠ l in atTop, F l z.2 = g l z.1} with hV
  have hVm : MeasurableSet V := by
    have h : V = ⋃ L : ℕ, ⋂ l : ℕ, ⋂ _ : L ≤ l, {z | F l z.2 = g l z.1} := by
      ext z
      simp only [hV, mem_setOf_eq, eventually_atTop, mem_iUnion, mem_iInter, ge_iff_le]
    rw [h]
    exact MeasurableSet.iUnion fun L => MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((hFm l).comp measurable_snd) ((hgm l).comp measurable_fst)
  have hVae : ∀ᵐ z ∂ρ, z ∈ V := by
    rw [← hdis]
    refine (Measure.ae_compProd_iff hVm).2 ?_
    filter_upwards [h2] with M hM
    filter_upwards [hM] with y hy
    have hagree : ∀ᵐ y' ∂ρ.condKernel M, ∀ᶠ l in atTop, F l y' = F l y := by
      filter_upwards [hM] with y' hy'
      obtain ⟨a1, a2, a3⟩ := hWgood M y' hy'
      obtain ⟨b1, b2, b3⟩ := hWgood M y hy
      have c1 := IGBlueprint.P34.proper_inv a1
      have c2 := IGBlueprint.P34.proper_inv b1
      have h := IGBlueprint.P34.early_prefix_of_share c1 c2 a2 b2 a3 b3
      have hl : Tendsto (fun l : ℕ => -(l : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      filter_upwards [hl.eventually h] with l e
      simp only [hF]
      rw [IGBlueprint.Lib.N77_5RayMeas.prefMap_eq c1 a2,
        IGBlueprint.Lib.N77_5RayMeas.prefMap_eq c2 b2]
      exact e
    filter_upwards [IGBlueprint.P34.eventually_majority hagree] with l hl
    exact (hg l M _ hl).symm
  have hμV : ∀ᵐ x ∂μ, J x ∈ V := ae_of_ae_map hJm.aemeasurable hVae
  have hμT : ∀ᵐ x ∂μ, x.full ∈ T := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hfullT
    exact not_not.1 hx
  filter_upwards [hμV, hμT] with x h1 h3
  obtain ⟨l₀, h⟩ := eventually_atTop.1 h1
  refine ⟨l₀, fun l hl => ?_⟩
  have a := hTgood _ h3
  have e := h l hl
  simp only [hF, hJ] at e
  rw [IGBlueprint.Lib.N77_5RayMeas.prefMap_eq (IGBlueprint.P34.proper_inv a.1) a.2] at e
  exact e

end IGBlueprint.Root812

#print axioms IGBlueprint.Root812.terminalFromObservation
