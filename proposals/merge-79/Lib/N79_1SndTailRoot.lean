import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N79_1Retrace
import IGBlueprint.Lib.N79_1Lift
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N47_3FinCrv


/-! ## Block Q: a growth cut is determined by (cut, line, level) (igc-c3)

Above this line: `board2/x2/Joint3.lean` (f8b9fec27be3), data sections (same definitions; the part already in `S77OrderedData` left out, `∂ R` spaced). `Driven` is the clause of
`board2/s4/QLinesRoot.lean`. Open pieces: `modulus_falls`, `tip_one`, `force_one`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.QGrow

open IGBlueprint

open Metric Complex IGBlueprint.Lib.N79_1RingEdge

end IGBlueprint.QGrow

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Transport
open IGBlueprint AnnularCut

/-! ### Pieces -/

end IGBlueprint.Root79Transport

namespace IGBlueprint

end IGBlueprint

namespace IGBlueprint.Root79Transport
open IGBlueprint AnnularCut

/-! ### The named parts of `CrossCarries` -/

/-! ### Conditional laws (copied from the root of `Transport`) -/

/-! ### The root -/

end IGBlueprint.Root79Transport


/-! ## `SecondRemainder` (locality of line 2), root: what is owed about the line of path 2 after line 1 has been grown -/

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### The named parts -/

end IGBlueprint.Root79Line2


/-! ## `TailShape`, root: what is owed about the geometry of the grown cut -/

namespace IGBlueprint.Root79Tail

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2
  MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

def closedStrip (m : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 m}

/-- The grown cut, without the field. -/
structure Grown (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) : Prop where
  markI : I.marked
  sepI : I.separated
  markJ : J.marked
  sepJ : J.separated
  outer : J.outer = I.outer
  line : LineData I A
  time : T ∈ Ioo (0 : ℝ) 1
  stub : J.stub = stubAfter I (A.part 0 T)
  reads : Reads I (A.part 0 T) J Φ

/-- Line 2 of `I`, without the field, with its ordering against line 1. -/
structure Second (I : AnnularCut) (A G : Curve) : Prop where
  simple : G.Simple
  start : G.start = I.start true
  finish : G.finish ∈ I.oneEdge
  first : G.firstTime I.oneEdge = 1
  trace : G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge
  ordered : ∃ B : Curve, A.Prefix B ∧ I.ordered (B, G)

/-- `Φc` is `Φ` up to the boundary of the strip of `J`. -/
structure Closes (I J : AnnularCut) (Φ Φc : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φc (closedStrip J.modulus)
  eq : EqOn Φc Φ J.openStrip
  maps : ∀ w ∈ closedStrip J.modulus, Φc w ∈ closedStrip I.modulus
  comm : ∀ w ∈ closedStrip J.modulus, I.logPoint (Φc w) = J.logPoint w
  edge : ∀ w ∈ closedStrip J.modulus, (w.re = J.modulus ↔ (Φc w).re = I.modulus)
  near : ∃ M : ℝ, ∀ w ∈ closedStrip J.modulus, |(Φc w).im - w.im| ≤ M

/-- `Φ` extends continuously to the closed strip. -/
def PhiBar : Prop :=
  ∀ (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ), Grown I J A T Φ → ∃ Φc, Closes I J Φ Φc

/-- Line 2 of `I` passes through the point which the force mark of `J` stands for, and from then on stays in the image of the
closed strip of `J`. -/
def TailStart : Prop :=
  ∀ (I J : AnnularCut) (A G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Second I A G → Closes I J Φ Φc →
    ∃ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) ∧
      ∀ t ∈ Icc T₀ 1, ∃ w ∈ closedStrip J.modulus, G.run t = pt (Φc w)

/-- From that time on line 2 has a continuous lift to the closed strip of `J`, starting at the force mark. -/
def TailLift : Prop :=
  ∀ (I J : AnnularCut) (A G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Second I A G → Closes I J Φ Φc →
    ∀ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) →
      (∀ t ∈ Icc T₀ 1, ∃ w ∈ closedStrip J.modulus, G.run t = pt (Φc w)) →
      ∃ l : ℝ → ℂ, ContinuousOn l (Icc T₀ 1) ∧ l T₀ = J.force * Complex.I ∧
        ∀ t ∈ Icc T₀ 1, l t ∈ closedStrip J.modulus ∧ G.run t = pt (Φc (l t))

theorem cont_logPoint (I : AnnularCut) (hI : I.marked) {Z : Set ℂ} (hZ : Z ⊆ closedStrip I.modulus) :
    ContinuousOn (I.logPoint ∘ value) (pt '' Z) := by
  rintro q ⟨z, hz, rfl⟩
  show Tendsto (I.logPoint ∘ value) (𝓝[pt '' Z] (pt z)) (𝓝 ((I.logPoint ∘ value) (pt z)))
  rw [show 𝓝[pt '' Z] (pt z) = map pt (𝓝[Z] z) from OnePoint.nhdsWithin_coe_image _ _, tendsto_map'_iff]
  exact ((strip_facts I hI).cont.mono hZ) z hz

/-- The lift of the rest of line 2: no probability. -/
theorem isTail_of (h1 : TailStart) (h2 : TailLift) {I J : AnnularCut} {A G : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}
    (hg : Grown I J A T Φ) (hG : Second I A G) (hc : Closes I J Φ Φc) : ∃ H, IsTail I J Φ G H := by
  obtain ⟨T₀, hT₀, hstart, hstay⟩ := h1 I J A G T Φ Φc hg hG hc
  obtain ⟨l, lc, l0, hl⟩ := h2 I J A G T Φ Φc hg hG hc T₀ hT₀ hstart hstay
  have mJ : 0 < J.modulus := hg.markJ.2.2.2.1
  set af : ℝ → ℝ := fun s => T₀ + (1 - T₀) * s with haf
  have d0 : 0 < 1 - T₀ := by linarith [hT₀.2]
  have afm : MapsTo af unitInterval (Icc T₀ 1) := by
    intro s hs
    have h0 : 0 ≤ s := hs.1
    have h1' : s ≤ 1 := hs.2
    constructor
    · show T₀ ≤ T₀ + (1 - T₀) * s
      nlinarith
    · show T₀ + (1 - T₀) * s ≤ 1
      nlinarith
  have afc : Continuous af := by fun_prop
  set F : ℝ → Sph := fun s => pt (l (af s)) with hF
  have Fc : ContinuousOn F unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (lc.comp afc.continuousOn afm)
  have m01 : ∀ t ∈ Icc T₀ 1, t ∈ unitInterval := fun t ht => ⟨hT₀.1.trans ht.1, ht.2⟩
  have Fi : InjOn F unitInterval := by
    intro a ha b hb e
    have e' : l (af a) = l (af b) := OnePoint.coe_injective e
    have : G.run (af a) = G.run (af b) := by rw [(hl _ (afm ha)).2, (hl _ (afm hb)).2, e']
    have := hG.simple (m01 _ (afm ha)) (m01 _ (afm hb)) this
    exact mul_left_cancel₀ d0.ne' (add_left_cancel this)
  obtain ⟨Hs, H0, H1, Htr, Hft⟩ := IGBlueprint.Lib.N79_1Lift.simple_ends Fc Fi
  set H := Curve.ofFun F with hH
  have af0 : af 0 = T₀ := by simp [haf]
  have af1 : af 1 = 1 := by simp [haf]
  have T1 : (1 : ℝ) ∈ Icc T₀ 1 := ⟨hT₀.2.le, le_rfl⟩
  have Hstart : H.start = J.start true := by
    rw [H0]
    show pt (l (af 0)) = _
    rw [af0, l0]
    rfl
  -- only the last point is on the outer edge
  have end1 : (l 1).re = J.modulus := by
    obtain ⟨v, hv, ev⟩ := hG.finish
    have : pt v = pt (Φc (l 1)) := ev.trans (hl 1 T1).2
    have vv := OnePoint.coe_injective this
    refine (hc.edge _ (hl 1 T1).1).2 ?_
    rw [← vv]
    exact hv
  have onEdge : F 1 ∈ J.oneEdge := by
    show pt (l (af 1)) ∈ J.oneEdge
    rw [af1]
    exact ⟨l 1, end1, rfl⟩
  have only : ∀ s ∈ unitInterval, F s ∈ J.oneEdge → s = 1 := by
    intro s hs ⟨w, hw, e⟩
    have ww : w = l (af s) := OnePoint.coe_injective e
    have re : (l (af s)).re = J.modulus := ww ▸ hw
    have im : (Φc (l (af s))).re = I.modulus := (hc.edge _ (hl _ (afm hs)).1).1 re
    have mem : G.run (af s) ∈ I.oneEdge := ⟨_, im, ((hl _ (afm hs)).2).symm⟩
    have t01 := m01 _ (afm hs)
    have le : G.firstTime I.oneEdge ≤ af s :=
      csInf_le ⟨0, fun x hx => by
        rcases hx with rfl | hx
        · exact zero_le_one
        · exact hx.1.1⟩ (mem_insert_of_mem _ ⟨t01, mem⟩)
    have t1 : af s = 1 := le_antisymm t01.2 (hG.first ▸ le)
    exact mul_left_cancel₀ d0.ne' (add_left_cancel (t1.trans af1.symm))
  have tr : H.trace ⊆ J.strip ∪ J.base ∪ J.oneEdge := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := Htr hq
    have h := (hl _ (afm hs)).1
    show pt (l (af s)) ∈ _
    rcases h.1.lt_or_eq with h0 | h0
    · rcases h.2.lt_or_eq with h1' | h1'
      · exact Or.inl (Or.inl ⟨_, ⟨h0, h1'⟩, rfl⟩)
      · exact Or.inr ⟨_, h1', rfl⟩
    · exact Or.inl (Or.inr ⟨_, h0.symm, rfl⟩)
  -- the two curves are the same curve on the surface
  have same : phys J H = phys I (G.part T₀ 1) := by
    set rF : RawCurve := ⟨fun u => F u, Fc.comp_continuous continuous_subtype_val fun u => u.2⟩ with hrF
    have eH : H = Curve.ofRaw rF := by
      rw [hH]
      exact IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => rfl
    have KJ : IsCompact (range rF) := isCompact_range rF.continuous
    have KI : IsCompact (range (IGBlueprint.Lib.N4_5B.partP G T₀ 1)) :=
      isCompact_range (IGBlueprint.Lib.N4_5B.partP G T₀ 1).continuous
    have cJ : ContinuousOn (J.logPoint ∘ value) (range rF) := by
      refine (cont_logPoint J hg.markJ (Z := l '' Icc T₀ 1) ?_).mono ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact (hl t ht).1
      · rintro _ ⟨u, rfl⟩
        exact ⟨_, ⟨_, afm u.2, rfl⟩, rfl⟩
    have cI : ContinuousOn (I.logPoint ∘ value) (range (IGBlueprint.Lib.N4_5B.partP G T₀ 1)) := by
      refine (cont_logPoint I hg.markI (Z := (fun t => Φc (l t)) '' Icc T₀ 1) ?_).mono ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact hc.maps _ (hl t ht).1
      · rintro _ ⟨u, rfl⟩
        exact ⟨_, ⟨_, afm u.2, rfl⟩, ((hl _ (afm u.2)).2).symm⟩
    show H.map (J.logPoint ∘ value) = (G.part T₀ 1).map (I.logPoint ∘ value)
    rw [eH, IGBlueprint.Lib.N4_5B.part_eq,
      IGBlueprint.Lib.N17_2Chart.map_ofRaw KJ (fun u => mem_range_self u) cJ,
      IGBlueprint.Lib.N17_2Chart.map_ofRaw KI (fun u => mem_range_self u) cI]
    refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
    show J.logPoint (value (pt (l (af u)))) = I.logPoint (value (G.run (af u)))
    rw [(hl _ (afm u.2)).2]
    exact (hc.comm _ (hl _ (afm u.2)).1).symm
  -- the landing limit
  have lim : Tendsto Φ (𝓝[J.openStrip] (value H.finish)) (𝓝 (value G.finish)) := by
    have e2 : value H.finish = l 1 := by
      rw [H1]
      show l (af 1) = l 1
      rw [af1]
    have e3 : value G.finish = Φc (l 1) := by
      show value (G.run 1) = _
      rw [(hl 1 T1).2]
      rfl
    rw [e2, e3]
    have sub : J.openStrip ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
    exact ((hc.cont _ (hl 1 T1).1).mono_left (nhdsWithin_mono _ sub)).congr'
      (eventually_mem_nhdsWithin.mono fun z hz => hc.eq hz)
  refine ⟨H, ⟨⟨T₀, hT₀, same⟩, lim⟩, Hs, Hstart, ?_, Hft _ only onEdge, tr⟩
  rw [H1]
  exact onEdge

/-- **`TailShape` from the four parts and `linesGiven`.** -/
theorem tailShape_of (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (ho : OrderedReceived p) (hφ : PhiBar) (h1 : TailStart) (h2 : TailLift) : TailShape p := by
  intro I good s hs K hK
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK (ho I good), ae_given hK lI.2.2.1]
    with J hprob feq fgrow ford fnest
  intro hJm hJs hlaw hsep
  haveI := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have houter : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  filter_upwards [ford, fnest] with h ord nest
  intro A T hA hg Φ hΦ hLI _ G hG
  -- line 1 of `I` lands in its receiver: its stopped part is a prefix of the landed line, which line 2 is ordered against
  obtain ⟨B, hB, hBr⟩ := hLI
  have grown : Grown I J A T Φ :=
    ⟨good.1, good.2.1, hJm, hsep, houter, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hg.1, hg.2.1, hΦ⟩
  have second : Second I A G :=
    ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, B, nest false A B hA hB, ord B G hB hG (Or.inl hBr)⟩
  obtain ⟨Φc, hc⟩ := hφ I J A T Φ grown
  exact isTail_of h1 h2 grown second hc

end IGBlueprint.Root79Tail

