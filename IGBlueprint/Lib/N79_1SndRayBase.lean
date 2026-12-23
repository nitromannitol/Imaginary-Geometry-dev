import IGBlueprint.Lib.N79_1NestedLines
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N79_1DkfNstB
import IGBlueprint.Lib.N79_1DkfNstC
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N79_1Retrace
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
import IGBlueprint.Lib.N79_1Angle
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N79_1Hopp
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N79_1RayWindow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N79_1RefTail
import IGBlueprint.Lib.N79_1DriverGlue
import IGBlueprint.Lib.N79_1RefCurve
import IGBlueprint.Lib.N79_1RayTransport
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N37_3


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


/-! ## The two clauses of the rest, from one statement: the stopped lines of `J` are initial pieces of the rest -/

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- (2+3) Every stopped line 2 of `J` is an initial piece of what is left of line 2 of `I`. -/
def TailExtends (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G → ∀ H, IsTail I J Φ G H →
    ∀ A, J.lineBefore p (restrictField J.window h) true A → A.Prefix H

theorem part_of_prefix (H : Curve) {u a b : ℝ} (hu : u ∈ unitInterval) (ha : a ∈ unitInterval)
    (hb : b ∈ unitInterval) : (H.part 0 u).part a b = H.part (u*a) (u*b) := by
  refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun x => ?_
  have hx : a + (b-a)*(x : ℝ) ∈ unitInterval :=
    ⟨by nlinarith [ha.1, hb.1, x.2.1, x.2.2], by nlinarith [ha.2, hb.2, x.2.1, x.2.2]⟩
  rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 H hu hx]
  congr 1
  ring

theorem continuousOn_run (c : Curve) : ContinuousOn c.run unitInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun x : unitInterval => c.run x
  have e : (fun x : unitInterval => c.run x) = fun x : unitInterval => c.rep x := by
    funext x
    exact IGBlueprint.Lib.N27_1.CurveSplit.run_of_mem c x.2
  rw [e]
  exact c.rep.continuous

theorem clauses_of_prefixes (p : PairParameters) (J : AnnularCut) (h : Fld J.window) (H : Curve)
    (hm : 0 < J.modulus) (hf : H.firstTime J.oneEdge = 1) (ht : H.trace ⊆ J.strip ∪ J.base ∪ J.oneEdge)
    (hA : ∀ n : ℕ, 1/((n:ℝ)+1) < J.modulus → ∃ A, J.lineBefore p h true A ∧
      (∃ w, A.finish = pt w ∧ w.re = J.modulus - 1/((n:ℝ)+1)) ∧ A.Prefix H) :
    InteriorClause p J h true H ∧ EdgeClause p J h true H := by
  have reach : ∀ t ∈ Ico (0 : ℝ) 1, ∃ A u, u ∈ unitInterval ∧ t < u ∧ A = H.part 0 u ∧
      J.follows p h true A := by
    intro t htt
    have hI : Icc (0 : ℝ) t ⊆ unitInterval := fun x hx => ⟨hx.1, hx.2.trans htt.2.le⟩
    let U : ℕ → Set Sph := fun n => pt '' {z : ℂ | z.re < J.modulus - 1/((n:ℝ)+1)}
    have hUo : ∀ n, IsOpen (U n) := fun n =>
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)
    have hUm : Monotone U := by
      intro n m hnm
      refine image_mono fun z hz => ?_
      have hz' : z.re < J.modulus - 1/((n:ℝ)+1) := hz
      have := Nat.one_div_le_one_div (α := ℝ) hnm
      show z.re < J.modulus - 1/((m:ℝ)+1)
      linarith
    have hcover : H.run '' Icc 0 t ⊆ ⋃ n, U n := by
      rintro _ ⟨s, hs, rfl⟩
      have hs1 : s < 1 := hs.2.trans_lt htt.2
      have hnot : H.run s ∉ J.oneEdge := by
        intro hmem
        have : H.firstTime J.oneEdge ≤ s := by
          refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hI hs, hmem⟩)
          rintro x (rfl | hx)
          · exact zero_le_one
          · exact hx.1.1
        rw [hf] at this
        linarith
      have hfin : ∃ z : ℂ, H.run s = pt z ∧ z.re < J.modulus := by
        rcases ht ⟨s, hI hs, rfl⟩ with (⟨z, hz, e⟩ | ⟨z, hz, e⟩) | h1
        · exact ⟨z, e.symm, hz.2⟩
        · have hz0 : z.re = 0 := hz
          exact ⟨z, e.symm, by rw [hz0]; exact hm⟩
        · exact (hnot h1).elim
      obtain ⟨z, e, hz⟩ := hfin
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      refine mem_iUnion.2 ⟨n, z, ?_, e.symm⟩
      show z.re < J.modulus - 1/((n:ℝ)+1)
      linarith
    obtain ⟨n₀, hn₀⟩ := (isCompact_Icc.image_of_continuousOn
      ((continuousOn_run H).mono hI)).elim_directed_cover U hUo hcover hUm.directed_le
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hm
    have hn : 1/(((max n₀ N : ℕ):ℝ)+1) < J.modulus :=
      (Nat.one_div_le_one_div (α := ℝ) (le_max_right n₀ N)).trans_lt hN
    obtain ⟨A, hline, ⟨w, hw, hwre⟩, u, hu, hpre⟩ := hA _ hn
    have hfinish : H.run u = pt w := by
      have h1 : (H.part 0 u).run 1 = H.run (u * 1) :=
        IGBlueprint.Lib.N27_1.CurveSplit.run_part0 H hu ⟨zero_le_one, le_rfl⟩
      rw [mul_one, hpre] at h1
      exact h1.symm.trans hw
    refine ⟨A, u, hu, ?_, hpre.symm, hline.2.2.2.2⟩
    by_contra hle
    push Not at hle
    obtain ⟨z, hz, e⟩ := hUm (le_max_left n₀ N) (hn₀ ⟨u, ⟨hu.1, hle⟩, rfl⟩)
    have : z = w := OnePoint.coe_injective (e.trans hfinish)
    have hz' : z.re < J.modulus - 1/(((max n₀ N : ℕ):ℝ)+1) := hz
    rw [this, hwre] at hz'
    exact lt_irrefl _ hz'
  have scale : ∀ (t u : ℝ), 0 ≤ t → t < u → u ∈ unitInterval →
      t/u ∈ Ico (0 : ℝ) 1 ∧ u*(t/u) = t ∧ (H.part 0 u).run (t/u) = H.run t := by
    intro t u h0 htu hu
    have hu0 : 0 < u := h0.trans_lt htu
    have h1 : t/u < 1 := (div_lt_one hu0).2 htu
    have h2 : 0 ≤ t/u := div_nonneg h0 hu0.le
    have h3 : u*(t/u) = t := mul_div_cancel₀ _ hu0.ne'
    refine ⟨⟨h2, h1⟩, h3, ?_⟩
    rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 H hu ⟨h2, h1.le⟩, h3]
  constructor
  · intro t htt hstrip
    obtain ⟨A, u, hu, htu, rfl, hfol⟩ := reach t ⟨htt.1.le, htt.2⟩
    obtain ⟨hτ, hmul, hrun⟩ := scale t u htt.1.le htu hu
    have hu0 : 0 < u := htt.1.trans htu
    have hτ0 : 0 < t/u := div_pos htt.1 hu0
    obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, ha0, haτ, hτb, hb1, hsub⟩ :=
      hfol.1 (t/u) ⟨hτ0, hτ.2⟩ (by rw [hrun]; exact hstrip)
    have ha : a ∈ unitInterval := ⟨ha0.le, (haτ.trans hτ.2).le⟩
    have hb : b ∈ unitInterval := ⟨(hτ0.trans hτb).le, hb1.le⟩
    refine ⟨c, z, δ, η, ε, u*a, u*b, h1, h2, h3, h4, h5, h6, h7, mul_pos hu0 ha0, ?_, ?_, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_left haτ hu0
      rwa [hmul] at this
    · have := mul_lt_mul_of_pos_left hτb hu0
      rwa [hmul] at this
    · exact (mul_le_of_le_one_left hb.1 hu.2).trans_lt hb1
    · rw [part_of_prefix H hu ha hb] at hsub
      exact hsub
  · intro t htt hbase
    obtain ⟨A, u, hu, htu, rfl, hfol⟩ := reach t htt
    obtain ⟨hτ, hmul, hrun⟩ := scale t u htt.1 htu hu
    have hu0 : 0 < u := htt.1.trans_lt htu
    obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, hτb, hb1, hsub⟩ :=
      hfol.2 (t/u) hτ (by rw [hrun]; exact hbase)
    have ha : a ∈ unitInterval := by
      rcases h4 with ⟨-, ha0, -⟩ | ⟨ha0, haτ, -⟩
      · rw [ha0]; exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨ha0.le, (haτ.trans hτ.2).le⟩
    have hb : b ∈ unitInterval := ⟨(hτ.1.trans_lt hτb).le, hb1.le⟩
    refine ⟨c, ε, y, u*a, u*b, h1, h2, h3, ?_, h5, ?_, ?_, ?_⟩
    · rcases h4 with ⟨hτ0, ha0, hy⟩ | ⟨ha0, haτ, hx⟩
      · refine Or.inl ⟨?_, by rw [ha0, mul_zero], hy⟩
        rw [← hmul, hτ0, mul_zero]
      · refine Or.inr ⟨mul_pos hu0 ha0, ?_, hx⟩
        have := mul_lt_mul_of_pos_left haτ hu0
        rwa [hmul] at this
    · have := mul_lt_mul_of_pos_left hτb hu0
      rwa [hmul] at this
    · exact (mul_le_of_le_one_left hb.1 hu.2).trans_lt hb1
    · rw [part_of_prefix H hu ha hb] at hsub
      exact hsub

theorem atGrown_mono (p : PairParameters) {P Q : ∀ I J : AnnularCut, Fld I.window → (ℂ → ℂ) → Prop}
    (hPQ : ∀ I J h Φ, P I J h Φ → Q I J h Φ) (hP : AtGrown p P) : AtGrown p Q := by
  intro I good s hs K hK
  filter_upwards [hP I good s hs K hK] with J t
  intro hm hs' hlaw hsep
  filter_upwards [t hm hs' hlaw hsep] with h t
  intro A T hA hg Φ hΦ l0 l1
  exact hPQ _ _ _ _ (t A T hA hg Φ hΦ l0 l1)

theorem tailClauses_of (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hE : TailExtends p) :
    AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G → ∀ H, IsTail I J Φ G H →
      InteriorClause p J (restrictField J.window h) true H ∧
        EdgeClause p J (restrictField J.window h) true H := by
  intro I good s hs K hK
  filter_upwards [hE I good s hs K hK] with J e
  intro hm hs' hlaw hsep
  have pos : 0 < J.modulus := by rw [hs']; exact hs.1
  have lines : ∀ᵐ h ∂K J, ∀ n : ℕ, 1/((n:ℝ)+1) < J.modulus →
      ∃ A, J.lineBefore p (restrictField J.window h) true A ∧
        (∃ w, A.finish = pt w ∧ w.re = J.modulus - 1/((n:ℝ)+1)) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1/((n:ℝ)+1) < J.modulus
    · have base := (hL J hm hsep).2.1 true n hn
      rw [← hlaw.2] at base
      filter_upwards [ae_of_ae_map hlaw.1 base] with h u _
      obtain ⟨A, h1, h2, -⟩ := u
      exact ⟨A, h1, h2⟩
    · exact Eventually.of_forall fun _ hn' => absurd hn' hn
  filter_upwards [lines, e hm hs' hlaw hsep] with h l e
  intro A T hA hg Φ hΦ l0 l1 G hG H hH
  refine clauses_of_prefixes p J _ H pos hH.2.2.2.2.1 hH.2.2.2.2.2 fun n hn => ?_
  obtain ⟨B, hB, hw⟩ := l n hn
  exact ⟨B, hB, hw, e A T hA hg Φ hΦ l0 l1 G hG H hH B hB⟩

theorem tailInterior_of (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hE : TailExtends p) :
    TailInterior p :=
  atGrown_mono p (fun _ _ _ _ t G hG H hH => (t G hG H hH).1) (tailClauses_of p hL hE)

theorem tailContacts_of (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hE : TailExtends p) :
    TailContacts p :=
  atGrown_mono p (fun _ _ _ _ t G hG H hH => (t G hG H hH).2) (tailClauses_of p hL hE)

theorem secondRemainder_of_extends (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hT : TailShape p) (hE : TailExtends p) (hB : GraphBack p) : SecondRemainder p :=
  secondRemainder_of p hL hT (tailInterior_of p hL hE) (tailContacts_of p hL hE) hB

end IGBlueprint.Root79Line2


/-! ## `TailExtends`, root: a stopped line 2 of `J` and the rest of line 2 of `I` run along pieces of one countable family of
reference lines of `J`, which do not branch -/

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- disc rays and edge lines -/
abbrev LineIx := (ℂ × ℂ × ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℝ)

def lineOf (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) : LineIx → Curve
  | .inl (c,z,δ,η,ε) => I.localRay p s (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h
  | .inr (c,ε,y) => I.edgeLine p s c ε y h

/-- a disc ray of `I` as the interior clause uses it, with the start in `Z` in place of a rational start -/
def DiscOk (I : AnnularCut) (Z : Set ℂ) : ℂ × ℂ × ℚ × ℚ × ℚ → Prop
  | (c,z,δ,η,ε) => ratPoint c ∧ z ∈ Z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
      z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip

/-- an edge line as the edge clause uses it -/
def EdgeOk (p : PairParameters) (I : AnnularCut) (s : Bool) : ℚ × ℚ × ℝ → Prop
  | (c,ε,y) => 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      (y = (if s then I.force else I.driver) ∨ ∃ x : ℚ, y = x) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready

/-- The starts used in `J`: its rational points, and the points which `Φ` reads at rational points of `I`. -/
def Starts (Φ : ℂ → ℂ) : Set ℂ := {z | ratPoint z ∨ ratPoint (Φ z)}

/-! ### The named parts -/

/-- (P1) In the strip of `J` the rest of line 2 of `I` runs along disc rays of `J` with starts in `Starts Φ`. -/
def TailRayed (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G → ∀ H, IsTail I J Φ G H → ∀ t ∈ Ioo (0 : ℝ) 1, H.run t ∈ J.strip →
    ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), DiscOk J (Starts Φ) (c,z,δ,η,ε) ∧ 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      (H.part a b).subarc (lineOf p J (restrictField J.window h) true (.inl (c,z,δ,η,ε)))

/-- (P2) Where the rest is on the inner edge of `J`, which contains line 1, it runs along edge lines of `J`. -/
def TailAtInner (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G → ∀ H, IsTail I J Φ G H → ∀ t ∈ Ioo (0 : ℝ) 1, H.run t ∈ J.base →
    ∃ (c ε : ℚ) (y a b : ℝ), EdgeOk p J true (c,ε,y) ∧ 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      (H.part a b).subarc (lineOf p J (restrictField J.window h) true (.inr (c,ε,y)))

/-- (P3) Simple pieces of two disc rays of `J` with starts in `Starts Φ` do not branch. -/
def RaysNoBranch (p : PairParameters) : Prop :=
  AtGrown p fun _ J h Φ => ∀ i j, DiscOk J (Starts Φ) i → DiscOk J (Starts Φ) j → ∀ u v u' v' : ℝ,
    0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ u' → u' ≤ v' → v' ≤ 1 →
    ((lineOf p J (restrictField J.window h) true (.inl i)).part u v).Simple →
    ((lineOf p J (restrictField J.window h) true (.inl j)).part u' v').Simple →
    NoBranch ((lineOf p J (restrictField J.window h) true (.inl i)).part u v)
      ((lineOf p J (restrictField J.window h) true (.inl j)).part u' v')

/-- (P4) The edge lines of one cut are simple and do not branch. -/
def EdgesNest (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → J.separated → ∀ᵐ h ∂J.gaussian p,
    (∀ i, EdgeOk p J true i → (lineOf p J h true (.inr i)).Simple) ∧
      ∀ i j, EdgeOk p J true i → EdgeOk p J true j →
        NoBranch (lineOf p J h true (.inr i)) (lineOf p J h true (.inr j))

/-- (P5) A stopped line 2 of `J` and the rest of line 2 of `I` begin together. -/
def TailBegins (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G → ∀ H, IsTail I J Φ G H →
    ∀ A, J.lineBefore p (restrictField J.window h) true A →
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, A.run '' Icc 0 u = H.run '' Icc 0 v

/-! ### The root -/

/-- a point of a piece of a line may be used by it -/
def Usable (p : PairParameters) (J : AnnularCut) (Z : Set ℂ) (x : Sph) : LineIx × ℝ × ℝ → Prop
  | (.inl i, u, v) => x ∈ J.strip ∧ DiscOk J Z i ∧ 0 ≤ u ∧ u ≤ v ∧ v ≤ 1
  | (.inr k, u, v) => x ∈ J.base ∧ EdgeOk p J true k ∧ u = 0 ∧ v = 1

theorem stripBase (J : AnnularCut) {x : Sph} (h : x ∈ J.strip) (h' : x ∈ J.base) : False := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, e⟩ := h'
  have : w = z := OnePoint.coe_injective e
  subst this
  exact hz.1.ne' hw

theorem tailExtends_of (p : PairParameters) (h1 : TailRayed p) (h2 : TailAtInner p) (h3 : RaysNoBranch p)
    (h4 : EdgesNest p) (h5 : TailBegins p) : TailExtends p := by
  intro I good s hs K hK
  filter_upwards [h1 I good s hs K hK, h2 I good s hs K hK, h3 I good s hs K hK, h5 I good s hs K hK]
    with J e1 e2 e3 e5
  intro hm hs' hlaw hsep
  have edges : ∀ᵐ h ∂K J,
      (∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple) ∧
        ∀ i j, EdgeOk p J true i → EdgeOk p J true j →
          NoBranch (lineOf p J (restrictField J.window h) true (.inr i))
            (lineOf p J (restrictField J.window h) true (.inr j)) := by
    have base := h4 J hm hsep
    rw [← hlaw.2] at base
    exact ae_of_ae_map hlaw.1 base
  filter_upwards [edges, e1 hm hs' hlaw hsep, e2 hm hs' hlaw hsep, e3 hm hs' hlaw hsep, e5 hm hs' hlaw hsep]
    with h eg r1 r2 r3 r5
  intro A T hA hg Φ hΦ l0 l1 G hG H hH B hB
  set h' := restrictField J.window h with hh'
  set R : LineIx × ℝ × ℝ → Curve := fun i => (lineOf p J h' true i.1).part i.2.1 i.2.2 with hR
  have whole : ∀ k, R (.inr k, 0, 1) = lineOf p J h' true (.inr k) := fun k => part_one _
  -- the two clauses of a curve cover its interior times
  have cover : ∀ C : Curve, C.Simple → (∀ t ∈ Ioo (0 : ℝ) 1, C.run t ∈ J.strip ∨ C.run t ∈ J.base) →
      (∀ t ∈ Ioo (0 : ℝ) 1, C.run t ∈ J.strip →
        ∃ (i : ℂ × ℂ × ℚ × ℚ × ℚ) (a b : ℝ), DiscOk J (Starts Φ) i ∧ 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
          (C.part a b).subarc (lineOf p J h' true (.inl i))) →
      (∀ t ∈ Ioo (0 : ℝ) 1, C.run t ∈ J.base →
        ∃ (k : ℚ × ℚ × ℝ) (a b : ℝ), EdgeOk p J true k ∧ 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
          (C.part a b).subarc (lineOf p J h' true (.inr k))) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (i : LineIx × ℝ × ℝ) (a b : ℝ), 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
        Usable p J (Starts Φ) (C.run t) i ∧ (R i).Simple ∧ (C.part a b).subarc (R i) := by
    intro C hC inside rays edge t ht
    rcases inside t ht with hx | hx
    · obtain ⟨i, a, b, ok, ha, hat, htb, hb, hsub⟩ := rays t ht hx
      obtain ⟨u, hu, v, hv, he⟩ := hsub
      have hsim : (C.part a b).Simple := IGBlueprint.Lib.N4_5B.simple_part hC ha (hat.trans htb) hb
      have he' : R (.inl i, u, v) = C.part a b := he
      refine ⟨(.inl i, u, v), a, b, ha, hat, htb, hb, ⟨hx, ok, hu.1, hv.1, hv.2⟩, he' ▸ hsim, ?_⟩
      rw [he']
      exact ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, part_one _⟩
    · obtain ⟨k, a, b, ok, ha, hat, htb, hb, hsub⟩ := edge t ht hx
      refine ⟨(.inr k, 0, 1), a, b, ha, hat, htb, hb, ⟨hx, ok, rfl, rfl⟩, ?_, ?_⟩
      · rw [whole]; exact eg.1 k ok
      · rw [whole]; exact hsub
  have insideB : ∀ t ∈ Ioo (0 : ℝ) 1, B.run t ∈ J.strip ∨ B.run t ∈ J.base := fun t ht =>
    hB.2.2.2.1 (mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩)
  have insideH : ∀ t ∈ Ioo (0 : ℝ) 1, H.run t ∈ J.strip ∨ H.run t ∈ J.base := by
    intro t ht
    rcases hH.2.2.2.2.2 (mem_image_of_mem H.run ⟨ht.1.le, ht.2.le⟩) with h7 | h7
    · exact h7
    · have : H.firstTime J.oneEdge ≤ t := by
        refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨ht.1.le, ht.2.le⟩, h7⟩)
        rintro x (rfl | hx)
        exacts [zero_le_one, hx.1.1]
      exact absurd (hH.2.2.2.2.1 ▸ this) (not_le.2 ht.2)
  have follows := hB.2.2.2.2
  have coverB := cover B hB.1 insideB
    (fun t ht hx => by
      obtain ⟨c, z, δ, η, ε, a, b, hc, hz, d1, d2, d3, hzV, hU, ha, hat, htb, hb, hsub⟩ := follows.1 t ht hx
      exact ⟨(c,z,δ,η,ε), a, b, ⟨hc, Or.inl hz, d1, d2, d3, hzV, hU⟩, ha.le, hat, htb, hb.le, hsub⟩)
    (fun t ht hx => by
      obtain ⟨c, ε, y, a, b, hε, d2, hy, hcase, hr, htb, hb, hsub⟩ := follows.2 t ⟨ht.1.le, ht.2⟩ hx
      rcases hcase with ⟨h0, -, -⟩ | ⟨ha, hat, hx'⟩
      · exact absurd h0 ht.1.ne'
      exact ⟨(c,ε,y), a, b, ⟨hε, d2, hy, Or.inr hx', hr⟩, ha.le, hat, htb, hb.le, hsub⟩)
  have coverH := cover H hH.2.1 insideH
    (fun t ht hx => by
      obtain ⟨c, z, δ, η, ε, a, b, ok, rest⟩ := r1 A T hA hg Φ hΦ l0 l1 G hG H hH t ht hx
      exact ⟨(c,z,δ,η,ε), a, b, ok, rest⟩)
    (fun t ht hx => by
      obtain ⟨c, ε, y, a, b, ok, rest⟩ := r2 A T hA hg Φ hΦ l0 l1 G hG H hH t ht hx
      exact ⟨(c,ε,y), a, b, ok, rest⟩)
  have start : B.run 0 = H.run 0 := hB.2.1.trans hH.2.2.1.symm
  have nest : B.Prefix H ∨ H.Prefix B := by
    refine nested_of_pieces R (Usable p J (Starts Φ)) hB.1 hH.2.1 start
      (r5 A T hA hg Φ hΦ l0 l1 G hG H hH B hB) coverB coverH ?_
    rintro x ⟨i | i, u, v⟩ ⟨j | j, u', v'⟩ hi hj hSi hSj
    · exact r3 A T hA hg Φ hΦ l0 l1 i j hi.2.1 hj.2.1 u v u' v' hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
        hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2 hSi hSj
    · exact (stripBase J hi.1 hj.1).elim
    · exact (stripBase J hj.1 hi.1).elim
    · obtain ⟨-, oki, rfl, rfl⟩ := hi
      obtain ⟨-, okj, rfl, rfl⟩ := hj
      rw [whole, whole]
      exact eg.2 i j oki okj
  -- the rest ends on the outer edge, which the stopped line does not meet
  refine nest.resolve_right fun hpre => ?_
  obtain ⟨t, ht, e⟩ := hpre
  have h7 : B.run t = H.finish := by
    have h8 := congrArg Curve.finish e
    rwa [IGBlueprint.Lib.N1_1J.part_finish] at h8
  have pos : 0 < J.modulus := by rw [hs']; exact hs.1
  obtain ⟨w, hw, hwe⟩ := hH.2.2.2.1
  rcases hB.2.2.2.1 (mem_image_of_mem B.run ht) with hx | hx <;>
  · obtain ⟨z, hz, hze⟩ := hx
    have : z = w := OnePoint.coe_injective (hze.trans (h7.trans hwe.symm))
    subst this
    simp only [mem_setOf_eq, mem_Ioo] at hz hw
    linarith [hz]

end IGBlueprint.Root79Line2


section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### w2: `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

end AnnularCut
end IGBlueprint
end
end File_w2_Cylinder

section
set_option autoImplicit false
noncomputable section Nc_NestRoot
open MeasureTheory Set Filter Topology IGBlueprint.Lib.N79_1Nest
open scoped Real

namespace IGBlueprint
namespace AnnularCut

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A B : Curve}

end AnnularCut
end IGBlueprint
end Nc_NestRoot
end

section
set_option autoImplicit false
noncomputable section Nc_RaysRoot
open MeasureTheory Set Filter Topology Metric IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Angle
open scoped Real

namespace IGBlueprint
namespace AnnularCut

end AnnularCut
end IGBlueprint
end Nc_RaysRoot
end

section
set_option autoImplicit false
noncomputable section Nc_EdgeRoot
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Lib.N79_1Angle
open scoped Real

namespace IGBlueprint
namespace AnnularCut

end AnnularCut
end IGBlueprint
end Nc_EdgeRoot
end

section
set_option autoImplicit false
noncomputable section Nc_CutRoot
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Cut
open scoped Real

namespace IGBlueprint

namespace AnnularCut

end AnnularCut
end IGBlueprint
end Nc_CutRoot
end

section
set_option autoImplicit false
noncomputable section Nc_EdgeWordsDone
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
open scoped Real

namespace IGBlueprint
namespace AnnularCut

end AnnularCut
end IGBlueprint
end Nc_EdgeWordsDone
end

section File_s1ReadAngle
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.AnnularCut
open IGBlueprint

end IGBlueprint.AnnularCut

end
end File_s1ReadAngle

section File_cutLemmas
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.QLines
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

end IGBlueprint.QLines
end
end File_cutLemmas

section File_planeH
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N79_1Plane.H275
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Nest
  IGBlueprint.Lib.N79_1Plane
variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}
/-- **Common arcs persist.** For almost every plane field, two rays of one angle which run together for a moment run
together ever after. -/
theorem ae_persist (h275 : type_of% @IGBlueprint.n27_5) (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), Ridge (ln F θ z h) z ∧ Ridge (ln F θ w h) w ∧
      ∀ s t, Co (ln F θ z h) (ln F θ w h) s t → Mat (ln F θ z h) (ln F θ w h) s t := by
  filter_upwards [ae_contact (F := F) h275 IGBlueprint.n28_2 hk hG hF θ z w, ae_ray hk hF θ z,
    ae_ray hk hF θ w] with h hc h1 h2
  exact ⟨h1.ridge z, h2.ridge w, fun s t hco =>
    mat_of_co (h1.ridge z) (h2.ridge w) (fun a b hab => (hc a b hab).1.keep) hco⟩

/-- **Simple pieces of two rays of one angle do not branch**, however the rays are stopped. -/
theorem ae_noBranch (h275 : type_of% @IGBlueprint.n27_5) (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ T T' u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((seen (ray F θ z h) z T).part u v).Simple → ((seen (ray F θ w h) w T').part u' v').Simple →
      NoBranch ((seen (ray F θ z h) z T).part u v) ((seen (ray F θ w h) w T').part u' v') := by
  filter_upwards [ae_persist h275 hk hG hF θ z w] with h ⟨h1, h2, hM⟩ T T' u v u' v' hu huv hv hu' huv' hv' hC hD
  obtain ⟨τ, hτc, hτm, hτ⟩ := seen_part (e := ray F θ z h) h1 T hu huv hv
  obtain ⟨σ, hσc, hσm, hσ⟩ := seen_part (e := ray F θ w h) h2 T' hu' huv' hv'
  exact noBranch_of_times hC hD h2.arc hM hτc hτm hσc hσm (fun c hc => (hτ c hc).1) fun c hc => (hσ c hc).1

end IGBlueprint.Lib.N79_1Plane.H275
end
end File_planeH

section File_angleH
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric Topology
namespace IGBlueprint.Lib.N79_1Angle.H28
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N79_1Nest
  IGBlueprint.Lib.N79_1Plane IGBlueprint.Lib.N79_1Angle
variable {q : ℝ} {a z : ℂ} {d e ε : ℝ}
variable {a' z' : ℂ} {d' e' ε' : ℝ}
theorem ae_noBranch_disc (hq : flowing q) (h28 : PlaneGraph (sd q) ∧ ∃ G, PlaneVersion (sd q) G) (h275 : type_of% @IGBlueprint.n27_5) (c : ℝ)
    (hz : z ∈ ball a d) (h1 : d < e) (h2 : e < ε) (hz' : z' ∈ ball a' d') (h1' : d' < e') (h2' : e' < ε')
    {F : Fld (around (win (ball a e)) z) → Curve}
    (hF : Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F)
    {F' : Fld (around (win (ball a' e')) z') → Curve}
    (hF' : Reads q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z' F')
    {B X : Window} (hOX : win (ball a e) ≤ X) (hOX' : win (ball a' e') ≤ X) (hXB : X ≤ B)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Fld B}
    (hred : AEMeasurable (fun ω => reduceField (sd q).r (restrictField X (T ω))) P)
    (hac : P.map (fun ω => reduceField (sd q).r (restrictField X (T ω))) ≪
      (wpField (sd q).r).map fun f => f.part X)
    (hm : AEMeasurable (fun ω => moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω))) P)
    (hma : P.map (fun ω => moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω))) ≪
      dataLaw q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z)
    (hm' : AEMeasurable
      (fun ω => moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω))) P)
    (hma' : P.map (fun ω => moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω))) ≪
      dataLaw q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z') :
    ∀ᵐ ω ∂P, ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      (((F (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω)))).map
        (translate z)).part u v).Simple →
      (((F' (moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω)))).map
        (translate z')).part u' v').Simple →
      NoBranch (((F (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω)))).map
        (translate z)).part u v)
        (((F' (moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω)))).map
          (translate z')).part u' v') := by
  obtain ⟨hG, G, hGv⟩ := h28
  have hr := r_pos hq
  have hOne : (points (win (ball a e))).Nonempty :=
    ⟨z, by rw [N79_1.points_disc]; exact ball_subset_ball h1.le hz⟩
  have hOne' : (points (win (ball a' e'))).Nonempty :=
    ⟨z', by rw [N79_1.points_disc]; exact ball_subset_ball h1'.le hz'⟩
  have hXne : (points X).Nonempty := hOne.mono hOX
  have : Fact (points X).Nonempty := ⟨hXne⟩
  have hσ : (sd q).σ ≠ 0 := (show 0 < (sd q).σ from N28_4Fin.chi_pos' hq).ne'
  have hθ : c / (sd q).σ * (sd q).σ = c := div_mul_cancel₀ _ hσ
  set Q : Fld X → Prop := fun w => ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
    ((read hq hG c a z d e w).part u v).Simple → ((read hq hG c a' z' d' e' w).part u' v').Simple →
    NoBranch ((read hq hG c a z d e w).part u v) ((read hq hG c a' z' d' e' w).part u' v') with hQ
  have hplane : ∀ᵐ h ∂plaw (sd q), Q (code (sd q).r X h) := by
    filter_upwards [IGBlueprint.Lib.N79_1Plane.H275.ae_noBranch h275 hq hG hGv (c / (sd q).σ) z z',
      ae_read_plane hq hG hGv (c / (sd q).σ) c hθ hz h1 hXne hOX,
      ae_read_plane hq hG hGv (c / (sd q).σ) c hθ hz' h1' hXne hOX'] with h hh he he'
    simp only [hQ, he, he']
    exact hh _ _
  have hQP : ∀ᵐ ω ∂P, Q (code (sd q).r X (T ω)) :=
    ae_transfer hr hXne hred (good hq) rfl hac hplane
  have hRa := ae_of_ae_map hm (hma.ae_le (ae_reads hq hG hz h1 h2 hF))
  have hRa' := ae_of_ae_map hm' (hma'.ae_le (ae_reads hq hG hz' h1' h2' hF'))
  filter_upwards [hQP, hRa, hRa'] with ω hω hR hR'
  have he : (F (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) (T ω)))).map (translate z) =
      read hq hG c a z d e (code (sd q).r X (T ω)) := by
    rw [hR]; unfold read
    rw [reduce_move_code hr c hXne hOne hOX hXB]
  have he' : (F' (moveField (around (win (ball a' e')) z') z' c (restrictField (win (ball a' e')) (T ω)))).map
      (translate z') = read hq hG c a' z' d' e' (code (sd q).r X (T ω)) := by
    rw [hR']; unfold read
    rw [reduce_move_code hr c hXne hOne' hOX' hXB]
  rw [he, he']
  exact hω

theorem ae_noBranch_annulus (hq : flowing q) (h28 : PlaneGraph (sd q) ∧ ∃ G, PlaneVersion (sd q) G) (h275 : type_of% @IGBlueprint.n27_5) (c : ℝ) {N : Window} (hN : LQGMetric.ZBAdmissible N) {m β : ℂ → ℝ}
    {φ : ℂ → ℂ} (hm : Harmonic (points N) m)
    (hz : z ∈ ball a d) (h1 : d < e) (h2 : e < ε) (hz' : z' ∈ ball a' d') (h1' : d' < e') (h2' : e' < ε')
    (hφ : DifferentiableOn ℂ φ (ball a ε)) (hφ' : DifferentiableOn ℂ φ (ball a' ε'))
    (hi : InjOn φ (ball a ε)) (hi' : InjOn φ (ball a' ε'))
    (hij : (closedBall a d ∩ closedBall a' d').Nonempty → InjOn φ (ball a ε ∪ ball a' ε'))
    (hmaps : MapsTo φ (ball a ε) (points N)) (hmaps' : MapsTo φ (ball a' ε') (points N))
    (hβ : Harmonic (ball a ε) β) (hβ' : Harmonic (ball a' ε') β)
    {F : Fld (around (win (ball a e)) z) → Curve}
    (hF : Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F)
    {F' : Fld (around (win (ball a' e')) z') → Curve}
    (hF' : Reads q (win (ball a' d')) (win (ball a' e')) (win (ball a' ε')) z' F') :
    ∀ᵐ h ∂gffLaw N m, ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      (((F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map
        (translate z)).part u v).Simple →
      (((F' (moveField (around (win (ball a' e')) z') z' c (pullAdd (win (ball a' e')) φ β h))).map
        (translate z')).part u' v').Simple →
      NoBranch (((F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map
        (translate z)).part u v)
        (((F' (moveField (around (win (ball a' e')) z') z' c (pullAdd (win (ball a' e')) φ β h))).map
          (translate z')).part u' v') := by
  have hmv := moved_ac hq c hN hm hz h1 h2 hφ hi hmaps hβ
  have hmv' := moved_ac hq c hN hm hz' h1' h2' hφ' hi' hmaps' hβ'
  have hpt : ∀ (x : ℂ) (r : ℝ), points (win (ball x r)) = ball x r := N79_1.points_disc
  have hd0 : 0 < d := pos_of_mem_ball hz
  have hd0' : 0 < d' := pos_of_mem_ball hz'
  have he0 : 0 < e := hd0.trans h1
  have he0' : 0 < e' := hd0'.trans h1'
  obtain ⟨f, hef, hfε⟩ := exists_between h2
  obtain ⟨f', hef', hfε'⟩ := exists_between h2'
  have hf0 : 0 < f := he0.trans hef
  have hf0' : 0 < f' := he0'.trans hef'
  have hfar : ∀ (x : ℂ) (r : ℝ), 0 < r → ∀ U : Window, points U ⊆ ball x r → LQGMetric.ZBAdmissible U := by
    intro x r hr U hU
    have hd : Disjoint (points U) (ball (x + ((r + 1 : ℝ) : ℂ)) 1) := by
      refine Disjoint.mono_left hU (ball_disjoint_ball ?_)
      rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact N22_1.zbAdmissible_of_disjoint_ball one_pos hd
  by_cases hov : (closedBall a d ∩ closedBall a' d').Nonempty
  · have hi2 := hij hov
    set B : Window := win (ball a ε ∪ ball a' ε') with hBdef
    set X : Window := win (ball a e ∪ ball a' e') with hXdef
    set X'' : Window := win (ball a f ∪ ball a' f') with hX''def
    have hPB : points B = ball a ε ∪ ball a' ε' := (isOpen_ball.union isOpen_ball).interior_eq
    have hPX : points X = ball a e ∪ ball a' e' := (isOpen_ball.union isOpen_ball).interior_eq
    have hPX'' : points X'' = ball a f ∪ ball a' f' := (isOpen_ball.union isOpen_ball).interior_eq
    have hcomp : ∀ r r' s s' : ℝ, 0 < r → 0 < r' → r < s → r' < s' →
        IsCompact (closure (ball a r ∪ ball a' r')) ∧ closure (ball a r ∪ ball a' r') ⊆ ball a s ∪ ball a' s' := by
      intro r r' s s' hr hr' hrs hrs'
      rw [closure_union, closure_ball a hr.ne', closure_ball a' hr'.ne']
      exact ⟨(isCompact_closedBall a r).union (isCompact_closedBall a' r'),
        union_subset_union (closedBall_subset_ball hrs) (closedBall_subset_ball hrs')⟩
    have hX : insideCompactly X X'' := by
      unfold insideCompactly; rw [hPX, hPX'']; exact hcomp _ _ _ _ he0 he0' hef hef'
    have hX'' : insideCompactly X'' B := by
      unfold insideCompactly; rw [hPX'', hPB]; exact hcomp _ _ _ _ hf0 hf0' hfε hfε'
    have hB : LQGMetric.ZBAdmissible B := by
      have hε0 : 0 < ε := he0.trans h2
      have hε0' : 0 < ε' := he0'.trans h2'
      refine hfar a (ε + ε' + dist a' a) (by positivity) B ?_
      rw [hPB]
      refine union_subset (ball_subset_ball ?_) (ball_subset_ball' ?_)
      · linarith [dist_nonneg (x := a') (y := a)]
      · linarith
    have hφB : DifferentiableOn ℂ φ (points B) := by
      rw [hPB]; exact hφ.union_of_isOpen hφ' isOpen_ball isOpen_ball
    have hiB : InjOn φ (points B) := by rw [hPB]; exact hi2
    have hmB : MapsTo φ (points B) (points N) := by rw [hPB]; exact hmaps.union hmaps'
    have hβB : Harmonic (points B) β := by
      rw [hPB]; exact fun x hx => hx.elim (hβ x) (hβ' x)
    have hXne : (points X).Nonempty := ⟨z, by rw [hPX]; exact Or.inl (ball_subset_ball h1.le hz)⟩
    have hOX : win (ball a e) ≤ X := by
      change points _ ⊆ points _; rw [hpt, hPX]; exact subset_union_left
    have hOX' : win (ball a' e') ≤ X := by
      change points _ ⊆ points _; rw [hpt, hPX]; exact subset_union_right
    have hXB : X ≤ B := by
      change points _ ⊆ points _; rw [hPX, hPB]
      exact union_subset_union (ball_subset_ball h2.le) (ball_subset_ball h2'.le)
    have hred := red_ac (sd q) (good hq) rfl hN hB hm hX hX'' hXne hφB hiB hmB hβB
    have hres : ∀ (O : Window), O ≤ B → ∀ h : Fld N, restrictField O (pullAdd B φ β h) = pullAdd O φ β h :=
      fun O hO h => N21_2.restrictField_pullAdd hO hφB hiB hmB (N25_2.continuousOn_of_harmonic hβB) h
    have h3 := ae_noBranch_disc hq h28 h275 c hz h1 h2 hz' h1' h2' hF hF' (B := B) (X := X) hOX hOX' hXB
      (P := gffLaw N m) (T := fun h => pullAdd B φ β h) hred.1 hred.2
    simp only [hres _ (hOX.trans hXB), hres _ (hOX'.trans hXB)] at h3
    exact h3 hmv.1 hmv.2 hmv'.1 hmv'.2
  · obtain ⟨hG, G, hGv⟩ := h28
    have hr := r_pos hq
    have hσ : (sd q).σ ≠ 0 := (show 0 < (sd q).σ from N28_4Fin.chi_pos' hq).ne'
    have hθ : c / (sd q).σ * (sd q).σ = c := div_mul_cancel₀ _ hσ
    have hin : ∀ {a z : ℂ} {d e ε : ℝ}, z ∈ ball a d → d < e → e < ε → DifferentiableOn ℂ φ (ball a ε) →
        InjOn φ (ball a ε) → MapsTo φ (ball a ε) (points N) → Harmonic (ball a ε) β →
        ∀ F : Fld (around (win (ball a e)) z) → Curve,
        Reads q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z F →
        AEMeasurable (fun h => moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))
          (gffLaw N m) →
        (gffLaw N m).map (fun h => moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h)) ≪
          dataLaw q (win (ball a d)) (win (ball a e)) (win (ball a ε)) z →
        ∀ᵐ h ∂gffLaw N m, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
          (((F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map
            (translate z)).part u v).run t ∈ pt '' closedBall a d := by
      intro a z d e ε hz h1 h2 hφ hi hmaps hβ F hF hmm hma
      have hz0 : (0 : ℂ) ∈ ball (a - z) d := by
        rw [mem_ball_iff_norm] at hz ⊢
        simpa [norm_sub_rev] using hz
      have he0 : 0 < e := (pos_of_mem_ball hz).trans h1
      obtain ⟨f, hef, hfε⟩ := exists_between h2
      have hPO : points (win (ball a e)) = ball a e := hpt _ _
      have hsub : ball a e ⊆ ball a ε := ball_subset_ball h2.le
      have hOne : (points (win (ball a e))).Nonempty := ⟨z, by rw [hPO]; exact ball_subset_ball h1.le hz⟩
      obtain ⟨g, heg, hgf⟩ := exists_between hef
      have hred := red_ac (sd q) (good hq) rfl (N := N) (B := win (ball a ε)) (X := (win (ball a e))) (X'' := win (ball a g))
        (m := m) (β := β) (φ := φ) hN (hfar a ε (he0.trans h2) _ (hpt _ _).le) hm
        (N79_1.disc_compactly a he0 heg) (N79_1.disc_compactly a (he0.trans heg) (hgf.trans hfε)) hOne
        (by rw [hpt]; exact hφ) (by rw [hpt]; exact hi) (by rw [hpt]; exact hmaps) (by rw [hpt]; exact hβ)
      have hOB : (win (ball a e)) ≤ win (ball a ε) := by change points _ ⊆ points _; rw [hPO, hpt]; exact hsub
      have hres : ∀ h : Fld N, restrictField (win (ball a e)) (pullAdd (win (ball a ε)) φ β h) = pullAdd (win (ball a e)) φ β h := fun h =>
        N21_2.restrictField_pullAdd hOB (by rw [hpt]; exact hφ) (by rw [hpt]; exact hi)
          (by rw [hpt]; exact hmaps) (by rw [hpt]; exact N25_2.continuousOn_of_harmonic hβ) h
      have hQ := ae_transfer hr hOne hred.1 (good hq) rfl hred.2
        (Q := fun w => ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
          ((read hq hG c a z d e w).part u v).run t ∈ pt '' closedBall a d)
        (by
          filter_upwards [ae_read_plane hq hG hGv (c / (sd q).σ) c hθ hz h1 (X := (win (ball a e))) hOne le_rfl,
            ae_ray hq hGv (c / (sd q).σ) z] with h he hR u v hu huv hv
          rw [he, N79_1.around_disc]
          exact seen_mem (hR.ridge z) hz0 hu huv hv)
      have hRa := ae_of_ae_map hmm (hma.ae_le (ae_reads hq hG hz h1 h2 hF))
      filter_upwards [hQ, hRa] with h hh hR u v hu huv hv t ht
      have he : (F (moveField (around (win (ball a e)) z) z c (pullAdd (win (ball a e)) φ β h))).map (translate z) =
          read hq hG c a z d e (code (sd q).r (win (ball a e)) (pullAdd (win (ball a ε)) φ β h)) := by
        rw [hR]; unfold read
        rw [reduce_move_code hr c hOne hOne le_rfl hOB, hres]
      rw [he]
      exact hh u v hu huv hv t ht
    have hA := hin hz h1 h2 hφ hi hmaps hβ F hF hmv.1 hmv.2
    have hA' := hin hz' h1' h2' hφ' hi' hmaps' hβ' F' hF' hmv'.1 hmv'.2
    filter_upwards [hA, hA'] with h hh hh' u v u' v' hu huv hv hu' huv' hv' _ _
    intro p0 p q0 q' hp0 hpp hp1 hq0 hqq hq1 _ hst
    exfalso
    obtain ⟨x, hx, hxe⟩ := hh u v hu huv hv p0 ⟨hp0, (hpp.trans hp1).le⟩
    obtain ⟨y, hy, hye⟩ := hh' u' v' hu' huv' hv' q0 ⟨hq0, (hqq.trans hq1).le⟩
    have : x = y := OnePoint.coe_injective (hxe.trans (hst.trans hye.symm))
    exact hov ⟨x, hx, this ▸ hy⟩
end IGBlueprint.Lib.N79_1Angle.H28
end
end File_angleH

/-! ## The uniqueness of the reading map, and the two parts `RaysNoBranch` and `EdgesNest` -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- On the open strip two points with the same point of the sphere differ by whole turns. -/
theorem logPoint_fibre {I : AnnularCut} (hI : I.marked) {x y : ℂ} (hx : x ∈ I.openStrip)
    (hy : y ∈ I.openStrip) (he : I.logPoint x = I.logPoint y) :
    ∃ k : ℤ, x = y + (k : ℂ) * (2 * π * Complex.I) := by
  have hbij := hI.2.2.2.2.1.1.2.2.1
  have hmem : ∀ w ∈ I.openStrip,
      pt (Complex.exp (w - (I.modulus : ℂ))) ∈ pt '' AnnularCut.ring I.modulus := by
    intro w hw
    refine ⟨_, ?_, rfl⟩
    have e1 : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have hw' : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
    · rw [e1, Real.exp_lt_one_iff]; linarith [hw'.2]
  have h1 := hbij.injOn (hmem x hx) (hmem y hy) he
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
  exact ⟨k, by linear_combination hk⟩

/-- Every fibre of `logPoint` on the open strip is countable. -/
theorem logPoint_fibre_countable {I : AnnularCut} (hI : I.marked) (q : Sph) :
    {w : ℂ | w ∈ I.openStrip ∧ I.logPoint w = q}.Countable := by
  by_cases h : ∃ y, y ∈ I.openStrip ∧ I.logPoint y = q
  · obtain ⟨y, hy, rfl⟩ := h
    refine (countable_range fun k : ℤ => y + (k : ℂ) * (2 * π * Complex.I)).mono ?_
    rintro x ⟨hx, he⟩
    obtain ⟨k, hk⟩ := logPoint_fibre hI hx hy he
    exact ⟨k, hk.symm⟩
  · have e : {w : ℂ | w ∈ I.openStrip ∧ I.logPoint w = q} = ∅ :=
      eq_empty_of_forall_notMem fun w hw => h ⟨w, hw⟩
    rw [e]
    exact countable_empty

/-- **Uniqueness of the reading map.** Two maps which read `I` in `J` agree on the open strip of `J`. The lines `A`
and `B` through which they are given may differ. -/
theorem reads_unique {I J : AnnularCut} {A B : Curve} {Φ Ψ : ℂ → ℂ} (hI : I.marked) (hJ : J.marked)
    (h1 : Reads I A J Φ) (h2 : Reads I B J Ψ) : EqOn Φ Ψ J.openStrip := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have hS : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
  have hconn : IsPreconnected J.openStrip := by
    rw [hS]
    exact ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hturn : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  set f : ℂ → ℂ := fun w => (Φ w - Ψ w) / (2 * π * Complex.I) with hf
  have hfc : ContinuousOn f J.openStrip := (h1.1.sub h2.1).div_const _
  have hint : MapsTo f J.openStrip (range ((↑) : ℤ → ℂ)) := by
    intro w hw
    obtain ⟨ha, ea⟩ := h1.2.1 w hw
    obtain ⟨hb, eb⟩ := h2.2.1 w hw
    obtain ⟨k, hk⟩ := logPoint_fibre hI ha hb (ea.trans eb.symm)
    refine ⟨k, ?_⟩
    change (k : ℂ) = (Φ w - Ψ w) / (2 * π * Complex.I)
    rw [hk, add_sub_cancel_left, mul_div_cancel_right₀ _ hturn]
  -- the integer is the same at all points
  have hconst : ∀ x ∈ J.openStrip, ∀ y ∈ J.openStrip, f x = f y := by
    intro x hx y hy
    have hre : ContinuousOn (fun w => (f w).re) J.openStrip := Complex.continuous_re.comp_continuousOn hfc
    have hval : ∀ w ∈ J.openStrip, ∃ k : ℤ, (k : ℂ) = f w := fun w hw => hint hw
    obtain ⟨k, hk⟩ := hval x hx
    obtain ⟨l, hl⟩ := hval y hy
    have key : k = l := by
      by_contra hne
      have hbetween : ∃ t : ℝ, t ∈ uIcc (k : ℝ) l ∧ ∀ n : ℤ, (n : ℝ) ≠ t := by
        refine ⟨((min k l : ℤ) : ℝ) + 1/2, ?_, ?_⟩
        · have hlt : min k l + 1 ≤ max k l := by
            rcases lt_or_gt_of_ne hne with h | h
            · rw [min_eq_left h.le, max_eq_right h.le]; omega
            · rw [min_eq_right h.le, max_eq_left h.le]; omega
          have hlt' : ((min k l : ℤ) : ℝ) + 1 ≤ ((max k l : ℤ) : ℝ) := by exact_mod_cast hlt
          rw [uIcc, mem_Icc]
          push_cast at hlt' ⊢
          constructor <;> linarith
        · intro n hn
          have : (2 * n : ℤ) = 2 * min k l + 1 := by
            have : (2 * (n : ℝ)) = 2 * ((min k l : ℤ) : ℝ) + 1 := by rw [hn]; ring
            exact_mod_cast this
          omega
      obtain ⟨t, ht, hno⟩ := hbetween
      have hxk : (f x).re = k := by rw [← hk]; simp
      have hyl : (f y).re = l := by rw [← hl]; simp
      have himg := (hconn.image _ hre).ordConnected.uIcc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      rw [hxk, hyl] at himg
      obtain ⟨w, hw, hwt⟩ := himg ht
      obtain ⟨n, hn⟩ := hval w hw
      exact hno n (by rw [← hwt]; change (n : ℝ) = (f w).re; rw [← hn]; simp)
    rw [← hk, ← hl, key]
  -- and the limit at the modulus makes it zero
  have hne : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [hS, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simpa using hm.le
  have hlim : Tendsto f (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    have h := (h1.2.2.1.sub h2.2.2.1).div_const (2 * π * Complex.I)
    simpa [hf] using h
  intro w hw
  have hev : ∀ᶠ z in 𝓝[J.openStrip] (J.modulus : ℂ), f z = f w :=
    eventually_nhdsWithin_of_forall fun z hz => hconst z hz w hw
  have h0 : f w = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm)) hlim
  have := (div_eq_zero_iff.1 h0).resolve_right hturn
  exact sub_eq_zero.1 this

/-! ### Disc rays with starts in a countable set -/

/-- The argument for two disc rays of rational discs holds for every fixed countable set of starts. -/
theorem rays_ae_in (p : PairParameters) (I : AnnularCut) (s : Bool) (hp : p.good) (hI : I.RayFacts p)
    (h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F)
    (h275 : type_of% @IGBlueprint.n27_5)
    (Z : Set ℂ) (hZ : Z.Countable) :
    ∀ᵐ h ∂I.gaussian p, ∀ i j, DiscOk I Z i → DiscOk I Z j → ∀ u v u' v' : ℝ,
      0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ u' → u' ≤ v' → v' ≤ 1 →
      ((lineOf p I h s (.inl i)).part u v).Simple → ((lineOf p I h s (.inl j)).part u' v').Simple →
      NoBranch ((lineOf p I h s (.inl i)).part u v) ((lineOf p I h s (.inl j)).part u' v') := by
  set R : Set ℂ := range (fun x : ℚ × ℚ => (x.1 : ℂ) + (x.2 : ℂ)*Complex.I) with hR
  have hRc : R.Countable := countable_range _
  set T : Set (ℂ × ℂ × ℚ × ℚ × ℚ) := R ×ˢ (Z ×ˢ univ) with hT
  have hTc : T.Countable := hRc.prod (hZ.prod countable_univ)
  have hmem : ∀ i, DiscOk I Z i → i ∈ T := by
    rintro ⟨c,z,δ,η,ε⟩ h
    obtain ⟨⟨a, b, hc⟩, hz, -⟩ := h
    exact ⟨⟨(a, b), hc.symm⟩, hz, mem_univ _⟩
  suffices H : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, ∀ j ∈ T, DiscOk I Z i → DiscOk I Z j →
      ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((lineOf p I h s (.inl i)).part u v).Simple → ((lineOf p I h s (.inl j)).part u' v').Simple →
      NoBranch ((lineOf p I h s (.inl i)).part u v) ((lineOf p I h s (.inl j)).part u' v') by
    filter_upwards [H] with h hh i j hi hj u v u' v' hu huv hv hu' huv' hv' hS hS'
    have hlt : ∀ (c : Curve) (a b : ℝ), a ≤ b → (c.part a b).Simple → a < b := by
      intro c a b hab hs
      refine hab.lt_of_ne fun he => ?_
      subst he
      rw [IGBlueprint.Lib.N7_4.part_self_eq_const] at hs
      have hk : ∀ t ∈ Icc (0 : ℝ) 1, (Curve.const (c.run a)).run t = c.run a :=
        fun t ht => IGBlueprint.Lib.N5_2Fin.run_const (F := fun _ => c.run a) (fun _ => rfl) t ht
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      exact zero_ne_one (hs h0 h1 ((hk 0 h0).trans (hk 1 h1).symm))
    exact hh i (hmem i hi) j (hmem j hj) hi hj u v u' v' hu (hlt _ _ _ huv hS) hv hu' (hlt _ _ _ huv' hS') hv' hS hS'
  refine (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hTc).2 fun j _ => ?_
  by_cases hok : DiscOk I Z i ∧ DiscOk I Z j
  swap
  · exact Eventually.of_forall fun h hi hj => absurd ⟨hi, hj⟩ hok
  obtain ⟨c,z,δ,η,ε⟩ := i
  obtain ⟨c',z',δ',η',ε'⟩ := j
  obtain ⟨⟨-, -, h1, h2, h3, hzV, hU⟩, ⟨-, -, h1', h2', h3', hzV', hU'⟩⟩ := hok
  have hstrip : ∀ (c : ℂ) (r : ℝ), onSphere (win (Metric.ball c r)) ⊆ I.strip → Metric.ball c r ⊆ I.openStrip := by
    intro c r h x hx
    obtain ⟨y, hy, e⟩ := h ⟨x, by rwa [IGBlueprint.Lib.N79_1.points_disc], rfl⟩
    have : y = x := OnePoint.coe_injective e
    exact this ▸ hy
  have hs := hstrip _ _ hU
  have hs' := hstrip _ _ hU'
  rw [IGBlueprint.Lib.N79_1.points_disc] at hzV hzV'
  have r1 : (δ : ℝ) < η := by exact_mod_cast h1
  have r2 : (η : ℝ) < ε := by exact_mod_cast h2
  have r1' : (δ' : ℝ) < η' := by exact_mod_cast h1'
  have r2' : (η' : ℝ) < ε' := by exact_mod_cast h2'
  have hspec : ∀ (c z : ℂ) (d e ε : ℝ), z ∈ Metric.ball c d → d < e → e < ε →
      IGBlueprint.Lib.N79_1Angle.Reads p.q (win (Metric.ball c d)) (win (Metric.ball c e)) (win (Metric.ball c ε)) z
        (Classical.epsilon (RayVersion p (win (Metric.ball c d)) (win (Metric.ball c e))
          (win (Metric.ball c ε)) z)) := by
    intro c z d e ε hz h1 h2
    obtain ⟨F, hFm, -, hFa⟩ := IGBlueprint.Lib.N79_1.ray_member_of_planeGraph p.q hp.1 h28.1 c z hz h1 h2
    exact Classical.epsilon_spec (p := RayVersion p (win (Metric.ball c d)) (win (Metric.ball c e))
      (win (Metric.ball c ε)) z) ⟨F, hFm, hFa⟩
  have hii : ∀ (c : ℂ) (r : ℝ), Metric.ball c r ⊆ I.openStrip → 2*r < π →
      InjOn (localCoord (I.logPoint ∘ value)) (Metric.ball c r) := by
    intro c r hsub hr x hx y hy he
    refine hI.inj x (hsub hx) y (hsub hy) he ?_
    have h4 := (Complex.abs_im_le_norm (x - y)).trans_lt
      (show ‖x - y‖ < 2*r by
        rw [← dist_eq_norm, two_mul]
        exact (dist_triangle_right x y c).trans_lt (add_lt_add (Metric.mem_ball.1 hx) (Metric.mem_ball.1 hy)))
    rw [Complex.sub_im] at h4
    unfold fullTurn
    linarith [Real.pi_pos]
  have hunion : (Metric.closedBall c (δ : ℝ) ∩ Metric.closedBall c' (δ' : ℝ)).Nonempty →
      InjOn (localCoord (I.logPoint ∘ value)) (Metric.ball c (ε : ℝ) ∪ Metric.ball c' (ε' : ℝ)) := by
    rintro ⟨w, hw, hw'⟩ x hx y hy he
    have hsub : Metric.ball c (ε : ℝ) ∪ Metric.ball c' (ε' : ℝ) ⊆ I.openStrip := union_subset hs hs'
    refine hI.inj x (hsub hx) y (hsub hy) he ?_
    have hcc : dist c c' ≤ δ + δ' := (dist_triangle_left c c' w).trans (add_le_add hw hw')
    have key : ∀ v ∈ Metric.ball c (ε : ℝ) ∪ Metric.ball c' (ε' : ℝ),
        ∀ v' ∈ Metric.ball c (ε : ℝ) ∪ Metric.ball c' (ε' : ℝ), dist v v' < fullTurn := by
      intro v hv v' hv'
      have e0 : (0 : ℝ) < ε := dist_nonneg.trans_lt ((Metric.mem_ball.1 hzV).trans (r1.trans r2))
      have e0' : (0 : ℝ) < ε' := dist_nonneg.trans_lt ((Metric.mem_ball.1 hzV').trans (r1'.trans r2'))
      unfold fullTurn
      have hcross : ∀ a ∈ Metric.ball c (ε : ℝ), ∀ b ∈ Metric.ball c' (ε' : ℝ), dist a b < 2*π := by
        intro a ha b hb
        have := dist_triangle4 a c c' b
        rw [dist_comm c' b] at this
        linarith [Metric.mem_ball.1 ha, Metric.mem_ball.1 hb, Real.pi_pos]
      rcases hv with hv | hv <;> rcases hv' with hv' | hv'
      · linarith [dist_triangle_right v v' c, Metric.mem_ball.1 hv, Metric.mem_ball.1 hv', Real.pi_pos]
      · exact hcross _ hv _ hv'
      · rw [dist_comm]; exact hcross _ hv' _ hv
      · linarith [dist_triangle_right v v' c', Metric.mem_ball.1 hv, Metric.mem_ball.1 hv', Real.pi_pos]
    have h4 := (Complex.abs_im_le_norm (x - y)).trans_lt (show ‖x - y‖ < fullTurn by
      rw [← dist_eq_norm]; exact key x hx y hy)
    rwa [Complex.sub_im] at h4
  have main := IGBlueprint.Lib.N79_1Angle.H28.ae_noBranch_annulus (q := p.q) (a := c) (z := z) (d := δ) (e := η) (ε := ε)
    (a' := c') (z' := z') (d' := δ') (e' := η') (ε' := ε') hp.1 h28 h275 (pathAngle p s*chi p.q) (N := I.window)
    (m := I.physicalMean p) (φ := localCoord (I.logPoint ∘ value))
    (β := fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
    hI.admissible hI.mean hzV r1 r2 hzV' r1' r2' (hI.diff.mono hs) (hI.diff.mono hs')
    (hii _ _ hs h3) (hii _ _ hs' h3') hunion (hI.maps.mono_left hs) (hI.maps.mono_left hs')
    (fun x hx => hI.angle x (hs hx)) (fun x hx => hI.angle x (hs' hx))
    (hspec c z δ η ε hzV r1 r2) (hspec c' z' δ' η' ε' hzV' r1' r2')
  filter_upwards [main] with h hh _ _ u v u' v' hu huv hv hu' huv' hv' hS hS'
  exact hh u v u' v' hu huv hv hu' huv' hv' hS hS'

/-! ### The facts on a marked cut -/

theorem rayFacts_marked (p : PairParameters) (J : AnnularCut) (hJ : J.marked) : J.RayFacts p := by
  have hmean := IGBlueprint.QLines.physicalMean_harmonic p hJ
  obtain ⟨-, -, him, -, -, hturn, -⟩ := IGBlueprint.QLines.cut_lift hJ
  exact IGBlueprint.AnnularCut.rayFacts_of_marked p J hJ hmean (J.angle_of_harmonic p him hturn)

theorem edgeFacts_marked (p : PairParameters) (J : AnnularCut) (hJ : J.marked) : J.EdgeFacts p := by
  have hcl := IGBlueprint.QLines.cut_lift hJ
  have hshift : ∀ w ∈ J.openStrip, J.diskLift (deck 1 w) = deck 1 (J.diskLift w) := by
    intro w hw
    have h := hcl.2.1 w hw
    simpa [deck, fullTurn] using h
  have hturnper : ∀ w ∈ J.openStrip, J.diskTurn (deck 1 w) = J.diskTurn w := by
    intro w hw
    have h := hcl.2.2.2.2.2.2 w hw
    simpa [deck, fullTurn] using h
  have hread := J.read_of_lift p hJ (IGBlueprint.AnnularCut.exists_harmonicCylinder p hJ) hshift hturnper
  exact IGBlueprint.AnnularCut.edgeFacts_of_marked p J hJ (rayFacts_marked p J hJ) hread
    (IGBlueprint.AnnularCut.regularMean_bounded p hJ) (IGBlueprint.AnnularCut.regularMean_bank p hJ)

/-! ### The two named parts -/

/-- **(P4)** `EdgesNest`. -/
theorem edgesNest_of (p : PairParameters) (hp : p.good) : EdgesNest p := by
  intro J hJ _
  filter_upwards [IGBlueprint.AnnularCut.lines_ae_of_facts p J hp (edgeFacts_marked p J hJ) true] with h hh
  exact ⟨fun i hi => hh.1 i hi, fun i j hi hj => hh.2.1 i j hi hj⟩

/-- **(P3)** `RaysNoBranch`, from the plane graph of the flow lines (node 28.3). -/
theorem raysNoBranch_of (p : PairParameters) (hp : p.good)
    (h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F)
    (h275 : type_of% @IGBlueprint.n27_5) :
    RaysNoBranch p := by
  intro I hI s _ K _
  refine Eventually.of_forall fun J hJ _ hlaw _ => ?_
  -- the starts: rational points and the points of `J` which lie over a rational point of `I`
  set R : Set ℂ := range (fun x : ℚ × ℚ => (x.1 : ℂ) + (x.2 : ℂ)*Complex.I) with hR
  set Z : Set ℂ := R ∪ ⋃ r ∈ R, {w : ℂ | w ∈ J.openStrip ∧ J.logPoint w = I.logPoint r} with hZ
  have hRc : R.Countable := countable_range _
  have hZc : Z.Countable :=
    hRc.union (hRc.biUnion fun r _ => logPoint_fibre_countable hJ (I.logPoint r))
  have base := rays_ae_in p J true hp (rayFacts_marked p J hJ) h28 h275 Z hZc
  rw [← hlaw.2] at base
  filter_upwards [ae_of_ae_map hlaw.1 base] with h hh A T _ _ Φ hΦ _ _ i j hi hj
  have mono : ∀ i, DiscOk J (Starts Φ) i → DiscOk J Z i := by
    rintro ⟨c,z,δ,η,ε⟩ ⟨hc, hz, h1, h2, h3, hzV, hU⟩
    refine ⟨hc, ?_, h1, h2, h3, hzV, hU⟩
    rcases hz with ⟨a, b, hab⟩ | ⟨a, b, hab⟩
    · exact Or.inl ⟨(a, b), hab.symm⟩
    · have hzS : z ∈ J.openStrip := by
        rw [IGBlueprint.Lib.N79_1.points_disc] at hzV
        have e1 : (δ : ℝ) < ε := by exact_mod_cast h1.trans h2
        have hzε : z ∈ points (win (Metric.ball c ε)) := by
          rw [IGBlueprint.Lib.N79_1.points_disc]
          exact Metric.ball_subset_ball e1.le hzV
        obtain ⟨y, hy, e⟩ := hU ⟨z, hzε, rfl⟩
        have : y = z := OnePoint.coe_injective e
        exact this ▸ hy
      refine Or.inr (mem_biUnion (x := Φ z) ⟨(a, b), hab.symm⟩ ⟨hzS, ?_⟩)
      exact (hΦ.2.1 z hzS).2.symm
  exact hh i j (mono i hi) (mono j hj)

end IGBlueprint.Root79Line2


/-! ## `TailRayed` from three named parts -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- the points which become rational after a shift by `k` full turns -/
def ratShift (k : ℤ) : Set ℂ := {z | ratPoint (z - (k : ℂ) * (2 * (π : ℂ) * Complex.I))}

/-- (Q1) The disc rays of `I` run finely along line 2 of `I`: inside every open set around an interior point of the
line there is a ray of a rational disc which follows the line there, from a start which is rational after any given
shift by full turns. -/
def FineRays (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ k : ℤ, ∀ G, I.graphAt p h true G → ∀ t ∈ Ioo (0 : ℝ) 1,
    G.run t ∈ I.strip → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ I.openStrip → value (G.run t) ∈ Ω →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), DiscOk I (ratShift k) (c,z,δ,η,ε) ∧ Metric.ball c ε ⊆ Ω ∧
        0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ (G.part a b).subarc (lineOf p I h true (.inl (c,z,δ,η,ε)))

/-- (Q2) A disc ray of `I` from a rational point shifted by full turns, in a disc whose image lies in the image of a
disc of the grown cut `J`, is physically the beginning of the ray of `J` from the same physical point. No reading map
enters. -/
def RayCarried (p : PairParameters) : Prop :=
  AtGrown p fun I J h _ => ∀ c z δ η ε, DiscOk I (⋃ k : ℤ, ratShift k) (c,z,δ,η,ε) →
    ∀ c' z' δ' η' ε', DiscOk J univ (c',z',δ',η',ε') → J.logPoint z' = I.logPoint z →
      I.logPoint '' Metric.ball c ε ⊆ J.logPoint '' Metric.ball c' δ' →
      (lineOf p I h true (.inl (c,z,δ,η,ε))).trace ⊆ pt '' Metric.ball c ε ∧
      (lineOf p J (restrictField J.window h) true (.inl (c',z',δ',η',ε'))).trace ⊆ pt '' Metric.ball c' ε' ∧
      (phys I (lineOf p I h true (.inl (c,z,δ,η,ε)))).Prefix
        (phys J (lineOf p J (restrictField J.window h) true (.inl (c',z',δ',η',ε'))))


end IGBlueprint.Root79Line2
