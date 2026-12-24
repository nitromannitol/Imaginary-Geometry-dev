import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.N79_GrownArms
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.RingGrowthAll
import IGBlueprint.Lib.GrownRing
import IGBlueprint.Lib.GrownLift
import IGBlueprint.Lib.GrownDriver
import IGBlueprint.Lib.GrownTip
import IGBlueprint.Lib.GrownRigid
import IGBlueprint.Lib.N8_2ArcCharts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.S77OrderedData

/-!
# The mark of the grown cut, 1: the growth data and the closed ring (`QGrown`, first half)
Taken over from the other group (`OP81_2_GrownMark`, 81.2), texts and names unchanged.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.QGrown
open IGBlueprint

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

def stubAfter (I : AnnularCut) (B : Curve) : Curve := I.stub.join (B.map (I.logPoint ∘ value))

/-- radius of the inner circle -/
def q (I : AnnularCut) : ℝ := Real.exp (-I.modulus)

/-- the line in the ring of `I` -/
def lineProj (I : AnnularCut) (A : Curve) (t : ℝ) : ℂ := Complex.exp (value (A.run t) - (I.modulus : ℂ))

/-- the grown hull in the unit disc -/
def hullAt (I : AnnularCut) (A : Curve) (t : ℝ) : Set ℂ :=
  Lib.RingGrowth.fill (ball 0 1) (closedBall 0 (q I) ∪ lineProj I A '' Icc 0 t)

def cAnn (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
def cStrip (s : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 s}

/-- the ring map of `disc \ K`, up to the closed ring, fixed by `g 1 = 1` -/
structure ClosedRing (K : Set ℂ) (s : ℝ) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g (cAnn (Real.exp (-s)))
  diff : DifferentiableOn ℂ g (Ann (Real.exp (-s)) 1)
  bij : BijOn g (Ann (Real.exp (-s)) 1) (ball 0 1 \ K)
  edge : BijOn g (sphere 0 1) (sphere 0 1)
  one : g 1 = 1

/-- the reading of the new closed strip in the old one -/
structure Lifted (I : AnnularCut) (g : ℂ → ℂ) (s : ℝ) (Φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φ (cStrip s)
  eq : ∀ w ∈ cStrip s, Complex.exp (Φ w - I.modulus) = g (Complex.exp (w - s))
  strip : ∀ w : ℂ, w.re ∈ Ioo 0 s → Φ w ∈ I.openStrip
  out : Φ s = I.modulus
  edge : ∀ y ∈ Ioo 0 fullTurn, ∃ y' ∈ Ioo 0 fullTurn, Φ (s + y * Complex.I) = I.modulus + y' * Complex.I
  turn : ∀ w ∈ cStrip s, Φ (w + fullTurn * Complex.I) = Φ w + fullTurn * Complex.I

/-- the two arm conditions of `grownAlong`, for the driver `d` and the force mark `F` -/
def Arms (I : AnnularCut) (B : Curve) (Φ : ℂ → ℂ) (d F : ℝ) : Prop :=
  (∀ y ∈ Icc d F, ∃ z, pt z ∈ (I.pieces B true).1.trace ∧ Φ (y * Complex.I) = z) ∧
    ∀ y ∈ Icc F (d + fullTurn), ∃ z, pt z ∈ (I.pieces B true).2.trace ∧ Φ (y * Complex.I) = z

lemma continuous_run (c : Curve) : Continuous c.run := by
  have h : c.run = fun t => c.rep (projIcc (0:ℝ) 1 zero_le_one t) := by
    funext t
    unfold Curve.run
    by_cases ht : t ∈ unitInterval
    · rw [dif_pos ht, projIcc_of_mem zero_le_one ht]
    · rw [dif_neg ht]
      by_cases h0 : t < 0
      · rw [if_pos h0, projIcc_of_le_left zero_le_one h0.le]; rfl
      · have h1 : 1 ≤ t := by
          by_contra h1
          exact ht ⟨not_lt.1 h0, (not_le.1 h1).le⟩
        rw [if_neg h0, projIcc_of_right_le zero_le_one h1]; rfl
  rw [h]
  exact c.rep.continuous.comp continuous_projIcc

/-! ### The open pieces -/

lemma hull_at (I : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) : Hull (hullAt I A T) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  have hK0c : IsConnected (closedBall (0 : ℂ) (q I)) :=
    (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : (closedBall (0 : ℂ) (q I)).Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, -, -, -⟩ := goalFill (closedBall 0 (q I)) (lineProj I A) (fun t => hullAt I A t)
    (isCompact_closedBall _ _) hK0c hK0n (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le)
    (hcont.mono Ico_subset_Icc_self) (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  exact (hHull T ⟨hT.1.le, hT.2⟩).1

/-- PIECE ring. The ring map of the disc minus the grown hull extends to the closed ring, outer circle one to one, and a
rotation makes it send `1` to `1`. (`goalBoundary_full` on the two complementary discs; local connectivity of the hull.) -/
theorem piece_ring (I : AnnularCut) (A : Curve) (T s : ℝ) (f : ℂ → ℂ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hf : RingMap (hullAt I A T) s f) : ∃ g, ClosedRing (hullAt I A T) s g := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  have hK0c : IsConnected (closedBall (0 : ℂ) (q I)) :=
    (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : (closedBall (0 : ℂ) (q I)).Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, -, -, -⟩ := goalFill (closedBall 0 (q I)) (lineProj I A) (fun t => hullAt I A t)
    (isCompact_closedBall _ _) hK0c hK0n (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le)
    (hcont.mono Ico_subset_Icc_self) (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2.le
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := Lib.GrownRing.exists_closed (q I) T s (lineProj I A) f hq0 hq1 hT.1.le
    (hcont.mono hsub) (fun t ht => hball t (hsub ht)) h0 (hHull T ⟨hT.1.le, hT.2⟩).1 hf
  exact ⟨g, ⟨h1, h2, h3, h4, h5⟩⟩

/-- PIECE lift. The closed ring map lifts to the strips. -/
theorem piece_lift (I : AnnularCut) (K : Set ℂ) (s : ℝ) (g : ℂ → ℂ) (hm : 0 < I.modulus) (hs : 0 < s)
    (hK : closedBall 0 (q I) ⊆ K) (hg : ClosedRing K s g) : ∃ Φ, Lifted I g s Φ := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := Lib.GrownLift.exists_lift I.modulus s K g hs hK hg.cont hg.diff hg.bij
    hg.edge hg.one
  exact ⟨Φ, ⟨h1, h2, h3, h4, h5, h6⟩⟩

section S2Facts

/-! Lifted as they stand from the author green root (GrowthEdgeRootCheck.lean 855762f88931). A module cannot hold them
before the data of block Q is in the tree. -/

open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- The trace of the stub of a marked cut. -/
theorem stub_facts (I : AnnularCut) (hI : I.marked) : ∃ S : Set ℂ, I.stub.trace = pt '' S ∧ (0 : ℂ) ∈ S := by
  obtain ⟨e, hg, he⟩ := hI.2.2.2.2.2.2.2.1
  have hgeo := hg I.time
  refine ⟨e.trace I.time, ?_, mem_insert _ _⟩
  rw [he.1, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_notin_outer (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  apply h1
  left
  have hf := hI.1.1
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩

/-- The disk chart of the outer region in coordinates. -/
theorem chart_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) ∧ InjOn (localCoord I.outer.diskChart) (ball 0 1) ∧
      localCoord I.outer.diskChart 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z)) ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region ∧
      (∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (localCoord I.outer.diskChart '' s)) := by
  have hg := hI.1
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  have h0 : I.outer.diskChart (pt 0) = pt 0 := hg.2.2.1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ hu.2.2.1.mapsTo (hd z hz))
  have hv : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hm z hz)
    show _ = pt (value (I.outer.diskChart (pt z)))
    rw [← hw]
    rfl
  have hdiff : DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) := fun z hz =>
    (hu.2.2.2.2 z (hd z hz) (hm z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord I.outer.diskChart) (ball 0 1) := by
    intro a ha b hb e
    have h1 : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by rw [hv a ha, hv b hb, e]
    exact OnePoint.coe_injective (hu.2.2.1.injOn (hd a ha) (hd b hb) h1)
  have himg : pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region := by
    rw [image_image, ← hu.2.2.1.image_eq]
    show _ = I.outer.diskChart '' (pt '' ball 0 1)
    rw [image_image]
    exact image_congr fun z hz => (hv z hz).symm
  refine ⟨hdiff, hinj, ?_, hv, himg, ?_⟩
  · show value (I.outer.diskChart (pt 0)) = 0
    rw [h0]
    rfl
  · intro s hs hso
    have han : AnalyticOnNhd ℂ (localCoord I.outer.diskChart) (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      exact absurd (hinj a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
    · exact h s hs hso

/-- The hole of a marked cut. -/
theorem hole_facts (I : AnnularCut) (hI : I.marked) :
    IsCompact (pt ⁻¹' I.fill) ∧ pt ⁻¹' I.fill ⊆ localCoord I.outer.diskChart '' ball 0 1 ∧ (pt ⁻¹' I.fill).Nonempty ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) = I.region := by
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  have hfill := hI.2.1
  have hfc := hI.2.2.1
  have hpole : pole ∉ I.fill := fun h => pole_notin_outer I hI (hfill h)
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  refine ⟨?_, ?_, ⟨0, hsub (hS ▸ mem_image_of_mem _ h0S)⟩, ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun p hp => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole ((show p = pole from h) ▸ hp)
  · intro z hz
    have := hfill hz
    rw [← himg] at this
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  · show _ = I.outer.region \ I.fill
    rw [← himg]
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_image_of_mem _ h1, h2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, h2⟩, rfl⟩

/-- A point of the fill in the closure of the region lies on the stub. -/
theorem fill_closure (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : pt x ∈ I.fill)
    (hc : x ∈ closure (pt ⁻¹' I.region)) : pt x ∈ I.stub.trace := by
  by_contra h
  have hcl : IsClosed (pt ⁻¹' I.stub.trace) := ((IGBlueprint.Lib.N27_3Fin.isCompact_trace I.stub).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x h
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hyb : y ∈ ball x ε := by rwa [mem_ball, dist_comm]
  have hy2 : pt y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h'
    exact hy.2 h'
  have hsub : pt '' ball x ε ⊆ I.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb hw
  have h1 : pt '' ball x ε ⊆ connectedComponentIn I.stub.traceᶜ (pt y) :=
    (((convex_ball x ε).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyb) hsub
  rw [← connectedComponentIn_eq hy2] at h1
  exact hx (h1 (mem_image_of_mem _ (mem_ball_self hε)))

/-- The map of the strip coordinate of a marked cut. -/
structure StripFacts (I : AnnularCut) : Prop where
  cont : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus}
  mem : ∀ w ∈ strip I.modulus, I.logPoint w ∈ I.region
  edge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace
  fin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole
  diff : DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus)
  inj : ∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus,
    (value (I.logPoint w) = value (I.logPoint w') ↔ ∃ n : ℤ, w' = w + n * τ)
  per : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w
  surj : ∀ p ∈ I.region, ∃ w ∈ strip I.modulus, I.logPoint w = p

theorem strip_facts (I : AnnularCut) (hI : I.marked) : StripFacts I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  set m := I.modulus with hmdef
  set g : ℂ → Sph := fun z => I.map (pt z) with hgdef
  have hring : AnnularCut.ring m = IGBlueprint.Lib.N79_1RingEdge.ring m := rfl
  have hrm : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hreg : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo (hrm z hz)
  have hnp : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hreg z hz).1)
  have hgc : ContinuousOn g (closure (IGBlueprint.Lib.N79_1RingEdge.ring m)) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgi : InjOn g (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro a ha b hb e
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) e)
  have hgim : g '' IGBlueprint.Lib.N79_1RingEdge.ring m
      = pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, hring, image_image]
  set G : ℂ → ℂ := fun z => value (g z) with hGdef
  have hgG : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hro : IsOpen (IGBlueprint.Lib.N79_1RingEdge.ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hGd : DifferentiableOn ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hrne : ∃ a ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, ∃ b ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, a ≠ b := by
    set r : ℝ := Real.exp (-(m / 2)) with hr
    have h1 : Real.exp (-m) < r := Real.exp_lt_exp.2 (by linarith)
    have h2 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h0 : 0 < r := Real.exp_pos _
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
      ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
    have := congrArg re e
    simp at this
    linarith
  have hgo : ∀ s ⊆ IGBlueprint.Lib.N79_1RingEdge.ring m, IsOpen s → IsOpen (g '' s) := by
    intro s hs hso
    have e : g '' s = pt '' (G '' s) := by
      rw [image_image]; exact image_congr fun z hz => hgG z (hs hz)
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have han : AnalyticOnNhd ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := hGd.analyticOnNhd hro
    rcases han.is_constant_or_isOpen (isPreconnected_annulus (Real.exp_pos _).le) with ⟨c, hc⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hrne
      exact absurd (hgi ha hb (by rw [hgG a ha, hgG b hb, hc a ha, hc b hb])) hab
    · exact h s hs hso
  -- the outer edge
  have hcl : ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ closure (strip m) := by
    intro w hw
    have e : strip m = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hw
  have hexp : ∀ w ∈ strip m, exp (w - m) ∈ IGBlueprint.Lib.N79_1RingEdge.ring m := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hexpc : ∀ w : ℂ, w.re ∈ Icc 0 m → exp (w - m) ∈ closure (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro w hw
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) (hcl w hw))
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) h1
  have hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, r < ‖z‖ ∧
      g z ∈ pt '' (localCoord I.outer.diskChart '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ρ hρ r hr
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hcl _ (by simp [hm.le])
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), ρ < ‖I.diskLog w‖ :=
      (hfit.1.norm).eventually (lt_mem_nhds (by rwa [norm_one]))
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), r < ‖exp (w - m)‖ := by
      have hc : Continuous fun w : ℂ => ‖exp (w - m)‖ :=
        (continuous_exp.comp (continuous_id.sub continuous_const)).norm
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using hr
    obtain ⟨w, ⟨a, b⟩, hw⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hz := hexp w hw
    refine ⟨_, hz, b, ?_⟩
    have hp : g (exp (w - m)) ∈ I.outer.region := (hreg _ hz).1
    rw [← hDimg] at hp
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hp
    have hch : I.outer.diskChart (pt ζ) = g (exp (w - m)) := (hDv ζ hζ).trans e
    have hinv : InverseOn I.outer.diskChart disc (g (exp (w - m))) = pt ζ := by
      have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = g (exp (w - m)) := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
      have h3 := Classical.epsilon_spec hex
      exact (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    have hlog : I.diskLog w = ζ := by
      have e1 : pt (value (I.logPoint w)) = g (exp (w - m)) := (hgG _ hz).symm
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = ζ
      rw [e1, hinv]
      rfl
    rw [hlog] at a
    exact ⟨_, ⟨ζ, ⟨a, by simpa using hζ⟩, rfl⟩, e⟩
  have hinner : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → g z ∈ I.stub.trace := by
    intro z hz
    obtain ⟨x, hx, e, hc⟩ := inner_to_hole hm (g := g) (D := localCoord I.outer.diskChart) (K := pt ⁻¹' I.fill)
      hDd.continuousOn hDi hDo hKc hKs hKn hgc hgi hgim hgo hout hz
    rw [e]
    refine fill_closure I hI hx (closure_mono ?_ hc)
    intro y hy
    show pt y ∈ I.region
    rw [← hKimg]
    exact mem_image_of_mem _ hy
  have hlp : ∀ w, I.logPoint w = g (exp (w - m)) := fun w => rfl
  have hedge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace := by
    intro w hw
    rw [hlp]
    refine hinner _ ?_
    rw [norm_exp]
    simp [hw]
  have hfin : ∀ w : ℂ, w.re ∈ Ico 0 m → I.logPoint w ≠ pole := by
    intro w hw h
    rcases hw.1.lt_or_eq with h0 | h0
    · exact hnp _ (hexp w ⟨h0, hw.2⟩) h
    · obtain ⟨S, hS, -⟩ := stub_facts I hI
      have := hedge w h0.symm
      rw [h, hS] at this
      obtain ⟨z, -, e⟩ := this
      exact OnePoint.coe_ne_infty z e
  have htau : ∀ n : ℤ, exp ((n : ℂ) * τ) = 1 := fun n => by
    rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]; exact exp_int_mul_two_pi_mul_I n
  have hper : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w := by
    intro w n
    rw [hlp, hlp, show w + n * τ - m = (w - m) + n * τ by ring, exp_add, htau, mul_one]
  refine ⟨?_, fun w hw => hreg _ (hexp w hw), hedge, hfin, ?_, ?_, hper, ?_⟩
  · have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    exact hgc.comp hc.continuousOn hexpc
  · have hc : Differentiable ℂ fun w : ℂ => exp (w - m) := (differentiable_id.sub_const _).cexp
    exact hGd.comp hc.differentiableOn hexp
  · intro w hw w' hw'
    constructor
    · intro e
      have h1 : g (exp (w - m)) = g (exp (w' - m)) := by
        rw [hgG _ (hexp w hw), hgG _ (hexp w' hw')]
        exact congrArg pt e
      have h2 := hgi (hexp w hw) (hexp w' hw') h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
      refine ⟨n, ?_⟩
      rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]
      linear_combination hn
    · rintro ⟨n, rfl⟩
      rw [hper]
  · intro p hp
    have : p ∈ g '' IGBlueprint.Lib.N79_1RingEdge.ring m := by
      rw [hgim, hKimg]; exact hp
    obtain ⟨z, hz, rfl⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨log z + m, ⟨?_, ?_⟩, ?_⟩
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rw [Real.log_exp] at this
      linarith
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_neg ((Real.exp_pos _).trans hz.1) hz.2
      linarith
    · rw [hlp, add_sub_cancel_right, exp_log hz0]

theorem trace_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace c) subset_rfl hg, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  refine Eq.trans ?_ (congrArg (g '' ·) (IGBlueprint.Lib.N15_3G1Cut.trace_eq_range c).symm)
  exact range_comp g c.rep

theorem finish_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).finish = g c.finish := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace c) subset_rfl hg, IGBlueprint.Lib.N4_3Rep.finish_ofRaw,
    IGBlueprint.Lib.N17_2Chart.comp_apply]
  exact congrArg g (IGBlueprint.Lib.N17_2Chart.run_coe c 1).symm

theorem contOn_atInf {f : ℂ → ℂ} (hf : Continuous f) {S : Set Sph} (hS : ∀ p ∈ S, ∃ z, p = pt z) :
    ContinuousOn (atInfinity f) S := by
  intro p hp
  obtain ⟨z, rfl⟩ := hS p hp
  have : ContinuousAt (atInfinity f) (pt z) :=
    OnePoint.continuousAt_coe.2 (by exact (OnePoint.continuous_coe.comp hf).continuousAt)
  exact this.continuousWithinAt

/-- The segment of the inner edge of a marked cut, as a curve. -/
theorem edge_line (a b : ℝ) :
    (((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace
        ⊆ pt '' ((fun s : ℝ => (s : ℂ) * Complex.I) '' uIcc a b)) ∧
      ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).finish = pt (b * Complex.I) := by
  have hS : ∀ p ∈ (linePiece a b).trace, ∃ z, p = pt z := by
    intro p hp
    rw [IGBlueprint.Lib.N7_4.linePiece_trace] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  have hc := contOn_atInf (f := fun z => z * Complex.I) (continuous_id.mul continuous_const) hS
  refine ⟨?_, ?_⟩
  · rw [trace_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_trace]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨_, ⟨a + t * (b - a), ?_, rfl⟩, rfl⟩
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  · rw [finish_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_finish]
    rfl

/-- A representative of the stub joined with a line, and the parameters of the line in it. -/
theorem joined_moves (I : AnnularCut) (B : Curve) (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) :
    ∃ j : RawCurve, Curve.ofRaw j = (I.stub.join (B.map (I.logPoint ∘ value))) ∧ ∀ u : unitInterval, ∃ σ : unitInterval,
      j σ = I.logPoint (value (B.run u)) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (value (B.run t))) '' Icc (0 : ℝ) u := by
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  set g : Sph → Sph := I.logPoint ∘ value with hg
  set b : Curve := B.map g with hb
  have hab : I.stub.finish = b.start := hjoin
  set q := IGBlueprint.Lib.N17_2Chart.comp g B.rep hfc
    (fun u => IGBlueprint.Lib.N17_2Chart.rep_mem_trace B u) with hq
  have hbq : b = Curve.ofRaw q := IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hfc
  have hmc : matchCost q b.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hbq.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep b).symm)
  set j := IGBlueprint.Lib.WindSwap.pj hab with hj
  have hgα : ∀ u : unitInterval, q u = I.logPoint (α u) := by
    intro u
    show I.logPoint (value (B.rep u)) = I.logPoint (value (B.run u))
    rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  have hqr : ∀ u : unitInterval, q '' Iic u = (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨v.2.1, hv⟩, (hgα v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1, ht.2.trans u.2.2⟩, ht.2, hgα _⟩
  have hmove : ∀ u : unitInterval, ∃ σ : unitInterval, j σ = I.logPoint (α u) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    obtain ⟨s, e1, e2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc u
    have hb1 : ∀ w : unitInterval, b.run w = b.rep w := fun w => IGBlueprint.Lib.N17_2Chart.run_coe b w
    have s0 := s.2.1
    have s1 := s.2.2
    let σ : unitInterval := ⟨(1 + (s : ℝ)) / 2, by linarith, by linarith⟩
    have hup : ∀ w : unitInterval, ∀ v : unitInterval, (v : ℝ) = (1 + (w : ℝ)) / 2 → j v = b.rep w := by
      intro w v hv
      show IGBlueprint.Lib.WindSwap.gj I.stub b v = _
      unfold IGBlueprint.Lib.WindSwap.gj
      rcases w.2.1.lt_or_eq with h0 | h0
      · rw [if_neg (by rw [hv]; linarith), show 2 * (v : ℝ) - 1 = w by rw [hv]; ring, hb1]
      · rw [if_pos (by rw [hv, ← h0]; norm_num), show 2 * (v : ℝ) = 1 by rw [hv, ← h0]; norm_num]
        have h5 : I.stub.run 1 = b.run 0 := hab
        have h6 : b.run 0 = b.rep w := by
          have : w = 0 := Subtype.ext h0.symm
          rw [this]
          exact hb1 0
        exact h5.trans h6
    refine ⟨σ, ?_, ?_⟩
    · rw [hup s σ rfl, ← e1, hgα]
    · rw [← hqr, e2]
      apply Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : (v : ℝ) ≤ (1 + (s : ℝ)) / 2 := hv
        by_cases h2 : (v : ℝ) ≤ 1 / 2
        · refine Or.inl ⟨2 * v, ⟨by linarith [v.2.1], by linarith⟩, ?_⟩
          show _ = IGBlueprint.Lib.WindSwap.gj I.stub b v
          unfold IGBlueprint.Lib.WindSwap.gj
          rw [if_pos h2]
        · push Not at h2
          have hw : 2 * (v : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [v.2.2]⟩
          refine Or.inr ⟨⟨_, hw⟩, ?_, (hup ⟨_, hw⟩ v (by push_cast; ring)).symm⟩
          show 2 * (v : ℝ) - 1 ≤ s
          linarith
      · rintro p (⟨t, ht, rfl⟩ | ⟨w, hw, rfl⟩)
        · refine ⟨⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
          · show t / 2 ≤ (1 + (s : ℝ)) / 2
            linarith [ht.2]
          · show IGBlueprint.Lib.WindSwap.gj I.stub b (t / 2) = _
            unfold IGBlueprint.Lib.WindSwap.gj
            rw [if_pos (by linarith [ht.2]), show 2 * (t / 2) = t by ring]
        · have hw' : (w : ℝ) ≤ s := hw
          have w0 := w.2.1
          have w1 := w.2.2
          refine ⟨⟨(1 + (w : ℝ)) / 2, by linarith, by linarith⟩, ?_, hup w _ rfl⟩
          show (1 + (w : ℝ)) / 2 ≤ (1 + (s : ℝ)) / 2
          linarith
  refine ⟨j, ?_, hmove⟩
  exact (IGBlueprint.Lib.WindSwap.join_eq hab).symm

end S2Facts

/-- PIECE edge (the author `strip_facts.edge`): the inner circle of the ring goes into the stub. -/
theorem piece_edge (I : AnnularCut) (hI : I.marked) : ∀ z : ℂ, ‖z‖ = q I → I.map (pt z) ∈ I.stub.trace := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero, q] at hz
    exact (Real.exp_pos _).ne hz
  have h := (strip_facts I hI).edge (Complex.log z + (I.modulus : ℂ)) (by
    rw [Complex.add_re, Complex.log_re, hz, q, Real.log_exp, Complex.ofReal_re, neg_add_cancel])
  have e : I.logPoint (Complex.log z + (I.modulus : ℂ)) = I.map (pt z) := by
    show I.map (pt (Complex.exp (Complex.log z + (I.modulus : ℂ) - (I.modulus : ℂ)))) = _
    rw [add_sub_cancel_right, Complex.exp_log hz0]
  rwa [e] at h

/-- PIECE joined (the author `joined_moves`). -/
theorem piece_joined (I : AnnularCut) (B : Curve) (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) :
    ∃ j : RawCurve, Curve.ofRaw j = stubAfter I B ∧ ∀ u : unitInterval, ∃ σ : unitInterval,
      j σ = I.logPoint (value (B.run u)) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (value (B.run t))) '' Icc (0 : ℝ) u :=
  joined_moves I B hfc hjoin

/-- PIECE trace of an image (the author `trace_map'`). -/
theorem piece_trace_map (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) :
    (c.map g).trace = g '' c.trace :=
  trace_map' c g hg

lemma closure_pt_ann {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : closure (pt '' Ann r 1) = pt '' cAnn r := by
  have hc : IsCompact (cAnn r) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun z hz => mem_closedBall_zero_iff.2 hz.2
  have h1 : cAnn r ⊆ closure (Ann r 1) := Lib.GrownRing.subset_closure_ann hr0 hr1
  refine Subset.antisymm (closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
    (hc.image OnePoint.continuous_coe).isClosed) ?_
  exact (image_mono h1).trans (image_closure_subset_closure_image OnePoint.continuous_coe)

lemma pole_notin_region (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 : pole ∈ I.outer.paths.1.trace :=
    hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.1
  exact connectedComponentIn_subset _ _ h (Or.inl h1)

/-- The map of the old cut on the closed ring. -/
lemma map_facts (I : AnnularCut) (hI : I.marked) :
    ContinuousOn (fun z => I.map (pt z)) (cAnn (q I)) ∧
    MapsTo (fun z => I.map (pt z)) (Ann (q I) 1) I.region ∧
    InjOn (fun z => I.map (pt z)) (Ann (q I) 1) ∧
    DifferentiableOn ℂ (fun z => value (I.map (pt z))) (Ann (q I) 1) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hIcl : closure (pt '' AnnularCut.ring I.modulus) = pt '' cAnn (q I) := closure_pt_ann hq0 hq1
  have hreg : ∀ z ∈ Ann (q I) 1, I.map (pt z) ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ Ann (q I) 1, I.map (pt z) ≠ pole := fun z hz h =>
    pole_notin_region I hI (h ▸ (hreg z hz).1)
  refine ⟨?_, hreg, fun x hx y hy h =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h), fun z hz =>
    (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt⟩
  have h1 := hext.2
  rw [hIcl] at h1
  exact h1.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _)

/-- The inverse of the disc chart of the old observation. -/
lemma chart_inv (I : AnnularCut) (hI : I.marked) : ∀ p ∈ I.outer.region,
    ContinuousAt (fun p => value (InverseOn I.outer.diskChart disc p)) p ∧
      ‖value (InverseOn I.outer.diskChart disc p)‖ < 1 := by
    have hnp := pole_notin_region I hI
    set E : SphereMap := InverseOn I.outer.diskChart disc with hE
    have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
    set C : ℂ → ℂ := fun z => value (I.outer.diskChart (pt z)) with hC
    have hCb := hdisk.1.2.2.1
    have hCm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ∈ I.outer.region := fun z hz =>
      hCb.mapsTo ⟨z, hz, rfl⟩
    have hCfin : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz e =>
      hnp (e ▸ hCm z hz)
    have hCd : DifferentiableOn ℂ C (ball 0 1) := fun z hz =>
      (hdisk.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hCfin z hz)).differentiableWithinAt
    have hCi : InjOn C (ball 0 1) := fun x hx y hy e => by
      refine OnePoint.coe_injective (hCb.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ?_)
      show I.outer.diskChart (pt x) = I.outer.diskChart (pt y)
      rw [← Lib.GrownTip.pt_value (hCfin x hx), ← Lib.GrownTip.pt_value (hCfin y hy)]
      exact congrArg pt e
    have hEE : ∀ z ∈ ball (0 : ℂ) 1, E (I.outer.diskChart (pt z)) = pt z := by
      intro z hz
      have h1 := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ I.outer.diskChart x = I.outer.diskChart (pt z))
        ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
      exact hCb.injOn h1.1 ⟨z, hz, rfl⟩ h1.2
    have hCo : IsOpen (C '' ball 0 1) := by
      rcases (hCd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | ho'
      · have h1 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        have h2 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
        have h3 := hCi h1 h2 ((hc _ h1).trans (hc _ h2).symm)
        have h4 := congrArg Complex.re h3
        norm_num at h4
      · exact ho' _ Subset.rfl isOpen_ball
    have hk := Lib.RingGrowth.differentiableOn_inv isOpen_ball hCd hCi.bijOn_image
    intro p hp
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hCb.surjOn hp
    have hpfin : p ≠ pole := fun h => hnp (h ▸ hp)
    have hpC : value p = C z := by rw [← e]
    have hEp : E p = pt z := by rw [← e]; exact hEE z hz
    refine ⟨?_, by rw [hEp]; exact mem_ball_zero_iff.1 hz⟩
    have h1 : ContinuousAt (fun p => Function.invFunOn C (ball 0 1) (value p)) p := by
      have h2 : ContinuousAt (Function.invFunOn C (ball 0 1)) (value p) := by
        rw [hpC]
        exact (hk.differentiableAt (hCo.mem_nhds (mem_image_of_mem C hz))).continuousAt
      exact h2.comp (Lib.GrownTip.continuousAt_value hpfin)
    refine h1.congr ?_
    have hVo : IsOpen I.outer.region := hdisk.1.2.1.1
    filter_upwards [hVo.mem_nhds hp] with p' hp'
    obtain ⟨_, ⟨z', hz', rfl⟩, e'⟩ := hCb.surjOn hp'
    have hpC' : value p' = C z' := by rw [← e']
    have hEp' : E p' = pt z' := by rw [← e']; exact hEE z' hz'
    rw [hpC', hEp', hCi.leftInvOn_invFunOn hz']
    rfl
/-- The normalisation of the old cut, read along points of its ring that tend to the outer circle. -/
lemma read_outer (I : AnnularCut) (hI : I.marked) {ι : Type} (l : Filter ι) (v : ι → ℂ) (θ a : ℝ)
    (hv : ∀ᶠ i in l, v i ∈ Ann (q I) 1) (hvt : Tendsto v l (𝓝 (cis θ)))
    (hlim : Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + (θ : ℂ) * Complex.I)) (𝓝 (cis a))) :
    Tendsto (fun i => value (InverseOn I.outer.diskChart disc (I.map (pt (v i))))) l (𝓝 (cis a)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set m := I.modulus with hmdef
  have hqdef : q I = Real.exp (-m) := rfl
  have hq0 : 0 < q I := Real.exp_pos _
  set F : ℂ → Sph := fun z => I.map (pt z) with hF
  have hFfin : ∀ z ∈ Ann (q I) 1, F z ≠ pole := fun z hz h =>
    pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hz).1)
  set E : SphereMap := InverseOn I.outer.diskChart disc with hE
  -- the point `w'` of the old strip that reads `g z`
  have hlog : ∀ (θ : ℝ) (v : ℂ), v ∈ Ann (q I) 1 →
      let w' : ℂ := (m : ℂ) + (θ : ℂ) * Complex.I + Complex.log (v * cis (-θ))
      w'.re ∈ Ioo 0 m ∧ I.logPoint w' = F v := by
    intro θ v hv w'
    have hv0 : v ≠ 0 := fun h => by
      have := hv.1; rw [h, norm_zero] at this; linarith
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hn : ‖v * cis (-θ)‖ = ‖v‖ := by rw [norm_mul, Lib.ArcNonconstancy.norm_cis, mul_one]
    have hc0 : v * cis (-θ) ≠ 0 := mul_ne_zero hv0 (Complex.exp_ne_zero _)
    have hre : w'.re = m + Real.log ‖v‖ := by
      show ((m : ℂ) + (θ : ℂ) * Complex.I + Complex.log (v * cis (-θ))).re = _
      rw [Complex.add_re, Complex.add_re, Complex.log_re, hn]
      simp
    have hlq : Real.log (q I) = -m := by rw [hqdef, Real.log_exp]
    have h2 := Real.log_lt_log hq0 hv.1
    have h3 := Real.log_neg hvp hv.2
    refine ⟨⟨by rw [hre]; linarith, by rw [hre]; linarith⟩, ?_⟩
    have h4 : Complex.exp (w' - (m : ℂ)) = v := by
      have h5 : w' - (m : ℂ) = (θ : ℂ) * Complex.I + Complex.log (v * cis (-θ)) := by
        show (m : ℂ) + (θ : ℂ) * Complex.I + Complex.log (v * cis (-θ)) - m = _
        ring
      rw [h5, Complex.exp_add, Complex.exp_log hc0]
      show cis θ * (v * cis (-θ)) = v
      have h6 : cis θ * cis (-θ) = 1 := by
        rw [cis, cis, ← Complex.exp_add]
        simp
      linear_combination v * h6
    show I.map (pt (Complex.exp (w' - (m : ℂ)))) = F v
    rw [h4]
  have hval : ∀ p : Sph, p ≠ pole → localCoord E (value p) = value (E p) := fun p hp => by
    show value (E (pt (value p))) = value (E p)
    rw [Lib.GrownTip.pt_value hp]
  set w' : ι → ℂ := fun i => (m : ℂ) + (θ : ℂ) * Complex.I + Complex.log (v i * cis (-θ)) with hw'
  have h1 : Tendsto (fun i => v i * cis (-θ)) l (𝓝 1) := by
    have h2 := hvt.mul_const (cis (-θ))
    have h3 : cis θ * cis (-θ) = 1 := by rw [cis, cis, ← Complex.exp_add]; simp
    rwa [h3] at h2
  have h2 : Tendsto w' l (𝓝 ((m : ℂ) + (θ : ℂ) * Complex.I)) := by
    have h3 := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1
    rw [Complex.log_one] at h3
    simpa [hw', Function.comp_def] using h3.const_add ((m : ℂ) + (θ : ℂ) * Complex.I)
  have h3 : Tendsto w' l (𝓝[I.openStrip] ((m : ℂ) + (θ : ℂ) * Complex.I)) :=
    tendsto_nhdsWithin_iff.2 ⟨h2, hv.mono fun i hi => (hlog θ _ hi).1⟩
  refine (hlim.comp h3).congr' (hv.mono fun i hi => ?_)
  show localCoord E (value (I.logPoint (w' i))) = value (E (F (v i)))
  rw [(hlog θ _ hi).2, hval _ (hFfin _ hi)]

/-- The outer circle of the ring goes out of the old region. -/
lemma outer_out (I : AnnularCut) (hI : I.marked) : ∀ y : ℂ, ‖y‖ = 1 → I.map (pt y) ∉ I.outer.region := by
  intro y hy hin
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hfit := hI.2.2.2.2.2.2.2.2
  set θ : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg y) with hθ
  have hθm : θ ∈ Ico 0 (2 * π) := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg y)
    rwa [zero_add] at this
  have hcisθ : cis θ = y := by
    have h1 := Complex.norm_mul_exp_arg_mul_I y
    rw [hy, Complex.ofReal_one, one_mul] at h1
    have h2 : Complex.arg y = θ + toIcoDiv Real.two_pi_pos 0 (Complex.arg y) * (2 * π) := by
      rw [hθ, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    have h3 : cis θ = Complex.exp (Complex.arg y * Complex.I) := by
      rw [cis, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg y), ?_⟩
      have h4 := congrArg (fun x : ℝ => (x : ℂ)) h2
      push_cast at h4 ⊢
      linear_combination (-Complex.I) * h4
    rw [h3, h1]
  obtain ⟨a, hlim⟩ : ∃ a : ℝ,
      Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + (θ : ℂ) * Complex.I)) (𝓝 (cis a)) := by
    rcases hθm.1.eq_or_lt with h0 | h0
    · refine ⟨0, ?_⟩
      have h1 : cis 0 = 1 := by simp [cis]
      rw [h1, ← h0, Complex.ofReal_zero, zero_mul, add_zero]
      exact hfit.1
    · obtain ⟨a, -, ha⟩ := hfit.2.2 θ ⟨h0, hθm.2⟩
      exact ⟨a, ha⟩
  set v : ℕ → ℂ := fun n => ((Real.exp (-(I.modulus / ((n : ℝ) + 2))) : ℝ) : ℂ) * y with hvdef
  have hvn : ∀ n, ‖v n‖ = Real.exp (-(I.modulus / ((n : ℝ) + 2))) := fun n => by
    simp only [hvdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hy, mul_one]
  have hmn : ∀ n : ℕ, 0 < I.modulus / ((n : ℝ) + 2) ∧ I.modulus / ((n : ℝ) + 2) < I.modulus := fun n =>
    ⟨div_pos hm (by positivity), div_lt_self hm (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)⟩
  have hvA : ∀ n, v n ∈ Ann (q I) 1 := fun n => by
    refine ⟨?_, ?_⟩
    · rw [hvn, q]; exact Real.exp_lt_exp.2 (by linarith [(hmn n).2])
    · rw [hvn, Real.exp_lt_one_iff]; linarith [(hmn n).1]
  have hvt : Tendsto v atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ => I.modulus / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h1 := (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h0.neg
    have h2 : (Complex.ofReal ∘ Real.exp) (-0) = 1 := by simp
    rw [h2] at h1
    have h3 := h1.mul_const y
    rwa [one_mul] at h3
  have h1 := read_outer I hI atTop v θ a (Eventually.of_forall hvA) (by rw [hcisθ]; exact hvt) hlim
  have h2 : Tendsto (fun n => I.map (pt (v n))) atTop (𝓝 (I.map (pt y))) := by
    have h3 := (map_facts I hI).1 y ⟨by rw [hy]; exact hq1.le, hy.le⟩
    refine h3.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hvt, Eventually.of_forall fun n => ?_⟩)
    exact ⟨(hvA n).1.le, (hvA n).2.le⟩
  have h4 := tendsto_nhds_unique ((chart_inv I hI _ hin).1.tendsto.comp h2) h1
  have h5 := (chart_inv I hI _ hin).2
  rw [h4, Lib.ArcNonconstancy.norm_cis] at h5
  exact lt_irrefl _ h5

/-- The line in the strip of `I`: its points are finite, it is continuous and simple, and `logPoint` carries it
continuously. -/
lemma line_carried (I : AnnularCut) (A : Curve) (hI : I.marked) (hA : LineData I A) :
    (∀ u ∈ Icc (0 : ℝ) 1, A.run u = pt (value (A.run u))) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, (value (A.run u)).re ∈ Ico 0 I.modulus) ∧
    ContinuousOn (fun u => value (A.run u)) (Icc 0 1) ∧ InjOn (fun u => value (A.run u)) (Icc 0 1) ∧
    ContinuousOn (I.logPoint ∘ value) A.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, A.run u = pt (α u) := fun u hu => by
    obtain ⟨w, hw, -⟩ := hrun u hu
    simp only [hα, hw]; rfl
  have hαre : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re ∈ Ico 0 I.modulus := fun u hu => by
    obtain ⟨w, hw, h⟩ := hrun u hu
    have : α u = w := by simp only [hα, hw]; rfl
    rw [this]; exact h
  have hαc : ContinuousOn α (Icc 0 1) := by
    intro t ht
    have h1 : ContinuousAt value (A.run t) := by
      rw [hpt t ht]
      exact Lib.GrownTip.continuousAt_value (OnePoint.coe_ne_infty _)
    exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
  have hαi : InjOn α (Icc 0 1) := fun a ha b hb e => by
    refine hA.1 ha hb ?_
    rw [hpt a ha, hpt b hb, e]
  have hFc := (map_facts I hI).1
  -- the line is carried continuously
  have hfc : ContinuousOn (I.logPoint ∘ value) A.trace := by
    have h1 : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
      refine hFc.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn ?_
      intro w hw
      have h : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
        rw [Complex.norm_exp]; simp
      refine ⟨?_, ?_⟩
      · show q I ≤ ‖Complex.exp (w - (I.modulus : ℂ))‖
        rw [h, q]; exact Real.exp_le_exp.2 (by linarith [hw.1])
      · show ‖Complex.exp (w - (I.modulus : ℂ))‖ ≤ 1
        rw [h, Real.exp_le_one_iff]; linarith [hw.2]
    refine h1.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨u, hu, rfl⟩ := hp
      refine (Lib.GrownTip.continuousAt_value ?_).continuousWithinAt
      rw [hpt u hu]; exact OnePoint.coe_ne_infty _
    · obtain ⟨u, hu, rfl⟩ := hp
      exact Ico_subset_Icc_self (hαre u hu)
  exact ⟨hpt, hαre, hαc, hαi, hfc⟩

/-- A cut of a ray's prefix at a parameter is a shorter prefix, later parameters giving later times. -/
lemma ray_cut {e : PlaneRay} (hg : e.generated) (t : ℝ) (hC : (e.prefixTo t).start ≠ (e.prefixTo t).finish)
    {x1 x2 : ℝ} (h1 : x1 ∈ Ioc 0 1) (h2 : x2 ∈ Ioc 0 1) (h12 : x1 < x2) :
    ∃ s1 s2 : ℝ, s1 < s2 ∧ s2 ≤ t ∧ (e.prefixTo t).part 0 x1 = e.prefixTo s1 ∧
      (e.prefixTo t).part 0 x2 = e.prefixTo s2 := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hF : ContinuousOn F unitInterval := Lib.N27_1.PrefixState.continuousOn_prefixFun hg t
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  set p : RawCurve := Lib.N5_2.rawOf F with hpdef
  have hp : ∀ u : unitInterval, p u = F u := fun u => Lib.N1_2.ofFun_spec hF u
  have hFnonpos : ∀ x : ℝ, x ≤ 0 → F x = pt 0 := fun x hx => if_pos hx
  have hF0 : F 0 = pt 0 := hFnonpos 0 le_rfl
  have hFpos : ∀ x : ℝ, 0 < x → F x = pt (e.η (t + Real.log x)) := fun x hx => if_neg (not_le.2 hx)
  have h10 : p 1 ≠ p 0 := by
    rw [hp, hp]
    show F 1 ≠ F 0
    rw [hF0, hFpos 1 one_pos, Real.log_one, add_zero, ← Lib.N27_1.PrefixState.finish_prefixTo hg t,
      ← Lib.N27_1.PrefixState.start_prefixTo hg t]
    exact hC.symm
  have hL : 0 < Curve.clock p 1 := Lib.N5_2.clock_pos_of_ne p h10
  have key : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ U : unitInterval, 0 < (U : ℝ) ∧ (Lib.N4_3Rep.Phi p U : ℝ) = x ∧
      (e.prefixTo t).part 0 x = e.prefixTo (t + Real.log U) := by
    intro x hx
    obtain ⟨U, hU⟩ := Lib.N4_3Rep.Phi_surj p hL ⟨x, hx.1.le, hx.2⟩
    have hUx : (Lib.N4_3Rep.Phi p U : ℝ) = x := congrArg Subtype.val hU
    have hU0 : 0 < (U : ℝ) := by
      rcases U.2.1.lt_or_eq with h | h
      · exact h
      · have h0 : U = 0 := Subtype.ext h.symm
        rw [h0, Lib.N4_3Rep.Phi_zero p hL] at hUx
        exact absurd hUx (ne_of_lt hx.1)
    refine ⟨U, hU0, hUx, ?_⟩
    rw [hc, ← hUx, Lib.N1_1J.part0_Phi hF hL U (hUx ▸ hx.1)]
    show Curve.ofFun (fun y => F (U * y)) =
      Curve.ofFun fun y => if y ≤ 0 then pt 0 else pt (e.η (t + Real.log U + Real.log y))
    congr 1
    funext y
    by_cases hy : y ≤ 0
    · rw [if_pos hy]
      exact hFnonpos _ (mul_nonpos_of_nonneg_of_nonpos hU0.le hy)
    · have hy' : 0 < y := lt_of_not_ge hy
      rw [if_neg hy, hFpos ((U : ℝ) * y) (mul_pos hU0 hy'), Real.log_mul hU0.ne' hy'.ne', add_assoc]
  obtain ⟨U1, h10', h1x, e1⟩ := key x1 h1
  obtain ⟨U2, h20', h2x, e2⟩ := key x2 h2
  have hU : (U1 : ℝ) < U2 := by
    by_contra h
    have h3 : (Lib.N4_3Rep.Phi p U2 : ℝ) ≤ Lib.N4_3Rep.Phi p U1 :=
      Lib.N4_3Rep.Phi_mono p (show U2 ≤ U1 from not_lt.1 h)
    rw [h1x, h2x] at h3
    exact absurd h12 (not_lt.2 h3)
  refine ⟨_, _, by linarith [Real.log_lt_log h10' hU], ?_, e1, e2⟩
  linarith [Real.log_nonpos h20'.le U2.2.2]

/-- The capacity time of a prefix of a ray is read from the curve. -/
lemma ray_time {e : PlaneRay} (hg : e.generated) {s1 s2 : ℝ} (h : e.prefixTo s1 = e.prefixTo s2) : s1 = s2 := by
  have htr : e.trace s1 = e.trace s2 := by
    rw [← Lib.N26_1.prefixTo_finiteTrace_eq (hg s1), ← Lib.N26_1.prefixTo_finiteTrace_eq (hg s2), h]
  exact Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _)
    ((hg s1).2.2.2 s1 le_rfl).2.1.1 (htr ▸ ((hg s2).2.2.2 s2 le_rfl).2.1.1)

end IGBlueprint.QGrown
end
