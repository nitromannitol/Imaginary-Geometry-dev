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
import IGBlueprint.Lib.StrongMarkovPrefix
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
The grown cut exists: the root.  Data: `Joint6.lean` ca3b50b9a799 (the sections above are its data sections, through `S79GaussianData`).
`grown_exists` is proved from the named pieces `piece_*`, which are the only `sorry`s.

The growth is done in the ring coordinates of the old cut: `K t` is the closed disc of radius `exp (-modulus)` together with
`exp (A [0,t] - modulus)`, holes filled.  The modulus of `disc \ K t` is continuous (`goalLeft`, `goalRight`), starts at the
old modulus and is small when the line comes near the unit circle (`goalLength`), so it takes every value in between.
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

/-- PIECE stub. The stub lengthened by the line up to time `T` is a longer prefix of the driving ray, and the whole line
is a still longer prefix of the same ray. -/
theorem piece_stub (I : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A) (hD : Driven I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) : ∃ t' > I.time,
      (∃ e : PlaneRay, e.generated ∧ stubAfter I (A.part 0 T) = e.prefixTo t' ∧
        ∃ t'' > t', stubAfter I A = e.prefixTo t'') ∧
      I.stub.StrictPrefix (stubAfter I (A.part 0 T)) ∧
      (stubAfter I (A.part 0 T)).finish = I.logPoint (value (A.part 0 T).finish) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  obtain ⟨e, hg, hst, t'', ht'', h''⟩ := hD
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  set G : Sph → Sph := I.logPoint ∘ value with hG
  have hFc := (map_facts I hI).1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  set B : ℝ → Curve := fun u => A.part 0 u with hB
  have hBt : ∀ u ∈ Icc (0 : ℝ) 1, (B u).trace = A.run '' Icc 0 u := fun u hu =>
    Lib.N15_1.trace_part A le_rfl hu.1 hu.2
  have hBA : ∀ u ∈ Icc (0 : ℝ) 1, (B u).trace ⊆ A.trace := fun u hu => by
    rw [hBt u hu]; exact image_mono (Icc_subset_Icc_right hu.2)
  have hAc : IsCompact A.trace := Lib.N19_2.isCompact_trace A
  have hjoin : ∀ u ∈ Icc (0 : ℝ) 1, I.stub.finish = ((B u).map G).start := by
    intro u hu
    have hst' : (B u).start = pt (I.driver * Complex.I) := by
      show (A.part 0 u).start = _
      rw [Lib.N31_6.start_part]; exact hAs
    rw [Lib.N7_4.start_map_of_continuousOn hAc (hBA u hu) hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  set M : ℝ → Sph := fun u => I.map (pt (Complex.exp (α u - I.modulus))) with hM
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, (I.stub.join ((B u).map G)).finish = M u := by
    intro u hu
    rw [Lib.N1_1.join_finish _ _ (hjoin u hu),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc]
    show G (A.part 0 u).finish = M u
    rw [Lib.N31_6.finish_part]
    rfl
  -- where the points of the line go
  have hring : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (α u).re → Complex.exp (α u - I.modulus) ∈ Ann (q I) 1 := by
    intro u hu h
    have hn : ‖Complex.exp (α u - I.modulus)‖ = Real.exp ((α u).re - I.modulus) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [hn, q]; exact Real.exp_lt_exp.2 (by linarith)
    · rw [hn, Real.exp_lt_one_iff]; linarith [(hαre u hu).2]
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : I.stub.trace ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hMfin : ∀ u ∈ Icc (0 : ℝ) 1, M u ≠ pole := by
    intro u hu h
    have hnp := pole_notin_region I hI
    rcases (hαre u hu).1.lt_or_eq with h0 | h0
    · exact hnp (h ▸ ((map_facts I hI).2.1 (hring u hu h0)).1)
    · have hn : ‖Complex.exp (α u - I.modulus)‖ = q I := by
        rw [Complex.norm_exp, q]; congr 1; rw [Complex.sub_re, Complex.ofReal_re, ← h0, zero_sub]
      exact hnp (h ▸ hstubreg (piece_edge I hI _ hn))
  have hmoves : ∀ u1 u2 : ℝ, 0 ≤ u1 → u1 < u2 → u2 ≤ 1 → ∀ c : Sph, c ≠ pole → ∃ u ∈ Icc u1 u2, M u ≠ c := by
    intro u1 u2 h1 h12 h2 c hc
    by_contra h
    push Not at h
    have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h1 h2
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := α) hm hFc
      (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) h12 (hαc.mono hsub)
      (hαi.mono hsub) (fun u hu => hαre u (hsub hu)) hc h
  -- the whole line, and the order of the cuts
  have hX1 : I.stub.join ((B 1).map G) = e.prefixTo t'' := by
    have : B 1 = A := Lib.StrongMarkov.part_zero_one' A
    rw [this]; exact h''
  set C : Curve := e.prefixTo t'' with hCdef
  have hCne : C.start ≠ C.finish := by
    have h1 : C.start = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
    have h2 : C.finish = M 1 := by rw [← hX1]; exact hfin 1 (right_mem_Icc.2 zero_le_one)
    have h3 : (0 : ℝ) < (α 1).re := by
      have hfs : A.finish ∈ I.strip := hA.2.2.1
      obtain ⟨w, hw, ew⟩ := hfs
      have : α 1 = w := by
        show value A.finish = w
        rw [← ew]; rfl
      rw [this]; exact hw.1
    have h4 : M 1 ∈ I.region := (map_facts I hI).2.1 (hring 1 (right_mem_Icc.2 zero_le_one) h3)
    have h5 : pt 0 ∈ I.stub.trace := by
      rw [hst]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, Lib.N27_1.PrefixState.start_prefixTo hg _⟩
    rw [h1, h2]
    intro h
    exact h4.2 (h ▸ hstubfill h5)
  have hLcC : 0 < Lib.N1_1.Lc C := Lib.N1_1.Lc_pos_of_ne hCne
  have hmono : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 →
      (I.stub.join ((B u).map G)).Prefix (I.stub.join ((B v).map G)) := by
    intro u v h0 huv h1
    rcases huv.eq_or_lt with rfl | huv'
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Lib.StrongMarkov.part_zero_one' _⟩
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨h0.le, huv.trans h1⟩
    set R : Curve := A.part u v with hR
    have hRA : R.trace ⊆ A.trace := by
      rw [hR, Lib.N15_1.trace_part A h0.le huv h1]; exact image_mono (Icc_subset_Icc h0.le h1)
    have hBR : (B u).finish = R.start := by
      rw [hR]; show (A.part 0 u).finish = _; rw [Lib.N31_6.finish_part, Lib.N31_6.start_part]
    have hsplit : B v = (B u).join R := (Lib.N14_1.join_prefix_tail hA.1 h0 huv' h1).symm
    have hGBR : ((B u).map G).finish = (R.map G).start := by
      rw [Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc, Lib.N7_4.start_map_of_continuousOn hAc hRA hfc, hBR]
    have hsj : I.stub.join ((B v).map G) = (I.stub.join ((B u).map G)).join (R.map G) := by
      rw [hsplit, Lib.N7_4.map_join_eq hAc (hBA u hu) hRA hfc hBR,
        ← Lib.N8_2Arc.join_assoc (hjoin u hu) hGBR]
    rw [hsj]
    exact Lib.N10_9Fin.prefix_join (by rw [Lib.N1_1.join_finish _ _ (hjoin u hu)]; exact hGBR)
  have hcut : ∀ u ∈ Ioc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) := by
    intro u hu
    have h := hmono u 1 hu.1 hu.2 le_rfl
    rw [hX1] at h
    exact h
  have hstubC : I.stub.Prefix C := by
    have h := Lib.N10_9Fin.prefix_join (hjoin 1 (right_mem_Icc.2 zero_le_one))
    rw [hX1] at h
    exact h
  obtain ⟨x0, hx0, ex0⟩ := hstubC
  have hstubne : I.stub.start ≠ I.stub.finish ∨ 0 < x0 := by
    refine Or.inr (hx0.1.lt_of_ne fun h => ?_)
    -- a stub of one point would make the old map constant on its inner circle
    have h1 : I.stub.trace = {pt 0} := by
      have h2 : I.stub.trace = C.run '' Icc 0 0 := by
        rw [← ex0, ← h]; exact Lib.N15_1.trace_part C le_rfl le_rfl zero_le_one
      have h3 : C.run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
      rw [h2, Icc_self, image_singleton, h3]
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => by
      have := piece_edge I hI y hy
      rw [h1] at this
      exact this
    set β : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hβ
    have hβre : ∀ u : ℝ, (β u).re = 0 := fun u => by simp [hβ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := β) (T := 0) (τ := 1) (c := pt 0) hm
      hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hβ] using this)
      (fun u _ => by rw [hβre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hβ]))
  have hx0pos : 0 < x0 := by
    refine hx0.1.lt_of_ne fun h => ?_
    have h1 : I.stub.trace = {pt 0} := by
      have h2 : I.stub.trace = C.run '' Icc 0 0 := by
        rw [← ex0, ← h]; exact Lib.N15_1.trace_part C le_rfl le_rfl zero_le_one
      have h3 : C.run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
      rw [h2, Icc_self, image_singleton, h3]
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => by
      have := piece_edge I hI y hy
      rw [h1] at this
      exact this
    set β : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hβ
    have hβre : ∀ u : ℝ, (β u).re = 0 := fun u => by simp [hβ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := β) (T := 0) (τ := 1) (c := pt 0) hm
      hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hβ] using this)
      (fun u _ => by rw [hβre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hβ]))
  obtain ⟨x1, hx1, ex1⟩ := hcut T ⟨hT.1, hT.2.le⟩
  have hfinC : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) → (C.part 0 x).finish = M u :=
    fun x u hu h => by rw [h]; exact hfin u hu
  -- the stub is a strict part of the lengthened stub
  have h01 : x0 < x1 := by
    have h1 : I.stub.finish ≠ pole := fun h => by
      have h2 : I.stub.finish ∈ I.stub.trace := Lib.N8_2Arc.finish_mem_trace I.stub
      exact pole_notin_region I hI (h ▸ hstubreg h2)
    obtain ⟨u, hu, hne⟩ := hmoves (T / 2) T (by linarith [hT.1]) (by linarith [hT.1]) hT.2.le _ h1
    have hu0 : 0 < u := lt_of_lt_of_le (by linarith [hT.1]) hu.1
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu.2.trans hT.2.le⟩
    obtain ⟨x, hx, ex⟩ := hcut u ⟨hu0, hu1.2⟩
    have hx0x : x0 ≤ x := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx0 hx ?_
      rw [ex0, ex]
      have h := Lib.N10_9Fin.prefix_join (hjoin u hu1)
      exact h
    have hxx1 : x ≤ x1 := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx hx1 ?_
      rw [ex, ex1]
      exact hmono u T hu0 hu.2 hT.2.le
    refine lt_of_lt_of_le (hx0x.lt_of_ne fun h => hne ?_) hxx1
    have h2 : C.part 0 x0 = C.part 0 x := by rw [h]
    rw [← hfinC x u hu1 ex, ← h2, ex0]
  -- and the lengthened stub a strict part of the whole
  have h12 : x1 < 1 := by
    have hT1 : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
    obtain ⟨u, hu, hne⟩ := hmoves T 1 hT.1.le hT.2 le_rfl (M T) (hMfin T hT1)
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le.trans hu.1, hu.2⟩
    obtain ⟨x, hx, ex⟩ := hcut u ⟨lt_of_lt_of_le hT.1 hu.1, hu.2⟩
    have hx1x : x1 ≤ x := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx1 hx ?_
      rw [ex1, ex]
      exact hmono T u hT.1 hu.1 hu.2
    refine lt_of_lt_of_le (hx1x.lt_of_ne fun h => hne ?_) hx.2
    have h2 : C.part 0 x1 = C.part 0 x := by rw [h]
    rw [← hfinC x u hu1 ex, ← h2]
    exact hfinC x1 T hT1 ex1
  have hx1pos : 0 < x1 := hx0pos.trans h01
  obtain ⟨s0, s1, hs01, -, es0, es1⟩ := ray_cut hg t'' hCne ⟨hx0pos, hx0.2⟩ ⟨hx1pos, hx1.2⟩ h01
  obtain ⟨s1', s2, hs12, hs2, es1', es2⟩ := ray_cut hg t'' hCne ⟨hx1pos, hx1.2⟩ ⟨one_pos, le_rfl⟩ h12
  have hs11 : s1 = s1' := ray_time hg (es1.symm.trans es1')
  have hIt : I.time = s0 := ray_time hg (hst.symm.trans (ex0.symm.trans es0))
  have hXT : stubAfter I (A.part 0 T) = e.prefixTo s1 := ex1.symm.trans es1
  refine ⟨s1, by rw [gt_iff_lt, hIt]; exact hs01, ⟨e, hg, hXT, t'', ?_, h''⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hs11]; exact lt_of_lt_of_le hs12 hs2
  · exact Lib.N10_9Fin.prefix_join (hjoin T ⟨hT.1.le, hT.2.le⟩)
  · intro h
    have h1 : I.time = s1 := ray_time hg (hst.symm.trans (h.trans hXT))
    rw [hIt] at h1
    exact (ne_of_lt hs01) h1
  · show (I.stub.join ((B T).map G)).finish = I.logPoint (value (A.part 0 T).finish)
    rw [Lib.N1_1.join_finish _ _ (hjoin T ⟨hT.1.le, hT.2.le⟩),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA T ⟨hT.1.le, hT.2.le⟩) hfc]
    rfl


/-- PIECE map. `I.map ∘ g` is the ring map of the new cut (with `g 1 = 1` it keeps the normalisation at the outer edge). -/
theorem piece_map (I J : AnnularCut) (K : Set ℂ) (g : ℂ → ℂ) (hI : I.marked) (ho : J.outer = I.outer)
    (hs : 0 < J.modulus) (hK : closedBall 0 (q I) ⊆ K) (hKc : IsCompact K) (hKs : K ⊆ ball 0 1)
    (hg : ClosedRing K J.modulus g) (hr : J.region = I.map '' (pt '' (ball 0 1 \ K))) :
    Extended J.map (pt '' AnnularCut.ring J.modulus) J.region ∧
      (∀ z ∈ cAnn (Real.exp (-J.modulus)), J.map (pt z) = I.map (pt (g z))) ∧
      ∀ z ∉ closure (pt '' AnnularCut.ring J.modulus), J.map z = pole := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  set m := I.modulus with hmdef
  set s := J.modulus with hsdef
  set r := Real.exp (-s) with hr'
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr', Real.exp_lt_one_iff]; linarith
  have hqdef : q I = Real.exp (-m) := rfl
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [hqdef, Real.exp_lt_one_iff]; linarith
  have hringI : AnnularCut.ring m = Ann (q I) 1 := rfl
  have hringJ : AnnularCut.ring s = Ann r 1 := rfl
  have hgring : MapsTo g (Ann r 1) (Ann (q I) 1) := by
    intro z hz
    have h1 := hg.bij.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hcsub : ∀ a : ℝ, closure (Ann a 1) ⊆ cAnn a := fun a => closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hgcl : MapsTo g (cAnn r) (cAnn (q I)) := by
    intro z hz
    exact hcsub _ (hgring.closure_of_continuousOn (hg.cont.mono (hcsub r))
      (Lib.GrownRing.subset_closure_ann hr0 hr1 hz))
  set F : ℂ → Sph := fun z => I.map (pt z) with hF
  have hIcl : closure (pt '' AnnularCut.ring m) = pt '' cAnn (q I) := closure_pt_ann hq0 hq1
  have hFc : ContinuousOn F (cAnn (q I)) := by
    have h1 := hext.2
    rw [hIcl] at h1
    exact h1.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _)
  have hFreg : ∀ z ∈ Ann (q I) 1, F z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hnp := pole_notin_region I hI
  have hFfin : ∀ z ∈ Ann (q I) 1, F z ≠ pole := fun z hz h => hnp (h ▸ (hFreg z hz).1)
  have hFinj : InjOn F (Ann (q I) 1) := fun x hx y hy h =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h)
  have hFd : DifferentiableOn ℂ (fun z => value (F z)) (Ann (q I) 1) := fun z hz =>
    (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hFfin z hz)).differentiableWithinAt
  set F0 : ℂ → Sph := fun z => F (g z) with hF0
  have hF0c : ContinuousOn F0 (cAnn r) := hFc.comp hg.cont hgcl
  have hF0inj : InjOn F0 (Ann r 1) := hFinj.comp hg.bij.injOn hgring
  have hF0fin : ∀ z ∈ Ann r 1, F0 z ≠ pole := fun z hz => hFfin _ (hgring hz)
  have hF0d : DifferentiableOn ℂ (fun z => value (F0 z)) (Ann r 1) := hFd.comp hg.diff hgring
  set f0 : SphereMap := fun p => if p ∈ pt '' cAnn r then F0 (value p) else pole with hf0
  have hptc : ∀ z ∈ cAnn r, f0 (pt z) = F0 z := by
    intro z hz
    rw [hf0]
    exact if_pos (mem_image_of_mem pt hz)
  have hsubc : Ann r 1 ⊆ cAnn r := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hJcl : closure (pt '' AnnularCut.ring s) = pt '' cAnn r := closure_pt_ann hr0 hr1
  have himage : f0 '' (pt '' Ann r 1) = J.region := by
    rw [hr, image_image]
    have h1 : (fun z => f0 (pt z)) '' Ann r 1 = F0 '' Ann r 1 := image_congr fun z hz => hptc z (hsubc hz)
    rw [h1, image_image]
    show (fun z => F (g z)) '' Ann r 1 = F '' (ball 0 1 \ K)
    rw [← hg.bij.image_eq, image_image]
  have hfc : ContinuousOn f0 (closure (pt '' AnnularCut.ring s)) := by
    rw [hJcl]
    have h1 : ContinuousOn (fun p => F0 (value p)) (pt '' cAnn r) := by
      refine hF0c.comp (fun p hp => ?_) ?_
      · obtain ⟨z, hz, rfl⟩ := hp
        exact (Lib.GrownTip.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt
      · rintro p ⟨z, hz, rfl⟩
        exact hz
    exact h1.congr fun p hp => by rw [hf0]; exact if_pos hp
  have hpre : IsPreconnected (Ann r 1) := Lib.RingGrowth.isPreconnected_ann hr0.le
  have hne : (Ann r 1).Nonempty := (Lib.GrownTip.ann_nontrivial hr0 hr1).nonempty
  have hUreg : IsRegion (pt '' AnnularCut.ring s) :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (Lib.RingGrowth.isOpen_ann r 1),
      hne.image pt, hpre.image pt OnePoint.continuous_coe.continuousOn⟩
  have hVreg : IsRegion J.region := by
    refine ⟨?_, ?_⟩
    · have h1 : J.region = pt '' ((fun z => value (F0 z)) '' Ann r 1) := by
        rw [← himage, image_image, image_image]
        refine image_congr fun z hz => ?_
        rw [hptc z (hsubc hz), Lib.GrownTip.pt_value (hF0fin z hz)]
      rw [h1]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _
        (Lib.GrownTip.open_of_inj hr0 hr1 hF0d (fun x hx y hy h => hF0inj hx hy (by
          rw [← Lib.GrownTip.pt_value (hF0fin x hx), ← Lib.GrownTip.pt_value (hF0fin y hy)]
          exact congrArg pt h)) _ Subset.rfl (Lib.RingGrowth.isOpen_ann r 1))
    · rw [← himage]
      exact ⟨(hne.image pt).image f0, (hUreg.2.isPreconnected).image f0 (hfc.mono subset_closure)⟩
  have hf0ext : Extended f0 (pt '' AnnularCut.ring s) J.region := by
    refine ⟨⟨hUreg, hVreg, ?_, hfc.mono subset_closure, ?_⟩, hfc⟩
    · refine ⟨fun p hp => himage ▸ mem_image_of_mem f0 hp, ?_, fun p hp => himage.symm ▸ hp⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [hptc x (hsubc hx), hptc y (hsubc hy)] at h
      rw [hF0inj hx hy h]
    · rintro z ⟨w, hw, e⟩ -
      obtain rfl : w = z := OnePoint.coe_injective e
      have h1 : localCoord f0 =ᶠ[𝓝 w] fun z => value (F0 z) :=
        ((Lib.RingGrowth.isOpen_ann r 1).eventually_mem hw).mono fun x hx => by
          show value (f0 (pt x)) = value (F0 x)
          rw [hptc x (hsubc hx)]
      exact (hF0d.differentiableAt ((Lib.RingGrowth.isOpen_ann r 1).mem_nhds hw)).congr_of_eventuallyEq h1
  -- the normalisation
  set E : SphereMap := InverseOn I.outer.diskChart disc with hE
  have hopenS : J.openStrip = {w : ℂ | w.re ∈ Ioo 0 s} := rfl
  have h1cA : (1 : ℂ) ∈ cAnn r := ⟨by rw [norm_one]; exact hr1.le, by rw [norm_one]⟩
  have hexpJ : ∀ w : ℂ, w.re ∈ Ioo 0 s → Complex.exp (w - (s : ℂ)) ∈ Ann r 1 := by
    intro w hw
    have h : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h, hr']; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have hval : ∀ p : Sph, p ≠ pole → localCoord E (value p) = value (E p) := fun p hp => by
    show value (E (pt (value p))) = value (E p)
    rw [Lib.GrownTip.pt_value hp]
  have hread := fun (ι : Type) (l : Filter ι) (v : ι → ℂ) (θ a : ℝ) =>
    read_outer I hI l v θ a
  have hfit1 : Tendsto I.diskLog (𝓝[I.openStrip] ((m : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) (𝓝 (cis 0)) := by
    have h0 : cis 0 = 1 := by simp [cis]
    rw [h0, Complex.ofReal_zero, zero_mul, add_zero]
    exact hfit.1
  have hg0 : Tendsto (fun w : ℂ => g (Complex.exp (w - (s : ℂ)))) (𝓝[J.openStrip] (s : ℂ)) (𝓝 (cis 0)) := by
    have h0 : cis 0 = g 1 := by rw [hg.one]; simp [cis]
    rw [h0]
    have h1 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝[J.openStrip] (s : ℂ)) (𝓝[cAnn r] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hsubc (hexpJ w hw)⟩
      have h2 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝 (s : ℂ)) (𝓝 (Complex.exp ((s : ℂ) - s))) :=
        (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto _
      rw [sub_self, Complex.exp_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact (hg.cont 1 h1cA).tendsto.comp h1
  have hnorm0 : Tendsto (fun w : ℂ => localCoord E (value (f0 (pt (Complex.exp (w - (s : ℂ)))))))
      (𝓝[J.openStrip] (s : ℂ)) (𝓝 1) := by
    have h1 := hread ℂ (𝓝[J.openStrip] (s : ℂ)) (fun w => g (Complex.exp (w - (s : ℂ)))) 0 0
      (eventually_nhdsWithin_of_forall fun w hw => hgring (hexpJ w hw)) hg0 hfit1
    have h0 : cis 0 = 1 := by simp [cis]
    rw [h0] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have hz := hexpJ w hw
    show value (E (F0 (Complex.exp (w - (s : ℂ))))) = localCoord E (value (f0 (pt (Complex.exp (w - (s : ℂ))))))
    rw [hptc _ (hsubc hz), hval _ (hF0fin _ hz)]
  have hpole0 : ∀ z ∉ closure (pt '' AnnularCut.ring s), f0 z = pole := by
    intro z hz
    rw [hJcl] at hz
    exact if_neg hz
  set f : SphereMap := J.map with hfdef
  set P : SphereMap → Prop := fun f => Extended f (pt '' AnnularCut.ring J.modulus) J.region ∧
    Tendsto (fun w => localCoord (InverseOn J.outer.diskChart disc)
      (value (f (pt (Complex.exp (w - (J.modulus : ℂ)))))))
      (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 1) ∧
    ∀ z ∉ closure (pt '' AnnularCut.ring J.modulus), f z = pole with hP
  have hex : ∃ f, P f := ⟨f0, hf0ext, by rw [ho]; exact hnorm0, hpole0⟩
  have hspec0 : P f := Classical.epsilon_spec hex
  have hspec : Extended f (pt '' AnnularCut.ring s) J.region ∧
      Tendsto (fun w : ℂ => localCoord E (value (f (pt (Complex.exp (w - (s : ℂ)))))))
        (𝓝[J.openStrip] (s : ℂ)) (𝓝 1) ∧
      ∀ z ∉ closure (pt '' AnnularCut.ring s), f z = pole := by
    refine ⟨hspec0.1, ?_, hspec0.2.2⟩
    have h := hspec0.2.1
    rw [ho] at h
    exact h
  obtain ⟨hfext, hfnorm, hfpole⟩ := hspec
  -- uniqueness
  have hfbij : BijOn f (pt '' Ann r 1) J.region := hfext.1.2.2.1
  set G : ℂ → ℂ := fun z => value (F0 z) with hG
  have hGinj : InjOn G (Ann r 1) := fun x hx y hy h => hF0inj hx hy (by
    rw [← Lib.GrownTip.pt_value (hF0fin x hx), ← Lib.GrownTip.pt_value (hF0fin y hy)]
    exact congrArg pt h)
  have hfm : ∀ z ∈ Ann r 1, ∃ x ∈ Ann r 1, f (pt z) = F0 x := by
    intro z hz
    have h1 := hfbij.mapsTo (mem_image_of_mem pt hz)
    rw [← himage] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
    exact ⟨x, hx, by rw [← e, hptc x (hsubc hx)]⟩
  have hffin : ∀ z ∈ Ann r 1, f (pt z) ≠ pole := by
    intro z hz
    obtain ⟨x, hx, e⟩ := hfm z hz
    rw [e]; exact hF0fin x hx
  set h : ℂ → ℂ := fun z => Function.invFunOn G (Ann r 1) (value (f (pt z))) with hh
  have hhF : ∀ z ∈ Ann r 1, h z ∈ Ann r 1 ∧ F0 (h z) = f (pt z) := by
    intro z hz
    obtain ⟨x, hx, e⟩ := hfm z hz
    have h1 : h z = x := by
      show Function.invFunOn G (Ann r 1) (value (f (pt z))) = x
      rw [e]
      exact hGinj.leftInvOn_invFunOn hx
    rw [h1]
    exact ⟨hx, e.symm⟩
  have hhb : BijOn h (Ann r 1) (Ann r 1) := by
    refine ⟨fun z hz => (hhF z hz).1, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · have h1 : f (pt x) = f (pt y) := by rw [← (hhF x hx).2, ← (hhF y hy).2, e]
      exact OnePoint.coe_injective (hfbij.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h1)
    · have h1 : F0 y ∈ J.region := by
        rw [← himage]
        exact ⟨pt y, mem_image_of_mem pt hy, hptc y (hsubc hy)⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hfbij.surjOn h1
      refine ⟨x, hx, hF0inj (hhF x hx).1 hy ?_⟩
      rw [(hhF x hx).2, e]
  have hhd : DifferentiableOn ℂ h (Ann r 1) := by
    have hGb : BijOn G (Ann r 1) (G '' Ann r 1) := hGinj.bijOn_image
    have hk := Lib.RingGrowth.differentiableOn_inv (Lib.RingGrowth.isOpen_ann r 1) hF0d hGb
    have hfd : DifferentiableOn ℂ (fun z => value (f (pt z))) (Ann r 1) := fun z hz =>
      (hfext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hffin z hz)).differentiableWithinAt
    refine hk.comp hfd fun z hz => ?_
    obtain ⟨x, hx, e⟩ := hfm z hz
    exact ⟨x, hx, by show value (F0 x) = value (f (pt z)); rw [e]⟩
  set zs : ℕ → ℂ := fun n => ((Real.exp (-(s / ((n : ℝ) + 2))) : ℝ) : ℂ) with hzs
  set ws : ℕ → ℂ := fun n => ((s - s / ((n : ℝ) + 2) : ℝ) : ℂ) with hws
  have hsn : ∀ n : ℕ, 0 < s / ((n : ℝ) + 2) ∧ s / ((n : ℝ) + 2) < s := fun n =>
    ⟨div_pos hs (by positivity), div_lt_self hs (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)⟩
  have hsn0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hwsS : ∀ n, (ws n).re ∈ Ioo 0 s := fun n => by
    simp only [hws, Complex.ofReal_re]
    exact ⟨by linarith [(hsn n).2], by linarith [(hsn n).1]⟩
  have hzsw : ∀ n, Complex.exp (ws n - (s : ℂ)) = zs n := fun n => by
    simp only [hws, hzs, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hzsA : ∀ n, zs n ∈ Ann r 1 := fun n => hzsw n ▸ hexpJ _ (hwsS n)
  have hzsn : ∀ n, ‖zs n‖ = Real.exp (-(s / ((n : ℝ) + 2))) := fun n => by
    simp only [hzs, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hzs1 : Tendsto (fun n => ‖zs n‖) atTop (𝓝 1) := by
    simp only [hzsn]
    have h1 := (Real.continuous_exp.tendsto _).comp hsn0.neg
    rwa [neg_zero, Real.exp_zero] at h1
  have hfz : Tendsto (fun n => value (E (F0 (h (zs n))))) atTop (𝓝 1) := by
    have h1 : Tendsto ws atTop (𝓝[J.openStrip] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hwsS⟩
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hsn0.const_sub s)
      rwa [sub_zero] at h2
    refine (hfnorm.comp h1).congr fun n => ?_
    show localCoord E (value (f (pt (Complex.exp (ws n - (s : ℂ)))))) = value (E (F0 (h (zs n))))
    rw [hzsw, (hhF _ (hzsA n)).2, hval _ (hffin _ (hzsA n))]
  -- `h` keeps the outer edge
  have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
  have hEreg : ∀ p ∈ I.outer.region, ContinuousAt (fun p => value (E p)) p ∧ ‖value (E p)‖ < 1 :=
    chart_inv I hI
  have hfill : I.stub.trace ⊆ I.outer.region := fun p hp =>
    hI.2.1 (fun h => connectedComponentIn_subset _ _ h hp)
  have hFout : ∀ x ∈ cAnn (q I), ‖x‖ < 1 → F x ∈ I.outer.region := by
    intro x hx hx1
    rcases hx.1.lt_or_eq with h1 | h1
    · exact (hFreg x ⟨h1, hx1⟩).1
    · exact hfill (piece_edge I hI x h1.symm)
  have hh1 : Tendsto (fun n => ‖h (zs n)‖) atTop (𝓝 1) := by
    rw [tendsto_order]
    refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (hhF _ (hzsA n)).1.2.trans hb⟩
    by_contra hcon
    have hfreq : ∃ᶠ n in atTop, ‖h (zs n)‖ ≤ b := (not_eventually.1 hcon).mono fun n hn => not_lt.1 hn
    obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop hfreq
    set T : Set ℂ := cAnn r ∩ closedBall 0 b with hT
    have hTc : IsCompact T := (isCompact_closedBall (0 : ℂ) b).inter_left
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    obtain ⟨x, hx, ψ, hψ, hxt⟩ := hTc.tendsto_subseq (x := fun n => h (zs (φ n)))
      (fun n => ⟨hsubc (hhF _ (hzsA _)).1, mem_closedBall_zero_iff.2 (hφb n)⟩)
    have hxb : ‖x‖ < 1 := (mem_closedBall_zero_iff.1 hx.2).trans_lt hb
    have hgx1 : ‖g x‖ < 1 := by
      rcases hx.1.1.lt_or_eq with h1 | h1
      · exact (hgring ⟨h1, hxb⟩).2
      · exact mem_ball_zero_iff.1 (hKs (Lib.GrownTip.inner_to_hull hr0 hr1 hKc hg.cont hg.diff hg.bij
          hg.edge h1.symm).1)
    have hp := hFout (g x) (hgcl hx.1) hgx1
    have h1 : Tendsto (fun n => F0 (h (zs (φ (ψ n))))) atTop (𝓝 (F0 x)) :=
      (hF0c x hx.1).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hxt, Eventually.of_forall fun n => hsubc (hhF _ (hzsA _)).1⟩)
    have h2 := (hEreg _ hp).1.tendsto.comp h1
    have h3 : Tendsto (fun n => value (E (F0 (h (zs (φ (ψ n))))))) atTop (𝓝 1) :=
      hfz.comp (hφ.comp hψ).tendsto_atTop
    have h4 := tendsto_nhds_unique h2 h3
    have h5 := (hEreg _ hp).2
    change value (E (F0 x)) = 1 at h4
    change ‖value (E (F0 x))‖ < 1 at h5
    rw [h4, norm_one] at h5
    exact lt_irrefl _ h5
  obtain ⟨c, hc, hrot⟩ := Lib.GrownRigid.eq_rotation hr0 hr1 hhd hhb zs hzsA hzs1 hh1
  have hc1 : c = 1 := by
    have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hc
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
    suffices g c = 1 from hg.edge.injOn hcs h1s (this.trans hg.one.symm)
    have hgc1 : ‖g c‖ = 1 := mem_sphere_zero_iff_norm.1 (hg.edge.mapsTo hcs)
    set θ : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (g c)) with hθ
    have hθm : θ ∈ Ico 0 (2 * π) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (g c))
      rwa [zero_add] at this
    have hcisθ : cis θ = g c := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (g c)
      rw [hgc1, Complex.ofReal_one, one_mul] at h1
      have h2 : Complex.arg (g c) = θ + toIcoDiv Real.two_pi_pos 0 (Complex.arg (g c)) * (2 * π) := by
        rw [hθ, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
      have h3 : cis θ = Complex.exp (Complex.arg (g c) * Complex.I) := by
        rw [cis, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (g c)), ?_⟩
        have h4 := congrArg (fun x : ℝ => (x : ℂ)) h2
        push_cast at h4 ⊢
        linear_combination (-Complex.I) * h4
      rw [h3, h1]
    rcases hθm.1.eq_or_lt with h0 | h0
    · rw [← hcisθ, ← h0]; simp [cis]
    exfalso
    have hfull : θ ∈ Ioo 0 fullTurn := ⟨h0, hθm.2⟩
    obtain ⟨a, ha, hlim⟩ := hfit.2.2 θ hfull
    have hczs : ∀ n, c * zs n ∈ Ann r 1 := fun n => by
      have := hzsA n
      exact ⟨by rw [norm_mul, hc, one_mul]; exact this.1, by rw [norm_mul, hc, one_mul]; exact this.2⟩
    have hzsT : Tendsto zs atTop (𝓝 1) := by
      have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp hzs1
      rw [Complex.ofReal_one] at h1
      refine h1.congr fun n => ?_
      show ((‖zs n‖ : ℝ) : ℂ) = zs n
      rw [hzsn]
    have hgt : Tendsto (fun n => g (c * zs n)) atTop (𝓝 (cis θ)) := by
      rw [hcisθ]
      have h1 : Tendsto (fun n => c * zs n) atTop (𝓝[cAnn r] c) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hsubc (hczs n)⟩
        simpa using hzsT.const_mul c
      exact (hg.cont c ⟨by rw [hc]; exact hr1.le, hc.le⟩).tendsto.comp h1
    have h1 := hread ℕ atTop (fun n => g (c * zs n)) θ a (Eventually.of_forall fun n => hgring (hczs n)) hgt hlim
    have h2 : Tendsto (fun n => value (E (F0 (h (zs n))))) atTop (𝓝 (cis a)) :=
      h1.congr fun n => by
        show value (E (F0 (c * zs n))) = value (E (F0 (h (zs n))))
        rw [hrot (hzsA n)]
    have h3 := tendsto_nhds_unique h2 hfz
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h3
    have h4 : a = k * (2 * π) := by
      have h5 := congrArg Complex.im hk
      simpa using h5
    have ha' : a < 2 * π := ha.2
    have hk0 : (0 : ℝ) < k := by
      have := ha.1
      rw [h4] at this
      exact pos_of_mul_pos_left this (by positivity)
    have hk1 : (k : ℝ) < 1 := by
      rw [h4] at ha'
      nlinarith [Real.pi_pos]
    have h6 : (0 : ℤ) < k := by exact_mod_cast hk0
    have h7 : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  have hfring : EqOn f f0 (pt '' AnnularCut.ring s) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Ann r 1 := hz
    rw [hptc z (hsubc hz'), ← (hhF z hz').2, hrot hz', hc1]
    simp
  have hfeq : EqOn f f0 (closure (pt '' AnnularCut.ring s)) :=
    hfring.of_subset_closure hfext.2 hfc subset_closure Subset.rfl
  refine ⟨hfext, fun z hz => ?_, hfpole⟩
  have h1 : pt z ∈ closure (pt '' AnnularCut.ring s) := by rw [hJcl]; exact mem_image_of_mem pt hz
  show f (pt z) = I.map (pt (g z))
  rw [hfeq h1, hptc z hz]


/-- PIECE region. The new fill lies in the outer region, and the new region is the image of the disc minus the hull. -/
theorem piece_region (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (ho : J.outer = I.outer) (hs : J.stub = stubAfter I (A.part 0 T)) :
    J.fill ⊆ J.outer.region ∧ IsCompact J.fill ∧ J.region = I.map '' (pt '' (ball 0 1 \ hullAt I A T)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  set M : ℂ → Sph := fun y => I.map (pt y) with hM
  obtain ⟨-, hαre, hαc, -, hfc⟩ := line_carried I A hI hA
  set G : Sph → Sph := I.logPoint ∘ value with hG
  set γ : ℝ → ℂ := lineProj I A with hγ
  set P0 : Set ℂ := closedBall 0 (q I) ∪ γ '' Icc 0 T with hP0
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hsurj : ∀ p ∈ I.region, ∃ y ∈ Ann (q I) 1, M y = p := by
    intro p hp
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hext.1.2.2.1.surjOn hp
    exact ⟨y, hy, e⟩
  have hfinne : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hMo : ∀ V ⊆ Ann (q I) 1, IsOpen V → IsOpen (M '' V) := by
    intro V hV hVo
    have h := Lib.GrownTip.open_of_inj hq0 hq1 hFd
      (fun x hx y hy h => hFi hx hy (by
        show M x = M y
        rw [← Lib.GrownTip.pt_value (hfinne x hx), ← Lib.GrownTip.pt_value (hfinne y hy)]; exact congrArg pt h)) V hV hVo
    have e : M '' V = pt '' ((fun y => value (M y)) '' V) := by
      rw [image_image]
      exact image_congr fun y hy => (Lib.GrownTip.pt_value (hfinne y (hV hy))).symm
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h
  -- the old stub and the new one
  set SI : Set Sph := I.stub.trace with hSI
  have hstubfill : SI ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : SI ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have hBt : (A.part 0 T).trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hBA : (A.part 0 T).trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2.le)
  have hjoin : I.stub.finish = ((A.part 0 T).map G).start := by
    have hst' : (A.part 0 T).start = pt (I.driver * Complex.I) := by
      rw [Lib.N31_6.start_part]; exact hA.2.1
    rw [Lib.N7_4.start_map_of_continuousOn (Lib.N19_2.isCompact_trace A) hBA hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  have hJt : J.stub.trace = SI ∪ M '' (γ '' Icc 0 T) := by
    rw [hs]
    show (I.stub.join ((A.part 0 T).map G)).trace = _
    rw [Lib.N42_1JoinGeometry.trace_join hjoin, piece_trace_map _ G (hfc.mono hBA), hBt, image_image, image_image]
    rfl
  -- the line in the ring
  have hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t _
    rw [hγ, lineProj, Complex.norm_exp]
    simp
  have hγr : ∀ t ∈ Icc (0 : ℝ) 1, q I ≤ ‖γ t‖ ∧ ‖γ t‖ < 1 := by
    intro t ht
    have h := hαre t ht
    rw [hγn t ht]
    refine ⟨?_, ?_⟩
    · rw [q]; exact Real.exp_le_exp.2 (by linarith [h.1])
    · rw [Real.exp_lt_one_iff]; linarith [h.2]
  have hγT : ∀ t ∈ Icc (0 : ℝ) T, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hT.2.le⟩
  have hγc : IsCompact (γ '' Icc 0 T) := by
    refine isCompact_Icc.image_of_continuousOn ?_
    exact Complex.continuous_exp.comp_continuousOn
      ((hαc.mono fun t ht => hγT t ht).sub continuousOn_const)
  have hP0c : IsClosed P0 := isClosed_closedBall.union hγc.isClosed
  have hMγ : ∀ t ∈ Icc (0 : ℝ) 1, M (γ t) ∈ SI ∨ (M (γ t) ∈ I.region ∧ γ t ∈ Ann (q I) 1) := by
    intro t ht
    rcases (hγr t ht).1.lt_or_eq with h | h
    · exact Or.inr ⟨hFm ⟨h, (hγr t ht).2⟩, h, (hγr t ht).2⟩
    · exact Or.inl (piece_edge I hI _ h.symm)
  have hJsub : J.stub.trace ⊆ I.outer.region := by
    rw [hJt]
    refine union_subset hstubreg ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases hMγ t (hγT t ht) with h | h
    exacts [hstubreg h, h.1.1]
  have hJc : IsClosed J.stub.trace := (Lib.N19_2.isCompact_trace _).isClosed
  set CJ : Set Sph := connectedComponentIn J.stub.traceᶜ pole with hCJ
  have hpoleout : pole ∉ I.outer.region := pole_notin_region I hI
  have hpoleJ : pole ∈ CJ := mem_connectedComponentIn fun h => hpoleout (hJsub h)
  have hCJo : IsOpen CJ := hJc.isOpen_compl.connectedComponentIn
  have hCJJ : CJ ⊆ J.stub.traceᶜ := connectedComponentIn_subset _ _
  have hCJI : CJ ⊆ connectedComponentIn SIᶜ pole := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hpoleJ (hCJJ.trans ?_)
    exact compl_subset_compl.2 (hJt ▸ subset_union_left)
  -- the outside of the outer region lies in the new outer component
  have hAnnne : (Ann (q I) 1).Nonempty := by
    obtain ⟨x, hx, -⟩ := Lib.GrownTip.ann_nontrivial hq0 hq1
    exact ⟨x, hx⟩
  set P : Set Sph := I.outer.paths.1.trace ∪ I.outer.paths.2.trace with hP
  have hregP : I.outer.region = connectedComponentIn Pᶜ (pt 0) := rfl
  have h0P : pt 0 ∈ Pᶜ := by
    obtain ⟨y, hy⟩ := hAnnne
    have h : (connectedComponentIn Pᶜ (pt 0)).Nonempty := ⟨M y, hregP ▸ (hFm hy).1⟩
    exact connectedComponentIn_nonempty_iff.1 h
  have hPc : IsClosed P :=
    (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
  have hPconn : IsConnected P := by
    have htr : ∀ c : Curve, IsConnected c.trace := fun c =>
      (isConnected_Icc zero_le_one).image _ (Lib.N17_2Window.continuous_run c).continuousOn
    refine IsConnected.union ⟨pole, ?_, ?_⟩ (htr _) (htr _)
    · exact hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace _
    · exact hI.1.2.1 ▸ Lib.N8_2Arc.finish_mem_trace _
  have houtside : I.outer.regionᶜ ⊆ CJ := by
    have h1 : IsPreconnected I.outer.regionᶜ := by
      rw [hregP]; exact Lib.GrownTip.isPreconnected_compl_component hPconn hPc (pt 0) h0P
    exact h1.subset_connectedComponentIn hpoleout (compl_subset_compl.2 hJsub)
  have hfillsub : J.fill ⊆ J.outer.region := by
    rw [ho]
    intro p hp
    by_contra h
    exact hp (houtside h)
  have hfillc : IsCompact J.fill := hCJo.isClosed_compl.isCompact
  refine ⟨hfillsub, hfillc, ?_⟩
  have hJreg : J.region = I.outer.region ∩ CJ := by
    show J.outer.region \ CJᶜ = _
    rw [ho, diff_compl]
  have hH : ball (0 : ℂ) 1 \ hullAt I A T = Lib.RingGrowth.outer (ball 0 1) P0 := by
    show ball (0 : ℂ) 1 \ (ball 0 1 \ Lib.RingGrowth.outer (ball 0 1) P0) = _
    exact sdiff_sdiff_eq_self fun x hx => hx.1.1
  have hout : ∀ x ∈ ball (0 : ℂ) 1 \ P0, x ∈ Ann (q I) 1 := by
    intro x hx
    refine ⟨?_, mem_ball_zero_iff.1 hx.1⟩
    by_contra h
    exact hx.2 (Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hcompsub : ∀ z, connectedComponentIn (ball (0 : ℂ) 1 \ P0) z ⊆ Ann (q I) 1 := fun z x hx =>
    hout x (connectedComponentIn_subset _ _ hx)
  have hMS : ∀ y ∈ ball (0 : ℂ) 1 \ P0, M y ∉ J.stub.trace := by
    intro y hy h
    have hyA := hout y hy
    have hMy : M y ∈ I.region := hFm hyA
    have hnS : M y ∉ SI := fun h => hMy.2 (hstubfill h)
    rw [hJt] at h
    rcases h with h | ⟨_, ⟨t, ht, rfl⟩, e⟩
    · exact hnS h
    rcases hMγ t (hγT t ht) with h | h
    · exact hnS (e ▸ h)
    · have h2 : γ t = y := hFi h.2 hyA e
      exact hy.2 (Or.inr ⟨t, ht, h2⟩)
  rw [hJreg, hH]
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hpo, hpC⟩
    have hpreg : p ∈ I.region := ⟨hpo, fun h => h (hCJI hpC)⟩
    obtain ⟨z, hz, rfl⟩ := hsurj p hpreg
    refine ⟨pt z, ⟨z, ?_, rfl⟩, rfl⟩
    have hzP : z ∈ ball (0 : ℂ) 1 \ P0 := by
      refine ⟨mem_ball_zero_iff.2 hz.2, ?_⟩
      rintro (h | ⟨t, ht, e⟩)
      · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz.1)
      · exact hCJJ hpC (hJt ▸ Or.inr ⟨z, ⟨t, ht, e⟩, rfl⟩)
    refine ⟨hzP, fun C hC hCD hZC => ?_⟩
    set Z : Set ℂ := connectedComponentIn (ball (0 : ℂ) 1 \ P0) z with hZ
    have hzZ : z ∈ Z := mem_connectedComponentIn hzP
    have hZo : IsOpen Z := (isOpen_ball.sdiff hP0c).connectedComponentIn
    have hZA : Z ⊆ Ann (q I) 1 := hcompsub z
    have hclC : closure Z ⊆ C := closure_minimal hZC hC.isClosed
    have hclA : closure Z ⊆ cAnn (q I) := by
      refine closure_minimal (hZA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hclc : IsCompact (closure Z) := hC.of_isClosed_subset isClosed_closure hclC
    have hMc : IsClosed (M '' closure Z) := (hclc.image_of_continuousOn (hFc.mono hclA)).isClosed
    have hclos : closure (M '' Z) ∩ CJ ⊆ M '' Z := by
      rintro x ⟨hx, hxC⟩
      obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure) hMc hx
      have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hCD (hclC hy))
      have hynS : M y ∉ J.stub.trace := hCJJ hxC
      have hyq : q I < ‖y‖ := by
        refine (hclA hy).1.lt_of_ne fun h => hynS ?_
        rw [hJt]; exact Or.inl (piece_edge I hI y h.symm)
      have hyP : y ∈ ball (0 : ℂ) 1 \ P0 := by
        refine ⟨mem_ball_zero_iff.2 hy1, ?_⟩
        rintro (h | h)
        · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hyq)
        · exact hynS (hJt ▸ Or.inr ⟨y, h, rfl⟩)
      refine ⟨y, ?_, rfl⟩
      -- a component is closed in the open set
      have h1 : IsPreconnected (insert y Z) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hy subset_closure)
      exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hzZ)
        (insert_subset hyP (connectedComponentIn_subset _ _)) (mem_insert _ _)
    have hsubC : CJ ⊆ M '' Z := by
      have h := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (hMo Z hZA hZo)
        (s := CJ) (by exact ⟨M z, hpC, z, hzZ, rfl⟩) (by exact hclos)
      exact h
    obtain ⟨y, hy, e⟩ := hsubC hpoleJ
    exact hfinne y (hZA hy) e
  · rintro _ ⟨_, ⟨z, ⟨hzP, hzC⟩, rfl⟩, rfl⟩
    have hzA := hout z hzP
    refine ⟨(hFm hzA).1, ?_⟩
    set Z : Set ℂ := connectedComponentIn (ball (0 : ℂ) 1 \ P0) z with hZ
    have hzZ : z ∈ Z := mem_connectedComponentIn hzP
    have hZA : Z ⊆ Ann (q I) 1 := hcompsub z
    have hclA : closure Z ⊆ cAnn (q I) := by
      refine closure_minimal (hZA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hclc : IsCompact (closure Z) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      isClosed_closure (hclA.trans fun x hx => mem_closedBall_zero_iff.2 hx.2)
    obtain ⟨y, hy, hy1⟩ : ∃ y ∈ closure Z, y ∉ ball (0 : ℂ) 1 := by
      by_contra h
      push Not at h
      exact hzC (closure Z) hclc h subset_closure
    have hy1' : ‖y‖ = 1 := le_antisymm (hclA hy).2 (not_lt.1 fun h => hy1 (mem_ball_zero_iff.2 h))
    have hMy : M y ∈ CJ := houtside (outer_out I hI y hy1')
    have hcl : M y ∈ closure (M '' Z) := by
      have h1 : ContinuousWithinAt M Z y := (hFc y (hclA hy)).mono (subset_closure.trans hclA)
      exact h1.mem_closure_image hy
    obtain ⟨p, hpC, hpZ⟩ := mem_closure_iff.1 hcl CJ hCJo hMy
    have hZS : M '' Z ⊆ J.stub.traceᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hMS x (connectedComponentIn_subset _ _ hx)
    have hZpre : IsPreconnected (M '' Z) :=
      isPreconnected_connectedComponentIn.image _ (hFc.mono (subset_closure.trans hclA))
    have hU : IsPreconnected (CJ ∪ M '' Z) :=
      isPreconnected_connectedComponentIn.union p hpC hpZ hZpre
    exact hU.subset_connectedComponentIn (Or.inl hpoleJ) (union_subset hCJJ hZS)
      (Or.inr ⟨z, hzZ, rfl⟩)

end IGBlueprint.QGrown
end


/-!
# The grown cut keeps the force mark (the lemma under 80.4), on BlockQ.lean

`grown_stubMark`: a marked cut with `stubMark`, separated, an ordered pair of paths and a growth cut along the first
path give `stubMark` of the grown cut. Two facts about the continuation `Φ` of `grownAlong` are named hypotheses:

* `OneTurn`: one turn of the grown annulus is one turn of the old one;
* `EdgeOnce`: on each of the two halves of the inner edge of the grown cut, no point of the old strip is read twice.

Added to the words of the lemma: `I.separated`, and `pole ∉ A.1.trace` (`ordered` puts the path in the closure of the
strip in the sphere, which contains the point at infinity).
-/

section Grown
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.GrownStub

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N4_3Rep

local notation "𝕀" => unitInterval

/-- The clauses of `grownAlong` for one continuation `Φ`. -/
def Lifts (I J : AnnularCut) (C : Curve) (Φ : ℂ → ℂ) : Prop :=
  ContinuousOn Φ J.openStrip ∧
    (∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 (value C.finish)) ∧
    (∀ y ∈ Icc J.driver J.force, ∃ z, pt z ∈ (I.pieces C true).1.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)) ∧
    ∀ y ∈ Icc J.force (J.driver+fullTurn), ∃ z, pt z ∈ (I.pieces C true).2.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)

example (I J : AnnularCut) (C : Curve) : I.grownAlong C J ↔ ∃ Φ, Lifts I J C Φ := Iff.rfl

/-- Everything known about one growth step. -/
structure Step (I J : AnnularCut) (A : DirectedPair) (s T : ℝ) (Φ : ℂ → ℂ) : Prop where
  marked : I.marked
  separated : I.separated
  ordered : I.ordered A
  finite : pole ∉ A.1.trace
  growth : I.growthCut A.1 s J
  time : T ∈ Ioo (0 : ℝ) 1
  stub : J.stub = I.stub.join ((A.1.part 0 T).map (I.logPoint ∘ value))
  lifts : Lifts I J (A.1.part 0 T) Φ

/-- One turn of the grown annulus is one turn of the old one. -/
def OneTurn : Prop := ∀ (I J : AnnularCut) (A : DirectedPair) (s T : ℝ) (Φ : ℂ → ℂ), Step I J A s T Φ →
  ∀ w ∈ J.openStrip, Φ (w + fullTurn*Complex.I) = Φ w + fullTurn*Complex.I

/-- On each half of the inner edge of the grown cut no point of the old strip is read twice. -/
def EdgeOnce : Prop := ∀ (I J : AnnularCut) (A : DirectedPair) (s T : ℝ) (Φ : ℂ → ℂ), Step I J A s T Φ →
  ∀ a b : ℝ, (a = J.driver ∧ b = J.force) ∨ (a = J.force ∧ b = J.driver+fullTurn) →
    ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, ∀ z : ℂ, Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z) →
      Tendsto Φ (𝓝[J.openStrip] (y'*Complex.I)) (𝓝 z) → y = y'

/-! ## Curves: a representative of constant clock speed does not pause -/

theorem run_const (c : Curve) {a b : 𝕀} (hab : a < b)
    (h : ∀ t : 𝕀, a ≤ t → t ≤ b → c.run t = c.run a) : ∀ t : 𝕀, c.run t = c.run 0 := by
  have hr : Curve.ofRaw c.rep = c ∧ ∀ t, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    Classical.epsilon_spec (Lib.N4_3Rep.hasRep c)
  have hrun : ∀ u : 𝕀, c.run u = c.rep u := fun u => Lib.N1_2.run_eq_rep c u
  have h1 : Curve.clock c.rep a = Curve.clock c.rep b :=
    Lib.N1_1.clock_eq_of_const c.rep hab.le fun t ht1 ht2 => by
      rw [← hrun, ← hrun]; exact h t ht1 ht2
  rw [hr.2 a, hr.2 b] at h1
  have hL : Curve.clock c.rep 1 = 0 := by
    have hab' : (a : ℝ) < b := hab
    have : ((b : ℝ) - a) * Curve.clock c.rep 1 = 0 := by rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  intro t
  have h0 : c.run 0 = c.rep 0 := hrun 0
  rw [hrun, h0]
  refine (eq_of_clock_eq c.rep (a := 0) (b := t) t.2.1 ?_).symm
  rw [clock_zero, hr.2 t, hL, mul_zero]

theorem const_of_Phi {p : RawCurve} (hL : 0 < Curve.clock p 1) {a b : 𝕀} (hab : a ≤ b) (h : Phi p a = Phi p b) :
    ∀ t : 𝕀, a ≤ t → t ≤ b → p t = p a := by
  intro t hat htb
  have h' : Curve.clock p a = Curve.clock p b := by
    have := congrArg (fun x : 𝕀 => (x : ℝ)) h
    simp only [Phi_coe p hL] at this
    exact (div_left_inj' hL.ne').1 this
  have h1 : Curve.clock p a = Curve.clock p t :=
    le_antisymm (clock_mono p hat) (h' ▸ clock_mono p htb)
  exact (eq_of_clock_eq p hat h1).symm

theorem pos_clock {F : ℝ → Sph} (hF : ContinuousOn F 𝕀) (h : ∃ u : 𝕀, F u ≠ F 0) :
    0 < Curve.clock (Lib.N5_2.rawOf F) 1 := by
  rcases (clock_nonneg (Lib.N5_2.rawOf F) 1).lt_or_eq with hL | hL
  · exact hL
  obtain ⟨u, hu⟩ := h
  have hR : ∀ v : 𝕀, Lib.N5_2.rawOf F v = F v := Lib.N1_2.ofFun_spec hF
  have h0 : Curve.clock (Lib.N5_2.rawOf F) 0 = Curve.clock (Lib.N5_2.rawOf F) u := by
    refine le_antisymm (clock_mono _ u.2.1) ?_
    rw [clock_zero, hL]
    exact clock_mono _ u.2.2
  have h1 := eq_of_clock_eq (Lib.N5_2.rawOf F) (a := 0) (b := u) u.2.1 h0
  rw [hR, hR] at h1
  exact absurd h1.symm hu

theorem finish_of {F : ℝ → Sph} (hF : ContinuousOn F 𝕀) : (Curve.ofFun F).finish = F 1 := by
  show (Curve.ofRaw _).finish = F 1
  rw [finish_ofRaw]
  exact Lib.N1_2.ofFun_spec hF 1

theorem trace_join_sub {a b : Curve} (h : a.finish = b.start) : (a.join b).trace ⊆ a.trace ∪ b.trace := by
  rw [Lib.N1_1J.join_eq, Lib.N30_2Trace.trace_ofFun (Lib.N1_1J.continuous_joinF h).continuousOn]
  rintro _ ⟨t, ht, rfl⟩
  by_cases hhalf : t ≤ 1 / 2
  · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (if_pos hhalf).symm⟩
  · exact Or.inr ⟨2 * t - 1, ⟨by linarith [lt_of_not_ge hhalf], by linarith [ht.2]⟩, (if_neg hhalf).symm⟩

/-! ## The strip -/

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem continuousOn_value : ContinuousOn value {pole}ᶜ := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem closure_strip (m : ℝ) (hm : 0 < m) :
    closure {w : ℂ | w.re ∈ Ioo 0 m} = {w : ℂ | w.re ∈ Icc 0 m} := by
  have h := Complex.closure_preimage_re (Ioo (0 : ℝ) m)
  rw [closure_Ioo hm.ne] at h
  exact h

theorem logPoint_cont (I : AnnularCut) (hm : 0 < I.modulus)
    (hE : Extended I.map (pt '' ring I.modulus) I.region) :
    ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
  have hc : Continuous fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ))) :=
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
  refine hE.2.comp hc.continuousOn fun w hw => ?_
  rw [← closure_strip _ hm] at hw
  show pt (Complex.exp (w - (I.modulus : ℂ))) ∈ closure (pt '' ring I.modulus)
  refine map_mem_closure (f := fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) hc hw fun v hv => ⟨_, ?_, rfl⟩
  have h1 : ‖Complex.exp (v - (I.modulus : ℂ))‖ = Real.exp (v.re - I.modulus) := by
    rw [Complex.norm_exp]; simp
  refine ⟨?_, ?_⟩
  · rw [h1]; exact Real.exp_lt_exp.2 (by linarith [hv.1])
  · rw [h1]; exact Real.exp_lt_one_iff.2 (by linarith [hv.2])

theorem logPoint_period (I : AnnularCut) (w : ℂ) : I.logPoint (w + fullTurn*Complex.I) = I.logPoint w := by
  unfold AnnularCut.logPoint
  have e : w + fullTurn*Complex.I - (I.modulus : ℂ) = (w - I.modulus) + 2*(π : ℂ)*Complex.I := by
    unfold fullTurn; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem logPoint_near (I : AnnularCut) (hE : Extended I.map (pt '' ring I.modulus) I.region) {w w' : ℂ}
    (hw : w ∈ I.openStrip) (hw' : w' ∈ I.openStrip) (hi : |w.im - w'.im| < fullTurn)
    (h : I.logPoint w = I.logPoint w') : w = w' := by
  have hmem : ∀ v ∈ I.openStrip, pt (Complex.exp (v - (I.modulus : ℂ))) ∈ pt '' ring I.modulus := by
    intro v hv
    have h1 : ‖Complex.exp (v - (I.modulus : ℂ))‖ = Real.exp (v.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [h1]; exact Real.exp_lt_exp.2 (by linarith [hv.1])
    · rw [h1]; exact Real.exp_lt_one_iff.2 (by linarith [hv.2])
  have h1 := pt_inj (hE.1.2.2.1.injOn (hmem w hw) (hmem w' hw') h)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : w = w' + n * (2 * π * Complex.I) := by linear_combination hn
  have h3 : w.im - w'.im = n * fullTurn := by
    rw [h2]; simp [fullTurn, Complex.add_im, Complex.mul_im]
  have h4 : n = 0 := by
    by_contra hne
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h6 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    rw [h3, abs_mul, abs_of_pos h6] at hi
    nlinarith
  rw [h2, h4]; simp

theorem contOn_of_inj {X : Type} [TopologicalSpace X] {Z : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hZ : ContinuousOn Z K) (hi : InjOn Z K) {f : X → ℝ} {S : Set X} (hf : MapsTo f S K)
    (h : ContinuousOn (Z ∘ f) S) : ContinuousOn f S := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : IsClosedEmbedding (K.restrict Z) :=
    (continuousOn_iff_continuous_restrict.1 hZ).isClosedEmbedding hi.injective
  rw [continuousOn_iff_continuous_restrict]
  have h1 : Continuous (hf.restrict f S K) := by
    rw [he.isInducing.continuous_iff]
    exact continuousOn_iff_continuous_restrict.1 h
  exact continuous_subtype_val.comp h1

/-! ## The lemma -/

set_option maxHeartbeats 1000000 in
theorem grown_stubMark (turn : OneTurn) (once : EdgeOnce) (I J : AnnularCut) (A : DirectedPair) (s : ℝ)
    (hI : I.marked) (hS : I.stubMark) (hsep : I.separated) (hA : I.ordered A) (hpole : pole ∉ A.1.trace)
    (hgr : I.growthCut A.1 s J) : J.stubMark := by
  have hgr' := hgr
  obtain ⟨-, hJm, -, -, -, T, hT, hstub, Φ, hΦ⟩ := hgr'
  have step : Step I J A s T Φ := ⟨hI, hsep, hA, hpole, hgr, hT, hstub, hΦ⟩
  have hturn := turn I J A s T Φ step
  have honce := once I J A s T Φ step
  obtain ⟨hcontΦ, hmapΦ, -, htipΦ, hfirst, hsecond⟩ := hΦ
  obtain ⟨-, -, -, hm, hExt, htip, -, ⟨e, hgen, hse, -⟩, -⟩ := hI
  obtain ⟨-, -, -, hm', hExt', -, hfd, -, -⟩ := hJm
  have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hfd1 : J.driver ≤ J.force := by linarith [hfd.1]
  have hfd2 : J.force ≤ J.driver + fullTurn := by linarith [hfd.2]
  have hsep1 : I.driver < I.force := by linarith [hsep.1]
  have hsep2 : I.force < I.driver + fullTurn := by linarith [hsep.2]
  -- the path
  have hline := hA.1 false
  simp only [Bool.false_eq_true, if_false] at hline
  obtain ⟨hsimple, hstart, -, hclos, hfirstT, hdeck⟩ := hline
  have hdisj := hA.2.1
  set A1 := A.1 with hA1
  have hAcont : Continuous A1.run := Lib.N17_2Window.continuous_run A1
  have hfin : ∀ t ∈ 𝕀, A1.run t ≠ pole := fun t ht h => hpole ⟨t, ht, h⟩
  set c : ℝ → ℂ := fun t => value (A1.run t) with hc
  have hptc : ∀ t ∈ 𝕀, pt (c t) = A1.run t := fun t ht => pt_value (hfin t ht)
  have hccont : ContinuousOn c 𝕀 := continuousOn_value.comp hAcont.continuousOn fun t ht => hfin t ht
  have hstart' : A1.run 0 = pt (I.driver*Complex.I) := by
    have := hstart
    simpa [Curve.start, AnnularCut.start] using this
  have hc0 : c 0 = I.driver*Complex.I := by
    show value (A1.run 0) = _
    rw [hstart']; rfl
  have hcre : ∀ t ∈ 𝕀, (c t).re ∈ Icc 0 I.modulus := by
    intro t ht
    have h1 : pt (c t) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := by
      rw [hptc t ht]; exact hclos ⟨t, ht, rfl⟩
    have h2 : c t ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    rwa [closure_strip _ hm] at h2
  have hcm : ∀ t ∈ 𝕀, t < 1 → (c t).re ≠ I.modulus := by
    intro t ht ht1 h
    have h1 : A1.run t ∈ I.oneEdge := ⟨c t, h, hptc t ht⟩
    have h2 : A1.firstTime I.oneEdge ≤ t :=
      csInf_le ⟨0, by
        rintro x (rfl | hx)
        · exact zero_le_one
        · exact hx.1.1⟩ (mem_insert_of_mem _ ⟨ht, h1⟩)
    rw [hfirstT] at h2
    linarith
  -- the continued part
  have hTu : ∀ u ∈ 𝕀, T*u ∈ 𝕀 := fun u hu =>
    ⟨mul_nonneg hT.1.le hu.1, mul_le_one₀ hT.2.le hu.1 hu.2⟩
  have hTlt : ∀ u ∈ 𝕀, T*u < 1 := fun u hu =>
    lt_of_le_of_lt (mul_le_of_le_one_right hT.1.le hu.2) hT.2
  set c' : ℝ → ℂ := fun u => c (T*u) with hc'
  have hc'cont : ContinuousOn c' 𝕀 :=
    hccont.comp (continuous_const.mul continuous_id).continuousOn fun u hu => hTu u hu
  have hc'0 : c' 0 = I.driver*Complex.I := by
    show c (T*0) = _
    rw [mul_zero]; exact hc0
  have hc'inj : InjOn c' 𝕀 := by
    intro u hu v hv h
    have h1 : A1.run (T*u) = A1.run (T*v) := by
      rw [← hptc _ (hTu u hu), ← hptc _ (hTu v hv)]
      exact congrArg pt h
    exact mul_left_cancel₀ hT.1.ne' (hsimple (hTu u hu) (hTu v hv) h1)
  have hc'K : ∀ u ∈ 𝕀, c' u ∈ {w : ℂ | w.re ∈ Icc 0 I.modulus} := fun u hu => hcre _ (hTu u hu)
  have hLcont := logPoint_cont I hm hExt
  set g : ℝ → Sph := fun u => I.logPoint (c' u) with hg
  have hgcont : ContinuousOn g 𝕀 := hLcont.comp hc'cont hc'K
  -- contacts with the base
  have window : ∀ t ∈ 𝕀, 0 < t → (c' t).re = 0 → (c' t).im ∈ Icc (I.force-fullTurn) I.force → False := by
    intro t ht ht0 hre him
    refine (Set.disjoint_left.1 hdisj)
      (show A1.run (T*t) ∈ A1.trace \ {A1.start} from ⟨⟨T*t, hTu t ht, rfl⟩, ?_⟩) ?_
    · intro h
      have h1 : A1.run (T*t) = A1.run 0 := h
      have h2 := hsimple (hTu t ht) unitInterval.zero_mem h1
      exact (mul_pos hT.1 ht0).ne' h2
    · refine ⟨c' t, ⟨(c' t).im, him, ?_⟩, hptc _ (hTu t ht)⟩
      apply Complex.ext <;> simp [hre]
  have onBase : ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, u < v → (∀ t ∈ Icc u v, g t = g u) → ∀ t ∈ Icc u v, (c' t).re = 0 := by
    intro u hu v hv huv hconst t0 ht0
    have hsub : Icc u v ⊆ 𝕀 := Icc_subset_Icc hu.1 hv.2
    by_contra hne
    have h0 : (c' t0).re ∈ Ioo 0 I.modulus :=
      ⟨lt_of_le_of_ne (hc'K t0 (hsub ht0)).1 (Ne.symm hne),
        lt_of_le_of_ne (hc'K t0 (hsub ht0)).2 (hcm _ (hTu t0 (hsub ht0)) (hTlt t0 (hsub ht0)))⟩
    have hO : IsOpen ({w : ℂ | w.re ∈ Ioo 0 I.modulus} ∩ Metric.ball (c' t0) fullTurn) :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter Metric.isOpen_ball
    have hev : ∀ᶠ t in 𝓝[𝕀] t0, c' t ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus} ∩ Metric.ball (c' t0) fullTurn :=
      (hc'cont t0 (hsub ht0)).eventually_mem (hO.mem_nhds ⟨h0, Metric.mem_ball_self h2π⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨t, ht, htne, htd⟩ : ∃ t ∈ Icc u v, t ≠ t0 ∧ |t - t0| < δ := by
      rcases lt_or_ge t0 v with h | h
      · have h1 : t0 < min v (t0+δ/2) := lt_min h (by linarith)
        refine ⟨min v (t0+δ/2), ⟨ht0.1.trans h1.le, min_le_left _ _⟩, h1.ne', ?_⟩
        rw [abs_of_pos (by linarith)]
        linarith [min_le_right v (t0+δ/2)]
      · have h1 : max u (t0-δ/2) < t0 := max_lt (lt_of_lt_of_le huv h) (by linarith)
        refine ⟨max u (t0-δ/2), ⟨le_max_left _ _, h1.le.trans ht0.2⟩, h1.ne, ?_⟩
        rw [abs_of_neg (by linarith)]
        linarith [le_max_right u (t0-δ/2)]
    have htI := hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hsub ht⟩
    have h1 : I.logPoint (c' t) = I.logPoint (c' t0) := (hconst t ht).trans (hconst t0 ht0).symm
    have h2 : |(c' t).im - (c' t0).im| < fullTurn := by
      have h3 := Complex.abs_im_le_norm (c' t - c' t0)
      rw [Complex.sub_im] at h3
      refine lt_of_le_of_lt h3 ?_
      rw [← dist_eq_norm]; exact htI.2
    exact htne (hc'inj (hsub ht) (hsub ht0) (logPoint_near I hExt htI.1 h0 h2 h1))
  have fromStart : ∀ v ∈ 𝕀, 0 < v → (∀ t ∈ Icc (0 : ℝ) v, g t = g 0) → False := by
    intro v hv hv0 hconst
    have hbase := onBase 0 unitInterval.zero_mem v hv hv0 hconst
    have hO : IsOpen {w : ℂ | w.im ∈ Ioo (I.force-fullTurn) I.force} := isOpen_Ioo.preimage Complex.continuous_im
    have h0 : c' 0 ∈ {w : ℂ | w.im ∈ Ioo (I.force-fullTurn) I.force} := by
      rw [hc'0]
      simp only [mem_setOf_eq, Complex.mul_I_im, Complex.ofReal_re]
      exact ⟨by linarith, hsep1⟩
    have hev : ∀ᶠ t in 𝓝[𝕀] (0 : ℝ), c' t ∈ {w : ℂ | w.im ∈ Ioo (I.force-fullTurn) I.force} :=
      (hc'cont 0 unitInterval.zero_mem).eventually_mem (hO.mem_nhds h0)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have ht0 : 0 < min v (δ/2) := lt_min hv0 (by linarith)
    have htI : min v (δ/2) ∈ 𝕀 := ⟨ht0.le, (min_le_left _ _).trans hv.2⟩
    have h1 := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      linarith [min_le_right v (δ/2)], htI⟩
    exact window _ htI ht0 (hbase _ ⟨ht0.le, min_le_left _ _⟩) (Ioo_subset_Icc_self h1)
  have fullTurnBase : ∀ u ∈ 𝕀, ∀ v ∈ 𝕀, u < v → (∀ t ∈ Icc u v, g t = g u) →
      fullTurn ≤ |(c' u).im - (c' v).im| → False := by
    intro u hu v hv huv hconst hlong
    have hbase := onBase u hu v hv huv hconst
    have hsub : Icc u v ⊆ 𝕀 := Icc_subset_Icc hu.1 hv.2
    have himc : ContinuousOn (fun t => (c' t).im) (uIcc u v) := by
      rw [uIcc_of_le huv.le]
      exact Complex.continuous_im.comp_continuousOn (hc'cont.mono hsub)
    set lo := min (c' u).im (c' v).im with hlo
    have hhi : lo + fullTurn ≤ max (c' u).im (c' v).im := by
      have := max_sub_min_eq_abs' (c' u).im (c' v).im
      linarith
    set j : ℤ := ⌈(lo - I.force)/fullTurn⌉ with hj
    have hj1 : lo ≤ I.force + fullTurn*j := by
      have h1 := Int.le_ceil ((lo - I.force)/fullTurn)
      rw [div_le_iff₀ h2π, ← hj] at h1
      linarith
    have hj2 : I.force + fullTurn*j ≤ lo + fullTurn := by
      have h1 := Int.ceil_lt_add_one ((lo - I.force)/fullTurn)
      rw [← hj] at h1
      have h2 : (j : ℝ) - 1 < (lo - I.force)/fullTurn := by linarith
      rw [lt_div_iff₀ h2π] at h2
      linarith
    obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc himc (show I.force + fullTurn*j ∈ uIcc (c' u).im (c' v).im from
      ⟨hj1, hj2.trans hhi⟩)
    rw [uIcc_of_le huv.le] at ht
    have htI := hsub ht
    have hval : c' t = ((I.force + fullTurn*j : ℝ) : ℂ)*Complex.I := by
      apply Complex.ext
      · simp [hbase t ht]
      · simpa using hte
    have ht0 : 0 < t := by
      rcases htI.1.lt_or_eq with h | h
      · exact h
      exfalso
      rw [← h, hc'0] at hval
      have h1 := congrArg Complex.im hval
      simp only [Complex.mul_I_im, Complex.ofReal_re] at h1
      have h3 : (j : ℝ) < 0 := by
        have : fullTurn*(j : ℝ) < 0 := by linarith
        exact neg_of_mul_neg_right this h2π.le
      have h4 : (-1 : ℝ) < j := by
        have : fullTurn*(-1) < fullTurn*(j : ℝ) := by linarith
        exact lt_of_mul_lt_mul_left this h2π.le
      have h5 : j < 0 := by exact_mod_cast h3
      have h6 : -1 < j := by exact_mod_cast h4
      omega
    refine hdeck j true ⟨T*t, ⟨mul_pos hT.1 ht0, hTlt t htI⟩, ?_⟩
    rw [← hptc _ (hTu t htI)]
    refine congrArg pt ?_
    change c' t = _
    rw [hval]
    show _ = deck j (value (pt (((I.force : ℝ) : ℂ)*Complex.I)))
    rw [value_pt]
    unfold deck
    push_cast
    ring
  -- the clock of the continued part
  have hgne : ∃ u : 𝕀, g u ≠ g 0 := by
    by_contra h
    push_neg at h
    exact fromStart 1 unitInterval.one_mem one_pos fun t ht => h ⟨t, ht⟩
  have hgL : 0 < Curve.clock (Lib.N5_2.rawOf g) 1 := pos_clock hgcont hgne
  set Φg := Phi (Lib.N5_2.rawOf g) with hΦg
  set G := Curve.ofFun g with hG
  have hGrun : ∀ u : 𝕀, G.run (Φg u) = g u := fun u => Lib.N5_2.run_Phi hgcont hgL u
  have hgR : ∀ u : 𝕀, Lib.N5_2.rawOf g u = g u := Lib.N1_2.ofFun_spec hgcont
  have Φg_const : ∀ u v : 𝕀, u < v → Φg u = Φg v → ∀ t ∈ Icc (u : ℝ) v, g t = g u := by
    intro u v huv h t ht
    have htI : t ∈ 𝕀 := ⟨u.2.1.trans ht.1, ht.2.trans v.2.2⟩
    have := const_of_Phi hgL huv.le h ⟨t, htI⟩ ht.1 ht.2
    rwa [hgR, hgR] at this
  have Φg_pos : ∀ u : 𝕀, (0 : ℝ) < u → (0 : ℝ) < (Φg u : ℝ) := by
    intro u hu
    refine lt_of_le_of_ne (Φg u).2.1 fun h => ?_
    have h1 : Φg 0 = Φg u := by
      rw [hΦg, Phi_zero _ hgL]
      exact Subtype.ext h
    exact fromStart u u.2 hu (Φg_const 0 u hu h1)
  -- the grown stub
  set F : ℝ → Sph := fun u => A1.run (T*u) with hF
  have hFcont : ContinuousOn F 𝕀 := (hAcont.comp (continuous_const.mul continuous_id)).continuousOn
  have hFfin : ∀ u ∈ 𝕀, F u ≠ pole := fun u hu => hfin _ (hTu u hu)
  have hC : A1.part 0 T = Curve.ofFun F := by
    unfold Curve.part
    refine congrArg _ (funext fun x => ?_)
    simp [hF]
  have hFne : ∃ u : 𝕀, F u ≠ F 0 := by
    refine ⟨1, fun h => ?_⟩
    have h1 : c' ((1 : 𝕀) : ℝ) = c' 0 := congrArg value h
    exact one_ne_zero (hc'inj unitInterval.one_mem unitInterval.zero_mem h1)
  have hFL : 0 < Curve.clock (Lib.N5_2.rawOf F) 1 := pos_clock hFcont hFne
  have hGmap : (A1.part 0 T).map (I.logPoint ∘ value) = G := by
    rw [hC]
    set C := Curve.ofFun F with hCd
    have hCcont : ContinuousOn C.run 𝕀 := Lib.N1_2.continuousOn_run C
    set φ : ℝ → ℝ := fun x => (Phi (Lib.N5_2.rawOf F) (projIcc 0 1 zero_le_one x) : ℝ) with hφ
    have hφc : Continuous φ :=
      continuous_subtype_val.comp ((Phi_continuous _).comp continuous_projIcc)
    have hCF : ∀ x (hx : x ∈ 𝕀), C.run (φ x) = F x := by
      intro x hx
      have : φ x = (Phi (Lib.N5_2.rawOf F) ⟨x, hx⟩ : ℝ) := by
        simp only [hφ, projIcc_of_mem zero_le_one hx]
      rw [this]
      exact Lib.N5_2.run_Phi hFcont hFL ⟨x, hx⟩
    have hrange : ∀ x ∈ 𝕀, ∃ u ∈ 𝕀, C.run x = F u := by
      intro x hx
      obtain ⟨u, hu⟩ := Phi_surj _ hFL ⟨x, hx⟩
      refine ⟨u, u.2, ?_⟩
      have h1 := hCF u u.2
      have h2 : φ u = x := by
        simp only [hφ, projIcc_of_mem zero_le_one u.2, Subtype.coe_eta, hu]
      rwa [h2] at h1
    have hcomp : ContinuousOn ((I.logPoint ∘ value) ∘ C.run) 𝕀 := by
      have h1 : ContinuousOn (value ∘ C.run) 𝕀 :=
        continuousOn_value.comp hCcont fun x hx => by
          obtain ⟨u, hu, h⟩ := hrange x hx
          show C.run x ≠ pole
          rw [h]; exact hFfin u hu
      refine hLcont.comp h1 fun x hx => ?_
      obtain ⟨u, hu, h⟩ := hrange x hx
      show value (C.run x) ∈ {w : ℂ | w.re ∈ Icc 0 I.modulus}
      rw [h]; exact hc'K u hu
    show Curve.ofFun ((I.logPoint ∘ value) ∘ C.run) = G
    rw [← Lib.N5_2.ofFun_comp hcomp (φ := φ) (fun u _ => (Phi (Lib.N5_2.rawOf F) _).2) hφc.continuousOn
      (fun x _ y _ hxy => Phi_mono _ (monotone_projIcc zero_le_one hxy))
      (by
        have : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
        simp only [hφ, this, Phi_zero _ hFL]; rfl)
      (by
        have : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
        simp only [hφ, this, Phi_one _ hFL]; rfl)]
    refine Lib.N5_2.ofFun_congr fun x hx => ?_
    show I.logPoint (value (C.run (φ x))) = g x
    rw [hCF x hx]
  have hJstub : J.stub = I.stub.join G := by rw [hstub, hGmap]
  have hfinG : I.stub.finish = G.start := by
    rw [hG, start_ofFun hgcont]
    show I.stub.finish = I.logPoint (c' 0)
    rw [hc'0, htip]
  have hstubne : ¬ ∀ t : 𝕀, I.stub.run t = I.stub.run 0 := by
    intro h
    have h1 : I.stub.trace = {I.stub.run 0} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact h ⟨t, ht⟩
      · rintro _ rfl
        exact ⟨0, unitInterval.zero_mem, rfl⟩
    have h2 : ∀ x ≤ I.time, pt (e.η x) = I.stub.run 0 := by
      intro x hx
      have h3 : pt (e.η x) ∈ I.stub.trace := by
        rw [hse, Lib.N23_1.prefix_trace_eq hgen]
        exact ⟨_, mem_insert_of_mem _ ⟨x, hx, rfl⟩, rfl⟩
      rw [h1] at h3
      exact h3
    refine Lib.N24_5Ray.not_const_eta hgen (show I.time - 1 < I.time by linarith) fun x hx => ?_
    exact pt_inj ((h2 x hx.2).trans (h2 (I.time-1) (by linarith)).symm)
  set H : ℝ → Sph := Lib.N1_1J.joinF I.stub G with hH
  have hHc : Continuous H := Lib.N1_1J.continuous_joinF hfinG
  have hHleft : ∀ t : ℝ, t ≤ 1/2 → H t = I.stub.run (2*t) := fun t ht => by
    simp only [hH, Lib.N1_1J.joinF, if_pos ht]
  have hHright : ∀ t : ℝ, 1/2 ≤ t → H t = G.run (2*t-1) := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · simp only [hH, Lib.N1_1J.joinF, if_neg (not_le.2 h)]
    · rw [hHleft t h.ge, ← h]
      have h1 : (2 : ℝ)*(1/2) = 1 := by norm_num
      have h2 : (2 : ℝ)*(1/2) - 1 = 0 := by norm_num
      rw [h2, h1]; exact hfinG
  have hHne : ∃ u : 𝕀, H u ≠ H 0 := by
    by_contra h
    push_neg at h
    apply hstubne
    intro t
    have h1 := h ⟨(t : ℝ)/2, by linarith [t.2.1], by linarith [t.2.2]⟩
    simp only at h1
    rw [hHleft _ (by linarith [t.2.2]), hHleft 0 (by norm_num), mul_zero, mul_div_cancel₀ _ two_ne_zero] at h1
    exact h1
  have hHL : 0 < Curve.clock (Lib.N5_2.rawOf H) 1 := pos_clock hHc.continuousOn hHne
  set ΦJ := Phi (Lib.N5_2.rawOf H) with hΦJ
  have hJrun : ∀ u : 𝕀, J.stub.run (ΦJ u) = H u := fun u => by
    rw [hJstub, Lib.N1_1J.join_eq]
    exact Lib.N5_2.run_Phi hHc.continuousOn hHL u
  have hHR : ∀ u : 𝕀, Lib.N5_2.rawOf H u = H u := Lib.N1_2.ofFun_spec hHc.continuousOn
  have H_nc : ∀ a b : 𝕀, a < b → (∀ t : ℝ, (a : ℝ) ≤ t → t ≤ b → H t = H a) → False := by
    intro a b hab h
    have hab' : (a : ℝ) < b := hab
    rcases lt_or_ge (a : ℝ) (1/2) with ha | ha
    · set b' := min (b : ℝ) (1/2) with hb'
      have hab2 : (a : ℝ) < b' := lt_min hab' ha
      have hb2 : b' ≤ 1/2 := min_le_right _ _
      refine hstubne (run_const I.stub (a := ⟨2*a, by linarith [a.2.1], by linarith⟩)
        (b := ⟨2*b', by linarith [a.2.1], by linarith⟩) (show (2 : ℝ)*a < 2*b' by linarith) fun t ht1 ht2 => ?_)
      have ht1' : 2*(a : ℝ) ≤ t := ht1
      have ht2' : (t : ℝ) ≤ 2*b' := ht2
      have h1 := h ((t : ℝ)/2) (by linarith) (by linarith [min_le_left (b : ℝ) (1/2)])
      rw [hHleft _ (by linarith), hHleft _ ha.le, mul_div_cancel₀ _ two_ne_zero] at h1
      exact h1
    · have hGc : ∀ t : 𝕀, G.run t = G.run 0 := by
        refine run_const G (a := ⟨2*a-1, by linarith, by linarith [a.2.2]⟩)
          (b := ⟨2*b-1, by linarith, by linarith [b.2.2]⟩) (show 2*(a : ℝ)-1 < 2*b-1 by linarith) fun t ht1 ht2 => ?_
        have ht1' : 2*(a : ℝ)-1 ≤ t := ht1
        have ht2' : (t : ℝ) ≤ 2*b-1 := ht2
        have h1 := h (((t : ℝ)+1)/2) (by linarith) (by linarith)
        rw [hHright _ (by linarith [t.2.1]), hHright _ ha] at h1
        have h2 : 2*(((t : ℝ)+1)/2) - 1 = t := by ring
        rw [h2] at h1
        exact h1
      obtain ⟨u, hu⟩ := hgne
      apply hu
      have h0 : g ((0 : 𝕀) : ℝ) = G.run 0 := by
        rw [← hGrun 0]; exact hGc _
      rw [← hGrun u, hGc]
      exact h0.symm
  have ΦJ_inj : Function.Injective ΦJ := by
    intro a b h
    rcases lt_trichotomy a b with hab | hab | hab
    · refine (H_nc a b hab fun t ht1 ht2 => ?_).elim
      have htI : t ∈ 𝕀 := ⟨a.2.1.trans ht1, ht2.trans b.2.2⟩
      have := const_of_Phi hHL hab.le h ⟨t, htI⟩ ht1 ht2
      rwa [hHR, hHR] at this
    · exact hab
    · refine (H_nc b a hab fun t ht1 ht2 => ?_).elim
      have htI : t ∈ 𝕀 := ⟨b.2.1.trans ht1, ht2.trans a.2.2⟩
      have := const_of_Phi hHL hab.le h.symm ⟨t, htI⟩ ht1 ht2
      rwa [hHR, hHR] at this
  -- the two sides
  set pg : ℝ → ℝ := fun u => (Φg (projIcc 0 1 zero_le_one u) : ℝ) with hpg
  have hpgc : Continuous pg := continuous_subtype_val.comp ((Phi_continuous _).comp continuous_projIcc)
  have hpg0 : pg 0 = 0 := by
    have : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
    simp only [hpg, this, hΦg, Phi_zero _ hgL]; rfl
  have hpg1 : pg 1 = 1 := by
    have : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
    simp only [hpg, this, hΦg, Phi_one _ hgL]; rfl
  have side : ∀ (d : ℝ) (off : ℂ) (mI : ℝ → ℝ), d ≠ I.force → off.re = 0 →
      c' 0 + off = (d : ℂ)*Complex.I →
      (∀ z, I.logPoint (z + off) = I.logPoint z) →
      (∀ t ∈ 𝕀, 0 < t → (c' t).re = 0 → (c' t).im + off.im ∈ uIcc I.force d → False) →
      ContinuousOn mI (uIcc I.force d) → mI d = 1 →
      (∀ y ∈ uIcc I.force d, mI y ∈ Icc (0 : ℝ) 1 ∧ I.logPoint (y*Complex.I) = I.stub.run (mI y)) →
      MonotoneOn (fun τ => mI (I.force + τ*(d - I.force))) 𝕀 →
      ∃ Z a : ℝ → ℂ × ℝ, (∀ τ, (a τ).1 = 0) ∧
        (∀ τ, τ ≤ 1 → (Z τ).1 = ((I.force + τ*(d - I.force) : ℝ) : ℂ)*Complex.I ∧
          (a τ).2 = mI (I.force + τ*(d - I.force))/2) ∧
        (∀ τ, 1 < τ → (Z τ).1 = c' (τ-1) + off ∧ (a τ).2 = (1 + pg (τ-1))/2) ∧
        ContinuousOn (fun τ => (Z τ).1) (Icc 0 2) ∧ InjOn (fun τ => (Z τ).1) (Icc 0 2) ∧
        ContinuousOn (fun τ => (a τ).2) (Icc 0 2) ∧ MonotoneOn (fun τ => (a τ).2) (Icc 0 2) ∧
        (a 2).2 = 1 ∧ (∀ τ ∈ Icc (0 : ℝ) 2, (a τ).2 ∈ Icc (0 : ℝ) 1 ∧
          I.logPoint (Z τ).1 = H (a τ).2) := by
    intro d off mI hd hoff hjoin hper hfree hmc hmd hmv hmono
    set h : ℝ → ℝ := fun τ => I.force + τ*(d - I.force) with hh
    set Z : ℝ → ℂ := fun τ => if τ ≤ 1 then (h τ : ℂ)*Complex.I else c' (τ-1) + off with hZ
    set a : ℝ → ℝ := fun τ => if τ ≤ 1 then mI (h τ)/2 else (1 + pg (τ-1))/2 with ha
    have hhm : ∀ τ ∈ 𝕀, h τ ∈ uIcc I.force d := by
      intro τ hτ
      rcases le_total I.force d with hfd' | hfd'
      · rw [uIcc_of_le hfd']
        have h1 := mul_nonneg hτ.1 (sub_nonneg.2 hfd')
        have h2 := mul_le_of_le_one_left (sub_nonneg.2 hfd') hτ.2
        exact ⟨by simp only [hh]; linarith, by simp only [hh]; linarith⟩
      · rw [uIcc_of_ge hfd']
        have h1 := mul_nonneg hτ.1 (sub_nonneg.2 hfd')
        have h2 := mul_le_of_le_one_left (sub_nonneg.2 hfd') hτ.2
        exact ⟨by simp only [hh]; linarith, by simp only [hh]; linarith⟩
    have hZ1 : ∀ τ, τ ≤ 1 → Z τ = (h τ : ℂ)*Complex.I := fun τ hτ => if_pos hτ
    have hZ2 : ∀ τ, 1 < τ → Z τ = c' (τ-1) + off := fun τ hτ => if_neg (not_le.2 hτ)
    have ha1 : ∀ τ, τ ≤ 1 → a τ = mI (h τ)/2 := fun τ hτ => if_pos hτ
    have ha2 : ∀ τ, 1 < τ → a τ = (1 + pg (τ-1))/2 := fun τ hτ => if_neg (not_le.2 hτ)
    have hsh : ∀ τ ∈ Icc (0 : ℝ) 2, 1 < τ → τ - 1 ∈ 𝕀 := fun τ hτ h1 =>
      ⟨by linarith, by linarith [hτ.2]⟩
    have hfront : ∀ τ ∈ Icc (0 : ℝ) 2 ∩ frontier {τ : ℝ | τ ≤ 1}, τ = 1 := fun τ hτ => by
      have h1 : frontier {τ : ℝ | τ ≤ 1} = {1} := frontier_Iic
      rw [h1] at hτ
      exact hτ.2
    have hin : ∀ τ ∈ Icc (0 : ℝ) 2 ∩ closure {τ : ℝ | τ ≤ 1}, τ ∈ 𝕀 := fun τ hτ => by
      have h1 : closure {τ : ℝ | τ ≤ 1} = Iic 1 := closure_Iic 1
      rw [h1] at hτ
      exact ⟨hτ.1.1, hτ.2⟩
    have hout : MapsTo (fun τ : ℝ => τ - 1) (Icc 0 2 ∩ closure {τ : ℝ | ¬ τ ≤ 1}) 𝕀 := fun τ hτ => by
      have h1 : {τ : ℝ | ¬ τ ≤ 1} = Ioi 1 := by ext x; simp
      rw [h1, closure_Ioi] at hτ
      have h2 : (1 : ℝ) ≤ τ := hτ.2
      exact ⟨by linarith, by linarith [hτ.1.2]⟩
    have hhc : Continuous h := continuous_const.add (continuous_id.mul continuous_const)
    have h11 : h 1 = d := by simp only [hh]; ring
    have hZc : ContinuousOn Z (Icc 0 2) := by
      refine ContinuousOn.if (fun τ hτ => ?_) ?_ ?_
      · rw [hfront τ hτ, h11, sub_self, hjoin]
      · exact ((Complex.continuous_ofReal.comp hhc).mul continuous_const).continuousOn
      · exact (hc'cont.comp (continuous_id.sub continuous_const).continuousOn hout).add continuousOn_const
    have hac : ContinuousOn a (Icc 0 2) := by
      refine ContinuousOn.if (fun τ hτ => ?_) ?_ ?_
      · rw [hfront τ hτ, h11, sub_self, hmd, hpg0, add_zero]
      · exact (hmc.comp hhc.continuousOn fun τ hτ => hhm τ (hin τ hτ)).div_const _
      · exact ((continuous_const.add (hpgc.comp (continuous_id.sub continuous_const))).div_const _).continuousOn
    have mixed : ∀ τ ∈ Icc (0 : ℝ) 2, τ ≤ 1 → ∀ τ' ∈ Icc (0 : ℝ) 2, 1 < τ' → Z τ ≠ Z τ' := by
      intro τ hτ h1 τ' hτ' h2 heq
      rw [hZ1 τ h1, hZ2 τ' h2] at heq
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      simp [hoff] at hre him
      refine hfree (τ'-1) (hsh τ' hτ' h2) (by linarith) hre.symm ?_
      rw [← him]
      exact hhm τ ⟨hτ.1, h1⟩
    have hZi : InjOn Z (Icc 0 2) := by
      intro τ hτ τ' hτ' heq
      rcases le_or_gt τ 1 with h1 | h1 <;> rcases le_or_gt τ' 1 with h2 | h2
      · rw [hZ1 τ h1, hZ1 τ' h2] at heq
        have h3 := congrArg Complex.im heq
        simp [hh] at h3
        rcases h3 with h3 | h3
        · exact h3
        · exact absurd (sub_eq_zero.1 h3) hd
      · exact (mixed τ hτ h1 τ' hτ' h2 heq).elim
      · exact (mixed τ' hτ' h2 τ hτ h1 heq.symm).elim
      · rw [hZ2 τ h1, hZ2 τ' h2] at heq
        have h3 := hc'inj (hsh τ hτ h1) (hsh τ' hτ' h2) (add_right_cancel heq)
        linarith
    have hm01 : ∀ τ ∈ 𝕀, mI (h τ) ∈ Icc (0 : ℝ) 1 := fun τ hτ => (hmv _ (hhm τ hτ)).1
    have hpg01 : ∀ u, pg u ∈ Icc (0 : ℝ) 1 := fun u => (Φg _).2
    have hpgm : Monotone pg := fun x y hxy => Phi_mono _ (monotone_projIcc zero_le_one hxy)
    have ham : MonotoneOn a (Icc 0 2) := by
      intro τ hτ τ' hτ' hle
      rcases le_or_gt τ' 1 with h2 | h2
      · have h1 := hle.trans h2
        rw [ha1 τ h1, ha1 τ' h2]
        have := hmono (show τ ∈ 𝕀 from ⟨hτ.1, h1⟩) (show τ' ∈ 𝕀 from ⟨hτ'.1, h2⟩) hle
        simp only at this
        simp only [hh]
        linarith
      · rcases le_or_gt τ 1 with h1 | h1
        · rw [ha1 τ h1, ha2 τ' h2]
          have := (hm01 τ ⟨hτ.1, h1⟩).2
          have := (hpg01 (τ'-1)).1
          linarith
        · rw [ha2 τ h1, ha2 τ' h2]
          have := hpgm (show τ - 1 ≤ τ' - 1 by linarith)
          linarith
    have ha22 : a 2 = 1 := by
      rw [ha2 2 one_lt_two, show (2 : ℝ) - 1 = 1 by norm_num, hpg1]; norm_num
    refine ⟨fun τ => (Z τ, 0), fun τ => (0, a τ), fun _ => rfl, fun τ hτ => ⟨hZ1 τ hτ, ha1 τ hτ⟩,
      fun τ hτ => ⟨hZ2 τ hτ, ha2 τ hτ⟩, hZc, hZi, hac, ham, ha22, fun τ hτ => ?_⟩
    show a τ ∈ Icc (0 : ℝ) 1 ∧ I.logPoint (Z τ) = H (a τ)
    rcases le_or_gt τ 1 with h1 | h1
    · have hτ1 : τ ∈ 𝕀 := ⟨hτ.1, h1⟩
      have h3 := hm01 τ hτ1
      rw [ha1 τ h1, hZ1 τ h1]
      refine ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, ?_⟩
      rw [(hmv _ (hhm τ hτ1)).2, hHleft _ (by linarith [h3.2]), mul_div_cancel₀ _ two_ne_zero]
    · have hu := hsh τ hτ h1
      have h3 := hpg01 (τ-1)
      rw [ha2 τ h1, hZ2 τ h1]
      refine ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, ?_⟩
      rw [hper, hHright _ (by linarith [h3.1])]
      have h4 : 2*((1 + pg (τ-1))/2) - 1 = pg (τ-1) := by ring
      have h5 : pg (τ-1) = (Φg ⟨τ-1, hu⟩ : ℝ) := by simp only [hpg, projIcc_of_mem zero_le_one hu]
      rw [h4, h5, hGrun]
  -- the old mark
  obtain ⟨mI1, mI2, ⟨m1c, m1a, m1d, m1v⟩, ⟨m2c, m2m, m2d, m2v⟩, mne⟩ := hS
  have e1 : uIcc I.force I.driver = Icc I.driver I.force := uIcc_of_ge hsep1.le
  have e2 : uIcc I.force (I.driver+fullTurn) = Icc I.force (I.driver+fullTurn) := uIcc_of_le hsep2.le
  obtain ⟨Z1, a1, -, Z1le, Z1gt, Z1c, Z1i, a1c, a1m, a12, a1v⟩ :=
    side I.driver 0 mI1 hsep1.ne (by simp) (by rw [add_zero, hc'0]) (fun z => by rw [add_zero])
      (fun t ht ht0 hre him => by
        rw [Complex.zero_im, add_zero, e1] at him
        exact window t ht ht0 hre ⟨by linarith [him.1], him.2⟩)
      (e1 ▸ m1c) m1d (e1 ▸ m1v) (fun τ hτ τ' hτ' hle => by
        have hmem : ∀ x ∈ 𝕀, I.force + x*(I.driver - I.force) ∈ Icc I.driver I.force := by
          intro x hx
          have h1 := mul_nonneg hx.1 (sub_nonneg.2 hsep1.le)
          have h2 := mul_le_of_le_one_left (sub_nonneg.2 hsep1.le) hx.2
          exact ⟨by nlinarith, by nlinarith⟩
        exact m1a (hmem τ' hτ') (hmem τ hτ) (by nlinarith))
  obtain ⟨Z2, a2, -, Z2le, Z2gt, Z2c, Z2i, a2c, a2m, a22, a2v⟩ :=
    side (I.driver+fullTurn) (fullTurn*Complex.I) mI2 hsep2.ne' (by simp)
      (by rw [hc'0]; push_cast; ring) (logPoint_period I)
      (fun t ht ht0 hre him => by
        rw [show (fullTurn*Complex.I : ℂ).im = fullTurn by simp, e2] at him
        exact window t ht ht0 hre ⟨by linarith [him.1], by linarith [him.2]⟩)
      (e2 ▸ m2c) m2d (e2 ▸ m2v) (fun τ hτ τ' hτ' hle => by
        have hmem : ∀ x ∈ 𝕀, I.force + x*(I.driver+fullTurn - I.force) ∈ Icc I.force (I.driver+fullTurn) := by
          intro x hx
          have h1 := mul_nonneg hx.1 (sub_nonneg.2 hsep2.le)
          have h2 := mul_le_of_le_one_left (sub_nonneg.2 hsep2.le) hx.2
          exact ⟨by nlinarith, by nlinarith⟩
        exact m2m (hmem τ hτ) (hmem τ' hτ') (by nlinarith))
  -- the finish of the continued part
  have hfinish : value (A1.part 0 T).finish = c' 1 := by
    rw [hC, finish_of hFcont]
  -- the boundary values
  set E : ℝ → ℂ := fun y => extendFrom J.openStrip Φ ((y : ℂ)*Complex.I) with hE
  have hclJ : ∀ y : ℝ, (y : ℂ)*Complex.I ∈ closure J.openStrip := by
    intro y
    have h1 : closure J.openStrip = {w : ℂ | w.re ∈ Icc 0 J.modulus} := closure_strip _ hm'
    rw [h1]
    exact ⟨by simp, by simpa using hm'.le⟩
  have hne : ∀ y : ℝ, (𝓝[J.openStrip] ((y : ℂ)*Complex.I)).NeBot := fun y =>
    mem_closure_iff_nhdsWithin_neBot.1 (hclJ y)
  have hlim : ∀ y ∈ Icc J.driver (J.driver+fullTurn), ∃ z, Tendsto Φ (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 z) := by
    intro y hy
    rcases le_total y J.force with h | h
    · obtain ⟨z, -, hz⟩ := hfirst y ⟨hy.1, h⟩
      exact ⟨z, hz⟩
    · obtain ⟨z, -, hz⟩ := hsecond y ⟨h, hy.2⟩
      exact ⟨z, hz⟩
  have hEeq : ∀ y z, Tendsto Φ (𝓝[J.openStrip] ((y : ℝ)*Complex.I)) (𝓝 z) → E y = z := fun y z h =>
    extendFrom_eq (hclJ y) h
  have hEt : ∀ y ∈ Icc J.driver (J.driver+fullTurn), Tendsto Φ (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (E y)) := by
    intro y hy
    obtain ⟨z, hz⟩ := hlim y hy
    rwa [hEeq y z hz]
  have hEc : ContinuousOn E (Icc J.driver (J.driver+fullTurn)) := by
    have h1 : ContinuousOn (extendFrom J.openStrip Φ)
        ((fun y : ℝ => (y : ℂ)*Complex.I) '' Icc J.driver (J.driver+fullTurn)) :=
      continuousOn_extendFrom (by rintro _ ⟨y, -, rfl⟩; exact hclJ y)
        (by rintro _ ⟨y, hy, rfl⟩; exact hlim y hy)
    exact h1.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) (mapsTo_image _ _)
  -- the traces of the two pieces
  have hCtrace : (A1.part 0 T).trace = F '' 𝕀 := by
    rw [hC]; exact Lib.N30_2Trace.trace_ofFun hFcont
  have hline : ∀ x y : ℝ, ∀ f : ℂ → ℂ, Continuous f → Continuous (atInfinity f) → ∀ B : Curve,
      ((linePiece x y).map (atInfinity f)).finish = B.start →
      ∀ z, pt z ∈ (((linePiece x y).map (atInfinity f)).join B).trace →
        (∃ t ∈ 𝕀, pt z = atInfinity f (pt (x + t*(y-x) : ℝ))) ∨ pt z ∈ B.trace := by
    intro x y f _ hf B hfin z hz
    rcases trace_join_sub hfin hz with hz | hz
    · refine Or.inl ?_
      have hr : Continuous fun t : ℝ => realPt (x + t*(y-x)) :=
        OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_id.mul continuous_const)))
      rw [Lib.N30_2Trace.trace_map _ hf] at hz
      unfold linePiece at hz
      rw [Lib.N30_2Trace.trace_ofFun hr.continuousOn] at hz
      obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := hz
      exact ⟨t, ht, h.symm⟩
    · exact Or.inr hz
  have hmulI : Continuous (atInfinity fun z : ℂ => z*Complex.I) :=
    (Homeomorph.onePointCongr (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero)).continuous
  have hmc : Continuous fun z : ℂ => z*Complex.I := continuous_id.mul continuous_const
  have hdeckc : Continuous (atInfinity (deck 1)) :=
    (Homeomorph.onePointCongr (Homeomorph.addRight (fullTurn*((1 : ℤ) : ℂ)*Complex.I))).continuous
  have hlfin : ∀ x y : ℝ, ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = pt ((y : ℂ)*Complex.I) := by
    intro x y
    have hr : Continuous fun t : ℝ => realPt (x + t*(y-x)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))
    have h1 : Continuous (atInfinity (fun z : ℂ => z*Complex.I) ∘ (linePiece x y).run) :=
      hmulI.comp (Lib.N17_2Window.continuous_run _)
    show (Curve.ofFun _).finish = _
    rw [finish_of h1.continuousOn]
    show atInfinity (fun z => z*Complex.I) (linePiece x y).finish = _
    unfold linePiece
    rw [finish_of hr.continuousOn]
    have h2 : x + 1*(y-x) = y := by ring
    rw [h2]; rfl
  have hA0 : (A1.part 0 T).start = pt ((I.driver : ℂ)*Complex.I) := by
    rw [hC, start_ofFun hFcont]
    show A1.run (T*0) = _
    rw [mul_zero]; exact hstart'
  have hshift : (AnnularCut.liftShift (A1.part 0 T) 1).start = pt (((I.driver+fullTurn : ℝ) : ℂ)*Complex.I) ∧
      (AnnularCut.liftShift (A1.part 0 T) 1).trace = atInfinity (deck 1) '' (A1.part 0 T).trace := by
    refine ⟨?_, Lib.N30_2Trace.trace_map _ hdeckc⟩
    have h1 : Continuous (atInfinity (deck 1) ∘ (A1.part 0 T).run) :=
      hdeckc.comp (Lib.N17_2Window.continuous_run _)
    show (Curve.ofFun _).start = _
    rw [start_ofFun h1.continuousOn]
    show atInfinity (deck 1) (A1.part 0 T).start = _
    rw [hA0]
    refine congrArg pt ?_
    unfold deck
    push_cast
    ring
  have img1 : ∀ y ∈ Icc J.driver J.force, ∃ τ ∈ Icc (0 : ℝ) 2, (Z1 τ).1 = E y := by
    intro y hy
    obtain ⟨z, hz, hzt⟩ := hfirst y hy
    rw [hEeq y z hzt]
    have hz' : pt z ∈ (((linePiece I.force I.driver).map (atInfinity fun z => z*Complex.I)).join
        (A1.part 0 T)).trace := hz
    rcases hline _ _ (fun z : ℂ => z*Complex.I) hmc hmulI _ (by rw [hlfin, hA0]) z hz' with
      ⟨t, ht, h⟩ | h
    · refine ⟨t, ⟨ht.1, ht.2.trans one_le_two⟩, ?_⟩
      rw [(Z1le t ht.2).1]
      exact (pt_inj (h.trans rfl)).symm
    · rw [hCtrace] at h
      obtain ⟨u, hu, h⟩ := h
      have hz2 : z = c' u := by
        refine pt_inj ?_
        rw [← h]
        exact (hptc _ (hTu u hu)).symm
      rcases hu.1.lt_or_eq with h0 | h0
      · refine ⟨u+1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        rw [(Z1gt (u+1) (by linarith)).1, add_zero, add_sub_cancel_right, hz2]
      · refine ⟨1, ⟨zero_le_one, one_le_two⟩, ?_⟩
        rw [(Z1le 1 le_rfl).1, hz2, ← h0, hc'0]
        congr 2
        ring
  have img2 : ∀ y ∈ Icc J.force (J.driver+fullTurn), ∃ τ ∈ Icc (0 : ℝ) 2, (Z2 τ).1 = E y := by
    intro y hy
    obtain ⟨z, hz, hzt⟩ := hsecond y hy
    rw [hEeq y z hzt]
    have hz' : pt z ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity fun z => z*Complex.I)).join
        (AnnularCut.liftShift (A1.part 0 T) 1)).trace := hz
    rcases hline _ _ (fun z : ℂ => z*Complex.I) hmc hmulI _ (by rw [hlfin, hshift.1]) z hz' with
      ⟨t, ht, h⟩ | h
    · refine ⟨t, ⟨ht.1, ht.2.trans one_le_two⟩, ?_⟩
      rw [(Z2le t ht.2).1]
      exact (pt_inj (h.trans rfl)).symm
    · rw [hshift.2, hCtrace] at h
      obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := h
      have hz2 : z = c' u + fullTurn*Complex.I := by
        refine pt_inj ?_
        rw [← h]
        show atInfinity (deck 1) (A1.run (T*u)) = _
        rw [← hptc _ (hTu u hu)]
        refine congrArg pt ?_
        unfold deck
        push_cast
        ring
      rcases hu.1.lt_or_eq with h0 | h0
      · refine ⟨u+1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        rw [(Z2gt (u+1) (by linarith)).1, add_sub_cancel_right, hz2]
      · refine ⟨1, ⟨zero_le_one, one_le_two⟩, ?_⟩
        rw [(Z2le 1 le_rfl).1, hz2, ← h0, hc'0, one_mul]
        push_cast
        ring
  set p1 : ℝ → ℝ := fun y => Function.invFunOn (fun τ => (Z1 τ).1) (Icc 0 2) (E y) with hp1
  set p2 : ℝ → ℝ := fun y => Function.invFunOn (fun τ => (Z2 τ).1) (Icc 0 2) (E y) with hp2
  have p1s : ∀ y ∈ Icc J.driver J.force, p1 y ∈ Icc (0 : ℝ) 2 ∧ (Z1 (p1 y)).1 = E y := fun y hy =>
    ⟨Function.invFunOn_mem (img1 y hy), Function.invFunOn_eq (f := fun τ => (Z1 τ).1) (img1 y hy)⟩
  have p2s : ∀ y ∈ Icc J.force (J.driver+fullTurn), p2 y ∈ Icc (0 : ℝ) 2 ∧ (Z2 (p2 y)).1 = E y := fun y hy =>
    ⟨Function.invFunOn_mem (img2 y hy), Function.invFunOn_eq (f := fun τ => (Z2 τ).1) (img2 y hy)⟩
  have sub1 : Icc J.driver J.force ⊆ Icc J.driver (J.driver+fullTurn) := Icc_subset_Icc_right hfd2
  have sub2 : Icc J.force (J.driver+fullTurn) ⊆ Icc J.driver (J.driver+fullTurn) := Icc_subset_Icc_left hfd1
  have p1c : ContinuousOn p1 (Icc J.driver J.force) :=
    contOn_of_inj isCompact_Icc Z1c Z1i (fun y hy => (p1s y hy).1)
      ((hEc.mono sub1).congr fun y hy => (p1s y hy).2)
  have p2c : ContinuousOn p2 (Icc J.force (J.driver+fullTurn)) :=
    contOn_of_inj isCompact_Icc Z2c Z2i (fun y hy => (p2s y hy).1)
      ((hEc.mono sub2).congr fun y hy => (p2s y hy).2)
  have p1i : InjOn p1 (Icc J.driver J.force) := by
    intro y hy y' hy' h
    have hEq : E y = E y' := by rw [← (p1s y hy).2, ← (p1s y' hy').2, h]
    exact honce _ _ (Or.inl ⟨rfl, rfl⟩) y hy y' hy' (E y) (hEt y (sub1 hy)) (hEq ▸ hEt y' (sub1 hy'))
  have p2i : InjOn p2 (Icc J.force (J.driver+fullTurn)) := by
    intro y hy y' hy' h
    have hEq : E y = E y' := by rw [← (p2s y hy).2, ← (p2s y' hy').2, h]
    exact honce _ _ (Or.inr ⟨rfl, rfl⟩) y hy y' hy' (E y) (hEt y (sub2 hy)) (hEq ▸ hEt y' (sub2 hy'))
  have two : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨zero_le_two, le_rfl⟩
  have Z12 : (Z1 2).1 = c' 1 := by
    rw [(Z1gt 2 one_lt_two).1, add_zero]; norm_num
  have Z22 : (Z2 2).1 = c' 1 + fullTurn*Complex.I := by
    rw [(Z2gt 2 one_lt_two).1]; norm_num
  have hmemd : J.driver ∈ Icc J.driver J.force := ⟨le_rfl, hfd1⟩
  have hmemd' : J.driver + fullTurn ∈ Icc J.force (J.driver+fullTurn) := ⟨hfd2, le_rfl⟩
  have hEd : E J.driver = c' 1 := by
    rw [← hfinish]
    exact hEeq _ _ htipΦ
  have p1d : p1 J.driver = 2 :=
    Z1i (p1s _ hmemd).1 two (((p1s _ hmemd).2.trans hEd).trans Z12.symm)
  have hEd' : E (J.driver+fullTurn) = c' 1 + fullTurn*Complex.I := by
    refine hEeq _ _ ?_
    have hmap : Tendsto (fun w : ℂ => w - fullTurn*Complex.I)
        (𝓝[J.openStrip] (((J.driver+fullTurn : ℝ) : ℂ)*Complex.I))
        (𝓝[J.openStrip] ((J.driver : ℂ)*Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : ((J.driver+fullTurn : ℝ) : ℂ)*Complex.I - fullTurn*Complex.I = (J.driver : ℂ)*Complex.I := by
          push_cast; ring
        rw [← h1]
        exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        show (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus
        have e : (w - fullTurn*Complex.I).re = w.re := by simp
        rw [e]; exact hw
    have h1 := (htipΦ.comp hmap).add_const (fullTurn*Complex.I)
    rw [hfinish] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - fullTurn*Complex.I ∈ J.openStrip := by
      show (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus
      have e : (w - fullTurn*Complex.I).re = w.re := by simp
      rw [e]; exact hw
    have h2 := hturn _ hw'
    rw [sub_add_cancel] at h2
    exact h2.symm
  have p2d : p2 (J.driver+fullTurn) = 2 :=
    Z2i (p2s _ hmemd').1 two (((p2s _ hmemd').2.trans hEd').trans Z22.symm)
  have p1a : AntitoneOn p1 (Icc J.driver J.force) := by
    refine (ContinuousOn.strictAntiOn_of_injOn_Icc hfd1 ?_ p1c p1i).antitoneOn
    rw [p1d]; exact (p1s _ ⟨hfd1, le_rfl⟩).1.2
  have p2m : MonotoneOn p2 (Icc J.force (J.driver+fullTurn)) := by
    refine (ContinuousOn.strictMonoOn_of_injOn_Icc hfd2 ?_ p2c p2i).monotoneOn
    rw [p2d]; exact (p2s _ ⟨le_rfl, hfd2⟩).1.2
  -- the edge of the grown cut
  have hedge : ∀ y ∈ Icc J.driver (J.driver+fullTurn), J.logPoint (y*Complex.I) = I.logPoint (E y) := by
    intro y hy
    have := hne y
    have hL' := logPoint_cont J hm' hExt'
    have hy0 : (y : ℂ)*Complex.I ∈ {w : ℂ | w.re ∈ Icc 0 J.modulus} := ⟨by simp, by simpa using hm'.le⟩
    have t1 : Tendsto J.logPoint (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (J.logPoint ((y : ℂ)*Complex.I))) :=
      (hL' _ hy0).mono_left (nhdsWithin_mono _ fun w hw => Ioo_subset_Icc_self hw)
    have hEy : E y ∈ {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
      rw [← closure_strip _ hm]
      refine mem_closure_of_tendsto (hEt y hy) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hmapΦ w hw).1
    have t2 : Tendsto (I.logPoint ∘ Φ) (𝓝[J.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (I.logPoint (E y))) := by
      refine (hLcont _ hEy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hEt y hy, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with w hw using Ioo_subset_Icc_self (hmapΦ w hw).1
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw using (hmapΦ w hw).2
  -- the new mark
  set q : ℝ → ℝ := fun x => (ΦJ (projIcc 0 1 zero_le_one x) : ℝ) with hq
  have hqc : Continuous q := continuous_subtype_val.comp ((Phi_continuous _).comp continuous_projIcc)
  have hqm : Monotone q := fun x y hxy => Phi_mono _ (monotone_projIcc zero_le_one hxy)
  have hq01 : ∀ x, q x ∈ Icc (0 : ℝ) 1 := fun x => (ΦJ _).2
  have hq1 : q 1 = 1 := by
    have : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right zero_le_one
    simp only [hq, this, hΦJ, Phi_one _ hHL]; rfl
  have hq0 : q 0 = 0 := by
    have : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
    simp only [hq, this, hΦJ, Phi_zero _ hHL]; rfl
  have hqrun : ∀ x ∈ 𝕀, J.stub.run (q x) = H x := by
    intro x hx
    have : q x = (ΦJ ⟨x, hx⟩ : ℝ) := by simp only [hq, projIcc_of_mem zero_le_one hx]
    rw [this]; exact hJrun _
  have hqinj : ∀ x ∈ 𝕀, ∀ x' ∈ 𝕀, q x = q x' → x = x' := by
    intro x hx x' hx' h
    have h1 : ΦJ ⟨x, hx⟩ = ΦJ ⟨x', hx'⟩ := by
      refine Subtype.ext ?_
      simpa only [hq, projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hx'] using h
    exact congrArg Subtype.val (ΦJ_inj h1)
  refine ⟨fun y => q (a1 (p1 y)).2, fun y => q (a2 (p2 y)).2, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hqc.comp_continuousOn (a1c.comp p1c fun y hy => (p1s y hy).1)
  · intro y hy y' hy' h
    exact hqm (a1m (p1s y' hy').1 (p1s y hy).1 (p1a hy hy' h))
  · show q (a1 (p1 J.driver)).2 = 1
    rw [p1d, a12, hq1]
  · intro y hy
    refine ⟨hq01 _, ?_⟩
    have h1 := a1v _ (p1s y hy).1
    rw [hqrun _ h1.1, ← h1.2, (p1s y hy).2]
    exact hedge y (sub1 hy)
  · exact hqc.comp_continuousOn (a2c.comp p2c fun y hy => (p2s y hy).1)
  · intro y hy y' hy' h
    exact hqm (a2m (p2s y hy).1 (p2s y' hy').1 (p2m hy hy' h))
  · show q (a2 (p2 (J.driver+fullTurn))).2 = 1
    rw [p2d, a22, hq1]
  · intro y hy
    refine ⟨hq01 _, ?_⟩
    have h1 := a2v _ (p2s y hy).1
    rw [hqrun _ h1.1, ← h1.2, (p2s y hy).2]
    exact hedge y (sub2 hy)
  · show q (a1 (p1 J.force)).2 ≠ q (a2 (p2 J.force)).2 ∨
      (q (a1 (p1 J.force)).2 = 0 ∧ q (a2 (p2 J.force)).2 = 0)
    by_cases heq : q (a1 (p1 J.force)).2 = q (a2 (p2 J.force)).2
    swap
    · exact Or.inl heq
    refine Or.inr ?_
    have hf1 : J.force ∈ Icc J.driver J.force := ⟨hfd1, le_rfl⟩
    have hf2 : J.force ∈ Icc J.force (J.driver+fullTurn) := ⟨le_rfl, hfd2⟩
    obtain ⟨t1m, t1Z⟩ := p1s _ hf1
    obtain ⟨t2m, t2Z⟩ := p2s _ hf2
    have ZZ : (Z1 (p1 J.force)).1 = (Z2 (p2 J.force)).1 := t1Z.trans t2Z.symm
    have aa : (a1 (p1 J.force)).2 = (a2 (p2 J.force)).2 := hqinj _ (a1v _ t1m).1 _ (a2v _ t2m).1 heq
    set t1 := p1 J.force with ht1
    set t2 := p2 J.force with ht2
    have key : (a1 t1).2 = 0 := by
      rcases le_or_gt t1 1 with h1 | h1 <;> rcases le_or_gt t2 1 with h2 | h2
      · rw [(Z1le _ h1).1, (Z2le _ h2).1] at ZZ
        have h3 := congrArg Complex.im ZZ
        simp only [Complex.mul_I_im, Complex.ofReal_re] at h3
        have h4 : t1*(I.driver - I.force) = 0 ∧ t2*(I.driver+fullTurn - I.force) = 0 := by
          have h5 := mul_nonneg t1m.1 (sub_nonneg.2 hsep1.le)
          have h6 := mul_nonneg t2m.1 (sub_nonneg.2 hsep2.le)
          constructor <;> linarith only [h3, h5, h6]
        have h7 : t1 = 0 := (mul_eq_zero.1 h4.1).resolve_right (sub_ne_zero.2 hsep1.ne)
        have h8 : t2 = 0 := (mul_eq_zero.1 h4.2).resolve_right (sub_ne_zero.2 hsep2.ne')
        have e3 : (a1 t1).2 = mI1 I.force/2 := by
          rw [(Z1le _ h1).2, h7, zero_mul, add_zero]
        have e4 : (a2 t2).2 = mI2 I.force/2 := by
          rw [(Z2le _ h2).2, h8, zero_mul, add_zero]
        rcases mne with h9 | ⟨h9, -⟩
        · rw [e3, e4] at aa
          exact absurd (by linarith : mI1 I.force = mI2 I.force) h9
        · rw [e3, h9, zero_div]
      · exfalso
        have h3 : (a1 t1).2 ≤ 1/2 := by
          rw [(Z1le _ h1).2]
          have hmem : I.force + t1*(I.driver - I.force) ∈ Icc I.driver I.force := by
            have h5 := mul_nonneg t1m.1 (sub_nonneg.2 hsep1.le)
            have h6 := mul_le_of_le_one_left (sub_nonneg.2 hsep1.le) h1
            exact ⟨by nlinarith, by nlinarith⟩
          linarith [(m1v _ hmem).1.2]
        have hu : t2 - 1 ∈ 𝕀 := ⟨by linarith, by linarith [t2m.2]⟩
        have h4 : 0 < pg (t2-1) := by
          have := Φg_pos ⟨t2-1, hu⟩ (show (0 : ℝ) < t2-1 by linarith)
          simpa only [hpg, projIcc_of_mem zero_le_one hu] using this
        rw [(Z2gt _ h2).2] at aa
        linarith
      · exfalso
        have h3 : (a2 t2).2 ≤ 1/2 := by
          rw [(Z2le _ h2).2]
          have hmem : I.force + t2*(I.driver+fullTurn - I.force) ∈ Icc I.force (I.driver+fullTurn) := by
            have h5 := mul_nonneg t2m.1 (sub_nonneg.2 hsep2.le)
            have h6 := mul_le_of_le_one_left (sub_nonneg.2 hsep2.le) h2
            exact ⟨by nlinarith, by nlinarith⟩
          linarith [(m2v _ hmem).1.2]
        have hu : t1 - 1 ∈ 𝕀 := ⟨by linarith, by linarith [t1m.2]⟩
        have h4 : 0 < pg (t1-1) := by
          have := Φg_pos ⟨t1-1, hu⟩ (show (0 : ℝ) < t1-1 by linarith)
          simpa only [hpg, projIcc_of_mem zero_le_one hu] using this
        rw [(Z1gt _ h1).2] at aa
        linarith
      · exfalso
        have hu : t1 - 1 ∈ 𝕀 := ⟨by linarith, by linarith [t1m.2]⟩
        have hv : t2 - 1 ∈ 𝕀 := ⟨by linarith, by linarith [t2m.2]⟩
        rw [(Z1gt _ h1).2, (Z2gt _ h2).2] at aa
        rw [(Z1gt _ h1).1, (Z2gt _ h2).1, add_zero] at ZZ
        have hΦeq : Φg ⟨t1-1, hu⟩ = Φg ⟨t2-1, hv⟩ := by
          refine Subtype.ext ?_
          have : pg (t1-1) = pg (t2-1) := by linarith
          simpa only [hpg, projIcc_of_mem zero_le_one hu, projIcc_of_mem zero_le_one hv] using this
        have him := congrArg Complex.im ZZ
        have h9 : (fullTurn*Complex.I : ℂ).im = fullTurn := by simp
        rw [Complex.add_im, h9] at him
        rcases lt_trichotomy (t1-1) (t2-1) with h | h | h
        · refine fullTurnBase _ hu _ hv h (Φg_const ⟨_, hu⟩ ⟨_, hv⟩ h hΦeq) ?_
          rw [him, add_sub_cancel_left, abs_of_pos h2π]
        · rw [h] at him
          linarith
        · refine fullTurnBase _ hv _ hu h (Φg_const ⟨_, hv⟩ ⟨_, hu⟩ h hΦeq.symm) ?_
          rw [him, sub_add_cancel_left, abs_neg, abs_of_pos h2π]
    have k2 : (a2 t2).2 = 0 := aa ▸ key
    exact ⟨by rw [key, hq0], by rw [k2, hq0]⟩

#print axioms grown_stubMark

end IGBlueprint.GrownStub

end
end Grown

/-!
# `OneTurn`: one turn of the grown annulus is one turn of the old one

The grown cut's own map, read in the ring of the old cut, is a ring map of `disc \ hull` (`QGrown.piece_region` gives the
region, the author `piece_ring`, `piece_lift` and `piece_map` give a lift with `Φ₀ (w + 2πi) = Φ₀ w + 2πi` and
`I.logPoint ∘ Φ₀ = J.logPoint`). Any other reading `Φ` differs from `Φ₀` by a constant multiple of `2πi`.
-/

section Turn
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.GrownStub

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N4_3Rep IGBlueprint.QGrown
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

local notation "𝕀" => unitInterval

/-- A point of the closed ring of a marked cut that is not on the outer circle is read inside the outer region. -/
lemma read_inside (C : AnnularCut) (hC : C.marked) : ∀ y ∈ cAnn (q C), ‖y‖ < 1 → C.map (pt y) ∈ C.outer.region := by
  intro y hy hy1
  rcases hy.1.lt_or_eq with h | h
  · exact ((map_facts C hC).2.1 (show y ∈ Ann (q C) 1 from ⟨h, hy1⟩)).1
  · have h1 := piece_edge C hC y h.symm
    have h2 : C.stub.trace ⊆ C.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
    exact hC.2.1 (h2 h1)

lemma isClosed_cAnn (r : ℝ) : IsClosed (cAnn r) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma isCompact_cAnn (r : ℝ) : IsCompact (cAnn r) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_cAnn r)
    fun _ hx => mem_closedBall_zero_iff.2 hx.2

/-- The ring map of the grown cut, read in the ring of the old cut. -/
lemma ring_of_region (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (K : Set ℂ)
    (hqK : closedBall 0 (q I) ⊆ K) (hr : J.region = I.map '' (pt '' (ball 0 1 \ K))) :
    ∃ f : ℂ → ℂ, RingMap K J.modulus f := by
  have hm' : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  obtain ⟨hNc, hNm, hNi, hNd⟩ := map_facts J hJ
  set M : ℂ → Sph := fun z => I.map (pt z) with hM
  set N : ℂ → Sph := fun z => J.map (pt z) with hN
  have hfinM : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hfinN : ∀ y ∈ Ann (q J) 1, N y ≠ pole := fun y hy h => pole_notin_region J hJ (h ▸ (hNm hy).1)
  set G : ℂ → ℂ := fun z => value (M z) with hG
  have hGinj : InjOn G (Ann (q I) 1) := fun x hx y hy h => hFi hx hy (by
    show M x = M y
    rw [← pt_value (hfinM x hx), ← pt_value (hfinM y hy)]; exact congrArg pt h)
  have hKA : ∀ x ∈ ball (0 : ℂ) 1 \ K, x ∈ Ann (q I) 1 := by
    intro x hx
    refine ⟨?_, mem_ball_zero_iff.1 hx.1⟩
    by_contra h
    exact hx.2 (hqK (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  set f : ℂ → ℂ := fun z => Function.invFunOn G (Ann (q I) 1) (value (N z)) with hf
  have hf1 : ∀ z ∈ Ann (q J) 1, f z ∈ ball (0 : ℂ) 1 \ K ∧ M (f z) = N z := by
    intro z hz
    have h : N z ∈ J.region := hNm hz
    rw [hr] at h
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h
    have h1 : f z = x := by
      show Function.invFunOn G (Ann (q I) 1) (value (N z)) = x
      rw [show value (N z) = G x from (congrArg value e).symm]
      exact hGinj.leftInvOn_invFunOn (hKA x hx)
    rw [h1]
    exact ⟨hx, e⟩
  have hbij : BijOn f (Ann (q J) 1) (ball 0 1 \ K) := by
    refine ⟨fun z hz => (hf1 z hz).1, fun a ha b hb e => hNi ha hb ?_, fun x hx => ?_⟩
    · show N a = N b
      rw [← (hf1 a ha).2, ← (hf1 b hb).2, e]
    · have h : M x ∈ J.region := by
        rw [hr]
        exact ⟨pt x, mem_image_of_mem _ hx, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hJ.2.2.2.2.1.1.2.2.1.surjOn h
      refine ⟨z, hz, ?_⟩
      show Function.invFunOn G (Ann (q I) 1) (value (J.map (pt z))) = x
      rw [e]
      exact hGinj.leftInvOn_invFunOn (hKA x hx)
  have hdiff : DifferentiableOn ℂ f (Ann (q J) 1) := by
    have hGb : BijOn G (Ann (q I) 1) (G '' Ann (q I) 1) := hGinj.bijOn_image
    have hk := differentiableOn_inv (isOpen_ann (q I) 1) hFd hGb
    refine hk.comp hNd fun z hz => ?_
    refine ⟨f z, hKA _ (hf1 z hz).1, ?_⟩
    show value (M (f z)) = value (N z)
    rw [(hf1 z hz).2]
  have hout : ∀ ε > (0 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ Ann (q J) 1, ρ < ‖z‖ → 1 - ε < ‖f z‖ := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have h := fun n : ℕ => hcon (1 - 1 / ((n : ℝ) + 2)) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith)
    choose z hz hzn hzf using h
    have hc : IsCompact (cAnn (q J) ×ˢ (cAnn (q I) ∩ closedBall 0 (1 - ε))) :=
      (isCompact_cAnn _).prod ((isCompact_cAnn _).inter_right isClosed_closedBall)
    have hmem : ∀ n, (z n, f (z n)) ∈ cAnn (q J) ×ˢ (cAnn (q I) ∩ closedBall 0 (1 - ε)) := by
      intro n
      have h1 := hKA _ (hf1 _ (hz n)).1
      exact ⟨⟨(hz n).1.le, (hz n).2.le⟩, ⟨h1.1.le, h1.2.le⟩, mem_closedBall_zero_iff.2 (hzf n)⟩
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hbε⟩, φ, hφ, hlim⟩ := hc.tendsto_subseq hmem
    have h1 : Tendsto (fun n => z (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
    have h2 : Tendsto (fun n => f (z (φ n))) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
    have ha1 : ‖a‖ = 1 := by
      refine le_antisymm ha.2 ?_
      have h3 : Tendsto (fun n : ℕ => 1 - 1 / ((φ n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      rw [sub_zero] at h3
      exact le_of_tendsto_of_tendsto' h3 h1.norm fun n => (hzn (φ n)).le
    have h4 : Tendsto (fun n => N (z (φ n))) atTop (𝓝 (N a)) :=
      (hNc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h1, Eventually.of_forall fun n => (hmem (φ n)).1⟩)
    have h5 : Tendsto (fun n => M (f (z (φ n)))) atTop (𝓝 (M b)) :=
      (hFc b hb).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h2, Eventually.of_forall fun n => (hmem (φ n)).2.1⟩)
    have h6 : M b = N a := tendsto_nhds_unique h5
      (h4.congr fun n => ((hf1 _ (hz (φ n))).2).symm)
    have hb1 : ‖b‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hbε) (by linarith)
    have h7 := read_inside I hI b hb hb1
    have h8 := outer_out J hJ a ha1
    rw [ho] at h8
    have h9 : N a ∈ I.outer.region := by
      rw [← h6]; exact h7
    exact h8 h9
  have hback : ∀ ρ < (1 : ℝ), ∃ r < (1 : ℝ), ∀ z ∈ Ann (q J) 1, r < ‖f z‖ → ρ < ‖z‖ := by
    intro ρ hρ
    by_contra hcon
    push Not at hcon
    have h := fun n : ℕ => hcon (1 - 1 / ((n : ℝ) + 2)) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith)
    choose z hz hzf hzn using h
    have hc : IsCompact ((cAnn (q J) ∩ closedBall 0 ρ) ×ˢ cAnn (q I)) :=
      ((isCompact_cAnn _).inter_right isClosed_closedBall).prod (isCompact_cAnn _)
    have hmem : ∀ n, (z n, f (z n)) ∈ (cAnn (q J) ∩ closedBall 0 ρ) ×ˢ cAnn (q I) := by
      intro n
      have h1 := hKA _ (hf1 _ (hz n)).1
      exact ⟨⟨⟨(hz n).1.le, (hz n).2.le⟩, mem_closedBall_zero_iff.2 (hzn n)⟩, h1.1.le, h1.2.le⟩
    obtain ⟨⟨a, b⟩, ⟨⟨ha, haρ⟩, hb⟩, φ, hφ, hlim⟩ := hc.tendsto_subseq hmem
    have h1 : Tendsto (fun n => z (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
    have h2 : Tendsto (fun n => f (z (φ n))) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
    have hb1 : ‖b‖ = 1 := by
      refine le_antisymm hb.2 ?_
      have h3 : Tendsto (fun n : ℕ => 1 - 1 / ((φ n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      rw [sub_zero] at h3
      exact le_of_tendsto_of_tendsto' h3 h2.norm fun n => (hzf (φ n)).le
    have h4 : Tendsto (fun n => N (z (φ n))) atTop (𝓝 (N a)) :=
      (hNc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h1, Eventually.of_forall fun n => (hmem (φ n)).1.1⟩)
    have h5 : Tendsto (fun n => M (f (z (φ n)))) atTop (𝓝 (M b)) :=
      (hFc b hb).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨h2, Eventually.of_forall fun n => (hmem (φ n)).2⟩)
    have h6 : M b = N a := tendsto_nhds_unique h5
      (h4.congr fun n => ((hf1 _ (hz (φ n))).2).symm)
    have ha1 : ‖a‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 haρ) hρ
    have h7 := read_inside J hJ a ha ha1
    rw [ho] at h7
    exact outer_out I hI b hb1 (by
      show M b ∈ I.outer.region
      rw [h6]; exact h7)
  exact ⟨f, ⟨hm', hdiff, hbij, hout, hback⟩⟩

/-- The part of the first path up to time `T` is a part of a shorter part that carries `LineData`. -/
lemma line_of_step {I J : AnnularCut} {A : DirectedPair} {s T : ℝ} {Φ : ℂ → ℂ} (h : Step I J A s T Φ) :
    ∃ (B : Curve) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧ LineData I B ∧ B.part 0 r = A.1.part 0 T := by
  have hm : 0 < I.modulus := h.marked.2.2.2.1
  have hline := h.ordered.1 false
  simp only [Bool.false_eq_true, if_false] at hline
  obtain ⟨hsimple, hstart, hfinish, hclos, hfirstT, -⟩ := hline
  have hT := h.time
  have hpole := h.finite
  set A1 := A.1 with hA1
  have hAcont : Continuous A1.run := Lib.N17_2Window.continuous_run A1
  have hfin : ∀ t ∈ 𝕀, A1.run t ≠ pole := fun t ht h => hpole ⟨t, ht, h⟩
  set c : ℝ → ℂ := fun t => value (A1.run t) with hc
  have hptc : ∀ t ∈ 𝕀, pt (c t) = A1.run t := fun t ht => pt_value (hfin t ht)
  have hccont : ContinuousOn c 𝕀 := continuousOn_value.comp hAcont.continuousOn fun t ht => hfin t ht
  have hcre : ∀ t ∈ 𝕀, (c t).re ∈ Icc 0 I.modulus := by
    intro t ht
    have h1 : pt (c t) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := by
      rw [hptc t ht]; exact hclos ⟨t, ht, rfl⟩
    have h2 : c t ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    rwa [closure_strip _ hm] at h2
  have hcm : ∀ t ∈ 𝕀, t < 1 → (c t).re ≠ I.modulus := by
    intro t ht ht1 h
    have h1 : A1.run t ∈ I.oneEdge := ⟨c t, h, hptc t ht⟩
    have h2 : A1.firstTime I.oneEdge ≤ t :=
      csInf_le ⟨0, by
        rintro x (rfl | hx)
        · exact zero_le_one
        · exact hx.1.1⟩ (mem_insert_of_mem _ ⟨ht, h1⟩)
    rw [hfirstT] at h2
    linarith
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have hc1 : 0 < (c 1).re := by
    obtain ⟨z, hz, e⟩ := hfinish
    have h1 : c 1 = z := by
      show value (A1.run 1) = z
      rw [show A1.run 1 = pt z from e.symm]; rfl
    rw [h1, show z.re = I.modulus from hz]; exact hm
  have hev : ∀ᶠ t in 𝓝[𝕀] (1 : ℝ), 0 < (c t).re :=
    ((Complex.continuous_re.comp_continuousOn hccont) 1 h1I).eventually (lt_mem_nhds hc1)
  have hsub : Ioo T 1 ⊆ 𝕀 := fun t ht => ⟨(hT.1.trans ht.1).le, ht.2.le⟩
  haveI : (𝓝[Ioo T 1] (1 : ℝ)).NeBot := right_nhdsWithin_Ioo_neBot hT.2
  obtain ⟨T', hpos, hT'⟩ := ((hev.filter_mono (nhdsWithin_mono _ hsub)).and self_mem_nhdsWithin).exists
  have hT'0 : 0 < T' := hT.1.trans hT'.1
  have hT'I : T' ∈ 𝕀 := ⟨hT'0.le, hT'.2.le⟩
  have hr : T / T' ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hT.1 hT'0, (div_lt_one hT'0).2 hT'.1⟩
  refine ⟨A1.part 0 T', T / T', hr, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Lib.N4_5B.simple_part hsimple le_rfl hT'0 hT'.2.le
  · rw [Lib.N31_6.start_part]; exact hstart
  · rw [Lib.N31_6.finish_part]
    exact ⟨c T', ⟨hpos, lt_of_le_of_ne (hcre T' hT'I).2 (hcm T' hT'I hT'.2)⟩, hptc T' hT'I⟩
  · rw [Lib.N15_1.trace_part A1 le_rfl hT'0.le hT'.2.le]
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ 𝕀 := ⟨ht.1, ht.2.trans hT'.2.le⟩
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hT'.2
    rcases (hcre t htI).1.lt_or_eq with h0 | h0
    · exact Or.inl ⟨c t, ⟨h0, lt_of_le_of_ne (hcre t htI).2 (hcm t htI ht1)⟩, hptc t htI⟩
    · exact Or.inr ⟨c t, h0.symm, hptc t htI⟩
  · rw [Lib.N1_1.part_part A1 hT'I ⟨hr.1.le, hr.2.le⟩, mul_div_cancel₀ T hT'0.ne']

/-- A reading of the grown strip in the old one that turns once. -/
lemma turning_reading {I J : AnnularCut} {A : DirectedPair} {s T : ℝ} {Φ : ℂ → ℂ} (h : Step I J A s T Φ) :
    ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ J.openStrip ∧
      (∀ w ∈ J.openStrip, Ψ w ∈ I.openStrip ∧ I.logPoint (Ψ w) = J.logPoint w) ∧
      ∀ w ∈ J.openStrip, Ψ (w + fullTurn*Complex.I) = Ψ w + fullTurn*Complex.I := by
  have hI := h.marked
  have ho : J.outer = I.outer := h.growth.1
  have hJ : J.marked := h.growth.2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs : 0 < J.modulus := hJ.2.2.2.1
  have hq1 : q I < 1 := by rw [QGrown.q, Real.exp_lt_one_iff]; linarith
  obtain ⟨B, r, hr, hB, hpart⟩ := line_of_step h
  have hstub : J.stub = stubAfter I (B.part 0 r) := by rw [stubAfter, hpart]; exact h.stub
  obtain ⟨-, -, hreg⟩ := piece_region I J B r hI hB hr ho hstub
  have hH := hull_at I B r hI hB hr
  have hqK : closedBall 0 (q I) ⊆ hullAt I B r := fun x hx =>
    ⟨closedBall_subset_ball hq1 hx, fun h => h.1.2 (Or.inl hx)⟩
  obtain ⟨f, hf⟩ := ring_of_region I J hI hJ ho _ hqK hreg
  obtain ⟨g, hg⟩ := piece_ring I B r J.modulus f hI hB hr hf
  obtain ⟨Ψ, hΨ⟩ := piece_lift I (hullAt I B r) J.modulus g hm hs hqK hg
  obtain ⟨-, hmap, -⟩ := piece_map I J (hullAt I B r) g hI ho hs hqK hH.compact hH.sub hg hreg
  have hsub : J.openStrip ⊆ cStrip J.modulus := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  refine ⟨Ψ, hΨ.cont.mono hsub, fun w hw => ⟨hΨ.strip w hw, ?_⟩, fun w hw => hΨ.turn w (hsub hw)⟩
  have h1 : Complex.exp (w - (J.modulus : ℂ)) ∈ cAnn (Real.exp (-J.modulus)) := by
    have h2 : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h2]; exact Real.exp_le_exp.2 (by linarith [hw.1])
    · rw [h2, Real.exp_le_one_iff]; linarith [hw.2]
  show I.map (pt (Complex.exp (Ψ w - (I.modulus : ℂ)))) = J.map (pt (Complex.exp (w - (J.modulus : ℂ))))
  rw [hΨ.eq w (hsub hw), hmap _ h1]

lemma convex_openStrip (C : AnnularCut) : Convex ℝ C.openStrip :=
  (convex_Ioo (0 : ℝ) C.modulus).linear_preimage Complex.reLm

lemma exp_mem_ann (C : AnnularCut) (hm : 0 < C.modulus) {w : ℂ} (hw : w ∈ C.openStrip) :
    Complex.exp (w - (C.modulus : ℂ)) ∈ Ann (q C) 1 := by
  have h : ‖Complex.exp (w - (C.modulus : ℂ))‖ = Real.exp (w.re - C.modulus) := by
    rw [Complex.norm_exp]; simp
  refine ⟨?_, ?_⟩
  · rw [h, QGrown.q]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
  · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]

theorem oneTurn : OneTurn := by
  intro I J A s T Φ h w hw
  have hm : 0 < I.modulus := h.marked.2.2.2.1
  obtain ⟨Ψ, hΨc, hΨ, hΨt⟩ := turning_reading h
  obtain ⟨hΦc, hΦ, -⟩ := h.lifts
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hinj := (map_facts I h.marked).2.2.1
  have hk : ∀ v ∈ J.openStrip, ∃ n : ℤ, Φ v - Ψ v = n * (2 * π * Complex.I) := by
    intro v hv
    have h1 := exp_mem_ann I hm (hΦ v hv).1
    have h2 := exp_mem_ann I hm (hΨ v hv).1
    have e := hinj h1 h2 (by
      show I.logPoint (Φ v) = I.logPoint (Ψ v)
      rw [(hΦ v hv).2, (hΨ v hv).2])
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    exact ⟨n, by linear_combination hn⟩
  set d : ℂ → ℝ := fun v => (Φ v - Ψ v).im / (2 * π) with hd
  have hdn : ∀ v (n : ℤ), Φ v - Ψ v = n * (2 * π * Complex.I) → d v = n := by
    intro v n e
    rw [hd]
    simp only [e]
    have : ((n : ℂ) * (2 * π * Complex.I)).im = (n : ℝ) * (2 * π) := by simp
    rw [this, mul_div_cancel_right₀ _ h2π.ne']
  have hdc : ContinuousOn d J.openStrip :=
    (Complex.continuous_im.comp_continuousOn (hΦc.sub hΨc)).div_const _
  have hper : w + fullTurn*Complex.I ∈ J.openStrip := by
    show (w + fullTurn*Complex.I).re ∈ Ioo 0 J.modulus
    have : (w + fullTurn*Complex.I).re = w.re := by simp
    rw [this]; exact hw
  have hP : IsPreconnected (d '' J.openStrip) := (convex_openStrip J).isPreconnected.image _ hdc
  have half : ∀ n1 n2 : ℤ, (n1 : ℝ) ∈ d '' J.openStrip → (n2 : ℝ) ∈ d '' J.openStrip → n1 < n2 → False := by
    intro n1 n2 h1 h2 hlt
    have h3 : (n1 : ℝ) + 1 / 2 ∈ d '' J.openStrip := by
      refine hP.Icc_subset h1 h2 ⟨by linarith, ?_⟩
      have : (n1 : ℝ) + 1 ≤ n2 := by exact_mod_cast hlt
      linarith
    obtain ⟨v, hv, e⟩ := h3
    obtain ⟨n, hn⟩ := hk v hv
    rw [hdn v n hn] at e
    have h4 : (2 : ℝ) * n = 2 * n1 + 1 := by rw [e]; ring
    have h5 : 2 * n = 2 * n1 + 1 := by exact_mod_cast h4
    omega
  obtain ⟨a, ha⟩ := hk w hw
  obtain ⟨b, hb⟩ := hk _ hper
  have hab : a = b := by
    have h1 : (a : ℝ) ∈ d '' J.openStrip := ⟨w, hw, hdn _ _ ha⟩
    have h2 : (b : ℝ) ∈ d '' J.openStrip := ⟨_, hper, hdn _ _ hb⟩
    rcases lt_trichotomy a b with h | h | h
    · exact (half a b h1 h2 h).elim
    · exact h
    · exact (half b a h2 h1 h).elim
  have h1 := hΨt w hw
  rw [← hab] at hb
  linear_combination hb - ha + h1

end IGBlueprint.GrownStub

end
end Turn

/-!
# `EdgeOnce`: on each half of the inner edge of the grown cut no point of the old strip is read twice

Paper proof. Let `y < y'` on one half with the same limit `z`. A half ellipse `γ` in the grown strip from `iy` to `iy'`
is carried by `Φ` to a loop through `z`, with an outer side `O` (the one with the point at infinity) and an inner side `U`.
The points outside the ellipse have unbounded connected image, so they go to `O`; hence exactly the points inside the
ellipse go to `U`. `Φ` is not constant on `(y, y')`, so some limit `x ≠ z` there lies in `U`. `x` is on the base or on
the line; the base without `z` runs to infinity, so `x = a t` on the line, `z = a t_z` with `t_z < t`, and the line after
`t_z` lies in `U`, with its tip. But the tip is the limit at the driver, which is not inside `(y, y')`; so the driver is `y`
or `y'`, and the tip is `z`.
-/

section Edge
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.GrownStub

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N4_3Rep IGBlueprint.QGrown IGBlueprint.Lib
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

local notation "𝕀" => unitInterval

/-- A loop in the sphere given on `[0, 1]` has two sides (proof of group L, `N77_4FinTipCrs.loop_jordan`). -/
theorem loop_jordan {u : ℝ → Sph} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Ico 0 1)) (h01 : u 0 = u 1)
    {z : Sph} (hz : z ∉ u '' Icc 0 1) :
    ∃ A B : Set Sph, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ (u '' Icc 0 1)ᶜ = A ∪ B ∧
      u '' Icc 0 1 ⊆ closure A ∧ u '' Icc 0 1 ⊆ closure B := by
  obtain ⟨h, hh⟩ := SectorSeparation.exists_homeo_pole z
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, h (u s) ≠ pole := fun s hs he =>
    hz ⟨s, hs, h.injective (he.trans hh.symm)⟩
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, pt (value (h (u s))) = h (u s) := fun s hs =>
    SectorSeparation.pt_value_of_ne (hne s hs)
  have hJ : LQGMetric.JordanMap.IsJordanCurve ((fun s => value (h (u s))) '' Icc 0 1) := by
    refine N74_1Jordan.jordan_of_loop (fun s hs => ?_) (fun s hs t ht e => hi hs ht (h.injective ?_))
      (by simp only [h01])
    · have h1 : ContinuousAt value (h (u s)) := by
        rw [← hv s hs]; exact N1_1.continuousAt_value _
      exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun s => h (u s)) h1
        (h.continuous.comp_continuousOn hu s hs)
    · rw [← hv s ⟨hs.1, hs.2.le⟩, ← hv t ⟨ht.1, ht.2.le⟩]; exact congrArg pt e
  obtain ⟨γ, hγc, hγi, hγ⟩ := hJ
  have e : (fun w => h.symm (pt (γ w))) '' Metric.sphere (0 : ℂ) 1 = u '' Icc 0 1 := by
    rw [← image_image (fun x => h.symm (pt x)) γ, hγ, image_image]
    exact image_congr fun s hs => by rw [hv s hs, h.symm_apply_apply]
  have := SectorSeparation.sph_jordan (γ := fun w => h.symm (pt (γ w)))
    ((h.symm.continuous.comp OnePoint.continuous_coe).comp_continuousOn hγc)
    (fun x hx y hy hxy => hγi hx hy (OnePoint.coe_injective (h.symm.injective hxy))) (z := z) (by rwa [e])
  rwa [e] at this

/-- An unbounded set of the plane has the point at infinity in its closure. -/
lemma pole_mem_closure {C : Set ℂ} (h : ∀ M : ℝ, ∃ w ∈ C, M < ‖w‖) : pole ∈ closure (pt '' C) := by
  refine mem_closure_iff.2 fun V hV hpV => ?_
  have h1 := (OnePoint.isOpen_def.1 hV).1 hpV
  obtain ⟨M, hM⟩ := h1.isBounded.exists_norm_le
  obtain ⟨w, hw, hMw⟩ := h M
  refine ⟨pt w, ?_, w, hw, rfl⟩
  by_contra hc
  exact absurd (hM w hc) (not_le.2 hMw)

/-- A point of the imaginary axis other than `z` is joined to infinity on the axis without meeting `z`. -/
lemma axis_ray {p z : ℂ} (hp : p.re = 0) (hz : p ≠ z) : ∃ C : Set ℂ, IsPreconnected C ∧ p ∈ C ∧
    (∀ w ∈ C, w.re = 0 ∧ w ≠ z) ∧ ∀ M : ℝ, ∃ w ∈ C, M < ‖w‖ := by
  obtain ⟨σ, hσ, hav⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t : ℝ, 0 ≤ t → p + ((σ * t : ℝ) : ℂ) * Complex.I ≠ z := by
    by_cases h : z.re = 0 ∧ p.im < z.im
    · refine ⟨-1, Or.inr rfl, fun t ht e => ?_⟩
      have h1 := congrArg Complex.im e
      simp at h1
      linarith [h.2]
    · refine ⟨1, Or.inl rfl, fun t ht e => ?_⟩
      have h1 := congrArg Complex.im e
      have h2 := congrArg Complex.re e
      simp at h1 h2
      have h3 : z.re = 0 := by rw [← h2, hp]
      have h4 : ¬ p.im < z.im := fun hc => h ⟨h3, hc⟩
      have ht0 : t = 0 := by linarith [not_lt.1 h4]
      exact hz (Complex.ext (h2) (by linarith))
  refine ⟨(fun t : ℝ => p + ((σ * t : ℝ) : ℂ) * Complex.I) '' Ici 0, ?_, ⟨0, self_mem_Ici, by simp⟩, ?_, ?_⟩
  · exact isPreconnected_Ici.image _ (by fun_prop)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨by simp [hp], hav t ht⟩
  · intro M
    set t : ℝ := |M| + |p.im| + 1 with ht
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    refine ⟨_, ⟨t, ht0, rfl⟩, ?_⟩
    have h1 : (p + ((σ * t : ℝ) : ℂ) * Complex.I).im = p.im + σ * t := by simp
    have h2 := Complex.abs_im_le_norm (p + ((σ * t : ℝ) : ℂ) * Complex.I)
    rw [h1] at h2
    have h3 : |M| + 1 ≤ |p.im + σ * t| := by
      rcases hσ with rfl | rfl
      · rw [one_mul]
        refine le_trans ?_ (le_abs_self _)
        linarith [neg_abs_le p.im]
      · rw [neg_one_mul]
        refine le_trans ?_ (neg_le_abs _)
        linarith [le_abs_self p.im]
    linarith [le_abs_self M]

lemma nebot_edge {s : ℝ} (hs : 0 < s) (η : ℝ) : (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((η : ℂ) * Complex.I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [closure_strip s hs]
  show ((η : ℂ) * Complex.I).re ∈ Icc 0 s
  simp [hs.le]

/-- The core of `EdgeOnce`. `a` is the line up to time `T`, `d` the height of the grown edge where the tip is read. -/
theorem edge_core {s : ℝ} (hs : 0 < s) (Φ : ℂ → ℂ) (a : ℝ → ℂ) (T d y y' : ℝ) (z : ℂ)
    (hdiff : DifferentiableOn ℂ Φ {w : ℂ | w.re ∈ Ioo 0 s}) (hinj : InjOn Φ {w : ℂ | w.re ∈ Ioo 0 s})
    (hre : ∀ w : ℂ, w.re ∈ Ioo 0 s → 0 < (Φ w).re)
    (hturn : ∀ w : ℂ, w.re ∈ Ioo 0 s → Φ (w + fullTurn * Complex.I) = Φ w + fullTurn * Complex.I)
    (ha : ContinuousOn a (Icc 0 T)) (hai : InjOn a (Icc 0 T)) (ha0 : (a 0).re = 0)
    (hmiss : ∀ t ∈ Icc (0 : ℝ) T, ∀ w : ℂ, w.re ∈ Ioo 0 s → Φ w ≠ a t)
    (hyy : y < y') (hz : Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((y : ℂ) * Complex.I)) (𝓝 z))
    (hz' : Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((y' : ℂ) * Complex.I)) (𝓝 z))
    (hlim : ∀ η ∈ Icc y y', ∃ x, Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((η : ℂ) * Complex.I)) (𝓝 x) ∧
      (x.re = 0 ∨ x ∈ a '' Icc 0 T))
    (htip : Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 s}] ((d : ℂ) * Complex.I)) (𝓝 (a T)))
    (hd : d ≤ y ∨ y' ≤ d) : False := by
  set S : Set ℂ := {w : ℂ | w.re ∈ Ioo 0 s} with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSc : IsPreconnected S := ((convex_Ioo (0 : ℝ) s).linear_preimage Complex.reLm).isPreconnected
  have hne : ∀ η : ℝ, (𝓝[S] ((η : ℂ) * Complex.I)).NeBot := fun η => nebot_edge hs η
  -- a limit value on the edge is not read in the strip
  have hnr : ∀ x : ℂ, (x.re = 0 ∨ x ∈ a '' Icc 0 T) → ∀ w ∈ S, Φ w ≠ x := by
    rintro x (h | ⟨t, ht, rfl⟩) w hw e
    · have h1 := hre w hw
      rw [e, h] at h1
      exact lt_irrefl _ h1
    · exact hmiss t ht w hw e
  have hzon : z.re = 0 ∨ z ∈ a '' Icc 0 T := by
    obtain ⟨x, hx, h⟩ := hlim y (left_mem_Icc.2 hyy.le)
    haveI := hne y
    rwa [tendsto_nhds_unique hz hx]
  have hzm : ∀ w ∈ S, Φ w ≠ z := hnr z hzon
  -- the half ellipse
  set μ : ℝ := (y + y') / 2 with hμ
  set h : ℝ := (y' - y) / 2 with hh
  set δ : ℝ := s / 2 with hδ
  have hh0 : 0 < h := by rw [hh]; linarith
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Q : ℂ → ℝ := fun w => (w.re / δ) ^ 2 + ((w.im - μ) / h) ^ 2 with hQ
  have hQc : Continuous Q :=
    ((Complex.continuous_re.div_const _).pow 2).add (((Complex.continuous_im.sub continuous_const).div_const _).pow 2)
  set D : Set ℂ := {w | 0 < w.re ∧ Q w < 1} with hD
  set E : Set ℂ := {w | w ∈ S ∧ 1 < Q w} with hE
  have hfar : ∀ w : ℂ, δ < w.re → 1 < Q w := by
    intro w hw
    have h1 : 1 < w.re / δ := (one_lt_div hδ0).2 hw
    have h2 : 1 < (w.re / δ) ^ 2 := one_lt_pow₀ h1 two_ne_zero
    show 1 < (w.re / δ) ^ 2 + ((w.im - μ) / h) ^ 2
    linarith [sq_nonneg ((w.im - μ) / h)]
  have hDS : D ⊆ S := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    by_contra hc
    exact lt_asymm hw.2 (hfar w (by rw [hδ]; linarith [not_lt.1 hc]))
  set γ : ℝ → ℂ := fun t => ⟨δ * Real.sin (π * t), μ - h * Real.cos (π * t)⟩ with hγ
  have hγc : Continuous γ := by
    have e : γ = fun t : ℝ => ((δ * Real.sin (π * t) : ℝ) : ℂ) + ((μ - h * Real.cos (π * t) : ℝ) : ℂ) * Complex.I :=
      funext fun t => Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  have hγ0 : γ 0 = (y : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hγ]
    · simp [hγ, hμ, hh]; ring
  have hγ1 : γ 1 = (y' : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hγ]
    · simp [hγ, hμ, hh]; ring
  have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (π * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])
  have hγS : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    refine ⟨mul_pos hδ0 (hsin t ht), ?_⟩
    have h1 : δ * Real.sin (π * t) ≤ δ := mul_le_of_le_one_right hδ0.le (Real.sin_le_one _)
    show δ * Real.sin (π * t) < s
    rw [hδ] at h1 ⊢; linarith
  have hγQ : ∀ t : ℝ, Q (γ t) = 1 := by
    intro t
    show (δ * Real.sin (π * t) / δ) ^ 2 + ((μ - h * Real.cos (π * t) - μ) / h) ^ 2 = 1
    have e1 : δ * Real.sin (π * t) / δ = Real.sin (π * t) := by field_simp
    have e2 : (μ - h * Real.cos (π * t) - μ) / h = -Real.cos (π * t) := by field_simp; ring
    rw [e1, e2, neg_sq, Real.sin_sq_add_cos_sq]
  have hγi : InjOn γ (Icc 0 1) := by
    intro p hp r hr e
    have h1 : μ - h * Real.cos (π * p) = μ - h * Real.cos (π * r) := congrArg Complex.im e
    have h2 : Real.cos (π * p) = Real.cos (π * r) := mul_left_cancel₀ hh0.ne' (by linarith)
    have hm : ∀ x ∈ Icc (0 : ℝ) 1, π * x ∈ Icc 0 π := fun x hx =>
      ⟨mul_nonneg Real.pi_pos.le hx.1, mul_le_of_le_one_right Real.pi_pos.le hx.2⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hm p hp) (hm r hr) h2)
  have hγsurj : ∀ w ∈ S, Q w = 1 → ∃ t ∈ Ioo (0 : ℝ) 1, γ t = w := by
    intro w hw hq
    have hq' : (w.re / δ) ^ 2 + ((w.im - μ) / h) ^ 2 = 1 := hq
    have hx : 0 < w.re / δ := div_pos hw.1 hδ0
    set c : ℝ := -((w.im - μ) / h) with hc
    have hc2 : c ^ 2 < 1 := by
      have : 0 < (w.re / δ) ^ 2 := pow_pos hx 2
      rw [hc, neg_sq]; linarith
    have hc1 : -1 < c ∧ c < 1 := by
      have h1 : |c| < 1 := by
        rwa [← one_pow 2, sq_lt_sq, abs_one] at hc2
      exact abs_lt.1 h1
    set θ : ℝ := Real.arccos c with hθ
    have hθ0 : 0 < θ := Real.arccos_pos.2 hc1.2
    have hθπ : θ < π := by
      refine lt_of_le_of_ne (Real.arccos_le_pi _) fun e => ?_
      exact absurd (Real.arccos_eq_pi.1 e) (not_le.2 hc1.1)
    have hcos : Real.cos θ = c := Real.cos_arccos hc1.1.le hc1.2.le
    have hsinθ : Real.sin θ = w.re / δ := by
      rw [hθ, Real.sin_arccos]
      have : 1 - c ^ 2 = (w.re / δ) ^ 2 := by rw [hc, neg_sq]; linarith
      rw [this, Real.sqrt_sq hx.le]
    refine ⟨θ / π, ⟨div_pos hθ0 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθπ⟩, ?_⟩
    have e : π * (θ / π) = θ := mul_div_cancel₀ _ Real.pi_ne_zero
    apply Complex.ext
    · show δ * Real.sin (π * (θ / π)) = w.re
      rw [e, hsinθ, mul_div_cancel₀ _ hδ0.ne']
    · show μ - h * Real.cos (π * (θ / π)) = w.im
      rw [e, hcos, hc]
      field_simp
      ring
  -- the loop
  set v : ℝ → ℂ := fun t => if t ∈ Ioo (0 : ℝ) 1 then Φ (γ t) else z with hv
  set u : ℝ → Sph := fun t => pt (v t) with hu
  have hvin : ∀ t ∈ Ioo (0 : ℝ) 1, v t = Φ (γ t) := fun t ht => if_pos ht
  have hvout : ∀ t ∉ Ioo (0 : ℝ) 1, v t = z := fun t ht => if_neg ht
  have hγT : ∀ e : ℝ, γ e = (e * (y' - y) + y : ℝ) * Complex.I → Tendsto Φ (𝓝[S] (γ e)) (𝓝 z) →
      Tendsto v (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 z) := by
    intro e _ hl
    have h1 : Tendsto γ (𝓝[Ioo (0 : ℝ) 1] e) (𝓝[S] (γ e)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hγc.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall hγS⟩
    exact (hl.comp h1).congr' (eventually_nhdsWithin_of_forall fun t ht => (hvin t ht).symm)
  have hvc : ContinuousOn v (Icc 0 1) := by
    intro t ht
    by_cases hti : t ∈ Ioo (0 : ℝ) 1
    · have h1 : ContinuousAt (fun r => Φ (γ r)) t :=
        (hdiff.continuousOn.continuousAt (hSo.mem_nhds (hγS t hti))).comp hγc.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds hti] with r hr
      exact (hvin r hr).symm
    · have hend : ∀ e : ℝ, (e = 0 ∨ e = 1) → Tendsto v (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 z) →
          ContinuousWithinAt v (Icc 0 1) e := by
        intro e he hl
        have h0 : v e = z := hvout e (by rcases he with rfl | rfl <;> simp)
        have h1 : ContinuousWithinAt v (insert e (Ioo (0 : ℝ) 1)) e := by
          rw [continuousWithinAt_insert_self]
          show Tendsto v _ (𝓝 (v e))
          rw [h0]; exact hl
        refine h1.mono_of_mem_nhdsWithin ?_
        rcases he with rfl | rfl
        · refine mem_nhdsWithin.2 ⟨Iio (1 / 2), isOpen_Iio, by norm_num, fun r hr => ?_⟩
          rcases hr.2.1.lt_or_eq with h | h
          · exact Or.inr ⟨h, lt_trans hr.1 (by norm_num)⟩
          · exact Or.inl h.symm
        · refine mem_nhdsWithin.2 ⟨Ioi (1 / 2), isOpen_Ioi, by norm_num, fun r hr => ?_⟩
          rcases hr.2.2.lt_or_eq with h | h
          · exact Or.inr ⟨lt_trans (show (0 : ℝ) < 1 / 2 by norm_num) hr.1, h⟩
          · exact Or.inl h
      have h01 : t = 0 ∨ t = 1 := by
        rcases ht.1.lt_or_eq with h1 | h1
        · rcases ht.2.lt_or_eq with h2 | h2
          · exact absurd ⟨h1, h2⟩ hti
          · exact Or.inr h2
        · exact Or.inl h1.symm
      refine hend t h01 ?_
      rcases h01 with rfl | rfl
      · exact hγT 0 (by rw [hγ0]; congr 2; ring) (by rw [hγ0]; exact hz)
      · exact hγT 1 (by rw [hγ1]; congr 2; ring) (by rw [hγ1]; exact hz')
  have huc : ContinuousOn u (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hvc
  have hui : InjOn u (Ico 0 1) := by
    intro p hp r hr e
    have e' : v p = v r := OnePoint.coe_injective e
    have h0 : ∀ x ∈ Ico (0 : ℝ) 1, x ∉ Ioo (0 : ℝ) 1 → x = 0 := by
      intro x hx hxi
      rcases hx.1.lt_or_eq with h | h
      · exact absurd ⟨h, hx.2⟩ hxi
      · exact h.symm
    by_cases hpi : p ∈ Ioo (0 : ℝ) 1 <;> by_cases hri : r ∈ Ioo (0 : ℝ) 1
    · rw [hvin p hpi, hvin r hri] at e'
      exact hγi (Ioo_subset_Icc_self hpi) (Ioo_subset_Icc_self hri) (hinj (hγS p hpi) (hγS r hri) e')
    · rw [hvin p hpi, hvout r hri] at e'
      exact absurd e' (hzm _ (hγS p hpi))
    · rw [hvout p hpi, hvin r hri] at e'
      exact absurd e'.symm (hzm _ (hγS r hri))
    · rw [h0 p hp hpi, h0 r hr hri]
  have hu01 : u 0 = u 1 := by
    show pt (v 0) = pt (v 1)
    rw [hvout 0 (by simp), hvout 1 (by simp)]
  set Γ : Set Sph := u '' Icc 0 1 with hΓ
  have hΓpt : ∀ w : ℂ, w ≠ z → (∀ t ∈ Ioo (0 : ℝ) 1, Φ (γ t) ≠ w) → pt w ∉ Γ := by
    rintro w hwz hw ⟨t, ht, e⟩
    have e' : v t = w := OnePoint.coe_injective e
    by_cases hti : t ∈ Ioo (0 : ℝ) 1
    · rw [hvin t hti] at e'; exact hw t hti e'
    · rw [hvout t hti] at e'; exact hwz e'.symm
  have hΓΦ : ∀ w ∈ S, Q w ≠ 1 → pt (Φ w) ∉ Γ := by
    intro w hw hq
    refine hΓpt _ (hzm w hw) fun t ht e => hq ?_
    rw [← hinj (hγS t ht) hw e]; exact hγQ t
  -- the two sides
  set w1 : ℂ := ⟨3 * s / 4, μ⟩ with hw1
  have hw1S : w1 ∈ S := ⟨show (0 : ℝ) < 3 * s / 4 by linarith, show 3 * s / 4 < s by linarith⟩
  have hw1Q : 1 < Q w1 := hfar w1 (show δ < 3 * s / 4 by rw [hδ]; linarith)
  obtain ⟨O, U, hOo, hUo, hOU, hcompl, -, hcU, hpO⟩ : ∃ O U : Set Sph, IsOpen O ∧ IsOpen U ∧ Disjoint O U ∧
      Γᶜ = O ∪ U ∧ Γ ⊆ closure O ∧ Γ ⊆ closure U ∧ pole ∈ O := by
    obtain ⟨A, B, hA, hB, hAB, hc, hcA, hcB⟩ := loop_jordan huc hui hu01 (z := pt (Φ w1)) (hΓΦ w1 hw1S hw1Q.ne')
    have hp : pole ∈ Γᶜ := by
      rintro ⟨t, -, e⟩
      exact OnePoint.coe_ne_infty _ e
    rw [hc] at hp
    rcases hp with hp | hp
    · exact ⟨A, B, hA, hB, hAB, hc, hcA, hcB, hp⟩
    · exact ⟨B, A, hB, hA, hAB.symm, by rw [hc, union_comm], hcB, hcA, hp⟩
  have inO : ∀ C : Set Sph, IsPreconnected C → C ⊆ Γᶜ → (C ∩ O).Nonempty → C ⊆ O := fun C hC hsub hn =>
    hC.subset_left_of_subset_union hOo hUo hOU (hcompl ▸ hsub) hn
  have inU : ∀ C : Set Sph, IsPreconnected C → C ⊆ Γᶜ → (C ∩ U).Nonempty → C ⊆ U := fun C hC hsub hn =>
    hC.subset_left_of_subset_union hUo hOo hOU.symm (by rw [union_comm]; exact hcompl ▸ hsub) hn
  have unb : ∀ C : Set ℂ, IsPreconnected C → (∀ w ∈ C, pt w ∉ Γ) → (∀ M : ℝ, ∃ w ∈ C, M < ‖w‖) → pt '' C ⊆ O := by
    intro C hC hsub hb
    have h1 : IsPreconnected (insert pole (pt '' C)) :=
      (hC.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset (pole_mem_closure hb) subset_closure)
    refine (subset_insert _ _).trans (inO _ h1 (insert_subset ?_ ?_) ⟨pole, mem_insert _ _, hpO⟩)
    · rw [hcompl]; exact Or.inl hpO
    · rintro _ ⟨w, hw, rfl⟩; exact hsub w hw
  -- outside the ellipse goes outside
  have hEc : IsPreconnected E := by
    set R : Set ℂ := {w | w.re = 3 * s / 4} with hR
    have hRc : IsPreconnected R :=
      ((convex_singleton (3 * s / 4)).linear_preimage Complex.reLm).isPreconnected
    have hRE : R ⊆ E := by
      intro w hw
      have hw' : w.re = 3 * s / 4 := hw
      refine ⟨⟨by rw [hw']; linarith, by rw [hw']; linarith⟩, hfar w (by rw [hw', hδ]; linarith)⟩
    refine isPreconnected_of_forall w1 fun w hw => ?_
    set p : ℂ := ⟨3 * s / 4, w.im⟩ with hp
    have hseg : segment ℝ w p ⊆ E := by
      rintro x ⟨α, β, hα, hβ, hαβ, rfl⟩
      have hxre : (α • w + β • p).re = α * w.re + β * (3 * s / 4) := by simp [hp]
      have hxim : (α • w + β • p).im = w.im := by
        have : (α • w + β • p).im = α * w.im + β * w.im := by simp [hp]
        rw [this, ← add_mul, hαβ, one_mul]
      have hwre := hw.1
      have hα' : α = 1 - β := by linarith
      have hβ1 : β ≤ 1 := by linarith
      have hbetween : min w.re (3 * s / 4) ≤ (α • w + β • p).re ∧ (α • w + β • p).re ≤ max w.re (3 * s / 4) := by
        rw [hxre]
        exact ⟨Convex.min_le_combo _ _ hα hβ hαβ, Convex.combo_le_max _ _ hα hβ hαβ⟩
      refine ⟨⟨lt_of_lt_of_le (lt_min hwre.1 (by linarith)) hbetween.1,
        lt_of_le_of_lt hbetween.2 (max_lt hwre.2 (by linarith))⟩, ?_⟩
      rcases le_total w.re (3 * s / 4) with hle | hle
      · have h1 : w.re ≤ (α • w + β • p).re := by rw [min_eq_left hle] at hbetween; exact hbetween.1
        have h2 : (w.re / δ) ^ 2 ≤ ((α • w + β • p).re / δ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hwre.1.le hδ0.le) (div_le_div_of_nonneg_right h1 hδ0.le) 2
        have h3 : Q w ≤ Q (α • w + β • p) := by
          show (w.re / δ) ^ 2 + ((w.im - μ) / h) ^ 2 ≤
            ((α • w + β • p).re / δ) ^ 2 + (((α • w + β • p).im - μ) / h) ^ 2
          rw [hxim]; linarith
        exact lt_of_lt_of_le hw.2 h3
      · refine hfar _ ?_
        rw [min_eq_right hle] at hbetween
        refine lt_of_lt_of_le ?_ hbetween.1
        rw [hδ]; linarith
    refine ⟨segment ℝ w p ∪ R, union_subset hseg hRE, Or.inr (show w1.re = 3 * s / 4 from rfl),
      Or.inl (left_mem_segment _ _ _), ?_⟩
    exact (convex_segment w p).isPreconnected.union p (right_mem_segment _ _ _) (show p.re = 3 * s / 4 from rfl) hRc
  have hEO : pt '' (Φ '' E) ⊆ O := by
    refine unb _ (hEc.image _ (hdiff.continuousOn.mono fun w hw => hw.1)) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact hΓΦ w hw.1 hw.2.ne'
    · intro M
      have hit : ∀ n : ℕ, (w1 + n * (fullTurn * Complex.I)).re = w1.re ∧
          Φ (w1 + n * (fullTurn * Complex.I)) = Φ w1 + n * (fullTurn * Complex.I) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have e : w1 + ((n + 1 : ℕ) : ℂ) * (fullTurn * Complex.I) =
              (w1 + n * (fullTurn * Complex.I)) + fullTurn * Complex.I := by push_cast; ring
          have hm : (w1 + n * (fullTurn * Complex.I)).re ∈ Ioo 0 s := by rw [ih.1]; exact hw1S
          refine ⟨?_, ?_⟩
          · rw [e, Complex.add_re, ih.1]; simp
          · rw [e, hturn _ hm, ih.2]; push_cast; ring
      have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      obtain ⟨n, hn⟩ := exists_nat_gt ((M + ‖Φ w1‖) / fullTurn)
      refine ⟨_, ⟨w1 + n * (fullTurn * Complex.I), ?_, (hit n).2⟩, ?_⟩
      · have hm : (w1 + n * (fullTurn * Complex.I)).re = 3 * s / 4 := by rw [(hit n).1]
        refine ⟨⟨by rw [hm]; linarith, by rw [hm]; linarith⟩, hfar _ (by rw [hm, hδ]; linarith)⟩
      · have h1 : ‖(n : ℂ) * (fullTurn * Complex.I)‖ = n * fullTurn := by
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg h2π.le]
        have h2 := norm_sub_le (Φ w1 + n * (fullTurn * Complex.I)) (Φ w1)
        rw [add_sub_cancel_left, h1] at h2
        have h3 := (div_lt_iff₀ h2π).1 hn
        linarith
  -- so exactly the inside goes inside
  have hclass : ∀ w ∈ S, pt (Φ w) ∈ U → w ∈ D := by
    intro w hw hwU
    rcases lt_trichotomy (Q w) 1 with hq | hq | hq
    · exact ⟨hw.1, hq⟩
    · obtain ⟨t, ht, e⟩ := hγsurj w hw hq
      have h1 : pt (Φ w) ∈ Γ := ⟨t, Ioo_subset_Icc_self ht, by
        show pt (v t) = pt (Φ w)
        rw [hvin t ht, e]⟩
      have h2 : pt (Φ w) ∈ Γᶜ := by rw [hcompl]; exact Or.inr hwU
      exact absurd h1 h2
    · exact absurd hwU (disjoint_left.1 hOU (hEO ⟨Φ w, ⟨w, ⟨hw, hq⟩, rfl⟩, rfl⟩))
  have hDc : IsPreconnected D := by
    set f : ℂ → ℂ := fun p => ((δ * p.re : ℝ) : ℂ) + ((μ + h * p.im : ℝ) : ℂ) * Complex.I with hf
    have hfre : ∀ p, (f p).re = δ * p.re := fun p => by simp [hf]
    have hfim : ∀ p, (f p).im = μ + h * p.im := fun p => by simp [hf]
    have hQf : ∀ p, Q (f p) = p.re ^ 2 + p.im ^ 2 := by
      intro p
      show ((f p).re / δ) ^ 2 + (((f p).im - μ) / h) ^ 2 = _
      rw [hfre, hfim]; field_simp; ring
    have hn : ∀ p : ℂ, ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := fun p => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have e : D = f '' (ball 0 1 ∩ {p | 0 < p.re}) := by
      ext w
      constructor
      · intro hw
        refine ⟨⟨w.re / δ, (w.im - μ) / h⟩, ⟨?_, div_pos hw.1 hδ0⟩, ?_⟩
        · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hn]
          exact hw.2
        · apply Complex.ext
          · rw [hfre]; exact mul_div_cancel₀ _ hδ0.ne'
          · rw [hfim]; show μ + h * ((w.im - μ) / h) = w.im
            rw [mul_div_cancel₀ _ hh0.ne']; ring
      · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
        refine ⟨by rw [hfre]; exact mul_pos hδ0 hp0, ?_⟩
        rw [hQf, ← hn, sq_lt_one_iff₀ (norm_nonneg _)]
        exact mem_ball_zero_iff.1 hp
    rw [e]
    have hc : Convex ℝ (ball (0 : ℂ) 1 ∩ {p | 0 < p.re}) :=
      (convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm)
    exact hc.isPreconnected.image _ (by fun_prop : Continuous f).continuousOn
  -- a limit other than `z`
  obtain ⟨η, hη, x, hx, hxz, hxon⟩ : ∃ η ∈ Ioo y y', ∃ x, Tendsto Φ (𝓝[S] ((η : ℂ) * Complex.I)) (𝓝 x) ∧
      x ≠ z ∧ (x.re = 0 ∨ x ∈ a '' Icc 0 T) := by
    by_contra hcon
    have hall : ∀ η ∈ Ioo y y', Tendsto Φ (𝓝[S] ((η : ℂ) * Complex.I)) (𝓝 z) := by
      intro η hη
      obtain ⟨x, hx, hxon⟩ := hlim η (Ioo_subset_Icc_self hη)
      by_cases hxz : x = z
      · rwa [hxz] at hx
      · exact absurd ⟨η, hη, x, hx, hxz, hxon⟩ hcon
    have hμI : μ ∈ Ioo y y' := ⟨by rw [hμ]; linarith, by rw [hμ]; linarith⟩
    obtain ⟨r, hr, hbd⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hall μ hμI) 1 one_pos
    set ρ : ℝ := min (min (r / 2) (s / 2)) (h / 2) with hρ
    have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hρr : ρ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hρs : ρ ≤ s / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hρh : ρ ≤ h / 2 := min_le_right _ _
    set box : Set ℂ := Ioo 0 ρ ×ℂ Ioo (μ - ρ) (μ + ρ) with hbox
    have hbS : box ⊆ S := by
      rintro w ⟨⟨h1, h2⟩, -⟩
      exact ⟨h1, by linarith⟩
    have hbound : ∀ w ∈ box, ‖Φ w‖ ≤ ‖z‖ + 1 := by
      intro w hw
      have h1 : dist w ((μ : ℂ) * Complex.I) < r := by
        have hw' := hw
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw'
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        have e1 : (w - μ * Complex.I).re = w.re := by simp
        have e2 : (w - μ * Complex.I).im = w.im - μ := by simp
        rw [e1, e2, abs_of_pos h1]
        have : |w.im - μ| < ρ := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      have h2 := (hbd (hbS hw) h1).le
      rw [dist_eq_norm] at h2
      linarith [norm_sub_norm_le (Φ w) z]
    obtain ⟨p, hp, hpa⟩ := Lib.N79_1RingEdge.const_of_edge (Φ := Φ) (a := z) (y0 := μ) (δ0 := ρ) (M := ‖z‖ + 1) hρ0
      (hdiff.mono hbS) hbound (fun r' hr' => by
        have h1 : r' ∈ Ioo y y' := by
          constructor
          · linarith [hr'.1]
          · linarith [hr'.2]
        exact (hall r' h1).mono_left (nhdsWithin_mono _ hbS))
    exact hzm p (hbS hp) hpa.self_of_nhds
  have hxU : pt x ∈ U := by
    have hQη : Q ((η : ℂ) * Complex.I) < 1 := by
      have e : Q ((η : ℂ) * Complex.I) = ((η - μ) / h) ^ 2 := by simp [hQ]
      rw [e, div_pow, div_lt_one (pow_pos hh0 2)]
      refine sq_lt_sq' ?_ ?_
      · have := hη.1; rw [hμ, hh]; linarith
      · have := hη.2; rw [hμ, hh]; linarith
    have hev : ∀ᶠ w in 𝓝[S] ((η : ℂ) * Complex.I), pt (Φ w) ∈ pt '' (Φ '' D) := by
      have h1 : ∀ᶠ w in 𝓝[S] ((η : ℂ) * Complex.I), Q w < 1 :=
        nhdsWithin_le_nhds (hQc.continuousAt.eventually (gt_mem_nhds hQη))
      filter_upwards [h1, self_mem_nhdsWithin] with w hw hwS
      exact ⟨Φ w, ⟨w, ⟨hwS.1, hw⟩, rfl⟩, rfl⟩
    have hDsub : pt '' (Φ '' D) ⊆ U := by
      have hDG : pt '' (Φ '' D) ⊆ Γᶜ := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact hΓΦ w (hDS hw) hw.2.ne
      refine inU _ ((hDc.image _ (hdiff.continuousOn.mono hDS)).image _ OnePoint.continuous_coe.continuousOn) hDG ?_
      by_contra hc
      have hDO : pt '' (Φ '' D) ⊆ O := by
        intro q hq
        have h1 := hDG hq
        rw [hcompl] at h1
        rcases h1 with h1 | h1
        exacts [h1, absurd ⟨q, hq, h1⟩ hc]
      -- then no point of the strip goes inside, but the loop bounds the inside
      have hnone : ∀ w ∈ S, pt (Φ w) ∉ U := fun w hw hwU =>
        disjoint_left.1 hOU (hDO ⟨Φ w, ⟨w, hclass w hw hwU, rfl⟩, rfl⟩) hwU
      have hopen : IsOpen (Φ '' S) := by
        rcases (hdiff.analyticOnNhd hSo).is_constant_or_isOpen hSc with ⟨c, hc'⟩ | ho
        · have h1 : w1 + fullTurn * Complex.I ∈ S := by
            show (w1 + fullTurn * Complex.I).re ∈ Ioo 0 s
            have : (w1 + fullTurn * Complex.I).re = w1.re := by simp
            rw [this]; exact hw1S
          have e := (hc' _ h1).trans (hc' _ hw1S).symm
          have e2 := hinj h1 hw1S e
          have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
          have e3 := congrArg Complex.im e2
          simp at e3
          exact absurd e3 h2π.ne'
        · exact ho _ Subset.rfl hSo
      have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      have h1 : pt (Φ (γ (1 / 2))) ∈ Γ := ⟨1 / 2, Ioo_subset_Icc_self h12, by
        show pt (v (1 / 2)) = _
        rw [hvin _ h12]⟩
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 (hcU h1) _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen)
        ⟨Φ (γ (1 / 2)), ⟨γ (1 / 2), hγS _ h12, rfl⟩, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hq1
      exact hnone w hw hq2
    have hcl : pt x ∈ closure U := by
      haveI := hne η
      refine mem_closure_of_tendsto ((OnePoint.continuous_coe.tendsto x).comp hx) ?_
      filter_upwards [hev] with w hw
      exact hDsub hw
    have hxG : pt x ∉ Γ := hΓpt x hxz fun t ht e => hnr x hxon _ (hγS t ht) e
    have h1 : pt x ∈ Γᶜ := hxG
    rw [hcompl] at h1
    rcases h1 with h1 | h1
    · exact absurd hcl (disjoint_left.1 ((hOU.symm).closure_left hOo) · h1)
    · exact h1
  -- `x` is on the line, not on the base
  have hbase : ∀ p : ℂ, p.re = 0 → p ≠ z → pt p ∈ O := by
    intro p hp hpz
    obtain ⟨C, hC, hpC, hC0, hCb⟩ := axis_ray hp hpz
    refine unb C hC (fun w hw => ?_) hCb ⟨p, hpC, rfl⟩
    exact hΓpt w (hC0 w hw).2 fun t ht e => hnr w (Or.inl (hC0 w hw).1) _ (hγS t ht) e
  have hxre : x.re ≠ 0 := fun h0 => disjoint_left.1 hOU (hbase x h0 hxz) hxU
  obtain ⟨t, ht, hat⟩ := hxon.resolve_left hxre
  have haG : ∀ r ∈ Icc (0 : ℝ) T, a r ≠ z → pt (a r) ∉ Γ := fun r hr hrz =>
    hΓpt _ hrz fun τ hτ e => hmiss r hr _ (hγS τ hτ) e
  have htsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hzt : z ∈ a '' Icc 0 t := by
    by_contra hc
    have h0 : a 0 ≠ z := fun e => hc ⟨0, left_mem_Icc.2 ht.1, e⟩
    obtain ⟨C, hC, h0C, hC0, hCb⟩ := axis_ray ha0 h0
    have hK : IsPreconnected (C ∪ a '' Icc 0 t) :=
      hC.union (a 0) h0C ⟨0, left_mem_Icc.2 ht.1, rfl⟩ (isPreconnected_Icc.image _ (ha.mono htsub))
    have h1 := unb _ hK (by
      rintro w (hw | ⟨r, hr, rfl⟩)
      · exact hΓpt w (hC0 w hw).2 fun τ hτ e => hnr w (Or.inl (hC0 w hw).1) _ (hγS τ hτ) e
      · exact haG r (htsub hr) fun e => hc ⟨r, hr, e⟩) (fun M => by
      obtain ⟨w, hw, hM⟩ := hCb M
      exact ⟨w, Or.inl hw, hM⟩)
    exact disjoint_left.1 hOU (h1 ⟨x, Or.inr ⟨t, right_mem_Icc.2 ht.1, hat⟩, rfl⟩) hxU
  obtain ⟨tz, htz, hatz⟩ := hzt
  have htzt : tz < t := lt_of_le_of_ne htz.2 fun e => hxz (by rw [← hat, ← e, hatz])
  have htzT : tz ∈ Icc (0 : ℝ) T := ⟨htz.1, htz.2.trans ht.2⟩
  have htipU : pt (a T) ∈ U := by
    have hsub : Ioc tz T ⊆ Icc 0 T := fun r hr => ⟨htz.1.trans hr.1.le, hr.2⟩
    have hW : IsPreconnected (pt '' (a '' Ioc tz T)) :=
      (isPreconnected_Ioc.image _ (ha.mono hsub)).image _ OnePoint.continuous_coe.continuousOn
    have h1 := inU _ hW (by
      rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine haG r (hsub hr) fun e => ?_
      exact hr.1.ne' (hai (hsub hr) htzT (by rw [e, hatz]))) ⟨pt x, ⟨x, ⟨t, ⟨htzt, ht.2⟩, hat⟩, rfl⟩, hxU⟩
    exact h1 ⟨a T, ⟨T, ⟨htzt.trans_le ht.2, le_rfl⟩, rfl⟩, rfl⟩
  -- the tip is read at the driver
  haveI := hne d
  have hQd : Q ((d : ℂ) * Complex.I) ≤ 1 := by
    have hev : ∀ᶠ w in 𝓝[S] ((d : ℂ) * Complex.I), Q w ≤ 1 := by
      have h1 : ∀ᶠ w in 𝓝[S] ((d : ℂ) * Complex.I), pt (Φ w) ∈ U :=
        ((OnePoint.continuous_coe.tendsto (a T)).comp htip).eventually (hUo.mem_nhds htipU)
      filter_upwards [h1, self_mem_nhdsWithin] with w hw hwS
      exact (hclass w hwS hw).2.le
    exact le_of_tendsto (hQc.continuousAt.continuousWithinAt) hev
  have hdmem : d ∈ Icc y y' := by
    have e : Q ((d : ℂ) * Complex.I) = ((d - μ) / h) ^ 2 := by simp [hQ]
    rw [e, div_pow, div_le_one (pow_pos hh0 2)] at hQd
    have h1 := abs_le_abs_of_nonneg hh0.le le_rfl
    have h2 : |d - μ| ≤ h := abs_le_of_sq_le_sq hQd hh0.le
    have h3 := abs_le.1 h2
    rw [hμ, hh] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hdz : a T = z := by
    rcases hd with h1 | h1
    · have e : d = y := le_antisymm h1 hdmem.1
      rw [e] at htip
      haveI := hne y
      exact tendsto_nhds_unique htip hz
    · have e : d = y' := le_antisymm hdmem.2 h1
      rw [e] at htip
      haveI := hne y'
      exact tendsto_nhds_unique htip hz'
  have hTT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 (htz.1.trans (htz.2.trans ht.2))
  exact (htzt.trans_le ht.2).ne (hai htzT hTT (by rw [hatz, hdz]))

lemma turns {I J : AnnularCut} {A : DirectedPair} {s T : ℝ} {Φ : ℂ → ℂ} (h : Step I J A s T Φ) (n : ℤ) :
    ∀ w ∈ J.openStrip, Φ (w + n * (fullTurn * Complex.I)) = Φ w + n * (fullTurn * Complex.I) := by
  have ht := oneTurn I J A s T Φ h
  have hmem : ∀ w ∈ J.openStrip, ∀ k : ℤ, w + k * (fullTurn * Complex.I) ∈ J.openStrip := by
    intro w hw k
    show (w + k * (fullTurn * Complex.I)).re ∈ Ioo 0 J.modulus
    have : (w + k * (fullTurn * Complex.I)).re = w.re := by simp
    rw [this]; exact hw
  intro w hw
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e : w + (((n : ℤ) + 1 : ℤ) : ℂ) * (fullTurn * Complex.I) =
        (w + ((n : ℤ) : ℂ) * (fullTurn * Complex.I)) + fullTurn * Complex.I := by push_cast; ring
    rw [e, ht _ (hmem w hw _), ih]
    push_cast; ring
  | pred n ih =>
    have e : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (fullTurn * Complex.I)) + fullTurn * Complex.I =
        w + ((-(n : ℤ) : ℤ) : ℂ) * (fullTurn * Complex.I) := by push_cast; ring
    have h1 := ht _ (hmem w hw (-(n : ℤ) - 1))
    rw [e, ih] at h1
    have h2 := eq_sub_of_add_eq h1.symm
    rw [h2]; push_cast; ring

/-- The continuation of a growth step is injective holomorphic on the grown strip and turns by whole turns. -/
lemma reading_facts {I J : AnnularCut} {A : DirectedPair} {s T : ℝ} {Φ : ℂ → ℂ} (h : Step I J A s T Φ) :
    DifferentiableOn ℂ Φ J.openStrip ∧ InjOn Φ J.openStrip := by
  have hI := h.marked
  have hJ : J.marked := h.growth.2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hm' : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hΦc, hΦ, -⟩ := h.lifts
  obtain ⟨-, -, hFi, hFd⟩ := map_facts I hI
  obtain ⟨-, -, hNi, hNd⟩ := map_facts J hJ
  have hSo : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  set G : ℂ → ℂ := fun z => value (I.map (pt z)) with hG
  have hGinj : InjOn G (Ann (q I) 1) := by
    intro x hx y hy e
    have hfin : ∀ v ∈ Ann (q I) 1, I.map (pt v) ≠ pole := fun v hv he =>
      pole_notin_region I hI (he ▸ ((map_facts I hI).2.1 hv).1)
    refine hFi hx hy ?_
    show I.map (pt x) = I.map (pt y)
    rw [← pt_value (hfin x hx), ← pt_value (hfin y hy)]; exact congrArg pt e
  have hGx : ∀ w ∈ J.openStrip,
      G (Complex.exp (Φ w - (I.modulus : ℂ))) = value (J.map (pt (Complex.exp (w - (J.modulus : ℂ))))) :=
    fun w hw => congrArg value (hΦ w hw).2
  set g : ℂ → ℂ := fun w => Complex.exp (Φ w - (I.modulus : ℂ)) with hg
  have hgd : DifferentiableOn ℂ g J.openStrip := by
    have hk := differentiableOn_inv (isOpen_ann (q I) 1) hFd hGinj.bijOn_image
    have hn : DifferentiableOn ℂ (fun w => value (J.map (pt (Complex.exp (w - (J.modulus : ℂ)))))) J.openStrip :=
      hNd.comp (f := fun w : ℂ => Complex.exp (w - (J.modulus : ℂ)))
        (by fun_prop : Differentiable ℂ fun w : ℂ => Complex.exp (w - (J.modulus : ℂ))).differentiableOn
        fun w hw => exp_mem_ann J hm' hw
    refine (hk.comp hn fun w hw => ⟨_, exp_mem_ann I hm (hΦ w hw).1, hGx w hw⟩).congr fun w hw => ?_
    show g w = Function.invFunOn G (Ann (q I) 1) (value (J.map (pt (Complex.exp (w - (J.modulus : ℂ))))))
    rw [← hGx w hw]
    exact (hGinj.leftInvOn_invFunOn (exp_mem_ann I hm (hΦ w hw).1)).symm
  refine ⟨fun w0 hw0 => ?_, fun w hw w' hw' e => ?_⟩
  · have hgw := (hgd w0 hw0).differentiableAt (hSo.mem_nhds hw0)
    have hd : DifferentiableAt ℂ (fun w => Φ w0 + Complex.log (g w / g w0)) w0 := by
      refine (DifferentiableAt.clog (hgw.div_const _) ?_).const_add _
      rw [div_self (show g w0 ≠ 0 from Complex.exp_ne_zero _)]
      exact Complex.one_mem_slitPlane
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hc : ContinuousAt Φ w0 := hΦc.continuousAt (hSo.mem_nhds hw0)
    filter_upwards [hc.eventually (Metric.ball_mem_nhds (Φ w0) Real.pi_pos)] with w hw
    have h1 : |(Φ w - Φ w0).im| < π := by
      refine lt_of_le_of_lt (Complex.abs_im_le_norm _) ?_
      rwa [← dist_eq_norm]
    have h2 : g w / g w0 = Complex.exp (Φ w - Φ w0) := by
      rw [hg]; simp only
      rw [← Complex.exp_sub]; congr 1; ring
    rw [h2, Complex.log_exp (abs_lt.1 h1).1 (abs_lt.1 h1).2.le]
    ring
  · have h1 : J.map (pt (Complex.exp (w - (J.modulus : ℂ)))) = J.map (pt (Complex.exp (w' - (J.modulus : ℂ)))) := by
      show J.logPoint w = J.logPoint w'
      rw [← (hΦ w hw).2, ← (hΦ w' hw').2, e]
    have h2 := hNi (exp_mem_ann J hm' hw) (exp_mem_ann J hm' hw') h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : w = w' + n * (fullTurn * Complex.I) := by
      unfold fullTurn; push_cast; linear_combination hn
    have h4 := turns h n w' hw'
    rw [← h3, e] at h4
    have h5 : (n : ℂ) * (fullTurn * Complex.I) = 0 := by linear_combination -h4
    rw [h3, h5, add_zero]

theorem edgeOnce : EdgeOnce := by
  intro I J A s T Φ h a b hab y hy y' hy' z hz hz'
  have hI := h.marked
  have hJ : J.marked := h.growth.2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hm' : 0 < J.modulus := hJ.2.2.2.1
  have hT := h.time
  obtain ⟨hΦd, hΦi⟩ := reading_facts h
  obtain ⟨-, hΦ, -, htipΦ, hfirst, hsecond⟩ := h.lifts
  have htip := hI.2.2.2.2.2.1
  have h2π : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  -- the path
  have hline := h.ordered.1 false
  simp only [Bool.false_eq_true, if_false] at hline
  obtain ⟨hsimple, hstart, -, hclos, -, -⟩ := hline
  set A1 := A.1 with hA1
  have hAcont : Continuous A1.run := Lib.N17_2Window.continuous_run A1
  have hfin : ∀ t ∈ 𝕀, A1.run t ≠ pole := fun t ht he => h.finite ⟨t, ht, he⟩
  set c : ℝ → ℂ := fun t => value (A1.run t) with hc
  have hptc : ∀ t ∈ 𝕀, pt (c t) = A1.run t := fun t ht => pt_value (hfin t ht)
  have hccont : ContinuousOn c 𝕀 := continuousOn_value.comp hAcont.continuousOn fun t ht => hfin t ht
  have hstart' : A1.run 0 = pt (I.driver*Complex.I) := by
    have := hstart
    simpa [Curve.start, AnnularCut.start] using this
  have hcre : ∀ t ∈ 𝕀, (c t).re ∈ Icc 0 I.modulus := by
    intro t ht
    have h1 : pt (c t) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := by
      rw [hptc t ht]; exact hclos ⟨t, ht, rfl⟩
    have h2 : c t ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    rwa [closure_strip _ hm] at h2
  have hTu : ∀ u ∈ 𝕀, T*u ∈ 𝕀 := fun u hu =>
    ⟨mul_nonneg hT.1.le hu.1, mul_le_one₀ hT.2.le hu.1 hu.2⟩
  set c' : ℝ → ℂ := fun u => c (T*u) with hc'
  have hc'cont : ContinuousOn c' 𝕀 :=
    hccont.comp (continuous_const.mul continuous_id).continuousOn fun u hu => hTu u hu
  have hc'0 : c' 0 = I.driver*Complex.I := by
    show value (A1.run (T*0)) = _
    rw [mul_zero, hstart']; rfl
  have hc'inj : InjOn c' 𝕀 := by
    intro u hu v hv e
    have h1 : A1.run (T*u) = A1.run (T*v) := by
      rw [← hptc _ (hTu u hu), ← hptc _ (hTu v hv)]
      exact congrArg pt e
    exact mul_left_cancel₀ hT.1.ne' (hsimple (hTu u hu) (hTu v hv) h1)
  have hc'K : ∀ u ∈ 𝕀, c' u ∈ {w : ℂ | w.re ∈ Icc 0 I.modulus} := fun u hu => hcre _ (hTu u hu)
  set F : ℝ → Sph := fun u => A1.run (T*u) with hF
  have hFcont : ContinuousOn F 𝕀 := (hAcont.comp (continuous_const.mul continuous_id)).continuousOn
  have hC : A1.part 0 T = Curve.ofFun F := by
    show Curve.ofFun _ = _
    congr 1
    funext u
    simp [hF]
  have hCtrace : (A1.part 0 T).trace = F '' 𝕀 := by
    rw [hC]; exact Lib.N30_2Trace.trace_ofFun hFcont
  have hFc : ∀ u ∈ 𝕀, F u = pt (c' u) := fun u hu => (hptc _ (hTu u hu)).symm
  have hA0 : (A1.part 0 T).start = pt ((I.driver : ℂ)*Complex.I) := by
    rw [hC, start_ofFun hFcont]
    show A1.run (T*0) = _
    rw [mul_zero]; exact hstart'
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have hc'1 : value (A1.part 0 T).finish = c' 1 := by
    rw [hC, finish_of hFcont]
  -- the continued stub
  set C := A1.part 0 T with hCdef
  set lg : Sph → Sph := I.logPoint ∘ value with hlg
  have hrunm : ∀ t ∈ 𝕀, ∃ u ∈ 𝕀, C.run t = pt (c' u) := by
    intro t ht
    have h1 : C.run t ∈ C.trace := ⟨t, ht, rfl⟩
    rw [hCtrace] at h1
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, hu, e.symm.trans (hFc u hu)⟩
  have hmapc : ContinuousOn (lg ∘ C.run) 𝕀 := by
    have h1 : ContinuousOn (fun t => value (C.run t)) 𝕀 :=
      continuousOn_value.comp (Lib.N17_2Window.continuous_run C).continuousOn fun t ht he => by
        obtain ⟨u, -, e⟩ := hrunm t ht
        exact OnePoint.coe_ne_infty _ (e.symm.trans he)
    refine (logPoint_cont I hm hI.2.2.2.2.1).comp h1 fun t ht => ?_
    obtain ⟨u, hu, e⟩ := hrunm t ht
    rw [e]; exact hc'K u hu
  have hmem : ∀ u ∈ 𝕀, I.logPoint (c' u) ∈ J.stub.trace := by
    intro u hu
    have h1 : F u ∈ C.trace := hCtrace ▸ mem_image_of_mem F hu
    obtain ⟨t, ht, e⟩ := h1
    have h2 : I.logPoint (c' u) ∈ (C.map lg).trace := by
      show _ ∈ (Curve.ofFun (lg ∘ C.run)).trace
      rw [Lib.N30_2Trace.trace_ofFun hmapc]
      refine ⟨t, ht, ?_⟩
      show I.logPoint (value (C.run t)) = _
      rw [e, hFc u hu]; rfl
    have hfs : I.stub.finish = (C.map lg).start := by
      show _ = (Curve.ofFun (lg ∘ C.run)).start
      rw [start_ofFun hmapc]
      show _ = I.logPoint (value C.start)
      rw [hA0, ← htip]; rfl
    have h3 : J.stub = I.stub.join (C.map lg) := h.stub
    rw [h3, Lib.N1_1J.join_eq, Lib.N30_2Trace.trace_ofFun (Lib.N1_1J.continuous_joinF hfs).continuousOn]
    obtain ⟨r, hr, er⟩ := h2
    rcases hr.1.lt_or_eq with h0 | h0
    · refine ⟨(r+1)/2, ⟨by linarith, by linarith [hr.2]⟩, ?_⟩
      refine (if_neg (by linarith)).trans ?_
      rw [show 2*((r+1)/2) - 1 = r by ring]; exact er
    · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
      refine (if_pos le_rfl).trans ?_
      rw [show (2 : ℝ)*(1/2) = 1 by norm_num]
      exact hfs.trans (by rw [← er, ← h0]; rfl)
  have hmiss : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → Φ w ≠ c' u := by
    intro u hu w hw e
    have h1 : J.logPoint w ∈ J.region :=
      (map_facts J hJ).2.1 (exp_mem_ann J hm' hw)
    have h2 : J.logPoint w ∈ J.stub.trace := by
      rw [← (hΦ w hw).2, e]; exact hmem u hu
    exact h1.2 fun h3 => connectedComponentIn_subset _ _ h3 h2
  -- the boundary values of the two halves
  have hmulI : Continuous (atInfinity fun z : ℂ => z*Complex.I) :=
    (Homeomorph.onePointCongr (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero)).continuous
  have hdeckc : Continuous (atInfinity (deck 1)) :=
    (Homeomorph.onePointCongr (Homeomorph.addRight (fullTurn*((1 : ℤ) : ℂ)*Complex.I))).continuous
  have hlfin : ∀ x y : ℝ, ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = pt ((y : ℂ)*Complex.I) := by
    intro x y
    have hr : Continuous fun t : ℝ => realPt (x + t*(y-x)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const)))
    have h1 : Continuous (atInfinity (fun z : ℂ => z*Complex.I) ∘ (linePiece x y).run) :=
      hmulI.comp (Lib.N17_2Window.continuous_run _)
    show (Curve.ofFun _).finish = _
    rw [finish_of h1.continuousOn]
    show atInfinity (fun z => z*Complex.I) (linePiece x y).finish = _
    unfold linePiece
    rw [finish_of hr.continuousOn]
    have h2 : x + 1*(y-x) = y := by ring
    rw [h2]; rfl
  have hseg : ∀ x y : ℝ, ∀ B : Curve, ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = B.start →
      ∀ z, pt z ∈ (((linePiece x y).map (atInfinity fun z => z*Complex.I)).join B).trace →
        z.re = 0 ∨ pt z ∈ B.trace := by
    intro x y B hf z hz
    rcases trace_join_sub hf hz with hz | hz
    · refine Or.inl ?_
      have hr : Continuous fun t : ℝ => realPt (x + t*(y-x)) :=
        OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_id.mul continuous_const)))
      rw [Lib.N30_2Trace.trace_map _ hmulI] at hz
      unfold linePiece at hz
      rw [Lib.N30_2Trace.trace_ofFun hr.continuousOn] at hz
      obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hz
      have e' : ((x + t*(y-x) : ℝ) : ℂ) * Complex.I = z := pt_inj e
      rw [← e']; simp
    · exact Or.inr hz
  have hshift : (AnnularCut.liftShift C 1).start = pt (((I.driver+fullTurn : ℝ) : ℂ)*Complex.I) ∧
      (AnnularCut.liftShift C 1).trace = atInfinity (deck 1) '' C.trace := by
    refine ⟨?_, Lib.N30_2Trace.trace_map _ hdeckc⟩
    have h1 : Continuous (atInfinity (deck 1) ∘ C.run) := hdeckc.comp (Lib.N17_2Window.continuous_run _)
    show (Curve.ofFun _).start = _
    rw [start_ofFun h1.continuousOn]
    show atInfinity (deck 1) C.start = _
    rw [hA0]
    refine congrArg pt ?_
    unfold deck
    push_cast
    ring
  set S : Set ℂ := {w : ℂ | w.re ∈ Ioo 0 J.modulus} with hS
  have hre : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → 0 < (Φ w).re := fun w hw => (hΦ w hw).1.1
  have hturn : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus →
      Φ (w + fullTurn*Complex.I) = Φ w + fullTurn*Complex.I := oneTurn I J A s T Φ h
  have main : ∀ y y' : ℝ, y < y' → y ∈ Icc a b → y' ∈ Icc a b → ∀ z : ℂ,
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z) → Tendsto Φ (𝓝[J.openStrip] (y'*Complex.I)) (𝓝 z) →
      False := by
    intro y y' hlt hy hy' z hz hz'
    have hIcc : ∀ η ∈ Icc y y', η ∈ Icc a b := fun η hη => ⟨hy.1.trans hη.1, hη.2.trans hy'.2⟩
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine edge_core hm' Φ c' 1 J.driver y y' z hΦd hΦi hre hturn hc'cont hc'inj (by rw [hc'0]; simp)
        hmiss hlt hz hz' (fun η hη => ?_) (hc'1 ▸ htipΦ) (Or.inl (ha ▸ hy.1))
      have hη' := hIcc η hη
      rw [ha, hb] at hη'
      obtain ⟨x, hx, hxt⟩ := hfirst η hη'
      refine ⟨x, hxt, ?_⟩
      have hx' : pt x ∈ (((linePiece I.force I.driver).map (atInfinity fun z => z*Complex.I)).join C).trace := hx
      rcases hseg _ _ C (by rw [hlfin, hA0]) x hx' with h1 | h1
      · exact Or.inl h1
      · rw [hCtrace] at h1
        obtain ⟨u, hu, e⟩ := h1
        exact Or.inr ⟨u, hu, pt_inj ((hFc u hu).symm.trans e)⟩
    · have htip2 : Tendsto Φ (𝓝[J.openStrip] (((J.driver + fullTurn : ℝ) : ℂ)*Complex.I))
          (𝓝 (c' 1 + fullTurn*Complex.I)) := by
        have h1 : Tendsto (fun w : ℂ => w - fullTurn*Complex.I)
            (𝓝[J.openStrip] (((J.driver + fullTurn : ℝ) : ℂ)*Complex.I))
            (𝓝[J.openStrip] ((J.driver : ℂ)*Complex.I)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
          · have e : (J.driver : ℂ)*Complex.I = ((J.driver + fullTurn : ℝ) : ℂ)*Complex.I - fullTurn*Complex.I := by
              push_cast; ring
            rw [e]
            exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
          · show (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus
            have : (w - fullTurn*Complex.I).re = w.re := by simp
            rw [this]; exact hw
        refine (((hc'1 ▸ htipΦ).comp h1).add_const (fullTurn*Complex.I)).congr'
          (eventually_nhdsWithin_of_forall fun w hw => ?_)
        have hw' : (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus := by
          have : (w - fullTurn*Complex.I).re = w.re := by simp
          rw [this]; exact hw
        have h2 := hturn _ hw'
        rw [sub_add_cancel] at h2
        exact h2.symm
      refine edge_core hm' Φ (fun u => c' u + fullTurn*Complex.I) 1 (J.driver + fullTurn) y y' z hΦd hΦi hre
        hturn (hc'cont.add continuousOn_const)
        (fun u hu v hv e => hc'inj hu hv (add_right_cancel e)) (by rw [hc'0]; simp)
        (fun u hu w hw e => ?_) hlt hz hz' (fun η hη => ?_) htip2 (Or.inr (hb ▸ hy'.2))
      · have hw' : (w - fullTurn*Complex.I).re ∈ Ioo 0 J.modulus := by
          have : (w - fullTurn*Complex.I).re = w.re := by simp
          rw [this]; exact hw
        have h2 := hturn _ hw'
        rw [sub_add_cancel, e] at h2
        exact hmiss u hu _ hw' (add_right_cancel h2).symm
      · have hη' := hIcc η hη
        rw [ha, hb] at hη'
        obtain ⟨x, hx, hxt⟩ := hsecond η hη'
        refine ⟨x, hxt, ?_⟩
        have hx' : pt x ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity fun z => z*Complex.I)).join
            (AnnularCut.liftShift C 1)).trace := hx
        rcases hseg _ _ (AnnularCut.liftShift C 1) (by rw [hlfin, hshift.1]) x hx' with h1 | h1
        · exact Or.inl h1
        · rw [hshift.2, hCtrace] at h1
          obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h1
          refine Or.inr ⟨u, hu, pt_inj (Eq.trans ?_ e)⟩
          rw [hFc u hu]
          refine congrArg pt ?_
          unfold deck
          push_cast
          ring
  rcases lt_trichotomy y y' with h1 | h1 | h1
  · exact (main y y' h1 hy hy' z hz hz').elim
  · exact h1
  · exact (main y' y h1 hy' hy z hz' hz).elim

/-- **The grown cut keeps the force mark** (the lemma under 80.4), with no further hypothesis. -/
theorem grown_cut_stubMark (I J : AnnularCut) (A : DirectedPair) (s : ℝ)
    (hI : I.marked) (hS : I.stubMark) (hsep : I.separated) (hA : I.ordered A) (hpole : pole ∉ A.1.trace)
    (hgr : I.growthCut A.1 s J) : J.stubMark :=
  grown_stubMark oneTurn edgeOnce I J A s hI hS hsep hA hpole hgr

/-- The same statement in the words in which section 81.2 uses it (`GrownMark`). -/
theorem grownMark : ∀ (I J : AnnularCut) (A : DirectedPair) (s : ℝ), I.marked → I.stubMark → I.separated →
    I.ordered A → pole ∉ A.1.trace → I.growthCut A.1 s J → J.stubMark :=
  fun I J A s hI hS hsep hA hpole hgr => grown_cut_stubMark I J A s hI hS hsep hA hpole hgr

end IGBlueprint.GrownStub

end
end Edge

#print axioms IGBlueprint.GrownStub.oneTurn
#print axioms IGBlueprint.GrownStub.edgeOnce
#print axioms IGBlueprint.GrownStub.grown_cut_stubMark

#print axioms IGBlueprint.GrownStub.grownMark
