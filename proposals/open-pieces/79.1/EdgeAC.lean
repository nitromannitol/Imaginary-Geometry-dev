import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.S77OrderedData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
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
import IGBlueprint.Lib.N25_6FinRay

namespace IGBlueprint.Lib.N79_1Angle
open MeasureTheory ProbabilityTheory Set

/-- A property of the image holds for the image law once it holds almost everywhere upstairs. It need not be
measurable. -/
theorem ae_map_of_ae {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace β]
    [MeasurableEq β] {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → β} (hg : Measurable g) {Q : β → Prop}
    (h : ∀ᵐ ω ∂μ, Q (g ω)) : ∀ᵐ w ∂μ.map g, Q w := by
  obtain ⟨S, hSsub, hSm, hSae⟩ : ∃ S ⊆ {ω | Q (g ω)}, MeasurableSet S ∧ ∀ᵐ ω ∂μ, ω ∈ S := by
    refine ⟨(toMeasurable μ {ω | Q (g ω)}ᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · exact compl_subset_comm.1 (subset_toMeasurable _ _)
    · rw [ae_iff]
      simp only [mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable]
      exact ae_iff.1 h
  have hA : MeasurableSet {p : β × Ω | p.2 ∈ S ∧ g p.2 = p.1} :=
    (measurable_snd hSm).inter (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)
  have h2 : ∀ᵐ p ∂(μ.map g) ⊗ₘ condDistrib id g μ, p.2 ∈ S ∧ g p.2 = p.1 := by
    rw [show (μ.map g) ⊗ₘ condDistrib id g μ = μ.map (fun a => (g a, a)) from
      compProd_map_condDistrib (X := g) (Y := id) hg.aemeasurable measurable_id.aemeasurable]
    have hpm : Measurable fun a => (g a, a) := hg.prodMk measurable_id
    rw [ae_map_iff hpm.aemeasurable hA]
    filter_upwards [hSae] with ω hω
    exact ⟨hω, rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with w hw
  obtain ⟨ω, hω, he⟩ := hw.exists
  exact he ▸ hSsub hω

end IGBlueprint.Lib.N79_1Angle







section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### w2: `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

theorem edgeAngle_props {I : AnnularCut} (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.fill := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs.1] at h
    exact h
  have h0' : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have h := ((stripDisk_edge hm hI.2.2.2.2.1 hc (show I.region ⊆ I.outer.region from sdiff_subset)
    h0' (pole_not_mem_region ho.1 _) hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2
    I.edgeAngle rfl)
  exact ⟨h.1, h.2.1⟩

/-- `harmonicCylinder` is `IsCylinder`. -/
theorem harmonicCylinder_iff (p : PairParameters) (I : AnnularCut) (u : ℂ → ℝ) :
    harmonicCylinder p I u ↔ IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) I.rightBank u := by
  have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by
    simp [deck, fullTurn]
  unfold harmonicCylinder IsCylinder Harmonic
  simp only [hd]
  rfl

theorem exists_harmonicCylinder (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ u, harmonicCylinder p I u := by
  obtain ⟨hc, hm⟩ := edgeAngle_props hI
  obtain ⟨u, hu⟩ := exists_isCylinder hI.2.2.2.1 p.r I.driver I.force (-π * chi p.q / 2)
    (-lam p.q) (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact ⟨u, (harmonicCylinder_iff p I u).2 hu⟩

theorem regularMean_spec (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    harmonicCylinder p I (I.regularMean p) :=
  Classical.epsilon_spec (exists_harmonicCylinder p hI)

theorem harmonicCylinder_unique (p : PairParameters) {I : AnnularCut} (hI : I.marked)
    {u : ℂ → ℝ} (hu : harmonicCylinder p I u) : EqOn u (I.regularMean p) I.openStrip :=
  isCylinder_unique hI.2.2.2.1 ((harmonicCylinder_iff p I u).1 hu)
    ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI))

theorem regularMean_bounded (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C :=
  (regularMean_spec p hI).2.2.1

theorem regularMean_bank (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ) * Complex.I))
        (𝓝 (leftHeight p I y + γ p * y)) := fun _ hy =>
  tendsto_cylinder_left hI.2.2.2.1 ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI)) hy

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

/-- Index of a reference line: a small disc ray, or a line from the left edge. -/
abbrev RefIx := (ℂ × ℂ × ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℝ)

def startHeight (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

def refLine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) : RefIx → Curve
  | .inl (c,z,δ,η,ε) => I.localRay p s (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h
  | .inr (c,ε,y) => I.edgeLine p s c ε y h

/-- The indices which `follows` can use. -/
def refOk (p : PairParameters) (I : AnnularCut) (s : Bool) : RefIx → Prop
  | .inl (c,z,δ,η,ε) => ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
      z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip
  | .inr (c,ε,y) => 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧ (y = I.startHeight s ∨ ∃ x : ℚ, y = x) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready

structure NestInput (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) : Prop where
  /-- I1 -/
  simple : ∀ i, I.refOk p s (.inr i) → (I.refLine p h s (.inr i)).Simple
  /-- I2: simple pieces of two disc rays do not branch. -/
  rays : ∀ i j, I.refOk p s (.inl i) → I.refOk p s (.inl j) → ∀ u v u' v' : ℝ,
    0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ u' → u' ≤ v' → v' ≤ 1 →
    ((I.refLine p h s (.inl i)).part u v).Simple → ((I.refLine p h s (.inl j)).part u' v').Simple →
    NoBranch ((I.refLine p h s (.inl i)).part u v) ((I.refLine p h s (.inl j)).part u' v')
  /-- I3: two left edge lines do not branch -/
  edges : ∀ i j, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
    NoBranch (I.refLine p h s (.inr i)) (I.refLine p h s (.inr j))
  /-- I4: the edge lines from the start of the path start there and begin together -/
  start : ∀ c ε c' ε' : ℚ, I.refOk p s (.inr (c,ε,I.startHeight s)) → I.refOk p s (.inr (c',ε',I.startHeight s)) →
    (I.edgeLine p s c ε (I.startHeight s) h).run 0 = I.start s ∧
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.edgeLine p s c ε (I.startHeight s) h).run '' Icc 0 u =
          (I.edgeLine p s c' ε' (I.startHeight s) h).run '' Icc 0 v

/-- A line which starts at the start, stays in the strip and the left edge before time one, and follows the field. -/
structure Follower (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop where
  simple : A.Simple
  start : A.run 0 = I.start s
  inside : ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.strip ∨ A.run t ∈ I.base
  follows : I.follows p h s A

theorem start_base (I : AnnularCut) (s : Bool) : I.start s ∈ I.base :=
  ⟨(I.startHeight s : ℂ)*Complex.I, by simp, rfl⟩

theorem strip_base_false (I : AnnularCut) {x : Sph} (h : x ∈ I.strip) (h' : x ∈ I.base) : False := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, e⟩ := h'
  have : w = z := OnePoint.coe_injective e
  subst this
  exact hz.1.ne' hw

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A B : Curve}

/-- The first piece of a follower is a piece of an edge line from the start. -/
theorem Follower.first (hA : I.Follower p h s A) :
    ∃ (c ε : ℚ) (b : ℝ), b ∈ Ioc (0 : ℝ) 1 ∧ I.refOk p s (.inr (c,ε,I.startHeight s)) ∧
      (A.part 0 b).subarc (I.edgeLine p s c ε (I.startHeight s) h) := by
  have h0 : A.run 0 ∈ I.base := hA.start ▸ I.start_base s
  obtain ⟨c, ε, y, a, b, hε, h2, hy, hcase, hr, hb, hb1, hsub⟩ := hA.follows.2 0 ⟨le_rfl, one_pos⟩ h0
  rcases hcase with ⟨_, ha, hys⟩ | ⟨ha, hat, _⟩
  · subst ha hys
    exact ⟨c, ε, b, ⟨hb, hb1.le⟩, ⟨hε, h2, hy, Or.inl rfl, hr⟩, hsub⟩
  · exact absurd (ha.trans hat) (lt_irrefl _)

/-- A piece of a reference line with its ends, usable at `x`: a part of a disc ray for a point of the strip,
a whole edge line for a point of the left edge. -/
def pieceOk (p : PairParameters) (I : AnnularCut) (s : Bool) (x : Sph) (i : RefIx × ℝ × ℝ) : Prop :=
  I.refOk p s i.1 ∧ 0 ≤ i.2.1 ∧ i.2.1 ≤ i.2.2 ∧ i.2.2 ≤ 1 ∧
    (x ∈ I.strip ∧ i.1.isLeft ∨ x ∈ I.base ∧ i.1.isRight ∧ i.2.1 = 0 ∧ i.2.2 = 1)

/-- Every time in `(0,1)` lies in a piece which is usable at the point. -/
theorem Follower.pieces (hI : I.NestInput p h s) (hA : I.Follower p h s A) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (i : RefIx × ℝ × ℝ) (a b : ℝ), 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      I.pieceOk p s (A.run t) i ∧ ((I.refLine p h s i.1).part i.2.1 i.2.2).Simple ∧
      (A.part a b).subarc ((I.refLine p h s i.1).part i.2.1 i.2.2) := by
  intro t ht
  rcases hA.inside t ⟨ht.1.le, ht.2⟩ with hs | hb
  · obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, hzV, hU, ha, hat, htb, hb1, hsub⟩ :=
      hA.follows.1 t ht hs
    have ok : I.refOk p s (.inl (c,z,δ,η,ε)) := ⟨hc, hz, h1, h2, h3, hzV, hU⟩
    obtain ⟨u, hu, v, hv, he⟩ := hsub
    have hsim : (A.part a b).Simple := IGBlueprint.Lib.N4_5B.simple_part hA.simple ha.le (hat.trans htb) hb1.le
    refine ⟨(.inl (c,z,δ,η,ε), u, v), a, b, ha.le, hat, htb, hb1.le,
      ⟨ok, hu.1, hv.1, hv.2, Or.inl ⟨hs, rfl⟩⟩, ?_, ?_⟩
    · change ((I.refLine p h s (.inl (c,z,δ,η,ε))).part u v).Simple
      rw [show (I.refLine p h s (.inl (c,z,δ,η,ε))).part u v = A.part a b from he]; exact hsim
    · change (A.part a b).subarc ((I.refLine p h s (.inl (c,z,δ,η,ε))).part u v)
      rw [show (I.refLine p h s (.inl (c,z,δ,η,ε))).part u v = A.part a b from he]
      exact ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, part_one _⟩
  · obtain ⟨c, ε, y, a, b, hε, h2, hy, hcase, hr, htb, hb1, hsub⟩ := hA.follows.2 t ⟨ht.1.le, ht.2⟩ hb
    rcases hcase with ⟨h0, _, _⟩ | ⟨ha, hat, hx⟩
    · exact absurd h0 ht.1.ne'
    have ok : I.refOk p s (.inr (c,ε,y)) := ⟨hε, h2, hy, Or.inr hx, hr⟩
    refine ⟨(.inr (c,ε,y), 0, 1), a, b, ha.le, hat, htb, hb1.le,
      ⟨ok, le_rfl, zero_le_one, le_rfl, Or.inr ⟨hb, rfl, rfl, rfl⟩⟩, ?_, ?_⟩
    · rw [part_one]; exact hI.simple _ ok
    · rw [part_one]; exact hsub

theorem Follower.nested (hI : I.NestInput p h s) (hA : I.Follower p h s A) (hB : I.Follower p h s B) :
    A.Prefix B ∨ B.Prefix A := by
  have h0 : A.run 0 = B.run 0 := hA.start.trans hB.start.symm
  obtain ⟨c, ε, a, ha, ok, hpA⟩ := hA.first
  obtain ⟨c', ε', b, hb, ok', hpB⟩ := hB.first
  have h1 := hI.start c ε c' ε' ok ok'
  have h2 := hI.start c' ε' c ε ok' ok
  refine nested_of_pieces (fun i : RefIx × ℝ × ℝ => (I.refLine p h s i.1).part i.2.1 i.2.2)
    (I.pieceOk p s) hA.simple hB.simple h0 ?_ (hA.pieces hI) (hB.pieces hI) ?_
  · exact beg_of_pieces hA.simple hB.simple (hI.simple _ ok) (hI.simple _ ok') ha hb hpA hpB
      (h1.1.trans hA.start.symm) (h2.1.trans hB.start.symm) h0 h1.2
  · rintro x ⟨i | i, u, v⟩ ⟨j | j, u', v'⟩ ⟨hi, hu, huv, hv, hxi⟩ ⟨hj, hu', huv', hv', hxj⟩ hSi hSj
    · exact hI.rays i j hi hj u v u' v' hu huv hv hu' huv' hv' hSi hSj
    · rcases hxi with ⟨hxi, _⟩ | ⟨_, h, _⟩
      · rcases hxj with ⟨_, h⟩ | ⟨hxj, _⟩
        · simp at h
        · exact (I.strip_base_false hxi hxj).elim
      · simp at h
    · rcases hxj with ⟨hxj, _⟩ | ⟨_, h, _⟩
      · rcases hxi with ⟨_, h⟩ | ⟨hxi, _⟩
        · simp at h
        · exact (I.strip_base_false hxj hxi).elim
      · simp at h
    · rcases hxi with ⟨_, h⟩ | ⟨_, _, rfl, rfl⟩
      · simp at h
      rcases hxj with ⟨_, h⟩ | ⟨_, _, rfl, rfl⟩
      · simp at h
      simp only [part_one]
      exact hI.edges i j hi hj

theorem follower_of_lineBefore (hA : I.lineBefore p h s A) : I.Follower p h s A :=
  ⟨hA.1, hA.2.1, fun _ ht => hA.2.2.2.1 (mem_image_of_mem _ ⟨ht.1, ht.2.le⟩), hA.2.2.2.2⟩

theorem follower_of_graphAt (hA : I.graphAt p h s A) : I.Follower p h s A := by
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := hA
  refine ⟨h1, h2, fun t ht => ?_, h6⟩
  rcases h5 (mem_image_of_mem A.run ⟨ht.1, ht.2.le⟩) with h7 | h7
  · exact h7
  · have : A.firstTime I.oneEdge ≤ t := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨ht.1, ht.2.le⟩, h7⟩)
      rintro x (rfl | hx)
      exacts [zero_le_one, hx.1.1]
    exact absurd (h4 ▸ this) (not_le.2 ht.2)

theorem lineBefore_nested (hI : I.NestInput p h s) (hA : I.lineBefore p h s A) (hB : I.lineBefore p h s B) :
    A.Prefix B ∨ B.Prefix A :=
  (follower_of_lineBefore hA).nested hI (follower_of_lineBefore hB)

theorem graphAt_unique (hI : I.NestInput p h s) (hA : I.graphAt p h s A) (hB : I.graphAt p h s B) : A = B := by
  rcases (follower_of_graphAt hA).nested hI (follower_of_graphAt hB) with h1 | h1
  · exact eq_of_prefix_of_firstTime hA.2.2.1 hB.2.2.2.1 h1
  · exact (eq_of_prefix_of_firstTime hB.2.2.1 hA.2.2.2.1 h1).symm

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

/-- The facts on a cut used for the disc rays: the window is admissible, and on the open strip the conformal map
`logPoint` is holomorphic, takes values in the window, is injective on heights less than one turn, and the mean and
the correction of the angle are harmonic. -/
structure RayFacts (p : PairParameters) (I : AnnularCut) : Prop where
  admissible : LQGMetric.ZBAdmissible I.window
  mean : Harmonic (points I.window) (I.physicalMean p)
  diff : DifferentiableOn ℂ (localCoord (I.logPoint ∘ value)) I.openStrip
  inj : ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, localCoord (I.logPoint ∘ value) x = localCoord (I.logPoint ∘ value) y →
    |x.im - y.im| < fullTurn → x = y
  maps : MapsTo (localCoord (I.logPoint ∘ value)) I.openStrip (points I.window)
  angle : Harmonic I.openStrip fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w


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

/-- The facts on a cut used for the lines from the left edge. -/
structure EdgeFacts (p : PairParameters) (I : AnnularCut) : Prop where
  ray : I.RayFacts p
  modulus : 0 < I.modulus
  read : ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w) - γ p*(I.diskLift w).im
    - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im
  bounded : ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C
  bank : ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver+fullTurn*j ∧ y ≠ I.force+fullTurn*j) →
    Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (leftHeight p I y+γ p*y))
  far : ∀ y : ℝ, ∀ K ⊆ points I.window, IsCompact K →
    ∀ᶠ w in 𝓝[I.openStrip] ((y : ℂ)*Complex.I), localCoord (I.logPoint ∘ value) w ∉ K

theorem finite_jumps (d m ρ : ℝ) : {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = d+fullTurn*j}.Finite := by
  have h2 : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
  refine ((Finset.Icc ⌊(m-ρ-d)/fullTurn⌋ ⌈(m+ρ-d)/fullTurn⌉).finite_toSet.image
    fun j : ℤ => -(d+fullTurn*j)).subset ?_
  rintro t ⟨ht, j, hj⟩
  have h := abs_lt.1 ht
  refine ⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩), by show -(d+fullTurn*j) = t; linarith⟩
  · have h1 : (m-ρ-d)/fullTurn ≤ j := by
      rw [div_le_iff₀ h2]; linarith [h.2, mul_comm fullTurn (j : ℝ)]
    exact_mod_cast (Int.floor_le _).trans h1
  · have h1 : (j : ℝ) ≤ (m+ρ-d)/fullTurn := by
      rw [le_div_iff₀ h2]; linarith [h.1, mul_comm fullTurn (j : ℝ)]
    exact_mod_cast h1.trans (Int.le_ceil _)

/-- The left heights between two heights are steps. -/
theorem exists_steps (p : PairParameters) (I : AnnularCut) {lo hi : ℝ} (h : lo ≤ hi) :
    ∃ b : Steps, b.valid ∧ ∀ x ∉ b.changes, b.value x = leftHeight p I (max lo (min hi (-x)))+π*chi p.q/2 := by
  classical
  have h2 : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
  set m : ℝ := (lo+hi)/2 with hm
  set ρ : ℝ := (hi-lo)/2+1 with hρ
  set J : Set ℝ := {-lo, -hi} ∪ {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.driver+fullTurn*j} ∪
    {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.force+fullTurn*j} with hJ
  have hJf : J.Finite := (((Set.finite_singleton _).insert _).union (finite_jumps _ _ _)).union
    (finite_jumps _ _ _)
  refine ⟨⟨fun x => leftHeight p I (max lo (min hi (-x)))+π*chi p.q/2, hJf.toFinset⟩, ?_, fun _ _ => rfl⟩
  intro y hy
  rw [Set.Finite.mem_toFinset] at hy
  simp only [hJ, mem_union, mem_insert_iff, mem_singleton_iff, mem_setOf_eq, not_or] at hy
  obtain ⟨⟨⟨hylo, hyhi⟩, hd⟩, hf⟩ := hy
  have hn : Tendsto (fun z : ℝ => -z) (𝓝 y) (𝓝 (-y)) := continuous_neg.tendsto y
  rcases lt_trichotomy (-y) lo with h1 | h1 | h1
  · filter_upwards [hn.eventually (Iio_mem_nhds h1)] with z hz
    show _ + _ = _ + _
    rw [max_eq_left ((min_le_right _ _).trans hz.le), max_eq_left ((min_le_right _ _).trans h1.le)]
  · exact absurd (show y = -lo by linarith) hylo
  rcases lt_trichotomy (-y) hi with h3 | h3 | h3
  swap
  · exact absurd (show y = -hi by linarith) hyhi
  swap
  · filter_upwards [hn.eventually (Ioi_mem_nhds h3)] with z hz
    show _ + _ = _ + _
    rw [min_eq_left hz.le, min_eq_left h3.le]
  have hin : |y+m| < ρ := by
    rw [abs_lt, hm, hρ]; constructor <;> linarith
  set n : ℤ := ⌊(-y-I.driver)/fullTurn⌋ with hnn
  have hnd : (n : ℝ) ≠ (-y-I.driver)/fullTurn := fun e => by
    rw [eq_div_iff h2.ne'] at e
    exact hd ⟨hin, n, by linarith [mul_comm fullTurn (n : ℝ)]⟩
  have hfl : ∀ᶠ z in 𝓝 y, ⌊(-z-I.driver)/fullTurn⌋ = n := by
    have h4 : (n : ℝ) < (-y-I.driver)/fullTurn := lt_of_le_of_ne (Int.floor_le _) hnd
    have h5 : (-y-I.driver)/fullTurn < n+1 := Int.lt_floor_add_one _
    have hc : Tendsto (fun z : ℝ => (-z-I.driver)/fullTurn) (𝓝 y) (𝓝 ((-y-I.driver)/fullTurn)) :=
      (hn.sub_const _).div_const _
    filter_upwards [hc.eventually (Ioo_mem_nhds h4 h5)] with z hz
    exact Int.floor_eq_iff.2 ⟨hz.1.le, hz.2⟩
  have hfo : -y-fullTurn*n ≠ I.force := fun e => hf ⟨hin, n, by linarith⟩
  have hif : ∀ᶠ z in 𝓝 y, (-z-fullTurn*n < I.force) = (-y-fullTurn*n < I.force) := by
    have hc : Tendsto (fun z : ℝ => -z-fullTurn*n) (𝓝 y) (𝓝 (-y-fullTurn*n)) := hn.sub_const _
    rcases lt_or_gt_of_ne hfo with h4 | h4
    · filter_upwards [hc.eventually (Iio_mem_nhds h4)] with z hz
      exact propext (iff_of_true hz h4)
    · filter_upwards [hc.eventually (Ioi_mem_nhds h4)] with z hz
      exact propext (iff_of_false (not_lt.2 hz.le) (not_lt.2 h4.le))
  filter_upwards [hn.eventually (Ioo_mem_nhds h1 h3), hfl, hif] with z hz hz1 hz2
  show _ + _ = _ + _
  rw [max_eq_right (le_min h hz.1.le), min_eq_right hz.2.le, max_eq_right (le_min h h1.le),
    min_eq_right h3.le]
  simp only [leftHeight, hz1, ← hnn, hz2]

theorem halfDisc_eq (c ε : ℝ) : halfDisc c ε = halfBall (-c) ε := by
  refine TopologicalSpace.Opens.ext ?_
  show interior {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} = ball ((-c : ℝ) : ℂ) ε ∩ {z : ℂ | 0 < z.im}
  have e : {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} = ball ((-c : ℝ) : ℂ) ε ∩ {z : ℂ | 0 < z.im} := by
    ext z
    rw [mem_inter_iff, mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add]
    exact and_comm
  rw [e]
  exact (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).interior_eq

/-- The chart of the left edge on a half disc of the strip. -/
theorem edge_chart (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m ρ : ℝ} (hρ : ρ ≤ min π I.modulus) :
    let f := fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ)
    MapsTo (fun ζ => -Complex.I*ζ) (points (halfBall (-m) ρ)) I.openStrip ∧
      DifferentiableOn ℂ f (points (halfBall (-m) ρ)) ∧ InjOn f (points (halfBall (-m) ρ)) ∧
      MapsTo f (points (halfBall (-m) ρ)) (points I.window) ∧
      InnerProductSpace.HarmonicOnNhd (fun ζ => -(-γ p*(I.diskLift (-Complex.I*ζ)).im
        -chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)) (points (halfBall (-m) ρ)) := by
  intro f
  have hre : ∀ ζ : ℂ, (-Complex.I*ζ).re = ζ.im := fun ζ => by simp
  have him : ∀ ζ : ℂ, (-Complex.I*ζ).im = -ζ.re := fun ζ => by simp
  have hn : ∀ ζ ∈ points (halfBall (-m) ρ), ‖ζ+m‖ < ρ := fun ζ hζ => by
    have h := hζ.1
    rwa [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h
  have hrm : ∀ ζ ∈ points (halfBall (-m) ρ), |ζ.re+m| < ρ := fun ζ hζ =>
    (show |ζ.re+m| ≤ ‖ζ+m‖ by simpa using Complex.abs_re_le_norm (ζ+m)).trans_lt (hn ζ hζ)
  have hS : MapsTo (fun ζ => -Complex.I*ζ) (points (halfBall (-m) ρ)) I.openStrip := by
    intro ζ hζ
    have h1 : ζ.im ≤ ‖ζ+m‖ := by
      have := Complex.im_le_norm (ζ+m)
      rwa [add_im, ofReal_im, add_zero] at this
    show (-Complex.I*ζ).re ∈ Ioo 0 I.modulus
    rw [hre]
    exact ⟨hζ.2, (h1.trans_lt (hn ζ hζ)).trans_le (hρ.trans (min_le_right _ _))⟩
  have hdS : Differentiable ℂ fun ζ : ℂ => -Complex.I*ζ := differentiable_id.const_mul _
  refine ⟨hS, hI.ray.diff.comp hdS.differentiableOn hS, fun x hx y hy e => ?_,
    fun ζ hζ => hI.ray.maps (hS hζ), fun ζ hζ => ?_⟩
  · have h1 : |(-Complex.I*x).im - (-Complex.I*y).im| < fullTurn := by
      rw [him, him]
      show _ < 2*π
      have h2 := abs_lt.1 (hrm x hx)
      have h3 := abs_lt.1 (hrm y hy)
      have h4 := hρ.trans (min_le_left _ _)
      rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (hI.ray.inj _ (hS hx) _ (hS hy) e h1)
  · have h1 := IGBlueprint.Lib.N4_1.harmonicAt_comp (hI.ray.angle _ (hS hζ)) (hdS.analyticAt ζ)
    have h2 := h1.neg.sub (InnerProductSpace.harmonicAt_const (x := ζ) (π*chi p.q/2))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h2
    show -(-γ p*(I.diskLift (-Complex.I*z)).im - chi p.q*I.diskTurn (-Complex.I*z)) - π*chi p.q/2 = _
    ring

/-- **The law of the edge field** next to the half-plane field with the same steps near by. -/
theorem edge_ac (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hρ : ρ ≤ min π I.modulus) (b : Steps) (hb : b.valid) {G : Set ℝ} (hG : G.Finite)
    (hagree : ∀ t : ℝ, |t+m| < ρ → t ∉ G → b.value t = leftHeight p I (-t)+π*chi p.q/2) :
    Equivalent ((I.gaussian p).map fun h => I.edgeField p h m R) (b.law.map (restrictField (halfDisc m R))) := by
  suffices ∀ D : Window, D = halfBall (-m) R → Equivalent ((I.gaussian p).map fun h =>
      pullAdd D (fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ))
        (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) h)
      (b.law.map (restrictField D)) from this _ (halfDisc_eq m R)
  rintro D rfl
  have hbm := IGBlueprint.Lib.N25_6Fin.mean_spec hb
  obtain ⟨hS, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) hρ
  set f := fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ) with hf
  set β := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2 with hβ
  have hco : (fun h : Fld I.window => pullAdd (halfBall (-m) R) f β h) =
      coordField (halfBall (-m) R) f (fun ζ => -β ζ) 1 := by
    funext h
    show _ = pullAdd (halfBall (-m) R) f (fun z => -1 * -β z) h
    exact congrArg (fun g => pullAdd (halfBall (-m) R) f g h) (funext fun z => by ring)
  rw [hco]
  have hne : (points I.window).Nonempty := by
    have h0 := hI.modulus
    exact ⟨_, hI.ray.maps (show ((I.modulus/2 : ℝ) : ℂ) ∈ I.openStrip by
      show ((I.modulus/2 : ℝ) : ℂ).re ∈ Ioo 0 I.modulus
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩)⟩
  set F : Set ℝ := G ∪ {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.driver+fullTurn*j} ∪
    {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.force+fullTurn*j} ∪ (b.changes : Set ℝ) with hFdef
  have hF : F.Finite := ((hG.union (finite_jumps _ _ _)).union (finite_jumps _ _ _)).union
    b.changes.finite_toSet
  have hread : ∀ ζ ∈ points (halfBall (-m) ρ), I.physicalMean p (f ζ) - 1 * -β ζ =
      I.regularMean p (-Complex.I*ζ) - γ p*(-ζ.re) + π*chi p.q/2 := by
    intro ζ hζ
    have h1 := hI.read _ (hS hζ)
    have h2 : (-Complex.I*ζ).im = -ζ.re := by simp
    rw [h2] at h1
    show I.physicalMean p (localCoord (I.logPoint ∘ value) (-Complex.I*ζ)) - 1 * -β ζ = _
    simp only [hβ]
    linear_combination h1
  have hnear : ∀ t : ℝ, |t+m| < ρ → ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), z ∈ points (halfBall (-m) ρ) := by
    intro t ht
    have h1 : (t : ℂ) ∈ ball ((-m : ℝ) : ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h1), self_mem_nhdsWithin]
      with z hz hzH using ⟨hz, hzH⟩
  have hto : ∀ t : ℝ, |t+m| < ρ → Tendsto (fun ζ => -Complex.I*ζ) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝[I.openStrip] (((-t : ℝ) : ℂ)*Complex.I)) := by
    intro t ht
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (hnear t ht).mono fun z hz => hS hz⟩
    have h1 : -Complex.I*(t : ℂ) = ((-t : ℝ) : ℂ)*Complex.I := by push_cast; ring
    rw [← h1]
    exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  refine equivalent_halfBall (x := -m) (ρ := ρ) (ε := R) (σ := 1) (U := I.window) (m := I.physicalMean p)
    (M := b.mean) (a := fun ζ => -β ζ) (f := f) hR hRρ hF ⟨hne, hI.ray.admissible⟩ hI.ray.mean hfd hfi hfU ha
    hbm.1 ?_ ?_ ?_
  · intro t ht K hK hKc
    rw [sub_neg_eq_add] at ht
    exact (hto t ht).eventually (hI.far (-t) K hK hKc)
  · obtain ⟨C, hC⟩ := hI.bounded
    obtain ⟨Cb, hCb⟩ := hbm.2.1
    refine ⟨C + |γ p| * (ρ + |m|) + |π*chi p.q/2| + Cb, fun ζ hζ => ?_⟩
    rw [hread ζ hζ]
    have h1 := hC _ (hS hζ)
    have h2 := hCb ζ hζ.2
    have h3 : |ζ.re| ≤ ρ + |m| := by
      have h4 : |ζ.re + m| ≤ ‖ζ + m‖ := by simpa using Complex.abs_re_le_norm (ζ+m)
      have h5 : ‖ζ+m‖ < ρ := by
        have h := hζ.1
        rwa [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h
      have h6 := abs_sub (ζ.re+m) m
      rw [add_sub_cancel_right] at h6
      linarith
    have h4 : |γ p * -ζ.re| ≤ |γ p| * (ρ + |m|) := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) h2)
    exact (abs_sub _ _).trans (add_le_add h1 h4)
  · intro t ht htF
    rw [sub_neg_eq_add] at ht
    simp only [hFdef, mem_union, mem_setOf_eq, not_or, Finset.mem_coe] at htF
    obtain ⟨⟨⟨htG, htd⟩, htf⟩, htb⟩ := htF
    have hy : ∀ j : ℤ, -t ≠ I.driver+fullTurn*j ∧ -t ≠ I.force+fullTurn*j := fun j =>
      ⟨fun e => htd ⟨ht, j, e⟩, fun e => htf ⟨ht, j, e⟩⟩
    have h1 := (hI.bank (-t) hy).comp (hto t ht)
    have h2 : Tendsto (fun z : ℂ => γ p*(-z.re)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (γ p*(-t))) := by
      have h3 : Continuous fun z : ℂ => γ p*(-z.re) := continuous_const.mul Complex.continuous_re.neg
      have h4 := (h3.tendsto (t : ℂ)).mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H))
      rwa [ofReal_re] at h4
    have h5 := ((h1.sub h2).add_const (π*chi p.q/2)).sub (hbm.2.2 t htb)
    rw [show leftHeight p I (-t) + γ p*(-t) - γ p*(-t) + π*chi p.q/2 - b.value t = 0 by
      rw [hagree t ht htG]; ring] at h5
    refine h5.congr' ?_
    filter_upwards [hnear t ht] with z hz
    rw [hread z hz]
    rfl

/-- **Transfer.** What holds for the half-plane field in the half disc holds for the edge field. -/
theorem edge_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hρ : ρ ≤ min π I.modulus) (b : Steps) (hb : b.valid) {G : Set ℝ} (hG : G.Finite)
    (hagree : ∀ t : ℝ, |t+m| < ρ → t ∉ G → b.value t = leftHeight p I (-t)+π*chi p.q/2)
    {Q : Fld (halfDisc m R) → Prop} (h : ∀ᵐ h' ∂b.law, Q (restrictField (halfDisc m R) h')) :
    ∀ᵐ h ∂I.gaussian p, Q (I.edgeField p h m R) := by
  have hac := edge_ac p I hI hR hRρ hρ b hb hG hagree
  have hbm := IGBlueprint.Lib.N25_6Fin.mean_spec hb
  have hb1 : IsProbabilityMeasure b.law := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
    (ContinuousOn.locallyIntegrableOn (fun z hz => (hbm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet)
  have hle : halfDisc m R ≤ hWin := fun z hz => by
    rw [halfDisc_eq] at hz
    exact hz.2
  have hrm : Measurable (restrictField (U := hWin) (halfDisc m R)) :=
    IGBlueprint.Lib.N25_2.measurable_restrictField hle
  have : StandardBorelSpace (Fld hWin) := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (halfDisc m R)) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty (Fld hWin) := ⟨0⟩
  have hq := IGBlueprint.Lib.N79_1Angle.ae_map_of_ae hrm h
  have haem : AEMeasurable (fun h => I.edgeField p h m R) (I.gaussian p) := by
    obtain ⟨-, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) (ρ := R) (hRρ.le.trans hρ)
    rw [← halfDisc_eq] at hfd hfi hfU ha
    refine (IGBlueprint.Lib.N25_6.measurable_pullAdd_window hfd hfi hfU ?_).aemeasurable
    refine (ContinuousOn.neg fun z hz => (ha z hz).1.continuousAt.continuousWithinAt).congr fun z _ => ?_
    exact (neg_neg _).symm
  exact ae_of_ae_map haem (hac.1.ae_le hq)

/-- The words on one half-plane field which give the lines from the left edge. -/
structure EdgeWords (p : PairParameters) (I : AnnularCut) (s : Bool) : Prop where
  /-- every line has its measurable version in the half disc -/
  member : ∀ c ε y, I.refOk p s (.inr (c,ε,y)) → ∃ F, I.EdgeVersion p s c ε y F
  /-- E1 -/
  simple : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) → ∀ᵐ h ∂(I.edgeSteps p c ε).law,
    (((I.edgeSteps p c ε).line p.q (-y) (pathAngle p s) h).through (halfD c ε)ᶜ).Simple
  /-- T: the version in the half disc depends only on the steps near by -/
  trans : ∀ b b' : Steps, b.valid → b'.valid → ∀ c ε x θ : ℝ, 0 < ε → 2*ε < π →
    (b.word p.q x θ).ready → |x+c| < ε →
    (∀ t ∈ Icc (-c-2*ε) (-c+2*ε), t ∉ b.changes → t ∉ b'.changes → b.value t = b'.value t) →
    ∀ F : Fld (halfDisc c ε) → Curve, Measurable F →
    (∀ᵐ h ∂b.law, F (restrictField (halfDisc c ε) h) = (b.line p.q x θ h).through (halfD c ε)ᶜ) →
    ∀ᵐ h ∂b'.law, F (restrictField (halfDisc c ε) h) = (b'.line p.q x θ h).through (halfD c ε)ᶜ
  /-- E3 -/
  noBranch : ∀ b : Steps, b.valid → ∀ x x' θ : ℝ, ∀ᵐ h ∂b.law, ∀ S S' : Set Sph,
    ((b.line p.q x θ h).through S).Simple → ((b.line p.q x' θ h).through S').Simple →
    NoBranch ((b.line p.q x θ h).through S) ((b.line p.q x' θ h).through S')
  /-- E4 -/
  start : ∀ b : Steps, b.valid → ∀ x θ : ℝ, ∀ᵐ h ∂b.law, ∀ a ε a' ε' : ℝ, |x+a| < ε → |x+a'| < ε' →
    ((b.line p.q x θ h).through (halfD a ε)ᶜ).run 0 = pt (x : ℂ) ∧
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        ((b.line p.q x θ h).through (halfD a ε)ᶜ).run '' Icc 0 u =
          ((b.line p.q x θ h).through (halfD a' ε')ᶜ).run '' Icc 0 v

/-- The line of an index, before the rotation. -/
def rawLine (p : PairParameters) (I : AnnularCut) (s : Bool) (c ε y : ℝ) (h : Fld I.window) : Curve :=
  Classical.epsilon (I.EdgeVersion p s c ε y) (I.edgeField p h c ε)

theorem edgeSteps_spec (p : PairParameters) (I : AnnularCut) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (I.edgeSteps p c ε).valid ∧ ∀ x ∉ (I.edgeSteps p c ε).changes, (I.edgeSteps p c ε).value x =
      leftHeight p I (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2 :=
  Classical.epsilon_spec (p := fun b : Steps => b.valid ∧ ∀ x : ℝ, x ∉ b.changes →
    b.value x = leftHeight p I (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2)
    (exists_steps p I (by linarith))

theorem rot_start_pt (y : ℝ) : rot (pt ((-y : ℝ) : ℂ)) = pt ((y : ℂ)*Complex.I) := by
  rw [rot_pt]
  congr 1
  push_cast
  ring

/-- **One line.** Its version is simple, starts at its root and stays in the closed half disc. -/
theorem line_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s)
    (c ε : ℚ) (y : ℝ) (hok : I.refOk p s (.inr (c,ε,y))) :
    ∀ᵐ h ∂I.gaussian p, (I.rawLine p s c ε y h).Simple ∧ (I.rawLine p s c ε y h).run 0 = pt ((-y : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (I.rawLine p s c ε y h).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
  obtain ⟨hε, h2, hy, -, -⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  set F := Classical.epsilon (I.EdgeVersion p s c ε y) with hFd
  have hb := edgeSteps_spec p I c hε'
  have hx : |(-y) + (c : ℝ)| < ε := by rwa [show (-y) + (c : ℝ) = -(y - c) by ring, abs_neg]
  refine edge_ae p I hI (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2.le _ hb.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => ?_)
    (Q := fun x => (F x).Simple ∧ (F x).run 0 = pt ((-y : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (F x).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε) ?_
  · have h3 := abs_lt.1 ht
    rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  · filter_upwards [hF.2, w.simple c ε y hok, w.start _ hb.1 (-y) (pathAngle p s)] with h h1 h3 h4
    have h0 := (h4 c ε c ε hx hx).1
    rw [h1]
    exact ⟨h3, h0, through_mem hx h0⟩

/-- **Two lines** whose half discs overlap: no branching, and from one height they begin together. -/
theorem pair_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s)
    (c ε : ℚ) (y : ℝ) (c' ε' : ℚ) (y' : ℝ) (hok : I.refOk p s (.inr (c,ε,y))) (hok' : I.refOk p s (.inr (c',ε',y')))
    (hov : |(c : ℝ) - c'| < ε + ε') :
    ∀ᵐ h ∂I.gaussian p, (I.rawLine p s c ε y h).Simple → (I.rawLine p s c' ε' y' h).Simple →
      NoBranch (I.rawLine p s c ε y h) (I.rawLine p s c' ε' y' h) ∧
      (y' = y → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.rawLine p s c ε y h).run '' Icc 0 u = (I.rawLine p s c' ε' y' h).run '' Icc 0 v) := by
  obtain ⟨hε, h2, hy, -, hrd⟩ := id hok
  obtain ⟨hε', h2', hy', -, hrd'⟩ := id hok'
  have hxc : |(-y) + (c : ℝ)| < ε := by rwa [show (-y) + (c : ℝ) = -(y - c) by ring, abs_neg]
  have hxc' : |(-y') + (c' : ℝ)| < ε' := by rwa [show (-y') + (c' : ℝ) = -(y' - c') by ring, abs_neg]
  have e0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have e0' : (0 : ℝ) < ε' := by exact_mod_cast hε'
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  have hF' := Classical.epsilon_spec (w.member c' ε' y' hok')
  set F := Classical.epsilon (I.EdgeVersion p s c ε y) with hFd
  set F' := Classical.epsilon (I.EdgeVersion p s c' ε' y') with hFd'
  set lo := min ((c : ℝ) - ε) (c' - ε') with hlo
  set hi := max ((c : ℝ) + ε) (c' + ε') with hhi
  set m := (lo + hi)/2 with hm
  set R := (hi - lo)/2 with hR
  have l1 : lo ≤ (c : ℝ) - ε := min_le_left _ _
  have l2 : lo ≤ (c' : ℝ) - ε' := min_le_right _ _
  have u1 : (c : ℝ) + ε ≤ hi := le_max_left _ _
  have u2 : (c' : ℝ) + ε' ≤ hi := le_max_right _ _
  have hR0 : 0 < R := by rw [hR]; linarith
  have hπ := min_le_left π I.modulus
  have hsum : (ε : ℝ) + ε' < min π I.modulus := by linarith
  have hRs : R < ε + ε' := by
    have h3 := abs_lt.1 hov
    rw [hR, hlo, hhi]
    rcases max_cases ((c : ℝ) + ε) (c' + ε') with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases min_cases ((c : ℝ) - ε) (c' - ε') with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith [h3.1, h3.2]
  have hRm : R < min π I.modulus := hRs.trans hsum
  -- one half disc contains both
  have hcm : |(c : ℝ) - m| + ε ≤ R := by
    have : |(c : ℝ) - m| ≤ R - ε := abs_le.2 ⟨by rw [hm, hR]; linarith, by rw [hm, hR]; linarith⟩
    linarith
  have hcm' : |(c' : ℝ) - m| + ε' ≤ R := by
    have : |(c' : ℝ) - m| ≤ R - ε' := abs_le.2 ⟨by rw [hm, hR]; linarith, by rw [hm, hR]; linarith⟩
    linarith
  have hsub : ∀ {d δ : ℝ}, |d - m| + δ ≤ R → halfDisc d δ ≤ halfDisc m R := by
    intro d δ h z hz
    rw [halfDisc_eq] at hz ⊢
    refine ⟨?_, hz.2⟩
    have h1 := hz.1
    rw [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h1 ⊢
    have h3 : ‖z + (m : ℂ)‖ ≤ ‖z + (d : ℂ)‖ + |d - m| := by
      have h4 := norm_sub_le (z + (d : ℂ)) ((d : ℂ) - m)
      rwa [show z + (d : ℂ) - ((d : ℂ) - m) = z + m by ring, ← ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at h4
    linarith
  -- one set of steps agrees with both
  have hπ0 := Real.pi_pos
  obtain ⟨b, hb, hbv⟩ := exists_steps p I (lo := m - 2*π) (hi := m + 2*π) (by linarith)
  have hag : ∀ t : ℝ, |t + m| < 2*π → t ∉ b.changes → b.value t = leftHeight p I (-t)+π*chi p.q/2 := by
    intro t ht htb
    have h3 := abs_lt.1 ht
    rw [hbv t htb, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  have htr : ∀ d δ : ℚ, 0 < (δ : ℝ) → 2*(δ : ℝ) < π → |(d : ℝ) - m| + δ ≤ R → ∀ t ∈ Icc (-(d : ℝ) - 2*δ) (-(d : ℝ) + 2*δ),
      t ∉ (I.edgeSteps p d δ).changes → t ∉ b.changes → (I.edgeSteps p d δ).value t = b.value t := by
    intro d δ hδ hδ2 hdm t ht ht1 ht2
    have h3 := abs_le.1 (show |(d : ℝ) - m| ≤ R - δ by linarith)
    rw [(edgeSteps_spec p I d hδ).2 t ht1, hag t (abs_lt.2 ⟨by linarith [ht.1, h3.2], by linarith [ht.2, h3.1]⟩) ht2,
      min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
  have hv := w.trans _ b (edgeSteps_spec p I c e0).1 hb c ε (-y) (pathAngle p s) e0 (by linarith) hrd hxc
    (htr c ε e0 (by linarith) hcm) F hF.1 hF.2
  have hv' := w.trans _ b (edgeSteps_spec p I c' e0').1 hb c' ε' (-y') (pathAngle p s) e0' (by linarith) hrd' hxc'
    (htr c' ε' e0' (by linarith) hcm') F' hF'.1 hF'.2
  set Q : Fld (halfDisc m R) → Prop := fun X =>
    (F (restrictField (halfDisc c ε) X)).Simple → (F' (restrictField (halfDisc c' ε') X)).Simple →
      NoBranch (F (restrictField (halfDisc c ε) X)) (F' (restrictField (halfDisc c' ε') X)) ∧
      (y' = y → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (F (restrictField (halfDisc c ε) X)).run '' Icc 0 u =
          (F' (restrictField (halfDisc c' ε') X)).run '' Icc 0 v) with hQ
  have hQb : ∀ᵐ h ∂b.law, Q (restrictField (halfDisc m R) h) := by
    filter_upwards [hv, hv', w.noBranch b hb (-y) (-y') (pathAngle p s),
      w.start b hb (-y) (pathAngle p s)] with h h1 h3 h4 h5
    have r : ∀ d δ : ℝ, halfDisc d δ ≤ halfDisc m R →
        restrictField (halfDisc d δ) (restrictField (halfDisc m R) h) = restrictField (halfDisc d δ) h := by
      intro d δ hle
      have hR' : halfDisc m R ≤ hWin := fun z hz => by
        rw [halfDisc_eq] at hz
        exact hz.2
      refine DFunLike.ext _ _ fun φ => ?_
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle, IGBlueprint.Lib.N2_3R.restrictField_apply hR',
        IGBlueprint.Lib.N2_3R.restrictField_apply (hle.trans hR')]
      have e : (asTest (halfDisc m R) φ : ℂ → ℝ) = φ := funext (IGBlueprint.Lib.N4_7.asTest_apply hle φ)
      rw [e]
    simp only [hQ, r _ _ (hsub hcm), r _ _ (hsub hcm'), h1, h3]
    intro hs hs'
    refine ⟨h4 _ _ hs hs', fun e => ?_⟩
    subst e
    exact (h5 c ε c' ε' (by rwa [show (-y') + (c : ℝ) = -(y' - c) by ring, abs_neg])
      (by rwa [show (-y') + (c' : ℝ) = -(y' - c') by ring, abs_neg])).2
  have hQg := edge_ae p I hI (m := m) (R := R) (ρ := min π I.modulus) hR0 hRm le_rfl b hb
    (G := (b.changes : Set ℝ)) (Finset.finite_toSet _)
    (fun t ht htb => hag t (ht.trans_le (by linarith)) htb) (Q := Q) hQb
  have hres : ∀ d δ : ℝ, halfDisc d δ ≤ halfDisc m R → ∀ h : Fld I.window,
      restrictField (halfDisc d δ) (I.edgeField p h m R) = I.edgeField p h d δ := by
    intro d δ hle h
    obtain ⟨-, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) (ρ := R) hRm.le
    rw [← halfDisc_eq] at hfd hfi hfU ha
    refine IGBlueprint.Lib.N21_2.restrictField_pullAdd hle hfd hfi hfU ?_ h
    refine (ContinuousOn.neg fun z hz => (ha z hz).1.continuousAt.continuousWithinAt).congr fun z _ => ?_
    exact (neg_neg _).symm
  filter_upwards [hQg] with h h1
  simp only [hQ, hres _ _ (hsub hcm), hres _ _ (hsub hcm')] at h1
  exact h1

/-- **I1 (lines), I3 and I4** for almost every field. -/
theorem lines_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s) :
    ∀ᵐ h ∂I.gaussian p,
      (∀ i, I.refOk p s (.inr i) → (I.refLine p h s (.inr i)).Simple) ∧
      (∀ i j, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
        NoBranch (I.refLine p h s (.inr i)) (I.refLine p h s (.inr j))) ∧
      (∀ c ε c' ε' : ℚ, I.refOk p s (.inr (c,ε,I.startHeight s)) → I.refOk p s (.inr (c',ε',I.startHeight s)) →
        (I.edgeLine p s c ε (I.startHeight s) h).run 0 = I.start s ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (I.edgeLine p s c ε (I.startHeight s) h).run '' Icc 0 u =
              (I.edgeLine p s c' ε' (I.startHeight s) h).run '' Icc 0 v) := by
  set T : Set (ℚ × ℚ × ℝ) := univ ×ˢ (univ ×ˢ insert (I.startHeight s) (range ((↑) : ℚ → ℝ))) with hT
  have hTc : T.Countable := countable_univ.prod (countable_univ.prod ((countable_range _).insert _))
  have hmem : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) → ((c,ε,y) : ℚ × ℚ × ℝ) ∈ T := by
    intro c ε y hok
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    rcases hok.2.2.2.1 with h | ⟨x, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hx.symm⟩
  have h1 : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, I.refOk p s (.inr i) →
      (I.rawLine p s i.1 i.2.1 i.2.2 h).Simple ∧ (I.rawLine p s i.1 i.2.1 i.2.2 h).run 0 = pt ((-i.2.2 : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (I.rawLine p s i.1 i.2.1 i.2.2 h).run t ∈
        pt '' closedBall (-((i.1 : ℝ) : ℂ)) i.2.1 := by
    refine (ae_ball_iff hTc).2 fun i _ => ?_
    by_cases hok : I.refOk p s (.inr i)
    · filter_upwards [line_ae p I hI s w i.1 i.2.1 i.2.2 hok] with h hh _ using hh
    · exact Eventually.of_forall fun _ h => absurd h hok
  have h2 : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, ∀ j ∈ T, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
      |(i.1 : ℝ) - j.1| < i.2.1 + j.2.1 →
      (I.rawLine p s i.1 i.2.1 i.2.2 h).Simple → (I.rawLine p s j.1 j.2.1 j.2.2 h).Simple →
      NoBranch (I.rawLine p s i.1 i.2.1 i.2.2 h) (I.rawLine p s j.1 j.2.1 j.2.2 h) ∧
      (j.2.2 = i.2.2 → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.rawLine p s i.1 i.2.1 i.2.2 h).run '' Icc 0 u = (I.rawLine p s j.1 j.2.1 j.2.2 h).run '' Icc 0 v) := by
    refine (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hTc).2 fun j _ => ?_
    by_cases hok : I.refOk p s (.inr i) ∧ I.refOk p s (.inr j) ∧ |(i.1 : ℝ) - j.1| < i.2.1 + j.2.1
    · filter_upwards [pair_ae p I hI s w i.1 i.2.1 i.2.2 j.1 j.2.1 j.2.2 hok.1 hok.2.1 hok.2.2]
        with h hh _ _ _ using hh
    · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ hok
  filter_upwards [h1, h2] with h g1 g2
  -- the reference line is the rotated version
  have hmap : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) →
      I.refLine p h s (.inr (c,ε,y)) = (I.rawLine p s c ε y h).map rot := by
    intro c ε y hok
    have h3 := g1 _ (hmem c ε y hok) hok
    exact map_eq_rot fun t ht => ne_infty_of_mem (h3.2.2 t ht)
  refine ⟨fun ⟨c, ε, y⟩ hok => ?_, fun ⟨c, ε, y⟩ ⟨c', ε', y'⟩ hok hok' => ?_,
    fun c ε c' ε' hok hok' => ?_⟩
  · rw [hmap c ε y hok]
    exact rot_simple (g1 _ (hmem c ε y hok) hok).1
  · rw [hmap c ε y hok, hmap c' ε' y' hok']
    have a := g1 _ (hmem c ε y hok) hok
    have a' := g1 _ (hmem c' ε' y' hok') hok'
    refine noBranch_rot a.1 a'.1 ?_
    by_cases hov : |(c : ℝ) - c'| < ε + ε'
    · exact (g2 _ (hmem c ε y hok) _ (hmem c' ε' y' hok') hok hok' hov a.1 a'.1).1
    · exact noBranch_of_subsingleton a.1 a.2.2 a'.2.2 (subsingleton_discs (not_lt.1 hov))
  · have a := g1 _ (hmem c ε _ hok) hok
    have a' := g1 _ (hmem c' ε' _ hok') hok'
    have hov : |(c : ℝ) - c'| < ε + ε' := by
      have k := abs_lt.1 hok.2.2.1
      have k' := abs_lt.1 hok'.2.2.1
      rw [abs_lt]; constructor <;> linarith [k.1, k.2, k'.1, k'.2]
    have b := (g2 _ (hmem c ε _ hok) _ (hmem c' ε' _ hok') hok hok' hov a.1 a'.1).2 rfl
    have e : I.edgeLine p s c ε (I.startHeight s) h = (I.rawLine p s c ε (I.startHeight s) h).map rot :=
      hmap c ε _ hok
    have e' : I.edgeLine p s c' ε' (I.startHeight s) h = (I.rawLine p s c' ε' (I.startHeight s) h).map rot :=
      hmap c' ε' _ hok'
    rw [e, e']
    refine ⟨?_, begin_rot a.1 a'.1 b⟩
    rw [rot_start a.1, a.2.1, rot_start_pt]
    cases s <;> rfl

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

/-- A uniformization of `pt '' A` onto a region without the point at infinity, read in the plane. -/
theorem uniformization_coord {f : SphereMap} {A : Set ℂ} {V : Region} (h : IsUniformization f (pt '' A) V)
    (hp : pole ∉ V) :
    DifferentiableOn ℂ (localCoord f) A ∧ InjOn (localCoord f) A ∧ (∀ u ∈ A, f (pt u) = pt (localCoord f u)) ∧
      localCoord f '' A = pt ⁻¹' V := by
  obtain ⟨-, -, hb, -, hd⟩ := h
  have hpt : ∀ u ∈ A, f (pt u) = pt (localCoord f u) := fun u hu => by
    have h1 : f (pt u) ≠ OnePoint.infty := fun e => by
      have h2 := hb.mapsTo (mem_image_of_mem pt hu)
      rw [e] at h2
      exact hp h2
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
    show f (pt u) = pt (value (f (pt u)))
    rw [← hz]
    rfl
  have inj : Function.Injective pt := OnePoint.coe_injective
  refine ⟨fun u hu => ?_, fun x hx y hy e => ?_, hpt, Subset.antisymm ?_ ?_⟩
  · have h1 : f (pt u) ≠ pole := by
      rw [hpt u hu]
      exact OnePoint.coe_ne_infty _
    exact (hd u (mem_image_of_mem pt hu) h1).differentiableWithinAt
  · exact inj (hb.injOn (mem_image_of_mem pt hx) (mem_image_of_mem pt hy) (by rw [hpt x hx, hpt y hy, e]))
  · rintro _ ⟨u, hu, rfl⟩
    show pt (localCoord f u) ∈ V
    rw [← hpt u hu]
    exact hb.mapsTo (mem_image_of_mem pt hu)
  · intro z hz
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hb.surjOn hz
    exact ⟨u, hu, inj ((hpt u hu).symm.trans e)⟩

namespace AnnularCut

/-- The facts on a marked cut which need nothing about its field. -/
structure ChartFacts (I : AnnularCut) : Prop where
  admissible : LQGMetric.ZBAdmissible I.window
  diff : DifferentiableOn ℂ (localCoord (I.logPoint ∘ value)) I.openStrip
  inj : ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, localCoord (I.logPoint ∘ value) x = localCoord (I.logPoint ∘ value) y →
    |x.im - y.im| < fullTurn → x = y
  maps : MapsTo (localCoord (I.logPoint ∘ value)) I.openStrip (points I.window)
  modulus : 0 < I.modulus
  far : ∀ y : ℝ, ∀ K ⊆ points I.window, IsCompact K →
    ∀ᶠ w in 𝓝[I.openStrip] ((y : ℂ)*Complex.I), localCoord (I.logPoint ∘ value) w ∉ K

theorem chartFacts (I : AnnularCut) (hI : I.marked) : I.ChartFacts := by
  obtain ⟨hgood, hfill, hfc, hm, hext, -, -, -, -⟩ := hI
  obtain ⟨hp1, -, -, hψ, -⟩ := hgood
  set s := Real.exp (-I.modulus) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.2 (by linarith)
  -- the point at infinity is on the paths
  have hpo : pole ∉ I.outer.region := fun h => by
    have h1 : pole ∈ (I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ := connectedComponentIn_subset _ _ h
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hp1⟩)
  have hpr : pole ∉ I.region := fun h => hpo h.1
  have hext' : IsUniformization I.map (pt '' shell s) I.region := hext.1
  obtain ⟨hgd, hgi, hgpt, hgim⟩ := uniformization_coord hext' hpr
  obtain ⟨hkd, hki, hkpt, hkim⟩ := uniformization_coord (A := ball (0 : ℂ) 1) (V := I.outer.region) hψ.1 hpo
  have hop : IsOpen (pt ⁻¹' I.region) := hext'.2.1.1.preimage OnePoint.continuous_coe
  have hpw : points I.window = pt ⁻¹' I.region := hop.interior_eq
  -- the stub lies in the removed set
  have hsf : I.stub.trace ⊆ I.fill := fun x hx h => connectedComponentIn_subset _ _ h hx
  have htop : OnePoint.infty ∉ I.stub.trace := fun h => hpo (hfill (hsf h))
  have hne : ¬I.stub.trace.Subsingleton := by
    intro hsub
    have h0 : I.stub.run 0 ∈ I.stub.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1
      (show I.stub.run 0 ≠ OnePoint.infty from fun e => htop (e ▸ h0))
    have htr : I.stub.trace = {pt x} := hsub.eq_singleton_of_mem (by rw [show pt x = I.stub.run 0 from hx]; exact h0)
    have hcon : IsPreconnected ({pt x}ᶜ : Set Sph) := by
      have h1 : IsPreconnected (pt '' {x}ᶜ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) x).isPreconnected.image
          _ OnePoint.continuous_coe.continuousOn
      refine h1.subset_closure ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩ e
        exact hz (OnePoint.coe_injective e)
      · have h2 : Dense (pt '' ({x}ᶜ : Set ℂ)) :=
          OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe (dense_compl_singleton x)
        rw [h2.closure_eq]
        exact subset_univ _
    have hF : I.fill = {pt x} := by
      show (connectedComponentIn I.stub.traceᶜ pole)ᶜ = {pt x}
      have hpx : pole ∈ ({pt x}ᶜ : Set Sph) := (OnePoint.infty_ne_coe x)
      rw [htr, Subset.antisymm (connectedComponentIn_subset _ _)
        (hcon.subset_connectedComponentIn hpx Subset.rfl), compl_compl]
    have hxo : pt x ∈ I.outer.region := hfill (by rw [hF]; rfl)
    obtain ⟨b, hb, hbx⟩ : x ∈ localCoord I.outer.diskChart '' ball (0 : ℂ) 1 := by rw [hkim]; exact hxo
    refine not_puncture hs0 hs1 hgd hgi hkd hki hb ?_
    rw [hgim, hki.image_sdiff_subset (singleton_subset_iff.2 hb), hkim, image_singleton, hbx]
    ext z
    show pt z ∈ I.outer.region \ I.fill ↔ pt z ∈ I.outer.region ∧ z ∉ ({x} : Set ℂ)
    rw [hF]
    exact and_congr Iff.rfl (not_congr OnePoint.coe_eq_coe)
  have hS : ∀ w ∈ I.openStrip, Complex.exp (w - (I.modulus : ℂ)) ∈ shell s := by
    intro w hw
    have h1 : w.re ∈ Ioo 0 I.modulus := hw
    show s < ‖Complex.exp (w - (I.modulus : ℂ))‖ ∧ ‖Complex.exp (w - (I.modulus : ℂ))‖ < 1
    rw [Complex.norm_exp, sub_re, ofReal_re, hs, Real.exp_lt_exp, Real.exp_lt_one_iff]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hde : Differentiable ℂ fun w : ℂ => Complex.exp (w - (I.modulus : ℂ)) :=
    (differentiable_id.sub_const _).cexp
  refine ⟨?_, ?_, fun x hx y hy e h => ?_, fun w hw => ?_, hm, fun y K hK hKc => ?_⟩
  · refine zbAdmissible_of_curve htop hne fun z hz ht => ?_
    rw [hpw] at hz
    exact hz.2 (hsf ht)
  · exact hgd.comp hde.differentiableOn hS
  · have h1 := hgi (hS x hx) (hS y hy) e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : x.im - y.im = n * (2*π) := by
      have h3 := congrArg Complex.im hn
      simp [sub_im, add_im, mul_im] at h3
      linarith
    have h4 : n = 0 := by
      have h5 : |(n : ℝ)| * (2*π) < 1 * (2*π) := by
        rw [one_mul, ← abs_of_pos (show (0 : ℝ) < 2*π by positivity), ← abs_mul,
          abs_of_pos (show (0 : ℝ) < 2*π by positivity), ← h2]
        exact h
      have h6 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h5 (by positivity)
      have h7 : |n| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 h7
    rw [h4, Int.cast_zero, zero_mul, add_zero] at hn
    exact sub_left_injective hn
  · rw [hpw, ← hgim]
    exact ⟨_, hS w hw, rfl⟩
  · rw [hpw, ← hgim] at hK
    refine eventually_notMem (isOpen_shell s) hgd hgi hKc hK
      (x := Complex.exp ((y : ℂ)*Complex.I - (I.modulus : ℂ)))
      ((hde.continuous.tendsto _).mono_left nhdsWithin_le_nhds) (fun hx => ?_)
      (eventually_nhdsWithin_of_forall hS)
    have h1 := hx.1
    rw [Complex.norm_exp, sub_re, ofReal_re] at h1
    simp [hs] at h1

theorem rayFacts_of_marked (p : PairParameters) (I : AnnularCut) (hI : I.marked)
    (hmean : InnerProductSpace.HarmonicOnNhd (I.physicalMean p) (points I.window))
    (hangle : InnerProductSpace.HarmonicOnNhd (fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
      I.openStrip) : I.RayFacts p :=
  have h := I.chartFacts hI
  ⟨h.admissible, hmean, h.diff, h.inj, h.maps, hangle⟩

theorem edgeFacts_of_marked (p : PairParameters) (I : AnnularCut) (hI : I.marked) (hray : I.RayFacts p)
    (hread : ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w) - γ p*(I.diskLift w).im
      - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im)
    (hbounded : ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C)
    (hbank : ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver+fullTurn*j ∧ y ≠ I.force+fullTurn*j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (leftHeight p I y+γ p*y))) :
    I.EdgeFacts p :=
  have h := I.chartFacts hI
  ⟨hray, h.modulus, hread, hbounded, hbank, h.far⟩

end AnnularCut
end IGBlueprint
end Nc_CutRoot
end


section File_s1ReadAngle
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.AnnularCut
open IGBlueprint

/-- **angle**. -/
theorem angle_of_harmonic (p : PairParameters) (I : AnnularCut)
    (him : InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) I.openStrip)
    (hturn : InnerProductSpace.HarmonicOnNhd I.diskTurn I.openStrip) :
    InnerProductSpace.HarmonicOnNhd (fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
      I.openStrip := by
  have h := (him.const_smul (c := -γ p)).sub (hturn.const_smul (c := chi p.q))
  exact h

lemma deck_mem_openStrip (I : AnnularCut) (n : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) :
    deck n w ∈ I.openStrip := by
  have e : (deck n w).re = w.re := by simp [deck]
  show (deck n w).re ∈ Ioo 0 I.modulus
  rw [e]
  exact hw

lemma deck_deck (a b : ℤ) (w : ℂ) : deck a (deck b w) = deck (a+b) w := by
  unfold deck
  push_cast
  ring

lemma deck_zero' (w : ℂ) : deck 0 w = w := by simp [deck]

/-- A function on the strip with the period of one turn has it for every number of turns. -/
lemma periodic_deck {α : Type*} (I : AnnularCut) {f : ℂ → α}
    (h : ∀ w ∈ I.openStrip, f (deck 1 w) = f w) (n : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) :
    f (deck n w) = f w := by
  induction n using Int.induction_on generalizing w with
  | zero => rw [deck_zero']
  | succ k ih =>
    rw [add_comm, ← deck_deck, h _ (I.deck_mem_openStrip _ hw), ih hw]
  | pred k ih =>
    have h1 := h _ (I.deck_mem_openStrip (-(k:ℤ) - 1) hw)
    rw [deck_deck, show (1 : ℤ) + (-(k:ℤ) - 1) = -(k:ℤ) by ring, ih hw] at h1
    exact h1.symm

lemma logPoint_deck (I : AnnularCut) (n : ℤ) (w : ℂ) : I.logPoint (deck n w) = I.logPoint w := by
  unfold logPoint
  congr 2
  have e : deck n w - (I.modulus : ℂ) = (w - (I.modulus : ℂ)) + n * (2 * π * Complex.I) := by
    unfold deck fullTurn
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The points of the open strip are read in the region, and two of them with the same point differ
by whole turns. -/
lemma logPoint_read (I : AnnularCut) (hI : I.marked) :
    (∀ w ∈ I.openStrip, pt (value (I.logPoint w)) = I.logPoint w) ∧
      ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, I.logPoint x = I.logPoint y →
        ∃ n : ℤ, x = deck n y := by
  obtain ⟨hgood, -, -, -, hext, -⟩ := hI
  obtain ⟨hp1, -⟩ := hgood
  have hpole : pole ∉ I.region := fun h => by
    have h1 : pole ∈ (I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ :=
      connectedComponentIn_subset _ _ h.1
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hp1⟩)
  obtain ⟨⟨-, -, hb, -, -⟩, -⟩ := hext
  have hmem : ∀ w ∈ I.openStrip,
      pt (Complex.exp (w - (I.modulus : ℂ))) ∈ pt '' ring I.modulus := by
    intro w hw
    have h1 : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp]
      linarith [h1.1]
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_one_iff]
      linarith [h1.2]
  refine ⟨fun w hw => ?_, fun x hx y hy e => ?_⟩
  · have h1 : I.logPoint w ∈ I.region := hb.mapsTo (hmem w hw)
    have h2 : I.logPoint w ≠ OnePoint.infty := by
      intro e
      have e' : I.logPoint w = pole := e
      rw [e'] at h1
      exact hpole h1
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h2
    rw [← hz]
    rfl
  · have h1 := OnePoint.coe_injective (hb.injOn (hmem x hx) (hmem y hy) e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have e1 : x = y + n * (2 * π * Complex.I) := by linear_combination hn
    rw [e1]
    unfold deck fullTurn
    push_cast
    ring

/-- **read**. -/
theorem read_of_lift (p : PairParameters) (I : AnnularCut) (hI : I.marked)
    (hcyl : ∃ m, I.harmonicCylinder p m)
    (hshift : ∀ w ∈ I.openStrip, I.diskLift (deck 1 w) = deck 1 (I.diskLift w))
    (hturn : ∀ w ∈ I.openStrip, I.diskTurn (deck 1 w) = I.diskTurn w) :
    ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w)
      - γ p*(I.diskLift w).im - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im := by
  intro w hw
  have hreg : ∀ z ∈ I.openStrip, I.regularMean p (deck 1 z) = I.regularMean p z := by
    have h : I.harmonicCylinder p (I.regularMean p) := Classical.epsilon_spec hcyl
    exact h.2.1
  have him : ∀ z ∈ I.openStrip, (I.diskLift (deck 1 z)).im - (deck 1 z).im
      = (I.diskLift z).im - z.im := by
    intro z hz
    have e : ∀ u : ℂ, (deck 1 u).im = u.im + 2*π := fun u => by
      simp [deck, fullTurn]
    rw [hshift z hz, e, e]
    ring
  obtain ⟨hval, hinj⟩ := I.logPoint_read hI
  have hpt : pt (localCoord (I.logPoint ∘ value) w) = I.logPoint w := hval w hw
  set z := localCoord (I.logPoint ∘ value) w with hz
  set P : ℂ → Prop := fun v => v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧
    I.logPoint v = pt z with hP
  have hex : ∃ v, P v := by
    have h2 : (0:ℝ) < 2*π := by positivity
    refine ⟨deck (-⌊w.im/(2*π)⌋) w, I.deck_mem_openStrip _ hw, ?_, ?_⟩
    · have e : (deck (-⌊w.im/(2*π)⌋) w).im = 2*π * Int.fract (w.im/(2*π)) := by
        have h3 : (deck (-⌊w.im/(2*π)⌋) w).im = w.im - ⌊w.im/(2*π)⌋ * (2*π) := by
          simp [deck, fullTurn]
          ring
        rw [h3, Int.fract]
        field_simp
      rw [e]
      exact ⟨mul_nonneg h2.le (Int.fract_nonneg _),
        mul_lt_of_lt_one_right h2 (Int.fract_lt_one _)⟩
    · rw [logPoint_deck, hpt]
  have hspec : P (Classical.epsilon P) := Classical.epsilon_spec hex
  obtain ⟨n, hn⟩ := hinj _ hspec.1 w hw (hspec.2.2.trans hpt)
  have e1 : I.physicalMean p z = I.regularMean p (Classical.epsilon P)
      + γ p*((I.diskLift (Classical.epsilon P)).im - (Classical.epsilon P).im)
      + chi p.q*I.diskTurn (Classical.epsilon P) := rfl
  have a1 := I.periodic_deck hreg n hw
  have a2 := I.periodic_deck (f := fun v => (I.diskLift v).im - v.im) him n hw
  have a3 := I.periodic_deck hturn n hw
  rw [e1, hn, a1, a2, a3]
  ring

end IGBlueprint.AnnularCut

end
end File_s1ReadAngle


/-! ## Block Q: the lines in the strip (the author). Paper: `q-lines.md -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- the level `x` of the strip -/
def level (x : ℝ) : Set Sph := pt '' {z : ℂ | z.re = x}

/-- a line of path `s`, stopped at its first visit of the level `x` -/
def StoppedLine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (x : ℝ) (A : Curve) :=
  I.lineBefore p h s A ∧ A.finish ∈ level x ∧ A.firstTime (level x) = 1

/-- **The line is a piece of a generated plane ray which continues the stub** (general, 07:59Z). It speaks of the curve
alone. -/
def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- the part of the window left of the level `x'` -/
def collar (I : AnnularCut) (x' : ℝ) : Window := win (pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}))

/-- a point of the strip over the physical point `z` -/
def stripPoint (I : AnnularCut) (z : ℂ) : ℂ :=
  Classical.epsilon fun w : ℂ => w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z

/-! The reference disk is the EXTERIOR chart of the stub (not the annular chart): there the radial driver of the
reference continues the driver of the stub's ray. -/

/-- the driver is the height at which the ray's own driver reads the tip (`Q-TIP.md) -/
def ReadsTip (I : AnnularCut) (e : PlaneRay) : Prop :=
  Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I))
    (𝓝 (cis (e.w I.time)))

/-- the clause `marked` gets in Joint6; a named hypothesis until then -/
def TipRead (I : AnnularCut) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- a ray of which the stub is a prefix and which reads the tip at `driver` -/
def refRay (I : AnnularCut) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- from the strip to the exterior disk of the stub -/
def stubMap (I : AnnularCut) (w : ℂ) : ℂ := value ((refRay I).j I.time (I.logPoint w))

/-- continuous argument of `stubMap`, equal to the driver's angle at the tip -/
def refArg (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun a : ℂ → ℝ => ContinuousOn a I.openStrip ∧ (∀ w ∈ I.openStrip, ArgOf (a w) (stubMap I w)) ∧
    Tendsto a (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) (𝓝 ((refRay I).w I.time))

/-- continuous argument of its derivative, `π` more than `refArg` on the inner edge -/
def refTurn (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun b : ℂ → ℝ => Lift I.openStrip (stubMap I) b ∧
    Tendsto (fun w => b w - refArg I w) (𝓝[I.openStrip] ((((I.driver + I.force) / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 π)

/-- the angle of the force point in the exterior disk -/
def refForce (I : AnnularCut) : ℝ := limUnder (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)) (refArg I)

/-- the word of the radial reference: the tip and the force point of the cut, read in the exterior disk -/
def refWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  CircleWord.reciprocal ((refRay I).w I.time) (refForce I) p.ρ

/-- the physical point read in the exterior disk -/
def diskPoint (I : AnnularCut) (z : ℂ) : ℂ := stubMap I (stripPoint I z)

/-- what the change from the disk to the physical coordinate adds to the regular field: the insertion at `0` of the
disk field, the turning of the chart, and the two terms of `physicalMean` -/
def diskShift (p : PairParameters) (I : AnnularCut) (z : ℂ) : ℝ :=
  (refWord p I).strength p.q * refArg I (stripPoint I z) - chi p.q * refTurn I (stripPoint I z) +
    AnnularCut.γ p * (I.diskLift (stripPoint I z)).im + chi p.q * I.diskTurn (stripPoint I z)

/-- the regular disk field of the radial reference -/
def refLaw (p : PairParameters) (I : AnnularCut) : Measure DiskField :=
  gffLaw dWin ((refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2))

/-- the disk field read on the collar of the window -/
def toCollar (p : PairParameters) (I : AnnularCut) (x' : ℝ) (h : DiskField) : Fld (collar I x') :=
  pullAdd (collar I x') (diskPoint I) (diskShift p I) h

/-! ### Pieces -/

/-! ### w2: the exterior chart of the stub and the disk lift of a cut -/

open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The exterior chart of the stub read on the strip. -/
theorem ref_strip {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) (strip I.modulus) ∧ (∀ w ∈ strip I.modulus, stubMap I w ≠ 0) ∧
      (∀ w ∈ strip I.modulus, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ strip I.modulus, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip I.modulus, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ strip I.modulus, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      Tendsto (stubMap I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 (cis ((refRay I).w I.time))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, -, h1⟩ := cut_data hI he.1 he.2.1
  obtain ⟨hGd, hG0, hGlt, hGper, hGinj, hGmod, hGann, hGr⟩ := exterior_read hm hf hF hO hOc hpole hK
    hKne hc h1 (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w)) rfl
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨-, hLpt, -, -, -⟩ := logMap_props hF hV
  have heq : EqOn (stubMap I) (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w))
      (strip I.modulus) := fun w hw => by
    show value ((refRay I).j I.time (I.logPoint w)) =
      value ((refRay I).j I.time (pt (logMap I.modulus I.map w)))
    rw [hLpt w hw]
    rfl
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨hGd.congr heq, fun w hw => by rw [heq hw]; exact hG0 w hw,
    fun w hw => by rw [heq hw]; exact hGlt w hw,
    fun w hw => by rw [heq (hsh hw), heq hw]; exact hGper w hw,
    fun w hw w' hw' h => hGinj w hw w' hw' (by
      have h' := h
      rw [heq hw, heq hw'] at h'
      exact h'), ?_, ?_,
    fun y => (hGmod y).congr' (eventually_nhdsWithin_of_forall fun w hw => by beta_reduce; rw [heq hw]),
    he.2.2⟩
  · obtain ⟨r0, hr0, h⟩ := hGann
    refine ⟨r0, hr0, fun ζ h1 h2 => ?_⟩
    obtain ⟨w, hw, hwz⟩ := h ζ h1 h2
    exact ⟨w, hw, (heq hw).trans hwz⟩
  · intro ε hε
    obtain ⟨r, hr, h⟩ := hGr ε hε
    exact ⟨r, hr, fun w hw hwe => by rw [heq hw]; exact h w hw hwe⟩

/-- The angles of the exterior chart of the stub along the strip. -/
theorem ref_data {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧ refForce I = α I.force ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      (ContinuousOn (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
        InnerProductSpace.HarmonicOnNhd (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refArg I (w + (2 * π : ℝ) * Complex.I) = refArg I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (refArg I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (α y))) ∧
      (Lift (strip I.modulus) (stubMap I) (refTurn I) ∧
        InnerProductSpace.HarmonicOnNhd (refTurn I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refTurn I (w + (2 * π : ℝ) * Complex.I) = refTurn I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (fun w => refTurn I w - refArg I w)
          (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 π)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hFd, h0, hlt, hper, hinj, -, -, hmod, htip⟩ := ref_strip hI ht
  obtain ⟨α, hαc, hαa, hαp, hαd, hαF, haex, ha⟩ := arg_data hm (F := stubMap I) hFd h0 hlt hper
    hinj hmod (driver := I.driver) (wt := (refRay I).w I.time) htip
  have hasp : ContinuousOn (refArg I) (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
      Tendsto (refArg I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 ((refRay I).w I.time)) := Classical.epsilon_spec haex
  obtain ⟨hah, hap, hal, hb⟩ := ha (refArg I) hasp.1 hasp.2.1 hasp.2.2
  obtain ⟨hbex, hbu⟩ := hb ((I.driver + I.force) / 2)
  have hbsp : Lift (strip I.modulus) (stubMap I) (refTurn I) ∧
      Tendsto (fun w => refTurn I w - refArg I w)
        (𝓝[strip I.modulus] ((((I.driver + I.force) / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 π) :=
    Classical.epsilon_spec hbex
  obtain ⟨hbh, hbp, hbl⟩ := hbu (refTurn I) hbsp.1 hbsp.2
  have := neBot_left hm I.force
  exact ⟨α, hαc, hαa, hαp, hαd, (hal I.force).limUnder_eq, hαF, ⟨hasp.1, hasp.2.1, hah, hap, hal⟩,
    hbsp.1, hbh, hbp, hbl⟩

/-- The inner edge read in the exterior chart, in the words of s4. -/
theorem ref_edge (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y)) := by
  obtain ⟨α, hc, ha, hp, hd, -, hF, ⟨-, -, -, -, hal⟩, -⟩ := ref_data hI ht
  exact ⟨α, hc, ha, hp, hd, hF, hal⟩

/-- The words of s4. -/
theorem ref_read (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) I.openStrip ∧ (∀ w ∈ I.openStrip, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ I.openStrip, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ I.openStrip, ∀ w' ∈ I.openStrip, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ I.openStrip, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ I.openStrip, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      ContinuousOn (refArg I) I.openStrip ∧ ∀ w ∈ I.openStrip, ArgOf (refArg I w) (stubMap I w) := by
  obtain ⟨h1, -, h2, h3, h4, h5, h6, h7, -⟩ := ref_strip hI ht
  obtain ⟨-, -, -, -, -, -, -, ⟨h8, h9, -⟩, -⟩ := ref_data hI ht
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The order of the force point behind the tip. -/
theorem ref_force_mem {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    refForce I - (refRay I).w I.time ∈ Icc (-(2 * π)) 0 ∧
      (I.separated → refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0) := by
  obtain ⟨α, -, hαa, hαp, hαd, hF, -⟩ := ref_data hI ht
  have h : I.force - I.driver ∈ Icc 0 (2 * π) := hI.2.2.2.2.2.2.1
  rw [hF, ← hαd]
  constructor
  · have h1 := hαa.antitone (show I.driver ≤ I.force by linarith [h.1])
    have h2 := hαa.antitone (show I.force ≤ I.driver + 2 * π by linarith [h.2])
    rw [hαp] at h2
    exact ⟨by linarith, by linarith⟩
  · intro hs
    have hs' : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have h1 := hαa (show I.driver < I.force by linarith [hs'.1])
    have h2 := hαa (show I.force < I.driver + 2 * π by linarith [hs'.2])
    rw [hαp] at h2
    exact ⟨by linarith, by linarith⟩

/-- The logarithm of the disk coordinate of a marked cut and its turning. -/
theorem cut_lift {I : AnnularCut} (hI : I.marked) :
    (DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
      (∀ w ∈ strip I.modulus,
        I.diskLift (w + (2 * π : ℝ) * Complex.I) = I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) (strip I.modulus) ∧
      Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      InnerProductSpace.HarmonicOnNhd I.diskTurn (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, h0, h1⟩ := cut_data hI hg hs.1
  have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
  have hsp := (stripDisk_edge hm hF hc inter_subset_left h0 hpole h1
    hI.2.2.2.2.2.2.2.2.2.2 _ rfl).1
  have hζ : DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) =
        stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := hsp
  obtain ⟨hζp, hζh, τ, hτl, hτ0, hτh, hτp, hτu⟩ := disk_turn hm hF hO hOc hpole hdom hK hKne hc
    h0 hζ.1 hζ.2.1 hζ.2.2
  have hasp : Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτl, hτ0⟩
  have heq : EqOn I.diskTurn τ (strip I.modulus) := hτu _ hasp.1 hasp.2
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨⟨hζ.1, hζ.2.1, hζ.2.2⟩, hζp, hζh, hasp.1, hasp.2, fun w hw => ?_, fun w hw => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hτh w hw)
    exact heq.eventuallyEq_of_mem ((isOpen_strip _).mem_nhds hw)
  · rw [heq (hsh hw), heq hw]
    exact hτp w hw

/-- A harmonic function read through a holomorphic map is harmonic. -/
theorem harmonicAt_comp_of_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hu : InnerProductSpace.HarmonicOnNhd u S) (hg : AnalyticAt ℂ g z) (hz : g z ∈ S) :
    InnerProductSpace.HarmonicAt (fun w => u (g w)) z := by
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hS _ hz
  have hvt : InnerProductSpace.HarmonicOnNhd u (Metric.ball (g z) t) := fun w hw => hu w (hsub hw)
  obtain ⟨F, hFa, hFe⟩ := hvt.exists_analyticOnNhd_ball_re_eq
  have ha : AnalyticAt ℂ (fun w => F (g w)) z :=
    AnalyticAt.comp (hFa _ (Metric.mem_ball_self ht)) hg
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
  filter_upwards [hg.continuousAt.eventually_mem (Metric.ball_mem_nhds _ ht)] with w hw using hFe hw

/-- The mean of the physical field of a marked cut is harmonic on its window. -/
theorem physicalMean_harmonic (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    Harmonic (points I.window) (I.physicalMean p) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI hg hs.1
  have hV : pole ∉ I.outer.region ∩ e.domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, -, hLinj, hLimg⟩ := logMap_props hF hV
  have hsopen : IsOpen (strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  have hlog (w : ℂ) (hw : w ∈ strip I.modulus) : I.logPoint w = pt (logMap I.modulus I.map w) := by
    rw [hLpt w hw]; rfl
  have hlper (j : ℤ) (w : ℂ) : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
    unfold AnnularCut.logPoint
    have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
        (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨-, hζper, hζh, -, -, hτh, hτper⟩ := cut_lift hI
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  set v : ℂ → ℝ := fun w =>
    I.regularMean p w + AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w with hv
  have hvh : InnerProductSpace.HarmonicOnNhd v (strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w => (I.diskLift w).im) w := hζh w hw
    have h3 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h4 : InnerProductSpace.HarmonicAt I.diskTurn w := hτh w hw
    have h := (h1.add ((h2.sub h3).const_smul (c := AnnularCut.γ p))).add
      (h4.const_smul (c := chi p.q))
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hvper (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (2 * π : ℝ) * Complex.I) = v w := by
    have h1 := hu.2.1 w hw
    have h2 := hζper w hw
    have h3 := hτper w hw
    simp only [hv]
    rw [h1, h2, h3]
    simp
  have hvj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (j * (2 * π) : ℝ) * Complex.I) = v w := by
    have hstep (k : ℤ) : v (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
        v (w + (k * (2 * π) : ℝ) * Complex.I) := by
      have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
          (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
      rw [e1, hvper _ (hmemj k w hw)]
    induction j using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep k, ih]
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  intro z hz
  have hzV : pt z ∈ I.outer.region ∩ e.domain I.time := by
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rwa [hreg] at h
  obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
    rw [hLimg]; exact hzV
  set B : Set ℂ := strip I.modulus ∩ Metric.ball w0 π with hB
  have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
  have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
  set f := logMap I.modulus I.map with hf
  have hfd : DifferentiableOn ℂ f B := hLd.mono Set.inter_subset_left
  have hfi : Set.InjOn f B := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := hLinj a ha.1 b hb.1 hab
    have hd : dist b a < 2 * π := by
      have h1 := Metric.mem_ball.1 ha.2
      have h2 := Metric.mem_ball'.1 hb.2
      have h3 := dist_triangle b w0 a
      rw [dist_comm w0 b] at h2
      rw [dist_comm a w0] at h1
      linarith
    have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
      have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
        rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      rwa [e1] at hd
    have hj1 : |(j : ℝ)| < 1 := by
      have := Real.two_pi_pos
      nlinarith
    have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
    rw [hj, hj0]; simp
  set g := Function.invFunOn f B with hgdef
  have hgf : ∀ w ∈ B, g (f w) = w := fun w hw => hfi.leftInvOn_invFunOn hw
  have hfg : ∀ y ∈ f '' B, g y ∈ B ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have himo : IsOpen (f '' B) :=
    (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ f hfd hfi).isOpen
  have hgd : DifferentiableOn ℂ g (f '' B) := fun y hy =>
    (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hfd hfi hgf hy).differentiableAt
      |>.differentiableWithinAt
  have hzim : z ∈ f '' B := ⟨w0, hw0B, hw0z⟩
  have hga : AnalyticAt ℂ g z := hgd.analyticAt (himo.mem_nhds hzim)
  have hgz : g z ∈ strip I.modulus := (hfg z hzim).1.1
  have h := harmonicAt_comp_of_analyticAt hsopen hvh hga hgz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [himo.mem_nhds hzim] with y hy
  obtain ⟨hyB, hfy⟩ := hfg y hy
  have hex : ∃ w : ℂ, w.re ∈ Set.Ioo 0 I.modulus ∧ w.im ∈ Set.Ico 0 fullTurn ∧
      I.logPoint w = pt y := by
    set j : ℤ := -⌊(g y).im / (2 * π)⌋ with hj
    refine ⟨g y + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hyB.1, ?_, ?_⟩
    · have h1 := Int.floor_le ((g y).im / (2 * π))
      have h2 := Int.lt_floor_add_one ((g y).im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      have e1 : (g y + (j * (2 * π) : ℝ) * Complex.I).im =
          (g y).im - ⌊(g y).im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      rw [e1]
      refine ⟨by linarith, ?_⟩
      show _ < 2 * π
      linarith
    · rw [hlper, hlog _ hyB.1]
      exact congrArg pt hfy
  obtain ⟨h1, -, h3⟩ := Classical.epsilon_spec hex
  set w1 := Classical.epsilon fun w : ℂ => w.re ∈ Set.Ioo 0 I.modulus ∧
    w.im ∈ Set.Ico 0 fullTurn ∧ I.logPoint w = pt y with hw1
  have hf1 : f (g y) = f w1 := by
    have h4 : pt (f w1) = pt y := by rw [← hlog w1 h1]; exact h3
    rw [hfy]
    exact (OnePoint.coe_injective h4).symm
  obtain ⟨j, hj⟩ := hLinj (g y) hyB.1 w1 h1 hf1
  show v (g y) = v w1
  rw [hj, hvj j _ hyB.1]

end IGBlueprint.QLines
end

namespace IGBlueprint.QMeas

/-- The cuts that the field code is asked for. -/
def GoodCut (p : PairParameters) (I : AnnularCut) := I.marked ∧ I.separated ∧ I.outer.matched p

end IGBlueprint.QMeas

namespace IGBlueprint.QEdge
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.QMeas IGBlueprint.Lib

/-- PIECE: the field of the strip in a half disc of the left edge is absolutely continuous to the field with
the step data of that edge. -/
def EdgeAC (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, GoodCut p I → ∀ c ε : ℝ, 0 < ε → 2*ε < min π I.modulus →
    (I.gaussian p).map (fun h => I.edgeField p h c ε) ≪
      (I.edgeSteps p c ε).law.map (restrictField (AnnularCut.halfDisc c ε))

/-- The facts on the left edge hold for every marked cut. -/
theorem edgeFacts_marked (p : PairParameters) (I : AnnularCut) (hI : I.marked) : I.EdgeFacts p := by
  have hmean := IGBlueprint.QLines.physicalMean_harmonic p hI
  obtain ⟨-, -, him, -, -, hturn, hper⟩ := IGBlueprint.QLines.cut_lift hI
  have hcl := IGBlueprint.QLines.cut_lift hI
  have hshift : ∀ w ∈ I.openStrip, I.diskLift (deck 1 w) = deck 1 (I.diskLift w) := by
    intro w hw
    have h := hcl.2.1 w hw
    simpa [deck, fullTurn] using h
  have hturnper : ∀ w ∈ I.openStrip, I.diskTurn (deck 1 w) = I.diskTurn w := by
    intro w hw
    have h := hper w hw
    simpa [deck, fullTurn] using h
  have hangle := I.angle_of_harmonic p him hturn
  have hray := IGBlueprint.AnnularCut.rayFacts_of_marked p I hI hmean hangle
  have hread := I.read_of_lift p hI (IGBlueprint.AnnularCut.exists_harmonicCylinder p hI) hshift hturnper
  exact IGBlueprint.AnnularCut.edgeFacts_of_marked p I hI hray hread
    (IGBlueprint.AnnularCut.regularMean_bounded p hI) (IGBlueprint.AnnularCut.regularMean_bank p hI)

theorem edgeAC (p : PairParameters) : EdgeAC p := by
  intro I hI c ε hε h2
  have spec : (I.edgeSteps p c ε).valid ∧ ∀ x : ℝ, x ∉ (I.edgeSteps p c ε).changes →
      (I.edgeSteps p c ε).value x =
        I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2 :=
    Classical.epsilon_spec (IGBlueprint.AnnularCut.exists_steps p I (by linarith : c-2*ε ≤ c+2*ε))
  refine (IGBlueprint.AnnularCut.edge_ac p I (edgeFacts_marked p I hI.1) (m := c) (R := ε) (ρ := 2*ε)
    hε (by linarith) h2.le (I.edgeSteps p c ε) spec.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) ?_).1
  intro t ht htG
  have h := abs_lt.1 ht
  rw [spec.2 t (fun hm => htG (Finset.mem_coe.2 hm)), min_eq_right (by linarith [h.1]),
    max_eq_right (by linarith [h.2])]

end
end IGBlueprint.QEdge

#print axioms IGBlueprint.QEdge.edgeAC
