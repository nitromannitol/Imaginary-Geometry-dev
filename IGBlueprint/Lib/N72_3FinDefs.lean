import IGBlueprint.Lib.N72_3FinText
import IGBlueprint.Lib.N64_5FinGlv
import IGBlueprint.Lib.N23_1FinFlow

/-!
# Node 72.3: the steps

All steps are about the radial law `rad p` of the profile (the field of the pair is not used by the statement). `T p r` is the collision time.

* `Old`: the past at the collision, lifted to the cover: the chart `E` of the current domain, the old path `X`, its band `W`, the tail `R` of the right old bank.
* `Root`: the band of the path after the collision, on the collision cover (turns, seed at `pole`, root at `realPt 0`): the walls `Z`, the foot `q`, the last disk `V`.
* `OldStep`, `RootStep`, `MeetStep`: random. `GlueStep`, `UniqStep`: deterministic. `ReflectStep`: the other collision. `PairStep`: from the pair to the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (Weak)
open IGBlueprint.Lib.N60_4Fin (ft)

local notation "I" => unitInterval

/-! ### The two bands -/

/-- The radial law of a profile. -/
def rad (p : ConeProfile) : Measure Radial := radial p.K (-p.b / Real.sqrt p.K) (markedWord p)

/-- The collision time of a path. -/
def T (p : ConeProfile) (r : Radial) : ℝ≥0 := (fusionTime p r).toNNReal

/-- The chart of the current domain on the disk; it takes `1` to the tip. -/
def chartAt (r : Radial) (t : ℝ≥0) : SphereMap := fun z => pt (r.inv t (cis (r.W t) * value z))

/-- The covering of the current domain in turns. -/
def proj (r : Radial) (t : ℝ≥0) : SphereMap := chartAt r t ∘ ConeCollision.raw

/-- The walls with the real segment from the foot to the root. -/
def filled (Z : BankPair) (q : ℝ) : BankPair := fun s => s.select (Z .left) ((Z .right).join (linePiece q 0))

/-- **The past at the collision.** The tip can be the opening (then `E (-1) = pole` and `R` is constant) or another point of the circle. -/
structure Old (r : Radial) (t : ℝ≥0) (E : SphereMap) (W : BankPair) (X R : Curve) : Prop where
  chart : Extended (chartAt r t) disc (pt '' r.dom t)
  ext : Extended E half (E '' half)
  inj : InjOn E (closure half)
  pole : E pole = pt 0
  sub : E '' half ⊆ half
  cover : EqOn (coneProjection ∘ E) (proj r t) (closure half)
  start : X.start = IGBlueprint.pole
  finish : X.finish = E (realPt 0)
  lift : X.map coneProjection = r.arc t
  enc : W.encloses X
  right : W .right = ((linePiece 0 (-1)).map E).join R
  joint : R.start = E (realPt (-1))
  meet : W.closed ∩ E '' closure half = E '' (realPt '' Icc (-1) 0)
  once : ∀ z ∈ W.closed, ∀ w ∈ W.closed, coneProjection z = coneProjection w → z = w ∨ z ∈ ({E (realPt 0), E (realPt (-1))} : Set Sph)
  off : ∀ z ∈ W.closed, coneProjection z ∉ pt '' r.dom t

/-- **The band of the path from the root.** `e` says that the two boundary walls run on one line. -/
structure Root (K : ℝ) (e : Prop) (r : Radial) (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber) : Prop where
  foot : q ∈ Ioo (-1 : ℝ) 0
  start : Y.start = realPt 0
  finish : Y.finish = pole
  sub : Y.trace ⊆ closure half
  last : Y.times pole = {1}
  path : Y.map (fun z => pt (cis (r.W 0) * value (ConeCollision.raw z))) = r.path
  endR : (Z .right).finish = realPt q
  endL : (Z .left).finish = realPt 0
  walls : ∀ s, (Z s).start = pole ∧ (Z s).Simple ∧ BackwardsOn Y (Z s)
  weak : Weak (filled Z q)
  conn : IsPreconnected (filled Z q).closedᶜ
  inside : (filled Z q).closed ⊆ closure half
  disks : ∀ C ∈ (filled Z q).disks, C.U ⊆ half
  cover : Y.trace ⊆ (filled Z q).closed
  split : (filled Z q).disks = insert V Z.disks
  enter : V.enter = realPt 0
  base : realPt '' Icc q 0 ⊆ frontier V.U
  order : ∀ u ∈ Z.contacts, ∀ v ∈ Z.contacts, (Z .right).precedes u v ↔ (Z .left).precedes u v
  once : ∀ s ∈ I, Y.run s ∈ Z.contacts → s = ft Y (Y.run s)
  inC : ∀ C ∈ Z.disks, ∀ s ∈ I, Y.run s ∉ Z.contacts → Y.run s ∈ closure C.U → s ∈ C.interval Y
  inV : ∀ s ∈ I, Y.run s ∉ Z.contacts → Y.run s ∈ closure V.U → s ≤ ft Y V.leave
  dense : Y.trace ⊆ closure ((⋃ D ∈ insert V Z.disks, D.U) ∪ Z.contacts)
  real : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (Z s).run t ∈ range realPt →
    (∃ j : ℕ, 1 ≤ j ∧ (Z s).run t ∈ realPt '' Ioo ((j : ℝ) - 1) ((j : ℝ) + q)) ∨
      (e ∧ s = .left ∧ (value ((Z s).run t)).re ∈ Icc 0 (1 + q))
  line : e → ∃ t ∈ Ioo (0 : ℝ) 1, (Z .left).part t 1 = linePiece (1 + q) 0 ∧
    Disjoint ((Z .left).run '' Ioo 0 t) (realPt '' Icc 0 (1 + q))
  rise : ∀ s, (Z s).interiorStart
  near : K < 8 → ∀ t ∈ Ioo (0 : ℝ) 1, ((Z .left).run '' Ioo 0 t ∩ Z.contacts).Nonempty
  inj : ∀ z ∈ (filled Z q).occupied, ∀ w ∈ (filled Z q).closed, ConeCollision.raw z = ConeCollision.raw w → z = w
  cont : ContinuousOn ConeCollision.raw (filled Z q).closed

/-! ### The steps -/

/-- The conditions of 72.3 on the profile. -/
def Fit (p : ConeProfile) : Prop := p.good ∧ p.a₀ ≤ p.r ∧ p.c < avoid p.K

/-- What holds at the increasing collision, for each field. -/
def Hit (p : ConeProfile) (r : Radial) : Prop :=
  ∀ g : DiskField, ∃ J, shape p (r, g) J ∧ ∃ d : ConeCollision, d.record p (r, g)

/-- **The field is not used.** (21.1.) -/
def PairStep : Prop := ∀ p, Fit p → ∀ A : Radial → Prop, (∀ᵐ r ∂rad p, A r) → ∀ᵐ x ∂markedLaw p, A x.1

/-- The facts of the path which the gluing uses. -/
structure Sound (p : ConeProfile) (r : Radial) : Prop where
  life : r.life = ⊤
  valid : r.valid
  zero : Tendsto r.tip atTop (𝓝 0)
  seed : r.W 0 = 0
  fuse : fusionTime p r < ⊤
  time : r.allFused (markedWord p) (T p r)
  pos : 0 < T p r
  cont : Continuous r.W
  gen : N23_1Fin.AllGen r.W

/-- **The path up to the collision.** -/
def SoundStep : Prop := ∀ p, Fit p → ∀ᵐ r ∂rad p, Sound p r

/-- The record of a path at a time: the time, the past, the word. -/
abbrev Rec := ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord

/-- **The past.** `D`: the points of the lap which lie on the left bank are in a null set which the record gives in a measurable way. -/
def OldStep : Prop := ∀ p, Fit p → ∃ D : Set (Rec × ℝ), MeasurableSet D ∧ ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
  volume {y | (r.record (markedWord p) (T p r), y) ∈ D} = 0 ∧ ∃ E W X R, Old r (T p r) E W X R ∧
    ∀ y ∈ Icc (-1 : ℝ) 0, E (realPt y) ∈ (W .left).trace → (r.record (markedWord p) (T p r), y) ∈ D

/-- **The band from the root.** The law is that of the path after the collision. `Q`: the foot, a measurable function of the path whose law has no
null set. -/
def RootStep : Prop := ∀ K c μ : ℝ, 4 < K → crit K ≤ c → c < avoid K → ∃ Q : Radial → ℝ, Measurable Q ∧
  (radial K μ (.one 0 0 c)).map Q ≪ volume ∧ ∀ᵐ r ∂radial K μ (.one 0 0 c), ∃ Y Z V, Root K (c = crit K) r Y Z (Q r) V

/-- **The two bands at the collision.** The foot is not a contact of the old band. -/
def MeetStep : Prop := RootStep → SoundStep → OldStep → ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
  ∃ E W X R Y Z q V, Old r (T p r) E W X R ∧ Root p.K (p.r = p.a₀) (r.rest (T p r)) Y Z q V ∧ E (realPt q) ∉ (W .left).trace

/-- **The gluing** (deterministic). `banks p x` is replaced by the band. -/
def GlueStep : Prop := ∀ p, Fit p → ∀ r, Sound p r → r.resume (T p r) → ∀ E W X R Y Z q V, Old r (T p r) E W X R →
  Root p.K (p.r = p.a₀) (r.rest (T p r)) Y Z q V → E (realPt q) ∉ (W .left).trace →
  ∀ g : DiskField, ∃ J, shape p (r, g) J ∧ (banks p (r, g) = J → ∃ d : ConeCollision, d.record p (r, g))

/-- **The band is unique** (deterministic). -/
def UniqStep : Prop := ∀ p x Z Z', shape p x Z → shape p x Z' → Z = Z'

/-- **The composition of the path at the collision** (21.1, Markov). -/
def ResumeStep : Prop := ∀ p, Fit p → ∀ᵐ r ∂rad p, r.resume (T p r)

/-- **The other collision.** -/
def ReflectStep : Prop := SoundStep → UniqStep → (∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Hit p r) →
  ∀ p, Fit p → ∀ᵐ r ∂rad p, (∀ i : (markedWord p).Idx, r.gap (markedWord p) i (T p r) = fullTurn) →
    ∀ g₀ : DiskField, oriented p (r, g₀) fun q y => ∃ d : ConeCollision, d.record q y

/-! ### The assembly -/

/-- **72.3 at the increasing collision, from the steps.** -/
theorem hit_of_steps (s2 : SoundStep) (s3 : OldStep) (s4 : RootStep) (s6 : MeetStep) (s7 : GlueStep) (s8 : UniqStep) (s9 : ResumeStep) :
    ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Hit p r := by
  intro p hp
  filter_upwards [s2 p hp, s6 s4 s2 s3 p hp, s9 p hp] with r h1 h2 h3 hf g
  obtain ⟨E, W, X, R, Y, Z, q, V, a, b, c⟩ := h2 hf
  obtain ⟨J, hJ, h4⟩ := s7 p hp r h1 h3 E W X R Y Z q V a b c g
  exact ⟨J, hJ, h4 (s8 p _ _ _ (Classical.epsilon_spec (p := shape p (r, g)) ⟨J, hJ⟩) hJ)⟩

/-- **72.3 from the steps.** -/
theorem statement_of_steps (s1 : PairStep) (s2 : SoundStep) (s3 : OldStep) (s4 : RootStep) (s6 : MeetStep) (s7 : GlueStep)
    (s8 : UniqStep) (s9 : ResumeStep) (s10 : ReflectStep) : Statement := by
  intro p hp hr hc
  have hF : Fit p := ⟨hp, hr, hc⟩
  have hL := hit_of_steps s2 s3 s4 s6 s7 s8 s9
  have key : ∀ᵐ r ∂rad p, ∀ g : DiskField, oriented p (r, g) fun q y => ∃ d : ConeCollision, d.record q y := by
    filter_upwards [s2 p hF, hL p hF, s10 s2 s8 hL p hF] with r h1 h2 h3 g
    rcases h1.time with h4 | h4
    · obtain ⟨-, -, h5⟩ := h2 h4 g
      exact Or.inl ⟨h4, h5⟩
    · exact h3 h4 g
  filter_upwards [s1 p hF _ key] with x hx
  exact hx x.2

end IGBlueprint.Lib.N72_3Fin
