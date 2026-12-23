import IGBlueprint.Lib.N72_3FinNulDefs
import IGBlueprint.Lib.N72_3FinLapAsm

/-!
# Node 72.5: the corrected statement and the steps

The first part is the text of `Stm72_5` (`Lib/N72_0RepC.lean`, `Lib/N72_0RepB.lean`, written against the shared main), on the definitions of
`N72_3FinText`, which are those of the shared main. `passageField` is `ConeProfile.passageField` of the shared main.

The steps (each a `def … : Prop` which stands alone). All facts are asked at the increasing collision only; `MirrorStep` brings the other one to it.
* `TipStep`: where the full fusion takes place. `NullStep`: the circle is null seen from the domain at the full fusion.
* `WalkStep`: at a dense set of times before the full fusion the lifted path has a band, and its two sides are pieces of tested walks.
* `MirrorStep`: the law of the reflected pair.
* `LapStep`, `TailStep`: deterministic. The lap is all of the old fill that touches the lifted domain; the sides of the old fill have the tails of late bands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N72_3Fin (markedWord markedLaw fusionTime occupied shape banks ConeCollision collisionTime reflected reverseDriver oriented Fit rad T chartAt LiftAt Good)

/-! ### The statement -/

section Rep

/-- `ConeProfile.passageField`. -/
def passageField (p : ConeProfile) (x : DiskPair) (f : SphereMap) (a : ℂ → ℝ) :=
  pullAdd hWin (localCoord (coneProjection ∘ f)) (fun y =>
    let z := localCoord f y
    let L := coverTurn z
    period (dual p.K)/2 - chi (dual p.K)*(π/2-2*z.arg+L.im+a y) -
      p.circular.strength p.K*L.im + p.b*L.re) (-x.2)

/-- Tests on the fields of the walks. They are fixed before the sample. -/
abbrev WalkTests := Steps → BoundaryPlan → Set HField

/-- Every single walk passes its test almost surely in its own field. -/
def Full (k : ℝ) (T : WalkTests) :=
  ∀ b u, b.valid → u.valid → b.permits k u → ∀ᵐ h ∂b.law, h ∈ T b u

/-- The continuous argument of the secants of a simple curve in the closed half-plane. -/
def SecantLift (B : Curve) (α : ℝ → ℝ → ℝ) :=
  liftedSecants (Ico 0 1) (fun t => value (B.run t)) α ∧
    (B.start = pt 0 → ∀ t ∈ Ioo (0 : ℝ) 1, α 0 t ∈ Icc 0 π) ∧
    (B.finish = pole → ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), α s t ∈ Ioo (-(π/2)) (3*π/2))

/-- The chart argument `a` is the turn between the secants of `R` and those of `B = f(R)`. -/
def Calibrated (f : SphereMap) (a : ℂ → ℝ) (B R : Curve) (I J : Set ℝ) :=
  ∃ α β, SecantLift B α ∧ SecantLift R β ∧ ∃ t ∈ I, ∃ v ∈ J, f (R.run v) = B.run t ∧
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo (t-δ) (t+δ), ∀ s' ∈ Ioo s (t+δ),
      ∀ o ∈ Ioo (v-δ) (v+δ), ∀ o' ∈ Ioo o (v+δ), f (R.run o) = B.run s → f (R.run o') = B.run s' →
        ∀ z ∈ H, ‖z-value (R.run v)‖ < δ → |α s s'-β o o'-a z| < ε

/-- The piece of `B` between the parameters `l` and `r` is a piece of a walk of real angle `θ`, in a full field which passes the tests and is
the given field on a window which the piece does not leave. -/
def Passes (p : ConeProfile) (T : WalkTests) (x : DiskPair) (θ : ℝ) (B : Curve) (l r : ℝ) :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan)
    (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t → ¬p.realMark t →
      Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    IsOpen O ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = restrictField V (passageField p x f a) ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = θ-π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧
        Calibrated f a B R (Ioo l r) (Ioo q w)

/-- `ConeCollision.harmonicNullIn`. -/
def harmonicNullIn (f : SphereMap) (E : Region) :=
  volume {a : ℝ | a ∈ Ico (0 : ℝ) fullTurn ∧ f (cpt a) ∈ E} = 0

/-- `ConeCollision.oldLap` with the corrected passage. -/
def OldLap (d : ConeCollision) (T : WalkTests) (p : ConeProfile) (x : DiskPair) :=
  d.old .right = d.lap.join d.remainder ∧
    (d.old .right).Simple ∧ (d.old .left).Simple ∧
    d.old.ordered ((p.lift x).through {d.lap.start}) ∧
    let U := d.chart '' disc
    d.fill ∩ closure (d.embed '' half) = d.lap.trace ∧
    Disjoint d.fill (d.embed '' half) ∧ coneProjection '' d.lap.trace = frontier U ∧
    (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo t 1, Passes p T x (s.θ+π) (d.old s) t v) ∧
    harmonicNullIn d.chart (frontier disc) ∧
    d.restart = x.1.rest d.cut ∧
    d.field = x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) d.cut x.2 ∧
    (crit p.K < p.c → coneProjection d.lap.finish ∈ disc) ∧
    (p.c = crit p.K → coneProjection d.lap.finish ∈ frontier disc \ {pt 1})

/-- **72.5, corrected** (`Stm72_5`). -/
def Statement : Prop :=
  ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → p.c < avoid p.K →
    ∀ T : WalkTests, Full (dual p.K) T →
    ∀ᵐ x ∂markedLaw p, oriented p x fun q y =>
      ∃ d : ConeCollision, d.record q y ∧ OldLap d T q y

end Rep

/-! ### The steps -/

/-- **The place of the full fusion.** Above the critical weight it is an inner point, at the critical weight a point of the circle, not the opening. -/
def TipStep : Prop := ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
  (crit p.K < p.c → pt (r.tip (T p r)) ∈ disc) ∧ (p.c = crit p.K → pt (r.tip (T p r)) ∈ frontier disc \ {pt 1})

/-- **The circle is null seen from the domain at the full fusion.** -/
def NullStep : Prop := ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → harmonicNullIn (chartAt r (T p r)) (frontier disc)

/-- `W` is a band of `X` whose sides are, from each of their points on, pieces of tested walks of the angles of the banks. -/
def Tested (p : ConeProfile) (S : WalkTests) (x : DiskPair) (X : Curve) (W : BankPair) : Prop :=
  W.encloses X ∧ ∀ s, ∀ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo a 1, Passes p S x (s.θ+π) (W s) a b

/-- Bands with tested sides at a dense set of times before the collision. -/
def Late (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop :=
  ∀ s t : ℝ≥0, s < t → t ≤ T p x.1 → ∃ v ∈ Ioo s t, ∃ X W, LiftAt x.1 v X ∧ Tested p S x X W

/-- **Bands with tested sides at a dense set of times.** -/
def WalkStep : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p, Late p S x

/-- The regular field of the reflected pair. -/
def Reflects (p : ConeProfile) (x : DiskPair) (g : DiskField) : Prop :=
  ∀ φ : DiskTest, g φ = -x.2 (asTest dWin (fun z => φ (star z))) + regular dWin (fun _ => 3*period (dual p.K)/2) φ

/-- **The law of the reflected pair.** -/
def MirrorStep : Prop := ∀ p, Fit p → Fit (reflected p) → ∀ A : DiskPair → Prop, (∀ᵐ y ∂markedLaw (reflected p), A y) →
  ∀ᵐ x ∂markedLaw p, ∀ g, Reflects p x g → A (reverseDriver p x.1, g)

/-- **The lap is the contact of the old fill with the lifted domain** (deterministic). -/
def LapStep : Prop := ∀ p x, Good p x.1 → ∀ d : ConeCollision, d.record p x →
  d.fill ∩ closure (d.embed '' half) = d.lap.trace ∧ Disjoint d.fill (d.embed '' half) ∧
    coneProjection '' d.lap.trace = frontier (d.chart '' disc) ∧
      coneProjection d.lap.finish = pt (x.1.tip (T p x.1)) ∧ d.chart = chartAt x.1 (T p x.1)

/-- **The sides of the old fill have the tails of late bands** (deterministic). -/
def TailStep : Prop := ∀ p x S, Good p x.1 → ∀ d : ConeCollision, d.record p x → Late p S x →
  ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo t 1, Passes p S x (s.θ+π) (d.old s) t v

/-! ### The assembly -/

theorem fit_reflected {p : ConeProfile} (h : Fit p) (hq : (reflected p).good) : Fit (reflected p) := ⟨hq, h.2.1, h.2.2⟩

/-- All that is used of the sample. -/
structure Facts (p : ConeProfile) (S : WalkTests) (x : DiskPair) : Prop where
  good : Good p x.1
  tip : (crit p.K < p.c → pt (x.1.tip (T p x.1)) ∈ disc) ∧ (p.c = crit p.K → pt (x.1.tip (T p x.1)) ∈ frontier disc \ {pt 1})
  null : harmonicNullIn (chartAt x.1 (T p x.1)) (frontier disc)
  walk : Late p S x

theorem facts_ae (s2 : TipStep) (s3 : NullStep) (s4 : WalkStep) {p : ConeProfile} (hp : Fit p) {S : WalkTests}
    (hS : Full (dual p.K) S) : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Facts p S x := by
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), N72_3Fin.pairStep p hp _ (s2 p hp), N72_3Fin.pairStep p hp _ (s3 p hp),
    s4 p hp S hS] with x h1 h2 h3 h4 hf
  exact ⟨h1 hf, h2 hf, h3 hf, h4⟩

/-- **The old lap of a record.** -/
theorem old_lap (s6 : LapStep) (s7 : TailStep) {p : ConeProfile} {S : WalkTests} {x : DiskPair} (h : Facts p S x)
    {d : ConeCollision} (hd : d.record p x) : OldLap d S p x := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := s6 p x h.good d hd
  have h7 := s7 p x S h.good d hd h.walk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a1, -, a2, -, a3, a4, -⟩ := hd.1
  refine ⟨a1, (a2.1.1 .right).1, (a2.1.1 .left).1, a2.1, g1, g2, g3, h7, ?_, a3, a4, ?_, ?_⟩
  · rw [g5]; exact h.null
  · rw [g4]; exact h.tip.1
  · rw [g4]; exact h.tip.2

/-- **72.5 from the steps.** -/
theorem statement_of_steps (h3 : N72_3Fin.Statement) (s2 : TipStep) (s3 : NullStep) (s4 : WalkStep) (s5 : MirrorStep)
    (s6 : LapStep) (s7 : TailStep) : Statement := by
  intro p hg hr hc S hS
  have hp : Fit p := ⟨hg, hr, hc⟩
  have hq : ∀ᵐ x ∂markedLaw p, (reflected p).good → ∀ g, Reflects p x g → (reverseDriver p x.1).fullFusion (markedWord (reflected p)) (T (reflected p) (reverseDriver p x.1)) →
      Facts (reflected p) S (reverseDriver p x.1, g) := by
    by_cases h : (reflected p).good
    · have hf := fit_reflected hp h
      filter_upwards [s5 p hp hf _ (facts_ae s2 s3 s4 hf hS)] with x hx _ using hx
    · exact ae_of_all _ fun x h' => (h h').elim
  filter_upwards [h3 p hg hr hc, facts_ae s2 s3 s4 hp hS, hq] with x h1 h2 h4
  rcases h1 with ⟨a, d, hd⟩ | ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd⟩
  · exact Or.inl ⟨a, d, hd, old_lap s6 s7 (h2 a) hd⟩
  · refine Or.inr ⟨a, g, hφ, b1, b2, b3, b4, b5, d, hd, old_lap s6 s7 (h4 b1 g hφ ?_) hd⟩
    have e : T (reflected p) (reverseDriver p x.1) = collisionTime p x := b2
    rw [e]; exact b3

end IGBlueprint.Lib.N72_5Fin
