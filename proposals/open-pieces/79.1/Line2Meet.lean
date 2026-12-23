import IGBlueprint.S79GaussianData

/-! # Node 79.1, second line: a contact with line 1 inside the older cut

One self-contained statement over main `a156514c`. It is what is left of "line 2 of the grown cut `J` runs together with the rest
of line 2 of `I`" at a contact with line 1 away from the old edge of `I`.

`J` is grown from `I` by line 1. `H` is the stopped rest of line 2 of `I`, seen in `J` through `Φc`; `E` is an edge line of line 2
of `J`; `K` is a line of `J`. `H` and `E` run along the same arc `H '' [s0,s] = E '' [q0,q]`, which ends at a point of the inner
edge of `J`; `K` equals `H` up to that point and follows `E` around it; the point lies in the open strip of `I`, so it is on
line 1 of `I`, and `Φc` does not take a whole neighbourhood of it on the inner edge of `J` to the old edge of `I`. Claim: `H` and
`E` still run together a little further.

The claim is true on paper (it follows from "line 2 of `J` is the rest of line 2 of `I`", read off `K`); what is asked is a proof
which does not use that. Proposed route, not checked in Lean:

 (a) node 36.1 (`IGBlueprint.n36_1`) in the field of `I`, with `a` a disc ray of line 1 and `b` a disc ray of line 2 through the
     contact, started just before it, and `e` the side of `J`. As the test take, at the word `w`,
     `T w = {x | x.1 = G_w x.2}` with `G_w` the recovery function of `Recovers (localReference k w)`. It gives a record cap `R`
     with `R.segment b = G_w (R.incidentField k b (restrictField V h))`, `w = Word.one e.opp 0 (D₀/lam k - 2)`.
 (b) identify `R.incidentField` with the field of `J` near the contact, in a chart of `J` (the cap lies on the side of line 1
     on which `J` lies).
 (c) the line `E`, restarted where it enters the cap, is the same function `G_w` of that field. So `E` and `b`, which already
     share an arc, run together past the contact.
The other contacts (line 1 touching the old edge at the point) are a separate statement and are not asked here. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Line2Meet

open IGBlueprint AnnularCut MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

def Good (p : PairParameters) (I : AnnularCut) : Prop :=
  I.marked ∧ I.separated ∧ I.outer.matched p

def phys (I : AnnularCut) (A : Curve) : Curve := A.map (I.logPoint ∘ value)

/-- `J` is grown from `I` along `A` up to the time `T`. -/
def GrownAt (I : AnnularCut) (A : Curve) (T : ℝ) (J : AnnularCut) : Prop :=
  T ∈ Ioo (0 : ℝ) 1 ∧ J.stub = I.stub.join (phys I (A.part 0 T)) ∧ I.grownAlong (A.part 0 T) J

/-- The map `Φ` reads the strip of `J` in the strip of `I`. -/
def Reads (I : AnnularCut) (A : Curve) (J : AnnularCut) (Φ : ℂ → ℂ) : Prop :=
  ContinuousOn Φ J.openStrip ∧
    (∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 (value A.finish)) ∧
    (∀ y ∈ Icc J.driver J.force, ∃ z, pt z ∈ (I.pieces A true).1.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)) ∧
    ∀ y ∈ Icc J.force (J.driver+fullTurn), ∃ z, pt z ∈ (I.pieces A true).2.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)

def Lands (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (b : Bool) : Prop :=
  ∃ G, I.graphAt p h b G ∧ G.finish ∈ I.receive b

/-- `P` holds for a typical grown cut `J`, field, growth arc and reading map. -/
def AtGrown (p : PairParameters) (P : ∀ I J : AnnularCut, Fld I.window → (ℂ → ℂ) → Prop) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ᵐ h ∂K J, ∀ A T, I.lineBefore p h false A → GrownAt I A T J →
          ∀ Φ, Reads I (A.part 0 T) J Φ →
            Lands p I h false → Lands p J (restrictField J.window h) false → P I J h Φ

def closedStrip (m : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 m}

/-- `Φc` is `Φ` up to the boundary of the strip of `J`. -/
structure Closes (I J : AnnularCut) (Φ Φc : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φc (closedStrip J.modulus)
  eq : EqOn Φc Φ J.openStrip
  maps : ∀ w ∈ closedStrip J.modulus, Φc w ∈ closedStrip I.modulus
  comm : ∀ w ∈ closedStrip J.modulus, I.logPoint (Φc w) = J.logPoint w
  edge : ∀ w ∈ closedStrip J.modulus, (w.re = J.modulus ↔ (Φc w).re = I.modulus)
  near : ∃ M : ℝ, ∀ w ∈ closedStrip J.modulus, |(Φc w).im - w.im| ≤ M

/-- `H` is the stopped rest of the line `A` of `I`, seen in `J`. -/
def IsStoppedTail (I J : AnnularCut) (Φc : ℂ → ℂ) (A H : Curve) : Prop :=
  (∃ T₀ ∈ Ico (0 : ℝ) 1, A.part T₀ 1 = H.map (fun q => pt (Φc (value q)))) ∧ H.Simple ∧ H.start = J.start true ∧
    H.finish ∈ J.strip ∧ H.trace ⊆ J.strip ∪ J.base

/-- The data `(c, ε, y)` of an edge line of `I`. -/
def EdgeOk (p : PairParameters) (I : AnnularCut) (s : Bool) : ℚ × ℚ × ℝ → Prop
  | (c,ε,y) => 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      (y = (if s then I.force else I.driver) ∨ ∃ x : ℚ, y = x) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready

/-- **The statement.** `E` below is `J.edgeLine p true i.1 i.2.1 i.2.2` in the field of `J`. -/
def MeetOn2Line (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, Closes I J Φ Φc → ∀ A, I.lineBefore p h true A →
    ∀ H, IsStoppedTail I J Φc A H → ∀ i : ℚ × ℚ × ℝ, EdgeOk p J true i →
      let E := J.edgeLine p true i.1 i.2.1 i.2.2 (restrictField J.window h)
      ∀ s0 s q0 q : ℝ, 0 ≤ s0 → s0 < s → s < 1 → 0 ≤ q0 → q0 < q → q < 1 →
        H.run '' Icc s0 s = E.run '' Icc q0 q → H.run s0 = E.run q0 → H.run s = E.run q → H.run s ∈ J.base →
        ∀ K, J.lineBefore p (restrictField J.window h) true K → ∀ a t b : ℝ, 0 < a → a < t → t < b → b < 1 →
          H.run '' Icc 0 s = K.run '' Icc 0 t → H.run s = K.run t → (K.part a b).subarc E →
          ¬ (∀ᶠ y : ℝ in 𝓝 (value (H.run s)).im, (Φc ((y:ℂ)*Complex.I)).re = 0) →
          0 < (Φc (value (H.run s))).re →
            ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc q 1, H.run '' Icc s u = E.run '' Icc q v

theorem meetOn2Line (p : PairParameters) (hp : p.good) : MeetOn2Line p := by
  sorry

end IGBlueprint.Line2Meet
