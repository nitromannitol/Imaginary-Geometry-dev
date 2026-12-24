import IGBlueprint.Lib.N78_MxwTxt

/-!
# Node 78.1, `cx_mass`, `ReadStepB`: the cut of the geometry

Everything in `ReadStep` is read from the pair of observed lines. `look l` is the map of the closed half plane onto the closed lens `l`, in the plane.
* `edgeOf l o`: the edge, that is `pole` and the points which `look l` sends to the two lines of the observation `o`.
* `Arrives o l s c`: read in the disk chart of `o`, the curve `c` of the half plane ends in the receiver `s`.
* `TipFits l B S c`: the stop `S` cuts `c` at the end of the stub `B`; for `none` the stub is not in the lens.
* `ChamberFits`: the chart `D.chart` of the last chamber, moved to the lens by the map of the ring.

Steps (`ForPairs` has the hypotheses of `ReadStepB`; each step may choose its own set `G`):
* `ObsStep` (plane, lines): the observation is a measurable function of the three lines.
* `EdgeStep` (plane, order on the walls): `GoesOn` and `EdgeOK`.
* `HeadStep` (capacity): the prefix stop of the level `k`.
* `ChamberStep` (plane): the last chamber is the domain at the tip.
* `WordStep` (boundary values): its terminal word is the word of the harmonic part.
* `LandStep` (plane): the landing on the receiver is read by `Arrives`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-! ### The words -/

/-- The point of the plane under a point of the closed half plane. (`l.project` has no meaning at `0` if the lens starts at the origin.) -/
def look (l : Lens) (z : Sph) : Sph := if z ∈ closure half then expPacked (l.chart z) else pole

/-- The edge seen in the chart of the lens. -/
def edgeOf (l : Lens) (o : OuterObservation) : Set Sph :=
  {z | z ∈ closure half ∧ (z = pole ∨ look l z ∈ o.paths.1.trace ∪ o.paths.2.trace)}

/-- In the disk chart of `o` the curve `c` ends in the receiver `s`. -/
def Arrives (o : OuterObservation) (l : Lens) (s : Bool) (c : Curve) : Prop :=
  o.good ∧ ∃ θ ∈ o.receivers s, ∀ n : ℕ, ∃ m : ℕ, ∀ t : ℚ, 1 - 1 / ((m : ℝ) + 1) < t → (t : ℝ) < 1 →
    ∃ z : ℂ, ‖z‖ < 1 ∧ ‖z - cis θ‖ ≤ 1 / ((n : ℝ) + 1) ∧ o.diskChart (pt z) = look l (c.run t)

/-- The part of the stub `B` in the lens is the line `c` up to the stop, and the stop is the end of the stub. -/
def TipFits (l : Lens) (B : Curve) (S : Stop) (c : Curve) : Prop :=
  {z ∈ half | look l z ∈ B.trace} = (S.head c).trace ∩ half ∧ (S ≠ none → look l (S.head c).finish = B.finish)

/-- `F` is the chart of the chamber `D`, moved to the lens. -/
structure ChamberFits (l : Lens) (I : AnnularCut) (D : Chamber) (T : Set ℂ) (E : Set Sph) (tip : Sph) (F : SphereMap) : Prop where
  ext : ∃ z₀ ∈ H \ T, Extended F half (pt '' connectedComponentIn (H \ T) z₀)
  start : F (pt 0) = tip
  same : ∀ z ∈ closure half, look l (F z) = I.logPoint (value (D.chart z))
  edge : ∀ z ∈ closure half, F z ∈ E ↔ D.chart z ∈ I.oneEdge
  out : F pole ∈ E

/-- The lens of the moving seed. -/
abbrev lensM (e : Exp) (j : Bool) (x : DirectedPair) : Lens := lensAtSeed (pr x j) (e.seed (!j))
abbrev zM (e : Exp) (j : Bool) (x : DirectedPair) : ℂ := pointAtSeed (pr x j) (e.seed (!j))
abbrev zH (e : Exp) (j : Bool) (x : DirectedPair) : ℂ := pointAtSeed (pr x j) (e.seed j)

/-- The three lines, the boundary line and the record of the pair `x`. -/
abbrev threeAt (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (Cn : HField → Curve) (h : HField) : Three :=
  three p j (e.side j) (zM e j x) (zH e j x) Cn h
abbrev lineAt (p : PairParameters) (j : Bool) (h : HField) : Curve := graphPath p.q (movingWord p j) h
abbrev recAt (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (Cn : HField → Curve) (S : Stop) (h : HField) : Three × Curve :=
  record p j (e.side j) (zM e j x) (zH e j x) Cn S h

/-! ### The frame -/

/-- A property of the good set `G` and the pair `x`. -/
abbrev Claim := PairParameters → ℝ → Decor → Exp → ℝ → Bool → Set (DirectedPair × (Ray × Ray)) → DirectedPair → Prop

/-- Under the hypotheses of `ReadStep`, with some set `G`, the claim holds for almost every pair with both seeds in one lens. -/
def ForPairs (Q : Claim) : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (D : ℝ) (j : Bool),
    ∃ G : Set (DirectedPair × (Ray × Ray)), Conull p P e G ∧ ∀ᵐ x ∂P, SameLens e j (pr x j) → Q p u δ e D j G x

/-- For almost every field, every witness has the property `R`. -/
def OnWit (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair)
    (R : HField → DirectedPair → Ray × Ray → Prop) : Prop :=
  ∀ᵐ h ∂(movingWord p j).field p.q, ∀ x' γ, Witness p e δ u D j G x h x' γ → R h x' γ

/-! ### The open steps -/

def ObsClaim : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ O : Three → OuterObservation, Measurable O ∧ OnWit p u δ e D j G x fun h x' γ => obs e δ x' γ = O (threeAt p e j x Cn h)

/-- **Open** (plane, lines). The observation is a function of the three lines. -/
def ObsStep : Prop := ForPairs ObsClaim

def EdgeClaim : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  OnWit p u δ e D j G x fun h x' γ => GoesOn (zM e j x) (threeAt p e j x Cn h) ∧
    EdgeOK (zM e j x) (zH e j x) (threeAt p e j x Cn h) (edgeOf (lensM e j x) (obs e δ x' γ))

/-- **Open** (plane, order on the two walls). -/
def EdgeStep : Prop := ForPairs EdgeClaim

def HeadClaim : Claim := fun p u δ e D j G x => ∀ k : ℕ, ∃ S : Stop, S.good ∧
  OnWit p u δ e D j G x fun h x' γ => cutLevel u D (obs e δ x' γ) = k →
    S.alive (edgeOf (lensM e j x) (obs e δ x' γ)) (lineAt p j h) ∧ TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h)

/-- **Open** (capacity). For each level there is a stop which cuts the boundary line at the end of the stub. -/
def HeadStep : Prop := ForPairs HeadClaim

def ChamberClaim : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → OnWit p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty →
        ∃ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F

/-- **Open** (plane). The last chamber of the strip is the domain at the tip. -/
def ChamberStep : Prop := ForPairs ChamberClaim

def WordClaim : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnWit p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F →
          N78_Mxw.Opens (movingWord p j) r.2.finish v ∧ ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∀ z ∈ H, v.mean p.q z = g r (localCoord F z) - chi p.q * a z

/-- **Open** (boundary values). The terminal word is the word of the harmonic part of the record, and it opens at the tip as it must (`Opens`). -/
def WordStep : Prop := ForPairs WordClaim

def LandClaim : Claim := fun p u δ e D j G x => ∀ S : Stop, S.good → OnWit p u δ e D j G x fun h x' γ =>
  let w := wOf e δ u D j x' γ
  let E := edgeOf (lensM e j x) (obs e δ x' γ)
  S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
    Arrives (obs e δ x' γ) (lensM e j x) (!j) ((S.rest (lineAt p j h)).through E) ∧
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ (T : Set ℂ) (tip : Sph) (F : SphereMap), ChamberFits (lensM e j x) w.1 D₀ T E tip F →
          ∀ᵐ c ∂chordal p.q v, Arrives (obs e δ x' γ) (lensM e j x) (!j) ((c.map F).through E) →
            ((c.map D₀.chart).through w.1.oneEdge).finish ∈ w.1.receive (!j)

/-- **Open** (plane). The boundary line ends in the receiver, and a flow line of the last chamber which ends there lands on the receiver of the strip. -/
def LandStep : Prop := ForPairs LandClaim

end IGBlueprint.Lib.N78_Mxy
