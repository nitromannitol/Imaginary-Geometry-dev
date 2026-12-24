import IGBlueprint.Lib.N78_MyuTxt
import IGBlueprint.Lib.N78_MyzTxt
import IGBlueprint.Lib.N78_MylTxt

/-!
# Node 78.1, `cx_cond`: the cut

`cx_cond` (the conditional law of the rest of the moving crossing, given the data, the held crossing and the prefix) by the experiment with one field of `N78_MxfTxt`, with EQUALITY.
The condition on the field is `both`: the seed line of the moving seed joins the boundary line (`N78_Myu.JoinedAt`) and the ray of the held seed lands on the wall with gap zero
(`HeldLands`). Both are properties of the field alone; no condition on the index of the rays of the trial is needed, and no decoder of the index.

Six open parts, all in this file:
* `WorldEqStep` (law): the success law of (data, held crossing, prefix, rest) IS the law seen in the experiment on the fields with `both`.
* `CoverStep` (law): a field with `both` whose seeds are on their sides has a trial in every conull set with its curves and with gap zero.
* `SeenStep` (plane, measurability): data, held crossing and prefix are read from the record, the rest from the record and the rest of the boundary line; the flow line of the last
  chamber in the chart of the lens and in the chart of the strip are the same curve and land together.
* `BackStep` (flow lines, plane): the converse. A good record whose rest arrives in the receiver is a success.
* `ReadJoinStep`: the four above parts of the geometry and the six parts `…J` give `ReadEqStep`.
* `CxJoinStep`: `WorldEqStep`, `CoverStep`, `StopStep`, `ChordStepB`, `ReadEqStep` give `CxCond`, the text of `cx_cond` (which is all the root uses of `E3.CxSame`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-! ### The words -/

/-- The ray of the held seed line of the field (the third entry of `three`). -/
abbrev heldRay (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (h : HField) : Ray :=
  seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h

/-- The ray of the held seed lands on the wall with gap zero (the index of `GapZero`). A property of the field alone. -/
def HeldLands (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (h : HField) : Prop :=
  ∃ y : ℝ, GapLands (zH e j x) (heldRay p e j x h) y

/-- The condition on the field: the moving seed line joins the boundary line, the held seed line lands with gap zero. -/
def both : N78_Myz.Cond := fun p e j x h => N78_Myu.JoinedAt p e j x h ∧ HeldLands p e j x h

/-- The two seeds are on their sides of the boundary line (the event `N78_Mxv.Cond` at the logarithms of the seeds). -/
def Sides (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (h : HField) : Prop :=
  (onRight (lineAt p j h) (zM e j x) ↔ (e.side (!j) != j) = true) ∧ (onRight (lineAt p j h) (zH e j x) ↔ (e.side (!j) != j) = false)

/-- The clauses of `Witness` on the curves: the trial `(x', γ)` has the held path and the outer traversals of `x`, the boundary line of `h` in the lens of the seeds, and the two
seed lines of `h` as auxiliaries. Nothing on `G`, on success or on the index of the rays. -/
def Fits (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (h : HField) (x' : DirectedPair) (γ : Ray × Ray) : Prop :=
  let a := heldLift (pr x j)
  let w := movingWord p j
  let lm := lensAtSeed (pr x j) (e.seed (!j))
  let lh := lensAtSeed (pr x j) (e.seed j)
  let X := graphPath p.q w h
  pr x' j = pr x j ∧
    (∀ l : Lens, l.incident a (a.translate 1) → l.scaled → l.dom ≠ lm.dom →
      l.traversal (relativeLift a (pr x' (!j))).packedLine = l.traversal (relativeLift a (pr x (!j))).packedLine) ∧
    lm.traversal (relativeLift a (pr x' (!j))).packedLine = X ∧
    aux e x' γ (!j) = ((seedCurve p.q w (pointAtSeed (pr x j) (e.seed (!j))) 0 h).through X.trace).map (atInfinity lm.project) ∧
    aux e x' γ j = ((seedCurve p.q w (pointAtSeed (pr x j) (e.seed j)) (turn p j (e.side j)) h).through X.trace).map (atInfinity lh.project)

theorem witness_iff {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair} {h : HField}
    {x' : DirectedPair} {γ : Ray × Ray} :
    Witness p e δ u D j G x h x' γ ↔ (x', γ) ∈ G ∧ Succeeds e δ u D x' γ ∧ Fits p e j x h x' γ := Iff.rfl

/-- (data, held crossing), the moving crossing up to the entry of the terminal chamber, and the rest of it. -/
def cxT (p : PairParameters) (j : Bool) (y : OuterTrial) : (AnnularCut × Curve) × Curve × Curve :=
  (cxW j y, cxPref p j y, cxRest p j y)

/-- `worth`, for a function of the whole moving crossing. -/
def worthT (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray)))
    (Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) (x : DirectedPair) (h : HField) : ℝ≥0∞ :=
  ⨆ (x' : DirectedPair) (γ : Ray × Ray) (_ : Witness p e δ u D j G x h x' γ), Φ (cxT p j (trialMap e δ u D x' γ 0))

/-- The integral of `worthT` over the fields of one pair with `both`. -/
def worldB (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray)))
    (Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) (x : DirectedPair) : ℝ≥0∞ :=
  if SameLens e j (pr x j) then
    ∫⁻ h, (if both p e j x h then worthT p e δ u D j G Φ x h else 0) ∂(movingWord p j).field p.q else 0

/-! ### The law -/

/-- **Open** (law). The success law of (data, held crossing, prefix, rest) IS the law seen in the experiment with one field, on the fields with `both`, for every conull
set of trials inside one good set `G₀`. -/
def WorldEqStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ →
    ∀ j : Bool, CxHeldOK p j (onSuccess (S.R δ u D)) → CxTermOK p j (onSuccess (S.R δ u D)) → CxSplitOK p j (onSuccess (S.R δ u D)) →
      ∃ G₀ : Set (DirectedPair × (Ray × Ray)), Conull p P e G₀ ∧ ∀ G ⊆ G₀, (∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) →
        ∀ Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞, Measurable Φ →
          AEMeasurable (worldB p e δ u D j G Φ) P ∧
          ∫⁻ y, Φ (cxT p j y) ∂onSuccess (S.R δ u D) = ∫⁻ x, worldB p e δ u D j G Φ x ∂P

/-- **Open** (law). Every conull set of trials holds, for almost every pair and almost every field with `both` whose seeds are on their sides, a trial with the curves of the
field whose rays land with gap zero. -/
def CoverStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))), Conull p P e G →
    ∀ᵐ x ∂P, SameLens e j (pr x j) → ∀ᵐ h ∂(movingWord p j).field p.q, both p e j x h → Sides p e j x h →
      ∃ (x' : DirectedPair) (γ : Ray × Ray), (x', γ) ∈ G ∧ Fits p e j x h x' γ ∧ GapZero e x' γ

/-! ### The geometry -/

def SeenClaim : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn → ∀ S : Stop, S.good →
  ∃ (V : Three × Curve → (AnnularCut × Curve) × Curve) (Tr : (Three × Curve) × Curve → Curve), Measurable V ∧ Measurable Tr ∧
    N78_Myz.OnWitC both p u δ e D j G x fun h x' γ =>
      let w := wOf e δ u D j x' γ
      let E := edgeOf (lensM e j x) (obs e δ x' γ)
      let r := recAt p e j x Cn S h
      S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) → TermDraw p j w (cxTerm p j w) →
        cxT p j (trialMap e δ u D x' γ 0) = ((V r).1, (V r).2, Tr (r, (S.rest (lineAt p j h)).through E)) ∧
        ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
          ∀ (T : Set ℂ) (tip : Sph) (F : SphereMap), ChamberFits (lensM e j x) w.1 D₀ T E tip F →
            ∀ᵐ c ∂chordal p.q v,
              (((c.map D₀.chart).through w.1.oneEdge).finish ∈ w.1.receive (!j) → Arrives (obs e δ x' γ) (lensM e j x) (!j) ((c.map F).through E)) ∧
              Tr (r, (c.map F).through E) = (c.map D₀.chart).through w.1.oneEdge

/-- **Open** (plane, measurability). On a witness the data, the held crossing and the prefix are a measurable function `V` of the record, the rest of the moving crossing a
measurable function `Tr` of the record and of the rest of the boundary line. For a flow line of the last chamber, `Tr` of its image in the lens is its image in the strip,
and if the latter ends in the receiver of the strip, the former arrives in the receiver of the observation (the converse of the second half of `LandStepJ`). -/
def SeenStep : Prop := ForPairs SeenClaim

def BackClaim : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ O : Three → OuterObservation, Measurable O →
    N78_Myz.OnWitC both p u δ e D j G x (fun h x' γ => obs e δ x' γ = O (threeAt p e j x Cn h)) →
    ∀ S : Stop, S.good → ∀ k₀ : ℕ, ∃ R : Set (Three × Curve), MeasurableSet R ∧ ∀ᵐ h ∂(movingWord p j).field p.q,
      let k := threeAt p e j x Cn h
      let r := recAt p e j x Cn S h
      let E := edgeOf (lensM e j x) (O k)
      (both p e j x h → ∀ x' γ, Witness p e δ u D j G x h x' γ → cutLevel u D (obs e δ x' γ) = k₀ →
        TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h) → r ∈ R) ∧
      (r ∈ R → S.alive E (lineAt p j h) → Arrives (O k) (lensM e j x) (!j) ((S.rest (lineAt p j h)).through E) →
        both p e j x h ∧ Sides p e j x h ∧ ∀ x' γ, (x', γ) ∈ G → Fits p e j x h x' γ → GapZero e x' γ →
          Succeeds e δ u D x' γ ∧ cutLevel u D (obs e δ x' γ) = k₀ ∧
            TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h))

/-- **Open** (flow lines, plane). The converse. For a stop `S` and a level `k₀` there is a measurable set `R` of records: the record of a witness of this level and stop is in `R`;
and for a record in `R` which is alive and whose rest arrives in the receiver, the field has `both`, the seeds are on their sides, and every trial of `G` with the curves of
the field and with gap zero succeeds, with this level and this stop. -/
def BackStep : Prop := ForPairs BackClaim

/-- The claim of `ReadEqStep` at one pair: `ReadClaimJ` with equality on the fields with `both`, and the converse. -/
def ReadEqClaim : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
    ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn (St k) (g k)) →
      ∃ (Ln : ℕ → Set ((Three × Curve) × Curve)) (V : ℕ → Three × Curve → (AnnularCut × Curve) × Curve) (Tr : ℕ → (Three × Curve) × Curve → Curve),
        (∀ k, MeasurableSet (Ln k)) ∧ (∀ k, Measurable (V k)) ∧ (∀ k, Measurable (Tr k)) ∧
        ∀ᵐ h ∂(movingWord p j).field p.q,
          let k := threeAt p e j x Cn h
          let S := St (κ k)
          let r := recAt p e j x Cn S h
          let c := (S.rest (lineAt p j h)).through (E k)
          (both p e j x h → ∀ x' γ, Witness p e δ u D j G x h x' γ → TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
            S.alive (E k) (lineAt p j h) ∧ GoesOn (zM e j x) k ∧ EdgeOK (zM e j x) (zH e j x) k (E k) ∧ (r, c) ∈ Ln (κ k) ∧
              cxT p j (trialMap e δ u D x' γ 0) = ((V (κ k) r).1, (V (κ k) r).2, Tr (κ k) (r, c)) ∧
              ∃ (F : SphereMap) (v : Word), TipChart p.q (recSet (zM e j x) (zH e j x) r) (E k) (g (κ k) r) r.2.finish F v ∧
                N78_Mxw.Opens (movingWord p j) r.2.finish v ∧
                (cxTerm p j (wOf e δ u D j x' γ)).2.restrict (cxLands j (wOf e δ u D j x' γ)) =
                  ((flowTo p.q (E k) F v).restrict (Prod.mk r ⁻¹' Ln (κ k))).map (fun c' => Tr (κ k) (r, c'))) ∧
          (S.alive (E k) (lineAt p j h) → (r, c) ∈ Ln (κ k) → both p e j x h ∧ Sides p e j x h ∧
            ∀ x' γ, (x', γ) ∈ G → Fits p e j x h x' γ → GapZero e x' γ → Succeeds e δ u D x' γ)

/-- The geometry of `cx_cond`: for almost every pair, on the fields with `both`, a witness is read from the record and the rest of the boundary line, with the law of the last
chamber on the receiver equal to the image of the flow line on the landing event; and a record which is alive and lands is a success. -/
def ReadEqStep : Prop := ForPairs ReadEqClaim

/-! ### The text of `cx_cond` and the two joins -/

/-- The text of `cx_cond` (`E3.cx_cond` in `N78_MylCnd`, there from `E3.CxSame`). -/
def CxCond : Prop := LinesValuedOnce → ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ J : Measure DirectedPair, J = P → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
      TargetChange → CxHeldOK p j (onSuccess (S.R δ u D)) → CxTermOK p j (onSuccess (S.R δ u D)) → CxSplitOK p j (onSuccess (S.R δ u D)) →
    Given (onSuccess (S.R δ u D)) (fun x => (cxW j x, cxPref p j x)) (cxRest p j)
      (fun z => ((cxTerm p j z.1).2 (cxLands j z.1))⁻¹ • ((cxTerm p j z.1).2).restrict (cxLands j z.1))

/-- **Open** (assembly, geometry). `ReadEqStep` from `SeenStep`, `BackStep` and the six parts of `ReadStepJ`. -/
def ReadJoinStep : Prop := SeenStep → BackStep → N78_Myu.ObsStepJ → N78_Myu.EdgeStepJ → N78_Myu.HeadStepJ → N78_Myu.ChamberStepJ → N78_Myu.WordStepJ →
  N78_Myu.LandStepJ → ReadEqStep

/-- **Open** (assembly, measure). `cx_cond` from the experiment with equality. -/
def CxJoinStep : Prop := WorldEqStep → CoverStep → StopStep → N78_Mxw.ChordStepB → ReadEqStep → CxCond

/-- The end: `cx_cond` from the open parts. -/
theorem cxCond_of (hJ : CxJoinStep) (hR : ReadJoinStep) (hW : WorldEqStep) (hC : CoverStep) (hS : SeenStep) (hB : BackStep)
    (hSt : StopStep) (hCh : N78_Mxw.ChordStepB) (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hCm : N78_Myu.ChamberStepJ)
    (hWd : N78_Myu.WordStepJ) (hL : N78_Myu.LandStepJ) : CxCond :=
  hJ hW hC hSt hCh (hR hS hB hO hE hH hCm hWd hL)

end IGBlueprint.Lib.N78_Mzf
