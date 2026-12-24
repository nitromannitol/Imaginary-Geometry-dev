import IGBlueprint.Lib.N78_MxfTxt

/-! Node 78.1: the two law steps of `N78_MxfTxt` in EQUALITY form, `WorldStepEq` and `ReadStepEq`. By w1.

The experiment is that of `N78_MxfTxt`, typed only there (`SameLens`, `Witness`, `three`, `record`, `flowTo`, ...). With
`StopStep` and `ChordStepB` these two give `cx_cond` (`CxEq.lean`); `cx_mass` follows from the `≤` forms of group L.

A chart at the tip may be turned by `2 pi`, which moves the heights of the word, so `ChordStep` as typed is false for
`q` in `(2,4)` (igx-s2). `Opens`, `ChordStepB`, `ReadStepB` are the words of group L (their comment 8017485127 on
`leo/78-80-11-pieces`; no file of theirs has them at `ece79ee3`). When a common file has them, they go from here.
`TipChart` is unchanged.

The new `lensProp` (exists `k`) is at `ece79ee3`; the text here is the same over it. The sha of this file was built over
the old one (`N78_1FinWrd`, the translate by 1) and the common files of `bea6932b5`, whose statement files did not change
up to `ece79ee3`. For `j = true` the words are meant only over the new one.

INDEX OF THE RAYS (second text; without it both equality forms were FALSE, found by igx-s2). `Witness` fixes the rays `γ`
of a trial only by their curves, and `GapZero` in `Succeeds` reads their lifts: a ray shifted by `Ray.addIndex` has the
same curve and another terminal index. So a trial whose auxiliary lands with a nonzero gap had a witness with a shifted
`γ` which counted as a success. Both forms now ask `IndexOnce e G` of the set `G`; `Witness` is group L's. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- (data, held crossing), the moving crossing up to the entry of the terminal chamber, and the rest of it. -/
def cxT (p : PairParameters) (j : Bool) (y : OuterTrial) : (AnnularCut × Curve) × Curve × Curve :=
  (cxW j y, cxPref p j y, cxRest p j y)

/-- Group L: the word at the tip has the weights of `w` at 0 if the tip is the start, none otherwise. -/
def Opens (w : Word) (tip : Sph) (v : Word) : Prop := ∀ s, v.cum s 0 = if tip = pt 0 then w.cum s 0 else 0

/-- **Open** (law). `ChordStep` with the clause `Opens`. -/
def ChordStepB : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g → ∀ E : Three → Set Sph, EdgeMeas E →
    let ν := (movingWord p j).field p.q
    let X := graphPath p.q (movingWord p j)
    let K := three p j σ zm zh Cn
    let R := record p j σ zm zh Cn S
    let A := {h | S.alive (E (K h)) (X h)}
    NullMeasurableSet A ν ∧ ∃ Λ : Kernel (Three × Curve) Curve, IsMarkovKernel Λ ∧
      Given (ν.restrict A) R (fun h => (S.rest (X h)).through (E (K h))) Λ ∧
      ∀ᵐ h ∂ν, h ∈ A → GoesOn zm (K h) → EdgeOK zm zh (K h) (E (K h)) → ∀ (F : SphereMap) (v : Word),
        TipChart p.q (recSet zm zh (R h)) (E (K h)) (g (R h)) (R h).2.finish F v →
          Opens (movingWord p j) (R h).2.finish v → Λ (R h) = flowTo p.q (E (K h)) F v

/-- **Open** (geometry). `ReadStep` with the clause `Opens`. -/
def ReadStepB : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (D : ℝ) (j : Bool),
    ∃ G : Set (DirectedPair × (Ray × Ray)), Conull p P e G ∧ ∀ᵐ x ∂P, SameLens e j (pr x j) →
      let zm := pointAtSeed (pr x j) (e.seed (!j))
      let zh := pointAtSeed (pr x j) (e.seed j)
      let σ := e.side j
      let ν := (movingWord p j).field p.q
      let X := graphPath p.q (movingWord p j)
      ∀ Cn : HField → Curve, Continued' p j σ zm zh Cn →
        ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
          ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j σ zm zh Cn (St k) (g k)) →
            ∃ Ln : ℕ → Set ((Three × Curve) × Curve), (∀ k, MeasurableSet (Ln k)) ∧
              ∀ᵐ h ∂ν, ∀ x' γ, Witness p e δ u D j G x h x' γ → TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
                let k := three p j σ zm zh Cn h
                let S := St (κ k)
                let r := record p j σ zm zh Cn S h
                S.alive (E k) (X h) ∧ GoesOn zm k ∧ EdgeOK zm zh k (E k) ∧ (r, (S.rest (X h)).through (E k)) ∈ Ln (κ k) ∧
                  ∃ (F : SphereMap) (v : Word), TipChart p.q (recSet zm zh r) (E k) (g (κ k) r) r.2.finish F v ∧
                    Opens (movingWord p j) r.2.finish v ∧ flowTo p.q (E k) F v (Prod.mk r ⁻¹' Ln (κ k)) ≤
                      (cxTerm p j (wOf e δ u D j x' γ)).2 (cxLands j (wOf e δ u D j x' γ))

/-- The set `G` determines the terminal index of the rays: two members with the same pair and the same auxiliaries have the
same terminal index where they land. (A `G` which decodes the index from the curve has this.) -/
def IndexOnce (e : Exp) (G : Set (DirectedPair × (Ray × Ray))) : Prop :=
  ∀ (x : DirectedPair) (γ γ' : Ray × Ray), (x, γ) ∈ G → (x, γ') ∈ G → (∀ j : Bool, aux e x γ j = aux e x γ' j) →
    ∀ (j : Bool) (y : ℝ) (m : ℤ), landsAt e x j (rayOf γ j) y →
      ((Passage.ray hWin (chartSeed e x j) (rayOf γ j) 1 0).terminalIndex y m ↔
        (Passage.ray hWin (chartSeed e x j) (rayOf γ' j) 1 0).terminalIndex y m)

/-- `worth`, for a function of the whole moving crossing. -/
def worthT (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray)))
    (Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) (x : DirectedPair) (h : HField) : ℝ≥0∞ :=
  ⨆ (x' : DirectedPair) (γ : Ray × Ray) (_ : Witness p e δ u D j G x h x' γ), Φ (cxT p j (trialMap e δ u D x' γ 0))

/-- The integral of `worthT` over the field of one pair. -/
def worldT (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray)))
    (Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) (x : DirectedPair) : ℝ≥0∞ :=
  if SameLens e j (pr x j) then ∫⁻ h, worthT p e δ u D j G Φ x h ∂(movingWord p j).field p.q else 0

/-- **Open** (law). The success law of (data, held crossing, moving crossing) IS the law seen in the experiment with one
field in the lens of the seeds. The first conjunct is used to carry null sets of the success law to the experiment (the
supremum in `worthT` is not measurable by itself). -/
def WorldStepEq : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ →
    ∀ (j : Bool) (G : Set (DirectedPair × (Ray × Ray))), (∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) → IndexOnce e G →
      ∀ Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞, Measurable Φ →
        AEMeasurable (worldT p e δ u D j G Φ) P ∧
        ∫⁻ y, Φ (cxT p j y) ∂onSuccess (S.R δ u D) = ∫⁻ x, worldT p e δ u D j G Φ x ∂P

/-- **Open** (geometry). `ReadStepB` with equality, on a `G` with `IndexOnce`. For almost every pair, beside `κ`, `E`, `St` and the landing event `Ln k`,
there are measurable readings `V k` (data, held crossing, prefix) of the record and `Tr k` (rest of the moving crossing)
of the record and the flow line. For almost every field: (i) on a witness these are its values, the record is alive and
lands, and the law of the terminal chamber on the receiver IS the image of the flow line of `ChordStepB` on the landing
event; (ii) a record which is alive and lands has a witness. -/
def ReadStepEq : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (D : ℝ) (j : Bool),
    ∃ G : Set (DirectedPair × (Ray × Ray)), Conull p P e G ∧ IndexOnce e G ∧ ∀ᵐ x ∂P, SameLens e j (pr x j) →
      let zm := pointAtSeed (pr x j) (e.seed (!j))
      let zh := pointAtSeed (pr x j) (e.seed j)
      let σ := e.side j
      let ν := (movingWord p j).field p.q
      let X := graphPath p.q (movingWord p j)
      ∀ Cn : HField → Curve, Continued' p j σ zm zh Cn →
        ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
          ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j σ zm zh Cn (St k) (g k)) →
            ∃ (Ln : ℕ → Set ((Three × Curve) × Curve)) (V : ℕ → Three × Curve → (AnnularCut × Curve) × Curve)
              (Tr : ℕ → (Three × Curve) × Curve → Curve),
              (∀ k, MeasurableSet (Ln k)) ∧ (∀ k, Measurable (V k)) ∧ (∀ k, Measurable (Tr k)) ∧
              ∀ᵐ h ∂ν,
                let k := three p j σ zm zh Cn h
                let S := St (κ k)
                let r := record p j σ zm zh Cn S h
                let c := (S.rest (X h)).through (E k)
                (∀ x' γ, Witness p e δ u D j G x h x' γ → TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
                  let y := trialMap e δ u D x' γ 0
                  S.alive (E k) (X h) ∧ GoesOn zm k ∧ EdgeOK zm zh k (E k) ∧ (r, c) ∈ Ln (κ k) ∧
                    cxT p j y = ((V (κ k) r).1, (V (κ k) r).2, Tr (κ k) (r, c)) ∧
                    ∃ (F : SphereMap) (v : Word), TipChart p.q (recSet zm zh r) (E k) (g (κ k) r) r.2.finish F v ∧ Opens (movingWord p j) r.2.finish v ∧
                      (cxTerm p j (cxW j y)).2.restrict (cxLands j (cxW j y)) =
                        ((flowTo p.q (E k) F v).restrict (Prod.mk r ⁻¹' Ln (κ k))).map (fun c' => Tr (κ k) (r, c'))) ∧
                (S.alive (E k) (X h) → (r, c) ∈ Ln (κ k) → ∃ x' γ, Witness p e δ u D j G x h x' γ ∧
                  TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)))

end IGBlueprint.Lib.N78_Mxf
