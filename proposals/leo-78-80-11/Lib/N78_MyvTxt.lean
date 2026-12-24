import IGBlueprint.Lib.N78_MxyTie

/-!
# Node 78.1, `cx_mass`: the witness with a merged seed line (TEXT CHANGE)

`Witness` compares the curves of a trial with the lines of the field `h`. That the seed line of `h` merges with the boundary line does not follow from this: gap zero is a
clause on the ray of the trial, and the integer of a ray is not read from its curve. `WitnessM` has it as a clause (`E3.Merged`). `WorldStepM` is `WorldStep` with
this clause (route: `N78_Msm.successMerged`), `ReadStepM` is `ReadStepB` with it, and so are the parts `ObsStepM`, `EdgeStepM`, `HeadStepM`, `ChamberStepM`, `WordStepM`, `LandStepM`. Each old
part gives the new one (`obs_weak`, …).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myv
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- A witness whose seed line `L` merges with the boundary line. -/
def WitnessM (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair) (h : HField)
    (x' : DirectedPair) (γ : Ray × Ray) : Prop :=
  Witness p e δ u D j G x h x' γ ∧
    Merged (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) (pointAtSeed (pr x j) (e.seed (!j))) 0 h)

/-- `worth` over these witnesses. -/
def worthM (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (φ : AnnularCut × Curve → ℝ≥0∞)
    (x : DirectedPair) (h : HField) : ℝ≥0∞ :=
  ⨆ (x' : DirectedPair) (γ : Ray × Ray) (_ : WitnessM p e δ u D j G x h x' γ), φ (wOf e δ u D j x' γ)

/-- `WorldStep` with merged witnesses. -/
def WorldStepM : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ →
    ∀ (j : Bool) (G : Set (DirectedPair × (Ray × Ray))), (∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) → ∀ φ : AnnularCut × Curve → ℝ≥0∞, Measurable φ →
      ∫⁻ w, φ w ∂(onSuccess (S.R δ u D)).map (cxW j) ≤
        ∫⁻ x, (if SameLens e j (pr x j) then ∫⁻ h, worthM p e δ u D j G φ x h ∂(movingWord p j).field p.q else 0) ∂P

/-- For almost every field, every merged witness has the property `R`. -/
def OnWitM (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair)
    (R : HField → DirectedPair → Ray × Ray → Prop) : Prop :=
  ∀ᵐ h ∂(movingWord p j).field p.q, ∀ x' γ, WitnessM p e δ u D j G x h x' γ → R h x' γ

theorem OnWit.weak {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair}
    {R : HField → DirectedPair → Ray × Ray → Prop} (h : OnWit p u δ e D j G x R) : OnWitM p u δ e D j G x R :=
  Eventually.mono h fun _ a x' γ hW => a x' γ hW.1

/-! ### `ReadStepB` and its parts -/

/-- `ReadStepB` with merged witnesses. -/
def ReadClaimM : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
    ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn (St k) (g k)) →
      ∃ Ln : ℕ → Set ((Three × Curve) × Curve), (∀ k, MeasurableSet (Ln k)) ∧ OnWitM p u δ e D j G x fun h x' γ =>
          TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
            let k := threeAt p e j x Cn h
            let S := St (κ k)
            let r := recAt p e j x Cn S h
            S.alive (E k) (lineAt p j h) ∧ GoesOn (zM e j x) k ∧ EdgeOK (zM e j x) (zH e j x) k (E k) ∧ (r, (S.rest (lineAt p j h)).through (E k)) ∈ Ln (κ k) ∧
              ∃ (F : SphereMap) (v : Word), TipChart p.q (recSet (zM e j x) (zH e j x) r) (E k) (g (κ k) r) r.2.finish F v ∧
                N78_Mxw.Opens (movingWord p j) r.2.finish v ∧
                flowTo p.q (E k) F v (Prod.mk r ⁻¹' Ln (κ k)) ≤ (cxTerm p j (wOf e δ u D j x' γ)).2 (cxLands j (wOf e δ u D j x' γ))

def ReadStepM : Prop := ForPairs ReadClaimM

def ObsClaimM : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ O : Three → OuterObservation, Measurable O ∧ OnWitM p u δ e D j G x fun h x' γ => obs e δ x' γ = O (threeAt p e j x Cn h)

/-- `ObsStep` with merged witnesses. -/
def ObsStepM : Prop := ForPairs ObsClaimM

def EdgeClaimM : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  OnWitM p u δ e D j G x fun h x' γ => GoesOn (zM e j x) (threeAt p e j x Cn h) ∧
    EdgeOK (zM e j x) (zH e j x) (threeAt p e j x Cn h) (edgeOf (lensM e j x) (obs e δ x' γ))

/-- `EdgeStep` with merged witnesses. -/
def EdgeStepM : Prop := ForPairs EdgeClaimM

def HeadClaimM : Claim := fun p u δ e D j G x => ∀ k : ℕ, ∃ S : Stop, S.good ∧
  OnWitM p u δ e D j G x fun h x' γ => cutLevel u D (obs e δ x' γ) = k →
    S.alive (edgeOf (lensM e j x) (obs e δ x' γ)) (lineAt p j h) ∧ TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h)

/-- `HeadStep` with merged witnesses. -/
def HeadStepM : Prop := ForPairs HeadClaimM

def ChamberClaimM : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → OnWitM p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty →
        ∃ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F

/-- `ChamberStep` with merged witnesses. -/
def ChamberStepM : Prop := ForPairs ChamberClaimM

def WordClaimM : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnWitM p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F →
          N78_Mxw.Opens (movingWord p j) r.2.finish v ∧ ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∀ z ∈ H, v.mean p.q z = g r (localCoord F z) - chi p.q * a z

/-- `WordStep` with merged witnesses. -/
def WordStepM : Prop := ForPairs WordClaimM

def LandClaimM : Claim := fun p u δ e D j G x => ∀ S : Stop, S.good → OnWitM p u δ e D j G x fun h x' γ =>
  let w := wOf e δ u D j x' γ
  let E := edgeOf (lensM e j x) (obs e δ x' γ)
  S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
    Arrives (obs e δ x' γ) (lensM e j x) (!j) ((S.rest (lineAt p j h)).through E) ∧
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ (T : Set ℂ) (tip : Sph) (F : SphereMap), ChamberFits (lensM e j x) w.1 D₀ T E tip F →
          ∀ᵐ c ∂chordal p.q v, Arrives (obs e δ x' γ) (lensM e j x) (!j) ((c.map F).through E) →
            ((c.map D₀.chart).through w.1.oneEdge).finish ∈ w.1.receive (!j)

/-- `LandStep` with merged witnesses. -/
def LandStepM : Prop := ForPairs LandClaimM

/-! ### The old parts give the new ones -/

theorem ForPairs.weak {Q R : Claim} (hQR : ∀ p u δ e D j G x, Q p u δ e D j G x → R p u δ e D j G x) (h : ForPairs Q) : ForPairs R :=
  fun p P hp hP u hu δ hm hf ht e D j => by
    obtain ⟨G, hG, hx⟩ := h p P hp hP u hu δ hm hf ht e D j
    exact ⟨G, hG, hx.mono fun x a b => hQR _ _ _ _ _ _ _ _ (a b)⟩

theorem obs_weak (h : ObsStep) : ObsStepM := ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC => by
  obtain ⟨O, h1, h2⟩ := a Cn hC; exact ⟨O, h1, OnWit.weak h2⟩) h
theorem edge_weak (h : EdgeStep) : EdgeStepM := ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC => OnWit.weak (a Cn hC)) h
theorem head_weak (h : HeadStep) : HeadStepM := ForPairs.weak (fun _ _ _ _ _ _ _ _ a k => by
  obtain ⟨S, h1, h2⟩ := a k; exact ⟨S, h1, OnWit.weak h2⟩) h
theorem chamber_weak (h : ChamberStep) : ChamberStepM := ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC S hS => OnWit.weak (a Cn hC S hS)) h
theorem word_weak (h : WordStep) : WordStepM := ForPairs.weak (fun _ _ _ _ _ _ _ _ a Cn hC S hS g hg => OnWit.weak (a Cn hC S hS g hg)) h
theorem land_weak (h : LandStep) : LandStepM := ForPairs.weak (fun _ _ _ _ _ _ _ _ a S hS => OnWit.weak (a S hS)) h

end IGBlueprint.Lib.N78_Myv
