import IGBlueprint.Lib.N78_MxyTie
import IGBlueprint.Lib.N78_MxwAsm

/-!
# Node 78.1, `cx_mass`: the corrected texts of `WorldStep`, `ReadStepB` and its parts (one more clause: `Joined`)

`Witness` (N78_MxfTxt) compares the CURVE of the auxiliary with the seed line `L` of the field up to its first point on the boundary line `X`. The clause `GapZero` of the trial speaks
of the index of the RAY, an integer which the curve does not show. For `8/3 < κ` the line `L` of the field may touch `X` with another index and leave it again; the same curve with the
index moved is the auxiliary of a trial with gap zero. Then `L` and its continuation do not follow the observed line, and nothing about `X` can be read from them. So the texts need the
clause that `L` goes along `X` from its first point on `X` on. It is a property of the field alone.

* `Joined X L`: from its first point on `X` on, `L` is a piece of `X`, run through forwards.
* `WorldStepJ`: the success law is seen in the experiment with one field, on the fields with `Joined`. (Stronger than `WorldStep`.)
* `ReadStepJ` and the parts `ObsStepJ`, …, `LandStepJ`: the old words, for almost every field with `Joined`. (Weaker than the old texts: `ReadStepJ.of`, `….of`.)
The assemblies are in `N78_MyuAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myu
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- From its first point on `X` on, the line `L` is a piece of `X`, run through forwards. -/
def Joined (X L : Curve) : Prop := ∃ t t' : ℝ, 0 < t ∧ t < t' ∧ t' ≤ 1 ∧ L.part (L.firstTime X.trace) 1 = X.part t t'

/-- The seed line of the field from the moving seed goes along the boundary line from its first point on it. -/
def JoinedAt (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (h : HField) : Prop :=
  Joined (lineAt p j h) (seedCurve p.q (movingWord p j) (zM e j x) 0 h)

/-- For almost every field with `Joined`, every witness has the property `R`. -/
def OnWitJ (p : PairParameters) (u : ℝ) (δ : Decor) (e : Exp) (D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (x : DirectedPair)
    (R : HField → DirectedPair → Ray × Ray → Prop) : Prop :=
  ∀ᵐ h ∂(movingWord p j).field p.q, JoinedAt p e j x h → ∀ x' γ, Witness p e δ u D j G x h x' γ → R h x' γ

/-! ### The law -/

/-- **Open** (law). `WorldStep`, on the fields with `Joined`. -/
def WorldStepJ : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ (e : Exp) (S : Source p P e) (D : ℝ), AEMeasurable (S.trial δ u D) S.μ →
    ∀ (j : Bool) (G : Set (DirectedPair × (Ray × Ray))), (∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) → ∀ φ : AnnularCut × Curve → ℝ≥0∞, Measurable φ →
      ∫⁻ w, φ w ∂(onSuccess (S.R δ u D)).map (cxW j) ≤
        ∫⁻ x, (if SameLens e j (pr x j) then
          ∫⁻ h, (if JoinedAt p e j x h then worth p e δ u D j G φ x h else 0) ∂(movingWord p j).field p.q else 0) ∂P

/-! ### The parts of the geometry -/

def ObsClaimJ : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ O : Three → OuterObservation, Measurable O ∧ OnWitJ p u δ e D j G x fun h x' γ => obs e δ x' γ = O (threeAt p e j x Cn h)

/-- **Open** (plane, lines). The observation is a function of the three lines. -/
def ObsStepJ : Prop := ForPairs ObsClaimJ

def EdgeClaimJ : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  OnWitJ p u δ e D j G x fun h x' γ => GoesOn (zM e j x) (threeAt p e j x Cn h) ∧
    EdgeOK (zM e j x) (zH e j x) (threeAt p e j x Cn h) (edgeOf (lensM e j x) (obs e δ x' γ))

/-- **Open** (plane, order on the two walls). -/
def EdgeStepJ : Prop := ForPairs EdgeClaimJ

def HeadClaimJ : Claim := fun p u δ e D j G x => ∀ k : ℕ, ∃ S : Stop, S.good ∧
  OnWitJ p u δ e D j G x fun h x' γ => cutLevel u D (obs e δ x' γ) = k →
    S.alive (edgeOf (lensM e j x) (obs e δ x' γ)) (lineAt p j h) ∧ TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S (lineAt p j h)

/-- **Open** (capacity). For each level there is a stop which cuts the boundary line at the end of the stub. -/
def HeadStepJ : Prop := ForPairs HeadClaimJ

def ChamberClaimJ : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → OnWitJ p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty →
        ∃ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F

/-- **Open** (plane). The last chamber of the strip is the domain at the tip. -/
def ChamberStepJ : Prop := ForPairs ChamberClaimJ

def WordClaimJ : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∀ S : Stop, S.good → ∀ g, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn S g → OnWitJ p u δ e D j G x fun h x' γ =>
    let w := wOf e δ u D j x' γ
    let E := edgeOf (lensM e j x) (obs e δ x' γ)
    let r := recAt p e j x Cn S h
    S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ F, ChamberFits (lensM e j x) w.1 D₀ (recSet (zM e j x) (zH e j x) r) E r.2.finish F →
          N78_Mxw.Opens (movingWord p j) r.2.finish v ∧ ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∀ z ∈ H, v.mean p.q z = g r (localCoord F z) - chi p.q * a z

/-- **Open** (boundary values). The terminal word is the word of the harmonic part of the record, and it opens at the tip as it must (`Opens`). -/
def WordStepJ : Prop := ForPairs WordClaimJ

def LandClaimJ : Claim := fun p u δ e D j G x => ∀ S : Stop, S.good → OnWitJ p u δ e D j G x fun h x' γ =>
  let w := wOf e δ u D j x' γ
  let E := edgeOf (lensM e j x) (obs e δ x' γ)
  S.alive E (lineAt p j h) → TipFits (lensM e j x) w.1.stub S (lineAt p j h) →
    Arrives (obs e δ x' γ) (lensM e j x) (!j) ((S.rest (lineAt p j h)).through E) ∧
      ∀ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty → ∀ v, w.1.terminalWord p (!j) w.2 D₀ v →
        ∀ (T : Set ℂ) (tip : Sph) (F : SphereMap), ChamberFits (lensM e j x) w.1 D₀ T E tip F →
          ∀ᵐ c ∂chordal p.q v, Arrives (obs e δ x' γ) (lensM e j x) (!j) ((c.map F).through E) →
            ((c.map D₀.chart).through w.1.oneEdge).finish ∈ w.1.receive (!j)

/-- **Open** (plane). The boundary line ends in the receiver, and a flow line of the last chamber which ends there lands on the receiver of the strip. -/
def LandStepJ : Prop := ForPairs LandClaimJ

/-- `WordStepT` with `Joined`. -/
def WordStepTJ : Prop := TieStep → WordStepJ

/-- The claim of `ReadStepJ` at one pair. -/
def ReadClaimJ : Claim := fun p u δ e D j G x => ∀ Cn, Continued' p j (e.side j) (zM e j x) (zH e j x) Cn →
  ∃ (κ : Three → ℕ) (E : Three → Set Sph) (St : ℕ → Stop), Measurable κ ∧ EdgeMeas E ∧ (∀ k, (St k).good) ∧
    ∀ g : ℕ → Three × Curve → ℂ → ℝ, (∀ k, RecValued p j (e.side j) (zM e j x) (zH e j x) Cn (St k) (g k)) →
      ∃ Ln : ℕ → Set ((Three × Curve) × Curve), (∀ k, MeasurableSet (Ln k)) ∧ OnWitJ p u δ e D j G x fun h x' γ =>
        TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)) →
          AtWit p u δ e D j x Cn E (St (κ (threeAt p e j x Cn h))) (g (κ (threeAt p e j x Cn h))) (Ln (κ (threeAt p e j x Cn h))) h x' γ

/-- `ReadStepB` for the fields with `Joined`. -/
def ReadStepJ : Prop := ForPairs ReadClaimJ

/-! ### The old texts give the new ones -/

theorem onWitJ_of {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {G : Set (DirectedPair × (Ray × Ray))} {x : DirectedPair}
    {R : HField → DirectedPair → Ray × Ray → Prop} (h : OnWit p u δ e D j G x R) : OnWitJ p u δ e D j G x R := h.mono fun _ h _ => h

theorem forPairs_mono {Q Q' : Claim} (h : ∀ p u δ e D j G x, Q p u δ e D j G x → Q' p u δ e D j G x) (hQ : ForPairs Q) : ForPairs Q' :=
  fun p P hp hP u hu δ hm hf ht e D j => by
    obtain ⟨G, h1, h2⟩ := hQ p P hp hP u hu δ hm hf ht e D j
    exact ⟨G, h1, h2.mono fun x hx hs => h _ _ _ _ _ _ _ _ (hx hs)⟩

theorem ObsStepJ.of (h : ObsStep) : ObsStepJ := forPairs_mono (fun _ _ _ _ _ _ _ _ h Cn hC => (h Cn hC).imp fun _ h => ⟨h.1, onWitJ_of h.2⟩) h
theorem EdgeStepJ.of (h : EdgeStep) : EdgeStepJ := forPairs_mono (fun _ _ _ _ _ _ _ _ h Cn hC => onWitJ_of (h Cn hC)) h
theorem HeadStepJ.of (h : HeadStep) : HeadStepJ := forPairs_mono (fun _ _ _ _ _ _ _ _ h k => (h k).imp fun _ h => ⟨h.1, onWitJ_of h.2⟩) h
theorem ChamberStepJ.of (h : ChamberStep) : ChamberStepJ := forPairs_mono (fun _ _ _ _ _ _ _ _ h Cn hC S hS => onWitJ_of (h Cn hC S hS)) h
theorem WordStepJ.of (h : WordStep) : WordStepJ := forPairs_mono (fun _ _ _ _ _ _ _ _ h Cn hC S hS g hg => onWitJ_of (h Cn hC S hS g hg)) h
theorem WordStepTJ.of (h : WordStepT) : WordStepTJ := fun hT => WordStepJ.of (h hT)
theorem LandStepJ.of (h : LandStep) : LandStepJ := forPairs_mono (fun _ _ _ _ _ _ _ _ h S hS => onWitJ_of (h S hS)) h

end IGBlueprint.Lib.N78_Myu
