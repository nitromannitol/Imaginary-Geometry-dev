import IGBlueprint.Lib.N78_MylTxt
import IGBlueprint.Lib.N78_MokLnd
import IGBlueprint.Lib.N78_MstStp
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N27_1Decoder

/-!
# Node 78.1: `cx_same` from the model with one field and the same path in a chamber

`proposals/w1-decorlaw-root/DL78/CxModel.lean`, `CxPath.lean`, `CxSame.lean` (team/w1, commit 2a13ed71, by w1).

**TEXT CHANGE.** `chamber_path` is false as typed there: nothing fixes the turn of the chart. `α` and `α + 2π` are both arguments of `ψ'`; the second one moves the
word `v` by `4 - κ` from one weight at `0` to the other, and the moved word can be `ready` too (always for `κ > 2` and weights `0, 0`). Example: `A = H`,
`ψ = id`, `α = 2π`. The line of the moved word in the moved field has another law than the line of the field. Correction: the law of the part in the chamber given the
datum is that of `v` (`hd` in `ChamberPathB`, and the same clause in `CxModelB`). All else is unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

/-- **Open.** The same path in a chamber: `chamber_path` with the law clause `hd`. No experiment in it. -/
def ChamberPathB : Prop := ∀ (Ω X K : Type) [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace K]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (q : ℝ) (hq : 0 < q) (hq4 : q < 4) (w : Word) (hw : w.ready)
    (κ : Ω → K) (h : Ω → HField) (hκ : Measurable κ) (hh : Measurable h)
    (hlaw : Q.map (fun ω => (κ ω, h ω)) = (Q.map κ).prod (w.field q))
    (ζ : K × HField → X) (hζ : Measurable ζ) (ρ : X → K) (hρm : Measurable ρ) (hρ : ∀ ω, ρ (ζ (κ ω, h ω)) = κ ω)
    (g : X → ℂ → ℝ) (A : X → Set ℂ)
    (hM : GreenGiven Q (MeasurableSpace.comap (fun ω => ζ (κ ω, h ω)) inferInstance) h
      (fun ω => regular hWin (g (ζ (κ ω, h ω)))) (fun ω => A (ζ (κ ω, h ω))))
    (ψ : X → ℂ → ℂ) (α : X → ℂ → ℝ) (v : X → Word) (χf : X → SphereMap) (Γ : X × HField → HField)
    (hΓ : Measurable Γ) (hv : Measurable v) (hχ : Measurable fun x : X × Sph => χf x.1 x.2)
    (dec : Word × HField → Curve) (hdec : Measurable dec)
    (hgr : ∀ u : Word, u.ordered → FieldGraph q u (fun f => dec (u, f)))
    (M : Set X) (hMm : MeasurableSet M)
    (hΓe : ∀ᵐ z ∂Q.map (fun ω => ζ (κ ω, h ω)), z ∈ M →
      ∀ k : HField, Γ (z, k) = coordField hWin (ψ z) (α z) (chi q) k)
    (hc : ∀ᵐ ω ∂Q, let z := ζ (κ ω, h ω)
      z ∈ M → ChamberChart q (A z) (g z) (ψ z) (α z) (v z) ∧ (v z).ready ∧ ContinuousOn (χf z) (closure half) ∧
        ∀ u ∈ H, χf z (pt u) = pt (ψ z u))
    (hr : ∀ᵐ ω ∂Q, let z := ζ (κ ω, h ω)
      let Y := graphPath q w (h ω)
      let R := Y.after (Y.through {χf z (pt 0)})
      let C := R.through {χf z pole}
      z ∈ M → χf z (pt 0) ∈ Y.trace ∧ χf z pole ∈ R.trace ∧
        Disjoint (Y.through {χf z (pt 0)}).trace (pt '' (ψ z '' H)) ∧ C.trace ⊆ χf z '' closure half ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, C.run t ∈ pt '' (ψ z '' H))
    (hd : ∀ (S : Set X) (B : Set Curve), MeasurableSet S → MeasurableSet B →
      Q {ω | let z := ζ (κ ω, h ω)
          let Y := graphPath q w (h ω)
          z ∈ M ∩ S ∧ (Y.after (Y.through {χf z (pt 0)})).through {χf z pole} ∈ B} =
        ∫⁻ ω in {ω | ζ (κ ω, h ω) ∈ M ∩ S}, inChart (χf (ζ (κ ω, h ω))) (chordal q (v (ζ (κ ω, h ω)))) B ∂Q),
    ∀ᵐ ω ∂Q, let z := ζ (κ ω, h ω)
      let Y := graphPath q w (h ω)
      z ∈ M → (Y.after (Y.through {χf z (pt 0)})).through {χf z pole} = (dec (v z, Γ (z, h ω))).map (χf z)

/-- A conditional Gaussian law stays after restriction to an event of the conditioning. -/
theorem greenGiven_restrict {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (hG : G ≤ mΩ) {h M : Ω → HField} (hh : Measurable h) {A : Ω → Set ℂ}
    (H1 : GreenGiven P G h M A) {S : Set Ω} (hS : MeasurableSet[G] S) : GreenGiven (P.restrict S) G h M A := by
  obtain ⟨hM, hk, hc⟩ := H1
  refine ⟨hM.restrict, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨C, hC, hCe⟩ := hk B hB
    exact ⟨C, hC, ae_restrict_of_ae hCe⟩
  · have hi : Integrable (fun ω => cis (h ω φ)) P := by
      have hm : Measurable (fun ω => cis (h ω φ)) := by
        have h2 : Measurable (fun ω => h ω φ) := (Lib.N25_2.measurable_eval φ).comp hh
        unfold cis
        fun_prop
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => le_of_eq ?_)
      unfold cis
      exact Complex.norm_exp_ofReal_mul_I _
    exact (condExp_restrict_ae_eq_restrict hG hS hi).trans (ae_restrict_of_ae (hc φ))

/-- The chordal law is the law of the decoded flow line. -/
theorem chordal_eq_decoded {q : ℝ} (hq : 0 < q) {v : Word} (hv : v.ordered) {d : HField → Curve}
    (hd : FieldGraph q v d) : chordal q v = (v.field q).map d := by
  rw [← Lib.N15_6.paired_fst hq hv, ← Lib.N4_1.paired_snd' hq hv,
    Measure.map_map hd.1 measurable_snd]
  exact Measure.map_congr (hd.2.mono fun x hx => hx.symm)

section
variable (p : PairParameters) (j : Bool)

/-- The success law from one field `h` of the moving path: `CxModel` with the law clause. -/
def CxModelB (σ : Measure OuterTrial) : Prop :=
  ∃ (Ω X K : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace X) (_ : MeasurableSpace K)
    (P0 : Measure Ω) (_ : IsProbabilityMeasure P0) (κ : Ω → K) (h : Ω → HField) (ζ : K × HField → X) (ρ : X → K)
    (g : X → ℂ → ℝ) (A : X → Set ℂ) (ψ : X → ℂ → ℂ) (α : X → ℂ → ℝ) (v : X → Word) (χf : X → SphereMap)
    (Γ : X × HField → HField) (D : X → Chamber) (φ : X → ℂ → ℂ) (U : X → Set ℂ) (W : X → AnnularCut × Curve)
    (Pr : X → Curve) (T : X × HField → Curve) (cr : X × Curve → Curve) (Λ : Set (X × Curve)) (M : Set X)
    (dec : Word × HField → Curve),
    -- the field of the moving path and the local set
    (Measurable κ ∧ Measurable h ∧ Measurable ζ ∧ Measurable ρ ∧ (∀ ω, ρ (ζ (κ ω, h ω)) = κ ω) ∧
      P0.map (fun ω => (κ ω, h ω)) = (P0.map κ).prod ((movingWord p j).field p.q) ∧
      GreenGiven P0 (MeasurableSpace.comap (fun ω => ζ (κ ω, h ω)) inferInstance) h
        (fun ω => regular hWin (g (ζ (κ ω, h ω)))) (fun ω => A (ζ (κ ω, h ω)))) ∧
    -- measurable data
    (Measurable v ∧ Measurable Γ ∧ (Measurable fun x : X × Sph => χf x.1 x.2) ∧ Measurable W ∧ Measurable Pr ∧
      Measurable T ∧ MeasurableSet Λ ∧ MeasurableSet M ∧ Measurable dec ∧
      ∀ u : Word, u.ordered → FieldGraph p.q u (fun f => dec (u, f))) ∧
    -- the chart of the chamber
    ((∀ᵐ z ∂P0.map (fun ω => ζ (κ ω, h ω)), z ∈ M → (v z).ready ∧
        (∀ k : HField, Γ (z, k) = coordField hWin (ψ z) (α z) (chi p.q) k) ∧
        (∀ k : HField, T (z, k) = ((dec (v z, k)).map (D z).chart).through (W z).1.oneEdge) ∧
        AEMeasurable (fun c : Curve => c.map (D z).chart) (chordal p.q (v z)) ∧
        AEMeasurable (fun c : Curve => c.through (W z).1.oneEdge)
          ((chordal p.q (v z)).map (fun c => c.map (D z).chart))) ∧
      ∀ᵐ ω ∂P0, let z := ζ (κ ω, h ω)
        z ∈ M → ChamberChart p.q (A z) (g z) (ψ z) (α z) (v z) ∧ ContinuousOn (χf z) (closure half) ∧
          ∀ u ∈ H, χf z (pt u) = pt (ψ z u)) ∧
    -- the chamber is a terminal chamber of the data and the held crossing
    (∀ᵐ ω ∂P0, let z := ζ (κ ω, h ω)
      let w := W z
      z ∈ M → D z ∈ w.1.disks w.2 (!j) ∧ (closure (D z).U ∩ w.1.oneEdge).Nonempty ∧
        w.1.terminalWord p (!j) w.2 (D z) (v z) ∧ ChamberIn w.1 (D z) (φ z) (U z) (ψ z)) ∧
    -- the flow line in the chamber, and the crossing read from it
    (∀ᵐ ω ∂P0, let z := ζ (κ ω, h ω)
      let Y := graphPath p.q (movingWord p j) (h ω)
      let R := Y.after (Y.through {χf z (pt 0)})
      let C := R.through {χf z pole}
      let G := (dec (v z, Γ (z, h ω))).map (χf z)
      z ∈ M → χf z (pt 0) ∈ Y.trace ∧ χf z pole ∈ R.trace ∧
        Disjoint (Y.through {χf z (pt 0)}).trace (pt '' (ψ z '' H)) ∧ C.trace ⊆ χf z '' closure half ∧
        (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, C.run t ∈ pt '' (ψ z '' H)) ∧
        cr (z, G) = T (z, Γ (z, h ω))) ∧
    -- the law of the part of the flow line in the chamber, given the datum (added: it fixes the turn of the chart)
    (∀ (S : Set X) (B : Set Curve), MeasurableSet S → MeasurableSet B →
      P0 {ω | let z := ζ (κ ω, h ω)
          let Y := graphPath p.q (movingWord p j) (h ω)
          z ∈ M ∩ S ∧ (Y.after (Y.through {χf z (pt 0)})).through {χf z pole} ∈ B} =
        ∫⁻ ω in {ω | ζ (κ ω, h ω) ∈ M ∩ S}, inChart (χf (ζ (κ ω, h ω))) (chordal p.q (v (ζ (κ ω, h ω)))) B ∂P0) ∧
    -- landing
    (∀ᵐ z ∂P0.map (fun ω => ζ (κ ω, h ω)), z ∈ M → {c | (z, c) ∈ Λ} =ᵐ[(inChart (D z).chart
      (chordal p.q (v z))).map (fun B => B.through (W z).1.oneEdge)] cxLands j (W z)) ∧
    -- the law
    (P0.restrict {ω | ζ (κ ω, h ω) ∈ M}).map (fun ω => W (ζ (κ ω, h ω))) ≪ σ.map (cxW j) ∧
    ∀ (E : Set ((AnnularCut × Curve) × Curve)) (B : Set Curve), MeasurableSet E → MeasurableSet B →
      σ {x | (cxW j x, cxPref p j x) ∈ E ∧ cxRest p j x ∈ B} =
        P0 {ω | let z := ζ (κ ω, h ω)
          let Y := graphPath p.q (movingWord p j) (h ω)
          let C := cr (z, (Y.after (Y.through {χf z (pt 0)})).through {χf z pole})
          z ∈ M ∧ (W z, Pr z) ∈ E ∧ C ∈ B ∧ (z, C) ∈ Λ}

/-- The model, the closed chamber statement and the terminal law give the same path. -/
theorem same_of_model (hpath : ChamberPathB) (hp : p.good) (hc : TargetChange) (σ : Measure OuterTrial) [IsFiniteMeasure σ]
    (hH : CxHeldOK p j σ) (hT : CxTermOK p j σ) (hmod : CxModelB p j σ) : CxSamePath p j σ := by
  obtain ⟨Ω, X, K, mΩ, mX, mK, P0, hP0, κ, h, ζ, ρ, g, A, ψ, α, v, χf, Γ, D, φ, U, W, Pr, T, cr, Λ, M, dec,
    ⟨hκ, hh, hζ, hρm, hρ, hlaw, hG⟩, ⟨hv, hΓ, hχ, hW, hPr, hTm, hΛ, hM, hdec, hgr⟩, ⟨hz, hcc⟩, hD, hgeo, hdr, hland,
    hac, hid⟩ := hmod
  have hq : 0 < p.q := hp.1.1
  have hq4 : p.q < 4 := hp.1.2
  set Z : Ω → X := fun ω => ζ (κ ω, h ω) with hZdef
  have hZ : Measurable Z := hζ.comp (hκ.prodMk hh)
  have hS : MeasurableSet (Z ⁻¹' M) := hZ hM
  set Q := P0.restrict (Z ⁻¹' M) with hQdef
  have hQZ : Q.map Z = (P0.map Z).restrict M := (Measure.restrict_map hZ hM).symm
  have hzQ : ∀ᵐ z ∂Q.map Z, (v z).ready ∧
      (∀ k : HField, Γ (z, k) = coordField hWin (ψ z) (α z) (chi p.q) k) ∧
      (∀ k : HField, T (z, k) = ((dec (v z, k)).map (D z).chart).through (W z).1.oneEdge) ∧
      AEMeasurable (fun c : Curve => c.map (D z).chart) (chordal p.q (v z)) ∧
      AEMeasurable (fun c : Curve => c.through (W z).1.oneEdge)
        ((chordal p.q (v z)).map (fun c => c.map (D z).chart)) := by
    rw [hQZ]
    exact (ae_restrict_iff' hM).2 hz
  have hmem : ∀ᵐ ω ∂Q, Z ω ∈ M := ae_restrict_mem hS
  have hσ : ∀ᵐ w ∂σ.map (cxW j), (CutHeld p j w ∧ MeasurableSet (cxLands j w)) ∧
      TermDraw p j w (cxTerm p j w) ∧ IsProbabilityMeasure (cxTerm p j w).2 := by
    filter_upwards [hH, hT.2.2] with w h1 h2
    exact ⟨h1, h2.1, h2.2.1⟩
  have hσQ : ∀ᵐ ω ∂Q, (CutHeld p j (W (Z ω)) ∧ MeasurableSet (cxLands j (W (Z ω)))) ∧
      TermDraw p j (W (Z ω)) (cxTerm p j (W (Z ω))) ∧ IsProbabilityMeasure (cxTerm p j (W (Z ω))).2 :=
    ae_of_ae_map (hW.comp hZ).aemeasurable (hac.ae_le hσ)
  -- the terminal chamber of the model draws `cxTerm`
  have hterm : ∀ᵐ ω ∂Q, let w := W (Z ω)
      (cxTerm p j w).1 = (D (Z ω)).enter ∧ (cxTerm p j w).2 =
        (inChart (D (Z ω)).chart (chordal p.q (v (Z ω)))).map (fun B => B.through w.1.oneEdge) := by
    filter_upwards [hσQ, ae_restrict_of_ae hD, hmem] with ω h1 h2 h3
    obtain ⟨⟨hcut, -⟩, ⟨D', hD', hne', ht1, v', hv', ht2⟩, -⟩ := h1
    obtain ⟨hDd, hne, htw, -⟩ := h2 h3
    obtain ⟨hmark, -, -, ⟨B, hB, hBA⟩, -⟩ := hcut
    have hA : ∃ A' : Curve, (W (Z ω)).1.ordered
        (if (!j) then ((W (Z ω)).2, A') else (A', (W (Z ω)).2)) := by
      have hord : (W (Z ω)).1.ordered B := hB.1
      cases j
      · have e : pr B false = B.1 := rfl
        refine ⟨B.2, ?_⟩
        simpa [← hBA, e] using hord
      · have e : pr B true = B.2 := rfl
        refine ⟨B.1, ?_⟩
        simpa [← hBA, e] using hord
    obtain ⟨hU, he⟩ := N78_Mto.last_same hmark hA.choose_spec hDd hD' hne hne'
    refine ⟨ht1.trans he.symm, ht2.trans ?_⟩
    exact (hc p hp (W (Z ω)).1 hmark (W (Z ω)).2 (!j) hA (D (Z ω)) hDd D' hD' hU he hne _ _ htw hv').symm
  -- the law of the curve
  have hTlaw : ∀ᵐ ω ∂Q, ((v (Z ω)).field p.q).map (fun G => T (Z ω, G)) = (cxTerm p j (W (Z ω))).2 := by
    filter_upwards [hterm, hσQ, ae_of_ae_map hZ.aemeasurable hzQ] with ω h1 h2 h3
    have hord : (v (Z ω)).ordered := h3.1.1
    set f : Curve → Curve := fun c => c.map (D (Z ω)).chart with hf
    set t : Curve → Curve := fun B => B.through (W (Z ω)).1.oneEdge with ht
    set d : HField → Curve := fun k => dec (v (Z ω), k) with hd
    have hdg : FieldGraph p.q (v (Z ω)) d := hgr _ hord
    have e2 : (chordal p.q (v (Z ω))) = ((v (Z ω)).field p.q).map d := chordal_eq_decoded hq hord hdg
    have hf' : AEMeasurable f (((v (Z ω)).field p.q).map d) := e2 ▸ h3.2.2.2.1
    have hfd : AEMeasurable (f ∘ d) ((v (Z ω)).field p.q) := hf'.comp_measurable hdg.1
    have ht' : AEMeasurable t (((v (Z ω)).field p.q).map (f ∘ d)) := by
      rw [← AEMeasurable.map_map_of_aemeasurable hf' hdg.1.aemeasurable, ← e2]
      exact h3.2.2.2.2
    have e1 := h1.2
    unfold inChart at e1
    rw [e1, e2, AEMeasurable.map_map_of_aemeasurable hf' hdg.1.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable ht' hfd]
    exact congrArg (fun F => Measure.map F ((v (Z ω)).field p.q)) (funext fun k => h3.2.2.1 k)
  have hΛe : ∀ᵐ ω ∂Q, {c | (Z ω, c) ∈ Λ} =ᵐ[(cxTerm p j (W (Z ω))).2] cxLands j (W (Z ω)) := by
    have h0 : ∀ᵐ ω ∂Q, Z ω ∈ M → {c | (Z ω, c) ∈ Λ} =ᵐ[(inChart (D (Z ω)).chart
        (chordal p.q (v (Z ω)))).map (fun B => B.through (W (Z ω)).1.oneEdge)] cxLands j (W (Z ω)) :=
      ae_restrict_of_ae (ae_of_ae_map hZ.aemeasurable hland)
    filter_upwards [h0, hmem, hterm] with ω h1 h2 h3
    rw [h3.2]
    exact h1 h2
  -- the measurable kernel of the landing part
  set ρs := σ.map (cxW j) with hρs
  set F : AnnularCut × Curve → Measure Curve := fun w => (cxTerm p j w).2 with hF
  set F' : AnnularCut × Curve → Measure Curve := fun w =>
    if IsProbabilityMeasure (F w) then F w else Measure.dirac (Curve.ofRaw (ContinuousMap.const _ pole)) with hF'
  have hF'p : ∀ w, IsProbabilityMeasure (F' w) := fun w => by
    simp only [hF']
    split
    · assumption
    · infer_instance
  have hFF' : F =ᵐ[ρs] F' := hσ.mono fun w hw => by simp only [hF']; rw [if_pos hw.2.2]
  have hF'm : AEMeasurable F' ρs := hT.2.1.congr hFF'
  have hr := IGBlueprint.E3.lands_measurable j F' hF'p ρs hF'm (hσ.mono fun w hw => hw.1.1.1)
  set k := hr.mk _ with hk
  have hkm : Measurable k := hr.measurable_mk
  let Fl : Kernel (AnnularCut × Curve) Curve :=
    ⟨fun w => if k w univ ≤ 1 then k w else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hkm) measurable_const)
        hkm measurable_const⟩
  have hFl : IsFiniteKernel Fl := ⟨⟨1, ENNReal.one_lt_top, fun w => by
    show (if k w univ ≤ 1 then k w else 0) univ ≤ 1
    split
    · assumption
    · simp⟩⟩
  have hFle : ∀ᵐ w ∂ρs, Fl w = (F w).restrict (cxLands j w) := by
    filter_upwards [hr.ae_eq_mk, hFF', hσ] with w h1 h2 h3
    have e : k w = (F w).restrict (cxLands j w) := by
      rw [hk, ← h1, ← h2]
      rfl
    have : IsProbabilityMeasure (F w) := h3.2.2
    have hle : k w univ ≤ 1 := by
      rw [e, Measure.restrict_apply_univ]
      exact prob_le_one
    show (if k w univ ≤ 1 then k w else 0) = _
    rw [if_pos hle, e]
  -- the same path
  have hpt := hpath Ω X K P0 p.q hq hq4 (movingWord p j) (N78_Mst.moving_ready p hp j) κ h hκ hh hlaw ζ hζ ρ hρm hρ g A hG ψ α v
    χf Γ hΓ hv hχ dec hdec hgr M hM (hz.mono fun z h1 h2 => (h1 h2).2.1)
    (by
      filter_upwards [hcc, ae_of_ae_map hZ.aemeasurable hz] with ω h1 h2
      intro z h3
      exact ⟨(h1 h3).1, (h2 h3).1, (h1 h3).2⟩)
    (by
      filter_upwards [hgeo] with ω h1
      intro z Y R C h2
      exact ⟨(h1 h2).1, (h1 h2).2.1, (h1 h2).2.2.1, (h1 h2).2.2.2.1, (h1 h2).2.2.2.2.1⟩) hdr
  have hGr : GreenGiven Q (MeasurableSpace.comap Z inferInstance) h (fun ω => regular hWin (g (Z ω)))
      (fun ω => A (Z ω)) :=
    greenGiven_restrict hZ.comap_le hh hG ⟨M, hM, rfl⟩
  have hK : AEMeasurable (fun z => (v z).field p.q) (Q.map Z) := by
    have hm : Measurable fun z => (Lib.N27_1.pairedKernel p.q (v z)).map Prod.snd :=
      (Measure.measurable_map _ measurable_snd).comp ((Lib.N27_1.pairedKernel p.q).measurable.comp hv)
    refine hm.aemeasurable.congr (hzQ.mono fun z h1 => ?_)
    show (Lib.N27_1.pairedKernel p.q (v z)).map Prod.snd = (v z).field p.q
    rw [Lib.N27_1.pairedKernel_spec hq h1.1.1, Lib.N4_1.paired_snd' hq h1.1.1]
  refine ⟨Ω, X, mΩ, mX, Q, inferInstance, Z, h, g, A, ψ, α, v, Γ, T, Λ, W, Pr, Fl, D, dec, φ, U,
    ⟨hZ, hh.aemeasurable, hGr⟩, ⟨hΓ, hK, ?_, hzQ.mono fun z h1 => h1.2.1⟩,
    ⟨hTm, hΛ, hW, hPr, hFl, ?_, hac.ae_le hFle⟩, ⟨hdec, hgr, ?_, hzQ.mono fun z h1 => h1.2.2.1⟩, ?_⟩
  · filter_upwards [ae_restrict_of_ae hcc, hmem] with ω h1 h2
    exact (h1 h2).1
  · filter_upwards [hTlaw, hΛe] with ω h1 h2
    exact ⟨h1, h2⟩
  · filter_upwards [ae_restrict_of_ae hD, hmem, hterm] with ω h1 h2 h3
    obtain ⟨hDd, hne, htw, hch⟩ := h1 h2
    exact ⟨hDd, hne, h3.1, htw, h3.2, hch⟩
  · intro E B hE hB
    rw [hid E B hE hB, hQdef, Measure.restrict_apply' hS]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hpt, hgeo] with ω h1 h2
    constructor
    · rintro ⟨h3, h4, h5, h6⟩
      rw [h1 h3, (h2 h3).2.2.2.2.2] at h5 h6
      exact ⟨⟨h4, h5, h6⟩, h3⟩
    · rintro ⟨⟨h4, h5, h6⟩, h3⟩
      refine ⟨h3, h4, ?_⟩
      rw [h1 h3, (h2 h3).2.2.2.2.2]
      exact ⟨h5, h6⟩

end

/-- **Open.** The text of `cx_model`, with `CxModelB`. -/
def CxModelStep : Prop := LinesValuedOnce → ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ J : Measure DirectedPair, J = P → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
      CxHeldOK p j (onSuccess (S.R δ u D)) → CxTermOK p j (onSuccess (S.R δ u D)) → CxSplitOK p j (onSuccess (S.R δ u D)) →
    CxModelB p j (onSuccess (S.R δ u D))

/-- **The text of `cx_same`** from the two open statements. -/
theorem cxSame_of (hmodel : CxModelStep) (hpath : ChamberPathB) : CxSame :=
  fun L p P hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS =>
    same_of_model p j hpath hp hc _ hH hT (hmodel L p P hp hP u hu δ hm hf ht J hJ e S D htr j hH hT hS)

end IGBlueprint.E3
