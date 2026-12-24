import DL78.CxModel
import DL78.CxPath
import DL78.CxTargetW
import DL78.CxTerminalSame
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_3
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N37_3Opening

/-! Part (b) of `cx_cond`: `cx_same`, proved from the one-field model (`cx_model`, open), the closed `chamber_path`
(open), `terminal_same` (open), the change of target and `cx_held`, `cx_term` (hypotheses). By w1. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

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

variable (p : PairParameters) (j : Bool)

theorem movingWord_ready (hp : p.good) : (movingWord p j).ready := by
  have key : ∀ p' : PairParameters, p'.q ∈ Ioo 0 4 → p'.d ∈ Ioo 0 p'.r → p'.word.ready := by
    intro p' hq hd
    have hl : 0 < lam p'.q := Lib.N4_3.lam_pos hq.1
    refine N37_3.adjacent_ready ?_ ?_
    · have : 0 < (p'.r - p'.d) / lam p'.q := div_pos (by linarith [hd.2]) hl
      unfold PairParameters.left
      linarith
    · have : 0 < p'.d / lam p'.q := div_pos hd.1 hl
      unfold PairParameters.right
      linarith
  unfold movingWord
  split
  · exact key p.swap hp.1 ⟨sub_pos.2 hp.2.2, sub_lt_self _ hp.2.1⟩
  · exact key p hp.1 hp.2

/-- The model, the closed chamber statement and the terminal law give the same path. -/
theorem same_of_model (hp : p.good) (hc : TargetChange) (σ : Measure OuterTrial) [IsFiniteMeasure σ]
    (hH : CxHeldOK p j σ) (hT : CxTermOK p j σ) (hmod : CxModel p j σ) : CxSamePath p j σ := by
  obtain ⟨Ω, X, K, mΩ, mX, mK, P0, hP0, κ, h, ζ, ρ, g, A, ψ, α, v, χf, Γ, D, φ, U, W, Pr, T, cr, Λ, M, dec,
    ⟨hκ, hh, hζ, hρm, hρ, hlaw, hG⟩, ⟨hv, hΓ, hχ, hW, hPr, hTm, hΛ, hM, hdec, hgr⟩, ⟨hz, hcc⟩, hD, hgeo, hland,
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
    obtain ⟨hU, he⟩ := terminal_same (W (Z ω)).1 hmark (W (Z ω)).2 (!j) hA (D (Z ω)) D' hDd hD' hne hne'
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
  have hpath := chamber_path P0 p.q hq hq4 (movingWord p j) (movingWord_ready p j hp) κ h hκ hh hlaw ζ hζ ρ hρm hρ g A hG ψ α v
    χf Γ hΓ hv hχ dec hdec hgr M hM (hz.mono fun z h1 h2 => (h1 h2).2.1)
    (by
      filter_upwards [hcc, ae_of_ae_map hZ.aemeasurable hz] with ω h1 h2
      intro z h3
      exact ⟨(h1 h3).1, (h2 h3).1, (h1 h3).2⟩)
    (by
      filter_upwards [hgeo] with ω h1
      intro z Y R C h2
      exact ⟨(h1 h2).1, (h1 h2).2.1, (h1 h2).2.2.1, (h1 h2).2.2.2.1, (h1 h2).2.2.2.2.1⟩)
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
    filter_upwards [hpath, hgeo] with ω h1 h2
    constructor
    · rintro ⟨h3, h4, h5, h6⟩
      rw [h1 h3, (h2 h3).2.2.2.2.2] at h5 h6
      exact ⟨⟨h4, h5, h6⟩, h3⟩
    · rintro ⟨⟨h4, h5, h6⟩, h3⟩
      refine ⟨h3, h4, ?_⟩
      rw [h1 h3, (h2 h3).2.2.2.2.2]
      exact ⟨h5, h6⟩

variable (P : Measure DirectedPair)

theorem cx_same (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    CxSamePath p j (onSuccess (S.R δ u D)) :=
  same_of_model p j hp hc _ hH hT (cx_model p P L hp hP u hu δ hm hf ht J hJ e S D htr j hH hT hS)

end IGBlueprint.E3
