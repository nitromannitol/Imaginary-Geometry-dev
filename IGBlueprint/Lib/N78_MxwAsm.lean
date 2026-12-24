import IGBlueprint.Lib.N78_Mxf
import IGBlueprint.Lib.N78_MxwTxt

/-!
# Node 78.1: `cx_mass` from the four steps, with the corrected texts `ChordStepB`, `ReadStepB`

The proofs are those of `N78_Mxf`, with one more clause (`Opens`) handed through.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxw
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- **One pair.** The inverse mass on the witnesses has integral at most 1. -/
theorem inner_le (hS : StopStep) (hC : ChordStepB) {p : PairParameters} (hp : p.good) {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool}
    {G G' : Set (DirectedPair × (Ray × Ray))} (hG : G' ⊆ G)
    (hT : ∀ y ∈ G', Succeeds e δ u D y.1 y.2 → TermDraw p j (wOf e δ u D j y.1 y.2) (cxTerm p j (wOf e δ u D j y.1 y.2)))
    {φ : AnnularCut × Curve → ℝ≥0∞} (hφ : ∀ w, φ w ≤ ((cxTerm p j w).2 (cxLands j w))⁻¹) {x : DirectedPair} (hx : SameLens e j (pr x j))
    (hR : let zm := pointAtSeed (pr x j) (e.seed (!j))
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
                      (cxTerm p j (wOf e δ u D j x' γ)).2 (cxLands j (wOf e δ u D j x' γ))) :
    ∫⁻ h, worth p e δ u D j G' φ x h ∂(movingWord p j).field p.q ≤ 1 := by
  set zm := pointAtSeed (pr x j) (e.seed (!j)) with hzm
  set zh := pointAtSeed (pr x j) (e.seed j) with hzh
  set ν := (movingWord p j).field p.q with hν
  have hpν : IsProbabilityMeasure ν := N7_1F.isProb_word _ _
  obtain ⟨Cn, hCn, hst⟩ := hS p hp j (e.side j) zm zh (point_mem hx.1) (point_mem hx.2.1)
  obtain ⟨κ, E, St, hκ, hE, hgood, hread⟩ := hR Cn hCn
  choose g hg using fun k => hst (St k) (hgood k)
  obtain ⟨Ln, hLn, hae⟩ := hread g hg
  choose hnull Λ hΛ hgiven hlaw using fun k => hC p hp j (e.side j) zm zh (point_mem hx.1) (point_mem hx.2.1) Cn hCn (St k) (hgood k) (g k) (hg k) E hE
  have hK : AEMeasurable (three p j (e.side j) zm zh Cn) ν := by
    obtain ⟨-, L', hL', he, -⟩ := (hg 0).1
    exact measurable_fst.comp_aemeasurable (⟨L', hL', he.symm⟩ : AEMeasurable (record p j (e.side j) zm zh Cn (St 0)) ν)
  refine (mass_le ν (three p j (e.side j) zm zh Cn) hK κ hκ
    (fun k => {h | (St k).alive (E (three p j (e.side j) zm zh Cn h)) (graphPath p.q (movingWord p j) h)}) hnull
    (fun k h => (record p j (e.side j) zm zh Cn (St k) h).2)
    (fun k h => ((St k).rest (graphPath p.q (movingWord p j) h)).through (E (three p j (e.side j) zm zh Cn h))) Λ hgiven Ln hLn _ ?_).trans
    prob_le_one
  filter_upwards [hae, ae_all_iff.2 hlaw] with h h1 h2
  by_cases hw : ∃ x' γ, Witness p e δ u D j G' x h x' γ
  · right
    have key : ∀ x' γ, Witness p e δ u D j G' x h x' γ → _ := fun x' γ hW =>
      h1 x' γ ⟨hG hW.1, hW.2⟩ (hT (x', γ) hW.1 hW.2.1)
    obtain ⟨x₀, γ₀, hW₀⟩ := hw
    obtain ⟨a1, -, -, a4, -⟩ := key x₀ γ₀ hW₀
    refine ⟨a1, a4, iSup_le fun x' => iSup_le fun γ => iSup_le fun hW => ?_⟩
    obtain ⟨b1, b2, b3, -, F, v, b5, b5o, b6⟩ := key x' γ hW
    refine (hφ _).trans (ENNReal.inv_le_inv.2 ?_)
    refine le_trans (le_of_eq ?_) b6
    exact congrArg (fun M : Measure Curve => M _) (h2 (κ (three p j (e.side j) zm zh Cn h)) b1 b2 b3 F v b5 b5o)
  · left
    refine le_antisymm (iSup_le fun x' => iSup_le fun γ => iSup_le fun hW => ?_) zero_le
    exact absurd ⟨x', γ, hW⟩ hw

end IGBlueprint.Lib.N78_Mxw

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxw
open IGBlueprint.Lib.N78_Muf (wOf)
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

/-- **`cx_mass` from the four steps**, with the corrected `ChordStepB`, `ReadStepB`. -/
theorem cx_mass_ofB (hW : WorldStep) (hSt : StopStep) (hCh : ChordStepB) (hRd : ReadStepB)
    (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let ρs := (onSuccess (S.R δ u D)).map (cxW j)
    ∫⁻ w, ((cxTerm p j w).2 (cxLands j w))⁻¹ ∂ρs ≠ ⊤ := by
  intro ρs
  subst hJ
  have hprob := hP.1
  obtain ⟨φ, hφm, hφ, he⟩ := exists_measurable_le_lintegral_eq ρs fun w => ((cxTerm p j w).2 (cxLands j w))⁻¹
  obtain ⟨G, hG, hread⟩ := hRd p J hp hP u hu δ hm hf ht e D j
  set G' : Set (DirectedPair × (Ray × Ray)) := G ∩ {y | Succeeds e δ u D y.1 y.2 →
    TermDraw p j (wOf e δ u D j y.1 y.2) (cxTerm p j (wOf e δ u D j y.1 y.2))} with hG'
  have hG'c : ∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G' := by
    filter_upwards [hG S, conull_of htr j (hT.2.2.mono fun w hw => hw.1)] with ω a1 a2
    exact ⟨a1, a2⟩
  have h1 := hW p J hp hP u hu δ hm hf ht e S D htr j G' hG'c φ hφm
  have h2 : ∫⁻ w, ((cxTerm p j w).2 (cxLands j w))⁻¹ ∂ρs ≤ 1 := by
    rw [he]
    refine h1.trans ((lintegral_mono_ae (g := fun _ => 1) ?_).trans (by simp))
    filter_upwards [hread] with x hx
    by_cases hs : SameLens e j (pr x j)
    · rw [ite_eq_left hs]
      exact inner_le hSt hCh hp inter_subset_left (fun y hy => hy.2) hφ hs (hx hs)
    · rw [ite_eq_right hs]
      exact zero_le
  exact (h2.trans_lt ENNReal.one_lt_top).ne

end IGBlueprint.E3
