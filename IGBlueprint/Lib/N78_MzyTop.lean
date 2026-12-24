import IGBlueprint.Lib.N78_MzySec
import IGBlueprint.Lib.N78_MzyTip
import IGBlueprint.Lib.N78_Mze
import IGBlueprint.Lib.N78_MywTop
import IGBlueprint.Lib.N78_1FinOnc

/-!
# Node 78.1: `TrialBackStep`

`gt_conull`: almost every trial has `Gt` and good cuts. `trial_back`: two fields. **`trialBackStep`**: `N78_Mzr.TrialBackStep`, exact words, no hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_Muf (Whole Moves wOf)
open IGBlueprint.Lib.N78_Mze (junk)
open IGBlueprint.Lib.N78_Mzr (Fine Comes2 WitAt)

attribute [-instance] IGBlueprint.curveTopology

/-- The cuts of a trial are good (E4). -/
def Cuts (δ : Decor) (u : ℝ) (e : Exp) (y : DirectedPair) (γ : Ray × Ray) : Prop := Base e y γ →
  (∀ k : ℕ, stubHull (orderedPrefix y.1 (u - (k : ℝ))) ⊆ (obs e δ y γ).region → CutGood (obs e δ y γ) y (u - (k : ℝ))) ∧
    ∀ D : ℝ, stubHull (orderedPrefix y.1 (u - (cutLevel u D (obs e δ y γ) : ℝ))) ⊆ (obs e δ y γ).region ∧
      D < (cut (obs e δ y γ) y (u - (cutLevel u D (obs e δ y γ) : ℝ))).modulus

/-- The set of the trials. -/
def Gs (p : PairParameters) (δ : Decor) (u : ℝ) (e : Exp) (j : Bool) : Set (DirectedPair × (Ray × Ray)) := {z | Gt p δ e j z.1 z.2 ∧ Cuts δ u e z.1 z.2}

theorem gt_conull {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) {δ : Decor}
    (hδ : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (e : Exp) (j : Bool) : Conull p P e (Gs p δ u e j) := by
  intro S
  have := hP.1
  obtain ⟨κ, hκm, hκ⟩ := E3.kernel_of_source N78_TrlFin.halfRayConv hp S
  have hν : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = P ⊗ₘ κ := E3.source_law S hκ
  have h1 := ae_of_ae_map (S.hX.prodMk S.hΓ) (p := fun z : DirectedPair × (Ray × Ray) => ∀ i, (∃ l, lensProp e z.1 i l) → rayOf z.2 i ∈ RayW.Good ∧ Ends (chartSeed e z.1 i) (rayOf z.2 i))
    (by rw [hν]; exact ae_ends hp hP hκ)
  have h2 : ∀ᵐ ω ∂S.μ, ∀ i, junk.finish ∉ (pr (S.X ω) i).trace ∨ junk.finish = pt 0 ∨ junk.finish = pole := ae_of_ae_map S.hX
    (p := fun x => ∀ i, junk.finish ∉ (pr x i).trace ∨ junk.finish = pt 0 ∨ junk.finish = pole) (by rw [S.law]; exact ae_all_iff.2 fun i => N78_Mze.junk_off hp hP i)
  filter_upwards [h1, h2, N78_Myw.gx_conull hP e S, N78_Mzl.ord_conull hP e j S, ht P rfl e S,
    E3.cuts p P hp hP u hu δ hδ (E3.goodOnTrue p P hp hP δ ht) P rfl e S] with ω a1 a2 a3 a4 a5 a6
  exact ⟨⟨a3.first, a3.second, a3.lifts, a4, a2, a1, a5⟩, a6⟩

variable {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x x₁ y : DirectedPair} {γ₁ γ' : Ray × Ray} {h₁ h₂ : HField} {Cn : HField → Curve} {S S' : Stop}
  {k₀ : ℕ} {G : Set (DirectedPair × (Ray × Ray))}

theorem trace_eq (eL : seedCurve p.q (movingWord p j) (zM e j x) 0 h₁ = seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) (eC : Cn h₁ = Cn h₂)
    (eH : seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₁ = seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂) :
    threeTrace (zM e j x) (zH e j x) (threeAt p e j x Cn h₁) = threeTrace (zM e j x) (zH e j x) (threeAt p e j x Cn h₂) := by
  show (seedCurve p.q (movingWord p j) (zM e j x) 0 h₁).trace ∪ (Cn h₁).trace ∪ (seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₁).trace =
    (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂).trace ∪ (Cn h₂).trace ∪ (seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂).trace
  rw [eL, eC, eH]

/-- **Two fields.** -/
theorem trial_back (hW : Whole (pr x j)) (hM : Moves (pr x j) (pr x (!j))) (hs : SameLens e j (pr x j)) (F₁ : Fine p e j x Cn h₁) (F₂ : Fine p e j x Cn h₂)
    (eL : seedCurve p.q (movingWord p j) (zM e j x) 0 h₁ = seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) (eC : Cn h₁ = Cn h₂)
    (eH : seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₁ = seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂)
    (eR : (recAt p e j x Cn S h₁).2 = (recAt p e j x Cn S h₂).2) (hzh : pt (zH e j x) ∉ (lineAt p j h₂).trace) (b₁ : both p e j x h₁) (b₂ : both p e j x h₂)
    (sd : Sides p e j x h₂) (hS : S.good) (hS' : S'.good) (hG : G ⊆ Gs p δ u e j) (w₁ : WitAt p u δ e D j G x S k₀ h₁ x₁ γ₁)
    (hK : threeTrace (zM e j x) (zH e j x) (threeAt p e j x Cn h₁) ⊆ edgeOf (lensM e j x) (obs e δ x₁ γ₁)) (hc : Comes2 p e j x S (obs e δ x₁ γ₁) h₂)
    (H₁ : ∀ x' γ, Witness p e δ u D j G x h₁ x' γ → cutLevel u D (obs e δ x' γ) = k₀ →
      S'.alive (edgeOf (lensM e j x) (obs e δ x' γ)) (lineAt p j h₁) ∧ TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S' (lineAt p j h₁))
    (H₂ : ∀ x' γ, Witness p e δ u D j G x h₂ x' γ → cutLevel u D (obs e δ x' γ) = k₀ →
      S'.alive (edgeOf (lensM e j x) (obs e δ x' γ)) (lineAt p j h₂) ∧ TipFits (lensM e j x) (wOf e δ u D j x' γ).1.stub S' (lineAt p j h₂))
    (hy : (y, γ') ∈ G) (fy : Fits p e j x h₂ y γ') (gap : GapZero e y γ') :
    Succeeds e δ u D y γ' ∧ cutLevel u D (obs e δ y γ') = k₀ ∧ TipFits (lensM e j x) (wOf e δ u D j y γ').1.stub S (lineAt p j h₂) := by
  obtain ⟨W, hk, hT⟩ := w₁
  obtain ⟨w1, w2, w3⟩ := witness_iff.1 W
  obtain ⟨hBy, hln⟩ := second_base hW hM hs F₁ F₂ eL eC eH hzh b₁ b₂ sd w2.1 (hG w1).1 w3 hS hc (hG hy).1 fy gap
  have ho : obs e δ y γ' = obs e δ x₁ γ₁ := by unfold obs; rw [hln false, hln true]
  have hk' : cutLevel u D (obs e δ y γ') = k₀ := by rw [ho]; exact hk
  obtain ⟨c1, c2⟩ := (hG hy).2 hBy
  have hsuc : Succeeds e δ u D y γ' := ⟨hBy, (c2 D).1, c1 _ (c2 D).1, (c2 D).2⟩
  refine ⟨hsuc, hk', ?_⟩
  have g₁ := H₁ _ _ W hk
  refine tip_back hS hS' F₁.good.1 hK hc.1 ?_ hT g₁.1 g₁.2 (H₂ _ _ (witness_iff.2 ⟨hy, hsuc, fy⟩) hk').2
  have h : (S.head (lineAt p j h₁)).through (threeTrace (zM e j x) (zH e j x) (threeAt p e j x Cn h₁)) =
      (S.head (lineAt p j h₂)).through (threeTrace (zM e j x) (zH e j x) (threeAt p e j x Cn h₂)) := eR
  rw [h, trace_eq eL eC eH]

/-- **The success comes back.** Exact words, no hypotheses. -/
theorem trialBackStep : N78_Mzr.TrialBackStep := by
  intro p P hp hP u hu δ hδ hf ht e D j
  obtain ⟨G₁, n₁, k₁⟩ := N78_Mze.edgeStepJ p P hp hP u hu δ hδ hf ht e D j
  obtain ⟨G₂, n₂, k₂⟩ := N78_Myw.headStep p P hp hP u hu δ hδ hf ht e D j
  refine ⟨Gs p δ u e j ∩ (G₁ ∩ G₂), N78_Mxy.conull_inter (gt_conull hp hP hu hδ ht e j) (N78_Mxy.conull_inter n₁ n₂), ?_⟩
  filter_upwards [k₁, k₂, N78_Myu.ae_held hP j] with x q₁ q₂ q₃ hs Cn hCn S hS k₀
  have zm : zM e j x ∈ H := point_mem hs.1
  have zh : zH e j x ∈ H := point_mem hs.2.1
  obtain ⟨S', hS', r₂⟩ := q₂ hs k₀
  have r₁ := q₁ hs Cn hCn
  have a₁ := N78_Myu.limit_aem (w := movingWord p j) (θ := 0) hp.1 zm
  have a₂ := N78_Myu.limit_aem (w := movingWord p j) (θ := turn p j (e.side j)) hp.1 zh
  have b₁ := ae_of_ae_map (N78_Mzr.line_aem hp.1 zm) a₁.ae_eq_mk
  have b₂ := ae_of_ae_map (N78_Mzr.line_aem hp.1 zh) a₂.ae_eq_mk
  let f : Three × Curve → (Curve × Curve) × (Curve × Curve) := fun r => ((a₁.mk _ r.1.1, r.1.2.1), (a₂.mk _ r.1.2.2, r.2))
  have hf : Measurable f := ((a₁.measurable_mk.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
    ((a₂.measurable_mk.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
  refine ⟨fun r => MeasurableSpace.mapNatBool _ (f r), {h | Fine p e j x Cn h ∧ _ ∧ _ ∧ pt (zH e j x) ∉ (lineAt p j h).trace ∧ _ ∧ _}, (MeasurableSpace.measurable_mapNatBool _).comp hf,
    (N78_Mzr.fine_ae hp hs hCn).and (b₁.and (b₂.and ((N78_Mvs.ae_off hp.1 (N78_Mpk.moving_legal hp j) zh).and (r₁.and r₂)))), ?_⟩
  rintro h₁ ⟨d₁, d₂, d₃, -, d₅, d₆⟩ h₂ ⟨e₁, e₂, e₃, e₄, -, e₆⟩ hφ hb x₁ γ₁ hw hc hb₂ sd y γ' hy fy gap
  have hq := MeasurableSpace.injective_mapNatBool _ hφ
  have q1 : a₁.mk _ (seedLine p.q (movingWord p j) (zM e j x) 0 h₁) = a₁.mk _ (seedLine p.q (movingWord p j) (zM e j x) 0 h₂) := congrArg (fun r => r.1.1) hq
  have q3 : Cn h₁ = Cn h₂ := congrArg (fun r => r.1.2) hq
  have q4 : a₂.mk _ (seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₁) = a₂.mk _ (seedLine p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂) :=
    congrArg (fun r => r.2.1) hq
  have q5 : (recAt p e j x Cn S h₁).2 = (recAt p e j x Cn S h₂).2 := congrArg (fun r => r.2.2) hq
  have mono : ∀ {h x' γ}, Witness p e δ u D j (Gs p δ u e j ∩ (G₁ ∩ G₂)) x h x' γ → Witness p e δ u D j G₁ x h x' γ ∧ Witness p e δ u D j G₂ x h x' γ :=
    fun hw => ⟨⟨hw.1.2.1, hw.2⟩, ⟨hw.1.2.2, hw.2⟩⟩
  exact trial_back q₃.1 q₃.2 hs d₁ e₁ (d₂.trans (q1.trans e₂.symm)) q3 (d₃.trans (q4.trans e₃.symm)) q5 e₄ hb hb₂ sd hS hS' inter_subset_left hw
    ((d₅ hb.1 x₁ γ₁ (mono hw.1).1).2.1) hc (fun x' γ w => d₆ x' γ (mono w).2) (fun x' γ w => e₆ x' γ (mono w).2) hy fy gap

end IGBlueprint.Lib.N78_Mzy
