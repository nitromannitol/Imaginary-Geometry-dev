import MoT.S13S2J
import MoT.S13S2G
import MoT.S13S2I

/-!
# 13.S2, part K: the law of the cut of one side (`side_law`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13S2

open MoT.Anc MoT.Sk13 MoT.S13F
open MoT.S15O1 (measurable_attach)

variable {γ : ℝ} {s : Side} {n : ℕ} {j j' : Fin n} {q : ℕ → Curve → Pocket} {G : Curve → Curve → (ℕ → Curve) → ℕ → Curve}

theorem isSome_attach {h : RawChain HField} {c : ℕ → Fin n → Curve} (i : ℕ) : (attach (h, c) i).isSome = (h i).isSome := by simp [attach]

/-- The list with the charts of `q` is the sector. -/
theorem sector_list {r : RawChain (Dec hWin 1)} (hr : S13C0.Labelled r) (hc : ∀ i l h c, r i = some (l, h, c) → Listed s q (c 0))
    (hw : ∀ i l h c, r i = some (l, h, c) → S13C0.GoodWalls (walls (sideOf s) c)) :
    sector γ (sideOf s) r = plainBeads γ (listOut γ s q r) := by
  obtain ⟨-, e, he, heo, -⟩ := list_of (γ := γ) hr hc
  rw [(S13C0.sector_chain hr (sideOf s) hw).2 e he, heo]

/-- **The deterministic content**: the ambient chain and the two sectors, read from the inner chain. -/
theorem read_inner {r : RawChain (Dec hWin n)} {η : ℕ → ℕ → Curve} {i₀ i₁ : Fin (n + 1)} (hr : S13C0.Labelled r)
    (hL : ∀ i l h c, r i = some (l, h, c) → Listed s q (c j)) (hw : ∀ i l h c, r i = some (l, h, c) → ∀ i, S13C0.GoodWalls (walls i c))
    (hf : ∀ i l h c, r i = some (l, h, c) → ∀ p : Pocket, p.ofChord (c j) → p.side = s → p.follows (c j'))
    (hG : ∀ c u, (∀ p : Pocket, p.ofChord c → p.side = s → p.follows u) → ∀ η k, c ∈ slot s q k → G c u η k = (q k c).branch u)
    (hI : ∀ i l h c, innerList γ s q G j j' (r, η) i = some (l, h, c) → ∀ i, S13C0.GoodWalls (walls i c))
    (hS1 : ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) → ∀ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) →
      ∃ f, NestedCut γ e (inner e r j') (fun t => t.select (d i₀) (d i₁)) f) :
    withSides γ (innerList γ s q G j j' (r, η)) = (plainBeads γ (listOut γ s q (keep j r)), sector γ i₀ r, sector γ i₁ r) := by
  have hkr : S13C0.Labelled (keep j r) := by
    refine labelled_forget ?_
    rw [forget_keep]
    intro i k hi hk h
    exact hr i k (by rwa [forget_isSome] at hi) (by rwa [forget_isSome] at hk) (by rwa [lab_forget, lab_forget] at h)
  have hkL : ∀ i l h c, keep j r i = some (l, h, c) → Listed s q (c 0) := by
    intro i l h c e
    simp only [keep, RawChain.map, Option.map_eq_some_iff] at e
    obtain ⟨⟨l', h', c'⟩, e1, e2⟩ := e
    simp only [Prod.mk.injEq] at e2
    rw [← e2.2.2]; exact hL i l' h' c' e1
  obtain ⟨hlab, e, he, heo, hei, heF⟩ := list_of (γ := γ) hkr hkL
  have h1 := fun i => S13C0.sector_chain (γ := γ) hr i fun k l h c e => hw k l h c e i
  choose d hd using fun i => (h1 i).1
  obtain ⟨f, hf1⟩ := hS1 d hd e he
  rw [inner_eq (G := G) (η := η) hG hf heo hei heF] at hf1
  have hIl : S13C0.Labelled (innerList γ s q G j j' (r, η)) := labelled_forget (by rw [forget_innerList]; exact hlab)
  have h2 := fun i => S13C0.sector_chain (γ := γ) hIl i fun k l h c e => hI k l h c e i
  have h3 : sector γ 0 (innerList γ s q G j j' (r, η)) = sector γ i₀ r := by
    rw [(h2 0).2 _ (hf1.cut .left), (h1 i₀).2 _ (hd i₀), hf1.out .left]; rfl
  have h4 : sector γ 1 (innerList γ s q G j j' (r, η)) = sector γ i₁ r := by
    rw [(h2 1).2 _ (hf1.cut .right), (h1 i₁).2 _ (hd i₁), hf1.out .right]; rfl
  show (plainBeads γ (forget _), sector γ 0 _, sector γ 1 _) = _
  rw [forget_innerList, h3, h4]

/-- **The law of the cut of one side.** -/
theorem side_law {w : Fin (n + 1) → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (hs : Beyond s (pos w j) (pos w j')) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : subPos s (pos w j) (pos w j') = a) (h2 : width s (∑ i, w i) (pos w j) = a + b) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, S13C0.Labelled r) {i₀ i₁ : Fin (n + 1)}
    (hS1 : ∀ᵐ r ∂decorate ρ (fanLaw γ w), ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
      ∀ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) → ∃ f, NestedCut γ e (inner e r j') (fun t => t.select (d i₀) (d i₁)) f)
    {ρV : Measure (RawChain HField)} [IsProbabilityMeasure ρV] (hreg : ∀ᵐ r ∂ρV, RegChain γ r) {𝒜 : Type} [MeasurableSpace 𝒜]
    {A : RawChain (Dec hWin 1) → 𝒜} {α : Measure 𝒜} [IsProbabilityMeasure α]
    (hA : HasLawOn (cutAux γ (pos w j) (∑ i, w i - pos w j) ρ) (fun r => (A r, sector γ (sideOf s) r)) (α.prod (ρV.map (plainBeads γ)))) :
    HasLawOn (decorate ρ (fanLaw γ w)) (fun r => (A (keep j r), sector γ (sideOf s) (keep j r), sector γ i₀ r, sector γ i₁ r))
      (α.prod ((cutAux γ a b ρV).map (withSides γ))) := by
  have hpβ : IsProbabilityMeasure (fanLaw γ w) := (SRO4.fanLaw_spec hγ w hw).2.1
  have hpD := prob_decorate ρ (fanLaw γ w)
  have hpl := prob_adj hγ (pos_mem hw j)
  have hpν : IsProbabilityMeasure (adjLaw (γ ^ 2) (a - 2) (b - 2)) := by
    have := prob_adj hγ (T := a + b) (x := a) ⟨ha, by linarith⟩
    rwa [add_sub_cancel_left] at this
  have hpo := prob_oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))
  have hpo' := prob_oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2))
  obtain ⟨q, hq, hL1, hL⟩ := fan_listed hγ hw s j
  obtain ⟨G, hG, hGe, hGl⟩ := fan_bead hγ hw hs h1 h2 hq
  obtain ⟨hθm, hθ⟩ := theta_law (ρ := ρ) hG hGl
  set ξ : Measure (ℕ → ℕ → Curve) := Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (a - 2) (b - 2) with hξ
  set M := decorate ρ (oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2))) with hM
  set PP := Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2)) with hPP
  have hpM : IsProbabilityMeasure M := prob_decorate _ _
  have hE := measurable_listOut (s := s) hq γ
  -- the base space
  have hat : Measurable fun p : (RawChain HField × (ℕ → Fin n → Curve)) × (ℕ → ℕ → Curve) => (attach p.1, p.2) :=
    (measurable_attach.comp measurable_fst).prodMk measurable_snd
  have hN : (decorate ρ (fanLaw γ w)).prod ξ =
      ((ρ.prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)).prod ξ).map (fun p => (attach p.1, p.2)) := by
    have := Measure.map_prod_map (ρ.prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)) ξ measurable_attach measurable_id
    rw [Measure.map_id] at this
    unfold decorate
    rw [asProb_eq, this]; rfl
  -- the first ray and the inner chain
  have hKI : Measurable fun p : RawChain (Dec hWin n) × (ℕ → ℕ → Curve) => (keep j p.1, innerList γ s q G j j' p) :=
    ((measurable_keep j).comp measurable_fst).prodMk (measurable_innerList hq hG)
  have hm2 : Measurable fun p : RawChain (Dec hWin 1) × (ℕ → Fin 1 → Curve) => (p.1, attach (listOut γ s q p.1, p.2)) :=
    measurable_fst.prodMk (measurable_attach.comp ((hE.comp measurable_fst).prodMk measurable_snd))
  have hlaw : ((decorate ρ (fanLaw γ w)).prod ξ).map (fun p => (keep j p.1, innerList γ s q G j j' p)) =
      (M.prod PP).map (fun p => (p.1, attach (listOut γ s q p.1, p.2))) := by
    rw [hN, Measure.map_map hKI hat, ← hθ, Measure.map_map hm2 hθm]
    congr 1
    funext p
    obtain ⟨⟨h, c⟩, η⟩ := p
    exact Prod.ext (keep_attach h c) (innerList_attach h c η)
  have hkeep : (decorate ρ (fanLaw γ w)).map (keep j) = M := by
    have h3 := congrArg (Measure.map Prod.fst) hlaw
    rw [Measure.map_map measurable_fst hKI, Measure.map_map measurable_fst hm2] at h3
    have h4 : ((decorate ρ (fanLaw γ w)).prod ξ).map (keep j ∘ Prod.fst) = (M.prod PP).map Prod.fst := h3
    rwa [← Measure.map_map (measurable_keep j) measurable_fst, Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, measure_univ, one_smul,
      one_smul] at h4
  have hinner : ((decorate ρ (fanLaw γ w)).prod ξ).map (innerList γ s q G j j') = cutAux γ a b (M.map (listOut γ s q)) := by
    have h3 := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_snd hKI, Measure.map_map measurable_snd hm2] at h3
    rw [← cutAux_eq a b hE]
    exact h3
  change HasLawOn M _ _ at hA
  -- what almost every chain has
  have hgood : ∀ᵐ r ∂decorate ρ (fanLaw γ w), S13C0.Labelled r ∧ (∀ i l h c, r i = some (l, h, c) → Listed s q (c j)) ∧
      (∀ i l h c, r i = some (l, h, c) → ∀ i, S13C0.GoodWalls (walls i c)) ∧
      (∀ i l h c, r i = some (l, h, c) → ∀ p : Pocket, p.ofChord (c j) → p.side = s → p.follows (c j')) := by
    filter_upwards [ae_forget hρ, ae_decorate hL, ae_decorate (S13C1.walls_geometry hγ w hw), ae_decorate (fan_follows hγ hw hs)] with r h3 h4 h5 h6
    exact ⟨labelled_forget h3, h4, fun i l h c e => (h5 i l h c e).1, h6⟩
  -- the sector of the first ray is the list
  have hsec : ∀ᵐ r ∂M, sector γ (sideOf s) r = plainBeads γ (listOut γ s q r) := by
    have hx := pos_mem hw j
    have e1 : oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2)) = fanLaw γ ![pos w j, ∑ i, w i - pos w j] :=
      (SRO4.fanLaw_one hγ hx.1 (sub_pos.2 hx.2)).symm
    have h3 : ∀ᵐ c ∂oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2)), S13C0.GoodWalls (walls (sideOf s) c) := by
      rw [e1]
      exact (S13C1.walls_geometry hγ _ (pos2 hx.1 (sub_pos.2 hx.2))).mono fun c h => h.1 _
    have h4 : ∀ᵐ c ∂oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2)), Listed s q (c 0) := by
      exact AeFactor.ae_map_of_ae (measurable_pi_iff.2 fun _ => measurable_id) hL1
    filter_upwards [ae_forget (μ := oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2))) hρ, ae_decorate h3, ae_decorate h4] with r h5 h6 h7
    exact sector_list (labelled_forget h5) h7 h6
  have hA' : HasLawOn M (fun r => (A r, plainBeads γ (listOut γ s q r))) (α.prod (ρV.map (plainBeads γ))) :=
    law_congr hA (hsec.mono fun r e => by rw [e])
  have hmain := cond_law hγ ha hb hE hreg hA'
  -- transport to the fan
  have hpE : IsProbabilityMeasure (M.map (listOut γ s q)) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hpl' := measurable_plainBeads γ
  have hself : AEMeasurable (withSides γ) (((decorate ρ (fanLaw γ w)).prod ξ).map (innerList γ s q G j j')) := by
    rw [hinner]
    refine (cut_law hγ ha hb ?_ hreg).1
    rw [Measure.map_map hpl' hE]
    have : IsProbabilityMeasure (ρV.map (plainBeads γ)) := (Measure.isProbabilityMeasure_map_iff hpl'.aemeasurable).2 inferInstance
    exact (law_snd hA').2
  have hF : HasLawOn ((decorate ρ (fanLaw γ w)).prod ξ) (fun p => (A (keep j p.1), withSides γ (innerList γ s q G j j' p)))
      (α.prod ((cutAux γ a b ρV).map (withSides γ))) := by
    have hm1 : AEMeasurable (fun p : RawChain (Dec hWin n) × (ℕ → ℕ → Curve) => A (keep j p.1)) ((decorate ρ (fanLaw γ w)).prod ξ) := by
      have h3 : AEMeasurable A ((decorate ρ (fanLaw γ w)).map (keep j)) := by rw [hkeep]; exact measurable_fst.comp_aemeasurable hA.1
      exact (h3.comp_measurable (measurable_keep j)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm3 : AEMeasurable (fun p : RawChain (Dec hWin n) × (ℕ → ℕ → Curve) => (A (keep j p.1), withSides γ (innerList γ s q G j j' p)))
        ((decorate ρ (fanLaw γ w)).prod ξ) := hm1.prodMk (hself.comp_measurable (measurable_innerList hq hG))
    refine ⟨hm3, ?_⟩
    rw [← hmain.2]
    have h3 : (M.prod PP) = _ := hθ.symm
    have h4 := hm3
    rw [hN] at h4
    have h5 := hmain.1
    rw [h3] at h5 ⊢
    rw [hN, AEMeasurable.map_map_of_aemeasurable h4 hat.aemeasurable, AEMeasurable.map_map_of_aemeasurable h5 hθm.aemeasurable]
    congr 1
    funext p
    obtain ⟨⟨h, c⟩, η⟩ := p
    show (A (keep j (attach (h, c))), withSides γ (innerList γ s q G j j' (attach (h, c), η))) = _
    rw [keep_attach, innerList_attach]
    rfl
  refine law_drop (ν := ξ) (law_congr hF ?_)
  have hI : ∀ᵐ p ∂(decorate ρ (fanLaw γ w)).prod ξ, ∀ i l h c, innerList γ s q G j j' p i = some (l, h, c) → ∀ i, S13C0.GoodWalls (walls i c) := by
    refine ae_of_ae_map (measurable_innerList hq hG).aemeasurable (p := fun r : RawChain (Dec hWin 1) => ∀ i l h c, r i = some (l, h, c) →
      ∀ i, S13C0.GoodWalls (walls i c)) ?_
    rw [hinner]
    refine ae_decorate ?_
    rw [← SRO4.fanLaw_one hγ ha hb]
    exact (S13C1.walls_geometry hγ _ (pos2 ha hb)).mono fun c h => h.1
  have hsec' : ∀ᵐ r ∂decorate ρ (fanLaw γ w), sector γ (sideOf s) (keep j r) = plainBeads γ (listOut γ s q (keep j r)) :=
    ae_of_ae_map (measurable_keep j).aemeasurable (by rw [hkeep]; exact hsec)
  filter_upwards [hI, Measure.quasiMeasurePreserving_fst.ae hgood, Measure.quasiMeasurePreserving_fst.ae hS1,
    Measure.quasiMeasurePreserving_fst.ae hsec'] with p h3 h4 h5 h6
  obtain ⟨r, η⟩ := p
  rw [read_inner h4.1 h4.2.1 h4.2.2.1 h4.2.2.2 hGe h3 h5, h6]

end MoT.S13S2
