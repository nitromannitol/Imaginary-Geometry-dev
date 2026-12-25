import MoT.FullB
import MoT.SADD
import MoT.Sk03Join

/-!
# Items 1.2 to 1.5: the pieces are all components; every embedding

Two additions to the items. (1) The pieces which are listed are all components of the complement of the curves, each listed once: `item1_2`,
`item1_3`, `item1_5`. (2) The wedge or the cone may be given in any embedding, on any probability space, with independent curves; the map which gives
back the glued surface is one Borel map, chosen before the space: `item1_2_every`, `item1_3_every`, `item1_4_every`, `item1_5_every`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

/-- **Item 1.2.** Cut the wedge of weight `W₁ + W₂` along an independent `SLE_k(W₁-2; W₂-2)`. The two sides are independent wedges of the weights `W₁`,
`W₂`. The sides exist as lists of pieces, and in each bead every component of the complement of the curve is a piece of exactly one side, listed once. -/
theorem item1_2 (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    HasLawOn (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) ((wedge γ W₁).prod (wedge γ W₂)) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, (∃ d : Side → CutData, ∀ s, (d s).Of γ half (walls (sideOf s)) r) ∧
      ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) r) →
        ∀ i l h c, r i = some (l, h, c) → ∀ U, IsComp (half \ (c 0).trace) U →
          ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  refine ⟨MoT.Anc.item1_2_of γ W₁ W₂ hγ h₁ h₂, ?_⟩
  have hv : ∀ i, 0 < (![W₁, W₂] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> assumption
  have h := (MoT.Sk15.join_15_text_fan γ hγ 1 ![W₁, W₂] hv).2.1
  rw [MoT.GEN.fanLaw_one hγ h₁ h₂, show ∑ i, (![W₁, W₂] : Fin 2 → ℝ) i = W₁ + W₂ by simp] at h
  filter_upwards [(show ∀ᵐ r ∂cutWedge γ W₁ W₂, _ from h), MoT.Sk15.join_15_text_pieces γ W₁ W₂ hγ h₁ h₂] with r hr hp
  obtain ⟨d, hd⟩ := hr.1
  exact ⟨⟨fun s => d (sideOf s), fun s => hd _⟩, hp⟩

/-- **Item 1.2 for every embedding.** `X` is any random list of fields whose chain of surfaces is a wedge of weight `W₁ + W₂`, in whatever charts, and
the curves `c` are independent of it. Then the two sides are independent wedges, and they contain all components. -/
theorem item1_2_every (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)))
    (hc : HasLawOn P (fun ω => (X ω, c ω))
      ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))))) :
    HasLawOn P (fun ω => (sector γ 0 (attach (X ω, c ω)), sector γ 1 (attach (X ω, c ω)))) ((wedge γ W₁).prod (wedge γ W₂)) ∧
    ∀ᵐ ω ∂P, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) (attach (X ω, c ω))) →
      ∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → ∀ U, IsComp (half \ (e 0).trace) U →
        ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  have hc' := hc
  rw [← asProb_adjLaw hγ h₁ h₂] at hc'
  obtain ⟨a, b⟩ := MoT.Sk15.join_15_text_kernel γ W₁ W₂ hγ h₁ h₂ P X c hX hc'
  have k := MoT.Anc.item1_2_of γ W₁ W₂ hγ h₁ h₂
  refine ⟨⟨measurable_snd.comp_aemeasurable a.1, ?_⟩, b.mono fun ω h d hd => (h.2 d hd).2⟩
  have e := congrArg (Measure.map Prod.snd) a.2
  have hF : AEMeasurable (fun r : RawChain (Dec hWin 1) => (beads γ r, sector γ 0 r, sector γ 1 r)) (cutWedge γ W₁ W₂) :=
    (measurable_beads γ 1).aemeasurable.prodMk k.1
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable a.1,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hF] at e
  exact e.trans k.2

/-- **Item 1.3**, weights add. The `n` curves are flow lines of one field, independent of the wedge. The `n + 1` sectors are independent wedges of the
weights `w i`. They exist as lists of pieces, and in each bead every component of the complement of all `n` curves together is a piece of exactly one
sector, listed once. -/
theorem item1_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) :
    HasLawOn (rawDecorated γ (∑ i, w i) (fanLaw γ w)) (fun r i => sector γ i r) (Measure.pi fun i => wedge γ (w i)) ∧
    ∀ᵐ r ∂rawDecorated γ (∑ i, w i) (fanLaw γ w), (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) r) →
        ∀ i l h c, r i = some (l, h, c) → ∀ U, IsComp (half \ ⋃ j, (c j).trace) U →
          ∃! q : Fin (n + 1) × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  refine ⟨MoT.Sk03.dms1_3 γ hγ n w hw, ?_⟩
  have h1 : ∀ᵐ r ∂rawDecorated γ (∑ i, w i) (fanLaw γ w), ∀ i l h c, r i = some (l, h, c) → Fan c :=
    S13S1.ae_beads (ρ := rawWedge γ (∑ i, w i)) hγ hw (ae_fan hγ w hw)
  filter_upwards [(MoT.Sk15.join_15_text_fan γ hγ n w hw).2.1, h1] with r h2 h3
  exact ⟨h2.1, fun d hd i l h c hi U hU => lists_all hd hi (h3 i l h c hi) hU⟩

/-- **Item 1.3 for every embedding** of the wedge, with independent fans in the beads. -/
theorem item1_3_every (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin n → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (∑ i, w i)))
    (hc : HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w))) :
    HasLawOn P (fun ω i => sector γ i (attach (X ω, c ω))) (Measure.pi fun i => wedge γ (w i)) := by
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) ⟨0, Finset.mem_univ _⟩
  have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hc.1
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have := (MoT.GEN.fanLaw_spec hγ w hw).2.1
  have hr : ∀ᵐ r ∂rawWedge γ (∑ i, w i), Sk13.RegChain γ r := S13V.rep_reg hγ hW (Sk15.represents_wedge hγ hW)
  have e : (P.map X).map (plainBeads γ) = (rawWedge γ (∑ i, w i)).map (plainBeads γ) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_plainBeads γ).aemeasurable hXm]; exact hX.2
  have h1 := ((MoT.S13R1.same_law hγ e hr).2 w hw).1
  have k := MoT.Sk03.dms1_3 γ hγ n w hw
  have hF : AEMeasurable (fun r : RawChain (Dec hWin n) => (beads γ r, fun i => sector γ i r)) (rawDecorated γ (∑ i, w i) (fanLaw γ w)) :=
    (measurable_beads γ n).aemeasurable.prodMk k.1
  have hat : P.map (fun ω => attach (X ω, c ω)) = Anc.decorate (P.map X) (fanLaw γ w) := by
    have := AEMeasurable.map_map_of_aemeasurable (S15O1.measurable_attach (U := hWin) (n := n)).aemeasurable hc.1
    rw [hc.2] at this
    unfold Anc.decorate; rw [asProb_eq]; exact this.symm
  have hatm : AEMeasurable (fun ω => attach (X ω, c ω)) P := S15O1.measurable_attach.comp_aemeasurable hc.1
  have h2 : HasLawOn (P.map fun ω => attach (X ω, c ω)) (fun r i => sector γ i r) (Measure.pi fun i => wedge γ (w i)) := by
    rw [hat]
    refine ⟨measurable_snd.comp_aemeasurable h1.1, ?_⟩
    have e := congrArg (Measure.map Prod.snd) h1.2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1.1] at e
    refine e.trans ?_
    exact (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hF).trans k.2
  exact ⟨h2.1.comp_aemeasurable hatm, by rw [← h2.2, AEMeasurable.map_map_of_aemeasurable h2.1 hatm]; rfl⟩

/-- **Item 1.4, "determined", for every embedding**: one Borel map gives back the wedge with its curve from the two sides, whatever the space and the
charts are. -/
theorem item1_4_every (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (DBead γ 1), Measurable f ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve),
    HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)) →
    HasLawOn P (fun ω => (X ω, c ω))
      ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))) →
    ∀ᵐ ω ∂P, f (sector γ 0 (attach (X ω, c ω)), sector γ 1 (attach (X ω, c ω))) = beads γ (attach (X ω, c ω)) := by
  obtain ⟨-, ⟨-, f, hf, hfa⟩, -⟩ := MoT.Anc.item1_4_of γ W₁ W₂ hγ h₁ h₂
  refine ⟨f, hf, fun {Ω} _ P _ X c hX hc => ?_⟩
  have hv : ∀ i, 0 < (![W₁, W₂] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> assumption
  have hW := add_pos h₁ h₂
  have hfan := MoT.GEN.fanLaw_one hγ h₁ h₂
  have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hc.1
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have := (MoT.GEN.fanLaw_spec hγ _ hv).2.1
  have hr : ∀ᵐ r ∂rawWedge γ (W₁ + W₂), Sk13.RegChain γ r := S13V.rep_reg hγ hW (Sk15.represents_wedge hγ hW)
  have hg : ∀ᵐ r ∂rawWedge γ (W₁ + W₂), S13R1.IsGood γ r := hr.mono fun _ => S13R1.good_of_reg
  have e : (P.map X).map (plainBeads γ) = (rawWedge γ (W₁ + W₂)).map (plainBeads γ) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_plainBeads γ).aemeasurable hXm]; exact hX.2
  obtain ⟨G, g1, g2, g3⟩ := S13R1.exists_good hγ _ hv
  have d1 := S13R1.ae_dom g1 g2 (hg.mono fun r h => h.labels)
  have d2 := S13R1.ae_dom g1 g2 ((S13R1.ae_good e hg).mono fun r h => h.labels)
  have hfa' : ∀ᵐ r ∂Anc.decorate (rawWedge γ (W₁ + W₂)) (fanLaw γ ![W₁, W₂]), f (sector γ 0 r, sector γ 1 r) = beads γ r := by
    rw [hfan]; exact hfa
  have h3 := ((MoT.S13R1.same_law hγ e hr).2 _ hv).2 _ (d1.and hfa')
  have hat : P.map (fun ω => attach (X ω, c ω)) = Anc.decorate (P.map X) (fanLaw γ ![W₁, W₂]) := by
    have := AEMeasurable.map_map_of_aemeasurable (S15O1.measurable_attach (U := hWin) (n := 1)).aemeasurable hc.1
    rw [hc.2, ← hfan] at this
    unfold Anc.decorate; rw [asProb_eq]; exact this.symm
  have hatm : AEMeasurable (fun ω => attach (X ω, c ω)) P := S15O1.measurable_attach.comp_aemeasurable hc.1
  rw [← hat] at d2 h3
  filter_upwards [ae_of_ae_map hatm d2, ae_of_ae_map hatm h3] with ω a ⟨r', ⟨b, hb⟩, e'⟩
  have k (i : Fin 2) : sector γ i (attach (X ω, c ω)) = sector γ i r' :=
    S13R1.sector_congr e'.symm a.1 b.1 i (fun j l h c hj => g3 c (a.2 j l h c hj) i) fun j l h c hj => g3 c (b.2 j l h c hj) i
  rw [k, k, hb, e']

/-- **Item 1.5.** All clauses of the item, and: the cut exists as a list of pieces, and the pieces are all components of the complement of the curve,
each listed once. -/
theorem item1_5 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    (HasLawOn (coneSlit γ W) (coneCut γ) (wedge γ W) ∧
    (∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
      Matched γ d .left d .right) ∧
    Recovers (coneSlit γ W) (coneCut γ) (DSphere.mk γ) ∧
    (∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
      ∀ p G, ConeCompetitor d p G →
        ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p u = atInfinity (mulChart a) ((q.2 0).run u)) ∧
          ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half) ∧
    ∀ᵐ q ∂coneSlit γ W,
      QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane q.1))
        (planeArea γ q.1) ∧
      planeArea γ q.1 (q.2 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) q.1 ∧
      ∀ h' : PlaneField, NegSobolev (1 / 8) h' →
        restrictField (win ((q.2 0).finiteTrace)ᶜ) h' =
          restrictField (win ((q.2 0).finiteTrace)ᶜ) q.1 → h' = q.1) ∧
    ∀ᵐ q ∂coneSlit γ W, (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
        ∀ U, IsComp ((q.2 0).trace)ᶜ U → ∃! m, (d.out m).isSome ∧ (d.piece m).U = U := by
  refine ⟨MoT.Anc.item1_5_of γ W hγ hW, ?_⟩
  filter_upwards [(MoT.Sk16.j16_2 γ W hγ hW).2.2, MoT.Sk16.j16_quotient γ W hγ hW] with q h1 h2
  exact ⟨h1.1, fun d hd => (h2 d hd).1⟩

/-- **Item 1.5 for every embedding.** The cone is any random field whose surface has the law of the cone, the curve is independent of it. The cut is a
wedge of weight `W`; one Borel map, chosen before the space, gives back the cone with its curve; the pieces are all components. -/
theorem item1_5_every (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∃ f : Chain (Bead γ) → DSphere γ 1, Measurable f ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve),
    HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) →
    HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0))) →
    HasLawOn P (fun ω => coneCut γ (h ω, c ω)) (wedge γ W) ∧
    (∀ᵐ ω ∂P, f (coneCut γ (h ω, c ω)) = DSphere.mk γ (h ω, c ω)) ∧
    ∀ᵐ ω ∂P, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single (h ω, c ω)) →
      ∀ U, IsComp ((c ω 0).trace)ᶜ U → ∃! m, (d.out m).isSome ∧ (d.piece m).U = U := by
  obtain ⟨a1, -, ⟨a2, f, hf, a3⟩, -⟩ := MoT.Anc.item1_5_of γ W hγ hW
  refine ⟨f, hf, fun {Ω} _ P _ h c hh hc => ?_⟩
  obtain ⟨a, b⟩ := MoT.SADD.kernel_all γ W hγ hW P h c hh hc
  have hO : ∀ᵐ q ∂coneSlit γ W, S13C0.OnceDense (q.2 0) := by
    have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
    have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
    have := isProbabilityMeasure_wpTrace hγ hW
    have : SFinite (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) := by unfold oneCurve; infer_instance
    have h1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
    have h2 : Tendsto (fun c : Fin 1 → Curve => c 0) (ae (oneCurve (wpTrace (γ ^ 2) (W - 2) 0))) (ae (wpTrace (γ ^ 2) (W - 2) 0)) := by
      have e : (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)).map (fun c => c 0) = wpTrace (γ ^ 2) (W - 2) 0 := by
        unfold oneCurve; rw [Measure.map_map (measurable_pi_apply 0) h1]; exact Measure.map_id
      have := (⟨measurable_pi_apply 0, e⟩ : MeasurePreserving (fun c : Fin 1 → Curve => c 0) (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) _)
      exact this.quasiMeasurePreserving.tendsto_ae
    exact Measure.quasiMeasurePreserving_snd.ae (h2.eventually (S08S1.ae_onceDense hk hk4 hW))
  refine ⟨⟨measurable_snd.comp_aemeasurable a.1, ?_⟩, ?_, b.mono fun ω h d hd => (h.2 d hd).2⟩
  · have e := congrArg (Measure.map Prod.snd) a.2
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable a.1,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((DSphere.measurable_mk γ 1).aemeasurable.prodMk a1.1)] at e
    exact e.trans a1.2
  · obtain ⟨κ, h0, h1, h2⟩ := MoT.S16RA.any_embedding hγ hW hh hc
    refine Eventually.mono (Sk16.transfer h1 h2 (G := {q | S13C0.OnceDense (q.2 0) ∧ f (coneCut γ q) = DSphere.mk γ q}) (hO.and a3) ?_) fun ω h => h.2
    rintro q ⟨hq, hfq⟩ a ha
    refine ⟨((MoT.S16RB.slit_chart ha).2 hq).1, ?_⟩
    show f (coneCut γ (mulDec γ a q)) = DSphere.mk γ (mulDec γ a q)
    rw [((MoT.S16RB.slit_chart ha).2 hq).2, hfq]
    exact (DSphere.mk_eq_iff γ _ _).2 ⟨a, ha, rfl⟩

end MoT.Full
