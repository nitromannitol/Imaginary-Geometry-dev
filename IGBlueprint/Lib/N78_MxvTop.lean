import IGBlueprint.Lib.N78_MxvLnk
import IGBlueprint.Lib.N78_Mxf
import IGBlueprint.Lib.N78_MxkEnd
import IGBlueprint.Lib.N78_MufTri

/-!
# Node 78.1, `cx_mass`: the step `WorldStep`

`piece_law`: for one pair of logarithms of the seeds the law of the record and the lines of a trial is at most the law of the experiment with one new field.
`piece_witness`: equal values of the record and the lines give a `Witness`. `piece`: the bound for one pair of logarithms, from `fibre_sup`.
**`worldStep : WorldStep`**: the sum over the countably many pairs of logarithms.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxv
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (wOf)
open IGBlueprint.Lib.N78_Mof (Hel measurable_pr)
open IGBlueprint.Lib.N78_Mxf (Witness worth SameLens WorldStep lensAtSeed pointAtSeed)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {j : Bool} {sm sh : ℂ}

/-- The record and the lines of a trial. -/
def val (e : Exp) (j : Bool) (sm sh : ℂ) (x : DirectedPair) (γ : Ray × Ray) : (Curve × (ℕ → Curve)) × Four := (rec j sm x, lines4 e j sm sh x γ)

/-- The pairs on which the lines of a trial are those of the experiment with the logarithms `sm`, `sh`. -/
def Dom (e : Exp) (j : Bool) (sm sh : ℂ) : Set DirectedPair := {x | Same (pr x j) sm sh ∧ ∀ i, ∃ l, lensProp e x i l}

theorem null_dom (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (j : Bool) (sm sh : ℂ) : NullMeasurableSet (Dom e j sm sh) P := by
  have h1 := E3.lensMeas p P hp hP e
  have h2 : Dom e j sm sh = {x | Same (pr x j) sm sh} ∩ ({x | ∃ l, lensProp e x false l} ∩ {x | ∃ l, lensProp e x true l}) :=
    Set.ext fun x => ⟨fun h => ⟨h.1, h.2 false, h.2 true⟩, fun h => ⟨h.1, fun i => by cases i; exacts [h.2.1, h.2.2]⟩⟩
  rw [h2]
  exact (null_same hP j sm sh).inter ((h1 false).inter (h1 true))

/-- A.e. measurability on a set, pulled back. -/
theorem aem_pull {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T] {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ) {S : Set Y}
    (hS : NullMeasurableSet S (μ.map f)) {g : Y → T} (hg : AEMeasurable g ((μ.map f).restrict S)) : AEMeasurable (fun x => g (f x)) (μ.restrict (f ⁻¹' S)) := by
  refine ⟨fun x => hg.mk g (hf.mk f x), hg.measurable_mk.comp hf.measurable_mk, ?_⟩
  have h1 := ae_of_ae_map hf ((ae_restrict_iff'₀ hS).1 hg.ae_eq_mk)
  refine (ae_restrict_iff'₀ (N78_Muf.null_pull hf hS)).2 ?_
  filter_upwards [h1, hf.ae_eq_mk] with x a1 a2 hx
  rw [← a2]; exact a1 hx

theorem trv_sj_aem (hP : OrderedResampling p P) (j : Bool) (s : ℂ) {S : Set DirectedPair} (hS : ∀ x ∈ S, Same (pr x j) s s) :
    AEMeasurable (fun x => trv s (sj j x)) (P.restrict S) := by
  have := hP.1
  have h1 := trv_aem s (P.map (sj j)) (good_sj hP j)
  have hm := measurable_sj j
  have hN := null_both s s (P.map (sj j)) (good_sj hP j)
  have h2 := aem_pull hm.aemeasurable hN h1
  exact h2.mono_measure (Measure.restrict_mono hS le_rfl)

theorem measurable_cxW (j : Bool) : Measurable (cxW j) := by
  have ho : Measurable fun x : OuterTrial => (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
  refine ho.snd.fst.prodMk ?_
  cases j
  · exact ho.snd.snd.snd.fst.fst
  · exact ho.snd.snd.snd.fst.snd

/-- **The law of the record and the lines for one pair of logarithms.** -/
theorem piece_law (hp : p.good) (hP : OrderedResampling p P) {κ : Kernel DirectedPair (Ray × Ray)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) (hs : e.side false ≠ e.side true) (hz : ∀ i, e.seed i ≠ 0)
    (h1 : Complex.exp sm = e.seed (!j)) (h2 : Complex.exp sh = e.seed j) :
    AEMeasurable (fun z : DirectedPair × (Ray × Ray) => val e j sm sh z.1 z.2) ((P ⊗ₘ κ).restrict (Prod.fst ⁻¹' Dom e j sm sh)) ∧
      ∀ Φ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable Φ →
        ∫⁻ z in Prod.fst ⁻¹' Dom e j sm sh, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) ≤
          ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h, Φ (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∂(movingWord p j).field p.q ∂P := by
  have := hP.1
  set D := Dom e j sm sh with hD
  have hN : NullMeasurableSet D P := null_dom hp hP e j sm sh
  obtain ⟨D', -, hD', hae⟩ := hN.exists_measurable_superset_ae_eq
  have hr : (P ⊗ₘ κ).restrict (Prod.fst ⁻¹' D) = (P.restrict D) ⊗ₘ κ := by
    have hq : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) (P ⊗ₘ κ) P :=
      ⟨measurable_fst, by rw [show (P ⊗ₘ κ).map Prod.fst = P from Measure.fst_compProd P κ]⟩
    have e1 : (Prod.fst ⁻¹' D' : Set (DirectedPair × (Ray × Ray))) =ᵐ[P ⊗ₘ κ] Prod.fst ⁻¹' D := hq.preimage_ae_eq hae
    rw [← Measure.restrict_congr_set e1, ← Measure.restrict_congr_set hae]
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.restrict_apply (hs.prod ht), Measure.compProd_apply_prod hs ht]
    have e2 : s ×ˢ t ∩ (Prod.fst ⁻¹' D' : Set (DirectedPair × (Ray × Ray))) = (s ∩ D') ×ˢ t :=
      Set.ext fun z => ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    rw [e2, Measure.compProd_apply_prod (hs.inter hD') ht, Measure.restrict_restrict hs]
  have hfin : IsFiniteMeasure (P.restrict D) := inferInstance
  have hset : E3.Setting p P e κ := ⟨hp, hP, inferInstance, hκ⟩
  have mA := fun i => (N78_TrlFin.auxMeas p P e κ hset i).mono_measure (Measure.restrict_le_self (s := Prod.fst ⁻¹' D))
  have hq' : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) (P.restrict D ⊗ₘ κ) (P.restrict D) :=
    ⟨measurable_fst, by rw [show (P.restrict D ⊗ₘ κ).map Prod.fst = P.restrict D from Measure.fst_compProd _ κ]⟩
  have self1 : ∀ x ∈ D, Same (pr x j) sm sm := fun x hx => by obtain ⟨⟨l, a, b⟩, -⟩ := hx; exact ⟨l, a, a⟩
  have self2 : ∀ x ∈ D, Same (pr x j) sh sh := fun x hx => by obtain ⟨⟨l, a, b⟩, -⟩ := hx; exact ⟨l, b, b⟩
  have mV : AEMeasurable (fun z : DirectedPair × (Ray × Ray) => val e j sm sh z.1 z.2) (P.restrict D ⊗ₘ κ) := by
    rw [hr] at mA
    exact (((rec_aem hP j sm).mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving hq').prodMk
      (((trv_sj_aem hP j sm self1).comp_quasiMeasurePreserving hq').prodMk ((mA (!j)).prodMk ((mA j).prodMk
        ((trv_sj_aem hP j sh self2).comp_quasiMeasurePreserving hq'))))
  rw [hr]
  refine ⟨mV, fun Φ hΦ => ?_⟩
  obtain ⟨Λ, i1, hΛ, hlaw⟩ := law_one hp hP j (near e j (!j)) sm sh
  have hsub : D ⊆ {x | Same (pr x j) sm sh} := fun x hx => hx.1
  have hΛ' := ae_mono (Measure.restrict_mono hsub le_rfl) hΛ
  have hf := aem_fibre mV
  have e3 : ∫⁻ z, Φ (val e j sm sh z.1 z.2) ∂(P.restrict D ⊗ₘ κ) = ∫⁻ x in D, ∫⁻ γ, Φ (val e j sm sh x γ) ∂κ x ∂P := by
    have mg := mV.measurable_mk
    have h3 := Measure.ae_ae_of_ae_compProd mV.ae_eq_mk
    rw [lintegral_congr_ae (g := fun z => Φ (mV.mk _ z)) (mV.ae_eq_mk.mono fun z hz => congrArg Φ hz), Measure.lintegral_compProd (f := fun z => Φ (mV.mk _ z)) (hΦ.comp mg)]
    exact lintegral_congr_ae (h3.mono fun x hx => lintegral_congr_ae (hx.mono fun γ hγ => (congrArg Φ hγ).symm))
  rw [e3]
  refine le_trans (le_of_eq ?_) ((lintegral_mono_set hsub).trans (hlaw Φ hΦ))
  refine lintegral_congr_ae ?_
  filter_upwards [hf, hΛ', ae_restrict_mem₀ hN, ae_restrict_of_ae hκ, ae_restrict_of_ae (SeedM.ae_good p P hP),
    ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x a1 a2 a3 a4 a5 a6
  have m2 : AEMeasurable (lines4 e j sm sh x) (κ x) := measurable_snd.comp_aemeasurable a1
  have e4 : (κ x).map (lines4 e j sm sh x) = Λ x := Measure.ext fun B hB => by
    rw [Measure.map_apply_of_aemeasurable m2 hB, ← a2 B hB, a4]
    exact link hp a5 a6 hs hz a3.2 ⟨h1, h2, a3.1⟩ B
  rw [← e4, lintegral_map' (f := fun t => Φ (rec j sm x, t)) (hΦ.comp measurable_prodMk_left).aemeasurable m2]
  rfl

/-- **Equal values of the record and the lines give a witness.** -/
theorem piece_witness {δ : Decor} {u D : ℝ} {G : Set (DirectedPair × (Ray × Ray))} {x x' : DirectedPair} {γ : Ray × Ray} {h : HField}
    (hG : SeedM.Good (sj j x)) (hL : Logs e j (pr x j) sm sh) (h1 : (x', γ) ∈ G) (h2 : Succeeds e δ u D x' γ)
    (hv : val e j sm sh x' γ = (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h)) : Witness p e δ u D j G x h x' γ := by
  have ho := good_lifts hG
  obtain ⟨-, l1, l2⟩ := logs_lens hG hL
  obtain ⟨v1, v2⟩ := Prod.ext_iff.1 hv
  obtain ⟨q1, q2⟩ := Prod.ext_iff.1 v1
  obtain ⟨t1, v3⟩ := Prod.ext_iff.1 v2
  obtain ⟨t2, v4⟩ := Prod.ext_iff.1 v3
  obtain ⟨t3, -⟩ := Prod.ext_iff.1 v4
  have q1 : pr x' j = pr x j := q1
  have q2 : out sm (pr x' j, pr x' (!j)) = out sm (pr x j, pr x (!j)) := q2
  have t1 : trv sm (pr x' j, pr x' (!j)) = graphPath p.q (movingWord p j) h := t1
  rw [q1] at q2 t1
  have t3 : aux e x' γ j = _ := t3
  have t2 : aux e x' γ (!j) = _ := t2
  refine ⟨h1, h2, q1, ?_, ?_, ?_, ?_⟩
  · intro l hl hsc hd
    have hd' : l.dom ≠ (gapLens (heldLift (pr x j)) sm).dom := by
      rwa [show lensAtSeed (pr x j) (e.seed (!j)) = gapLens (heldLift (pr x j)) sm by unfold lensAtSeed; rw [l1]] at hd
    exact (out_read ho q2.symm hl hsc hd').symm
  · rw [show lensAtSeed (pr x j) (e.seed (!j)) = gapLens (heldLift (pr x j)) sm by unfold lensAtSeed; rw [l1]]
    exact t1
  · unfold lensAtSeed pointAtSeed
    rw [l1]; exact t2
  · have hsd : e.side false ≠ e.side true := h2.1.2.2.2.1
    unfold lensAtSeed pointAtSeed
    rw [l2, ← flag_other hsd]; exact t3

/-- **The bound for one pair of logarithms.** -/
theorem piece (hp : p.good) (hP : OrderedResampling p P) {S : Source p P e} {δ : Decor} {u D : ℝ} (htr : AEMeasurable (S.trial δ u D) S.μ)
    {G : Set (DirectedPair × (Ray × Ray))} (hG : ∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) {φ : AnnularCut × Curve → ℝ≥0∞} (hφ : Measurable φ)
    (hs : e.side false ≠ e.side true) (hz : ∀ i, e.seed i ≠ 0) (h1 : Complex.exp sm = e.seed (!j)) (h2 : Complex.exp sh = e.seed j) :
    ∫⁻ ω in {ω | Succeeds e δ u D (S.X ω) (S.Γ ω) ∧ Same (pr (S.X ω) j) sm sh}, φ (wOf e δ u D j (S.X ω) (S.Γ ω)) ∂S.μ ≤
      ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h, worth p e δ u D j G φ x h ∂(movingWord p j).field p.q ∂P := by
  have := hP.1
  have := N56_3Fin.borel_curve
  obtain ⟨κ, hκm, hκ⟩ := E3.kernel_of_source N78_TrlFin.halfRayConv hp S
  have hν : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = P ⊗ₘ κ := E3.source_law S hκ
  have hXΓ : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  obtain ⟨mV, hlaw⟩ := piece_law (j := j) hp hP hκ hs hz h1 h2
  set A : Set S.Ω := {ω | Succeeds e δ u D (S.X ω) (S.Γ ω) ∧ Same (pr (S.X ω) j) sm sh} with hA
  set T : Set (DirectedPair × (Ray × Ray)) := Prod.fst ⁻¹' Dom e j sm sh with hT
  have ht : MeasurableSet {x : OuterTrial | x.test = true} := (comap_measurable fun x : OuterTrial =>
    (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test)).snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  have hE : NullMeasurableSet {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} S.μ := by
    have h3 := htr.nullMeasurableSet_preimage ht
    have e1 : S.trial δ u D ⁻¹' {x : OuterTrial | x.test = true} = {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} := Set.ext fun ω => N78_Muf.test_iff _ _ _
    rwa [e1] at h3
  have hSX : NullMeasurableSet {ω | Same (pr (S.X ω) j) sm sh} S.μ := by
    have h3 := null_same hP j sm sh
    rw [← S.law] at h3
    exact N78_Muf.null_pull S.hX h3
  have hAn : NullMeasurableSet A S.μ := hE.inter hSX
  have hTn : NullMeasurableSet T (S.μ.map fun ω => (S.X ω, S.Γ ω)) := by
    have h3 := null_dom hp hP e j sm sh
    rw [hν]
    exact h3.preimage ⟨measurable_fst, by rw [show (P ⊗ₘ κ).map Prod.fst = P from Measure.fst_compProd P κ]⟩
  have hAT : A ⊆ (fun ω => (S.X ω, S.Γ ω)) ⁻¹' T := fun ω hω => ⟨hω.2, fun i => (hω.1.1.2.2.2.2.2.2.1 i).1⟩
  rw [← hν] at mV
  have mv : AEMeasurable (fun ω => val e j sm sh (S.X ω) (S.Γ ω)) (S.μ.restrict A) :=
    (aem_pull hXΓ hTn mV).mono_measure (Measure.restrict_mono hAT le_rfl)
  have mf : AEMeasurable (fun ω => φ (wOf e δ u D j (S.X ω) (S.Γ ω))) (S.μ.restrict A) := by
    have h3 : AEMeasurable (fun ω => φ (cxW j (S.trial δ u D ω))) S.μ := (hφ.comp (measurable_cxW j)).comp_aemeasurable htr
    have e1 : (fun ω => φ (cxW j (S.trial δ u D ω))) = fun ω => φ (wOf e δ u D j (S.X ω) (S.Γ ω)) := funext fun ω =>
      congrArg φ (N78_Mxf.cxW_trial e δ u D j (S.X ω) (S.Γ ω) (S.U ω))
    rw [e1] at h3; exact h3.mono_measure Measure.restrict_le_self
  obtain ⟨Φ, hΦ, hle, hint⟩ := fibre_sup mv mf (Ω₀ := {ω | (S.X ω, S.Γ ω) ∈ G ∧ Succeeds e δ u D (S.X ω) (S.Γ ω)}) (by
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem₀ hAn] with ω a1 a2 using ⟨a1, a2.1⟩)
  rw [hint]
  calc ∫⁻ ω in A, Φ (val e j sm sh (S.X ω) (S.Γ ω)) ∂S.μ
      ≤ ∫⁻ ω in (fun ω => (S.X ω, S.Γ ω)) ⁻¹' T, Φ (val e j sm sh (S.X ω) (S.Γ ω)) ∂S.μ := lintegral_mono_set hAT
    _ = ∫⁻ z in T, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) := by
        rw [N78_Muf.lintegral_pull (f := fun ω => (S.X ω, S.Γ ω)) (g := fun z => Φ (val e j sm sh z.1 z.2)) hXΓ hTn (hΦ.comp_aemeasurable mV), hν]
    _ ≤ _ := hlaw Φ hΦ
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem₀ (null_same hP j sm sh), ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x a1 a2
        refine lintegral_mono fun h => (hle _).trans (iSup₂_le fun ω hω => ?_)
        have hW := piece_witness (p := p) (δ := δ) (u := u) (D := D) (G := G) a2 ⟨h1, h2, a1⟩ hω.1.1 hω.1.2 hω.2
        exact le_iSup_of_le (S.X ω) (le_iSup_of_le (S.Γ ω) (le_iSup_of_le hW le_rfl))

/-- The logarithms of a point are countably many. -/
theorem countable_logs (z : ℂ) : Countable {s : ℂ // Complex.exp s = z} := by
  by_cases h : ∃ s₀, Complex.exp s₀ = z
  · obtain ⟨s₀, h0⟩ := h
    refine Set.Countable.mono (s₂ := range fun n : ℤ => s₀ + n * (2 * π * Complex.I)) (fun s hs => ?_) (countable_range _)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((show Complex.exp s = z from hs).trans h0.symm)
    exact ⟨n, hn.symm⟩
  · have : IsEmpty {s : ℂ // Complex.exp s = z} := ⟨fun s => h ⟨s.1, s.2⟩⟩
    infer_instance

/-- **`WorldStep`** of node 78.1. -/
theorem worldStep : WorldStep := by
  intro p P hp hP u _ δ _ _ _ e S D htr j G hG φ hφ
  have := hP.1
  have ht : MeasurableSet {x : OuterTrial | x.test = true} := (comap_measurable fun x : OuterTrial =>
    (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test)).snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  have hGd : ∀ᵐ x ∂P, SeedM.Good (sj j x) := ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j)
  have e1 : ∫⁻ w, φ w ∂(onSuccess (S.R δ u D)).map (cxW j) =
      ∫⁻ ω in {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)}, φ (wOf e δ u D j (S.X ω) (S.Γ ω)) ∂S.μ := by
    rw [lintegral_map hφ (measurable_cxW j)]
    unfold onSuccess Source.R
    have h3 := N78_Muf.lintegral_pull (f := S.trial δ u D) (g := fun x => φ (cxW j x)) htr ht.nullMeasurableSet (hφ.comp (measurable_cxW j)).aemeasurable
    rw [← h3]
    have e2 : S.trial δ u D ⁻¹' {x : OuterTrial | x.test = true} = {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} := Set.ext fun ω => N78_Muf.test_iff _ _ _
    rw [e2]
    exact lintegral_congr fun ω => congrArg φ (N78_Mxf.cxW_trial e δ u D j (S.X ω) (S.Γ ω) (S.U ω))
  rw [e1]
  by_cases hex : ∃ ω, Succeeds e δ u D (S.X ω) (S.Γ ω)
  swap
  · have e2 : {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} = ∅ := eq_empty_of_forall_notMem fun ω hω => hex ⟨ω, hω⟩
    rw [e2]; simp
  obtain ⟨ω₀, h₀⟩ := hex
  have hs : e.side false ≠ e.side true := h₀.1.2.2.2.1
  have hz : ∀ i, e.seed i ≠ 0 := seed_ne h₀.1
  have c1 := countable_logs (e.seed (!j))
  have c2 := countable_logs (e.seed j)
  let ι := {s : ℂ // Complex.exp s = e.seed (!j)} × {s : ℂ // Complex.exp s = e.seed j}
  let B : ι → Set DirectedPair := fun k => {x | Same (pr x j) k.1.1 k.2.1}
  have hB : ∀ k, NullMeasurableSet (B k) P := fun k => null_same hP j _ _
  have hd : Pairwise (AEDisjoint P on B) := fun k k' hk => by
    refine measure_mono_null (t := {x | ¬SeedM.Good (sj j x)}) (fun x hx hg => hk ?_) hGd
    obtain ⟨a, b⟩ := logs_unique hg ⟨k.1.2, k.2.2, hx.1⟩ ⟨k'.1.2, k'.2.2, hx.2⟩
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)
  calc ∫⁻ ω in {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)}, φ (wOf e δ u D j (S.X ω) (S.Γ ω)) ∂S.μ
      ≤ ∫⁻ ω in ⋃ k : ι, {ω | Succeeds e δ u D (S.X ω) (S.Γ ω) ∧ Same (pr (S.X ω) j) k.1.1 k.2.1}, φ (wOf e δ u D j (S.X ω) (S.Γ ω)) ∂S.μ := by
        refine lintegral_mono' (Measure.restrict_mono_ae ?_) le_rfl
        have h4 : ∀ᵐ ω ∂S.μ, SeedM.Good (sj j (S.X ω)) := ae_of_ae_map S.hX (by rw [S.law]; exact hGd)
        filter_upwards [h4] with ω h5 h6
        have h6 : Succeeds e δ u D (S.X ω) (S.Γ ω) := h6
        obtain ⟨sm, sh, a1, a2, a3⟩ := logs_of_base hp h6.1 h5
        exact mem_iUnion.2 ⟨(⟨sm, a1⟩, ⟨sh, a2⟩), h6, a3⟩
    _ ≤ ∑' k : ι, ∫⁻ ω in {ω | Succeeds e δ u D (S.X ω) (S.Γ ω) ∧ Same (pr (S.X ω) j) k.1.1 k.2.1}, φ (wOf e δ u D j (S.X ω) (S.Γ ω)) ∂S.μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ι, ∫⁻ x in B k, ∫⁻ h, worth p e δ u D j G φ x h ∂(movingWord p j).field p.q ∂P :=
        ENNReal.tsum_le_tsum fun k => piece hp hP htr hG hφ hs hz k.1.2 k.2.2
    _ = ∫⁻ x in ⋃ k, B k, ∫⁻ h, worth p e δ u D j G φ x h ∂(movingWord p j).field p.q ∂P := (lintegral_iUnion₀ hB hd _).symm
    _ ≤ ∫⁻ x in ⋃ k, B k, (if SameLens e j (pr x j) then ∫⁻ h, worth p e δ u D j G φ x h ∂(movingWord p j).field p.q else 0) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem₀ (NullMeasurableSet.iUnion hB), ae_restrict_of_ae hGd] with x a1 a2
        obtain ⟨k, hk⟩ := mem_iUnion.1 a1
        rw [ite_eq_left (logs_lens a2 ⟨k.1.2, k.2.2, hk⟩).1]
    _ ≤ _ := setLIntegral_le_lintegral _ _

end IGBlueprint.Lib.N78_Mxv
