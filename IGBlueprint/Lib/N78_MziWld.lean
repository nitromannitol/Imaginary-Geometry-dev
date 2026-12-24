import IGBlueprint.Lib.N78_MziLaw
import IGBlueprint.Lib.N78_MyvWlj
import IGBlueprint.Lib.N78_MzdTxt

/-!
# Node 78.1, `cx_mass`: the step `WorldStepC K` for a general condition `K`

`DomB`: the pairs and rays where BOTH auxiliaries land on their lines with gap zero. `link_leB`: for one pair the law of the lines on this event is at most `expBoth`.
`piece_lawB`, `pieceB`: the bounds of `N78_MyvWlj` on this event. **`worldStepC_of`**: `Reads F` and `F → K` give `WorldStepC K`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzi
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (wOf)
open IGBlueprint.Lib.N78_Mof (Hel measurable_pr)
open IGBlueprint.Lib.N78_Mxf (Witness SameLens lensAtSeed pointAtSeed)
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Gpz (wanted Idx Reg)
open IGBlueprint.Lib.N78_Mxy (zM zH)
open IGBlueprint.Lib.N78_Mzd (WorldStepC)
open IGBlueprint.Lib.N78_Myv (reg_both landingMeas fibre_le_kernel)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {j : Bool} {sm sh : ℂ} {F : FCond} {K : N78_Myz.Cond}

/-- The condition `F` at the seeds of a trial gives `K`. -/
def Gives (F : FCond) (K : N78_Myz.Cond) : Prop := ∀ (p : PairParameters) (e : Exp) (j : Bool) (x : DirectedPair) (h : HField), e.side false ≠ e.side true →
  F p j (near e j (!j)) (zM e j x) (zH e j x) h → K p e j x h

/-- Both auxiliaries land on their lines, with the index of gap zero. -/
def LddB (e : Exp) (_ : Bool) (x : DirectedPair) (γ : Ray × Ray) : Prop := ∀ i, Landed e x γ i ∧ Idx (wanted e i) (rayOf γ i)

/-- `Dom` with these landings. -/
def DomB (e : Exp) (j : Bool) (sm sh : ℂ) : Set (DirectedPair × (Ray × Ray)) := {z | z.1 ∈ Dom e j sm sh ∧ LddB e j z.1 z.2}

/-- `worth` on the fields with `K`. -/
def valK (K : N78_Myz.Cond) (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray))) (φ : AnnularCut × Curve → ℝ≥0∞)
    (x : DirectedPair) (h : HField) : ℝ≥0∞ := if K p e j x h then N78_Mxf.worth p e δ u D j G φ x h else 0

theorem domB_null (hp : p.good) (hP : OrderedResampling p P) {κ : Kernel DirectedPair (Ray × Ray)} (s : E3.Setting p P e κ) (sm sh : ℂ) :
    NullMeasurableSet (DomB e j sm sh) (P ⊗ₘ κ) := by
  have := hP.1
  have := s.markov
  have h1 : NullMeasurableSet (Prod.fst ⁻¹' Dom e j sm sh : Set (DirectedPair × (Ray × Ray))) (P ⊗ₘ κ) :=
    (null_dom hp hP e j sm sh).preimage ⟨measurable_fst, by rw [show (P ⊗ₘ κ).map Prod.fst = P from Measure.fst_compProd P κ]⟩
  have h2 : ∀ i, NullMeasurableSet {z : DirectedPair × (Ray × Ray) | Landed e z.1 z.2 i ∧ Idx (wanted e i) (rayOf z.2 i)} (P ⊗ₘ κ) := fun i =>
    (landingMeas p P e κ s i).inter (measurable_rayOf i (N78_Gpz.measurableSet_idx _)).nullMeasurableSet
  have h3 : NullMeasurableSet (⋂ i, {z : DirectedPair × (Ray × Ray) | Landed e z.1 z.2 i ∧ Idx (wanted e i) (rayOf z.2 i)}) (P ⊗ₘ κ) := NullMeasurableSet.iInter h2
  exact (h1.inter h3).congr (ae_of_all _ fun z => propext (and_congr_right fun _ => mem_iInter))

/-- **The law of the lines of a trial on the two landings with gap zero.** -/
theorem link_leB (hp : p.good) {x : DirectedPair} (h0 : SeedM.Good x) (hG : SeedM.Good (sj j x)) (hs : e.side false ≠ e.side true)
    (hz : ∀ i, e.seed i ≠ 0) (hl : ∀ i, ∃ l, lensProp e x i l) (hL : Logs e j (pr x j) sm sh) (B : Set Four) :
    ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | LddB e j x γ ∧ lines4 e j sm sh x γ ∈ B} ≤ expBoth p j (near e j (!j)) sm sh B x := by
  have ho := good_lifts hG
  have hi := N78_Mlp.exp_inj ho
  obtain ⟨s₁, e1, l1, u1, v1, p1, q1⟩ := place hp h0 ho (hl (!j))
  obtain ⟨s₂, e2, l2, u2, v2, p2, q2⟩ := place hp h0 ho (hl j)
  rw [exp_logSeed (hz _)] at e1 e2
  obtain ⟨a1, a2, a3⟩ := (same_iff ho).1 hL.2.2
  have hg : ∀ {s : ℂ}, (∃ l, gapLensProp (heldLift (pr x j)) s l) → s ∈ (heldLift (pr x j)).gapRegion ((heldLift (pr x j)).translate 1) := fun {s} ⟨l, g⟩ => by
    obtain ⟨q, -, hq⟩ := g.1.2.1
    have := g.2.2.1
    rw [hq] at this; exact connectedComponentIn_subset _ _ this
  obtain rfl : s₁ = sm := hi (gap_hel ho l1).1 (hg a1) (e1.trans hL.1.symm)
  obtain rfl : s₂ = sh := hi (gap_hel ho l2).1 (hg a2) (e2.trans hL.2.1.symm)
  rw [near_not hs] at l2 u2 p2
  have pr0 : ∀ i, auxLaw p e x i = flowRayLaw p e x i := fun i => by unfold auxLaw; rw [ite_eq_left ⟨hl i, (N78_Bon.flow_both hp (hl i)).1⟩]
  have pr1 : ∀ i, IsProbabilityMeasure (auxLaw p e x i) := fun i => by rw [pr0]; exact (N78_Bon.flow_both hp (hl i)).1
  unfold expBoth
  dsimp only
  rw [ite_eq_left ⟨l1, l2⟩, u1, u2, flag_side, flag_other hs, ← q1, ← q2]
  have t1 : ∀ i, chartSeed e x i ∈ H → auxLaw p e x i = sideRayLaw p (e.side i) i (chartSeed e x i) →
      ∀ᵐ γ ∂auxLaw p e x i, (Ray.limitPath hWin (chartSeed e x i) γ).trace ⊆ closure half := fun i hu hq => by
    rw [hq]; exact (N78_Mof.ae_gd hp _ _ hu).mono fun γ h => h.1
  have t2 := (Measure.quasiMeasurePreserving_fst (μ := auxLaw p e x (!j)) (ν := auxLaw p e x j)).ae (t1 (!j) v1 q1)
  have t3 := (Measure.quasiMeasurePreserving_snd (μ := auxLaw p e x (!j)) (ν := auxLaw p e x j)).ae (t1 j v2 q2)
  have r1 : ∀ᵐ γ ∂auxLaw p e x (!j), γ ∈ Reg p.q := by rw [pr0]; exact N78_Gpz.flow_reg hp (hl (!j))
  have r2 : ∀ᵐ γ ∂auxLaw p e x j, γ ∈ Reg p.q := by rw [pr0]; exact N78_Gpz.flow_reg hp (hl j)
  have t5 := (Measure.quasiMeasurePreserving_snd (μ := auxLaw p e x (!j)) (ν := auxLaw p e x j)).ae r2
  have t4 := (Measure.quasiMeasurePreserving_fst (μ := auxLaw p e x (!j)) (ν := auxLaw p e x j)).ae r1
  have h4 := turn_rays (j := j) (fun i => auxLaw p e x i) {γ : Ray × Ray | ((∃ y, landsAt e x (!j) γ.1 y) ∧ Idx (wanted e (!j)) γ.1) ∧ ((∃ y, landsAt e x j γ.2 y) ∧ Idx (wanted e j) γ.2) ∧
    (trv s₁ (sj j x), auxPath e x (!j) γ.1, auxPath e x j γ.2, trv s₂ (sj j x)) ∈ B}
  refine (measure_mono fun γ hγ => ?_).trans (h4.le.trans (measure_mono_ae ?_))
  · obtain ⟨h5, h7⟩ := hγ
    obtain ⟨⟨y, hy, -⟩, h6⟩ := h5 (!j)
    obtain ⟨⟨y', hy', -⟩, h6'⟩ := h5 j
    refine ⟨⟨⟨y, ?_⟩, ?_⟩, ⟨⟨y', ?_⟩, ?_⟩, h7⟩
    · exact hy
    · exact h6
    · exact hy'
    · exact h6'
  filter_upwards [t2, t3, t4, t5] with γ c1 c2 c3 c4 hγ
  obtain ⟨⟨⟨y, hy⟩, h6⟩, ⟨⟨y', hy'⟩, h6'⟩, h7⟩ := hγ
  have hw : ∀ (i : Bool) (y : ℝ), (if e.side i ≠ i then 0 < y else y < 0) → (if 0 < y then (0 : ℤ) else 1) = wanted e i := fun i y h9 => by
    unfold wanted
    by_cases h : e.side i ≠ i
    · rw [ite_eq_left h] at h9
      rw [ite_eq_left h, ite_eq_left h9]
    · rw [ite_eq_right h] at h9
      rw [ite_eq_right h, ite_eq_right (not_lt.2 h9.le)]
  refine ⟨⟨y, ?_, hy.2, ?_⟩, ⟨y', ?_, hy'.2, ?_⟩, ?_⟩
  · have h8 := hy.1
    unfold near
    revert h8
    cases j <;> cases e.side false <;> cases e.side true <;> simp
  · refine (N78_Gpz.idx_seed (seed_height (hl (!j))) (N78_Gpz.reg_nice ⟨hp.1.1, hp.1.2⟩ c3) hy.2 _).2 ?_
    rw [hw _ _ hy.1]; exact h6
  · have h8 := hy'.1
    unfold near
    revert h8 hs
    cases j <;> simp only [Bool.not_false, Bool.not_true] <;> cases e.side false <;> cases e.side true <;> simp
  · refine (N78_Gpz.idx_seed (seed_height (hl j)) (N78_Gpz.reg_nice ⟨hp.1.1, hp.1.2⟩ c4) hy'.2 _).2 ?_
    rw [hw _ _ hy'.1]; exact h6'
  · unfold auxPath at h7
    rw [map_plane c1 p1, map_plane c2 p2]
    exact h7

/-- **The law of the record and the lines for one pair of logarithms**, on the landings with gap zero. -/
theorem piece_lawB (hF : Reads F) (hp : p.good) (hP : OrderedResampling p P) {κ : Kernel DirectedPair (Ray × Ray)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) (hs : e.side false ≠ e.side true) (hz : ∀ i, e.seed i ≠ 0)
    (h1 : Complex.exp sm = e.seed (!j)) (h2 : Complex.exp sh = e.seed j) :
    AEMeasurable (fun z : DirectedPair × (Ray × Ray) => val e j sm sh z.1 z.2) ((P ⊗ₘ κ).restrict (DomB e j sm sh)) ∧
      NullMeasurableSet (DomB e j sm sh) (P ⊗ₘ κ) ∧
      ∀ Φ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable Φ →
        ∫⁻ z in DomB e j sm sh, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) ≤
          ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h in FSet F p j (near e j (!j)) sm sh (pr x j), Φ (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∂(movingWord p j).field p.q ∂P := by
  have := hP.1
  have hN : NullMeasurableSet (Dom e j sm sh) P := null_dom hp hP e j sm sh
  have hS : NullMeasurableSet {x : DirectedPair | Same (pr x j) sm sh} P := null_same hP j sm sh
  have hM := domB_null (j := j) hp hP (⟨hp, hP, inferInstance, hκ⟩ : E3.Setting p P e κ) sm sh
  have mV := (piece_law (j := j) hp hP hκ hs hz h1 h2).1.mono_measure (Measure.restrict_mono (fun z (hz : z ∈ DomB e j sm sh) => hz.1) le_rfl)
  refine ⟨mV, hM, fun Φ hΦ => ?_⟩
  obtain ⟨Λ, i1, hΛ, hlaw⟩ := law_oneB hF hp hP j (near e j (!j)) sm sh
  refine le_trans ?_ (hlaw Φ hΦ)
  obtain ⟨T, -, hT, hTe⟩ := hM.exists_measurable_superset_ae_eq
  set V := mV.mk _ with hVd
  have hV : Measurable V := mV.measurable_mk
  have f1 := (ae_restrict_iff'₀ hM).1 mV.ae_eq_mk
  have f2 : ∀ᵐ x ∂P, ∀ᵐ γ ∂κ x, ((x, γ) ∈ DomB e j sm sh → val e j sm sh x γ = V (x, γ)) ∧ ((x, γ) ∈ T ↔ (x, γ) ∈ DomB e j sm sh) :=
    Measure.ae_ae_of_ae_compProd (f1.and (hTe.mono fun z hz => hz.to_iff))
  have e3 : ∫⁻ z in DomB e j sm sh, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) = ∫⁻ x, ∫⁻ γ in Prod.mk x ⁻¹' T, Φ (V (x, γ)) ∂κ x ∂P := by
    rw [lintegral_congr_ae (g := fun z => Φ (V z)) (mV.ae_eq_mk.mono fun z hz => congrArg Φ hz), ← Measure.restrict_congr_set hTe,
      ← lintegral_indicator hT, Measure.lintegral_compProd (f := T.indicator fun a => Φ (V a)) ((hΦ.comp hV).indicator hT)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator (measurable_prodMk_left hT)]
    rfl
  rw [e3, ← lintegral_indicator₀ hS]
  refine lintegral_mono_ae ?_
  filter_upwards [f2, (ae_restrict_iff'₀ hS).1 hΛ, hκ, SeedM.ae_good p P hP, ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j)] with x a1 a2 a4 a5 a6
  by_cases hx : x ∈ Dom e j sm sh
  · rw [indicator_of_mem (show x ∈ {x : DirectedPair | Same (pr x j) sm sh} from hx.1)]
    refine fibre_le_kernel (v := val e j sm sh x) (V := fun γ => V (x, γ)) (hV.comp measurable_prodMk_left) (r := rec j sm x) (fun _ => rfl)
      (A := Prod.mk x ⁻¹' DomB e j sm sh) (a1.mono fun γ h => h.1) (measurable_prodMk_left hT) (a1.mono fun γ h => propext h.2) (fun B hB => ?_) hΦ
    rw [← a2 hx.1 B hB]
    refine le_trans ?_ (link_leB hp a5 a6 hs hz hx.2 ⟨h1, h2, hx.1⟩ B)
    rw [← a4]
    exact measure_mono fun γ hγ => ⟨hγ.1.2, hγ.2⟩
  · have h3 : ∫⁻ γ in Prod.mk x ⁻¹' T, Φ (V (x, γ)) ∂κ x = 0 := by
      have h4 : (κ x) (Prod.mk x ⁻¹' T) = 0 := measure_mono_null (t := {γ | ¬ ((x, γ) ∈ T ↔ (x, γ) ∈ DomB e j sm sh)})
        (fun γ hγ h => hx (h.1 hγ).1) (a1.mono fun γ h => h.2)
      rw [Measure.restrict_eq_zero.2 h4]; simp
    rw [h3]; exact zero_le

/-- **The bound for one pair of logarithms.** -/
theorem pieceB (hF : Reads F) (hK : Gives F K) (hp : p.good) (hP : OrderedResampling p P) {S : Source p P e} {δ : Decor} {u D : ℝ} (htr : AEMeasurable (S.trial δ u D) S.μ)
    {G : Set (DirectedPair × (Ray × Ray))} (hG : ∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) {φ : AnnularCut × Curve → ℝ≥0∞} (hφ : Measurable φ)
    (hs : e.side false ≠ e.side true) (hz : ∀ i, e.seed i ≠ 0) (h1 : Complex.exp sm = e.seed (!j)) (h2 : Complex.exp sh = e.seed j) :
    ∫⁻ ω in {ω | Succeeds e δ u D (S.X ω) (S.Γ ω) ∧ Same (pr (S.X ω) j) sm sh}, φ (wOf e δ u D j (S.X ω) (S.Γ ω)) ∂S.μ ≤
      ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h, valK K p e δ u D j G φ x h ∂(movingWord p j).field p.q ∂P := by
  have := hP.1
  have := N56_3Fin.borel_curve
  obtain ⟨κ, hκm, hκ⟩ := E3.kernel_of_source N78_TrlFin.halfRayConv hp S
  have hν : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = P ⊗ₘ κ := E3.source_law S hκ
  have hXΓ : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  obtain ⟨mV, hTn0, hlaw⟩ := piece_lawB (j := j) hF hp hP hκ hs hz h1 h2
  set A : Set S.Ω := {ω | Succeeds e δ u D (S.X ω) (S.Γ ω) ∧ Same (pr (S.X ω) j) sm sh} with hA
  set T : Set (DirectedPair × (Ray × Ray)) := DomB e j sm sh with hT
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
  have hTn : NullMeasurableSet T (S.μ.map fun ω => (S.X ω, S.Γ ω)) := by rw [hν]; exact hTn0
  have hset : E3.Setting p P e κ := ⟨hp, hP, inferInstance, hκ⟩
  have hAT : A ≤ᵐ[S.μ] (fun ω => (S.X ω, S.Γ ω)) ⁻¹' T := by
    have h3 := ae_of_ae_map hXΓ (p := fun z : DirectedPair × (Ray × Ray) => ∀ i, (∃ l, lensProp e z.1 i l) → rayOf z.2 i ∈ N78_Gpz.Reg p.q)
      (by rw [hν]; exact reg_both hset)
    filter_upwards [h3] with ω h4 hω
    have hB := hω.1.1
    obtain ⟨-, c1, c2, -, c3⟩ := (base_iff e _ _).1 hB
    refine ⟨⟨hω.2, fun i => (c1 i).1⟩, fun i => ⟨c2 i, ?_⟩⟩
    exact (N78_Gpz.gapZero_iff' ⟨hp.1.1, hp.1.2⟩ c1 c2 fun i => h4 i (c1 i).1).1 c3 _
  rw [← hν] at mV
  have mv : AEMeasurable (fun ω => val e j sm sh (S.X ω) (S.Γ ω)) (S.μ.restrict A) :=
    (aem_pull hXΓ hTn mV).mono_measure (Measure.restrict_mono_ae hAT)
  have mf : AEMeasurable (fun ω => φ (wOf e δ u D j (S.X ω) (S.Γ ω))) (S.μ.restrict A) := by
    have h3 : AEMeasurable (fun ω => φ (cxW j (S.trial δ u D ω))) S.μ := (hφ.comp (measurable_cxW j)).comp_aemeasurable htr
    have e1 : (fun ω => φ (cxW j (S.trial δ u D ω))) = fun ω => φ (wOf e δ u D j (S.X ω) (S.Γ ω)) := funext fun ω =>
      congrArg φ (N78_Mxf.cxW_trial e δ u D j (S.X ω) (S.Γ ω) (S.U ω))
    rw [e1] at h3; exact h3.mono_measure Measure.restrict_le_self
  obtain ⟨Φ, hΦ, hle, hint⟩ := fibre_sup mv mf (Ω₀ := {ω | (S.X ω, S.Γ ω) ∈ G ∧ Succeeds e δ u D (S.X ω) (S.Γ ω)}) (by
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem₀ hAn] with ω a1 a2 using ⟨a1, a2.1⟩)
  rw [hint]
  calc ∫⁻ ω in A, Φ (val e j sm sh (S.X ω) (S.Γ ω)) ∂S.μ
      ≤ ∫⁻ ω in (fun ω => (S.X ω, S.Γ ω)) ⁻¹' T, Φ (val e j sm sh (S.X ω) (S.Γ ω)) ∂S.μ := lintegral_mono' (Measure.restrict_mono_ae hAT) le_rfl
    _ = ∫⁻ z in T, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) := by
        rw [N78_Muf.lintegral_pull (f := fun ω => (S.X ω, S.Γ ω)) (g := fun z => Φ (val e j sm sh z.1 z.2)) hXΓ hTn (hΦ.comp_aemeasurable mV), hν]
    _ ≤ _ := hlaw Φ hΦ
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem₀ (null_same hP j sm sh), ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x a1 a2
        obtain ⟨-, l1, l2⟩ := logs_lens a2 ⟨h1, h2, a1⟩
        obtain ⟨b1, b2, -⟩ := (same_iff (good_lifts a2)).1 a1
        refine le_trans (lintegral_mono_ae (g := fun h => valK K p e δ u D j G φ x h) ?_) (setLIntegral_le_lintegral _ _)
        filter_upwards [ae_restrict_mem₀ (fset_null hF hp j _ b1 b2)] with h hm
        have hJ : K p e j x h := by
          refine hK p e j x h hs ?_
          show F p j _ (pointAtSeed (pr x j) (e.seed (!j))) (pointAtSeed (pr x j) (e.seed j)) h
          unfold pointAtSeed; rw [l1, l2]; exact hm
        unfold valK
        rw [ite_eq_left hJ]
        refine (hle _).trans (iSup₂_le fun ω hω => ?_)
        have hW := piece_witness (p := p) (δ := δ) (u := u) (D := D) (G := G) a2 ⟨h1, h2, a1⟩ hω.1.1 hω.1.2 hω.2
        exact le_iSup_of_le (S.X ω) (le_iSup_of_le (S.Γ ω) (le_iSup_of_le hW le_rfl))

/-- **The general lemma**: `WorldStepC K` for every condition `K` which follows from a condition `F` on one field with `Reads F`. -/
theorem worldStepC_of (hF : Reads F) (hK : Gives F K) : WorldStepC K := by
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
    _ ≤ ∑' k : ι, ∫⁻ x in B k, ∫⁻ h, valK K p e δ u D j G φ x h ∂(movingWord p j).field p.q ∂P :=
        ENNReal.tsum_le_tsum fun k => pieceB hF hK hp hP htr hG hφ hs hz k.1.2 k.2.2
    _ = ∫⁻ x in ⋃ k, B k, ∫⁻ h, valK K p e δ u D j G φ x h ∂(movingWord p j).field p.q ∂P := (lintegral_iUnion₀ hB hd _).symm
    _ ≤ ∫⁻ x in ⋃ k, B k, (if SameLens e j (pr x j) then ∫⁻ h, valK K p e δ u D j G φ x h ∂(movingWord p j).field p.q else 0) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem₀ (NullMeasurableSet.iUnion hB), ae_restrict_of_ae hGd] with x a1 a2
        obtain ⟨k, hk⟩ := mem_iUnion.1 a1
        rw [ite_eq_left (logs_lens a2 ⟨k.1.2, k.2.2, hk⟩).1]
    _ ≤ _ := setLIntegral_le_lintegral _ _

end IGBlueprint.Lib.N78_Mzi
