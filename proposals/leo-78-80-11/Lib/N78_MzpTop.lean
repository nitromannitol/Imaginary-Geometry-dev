import IGBlueprint.Lib.N78_MzpPce

/-!
# Node 78.1, `cx_cond`: `WorldEqStep`

`pieceE`: the equality for one pair of logarithms of the seeds. **`worldEqStep`**: the sum over the countably many pairs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mxf (Witness SameLens)
open IGBlueprint.Lib.N78_Mzf (both cxT worthT worldB WorldEqStep)
open IGBlueprint.Lib.N78_Mzi (FSet)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {j : Bool} {sm sh : ℂ} {δ : Decor} {u D : ℝ} {Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞}

/-- The integral over the fields of one pair. -/
def worldI (p : PairParameters) (e : Exp) (δ : Decor) (u D : ℝ) (j : Bool) (G : Set (DirectedPair × (Ray × Ray)))
    (Φ : (AnnularCut × Curve) × Curve × Curve → ℝ≥0∞) (x : DirectedPair) : ℝ≥0∞ :=
  ∫⁻ h, (if both p e j x h then worthT p e δ u D j G Φ x h else 0) ∂(movingWord p j).field p.q

theorem test_meas : MeasurableSet {x : OuterTrial | x.test = true} := (comap_measurable fun x : OuterTrial =>
  (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test)).snd.snd.snd.snd.snd.snd (measurableSet_singleton true)

theorem test_pre (S : Source p P e) : S.trial δ u D ⁻¹' {x : OuterTrial | x.test = true} = {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} :=
  Set.ext fun _ => N78_Muf.test_iff _ _ _

theorem succ_null (S : Source p P e) (htr : AEMeasurable (S.trial δ u D) S.μ) : NullMeasurableSet {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} S.μ := by
  rw [← test_pre S]; exact htr.nullMeasurableSet_preimage test_meas

/-- The value of a trial of the source, as a measurable function. -/
theorem fv_aem (S : Source p P e) (htr : AEMeasurable (S.trial δ u D) S.μ) (hC : AEMeasurable (cxT p j) (onSuccess (S.R δ u D))) (hΦ : Measurable Φ) :
    AEMeasurable (fun ω => fv p e δ u D j Φ (S.X ω, S.Γ ω)) S.μ ∧
      ∫⁻ y, Φ (cxT p j y) ∂onSuccess (S.R δ u D) = ∫⁻ ω in {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)}, fv p e δ u D j Φ (S.X ω, S.Γ ω) ∂S.μ := by
  have hg : AEMeasurable (fun y => Φ (cxT p j y)) ((S.μ.map (S.trial δ u D)).restrict {x : OuterTrial | x.test = true}) := hΦ.comp_aemeasurable hC
  have hN : NullMeasurableSet {x : OuterTrial | x.test = true} (S.μ.map (S.trial δ u D)) := test_meas.nullMeasurableSet
  have h1 := aem_pull htr hN hg
  have h2 := N78_Muf.lintegral_pull htr hN hg
  rw [test_pre S] at h1 h2
  have hS := succ_null S htr
  have e1 : (fun ω => fv p e δ u D j Φ (S.X ω, S.Γ ω)) = {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)}.indicator fun ω => Φ (cxT p j (S.trial δ u D ω)) := by
    funext ω
    unfold fv
    by_cases h : Succeeds e δ u D (S.X ω) (S.Γ ω)
    · rw [ite_eq_left h, indicator_of_mem (show ω ∈ {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} from h)]
      exact congrArg Φ (cxT_noise p e δ u D j (S.X ω) (S.Γ ω) (S.U ω)).symm
    · rw [ite_eq_right h, indicator_of_notMem (show ω ∉ {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} from h)]
  refine ⟨by rw [e1]; exact (aemeasurable_indicator_iff₀ hS).2 h1, ?_⟩
  refine h2.symm.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem₀ hS] with ω hω
  have k := congrFun e1 ω
  rw [indicator_of_mem (show ω ∈ {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} from hω)] at k
  exact k.symm

/-- **The equality for one pair of logarithms.** -/
theorem pieceE (hp : p.good) (hP : OrderedResampling p P) (S : Source p P e) (htr : AEMeasurable (S.trial δ u D) S.μ)
    (hf : AEMeasurable (fun ω => fv p e δ u D j Φ (S.X ω, S.Γ ω)) S.μ) {G : Set (DirectedPair × (Ray × Ray))} (hG0 : G ⊆ G0 p e j)
    (hG : ∀ᵐ ω ∂S.μ, (S.X ω, S.Γ ω) ∈ G) (hs : e.side false ≠ e.side true) (hz : ∀ i, e.seed i ≠ 0)
    (h1 : Complex.exp sm = e.seed (!j)) (h2 : Complex.exp sh = e.seed j) :
    AEMeasurable (worldI p e δ u D j G Φ) (P.restrict {x | Same (pr x j) sm sh}) ∧
      ∫⁻ ω in {ω | Succeeds e δ u D (S.X ω) (S.Γ ω) ∧ Same (pr (S.X ω) j) sm sh}, fv p e δ u D j Φ (S.X ω, S.Γ ω) ∂S.μ =
        ∫⁻ x in {x | Same (pr x j) sm sh}, worldI p e δ u D j G Φ x ∂P := by
  have := hP.1
  have := N56_3Fin.borel_curve
  obtain ⟨κ, hκm, hκ⟩ := E3.kernel_of_source N78_TrlFin.halfRayConv hp S
  have hν : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = P ⊗ₘ κ := E3.source_law S hκ
  have hXΓ : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  obtain ⟨hTn, mV, hlaw⟩ := law_exact (j := j) hp hP hκ hs hz h1 h2
  rw [← hν] at hTn mV
  set T : Set S.Ω := (fun ω => (S.X ω, S.Γ ω)) ⁻¹' Tr e j sm sh with hT
  have hTm : NullMeasurableSet T S.μ := N78_Muf.null_pull hXΓ hTn
  have mv : AEMeasurable (fun ω => val e j sm sh (S.X ω) (S.Γ ω)) (S.μ.restrict T) := aem_pull hXΓ hTn mV
  set Ω₀ : Set S.Ω := {ω | (S.X ω, S.Γ ω) ∈ G ∧ (S.X ω, S.Γ ω) ∈ Tr e j sm sh} with hΩ
  have h0 : ∀ᵐ ω ∂S.μ.restrict T, ω ∈ Ω₀ := by
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem₀ hTm] with ω a1 a2 using ⟨a1, a2⟩
  have hinj : ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, val e j sm sh (S.X ω) (S.Γ ω) = val e j sm sh (S.X ω') (S.Γ ω') → fv p e δ u D j Φ (S.X ω, S.Γ ω) = fv p e δ u D j Φ (S.X ω', S.Γ ω') :=
    fun ω a ω' a' hv => fv_same hp hs (hG0 a'.1) a'.2 (hG0 a.1) a.2 hv
  obtain ⟨Φ', E, hΦ', hEm, hE1, hE2⟩ := fibre_exact mv (hf.mono_measure Measure.restrict_le_self) h0 hinj
  have hE3 : ∀ w ∈ E, ∃ z ∈ G ∩ Tr e j sm sh, val e j sm sh z.1 z.2 = w ∧ Φ' w = fv p e δ u D j Φ z := fun w hw => by
    obtain ⟨ω, a1, a2, a3⟩ := hE2 w hw
    exact ⟨(S.X ω, S.Γ ω), a1, a2, a3⟩
  -- the integral of a function of the value of a trial
  have pull : ∀ Ψ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable Ψ →
      ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h in FSet condF p j (near e j (!j)) sm sh (pr x j), Ψ (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∂(movingWord p j).field p.q ∂P =
        ∫⁻ ω in T, Ψ (val e j sm sh (S.X ω) (S.Γ ω)) ∂S.μ := fun Ψ hΨ => by
    rw [hlaw Ψ hΨ, ← hν]
    exact (N78_Muf.lintegral_pull (f := fun ω => (S.X ω, S.Γ ω)) (g := fun z => Ψ (val e j sm sh z.1 z.2)) hXΓ hTn (hΨ.comp_aemeasurable mV)).symm
  have hB := null_same hP j sm sh
  have hGd : ∀ᵐ x ∂P, SeedM.Good (sj j x) := ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j)
  -- almost every pair and field has its value in `E`
  have hEx : ∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, ∀ᵐ h ∂(movingWord p j).field p.q, h ∈ FSet condF p j (near e j (!j)) sm sh (pr x j) →
      (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∈ E := by
    have hI : Measurable (Eᶜ.indicator fun _ : (Curve × (ℕ → Curve)) × Four => (1 : ℝ≥0∞)) := measurable_const.indicator hEm.compl
    have b0 := pull _ hI
    have b1 : ∫⁻ ω in T, (Eᶜ.indicator fun _ => (1 : ℝ≥0∞)) (val e j sm sh (S.X ω) (S.Γ ω)) ∂S.μ = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) (hE1.mono fun ω hω => indicator_of_notMem (show _ ∉ Eᶜ from not_not_intro hω) _)]; simp
    rw [b1] at b0
    have b2 := (lintegral_eq_zero_iff' (field_aem hp hP j (near e j (!j)) sm sh hI)).1 b0
    filter_upwards [b2, ae_restrict_mem₀ hB, ae_restrict_of_ae hGd] with x c1 hx hg
    obtain ⟨g1, g2, g3⟩ := (same_iff (good_lifts hg)).1 hx
    have hTw := (field_law hp j (near e j (!j)) g1 g2 g3).1
    have hFs := fset_null back_condF hp j (near e j (!j)) g1 g2
    have d1 : AEMeasurable (fun h => (Eᶜ.indicator fun _ => (1 : ℝ≥0∞)) (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h)) ((movingWord p j).field p.q) :=
      (hI.comp measurable_prodMk_left).comp_aemeasurable hTw
    have d2 := (lintegral_eq_zero_iff' (d1.mono_measure Measure.restrict_le_self)).1 c1
    filter_upwards [(ae_restrict_iff'₀ hFs).1 d2] with h k1 k2
    by_contra hn
    have k3 := k1 k2
    rw [indicator_of_mem (show _ ∈ Eᶜ from hn)] at k3
    exact one_ne_zero k3
  -- the integral over the fields
  have hW : ∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, worldI p e δ u D j G Φ x =
      ∫⁻ h in FSet condF p j (near e j (!j)) sm sh (pr x j), Φ' (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∂(movingWord p j).field p.q := by
    filter_upwards [hEx, ae_restrict_mem₀ hB, ae_restrict_of_ae hGd] with x c1 hx hg
    obtain ⟨g1, g2, -⟩ := (same_iff (good_lifts hg)).1 hx
    unfold worldI
    rw [← lintegral_indicator₀ (fset_null back_condF hp j (near e j (!j)) g1 g2)]
    refine lintegral_congr_ae ?_
    filter_upwards [c1, ae_hok hp j (gap_facts g2).2.1 (turn p j (e.side j))] with h k1 k2
    exact worth_reads hp hs hG0 hE3 hg ⟨h1, h2, hx⟩ k2 k1
  refine ⟨(field_aem hp hP j (near e j (!j)) sm sh hΦ').congr (hW.mono fun x hx => hx.symm), ?_⟩
  rw [lintegral_congr_ae hW, pull Φ' hΦ']
  have e1 : ∫⁻ ω in T, Φ' (val e j sm sh (S.X ω) (S.Γ ω)) ∂S.μ = ∫⁻ ω in T, fv p e δ u D j Φ (S.X ω, S.Γ ω) ∂S.μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hE1, h0] with ω a1 a2
    obtain ⟨ω', b1, b2, b3⟩ := hE2 _ a1
    exact b3.trans (hinj ω' b1 ω a2 b2)
  rw [e1]
  -- a success with these logarithms is in `T`, and off the successes the value is `0`
  have hSm := succ_null S htr
  have hSX : NullMeasurableSet {ω | Same (pr (S.X ω) j) sm sh} S.μ := by
    have h3 := hB
    rw [← S.law] at h3
    exact N78_Muf.null_pull S.hX h3
  show ∫⁻ ω in {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} ∩ {ω | Same (pr (S.X ω) j) sm sh}, _ ∂S.μ = _
  rw [← lintegral_indicator₀ hTm, ← lintegral_indicator₀ (hSm.inter hSX)]
  refine lintegral_congr_ae ?_
  filter_upwards [hG] with ω a1
  by_cases hS : Succeeds e δ u D (S.X ω) (S.Γ ω)
  · by_cases hx : Same (pr (S.X ω) j) sm sh
    · rw [indicator_of_mem (show ω ∈ _ ∩ _ from ⟨hS, hx⟩), indicator_of_mem (show ω ∈ T from base_tr hp (hG0 a1).2.2 hS.1 hx)]
    · rw [indicator_of_notMem (fun h => hx h.2), indicator_of_notMem (show ω ∉ T from fun h => hx h.1.1)]
  · have h3 : fv p e δ u D j Φ (S.X ω, S.Γ ω) = 0 := ite_eq_right hS
    rw [indicator_of_notMem (fun h => hS h.1), indicator_apply, h3, ite_self]

/-- **`WorldEqStep`.** -/
theorem worldEqStep : WorldEqStep := by
  intro p P hp hP u _ δ _ _ _ e S D htr j _ _ hSp
  have := hP.1
  refine ⟨G0 p e j, g0_conull hp hP j, fun G hG0 hG Φ hΦ => ?_⟩
  have hC : AEMeasurable (cxT p j) (onSuccess (S.R δ u D)) := (measurable_cxW j).aemeasurable.prodMk (hSp.1.prodMk hSp.2.1)
  obtain ⟨hf, hint⟩ := fv_aem S htr hC hΦ
  rw [hint]
  by_cases hsz : e.side false ≠ e.side true ∧ ∀ i, e.seed i ≠ 0
  swap
  · have hno : ∀ x γ, ¬ Succeeds e δ u D x γ := fun x γ h => hsz ⟨h.1.2.2.2.1, seed_ne h.1⟩
    have e1 : worldB p e δ u D j G Φ = fun _ => 0 := by
      funext x
      unfold worldB
      have e2 : ∀ h, (if both p e j x h then worthT p e δ u D j G Φ x h else 0) = 0 := fun h => by
        split_ifs
        · exact le_antisymm (iSup_le fun x' => iSup_le fun γ => iSup_le fun hW => absurd hW.2.1 (hno x' γ)) zero_le
        · rfl
      simp only [e2, lintegral_zero, ite_self]
    rw [e1, show {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} = ∅ from eq_empty_of_forall_notMem fun ω => hno _ _]
    exact ⟨aemeasurable_const, by simp⟩
  obtain ⟨hs, hz⟩ := hsz
  have c1 := countable_logs (e.seed (!j))
  have c2 := countable_logs (e.seed j)
  let ι := {s : ℂ // Complex.exp s = e.seed (!j)} × {s : ℂ // Complex.exp s = e.seed j}
  let B : ι → Set DirectedPair := fun k => {x | Same (pr x j) k.1.1 k.2.1}
  let A : ι → Set S.Ω := fun k => {ω | Succeeds e δ u D (S.X ω) (S.Γ ω) ∧ Same (pr (S.X ω) j) k.1.1 k.2.1}
  have hGd : ∀ᵐ x ∂P, SeedM.Good (sj j x) := ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j)
  have hGω : ∀ᵐ ω ∂S.μ, SeedM.Good (sj j (S.X ω)) := ae_of_ae_map S.hX (by rw [S.law]; exact hGd)
  have hB : ∀ k, NullMeasurableSet (B k) P := fun k => null_same hP j _ _
  have hA : ∀ k, NullMeasurableSet (A k) S.μ := fun k => (succ_null S htr).inter (by
    have h3 := hB k
    rw [← S.law] at h3
    exact N78_Muf.null_pull S.hX h3)
  have uniq : ∀ {x : DirectedPair}, SeedM.Good (sj j x) → ∀ k k' : ι, x ∈ B k → x ∈ B k' → k = k' := fun hg k k' h h' => by
    obtain ⟨a, b⟩ := logs_unique hg ⟨k.1.2, k.2.2, h⟩ ⟨k'.1.2, k'.2.2, h'⟩
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)
  have hd : Pairwise (AEDisjoint P on B) := fun k k' hk =>
    measure_mono_null (t := {x | ¬SeedM.Good (sj j x)}) (fun x hx hg => hk (uniq hg k k' hx.1 hx.2)) hGd
  have hdA : Pairwise (AEDisjoint S.μ on A) := fun k k' hk =>
    measure_mono_null (t := {ω | ¬SeedM.Good (sj j (S.X ω))}) (fun ω hx hg => hk (uniq hg k k' hx.1.2 hx.2.2)) hGω
  have piece := fun k : ι => pieceE (sm := k.1.1) (sh := k.2.1) hp hP S htr hf hG0 hG hs hz k.1.2 k.2.2
  have hU : NullMeasurableSet (⋃ k, B k) P := NullMeasurableSet.iUnion hB
  have hWB : worldB p e δ u D j G Φ =ᵐ[P] (⋃ k, B k).indicator (worldI p e δ u D j G Φ) := by
    filter_upwards [hGd] with x hg
    unfold worldB
    by_cases hx : x ∈ ⋃ k, B k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      rw [indicator_of_mem hx, ite_eq_left (logs_lens hg ⟨k.1.2, k.2.2, hk⟩).1]; rfl
    · rw [indicator_of_notMem hx]
      have e2 : ∀ h, (if both p e j x h then worthT p e δ u D j G Φ x h else 0) = 0 := fun h => by
        split_ifs
        · refine le_antisymm (iSup_le fun x' => iSup_le fun γ => iSup_le fun hW => absurd ?_ hx) zero_le
          obtain ⟨sm, sh, a1, a2, a3⟩ := logs_of_base hp hW.2.1.1 (hG0 hW.1).1.1
          exact mem_iUnion.2 ⟨(⟨sm, a1⟩, ⟨sh, a2⟩), by show Same (pr x j) sm sh; rw [← hW.2.2.1]; exact a3⟩
        · rfl
      simp only [e2, lintegral_zero, ite_self]
  refine ⟨((aemeasurable_indicator_iff₀ hU).2 (aemeasurable_iUnion_iff.2 fun k => (piece k).1)).congr hWB.symm, ?_⟩
  rw [lintegral_congr_ae hWB, lintegral_indicator₀ hU, lintegral_iUnion₀ hB hd]
  have hUA : {ω | Succeeds e δ u D (S.X ω) (S.Γ ω)} =ᵐ[S.μ] ⋃ k, A k := by
    filter_upwards [hGω] with ω h5
    refine propext ⟨fun h6 => ?_, fun h6 => ?_⟩
    · have h6 : Succeeds e δ u D (S.X ω) (S.Γ ω) := h6
      obtain ⟨sm, sh, a1, a2, a3⟩ := logs_of_base hp h6.1 h5
      exact mem_iUnion.2 ⟨(⟨sm, a1⟩, ⟨sh, a2⟩), h6, a3⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h6
      exact hk.1
  rw [setLIntegral_congr hUA, lintegral_iUnion₀ hA hdA]
  exact tsum_congr fun k => (piece k).2

end IGBlueprint.Lib.N78_Mzp
