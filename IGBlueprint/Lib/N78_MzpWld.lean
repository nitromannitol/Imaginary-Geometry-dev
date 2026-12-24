import IGBlueprint.Lib.N78_MzpLgw

/-!
# Node 78.1, `cx_cond`: the law of the fields is at most the law of the trials, end

`unplace`: the converse of `N78_Mxv.place_lens`: a side lens of the held path at a logarithm of the seed gives a lens of the trial. `link_geL`: for one pair the experiment is at
most the law of the lines of the trial with the rays in the two sets. **`lawGe : LawGe`**.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N36_2Fin (dl liftMap_dl H_sub)
open IGBlueprint.Lib.N78_Mof (Hel measurable_pr)
open IGBlueprint.Lib.N78_Mxl (LensAt lensProp_lifts)
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mzi (FCond FSet)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {j i : Bool} {sm sh s : ℂ} {L₁ L₂ : Bool → Set (ℂ × Ray)}
  {a b c d : Passage} {x : DirectedPair} {l : Lens}

/-- A side lens, moved up. -/
theorem up (hc : ProperLine c.pos) (hd : ProperLine d.pos) (m : ℤ) (h : sideLensProp c d s l) :
    (dl l m).incident (c.translate m) (d.translate m) ∧ (∃ u ∈ H, u.im = 1 ∧ (dl l m).liftMap u = deck m s) ∧ deck m s ∈ points (dl l m).dom := by
  obtain ⟨hi, ⟨u, hu, hu1, eu⟩, hs⟩ := h
  obtain ⟨h1, h2⟩ := N36_2Fin.incident_dl (j := m) hc (N77_2Fin.proper_deck hc m) hd (N77_2Fin.proper_deck hd m) (show (c.translate m).pos = deck m ∘ c.pos from rfl)
    (show (d.translate m).pos = deck m ∘ d.pos from rfl) hi
  exact ⟨h2, ⟨u, hu, hu1, by rw [liftMap_dl h1 (H_sub hu), eu]⟩, ⟨s, hs, rfl⟩⟩

/-- **A side lens at a logarithm of the seed gives a lens of the trial.** -/
theorem unplace (h0 : orderedLifts (liftA x) (liftB x) x) (ho : orderedLifts a b (pr x j, pr x (!j)))
    (hs : Complex.exp s = Complex.exp (e.logSeed i)) (hl : sideLensProp (sidePair a b (near e j i)).1 (sidePair a b (near e j i)).2 s l) : ∃ l, lensProp e x i l := by
  obtain ⟨m, hm⟩ := N78_FlfFin.deck_of_exp hs.symm
  have hc := N77_2Fin.core_of_ordered ho
  have hc1 : ProperLine (a.translate 1).pos := N77_2Fin.proper_deck hc.lf 1
  refine ⟨dl l m, ?_⟩
  cases j
  · refine (lensProp_lifts h0 (show orderedLifts a b x from ho)).2 ⟨m, ?_⟩
    unfold LensAt
    cases hs : e.side i
    · have e1 : near e false i = false := by unfold near; rw [hs]; rfl
      rw [e1] at hl
      obtain ⟨h1, h2, h3⟩ := up hc.lg hc1 m hl
      rw [N78_Mxl.translate_translate] at h1
      rw [hm]
      exact ⟨by rw [ite_eq_right (by simp)]; exact h1, h2, h3⟩
    · have e1 : near e false i = true := by unfold near; rw [hs]; rfl
      rw [e1] at hl
      obtain ⟨h1, h2, h3⟩ := up hc.lf hc.lg m hl
      rw [hm]
      exact ⟨by rw [ite_eq_left rfl]; exact h1, h2, h3⟩
  · have ho' : orderedLifts b (a.translate 1) x :=
      N77_2Fin.ordered_of_core ho.2.1 (N78_Mxl.lifts_translate ho.1 1) (Msc.swap_core hc)
    cases hs : e.side i
    · have e1 : near e true i = true := by unfold near; rw [hs]; rfl
      rw [e1] at hl
      obtain ⟨h1, h2, h3⟩ := up hc.lf hc.lg m hl
      refine (lensProp_lifts h0 ho').2 ⟨m - 1, ?_⟩
      unfold LensAt
      rw [hm]
      refine ⟨?_, h2, h3⟩
      rw [hs, ite_eq_right (by simp), N78_Mxl.translate_translate, sub_add_cancel]
      exact h1
    · have e1 : near e true i = false := by unfold near; rw [hs]; rfl
      rw [e1] at hl
      obtain ⟨h1, h2, h3⟩ := up hc.lg hc1 m hl
      refine (lensProp_lifts h0 ho').2 ⟨m, ?_⟩
      unfold LensAt
      rw [hm]
      exact ⟨by rw [hs, ite_eq_left rfl]; exact h1, h2, h3⟩

theorem trisL_null (hL₁ : ∀ n, MeasurableSet (L₁ n)) (hL₂ : ∀ n, MeasurableSet (L₂ n)) (hp : p.good) (hP : OrderedResampling p P)
    (κ : Kernel DirectedPair (Ray × Ray)) [IsMarkovKernel κ] (e : Exp) (j : Bool) (sm sh : ℂ) : NullMeasurableSet (TrisL e j sm sh L₁ L₂) (P ⊗ₘ κ) := by
  have := hP.1
  have hD := null_dom hp hP e j sm sh
  have hf : (P ⊗ₘ κ).map Prod.fst = P := Measure.fst_compProd P κ
  have h1 : NullMeasurableSet (Prod.fst ⁻¹' Dom e j sm sh : Set (DirectedPair × (Ray × Ray))) (P ⊗ₘ κ) := hD.preimage ⟨measurable_fst, by rw [hf]⟩
  have h2 : ∀ i, AEMeasurable (fun z : DirectedPair × (Ray × Ray) => (chartSeed e z.1 i, rayOf z.2 i)) ((P ⊗ₘ κ).restrict (Prod.fst ⁻¹' Dom e j sm sh)) := fun i => by
    have h3 : AEMeasurable (fun x => chartSeed e x i) (P.restrict (Dom e j sm sh)) := (E3.seedMeas p P hp hP e i).mono_measure (Measure.restrict_mono (fun x hx => hx.2 i) le_rfl)
    have h4 := aem_pull (μ := P ⊗ₘ κ) measurable_fst.aemeasurable (by rw [hf]; exact hD) (g := fun x => chartSeed e x i) (by rw [hf]; exact h3)
    exact h4.prodMk (measurable_rayOf i).aemeasurable
  have h3 : ∀ {i : Bool} {L : Set (ℂ × Ray)}, MeasurableSet L →
      NullMeasurableSet (Prod.fst ⁻¹' Dom e j sm sh ∩ {z : DirectedPair × (Ray × Ray) | (chartSeed e z.1 i, rayOf z.2 i) ∈ L}) (P ⊗ₘ κ) := fun {i L} hL => by
    have h4 := (h2 i).nullMeasurable hL
    rw [inter_comm]
    exact (nullMeasurableSet_restrict h1).1 h4
  exact ((h3 (i := !j) (hL₁ (near e j (!j)))).inter (h3 (i := j) (hL₂ (near e j (!j))))).congr (ae_of_all _ fun z => propext
    ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩⟩)

/-- **The experiment for one pair is at most the law of the lines of the trial.** -/
theorem link_geL (hp : p.good) (h0 : SeedM.Good x) (hG : SeedM.Good (sj j x)) (hs : e.side false ≠ e.side true)
    (hz : ∀ i, e.seed i ≠ 0) (hL : Logs e j (pr x j) sm sh) (B : Set Four) :
    expL p j (near e j (!j)) sm sh (L₁ (near e j (!j))) (L₂ (near e j (!j))) B x ≤
      ((auxLaw p e x false).prod (auxLaw p e x true)) {γ | (x, γ) ∈ TrisL e j sm sh L₁ L₂ ∧ lines4 e j sm sh x γ ∈ B} := by
  by_cases hC : (∃ l, sideLensProp (sidePair (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))) (near e j (!j))).1
      (sidePair (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))) (near e j (!j))).2 sm l) ∧
    (∃ l, sideLensProp (sidePair (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))) (!near e j (!j))).1
      (sidePair (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x (!j))) (!near e j (!j))).2 sh l)
  swap
  · unfold expL; dsimp only; rw [ite_eq_right hC]; exact zero_le
  have ho := good_lifts hG
  have hi := N78_Mlp.exp_inj ho
  have hl : ∀ i, ∃ l, lensProp e x i l := by
    obtain ⟨⟨l, m1⟩, ⟨l', m2⟩⟩ := hC
    have a1 : ∃ l, lensProp e x (!j) l := unplace h0 ho (hL.1.trans (exp_logSeed (hz _)).symm) m1
    have a2 : ∃ l, lensProp e x j l := unplace h0 ho (hL.2.1.trans (exp_logSeed (hz _)).symm) (by rw [near_not hs]; exact m2)
    intro i
    by_cases h : i = j
    · rw [h]; exact a2
    · rw [show i = !j by revert h; cases i <;> cases j <;> simp]; exact a1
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
  have pr1 : ∀ i, IsProbabilityMeasure (auxLaw p e x i) := fun i => by
    unfold auxLaw; rw [ite_eq_left ⟨hl i, (N78_Bon.flow_both hp (hl i)).1⟩]; exact (N78_Bon.flow_both hp (hl i)).1
  unfold expL
  dsimp only
  rw [ite_eq_left ⟨l1, l2⟩, u1, u2, flag_side, flag_other hs, ← q1, ← q2]
  have t1 : ∀ i, chartSeed e x i ∈ H → auxLaw p e x i = sideRayLaw p (e.side i) i (chartSeed e x i) →
      ∀ᵐ γ ∂auxLaw p e x i, (Ray.limitPath hWin (chartSeed e x i) γ).trace ⊆ closure half := fun i hu hq => by
    rw [hq]; exact (N78_Mof.ae_gd hp _ _ hu).mono fun γ h => h.1
  have t2 := (Measure.quasiMeasurePreserving_fst (μ := auxLaw p e x (!j)) (ν := auxLaw p e x j)).ae (t1 (!j) v1 q1)
  have t3 := (Measure.quasiMeasurePreserving_snd (μ := auxLaw p e x (!j)) (ν := auxLaw p e x j)).ae (t1 j v2 q2)
  have h4 := turn_rays (j := j) (fun i => auxLaw p e x i) {γ : Ray × Ray | ((chartSeed e x (!j), γ.1) ∈ L₁ (near e j (!j)) ∧ (chartSeed e x j, γ.2) ∈ L₂ (near e j (!j))) ∧
    (trv s₁ (sj j x), auxPath e x (!j) γ.1, auxPath e x j γ.2, trv s₂ (sj j x)) ∈ B}
  refine le_trans (measure_mono_ae ?_) (h4.symm.le.trans (measure_mono fun γ hγ => ⟨⟨⟨hL.2.2, hl⟩, hγ.1.1, hγ.1.2⟩, hγ.2⟩))
  filter_upwards [t2, t3] with γ c1 c2 hγ
  refine ⟨⟨hγ.1, hγ.2.1⟩, ?_⟩
  have h7 := hγ.2.2
  unfold auxPath
  rw [← map_plane c1 p1, ← map_plane c2 p2]
  exact h7

/-- One pair: a kernel below the law of the second coordinate on an event. -/
theorem fibre_ge {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T] {μ : Measure X} {Λ : Measure T} {V : X → Y × T} (hV : Measurable V) {r : Y} {A : Set X}
    (hA : MeasurableSet A) (hr : ∀ᵐ x ∂μ, x ∈ A → (V x).1 = r) (h : ∀ B, MeasurableSet B → Λ B ≤ μ {x | x ∈ A ∧ (V x).2 ∈ B}) {Φ : Y × T → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ t, Φ (r, t) ∂Λ ≤ ∫⁻ x in A, Φ (V x) ∂μ := by
  have h1 : Λ ≤ (μ.restrict A).map fun x => (V x).2 := Measure.le_iff.2 fun B hB => by
    rw [Measure.map_apply hV.snd hB, Measure.restrict_apply (hV.snd hB)]
    exact (h B hB).trans (measure_mono fun x hx => ⟨hx.2, hx.1⟩)
  refine (lintegral_mono' h1 le_rfl).trans (le_of_eq ?_)
  rw [lintegral_map (f := fun t => Φ (r, t)) (hΦ.comp measurable_prodMk_left) hV.snd]
  refine lintegral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hA).2 hr] with x hx
  rw [← hx]

/-- **The law of the fields is at most the law of the trials.** -/
theorem lawGe : LawGe := by
  intro F L₁ L₂ hL₁ hL₂ hF p P hp hP e κ _ hκ j sm sh hs hz h1 h2
  have := hP.1
  have hS : NullMeasurableSet {x : DirectedPair | Same (pr x j) sm sh} P := null_same hP j sm sh
  have hM := trisL_null hL₁ hL₂ hp hP κ e j sm sh
  have mV := (piece_law (j := j) hp hP hκ hs hz h1 h2).1.mono_measure (Measure.restrict_mono (fun z (hz : z ∈ TrisL e j sm sh L₁ L₂) => hz.1) le_rfl)
  refine ⟨hM, fun Φ hΦ => ?_⟩
  obtain ⟨Λ, i1, hΛ, hlaw⟩ := law_oneL hF hp hP j (near e j (!j)) (hL₁ _) (hL₂ _) sm sh
  refine (hlaw Φ hΦ).trans ?_
  obtain ⟨T, -, hT, hTe⟩ := hM.exists_measurable_superset_ae_eq
  set V := mV.mk _ with hVd
  have hV : Measurable V := mV.measurable_mk
  have f1 := (ae_restrict_iff'₀ hM).1 mV.ae_eq_mk
  have f2 : ∀ᵐ x ∂P, ∀ᵐ γ ∂κ x, ((x, γ) ∈ TrisL e j sm sh L₁ L₂ → val e j sm sh x γ = V (x, γ)) ∧ ((x, γ) ∈ T ↔ (x, γ) ∈ TrisL e j sm sh L₁ L₂) :=
    Measure.ae_ae_of_ae_compProd (f1.and (hTe.mono fun z hz => hz.to_iff))
  have e3 : ∫⁻ z in TrisL e j sm sh L₁ L₂, Φ (val e j sm sh z.1 z.2) ∂(P ⊗ₘ κ) = ∫⁻ x, ∫⁻ γ in Prod.mk x ⁻¹' T, Φ (V (x, γ)) ∂κ x ∂P := by
    rw [lintegral_congr_ae (g := fun z => Φ (V z)) (mV.ae_eq_mk.mono fun z hz => congrArg Φ hz), ← Measure.restrict_congr_set hTe,
      ← lintegral_indicator hT, Measure.lintegral_compProd (f := T.indicator fun a => Φ (V a)) ((hΦ.comp hV).indicator hT)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator (measurable_prodMk_left hT)]
    rfl
  rw [e3]
  refine le_trans ?_ (setLIntegral_le_lintegral {x : DirectedPair | Same (pr x j) sm sh} _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem₀ hS, ae_restrict_of_ae f2, hΛ, ae_restrict_of_ae hκ, ae_restrict_of_ae (SeedM.ae_good p P hP),
    ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x hx a1 a2 a4 a5 a6
  refine fibre_ge (hV.comp measurable_prodMk_left) (measurable_prodMk_left hT) (a1.mono fun γ h h' => ?_) (fun B hB => ?_) hΦ
  · show (V (x, γ)).1 = _
    rw [← h.1 (h.2.1 h')]; rfl
  · rw [← a2 B hB]
    refine (link_geL (L₁ := L₁) (L₂ := L₂) hp a5 a6 hs hz ⟨h1, h2, hx⟩ B).trans ?_
    rw [← a4]
    refine measure_mono_ae (a1.mono fun γ h hγ => ?_)
    refine ⟨h.2.2 hγ.1, ?_⟩
    show (V (x, γ)).2 ∈ B
    rw [← h.1 hγ.1]; exact hγ.2

end IGBlueprint.Lib.N78_Mzp
