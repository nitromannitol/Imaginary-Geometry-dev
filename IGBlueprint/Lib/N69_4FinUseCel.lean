import IGBlueprint.Lib.N69_4FinUseSel
import IGBlueprint.Lib.N42_4FinKer

/-!
# Gap by gap: all gaps of the banks at once

**`typB_step`**: for almost every field, in each gap with a cell `FibB` the programs have the properties `GapB`, and the lift draws its path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (dual_flowing tipSteps tipSteps_valid Open42_2)
open IGBlueprint.Lib.N47_2FinLaw (meas_between meas_csp meas_mapF)
open IGBlueprint.Lib.N47_3Fin (crd)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open IGBlueprint.Lib.N69_1Fin (Gp Crl Cx Fy rh Efld Okx prZ meas_prZ meas_efld charts_efl meas_crl exists_code_choice Chart)
open IGBlueprint.Lib.N69_3Fin (RdmL Charts enc measurable_enc PerA)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont foldK foldK_cont)

attribute [-instance] curveTopology

variable {D : HitBook} {K : ℝ} {u : ℂ} {μ : Measure HField} {Z : HField → BankPair} {X : HField → Curve} {κ : BankPair → Measure HField}

/-- One gap with a cell. -/
structure FibB (K : ℝ) (u : ℂ) (Z : HField → BankPair) (X : HField → Curve) (κ : BankPair → Measure HField) (n : ℕ) (g : HField) (C : Chamber)
    (d : RoundCell) : Prop where
  gp : Gp u (Z g) (X g) C n d
  lft : ContinuousOn (d.projected u).arg H
  val : d.b.valid
  leg : (d.b.innerWord K).legal
  fil : ∀ s r, 0 ≤ r → (d.b.innerWord K).cum s r ≤ crit K
  fst : Fst K (d.b.innerWord K)
  law : HasLawOn (κ (Z g)) (d.coverField K u) ((d.b.innerWord K).field K)
  drw : ∀ᵐ g' ∂κ (Z g), N57_2Fin.tracesGap d K u C (X g') g'

/-- The maps of the codes are continuous. -/
theorem fy_cont {y : Cx} (h : Okx u y) : Continuous (Fy y) := by
  obtain ⟨L, R, n, h⟩ := h
  exact (ext_cont _).comp (N17_2Rev.continuous_dilation h.pos)

theorem fy_meas {Ω : Type} [MeasurableSpace Ω] {c : Ω → Cx} (hc : Measurable c) (z : Sph) : Measurable fun ω => Fy (c ω) z := by
  have hbs : @BorelSpace Sph _ (borel Sph) := ⟨rfl⟩
  have h1 : Measurable fun ω => dilation (rh (c ω)) z := by
    induction z using OnePoint.rec with
    | infty => exact measurable_const
    | coe z =>
      have h2 : Measurable fun ω => rh (c ω) := hc.fst.snd.norm
      exact OnePoint.continuous_coe.measurable.comp ((Complex.measurable_ofReal.comp h2).mul_const z)
  have h2 : Continuous fun q : Maps × HP => q.1 q.2 := continuous_eval
  exact h2.measurable.comp (hc.snd.prodMk (foldK_cont.measurable.comp h1))

theorem sec {f : BankPair × HField → HField} (hf : Measurable f) (z : BankPair) : Measurable fun g => f (z, g) := hf.comp measurable_prodMk_left

/-- The curve of a gap, read from the code and the word. -/
def DrwB (y : Cx) (A G : Curve) : Prop := A.between (y.1.1.sp pole) (y.1.1.sp (pt 0)) = mapOn (y.1.1.sp ∘ exchange) (closure half) G

theorem drwB_meas {c : BankPair → Cx} (hc : Measurable c) {J : BankPair × HField → Curve} (hJ : Measurable J) :
    MeasurableSet {q : (BankPair × HField) × Curve | DrwB (c q.1.1) q.2 (J q.1)} := by
  have m2 : Measurable fun q : (BankPair × HField) × Curve => (c q.1.1).1.1 := (hc.comp measurable_fst.fst).fst.fst
  exact measurableSet_eq_fun (meas_between measurable_snd (meas_csp m2 pole) (meas_csp m2 (pt 0))) (meas_mapF m2 (hJ.comp measurable_fst))

/-- **The data of all gaps with one number.** -/
theorem rdm_cell [IsProbabilityMeasure μ] (hK : 4 < K) (hZ : AEMeasurable Z μ) (hG : Given μ Z id κ) {E : BankPair × HField → HField} (hE : Measurable E)
    {V : BankPair → Word} (hV : Measurable V) {M : Set BankPair} (hM : MeasurableSet M)
    (hVM : ∀ᵐ x ∂μ.map Z, x ∈ M → Okw K (V x) ∧ (V x).field (dual K) = (κ x).map fun h => E (x, h)) (hzz : ∀ᵐ g ∂μ, ∀ᵐ y ∂κ (Z g), Z y = Z g) :
    RdmL (μ.restrict (Z ⁻¹' M)) (dual K) Z κ (fun g => tp K (V (Z g))) (fun g => E (Z g, g)) (fun g => [enc (Z g)]) ∧
      ∀ᵐ g ∂μ.restrict (Z ⁻¹' M), Okw K (V (Z g)) := by
  have hk := dual_flowing hK
  have hE' : NullMeasurableSet (Z ⁻¹' M) μ := hZ.nullMeasurable hM
  have h1 : ∀ᵐ g ∂μ.restrict (Z ⁻¹' M), Okw K (V (Z g)) ∧ (V (Z g)).field (dual K) = (κ (Z g)).map fun h => E (Z g, h) :=
    (ae_restrict_iff'₀ hE').2 ((ae_of_ae_map hZ hVM).mono fun g h hg => h hg)
  have h2 : ∀ᵐ g ∂μ.restrict (Z ⁻¹' M), ∀ᵐ y ∂κ (Z g), Z y = Z g := ae_restrict_of_ae hzz
  have hZ' := hZ.restrict (s := Z ⁻¹' M)
  refine ⟨⟨⟨N42_4Fin.given_restrict hG hM, Eventually.of_forall fun g => tipSteps_valid _ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, h1.mono fun g h => h.1⟩
  · exact ((slice (N47_2Fin.measurable_tipWord hk.1)).comp hV).comp_aemeasurable hZ'
  · exact hE.comp_aemeasurable (hZ'.prodMk aemeasurable_id)
  · exact h2.mono fun g h => h.mono fun y e => by rw [e]
  · filter_upwards [h1, h2] with g a1 a2
    have a3 : AEMeasurable (fun h => E (Z g, h)) (κ (Z g)) := (hE.comp measurable_prodMk_left).aemeasurable
    have a4 : (fun h => E (Z g, h)) =ᵐ[κ (Z g)] fun h => E (Z h, h) := a2.mono fun y e => by
      show E (Z g, y) = E (Z y, y)
      rw [e]
    exact ⟨a3.congr a4, by rw [← Measure.map_congr a4, ← a1.2, tp_law hK a1.1.norm]⟩
  · exact ((N42_1Fin.measurable_cons (measurable_enc (Y := BankPair)) N42_1Fin.measurable_nil)).comp_aemeasurable hZ'
  · exact h2.mono fun g h => h.mono fun y e => by rw [e]

/-- **All gaps at once.** -/
theorem typB_step [IsProbabilityMeasure μ] (h42 : Open42_2) (hK : narrow K) (hu : u ∈ H) (hZ : AEMeasurable Z μ) (hX : AEMeasurable X μ) (hG : Given μ Z id κ)
    (n : ℕ) : ∀ᵐ g ∂μ, ∀ C d, FibB K u Z X κ n g C d →
      ∃ y, Crl u (Z g .left) (Z g .right) n y ∧ GapB D K (Fy y) d.b (centeredOut (dual K) (d.coverField K u g)) ∧ N57_2Fin.tracesGap d K u C (X g) g := by
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hne : Nonempty HField := μ.nonempty_of_neZero
  have mp : AEMeasurable (fun g => prZ (Z g)) μ := meas_prZ.comp_aemeasurable hZ
  obtain ⟨G, hG1, hG2⟩ := exists_code_choice u n (μ.map fun g => prZ (Z g))
  have b1 := ae_of_ae_map mp hG2
  set M : Set (Curve × Curve) := {z | Crl u z.1 z.2 n (G z)} with hM
  have mM : MeasurableSet M := (meas_crl u n).preimage (measurable_id.prodMk hG1)
  rcases M.eq_empty_or_nonempty with hM0 | ⟨z₀, hz₀⟩
  · filter_upwards [b1] with g h1 C d hF
    have h2 : prZ (Z g) ∈ M := h1 hF.gp.code
    rw [hM0] at h2; exact h2.elim
  set c : BankPair → Cx := fun z => if prZ z ∈ M then G (prZ z) else G z₀ with hc
  have mc : Measurable c := Measurable.ite (meas_prZ mM) (hG1.comp meas_prZ) measurable_const
  have hok : ∀ z, Okx u (c z) := fun z => by
    by_cases hz : prZ z ∈ M
    · rw [hc]; simp only [ite_eq_left hz]; exact ⟨_, _, _, hz⟩
    · rw [hc]; simp only [ite_eq_right hz]; exact ⟨_, _, _, hz₀⟩
  have hzz : ∀ᵐ g ∂μ, ∀ᵐ y ∂κ (Z g), Z y = Z g := by
    have h1 : ∀ᵐ x ∂μ.map Z, ∀ᵐ y ∂κ x, hZ.mk Z y = x := N64_6Fin.fib_pair hG (S := {q | hZ.mk Z q.2 = q.1})
      (measurableSet_eq_fun (hZ.measurable_mk.comp measurable_snd) measurable_fst) (hZ.ae_eq_mk.mono fun g hg => hg.symm)
    filter_upwards [ae_of_ae_map hZ (h1.and (N61_2Fin.ae_fib hG hZ.ae_eq_mk))] with g ⟨h2, h3⟩
    filter_upwards [h2, h3] with y h4 h5
    exact h5.trans h4
  obtain ⟨L, hL, hKL⟩ := N7_3Fin.exists_kernel_of_given hG
  -- one number of turns
  have key : ∀ k : ℤ, ∀ᵐ g ∂μ, ∀ C d, FibB K u Z X κ n g C d → prZ (Z g) ∈ M → (∀ g', d.coverField K u g' = Efld K u k (c (Z g)) g') →
      GapB D K (Fy (c (Z g))) d.b (centeredOut (dual K) (d.coverField K u g)) ∧
        DrwB (c (Z g)) (X g) (jointGraph ((K, d.b.innerWord K), d.coverField K u g)) := fun k => by
    have mE : Measurable fun p : BankPair × HField => Efld K u k (c p.1) p.2 := meas_efld mc hok hu K k
    have mE' : Measurable fun p : BankPair × HField => centeredOut (dual K) (Efld K u k (c p.1) p.2) := (N56_9Fin.meas_out _).comp mE
    obtain ⟨V, hV, N, hN, hVN, hae⟩ := exists_word hK4 L mE' (μ.map Z)
    have hVM : ∀ᵐ x ∂μ.map Z, x ∈ N → Okw K (V x) ∧ (V x).field (dual K) = (κ x).map fun h => centeredOut (dual K) (Efld K u k (c x) h) :=
      hKL.mono fun x e hx => by rw [e]; exact hVN x hx
    obtain ⟨hR, hOk⟩ := rdm_cell hK4 hZ hG mE' hV hN hVM hzz
    have g1 := gapB_rnd (D := D) h42 hK4 (charts_efl mc hok) (fun z => fy_cont (hok z)) (fy_meas mc) hZ.restrict hR
      (Eventually.of_forall fun g => by obtain ⟨L, R, n, h2⟩ := hok (Z g); exact h2.chart)
      (hOk.mono fun g h => perA_of hK4 (tipSteps_valid _ _) h.leg h.fil) (hOk.mono fun g h => h.fst)
    have g2 := (ae_restrict_iff'₀ (hZ.nullMeasurable hN)).1 g1
    -- the curve
    have mJ : Measurable fun p : BankPair × HField => jointGraph ((K, iw K (V p.1)), Efld K u k (c p.1) p.2) :=
      N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk ((meas_iw hK4).comp (hV.comp measurable_fst))).prodMk mE)
    have nJ : NullMeasurableSet {g | DrwB (c (Z g)) (X g) (jointGraph ((K, iw K (V (Z g))), Efld K u k (c (Z g)) g))} μ :=
      ((hZ.prodMk aemeasurable_id).prodMk hX).nullMeasurable (drwB_meas mc mJ)
    have hword : ∀ᵐ g ∂μ, ∀ C d, FibB K u Z X κ n g C d → (∀ g', d.coverField K u g' = Efld K u k (c (Z g)) g') →
        Z g ∈ N ∧ V (Z g) = d.b.word (dual K) 0 0 := by
      filter_upwards [ae_of_ae_map hZ (hae.and hKL)] with g ⟨h1, h2⟩ C d hF he
      refine h1 _ (okw_of hK4 hF.val hF.leg hF.fil hF.fst) ?_
      have e1 := N42_1Fin.field_word (dual_flowing hK4).1 hF.val
      have e2 := (ready_word hK4 hF.val).2
      have e3 := (N47_2Fin.Pie.out_law K (d.b.innerWord K))
      rw [e1, ← e2, ← e3.2, ← hF.law.2, ← h2]
      have e4 : (d.coverField K u) = fun g' => Efld K u k (c (Z g)) g' := funext he
      have e5 : Measurable fun g' => Efld K u k (c (Z g)) g' := sec mE (Z g)
      rw [e4, Measure.map_map (N56_9Fin.meas_out _) e5]; rfl
    have key2 : ∀ᵐ g ∂μ, (∃ C d, FibB K u Z X κ n g C d ∧ prZ (Z g) ∈ M ∧ ∀ g', d.coverField K u g' = Efld K u k (c (Z g)) g') →
        g ∈ {g | DrwB (c (Z g)) (X g) (jointGraph ((K, iw K (V (Z g))), Efld K u k (c (Z g)) g))} := by
      refine N36_2Fin.of_cond hG nJ ?_
      filter_upwards [hword, hzz] with g h2 h3 ⟨C, d, hF, hm, he⟩
      have hy : Crl u (Z g .left) (Z g .right) n (c (Z g)) := by rw [hc]; simp only [ite_eq_left hm]; exact hm
      have hw : iw K (V (Z g)) = d.b.innerWord K := by rw [(h2 C d hF he).2]; exact N69_2Fin.inner_word hK4 hF.val
      have h4 := N47_2FinLaw.graph_half hK0 hF.leg
      rw [← hF.law.2] at h4
      filter_upwards [h3, ae_of_ae_map hF.law.1 h4, hF.drw] with g' e1 e3 e4
      show DrwB _ _ _
      rw [e1, hw, ← he g']
      unfold DrwB
      rw [mapOn_eq e3, (hF.gp.code_ends hy).1, (hF.gp.code_ends hy).2]
      exact e4.trans (N60_4Fin.map_congr fun x hx => hF.gp.same1 hy (N17_2Raw.mapsTo_exchange (e3 hx)))
    filter_upwards [g2, hword, key2] with g k1 k2 k3 C d hF hm he
    obtain ⟨hz, hv⟩ := k2 C d hF he
    have k4 := k1 hz
    have k5 := k3 ⟨C, d, hF, hm, he⟩
    have hw : iw K (V (Z g)) = d.b.innerWord K := by rw [hv]; exact N69_2Fin.inner_word hK4 hF.val
    rw [hw, ← he g] at k5
    rw [hv, ← he g] at k4
    exact ⟨gapB_tp hK4 hF.val k4, k5⟩
  filter_upwards [b1, ae_all_iff.2 key] with g h1 h2 C d hF
  have hm : prZ (Z g) ∈ M := h1 hF.gp.code
  have hy : Crl u (Z g .left) (Z g .right) n (c (Z g)) := by rw [hc]; simp only [ite_eq_left hm]; exact hm
  obtain ⟨k, hk⟩ := hF.gp.field hu hF.lft hy
  obtain ⟨h3, h4⟩ := h2 k C d hF hm (hk K)
  refine ⟨_, hy, h3, ?_⟩
  have h5 : (jointGraph ((K, d.b.innerWord K), d.coverField K u g)).trace ⊆ closure half := by
    have h6 := h3.half
    unfold chdB at h6
    have h7 : crd K d.b (centeredOut (dual K) (d.coverField K u g)) = jointGraph ((K, d.b.innerWord K), d.coverField K u g) := by
      show jointGraph ((K, d.b.innerWord K), signedIn (dual K) (centeredOut (dual K) (d.coverField K u g))) = _
      rw [N66_1Fin.in_out]
    rw [h7, N69_1Fin.tr_map N17_2Rev.continuous_exchange.continuousOn] at h6
    intro x hx
    have h8 := N17_2Raw.mapsTo_exchange (h6 (mem_image_of_mem _ hx))
    rwa [N3_2.exchange_exchange] at h8
  unfold DrwB at h4
  rw [mapOn_eq h5, (hF.gp.code_ends hy).1, (hF.gp.code_ends hy).2] at h4
  exact h4.trans (N60_4Fin.map_congr fun x hx => (hF.gp.same1 hy (N17_2Raw.mapsTo_exchange (h5 hx))).symm)

end IGBlueprint.Lib.N69_4Use
