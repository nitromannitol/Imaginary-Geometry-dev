import IGBlueprint.Lib.N11_4SglInt
import IGBlueprint.Lib.N11_4Sgc

/-! # Node 11.4, one pass at the gate: the proof of `LawStepP`

A nice pass comes to the gate within exactly one stroke, so both sides of the equation are the sums over `n` of the two sides of `int_n` (`sum_lhs`, `sum_rhs`).
`lawStepP`: **the Markov property at the gate of the far box, for one pass**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N8_1Fin (Reg st)
open IGBlueprint.Lib.N11_4Strokes (upLaw)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {A : Scheme} {Φ : Strand A} {t : Side} {w : Wall} {φ : SphereMap} {h : HField} {n : ℕ}

/-- The walk of the field `h`. -/
def wk (Φ : Strand A) (t : Side) (w : Wall) (φ : SphereMap) (h : HField) : Curve := (upPass Φ.k t w h).arc.map φ

theorem sn_eq (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) (hd : (pc Φ.k t w h n).done = false) (hr : (pc Φ.k t w h n).w.ready) :
    (sn Φ.k t w n h).2 = (sg Φ.k t w h n).path ∧ wm φ (sn Φ.k t w n h) = whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path := by
  have e : pth (smp Φ.k ((pc Φ.k t w h n).w, (pc Φ.k t w h n).h)) = (sg Φ.k t w h n).path := by rw [smp_eq hr]; exact pth_eq (hN.reg n hd hr)
  have hF := (hN.fit n hd hr).walk
  refine ⟨e, ?_⟩
  unfold sn
  rw [e]
  exact wm_eq H (hN.st H.hk H.valid hd) hF.start hF.sub

theorem at_iff (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) (hd : (pc Φ.k t w h n).done = false) :
    ((sn Φ.k t w n h).1 ∈ Rd Φ φ ∧ wm φ (sn Φ.k t w n h) ∈ Hit Φ) ↔ At Φ t w φ h n := by
  have e := mt_past (φ := φ) (hN.st H.hk H.valid hd)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [(sn_eq H hN hd h1).2] at h3
    exact ⟨hd, h1, by rw [← e]; exact h2, h3⟩
  · intro S
    exact ⟨⟨S.ready, by show Disjoint (mt φ (pc Φ.k t w h n).past).trace _; rw [e]; exact S.miss⟩, by rw [(sn_eq H hN hd S.ready).2]; exact S.hit⟩

theorem term_zero (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) (hn : ¬At Φ t w φ h n) (K : Kernel Curve Curve) (F : Curve × Curve → ℝ≥0∞) :
    (lv Φ.k t w n).indicator (fun h => lhs Φ φ F (sn Φ.k t w n h)) h = 0 ∧ (lv Φ.k t w n).indicator (fun h => rhs Φ φ K F (sn Φ.k t w n h)) h = 0 := by
  by_cases hd : h ∈ lv Φ.k t w n
  · have h1 : ¬((sn Φ.k t w n h).1 ∈ Rd Φ φ ∧ wm φ (sn Φ.k t w n h) ∈ Hit Φ) := fun hh => hn ((at_iff H hN hd).1 hh)
    rw [indicator_of_mem hd, indicator_of_mem hd]
    unfold lhs rhs
    exact ⟨if_neg fun h => h1 ⟨h.1, h.2.1⟩, if_neg h1⟩
  · exact ⟨indicator_of_notMem hd _, indicator_of_notMem hd _⟩

theorem sum_lhs (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) (F : Curve × Curve → ℝ≥0∞) :
    (if wk Φ t w φ h ∈ Hit Φ ∩ Fol Φ then F (thr Φ (wk Φ t w φ h), aft Φ (wk Φ t w φ h)) else 0) =
      ∑' n, (lv Φ.k t w n).indicator (fun h => lhs Φ φ F (sn Φ.k t w n h)) h := by
  by_cases hex : ∃ n, At Φ t w φ h n
  · obtain ⟨n, S⟩ := hex
    rw [tsum_eq_single n fun m hm => (term_zero H hN (fun T => hm (at_unique T S H hN)) 0 F).1, indicator_of_mem (show h ∈ lv Φ.k t w n from S.run)]
    obtain ⟨e1, e2⟩ := sn_eq H hN S.run S.ready
    obtain ⟨-, h2⟩ := at_thr S H hN
    obtain ⟨h3, h4⟩ := at_fol S H hN
    unfold lhs
    rw [e1, e2]
    by_cases hf : wk Φ t w φ h ∈ Fol Φ
    · have h5 := h4 hf
      have h6 : wk Φ t w φ h = _ := h3 h5
      rw [if_pos ⟨h2, hf⟩, if_pos ⟨((at_iff H hN S.run).2 S).1, S.hit, h6 ▸ hf, h5⟩, h6]
    · rw [if_neg fun h => hf h.2, if_neg]
      rintro ⟨-, -, h5, h6⟩
      have h7 : wk Φ t w φ h = _ := h3 h6
      exact hf (h7 ▸ h5)
  · have h1 : wk Φ t w φ h ∉ Hit Φ := fun hh => hex (exists_at H hN hh)
    rw [if_neg fun h => h1 h.1]
    exact (ENNReal.tsum_eq_zero.2 fun n => (term_zero H hN (fun T => hex ⟨n, T⟩) 0 F).1).symm

theorem sum_rhs (H : Hyp Φ t w φ) (hN : Nice Φ.k t w h) (K : Kernel Curve Curve) (F : Curve × Curve → ℝ≥0∞) :
    (if wk Φ t w φ h ∈ Hit Φ then ∫⁻ y, F (thr Φ (wk Φ t w φ h), y) ∂K (thr Φ (wk Φ t w φ h)) else 0) =
      ∑' n, (lv Φ.k t w n).indicator (fun h => rhs Φ φ K F (sn Φ.k t w n h)) h := by
  by_cases hex : ∃ n, At Φ t w φ h n
  · obtain ⟨n, S⟩ := hex
    rw [tsum_eq_single n fun m hm => (term_zero H hN (fun T => hm (at_unique T S H hN)) K F).2, indicator_of_mem (show h ∈ lv Φ.k t w n from S.run)]
    obtain ⟨-, e2⟩ := sn_eq H hN S.run S.ready
    obtain ⟨h1, h2⟩ := at_thr S H hN
    have h1 : thr Φ (wk Φ t w φ h) = thr Φ (whole φ (pc Φ.k t w h n) (sg Φ.k t w h n).path) := h1
    have h2 : wk Φ t w φ h ∈ Hit Φ := h2
    unfold rhs
    rw [if_pos h2, if_pos ((at_iff H hN S.run).2 S), e2, h1]
  · have h1 : wk Φ t w φ h ∉ Hit Φ := fun hh => hex (exists_at H hN hh)
    rw [if_neg h1]
    exact (ENNReal.tsum_eq_zero.2 fun n => (term_zero H hN (fun T => hex ⟨n, T⟩) K F).2).symm

/-- The law of the walk. -/
theorem wk_law (H : Hyp Φ t w φ) : AEMeasurable (wk Φ t w φ) ((passWord Φ.k t w).field Φ.k) ∧
    (upLaw Φ.k t w).map (fun c => c.map φ) = ((passWord Φ.k t w).field Φ.k).map (wk Φ t w φ) := by
  have hmeas := (N8_1Fin.dbl_of (N7_3Fin.base Φ.k H.hk t w H.valid)).meas
  have ma : AEMeasurable (fun h => (upPass Φ.k t w h).arc) ((passWord Φ.k t w).field Φ.k) := hmeas.fst
  have hup : upLaw Φ.k t w = ((passWord Φ.k t w).field Φ.k).map (fun h => (upPass Φ.k t w h).arc) := by
    unfold upLaw directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    rfl
  have hsub : ∀ᵐ c ∂upLaw Φ.k t w, c.trace ⊆ closure half := by
    rw [hup]
    refine (ae_map_iff ma (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ?_
    filter_upwards [ae_nice (t := t) H.hk H.valid] with h hN
    exact arc_sub hN H.hk H.valid
  have mm : AEMeasurable (fun c : Curve => c.map φ) (upLaw Φ.k t w) := N17_2Chart.aemeasurable_map half_cpt H.cont hsub
  rw [hup] at mm ⊢
  exact ⟨mm.comp_aemeasurable ma, AEMeasurable.map_map_of_aemeasurable mm ma⟩

/-- **At the gate a stroke is under way.** -/
theorem ae_under (H : Hyp Φ t w φ) : ∀ᵐ c ∂(upLaw Φ.k t w).map (fun c => c.map φ), c ∈ Hit Φ → ∃ c' z b d, Under t w φ Φ (c.through (gt Φ)) c' z b d := by
  obtain ⟨mw, e⟩ := wk_law H
  have : IsProbabilityMeasure ((passWord Φ.k t w).field Φ.k) := N7_1F.isProb_word Φ.k _
  let f : Unit × Sph → Sph := fun x => if x.2 ∈ closure half then φ x.2 else pole
  have mf : Measurable f := by
    have h1 : Measurable fun p : Sph => if p ∈ closure half then φ p else pole := by
      have := ContinuousOn.measurable_piecewise (f := φ) (g := fun _ => pole) (s := closure half) H.cont continuousOn_const isClosed_closure.measurableSet
      exact this
    exact h1.comp measurable_snd
  have hA := N11_4Sgc.codeStepB Φ H.hk H.box t Unit univ (fun _ => w) (fun _ => φ) f MeasurableSet.univ.ana measurable_const mf
    fun _ _ => ⟨H.valid, H.cht, fun p hp => (if_pos hp).symm⟩
  have hE : Ana {P : Curve | ∃ c z b d, Under t w φ Φ P c z b d} := by
    have h2 := (hA.proj).preimage (f := fun P : Curve => ((), P)) (measurable_const.prodMk measurable_id)
    convert h2 using 1
    ext P
    exact ⟨fun ⟨c, z, b, d, U⟩ => ⟨(d.w, N8_1Fin.bk d.f), mem_univ _, c, z, b, d, U, rfl, rfl⟩, fun ⟨_, _, c, z, b, d, U, _⟩ => ⟨c, z, b, d, U⟩⟩
  have mt' := N11_4Sdg.meas_thr H.closed
  have hG : NullMeasurableSet {c : Curve | c ∈ Hit Φ → ∃ c' z b d, Under t w φ Φ (c.through (gt Φ)) c' z b d} (((passWord Φ.k t w).field Φ.k).map (wk Φ t w φ)) := by
    have h3 : NullMeasurableSet (thr Φ ⁻¹' {P : Curve | ∃ c z b d, Under t w φ Φ P c z b d}) (((passWord Φ.k t w).field Φ.k).map (wk Φ t w φ)) :=
      ana_null (hE.preimage mt') _
    have h4 := (meas_hit H.closed).compl.nullMeasurableSet (μ := ((passWord Φ.k t w).field Φ.k).map (wk Φ t w φ)) |>.union h3
    refine (congrArg (fun S => NullMeasurableSet S (((passWord Φ.k t w).field Φ.k).map (wk Φ t w φ))) ?_).mp h4
    ext c
    exact (imp_iff_not_or).symm
  rw [e]
  refine (Measure.map_apply₀ mw hG.compl).trans ?_
  refine (ae_iff (p := fun h => wk Φ t w φ h ∈ Hit Φ → ∃ c' z b d, Under t w φ Φ ((wk Φ t w φ h).through (gt Φ)) c' z b d)).1 ?_
  filter_upwards [ae_nice (t := t) H.hk H.valid] with h hN hh
  obtain ⟨n, S⟩ := exists_at H hN hh
  obtain ⟨b, d, U⟩ := under_of H (S.stg H hN) S.miss S.hit
  have e2 : (wk Φ t w φ h).through (gt Φ) = _ := (at_thr S H hN).1
  rw [e2]
  exact ⟨_, _, b, d, U⟩

/-- **The equation of the laws.** -/
theorem law_eq (H : Hyp Φ t w φ) (K : Kernel Curve Curve) [IsFiniteKernel K] (hK : ∀ P c z b d, Under t w φ Φ P c z b d → K P = N11_4Sda.awl Φ d) :
    (((upLaw Φ.k t w).map fun c => c.map φ).restrict (Hit Φ ∩ Fol Φ)).map (fun c => (c.through (gt Φ), c.after (c.through (gt Φ)))) =
      ((((upLaw Φ.k t w).map fun c => c.map φ).restrict (Hit Φ)).map fun c => c.through (gt Φ)) ⊗ₘ (K.map (zoomEnd Φ.J₁.e (-(ht Φ)))) := by
  obtain ⟨mw, e⟩ := wk_law H
  have : IsProbabilityMeasure ((passWord Φ.k t w).field Φ.k) := N7_1F.isProb_word Φ.k _
  set P := (passWord Φ.k t w).field Φ.k with hP
  set K' := K.map (zoomEnd Φ.J₁.e (-(ht Φ))) with hK'
  have iK : IsFiniteKernel K' := by rw [hK']; exact Kernel.IsFiniteKernel.map _ _
  have m1 := N11_4Sdg.meas_thr H.closed
  have m2 := N11_4Sdg.meas_aft H.closed
  have mH := meas_hit H.closed
  have mF := meas_fol H
  have hn : ∀ n, NullMeasurableSet (lv Φ.k t w n) P := fun n => (ind (t := t) H.hk H.valid n).nul
  have ms := aemeas_sn (Φ := Φ) (t := t) H.hk H.valid
  have hN := ae_nice (t := t) H.hk H.valid
  rw [e]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have m3 : Measurable fun u => ∫⁻ y, F (u, y) ∂K' u := hF.lintegral_kernel_prod_right'
  have L : ∫⁻ x, F x ∂((P.map (wk Φ t w φ)).restrict (Hit Φ ∩ Fol Φ)).map (fun c => (thr Φ c, aft Φ c)) =
      ∫⁻ h, (if wk Φ t w φ h ∈ Hit Φ ∩ Fol Φ then F (thr Φ (wk Φ t w φ h), aft Φ (wk Φ t w φ h)) else 0) ∂P := by
    have m4 : Measurable fun c => F (thr Φ c, aft Φ c) := hF.comp (m1.prodMk m2)
    rw [lintegral_map hF (m1.prodMk m2), ← lintegral_indicator (mH.inter mF), lintegral_map' (m4.indicator (mH.inter mF)).aemeasurable mw]
    exact lintegral_congr fun h => indicator_apply _ _ _
  have R : ∫⁻ x, F x ∂((((P.map (wk Φ t w φ)).restrict (Hit Φ)).map (thr Φ)) ⊗ₘ K') =
      ∫⁻ h, (if wk Φ t w φ h ∈ Hit Φ then ∫⁻ y, F (thr Φ (wk Φ t w φ h), y) ∂K' (thr Φ (wk Φ t w φ h)) else 0) ∂P := by
    have m4 : Measurable fun c => ∫⁻ y, F (thr Φ c, y) ∂K' (thr Φ c) := m3.comp m1
    rw [Measure.lintegral_compProd hF, lintegral_map m3 m1, ← lintegral_indicator mH, lintegral_map' (m4.indicator mH).aemeasurable mw]
    exact lintegral_congr fun h => indicator_apply _ _ _
  refine L.trans (Eq.trans ?_ R.symm)
  have a1 : ∀ n, AEMeasurable ((lv Φ.k t w n).indicator fun h => lhs Φ φ F (sn Φ.k t w n h)) P := fun n =>
    (aemeasurable_indicator_iff₀ (hn n)).2 ((meas_lhs H hF).comp_aemeasurable (ms n))
  have a2 : ∀ n, AEMeasurable ((lv Φ.k t w n).indicator fun h => rhs Φ φ K' F (sn Φ.k t w n h)) P := fun n =>
    (aemeasurable_indicator_iff₀ (hn n)).2 ((meas_rhs H K' hF).comp_aemeasurable (ms n))
  rw [lintegral_congr_ae (hN.mono fun h hh => sum_lhs H hh F), lintegral_congr_ae (hN.mono fun h hh => sum_rhs H hh K' F), lintegral_tsum a1, lintegral_tsum a2]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator₀ (hn n), lintegral_indicator₀ (hn n)]
  exact int_n H K hK hF n

/-- **`LawStepP`: the Markov property at the gate of the far box, for one pass.** -/
theorem lawStepP : LawStepP := by
  intro A Φ hk t w φ hw hφ h0 h1 hT hB hV hO
  have H : Hyp Φ t w φ := ⟨hk, hw, hφ, h0, h1, hT, hB, hV, hO⟩
  exact ⟨ae_under H, fun K _ hK => law_eq H K hK⟩

end IGBlueprint.Lib.N11_4Sgl
