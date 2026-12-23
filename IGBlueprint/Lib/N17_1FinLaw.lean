import IGBlueprint.Lib.N17_1FinCut

/-!
# Node 17.1: the law of the two parts

`cut_law`: the two parts of the critical path are the past and an independent future, read through the chart of
the pocket of the arm of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N16_1Fin (stopAt mob offWord Mob mob_turn mob_mob mob_dilation CutAt)

variable {K : ℝ}

/-! ### The chart of the future as a map of curves -/

/-- The reading of the future `f` in the pocket of the arm `A`. -/
def glue (z : Curve × Curve) : Curve := inread (z.1, z.2.map up)

theorem measurable_glue : Measurable glue :=
  measurable_inread.comp (measurable_fst.prodMk ((N61_1.measurable_cmap cont_up).comp measurable_snd))

theorem up_closed : MapsTo up (closure half) (closure half) :=
  MapsTo.closure (fun _ h => up_half h) cont_up

theorem up_trace {f : Curve} (hf : f.trace ⊆ closure half) : (f.map up).trace ⊆ closure half := by
  rw [N6_3Fin.map_trace_of cont_up]
  rintro _ ⟨z, hz, rfl⟩; exact up_closed (hf hz)

theorem chart_cont {A : Curve} (h : landed A) : ContinuousOn (incomingChart A) (closure half) :=
  (exists_inc h).strip.1.1.2

theorem glue_eq {A f : Curve} (h : landed A) (hf : f.trace ⊆ closure half) :
    glue (A, f) = f.map (incomingChart A ∘ up) := by
  rw [glue, inread_eq (exists_inc h) (up_trace hf)]
  exact N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hf cont_up.continuousOn up_closed
    (chart_cont h)

theorem read_point {q : Pocket} {A : Curve} (h : Inc A q) {ψ : SphereMap} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (he : EqOn ((tn ∘ (ψ ∘ mob ℓ⁻¹)) ∘ dilation ℓ) q.chart (closure half)) :
    EqOn (tn ∘ ψ) ((incomingChart A ∘ up) ∘ (exchange ∘ dilation ℓ⁻¹)) (closure half) := by
  intro z hz
  have hm : Mob (fun z => dilation ℓ⁻¹ (mob (-ℓ⁻¹) z)) := (mob_dilation (inv_pos.2 hℓ)).comp (mob_mob _)
  have h1 := he (hm.closed hz)
  have h2 : mob ℓ⁻¹ (dilation ℓ (dilation ℓ⁻¹ (mob (-ℓ⁻¹) z))) = z := by
    rw [N16_1Fin.dilation_cancel hℓ.ne']
    unfold mob
    rw [N3_2.exchange_exchange]
    have h3 := N16_1Fin.translate_cancel (-((ℓ⁻¹ : ℝ) : ℂ)) (exchange z)
    rw [neg_neg] at h3
    rw [show (-((-ℓ⁻¹ : ℝ) : ℂ)) = ((ℓ⁻¹ : ℝ) : ℂ) by push_cast; ring, h3, N3_2.exchange_exchange]
  have h4 : ((tn ∘ (ψ ∘ mob ℓ⁻¹)) ∘ dilation ℓ) (dilation ℓ⁻¹ (mob (-ℓ⁻¹) z)) = tn (ψ z) := by
    show tn (ψ (mob ℓ⁻¹ (dilation ℓ (dilation ℓ⁻¹ (mob (-ℓ⁻¹) z))))) = _
    rw [h2]
  show tn (ψ z) = incomingChart A (up (exchange (dilation ℓ⁻¹ z)))
  rw [← h4, h1, h.eq]
  show _ = q.chart (exchange (up (exchange (dilation ℓ⁻¹ z))))
  congr 1
  unfold mob
  rw [N17_2Rev.dilation_exchange (inv_pos.2 hℓ), inv_inv]
  congr 1
  have h5 : ∀ w : Sph, dilation ℓ (translate (-((-ℓ⁻¹ : ℝ) : ℂ)) w) = up (dilation ℓ w) := by
    intro w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show pt ((ℓ : ℂ) * (w + -((-ℓ⁻¹ : ℝ) : ℂ))) = pt ((ℓ : ℂ) * w + ((1 : ℝ) : ℂ))
      congr 1
      have : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℓ.ne'
      push_cast
      field_simp
  rw [h5, N17_2Rev.dilation_exchange hℓ]

/-! ### The laws of the two parts -/

/-- The law of the past. -/
def pastLaw (K : ℝ) : Measure Curve := inChart exchange (chordal K (pastWord K))

/-- The law of the future. -/
def futLaw (K : ℝ) : Measure Curve := inChart exchange (chordal K (futWord K))

theorem measurable_ex : Measurable fun c : Curve => c.map exchange :=
  N61_1.measurable_cmap N17_2Rev.continuous_exchange

theorem past_prob (hK : narrow K) : IsProbabilityMeasure (pastLaw K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have := StageLaw.isProbabilityMeasure_chordal hK0 (past_legal hK).1
  exact (Measure.isProbabilityMeasure_map_iff measurable_ex.aemeasurable).2 this

theorem fut_prob (hK : narrow K) : IsProbabilityMeasure (futLaw K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have := StageLaw.isProbabilityMeasure_chordal hK0 (fut_legal hK).1
  exact (Measure.isProbabilityMeasure_map_iff measurable_ex.aemeasurable).2 this

theorem measurable_tn : Measurable fun c : Curve => c.map tn := N61_1.measurable_cmap mob_tn.cont

theorem measurable_cut : Measurable (stopAt 1).cut := N37_3.measurable_through isClosed_singleton

theorem past_eq (hK : narrow K) :
    (critical K).map (fun c => ((stopAt 1).cut c).map tn) = pastLaw K := by
  have h1 : Measurable fun c : Curve => (c.through {realPt (-1)}).map (mob 1) :=
    (N61_1.measurable_cmap (N16_1Fin.continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  rw [pastLaw, inChart, ← past_law hK, Measure.map_map measurable_ex h1]
  congr 1
  funext c
  exact (tn_map _).symm

theorem off_one (hK : narrow K) : chordal K (offWord (crit K) 1 (crit K)) = chordal K (futWord K) := by
  refine (N19_4Add.chordal_eq_of_zero (by linarith [hK.1]) (fut_legal hK).1 (N16_1Fin.ordered_off one_pos)
    (Fin.castLEOrderEmb le_rfl) (Fin.natAddOrderEmb 1)
    (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun i hi => ?_) (fun i hi => ?_)).symm
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · have hj := Fin.fin_one_eq_zero j; subst hj; rfl
  · exact absurd ⟨i, rfl⟩ hi
  · fin_cases i
    · rfl
    · exact absurd ⟨⟨0, Nat.one_pos⟩, rfl⟩ hi

/-- **The law of the rest, read in the strip chart.** -/
theorem rest_law (hK : narrow K) {ℓ : ℝ} (hℓ : 0 < ℓ) {A : Curve} (hA : landed A) {ψ : SphereMap}
    (hψ : ContinuousOn ψ (closure half)) (hψ' : MapsTo ψ (closure half) (closure half))
    (he : EqOn (tn ∘ ψ) ((incomingChart A ∘ up) ∘ (exchange ∘ dilation ℓ⁻¹)) (closure half)) {κ : Measure Curve}
    (hκ : HasLawOn (chordal K (offWord (crit K) ℓ (crit K))) (fun d => d.map ψ) κ) :
    κ.map (fun c => c.map tn) = (futLaw K).map fun f => glue (A, f) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hi := inv_pos.2 hℓ
  have hdc := N61_1.continuous_dilation hi.ne'
  have e : N61_1.wdil ℓ⁻¹ (offWord (crit K) ℓ (crit K)) = offWord (crit K) 1 (crit K) := by
    simp [N61_1.wdil, offWord, inv_mul_cancel₀ hℓ.ne']
  have h1 := N61_1.chordal_wdil' hK0 (N16_1Fin.ordered_off (b := crit K) (a := crit K) hℓ) hi
  rw [e, off_one hK] at h1
  have hg : Measurable fun f : Curve => glue (A, f) := measurable_glue.comp measurable_prodMk_left
  rw [futLaw, inChart, h1, Measure.map_map measurable_ex (N61_1.measurable_cmap hdc),
    Measure.map_map hg (measurable_ex.comp (N61_1.measurable_cmap hdc)), ← hκ.2,
    AEMeasurable.map_map_of_aemeasurable measurable_tn.aemeasurable hκ.1]
  refine Measure.map_congr ?_
  have hcomp : IsCompact (closure half) := isClosed_closure.isCompact
  filter_upwards [N3_2.ae_trace hK0 (N16_1Fin.ordered_off (b := crit K) (a := crit K) hℓ)] with d hd
  have hxd : MapsTo (exchange ∘ dilation ℓ⁻¹) (closure half) (closure half) :=
    (N16_1Fin.mob_exchange.comp (mob_dilation hi)).closed
  have hxc : Continuous (exchange ∘ dilation ℓ⁻¹) := N17_2Rev.continuous_exchange.comp hdc
  have e1 : (d.map (dilation ℓ⁻¹)).map exchange = d.map (exchange ∘ dilation ℓ⁻¹) :=
    N15_8Fin.map_comp hdc N17_2Rev.continuous_exchange
  have ht : (d.map (exchange ∘ dilation ℓ⁻¹)).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of hxc]
    rintro _ ⟨z, hz, rfl⟩; exact hxd (hd hz)
  show (d.map ψ).map tn = glue (A, (d.map (dilation ℓ⁻¹)).map exchange)
  rw [e1, glue_eq hA ht, N17_2Chart.map_map hcomp hcomp hd hψ hψ' mob_tn.cont.continuousOn,
    N17_2Chart.map_map hcomp hcomp hd hxc.continuousOn hxd ((chart_cont hA).comp cont_up.continuousOn up_closed)]
  exact N17_2Chart.map_congr hd he

theorem Front.subL {L R c : Curve} (h : Front L R c) : L.trace ⊆ c.trace := h.order.2.2.2.2.2.2.2.2.1.1
theorem Front.subR {L R c : Curve} (h : Front L R c) : R.trace ⊆ c.trace := h.order.2.2.2.2.2.2.2.2.2.1.1

/-- The facts of the past and its arm. -/
def PastOk (A p : Curve) : Prop := landed A ∧ Edge p ∧ Front (escaping A) (alongRay .right) p

theorem arm_sub {A : Curve} (h : landed A) : A.trace ⊆ (escaping A).trace := by
  obtain ⟨w, -, -, hL⟩ := land_of h
  exact hL.trace_sub_esc

/-- **The laws of the rest given the past.** -/
theorem rest_ae (hK : narrow K) {α : Curve → Curve} (ha : ∀ᵐ p ∂pastLaw K, PastOk (α p) p) :
    ∃ κ : Curve → Measure Curve, Given (critical K) (stopAt 1).cut (stopAt 1).tail κ ∧
      ∀ᵐ c ∂critical K, (κ ((stopAt 1).cut c)).map (fun c => c.map tn) =
        (futLaw K).map fun f => glue (α (((stopAt 1).cut c).map tn), f) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hd := crit_gt hK
  obtain ⟨κ, hG, hae⟩ := N16_1Fin.rst hK0 hd hd one_pos ((crit_facts hK).mono fun c h => h.real (-1))
  refine ⟨κ, hG, ?_⟩
  rw [← past_eq hK] at ha
  filter_upwards [hae, ae_of_ae_map (measurable_tn.comp measurable_cut).aemeasurable ha] with c h1 h2
  obtain ⟨s, t, ⟨hf, hseg, -⟩, hκ⟩ := h1
  change PastOk (α (((stopAt 1).cut c).map tn)) (((stopAt 1).cut c).map tn) at h2
  obtain ⟨h3, h4, h5⟩ := h2
  rw [← hseg] at h3 h4 h5 hκ ⊢
  obtain ⟨U, hU, hc⟩ := segChart_chord hf.good hf.pos
  have hψ' : MapsTo (segChart (s.segment t)) (closure half) (closure half) := fun w hw => by
    have := hc.1.2.image_closure (mem_image_of_mem _ hw)
    rw [hc.1.1.2.2.1.image_eq] at this
    exact closure_mono ((comp_closed hU).1.trans sdiff_subset) this
  refine rest_law hK hf.ell_pos h3 hc.1.2 hψ' (read_point (exists_inc h3) hf.ell_pos ?_) hκ
  exact future_chart (exists_inc h3) hf ((arm_sub h3).trans h5.subL) (dom_off (exists_inc h3) h3 h5) h4.gap

/-- **The two parts are the past and an independent future.** -/
theorem cut_law (hK : narrow K) {α : Curve → Curve} (hα : Measurable α)
    (ha : ∀ᵐ p ∂pastLaw K, PastOk (α p) p) :
    AEMeasurable parts (critical K) ∧ (critical K).map parts =
      ((pastLaw K).prod (futLaw K)).map (fun z => (z.1, glue (α z.1, z.2))) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 : IsProbabilityMeasure (critical K) := N3_2.prob_adj hK0 _ _
  have h2 := past_prob hK
  have h3 := fut_prob hK
  obtain ⟨κ, ⟨g1, g2, g3, g4, g5⟩, hae⟩ := rest_ae hK ha
  have hp : AEMeasurable parts (critical K) :=
    (measurable_tn.comp measurable_cut).aemeasurable.prodMk (measurable_tn.comp_aemeasurable g2)
  have hg : Measurable fun z : Curve × Curve => glue (α z.1, z.2) :=
    measurable_glue.comp ((hα.comp measurable_fst).prodMk measurable_snd)
  have hg' : Measurable fun z : Curve × Curve => (z.1, glue (α z.1, z.2)) := measurable_fst.prodMk hg
  have : IsProbabilityMeasure ((critical K).map parts) := (Measure.isProbabilityMeasure_map_iff hp).2 h1
  refine ⟨hp, Measure.ext_prod fun {S T} hS hT => ?_⟩
  set Φ : Curve → ℝ≥0∞ := fun p => futLaw K (Prod.mk p ⁻¹' ((fun z : Curve × Curve => glue (α z.1, z.2)) ⁻¹' T))
    with hΦ
  have hΦm : Measurable Φ := measurable_measure_prodMk_left (hg hT)
  rw [Measure.map_apply_of_aemeasurable hp (hS.prod hT), Measure.map_apply hg' (hS.prod hT),
    Measure.prod_apply (hg' (hS.prod hT))]
  have e1 : ∀ p, futLaw K (Prod.mk p ⁻¹' ((fun z : Curve × Curve => (z.1, glue (α z.1, z.2))) ⁻¹' S ×ˢ T)) =
      S.indicator Φ p := by
    intro p
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS]
      congr 1
      ext f
      exact ⟨fun h => h.2, fun h => ⟨hpS, h⟩⟩
    · rw [indicator_of_notMem hpS, ← measure_empty (μ := futLaw K)]
      congr 1
      ext f
      exact ⟨fun h => hpS h.1, fun h => h.elim⟩
  simp_rw [e1]
  have hm : Measurable fun c : Curve => ((stopAt 1).cut c).map tn := measurable_tn.comp measurable_cut
  rw [lintegral_indicator hS, ← past_eq hK, setLIntegral_map hS hΦm hm]
  refine (g5 _ _ (measurable_tn hS) (measurable_tn hT)).trans ?_
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hae] with c hc
  have h4 := congrArg (fun μ => μ T) hc
  have hm' : Measurable fun f : Curve => glue (α (((stopAt 1).cut c).map tn), f) :=
    measurable_glue.comp measurable_prodMk_left
  rw [Measure.map_apply measurable_tn hT, Measure.map_apply hm' hT] at h4
  exact h4

end IGBlueprint.Lib.N17_1Fin
