import IGBlueprint.Lib.N17_1FinCrit
import IGBlueprint.Lib.N17_1FinJoint

/-!
# Node 17.1: the joint law of the arms and the two parts

`split_data`: the two arms, the past given the first arm and the future given the second one, sampled independently,
glue to the critical path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N16_1Fin (stopAt)

variable {K : ℝ}

/-- The law of the two independent arms. -/
def armsLaw (K : ℝ) : Measure (Curve × Curve) :=
  (chordal (dual K) (outgoing (dual K))).prod (chordal (dual K) (endw (dual K) 1))

/-- The path glued from the arms and the parts. -/
def path (w : (Curve × Curve) × (Curve × Curve)) : Curve := w.2.1.join (glue (w.1.1, w.2.2))

theorem measurable_path : Measurable path :=
  CurveMeas.measurable_join.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_glue.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))

theorem past_ends (hK : narrow K) : ∀ᵐ p ∂pastLaw K, p.finish = pt 0 ∧ Once p (pt 0) ∧ p.start = pole ∧
    p.trace ⊆ closure half := by
  have hK0 : 0 < K := by linarith [hK.1]
  have : IsProbabilityMeasure (critical K) := N3_2.prob_adj hK0 _ _
  rw [← past_eq hK]
  refine AeFactor.ae_map_of_ae (measurable_tn.comp measurable_cut) ?_
  filter_upwards [crit_facts hK] with c hc
  have h := (cut_facts hc).1
  exact ⟨h.finish, h.once, h.first, h.inP⟩

theorem fut_ends (hK : narrow K) : ∀ᵐ f ∂futLaw K, f.start = pole ∧ f.finish = pt 0 ∧
    f.trace ⊆ closure half := by
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK.1 fut_valid (fut_legal hK) (fut_word hK)
  have h1 : ∀ᵐ c ∂chordal K (futWord K), halfChord c := by
    rw [← F.law]
    exact (ae_map_iff F.meas N16_1Fin.measurableSet_halfChord).2 (F.live.mono fun ω hω => hω.halfChord)
  have := StageLaw.isProbabilityMeasure_chordal (by linarith [hK.1] : 0 < K) (fut_legal hK).1
  refine AeFactor.ae_map_of_ae measurable_ex ?_
  filter_upwards [h1] with c hc
  refine ⟨?_, ?_, ?_⟩
  · rw [N6_3Fin.map_start_of N17_2Rev.continuous_exchange, hc.1, N6_3.exchange_zero]
  · rw [N6_3Fin.map_finish_of N17_2Rev.continuous_exchange, hc.2.1, N6_3.exchange_pole]
  · rw [N6_3Fin.map_trace_of N17_2Rev.continuous_exchange]
    rintro _ ⟨z, hz, rfl⟩
    exact N3_2.mapsTo_exchange (hc.2.2 hz)

theorem meet_of {A p f : Curve} (hA : landed A)
    (hp : p.finish = pt 0 ∧ Once p (pt 0) ∧ p.start = pole ∧ p.trace ⊆ closure half)
    (hf : f.start = pole ∧ f.finish = pt 0 ∧ f.trace ⊆ closure half) : Meet p (glue (A, f)) := by
  obtain ⟨u1, -, u3, u4, u5⟩ := undo_facts (a := (A, A)) hA
  refine ⟨hp.1, ?_, hp.2.1, hp.2.2.1, ?_, hp.2.2.2, ?_⟩
  · rw [glue_undo hA hf.2.2 A, N6_4Fin.start_map_on hf.2.2 u1, hf.1, u5]
  · rw [glue_undo hA hf.2.2 A, N6_4Fin.finish_map_on hf.2.2 u1, hf.2.1, u4]
  · rw [glue_trace hA hf.2.2 A]
    rintro _ ⟨z, hz, rfl⟩
    exact u3 (hf.2.2 hz)

/-- **The arms and the two parts.** -/
theorem split_data (hK : narrow K) : ∃ θ η : Kernel Curve Curve, ∃ _ : IsMarkovKernel θ, ∃ _ : IsMarkovKernel η,
    (∀ᵐ x ∂armsLaw K,
      independentPieces (θ x.1) {C | C.gap (escaping x.1) (alongRay .right)}
          (fun C => inChart C.chart (critical K)) ∧
        independentPieces (η x.2) {C | C.gap (wallB x.2) (alongRay .right)}
          fun C => inChart C.chart (critical K)) ∧
    (∃ α β : Curve → Curve, Measurable α ∧ Measurable β ∧ ∀ᵐ w ∂armsLaw K ⊗ₘ both θ η,
      Fit w.1.1 w.1.2 w.2.1 w.2.2 ∧ w.1.1 = α w.2.1 ∧ w.1.2 = β w.2.2) ∧
    stripCounter K = (armsLaw K ⊗ₘ both θ η).map path ∧
    ∃ ν : Measure (Curve × Curve), IsProbabilityMeasure ν ∧
      (armsLaw K ⊗ₘ both θ η).map (fun w => ((w.2.1, w.1.1), w.2.2)) = ν.prod (futLaw K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨θ, t1, t2, t3, t4⟩ := past_split hK
  obtain ⟨η, e1, e2, e3, e4⟩ := fut_split hK
  have pA := lawA hK
  have pB := lawB hK
  have pc := pair_comm (chordal (dual K) (outgoing (dual K))) (chordal (dual K) (endw (dual K) 1)) θ η
  change _ = (armsLaw K ⊗ₘ both θ η).map _ at pc
  change _ = pastLaw K at t2
  change _ = futLaw K at e2
  have pm : IsProbabilityMeasure (armsLaw K) := by unfold armsLaw; infer_instance
  set J₁ := chordal (dual K) (outgoing (dual K)) ⊗ₘ θ
  set J₂ := chordal (dual K) (endw (dual K) 1) ⊗ₘ η
  set M := armsLaw K ⊗ₘ both θ η with hM
  have hcrit : IsProbabilityMeasure (critical K) := N3_2.prob_adj hK0 _ _
  have hpast := past_prob hK
  have hfut := fut_prob hK
  have he : Measurable fun w : (Curve × Curve) × (Curve × Curve) => ((w.1.1, w.2.1), (w.1.2, w.2.2)) := by
    fun_prop
  -- the arms as functions of the parts
  obtain ⟨α, hα, hα'⟩ := exists_inverse (J := J₁) (p := PastOk) t4 fun a a' c h h' =>
    esc_inj h.1 h'.1 (by rw [front_unique h.2.2 h'.2.2])
  obtain ⟨β, hβ, hβ'⟩ := exists_inverse (J := J₂) (p := fun B f => Back B ∧ Front (wallB B) (alongRay .right) f)
    e4 fun a a' c h h' => wall_inj h.1 h'.1 (by rw [front_unique h.2 h'.2])
  have hαp : ∀ᵐ p ∂pastLaw K, PastOk (α p) p := by
    rw [← t2]
    refine AeFactor.ae_map_of_ae measurable_snd ?_
    filter_upwards [t4, hα'] with z h1 h2
    rw [← h2]; exact h1
  -- facts of the joint law
  have hfit : ∀ᵐ w ∂M, Fit w.1.1 w.1.2 w.2.1 w.2.2 ∧ w.1.1 = α w.2.1 ∧ w.1.2 = β w.2.2 := by
    have p1 := past_ends hK
    rw [← t2] at p1
    have p2 := fut_ends hK
    rw [← e2] at p2
    have h1 : ∀ᵐ z ∂J₁.prod J₂, (PastOk z.1.1 z.1.2 ∧ z.1.1 = α z.1.2 ∧ (z.1.2.finish = pt 0 ∧
        Once z.1.2 (pt 0) ∧ z.1.2.start = pole ∧ z.1.2.trace ⊆ closure half)) ∧
        ((Back z.2.1 ∧ Front (wallB z.2.1) (alongRay .right) z.2.2) ∧ z.2.1 = β z.2.2 ∧
          (z.2.2.start = pole ∧ z.2.2.finish = pt 0 ∧ z.2.2.trace ⊆ closure half)) :=
      (Measure.quasiMeasurePreserving_fst.ae (t4.and (hα'.and (ae_of_ae_map measurable_snd.aemeasurable p1)))).and
        (Measure.quasiMeasurePreserving_snd.ae (e4.and (hβ'.and (ae_of_ae_map measurable_snd.aemeasurable p2))))
    rw [pc] at h1
    have h2 : ∀ᵐ w ∂M, Shape (w.1.1, inread w.1) w.1.2 ∧ landed (reflectArms (w.1.1, inread w.1)).1 := by
      have h3 : M.map Prod.fst = armsLaw K := Measure.fst_compProd _ _
      have h4 : ∀ᵐ z ∂armsLaw K, Shape (z.1, inread z) z.2 ∧ landed (reflectArms (z.1, inread z)).1 := pair_ae hK
      rw [← h3] at h4
      exact ae_of_ae_map measurable_fst.aemeasurable h4
    filter_upwards [ae_of_ae_map he.aemeasurable h1, h2] with w h3 h4
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, b3, b4⟩ := h3
    exact ⟨⟨h4.1, h4.2, b1, a1, b2, b4.2.2, meet_of a1.1 a3 b4⟩, a2, b3⟩
  have hsnd : M.map Prod.snd = (pastLaw K).prod (futLaw K) := by
    rw [← t2, ← e2, Measure.map_prod_map _ _ measurable_snd measurable_snd, pc,
      Measure.map_map (measurable_snd.prodMap measurable_snd) he]
    rfl
  refine ⟨θ, η, t1, e1, ?_, ⟨α, β, hα, hβ, hfit⟩, ?_, J₁.map Prod.swap, ?_, ?_⟩
  · exact (Measure.quasiMeasurePreserving_fst.ae t3).and (Measure.quasiMeasurePreserving_snd.ae e3)
  · obtain ⟨c1, c2⟩ := cut_law hK hα hαp
    have hgg : Measurable fun z : Curve × Curve => (z.1, glue (α z.1, z.2)) :=
      measurable_fst.prodMk (measurable_glue.comp ((hα.comp measurable_fst).prodMk measurable_snd))
    have hj : Measurable fun z : Curve × Curve => z.1.join z.2 := CurveMeas.measurable_join
    have h1 : stripCounter K = ((critical K).map parts).map fun z => z.1.join z.2 := by
      rw [AEMeasurable.map_map_of_aemeasurable hj.aemeasurable c1, stripCounter, tn_eq]
      refine Measure.map_congr ?_
      filter_upwards [crit_facts hK] with c hc
      exact (cut_facts hc).2
    rw [h1, c2, ← hsnd, Measure.map_map hj hgg, Measure.map_map (hj.comp hgg) measurable_snd]
    refine Measure.map_congr ?_
    filter_upwards [hfit] with w hw
    show w.2.1.join (glue (α w.2.1, w.2.2)) = w.2.1.join (glue (w.1.1, w.2.2))
    rw [← hw.2.1]
  · exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  · rw [← e2, Measure.map_prod_map _ _ measurable_swap measurable_snd, pc,
      Measure.map_map (measurable_swap.prodMap measurable_snd) he]
    rfl

end IGBlueprint.Lib.N17_1Fin
