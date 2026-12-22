import IGBlueprint.Lib.N6_4FinSpec

/-!
# Node 6.4: one law for two special disks

`exists_common`: there is a probability measure on curves which is absolutely continuous with respect
to the physical arm laws of both special disks. It is the law of a chord in the lens.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE N6_6Region N5_3Fin

variable {σ : Side} {c d : Curve} {p q : Pocket} {a b u v α β α' β' k : ℝ}

theorem sw_left (σ : Side) (w : Word) (r : ℝ) : (sw σ w).cum .left r = w.cum σ r := by
  cases σ
  · rfl
  · exact N5_4.cum_swap w .left r

theorem sw_right (σ : Side) (w : Word) (r : ℝ) : (sw σ w).cum .right r = w.cum σ.opp r := by
  cases σ
  · rfl
  · exact N5_4.cum_swap w .right r

theorem sw_legal {w : Word} (hw : w.legal) (σ : Side) : (sw σ w).legal := by
  refine ⟨sw_ordered hw.1 σ, fun s r hr => ?_⟩
  cases s
  · rw [sw_left]; exact hw.2 _ r hr
  · rw [sw_right]; exact hw.2 _ r hr

/-- Reading a chord through the reflection and then a chart. -/
theorem side_chart (hk : 0 < k) {r : SphereMap} (hr : ContinuousOn r (closure half)) {u : Word}
    (hu : u.ordered) (σ : Side) :
    (chordal k u).map (mapM (r ∘ fl σ)) = inChart r (chordal k (sw σ u)) := by
  have h1 : ∀ᵐ c ∂chordal k u, c.trace ⊆ closure half := N3_2.ae_trace hk hu
  have h2 : ∀ᵐ c ∂chordal k (sw σ u), c.trace ⊆ closure half := N3_2.ae_trace hk (sw_ordered hu σ)
  have m1 := N17_2Chart.aemeasurable_map cpt_half hr h2
  have m2 := N17_2Chart.aemeasurable_map cpt_half (fl_cont σ).continuousOn h1
  unfold inChart
  rw [chordal_sw hk hu σ] at m1 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable m1 m2]
  refine Measure.map_congr ?_
  filter_upwards [h1] with c hc
  rw [mapM_eq hc]
  exact (N17_2Chart.map_map cpt_half cpt_half hc (fl_cont σ).continuousOn (fl_closed σ) hr).symm

theorem ray_of_fl (σ : Side) {x : ℝ} (hx : x ∈ σ.ray) :
    -σ.sign * x < 0 ∧ -σ.sign * (-σ.sign * x) = x := by
  have hx' : 0 < σ.sign * x := hx
  cases σ <;> simp only [Side.sign] at hx' ⊢ <;> constructor <;> linarith

theorem exists_common (hk : flowing k) (hL : LaunchClause k) (hC : CorrClause k)
    (h : Cleft σ c d α β α' β') (m : Mid c d α β α' β' a b u v)
    (hp : p.ofChord c) (hs : p.side = σ) (hf : p.first = α) (hl : p.last = β)
    (hq : q.ofChord d) (hqs : q.side = σ) (hf' : q.first = α') (hl' : q.last = β')
    {w V V' : Word} {b₀ : ℝ} (hb : -2 < b₀) (hV : p.readsWord w V b₀) (hVl : V.legal)
    (hV' : q.readsWord w V' b₀) :
    ∃ ν : Measure Curve, IsProbabilityMeasure ν ∧ ν ≪ inChart p.chart (chordal k V) ∧
      ν ≪ inChart q.chart (chordal k V') := by
  obtain ⟨L, F, a₁, q₁, IL, IF, key⟩ := exists_trans h m hp hs hf hl hq hqs hf' hl'
  have hopp : ∀ r, 0 ≤ r → V.cum σ.opp r = b₀ := by rw [← hs]; exact hV.2.1
  obtain ⟨l, hll, hlc, hcum⟩ := exists_pull (β := b₀) IL (sw_legal hVl σ) fun r hr => by
    rw [sw_right]; exact hopp r hr
  have hla := legal_wa hll IL.apos IL.ab hb hlc
  have hoL : (wb L l b₀).ordered := ordered_wb IL hll
  have hoF : (wb F l b₀).ordered := ordered_wb IF hll
  set P : SphereMap := p.chart ∘ fl σ with hP
  set Q : SphereMap := q.chart ∘ fl σ with hQ
  have hPc : ContinuousOn P (closure half) :=
    (chart_cont hp).comp (fl_cont σ).continuousOn (fl_closed σ)
  have hQc : ContinuousOn Q (closure half) :=
    (chart_cont hq).comp (fl_cont σ).continuousOn (fl_closed σ)
  have hPr : IsProbabilityMeasure (chordal k (wa l b₀ a₁ q₁)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hla.1
  have htr : ∀ᵐ c ∂chordal k (wa l b₀ a₁ q₁), c.trace ⊆ closure half := N3_2.ae_trace hk.1 hla.1
  have mL := N17_2Chart.aemeasurable_map cpt_half IL.cont htr
  have mF := N17_2Chart.aemeasurable_map cpt_half IF.cont htr
  have MP := measurable_mapM hPc
  have MQ := measurable_mapM hQc
  -- the two readings
  have e1 : (chordal k (wb L l b₀)).map (mapM P) = inChart p.chart (chordal k V) := by
    rw [hP, side_chart hk.1 (chart_cont hp) hoL σ,
      N14_1.chordal_eq_of_cum hk.1 (sw_ordered hoL σ) hVl.1 fun s r hr => ?_]
    have h1 : ∀ t, (sw σ (wb L l b₀)).cum t r = V.cum t r := by
      have h2 : (sw σ (wb L l b₀)).cum σ r = V.cum σ r := by
        rw [sw_cum, hcum _ r hr, sw_left]
      have h3 : (sw σ (wb L l b₀)).cum σ.opp r = V.cum σ.opp r := by
        rw [sw_cum_opp, hcum _ r hr, sw_right]
      intro t
      cases σ <;> cases t
      exacts [h2, h3, h3, h2]
    exact h1 s
  have hread : q.readsWord w (sw σ (wb F l b₀)) b₀ := by
    refine ⟨sw_ordered hoF σ, fun r hr => ?_, fun x hx => ?_⟩
    · rw [hqs, sw_cum_opp]
      exact one_right _ r hr
    rw [hqs] at hx ⊢
    obtain ⟨hy, hyx⟩ := ray_of_fl σ hx
    obtain ⟨z, hz, he⟩ := Moved.rl_onto IF le_rfl (show -σ.sign * x < rl F 0 by rwa [rl_zero IF])
    have hzL : rl L z < 0 := by
      rw [← rl_zero IL]
      exact rl_mono IL (show z < a₁ from hz.trans IL.apos) IL.apos hz
    have hza : z ∉ Icc a₁ q₁ := fun h' => by linarith [h'.1, IL.apos]
    have hray : -σ.sign * rl L z ∈ p.side.ray := fl_ray' hs hzL
    have h1 := key (realPt z) (realPt_mem z)
    rw [rl_spec IF hza, rl_spec IL hza, fl_real, fl_real, he, hyx] at h1
    have h2 : q.atReal x = p.atReal (-σ.sign * rl L z) := by
      unfold Pocket.atReal
      rw [h1]
    have h3 := hV.2.2 _ hray
    rw [abs_fl, hs] at h3
    rw [sw_cum, ← hyx, abs_fl, ← he, wb_left IF hll hz.le, ← wb_left IL hll hz.le,
      hcum _ _ (abs_nonneg _), sw_left, h3, he, hyx]
    show w.cum p.side _ = w.cum q.side _
    rw [hs, hqs, h2]
  have e2 : (chordal k (wb F l b₀)).map (mapM Q) = inChart q.chart (chordal k V') := by
    rw [hQ, side_chart hk.1 (chart_cont hq) hoF σ,
      N14_1.chordal_eq_of_cum hk.1 (sw_ordered hoF σ) hV'.1 fun s r hr =>
        read_unique hread hV' (fun _ _ => rfl) s hr]
  -- one law, read twice
  have e3 : ((chordal k (wa l b₀ a₁ q₁)).map fun c => c.map L).map (mapM P) =
      ((chordal k (wa l b₀ a₁ q₁)).map fun c => c.map F).map (mapM Q) := by
    rw [AEMeasurable.map_map_of_aemeasurable MP.aemeasurable mL,
      AEMeasurable.map_map_of_aemeasurable MQ.aemeasurable mF]
    refine Measure.map_congr ?_
    filter_upwards [htr] with c hc
    have s1 : (c.map L).trace ⊆ closure half := by
      rw [trace_map_on cpt_half hc IL.cont]
      rintro _ ⟨x, hx, rfl⟩
      exact IL.mapsCl (hc hx)
    have s2 : (c.map F).trace ⊆ closure half := by
      rw [trace_map_on cpt_half hc IF.cont]
      rintro _ ⟨x, hx, rfl⟩
      exact IF.mapsCl (hc hx)
    show mapM P (c.map L) = mapM Q (c.map F)
    rw [mapM_eq s1, mapM_eq s2, N17_2Chart.map_map cpt_half cpt_half hc IL.cont IL.mapsCl hPc,
      N17_2Chart.map_map cpt_half cpt_half hc IF.cont IF.mapsCl hQc]
    exact N17_2Chart.map_congr hc fun x hx => (key x hx).symm
  refine ⟨((chordal k (wa l b₀ a₁ q₁)).map fun c => c.map L).map (mapM P), ?_, ?_, ?_⟩
  · have := (Measure.isProbabilityMeasure_map_iff mL).2 hPr
    exact (Measure.isProbabilityMeasure_map_iff MP.aemeasurable).2 this
  · rw [← e1]
    exact (chart_ac hL hC hk IL hll hb hlc).map MP
  · rw [e3, ← e2]
    exact (chart_ac hL hC hk IF hll hb hlc).map MQ

end IGBlueprint.Lib.N6_4Fin
