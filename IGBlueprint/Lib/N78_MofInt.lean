import IGBlueprint.Lib.N78_MofPsi

/-!
# Node 78.1, `OneField`: the field side as an integral over the chords

`same_int`: both seeds in one lens (one field). `two_int`: the seeds in two lenses (independent fields).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N64_3Fin (Good stem_closed)

attribute [-instance] curveTopology

variable {p : PairParameters} {j n : Bool} {θ₁ θ₂ : ℝ} {z₁ z₂ : ℂ} {l₁ l₂ : Lens} {B : Set (Curve × Curve × Curve × Curve)}

/-- **One field.** -/
theorem same_int (hp : p.good) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) (hl₁ : ContinuousOn l₁.chart (closure half)) (hl₂ : ContinuousOn l₂.chart (closure half))
    (hB : MeasurableSet B) :
    AEMeasurable (fun c => Psi p.q (movingWord p j) θ₁ θ₂ z₁ z₂ n l₁ l₂ B (c, c)) (chordal p.q (movingWord p j)) ∧
    (((movingWord p j).field p.q).map fun h => (h, h)) (Fld2 p.q (movingWord p j) θ₁ θ₂ z₁ z₂ n l₁ l₂ B) =
      ∫⁻ c, Psi p.q (movingWord p j) θ₁ θ₂ z₁ z₂ n l₁ l₂ B (c, c) ∂chordal p.q (movingWord p j) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  obtain ⟨κ, hκ, hν, hχ, hc⟩ := exists_ker hp j
  have hGm : Measurable (graphPath p.q (movingWord p j)) := (N78_Mpk.given_chord ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal hw)).1
  set w := movingWord p j with hwd
  set χ := chordal p.q w
  have hd : Measurable fun h : HField => (h, h) := measurable_id.prodMk measurable_id
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have he : MeasurableEmbedding fun h : HField => (h, h) := hd.measurableEmbedding fun a b h => congrArg Prod.fst h
  have hD : NullMeasurableSet (Fld2 p.q w θ₁ θ₂ z₁ z₂ n l₁ l₂ B) ((w.field p.q).map fun h => (h, h)) :=
    null_fld hk hGm hz₁ hz₂ hl₁ hl₂ hB (by rw [Measure.map_map measurable_fst hd]; exact Measure.map_id)
      (by rw [Measure.map_map measurable_snd hd]; exact Measure.map_id)
  have hG₁ := (N78_Mpk.seed_good hk w hz₁ θ₁).1
  have hG₂ := (N78_Mpk.seed_good hk w hz₂ θ₂).1
  rw [hν] at hG₁ hG₂
  rw [hν, diag_mix hd] at hD ⊢
  obtain ⟨m1, m2, -⟩ := mix _ hD
  have key : ∀ᵐ c ∂χ, (κ.map fun h => (h, h)) c (Fld2 p.q w θ₁ θ₂ z₁ z₂ n l₁ l₂ B) = Psi p.q w θ₁ θ₂ z₁ z₂ n l₁ l₂ B (c, c) := by
    filter_upwards [hc, Measure.ae_ae_of_ae_comp hG₁, Measure.ae_ae_of_ae_comp hG₂, ae_pocket hp j hz₁, ae_pocket hp j hz₂] with c ⟨a1, a2⟩ a3 a4 a5 a6
    rw [Kernel.map_apply _ hd]
    have : IsProbabilityMeasure ((κ c).map fun h => (h, h)) := (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 inferInstance
    refine fibre_eval hl₁ hl₂ hB (he.ae_map_iff.2 a1) (he.ae_map_iff.2 a1) (he.ae_map_iff.2 ?_) a5 a6 fun c1 c2 => ?_
    · filter_upwards [a3, a4] with h b1 b2 using ⟨stp_closed hz₁ b1, stp_closed hz₂ b2⟩
    · obtain ⟨Z, y1, y2, y3⟩ := N78_Mpk.fibre_two hk hw hz₁ hz₂ a2 a3 a4 a5 a6 (dom_ne a5 a6 c1.2 c2.2)
      have hm : Measurable fun h : HField × HField => Z h.1 := y1.comp measurable_fst
      refine ⟨fun h => Z h.1, hm, he.ae_map_iff.2 ?_, ?_⟩
      · filter_upwards [y2, a1] with h b1 b2
        show ((seedCurve p.q w z₁ θ₁ h).through (graphPath p.q w h).trace, (seedCurve p.q w z₂ θ₂ h).through (graphPath p.q w h).trace) = Z h
        rw [b2]; exact b1
      · rw [Measure.map_map hm hd]
        exact y3
  exact ⟨m1.congr key, m2.trans (lintegral_congr_ae key)⟩

/-- **Two independent fields.** -/
theorem two_int (hp : p.good) (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) (hl₁ : ContinuousOn l₁.chart (closure half)) (hl₂ : ContinuousOn l₂.chart (closure half))
    (hB : MeasurableSet B) :
    AEMeasurable (Psi p.q (movingWord p j) θ₁ θ₂ z₁ z₂ n l₁ l₂ B) ((chordal p.q (movingWord p j)).prod (chordal p.q (movingWord p j))) ∧
    (((movingWord p j).field p.q).prod ((movingWord p j).field p.q)) (Fld2 p.q (movingWord p j) θ₁ θ₂ z₁ z₂ n l₁ l₂ B) =
      ∫⁻ x, Psi p.q (movingWord p j) θ₁ θ₂ z₁ z₂ n l₁ l₂ B x ∂(chordal p.q (movingWord p j)).prod (chordal p.q (movingWord p j)) := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  obtain ⟨κ, hκ, hν, hχ, hc⟩ := exists_ker hp j
  have hGm : Measurable (graphPath p.q (movingWord p j)) := (N78_Mpk.given_chord ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal hw)).1
  have := N7_1F.isProb_word p.q (movingWord p j)
  set w := movingWord p j with hwd
  set χ := chordal p.q w
  have hD : NullMeasurableSet (Fld2 p.q w θ₁ θ₂ z₁ z₂ n l₁ l₂ B) ((w.field p.q).prod (w.field p.q)) :=
    null_fld hk hGm hz₁ hz₂ hl₁ hl₂ hB (by rw [Measure.map_fst_prod, measure_univ, one_smul]) (by rw [Measure.map_snd_prod, measure_univ, one_smul])
  have hG₁ := (N78_Mpk.seed_good hk w hz₁ θ₁).1
  have hG₂ := (N78_Mpk.seed_good hk w hz₂ θ₂).1
  rw [hν] at hG₁ hG₂
  rw [hν, prod_mix] at hD ⊢
  obtain ⟨m1, m2, -⟩ := mix _ hD
  have q1 : ∀ {q : Curve → Prop}, (∀ᵐ c ∂χ, q c) → ∀ᵐ x ∂χ.prod χ, q x.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  have q2 : ∀ {q : Curve → Prop}, (∀ᵐ c ∂χ, q c) → ∀ᵐ x ∂χ.prod χ, q x.2 := fun h => Measure.quasiMeasurePreserving_snd.ae h
  have key : ∀ᵐ x ∂χ.prod χ, (κ ∥ₖ κ) x (Fld2 p.q w θ₁ θ₂ z₁ z₂ n l₁ l₂ B) = Psi p.q w θ₁ θ₂ z₁ z₂ n l₁ l₂ B x := by
    filter_upwards [q1 hc, q2 hc, q1 (Measure.ae_ae_of_ae_comp hG₁), q2 (Measure.ae_ae_of_ae_comp hG₂), q1 (ae_pocket hp j hz₁), q2 (ae_pocket hp j hz₂)]
      with ⟨c, c'⟩ ⟨a1, a2⟩ ⟨a1', a2'⟩ a3 a4 a5 a6
    rw [Kernel.parallelComp_apply]
    have r1 : ∀ {q : HField → Prop}, (∀ᵐ h ∂κ c, q h) → ∀ᵐ x ∂(κ c).prod (κ c'), q x.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
    have r2 : ∀ {q : HField → Prop}, (∀ᵐ h ∂κ c', q h) → ∀ᵐ x ∂(κ c).prod (κ c'), q x.2 := fun h => Measure.quasiMeasurePreserving_snd.ae h
    refine fibre_eval hl₁ hl₂ hB (r1 a1) (r2 a1') ?_ a5 a6 fun _ _ => ?_
    · filter_upwards [r1 a3, r2 a4] with h b1 b2 using ⟨stp_closed hz₁ b1, stp_closed hz₂ b2⟩
    · obtain ⟨x1, Y1, x2, x3, x4⟩ := N78_Mpk.fibre hk hw hz₁ a2 a3 a5
      obtain ⟨y1, Y2, y2, y3, y4⟩ := N78_Mpk.fibre hk hw hz₂ a2' a4 a6
      refine ⟨Prod.map (fun h => Y1 ((pocketOf c z₁).inPocket p.q h)) (fun h => Y2 ((pocketOf c' z₂).inPocket p.q h)), (x2.comp x1).prodMap (y2.comp y1), ?_, ?_⟩
      · filter_upwards [r1 x3, r2 y3, r1 a1, r2 a1'] with h b1 b2 b3 b4
        refine Prod.ext ?_ ?_
        · show (seedCurve p.q w z₁ θ₁ h.1).through (graphPath p.q w h.1).trace = _
          rw [b3]; exact b1
        · show (seedCurve p.q w z₂ θ₂ h.2).through (graphPath p.q w h.2).trace = _
          rw [b4]; exact b2
      · rw [← x4, ← y4]
        exact (Measure.map_prod_map _ _ (x2.comp x1) (y2.comp y1)).symm
  exact ⟨m1.congr key, m2.trans (lintegral_congr_ae key)⟩

end IGBlueprint.Lib.N78_Mof
