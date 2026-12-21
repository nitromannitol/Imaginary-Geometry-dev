import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1CommonObservation
import IGBlueprint.Lib.N14_1ConditionalRead
import IGBlueprint.S04Local

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- Forming the constant-ray word and adding the two outside increments
commute at the level of the exact marked boundary data. -/
theorem initial_more_data (w : Word) (a b k : ℝ) :
    let v := Word.adjacent (w.cum .left 0) (w.cum .right 0)
    let u := Word.adjacent ((w.more a b).cum .left 0) ((w.more a b).cum .right 0)
    u.marks = (v.more a b).marks ∧ u.heights k = (v.more a b).heights k := by
  intro v u
  have hv : v.ordered := N3_2.ordered_adj _ _
  have hu : u.ordered := N3_2.ordered_adj _ _
  refine ⟨?_,heights_eq_of_cum hu (ordered_more' hv a b) ?_⟩
  · rw [marks_more_eq,show v.marks = {0} from N6_3Nest.adj_marks _ _]
    exact N6_3Nest.adj_marks _ _
  · intro s r hr
    cases s
    · rw [show u.cum .left r = (w.more a b).cum .left 0 from N7_1.cum_adj_left _ _ hr,
        cum_more' v a b .left hr,cum_more' w a b .left le_rfl]
      rw [show v.cum .left r = w.cum .left 0 from N7_1.cum_adj_left _ _ hr]
    · rw [show u.cum .right r = (w.more a b).cum .right 0 from N7_1.cum_adj_right _ _ hr,
        cum_more' v a b .right hr,cum_more' w a b .right le_rfl]
      rw [show v.cum .right r = w.cum .right 0 from N7_1.cum_adj_right _ _ hr]

/-- A single deterministic cap works simultaneously for the two actual
marginal words and for their corresponding constant-ray extensions. -/
theorem exists_initial_pair_matching_launch {w : Word} (hw : w.legal) (k : ℝ) :
    let v := Word.adjacent (w.cum .left 0) (w.cum .right 0)
    ∃ ρ > 0, let N := N6_3Nest.semiNest ρ
      N.valid ∧
      (N37_3.idLaunch (w.more 0 2)).valid N ∧ (N37_3.idLaunch (v.more 0 2)).valid N ∧
      (N37_3.idLaunch (w.more 2 0)).valid N ∧ (N37_3.idLaunch (v.more 2 0)).valid N ∧
      (N37_3.idLaunch (w.more 0 2)).matchesOn N k (N37_3.idLaunch (v.more 0 2)) ∧
      (N37_3.idLaunch (w.more 2 0)).matchesOn N k (N37_3.idLaunch (v.more 2 0)) := by
  intro v
  have hv : v.legal := N7_1.legal_adj (hw.2 .left 0 le_rfl) (hw.2 .right 0 le_rfl)
  have hwL := legal_more' hw le_rfl zero_le_two
  have hwR := legal_more' hw zero_le_two le_rfl
  have hvL := legal_more' hv le_rfl zero_le_two
  have hvR := legal_more' hv zero_le_two le_rfl
  obtain ⟨δ₁,hδ₁,hmatch₁⟩ := exists_initial_word_match hwL.1 k
  obtain ⟨δ₂,hδ₂,hmatch₂⟩ := exists_initial_word_match hwR.1 k
  let ρ := min δ₁ δ₂ / 4
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hρ : 0 < ρ := by positivity
  let N := N6_3Nest.semiNest ρ
  have hN : N.valid := N6_3Nest.semiNest_valid hρ
  refine ⟨ρ,hρ,hN,N37_3.idLaunch_valid hN (N5_2.ready_of_legal hwL),
    N37_3.idLaunch_valid hN (N5_2.ready_of_legal hvL),N37_3.idLaunch_valid hN (N5_2.ready_of_legal hwR),
    N37_3.idLaunch_valid hN (N5_2.ready_of_legal hvR),?_,?_⟩
  · intro x hx
    have hsmall : 3*ρ < δ₁ := by dsimp [ρ]; linarith [min_le_left δ₁ δ₂]
    change x ∈ Ioo (-(3*ρ)) (3*ρ) at hx
    obtain ⟨hm,hh⟩ := hmatch₁ x ⟨by linarith [hx.1],by linarith [hx.2]⟩
    obtain ⟨he,he'⟩ := initial_more_data w 0 2 k
    change (x ∈ (w.more 0 2).marks ↔ x ∈ (v.more 0 2).marks) ∧
      (∃ a, Tendsto (fun _ : ℂ => 0) (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 a) ∧
        Tendsto (fun _ : ℂ => 0) (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 a)) ∧
      (x ∉ (w.more 0 2).marks → (w.more 0 2).heights k x = (v.more 0 2).heights k x)
    rw [he] at hm
    rw [he'] at hh
    exact ⟨hm,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,hh⟩
  · intro x hx
    have hsmall : 3*ρ < δ₂ := by dsimp [ρ]; linarith [min_le_right δ₁ δ₂]
    change x ∈ Ioo (-(3*ρ)) (3*ρ) at hx
    obtain ⟨hm,hh⟩ := hmatch₂ x ⟨by linarith [hx.1],by linarith [hx.2]⟩
    obtain ⟨he,he'⟩ := initial_more_data w 2 0 k
    change (x ∈ (w.more 2 0).marks ↔ x ∈ (v.more 2 0).marks) ∧
      (∃ a, Tendsto (fun _ : ℂ => 0) (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 a) ∧
        Tendsto (fun _ : ℂ => 0) (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 a)) ∧
      (x ∉ (w.more 2 0).marks → (w.more 2 0).heights k x = (v.more 2 0).heights k x)
    rw [he] at hm
    rw [he'] at hh
    exact ⟨hm,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,hh⟩

/-- An identity-launch experiment has exactly the observed field marginal
of the original chordal coupling. -/
theorem identity_launch_field_marginal {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k)
    {w : Word} (hw : w.ready) :
    ((N37_3.idLaunch w).experiment N k).map Prod.snd =
      (w.field k).map (restrictField N.middle.inside) := by
  let A := N37_3.idLaunch w
  let T := fun z : Curve × HField => (z.1.through N.inner.edge.trace,restrictField N.middle.inside z.2)
  have hT : Measurable T :=
    ((N37_3.measurable_through (N37_3.isCompact_trace _).isClosed).comp measurable_fst).prodMk
      ((N25_2.measurable_restrictField (N37_3.inside_le_hWin hN.2.1)).comp measurable_snd)
  have hAE : ∀ᵐ z ∂paired k w, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := by
    refine ae_of_ae_map (μ := paired k w) measurable_fst.aemeasurable
      (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half) ?_
    rw [N15_6.paired_fst hk hw.1]
    have hstart := N4_3Start.ae_start hk hw.1 (PathMeasurable.aemeasurable_path hk hw.1)
    simpa only [realPt,Complex.ofReal_zero] using hstart.and (N3_2.ae_trace hk hw.1)
  have he : A.experiment N k = (paired k w).map T := by
    unfold Launch.experiment
    refine Measure.map_congr ?_
    filter_upwards [hAE] with z hz
    exact Prod.ext (N37_3.segment_id hN w hz.1 hz.2) (N37_3.localField_id hN k w z.2)
  rw [he,Measure.map_map measurable_snd hT,← N37_3.paired_snd hk hw.1,
    Measure.map_map (N25_2.measurable_restrictField (N37_3.inside_le_hWin hN.2.1)) measurable_snd]
  rfl

/-- Within the matched cap, the two full-field laws have equivalent
restrictions. This is the field marginal of the frozen comparison theorem. -/
theorem identity_launch_field_equiv {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k)
    {w v : Word} (hw : w.ready) (hv : v.ready)
    (hmatch : (N37_3.idLaunch w).matchesOn N k (N37_3.idLaunch v)) :
    Equivalent ((w.field k).map (restrictField N.middle.inside))
      ((v.field k).map (restrictField N.middle.inside)) := by
  have h := ((n4_1 k hk).1 N _ _ hN (N37_3.idLaunch_valid hN hw)
    (N37_3.idLaunch_valid hN hv) hmatch).1
  rw [← identity_launch_field_marginal hN hk hw,← identity_launch_field_marginal hN hk hv]
  exact ⟨h.1.map measurable_snd,h.2.map measurable_snd⟩

end IGBlueprint.Lib.N14_1
