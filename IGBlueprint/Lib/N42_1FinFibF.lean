import IGBlueprint.Lib.N42_1FinOff
import IGBlueprint.Lib.N42_1FinPart
import IGBlueprint.Lib.N42_1FinSampler
import IGBlueprint.Lib.N15_6

/-!
# Node 42.1: an active step for a fixed state

`FibOK κ k b u S`: under `κ` the field has the Gaussian characters of the domain off the past of the
state `S`, and the current field has the law of the current word. For a turn with an active piece:
the pair (strand, field) has the coupled law (`strand_law`), the strand is almost surely good
(`ae_good_strand`), and the characters given the record of the strand are those of the next state
(`flow_char`, `flow_field`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L

structure FibOK (κ : Measure HField) (k : ℝ) (b : Steps) (u : BoundaryPlan) (S : Skel) : Prop where
  sst : SSt k b u S
  gauss : GaussOn κ (offC S.q) id
  field : S.done = false → κ.map (fun h => shift (S.fld h) (S.l * chi k)) = S.w.field k

variable {κ : Measure HField} [IsProbabilityMeasure κ] {k : ℝ} {b : Steps} {u : BoundaryPlan} {S : Skel}
  {i : BoundaryTurn}

/-- The current field with the height of the turn. -/
def Skel.src (S : Skel) (k : ℝ) (i : BoundaryTurn) (h : HField) : HField := shift (S.fld h) (i.θ * chi k)

theorem SSt.conf (hS : SSt k b u S) (hd : S.done = false) :
    Fit k b u S.f S.q S.w S.l ∧ Hol S.f ∧ Conf (localCoord S.f) := by
  obtain ⟨h1, h2⟩ := hS.st.live hd
  exact ⟨h1, h2, h1.geo.conf h2⟩

theorem SSt.meas_fld (hS : SSt k b u S) (hd : S.done = false) : Measurable S.fld :=
  (hS.conf hd).2.2.meas_pull hS.cont

theorem SSt.meas_src (hS : SSt k b u S) (hd : S.done = false) (i : BoundaryTurn) :
    Measurable (S.src k i) := (measurable_shift _).comp (hS.meas_fld hd)

theorem SSt.meas_strand (hS : SSt k b u S) (hd : S.done = false) (i : BoundaryTurn) :
    Measurable (S.strand k i) :=
  sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk (hS.meas_src hd i)))

/-- A field with the law of a word field is Gaussian on the half-plane. -/
theorem gaussOn_of_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → HField}
    {w : Word} (hY : Measurable Y) (h4 : P.map Y = w.field k) : GaussOn P IGBlueprint.H Y := fun ρ => by
  have h5 := char_of_map hY h4 ρ
  have h6 : ∀ t : ℝ, ∫ ω, cis (t * Y ω ρ) ∂P =
      charGaussian (t * ∫ z, w.mean k z * ρ z) (t ^ 2 * gc IGBlueprint.H ρ ρ) := fun t => by
    have h7 := char_of_map hY h4 (t • ρ)
    simp only [map_smul, smul_eq_mul] at h7
    rw [h7, GaussOn.gc_smul (V := IGBlueprint.H) QuantumZipper.isOpen_H subset_rfl]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * (t * ρ z) = _
    ring
  have h8 : ∫ ω, Y ω ρ ∂P = _ := mean_of_char' ((LQGMetric.measurable_distOn_apply ρ).comp hY).aemeasurable
    (cov_nonneg QuantumZipper.isOpen_H subset_rfl ρ) h6
  rw [h5, h8]

/-- **The strand and the field of a turn have the coupled law.** -/
theorem strand_law (hk : flowing k) (hF : FibOK κ k b u S) (hd : S.done = false)
    (hr : (S.turn k i).ready) : κ.map (fun h => (S.strand k i h, S.src k i h)) = coupled k (S.turn k i) := by
  have hm := hF.sst.meas_fld hd
  have h1 : κ.map (S.src k i) = (S.turn k i).field k := by
    have h2 := map_turn hk.1 ((measurable_shift _).comp hm) (hF.field hd) (i.θ - S.l)
    have h2' : κ.map (fun h => shift (shift (S.fld h) (S.l * chi k)) ((i.θ - S.l) * chi k)) =
        (S.turn k i).field k := h2
    rw [← h2']
    congr 1
    funext h
    rw [N25_2Pin.shift_shift]
    unfold Skel.src
    congr 1
    ring
  have hG : Measurable fun g : HField => (sampleStage (k, S.turn k i, g), g) :=
    (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have h3 : κ.map (fun h => (S.strand k i h, S.src k i h)) =
      (κ.map (S.src k i)).map fun g => (sampleStage (k, S.turn k i, g), g) :=
    (Measure.map_map hG (hF.sst.meas_src hd i)).symm
  rw [h3, h1, ← N37_3.coupled_snd hk.1 hr.1, Measure.map_map hG measurable_snd]
  have h4 := sampler.2 k ⟨hk.1, hk.2.le⟩ _ hr
  have h5 : ((fun g : HField => (sampleStage (k, S.turn k i, g), g)) ∘ Prod.snd) =ᵐ[coupled k (S.turn k i)]
      id := by
    filter_upwards [h4] with p hp
    exact Prod.ext hp rfl
  rw [Measure.map_congr h5, Measure.map_id]

/-- **The strand is good.** -/
theorem ae_good_strand (hk : flowing k) (ha : b.permits k u) (hF : FibOK κ k b u S) (hd : S.done = false)
    (hi : i ∈ u) (hr : (S.turn k i).ready) : ∀ᵐ h ∂κ, Good k (S.turn k i) (S.strand k i h) := by
  have h1 := ae_good hk hr fun s x hx => (hF.sst.conf hd).1.crit hk.1 ha hi hx
  have h2 : κ.map (S.strand k i) = stageLaw k (S.turn k i) := by
    rw [← N15_6.coupled_fst hk.1 hr.1, ← strand_law hk hF hd hr,
      Measure.map_map measurable_fst ((hF.sst.meas_strand hd i).prodMk (hF.sst.meas_src hd i))]
    rfl
  rw [← h2] at h1
  exact ae_of_ae_map (hF.sst.meas_strand hd i).aemeasurable h1

omit [IsProbabilityMeasure κ] in
/-- The current field is read from the tests in the image of the chart. -/
theorem reads_src (hS : SSt k b u S) (hd : S.done = false) (i : BoundaryTurn) :
    Reads κ (localCoord S.f '' IGBlueprint.H) id (S.src k i) := by
  obtain ⟨-, -, hc⟩ := hS.conf hd
  have key : ∀ (φ : HTest) (h : HField), S.src k i h φ = h (hc.push φ) +
      ((∫ z, S.m z * φ z) + i.θ * chi k * mass φ) := fun φ h => by
    unfold Skel.src Skel.fld
    rw [N25_2Pin.shift_apply, hc.pull hS.cont]
    ring
  refine ⟨fun ψ hψ => ?_, fun ψ' => ⟨hc.push ψ', _, hc.push_sub ψ', Eventually.of_forall (key ψ')⟩⟩
  obtain ⟨φ, rfl⟩ := hc.push_surj ψ hψ
  refine ⟨φ, -((∫ z, S.m z * φ z) + i.θ * chi k * mass φ), Eventually.of_forall fun h => ?_⟩
  rw [key φ h]
  show h (hc.push φ) = _
  ring

theorem stageOff_open {v : Word} {a : Stage} (hr : Reg v a) {s : ℝ≥0∞} (hs : s ≤ a.life) :
    IsOpen (stageOff (cutStage a s)) := by
  obtain ⟨C, hC, h1⟩ := exists_closed_range hr.gen hr.cont hs
  unfold stageOff
  rw [← sdiff_self_inter, h1, sdiff_self_inter]
  exact QuantumZipper.isOpen_H.sdiff hC

/-- The domain off the past after an active piece. -/
theorem off_flow (hS : SSt k b u S) (hd : S.done = false) {a : Stage} (hk : flowing k)
    (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (hi : i ∈ u)
    (hg : StrandOK k (S.turn k i) a) (T : Stage → ℝ≥0∞) :
    offC (skFlow k S i (recT T a)).q = (offC S.q \ localCoord S.f '' IGBlueprint.H) ∪
      localCoord S.f '' stageOff (cutStage a (min (T a) a.life)) := by
  obtain ⟨hfit, -, -⟩ := hS.conf hd
  rw [recT_good hg]
  have hB : (cutStage a (min (T a) a.life)).life = min (T a) a.life := cutStage_life (min_le_right _ _)
  rcases eq_or_ne (min (T a) a.life) ⊤ with h | h
  · have hB2 : cutStage a (min (T a) a.life) = a := by
      unfold cutStage
      rw [ite_eq_left h]
    have hl : a.life = ⊤ := top_le_iff.1 (h ▸ min_le_right _ _)
    rw [skFlow_top (by rw [hB]; exact h)]
    simp only [hB2]
    rw [← path_off hg.reg.gen hl]
    exact hfit.geo.off_append (N4_1.trace_path_subset hg.reg.gen) (flow_path hk hfit hi hg hl).2.2
  · have hB2 : cutStage a (min (T a) a.life) = RootData.stopped a (min (T a) a.life).toNNReal := by
      unfold cutStage
      rw [ite_eq_right h]
    have hle : ((min (T a) a.life).toNNReal : ℝ≥0∞) ≤ a.life := by
      rw [ENNReal.coe_toNNReal h]
      exact min_le_right _ _
    rw [skFlow_fin (by rw [hB]; exact h)]
    simp only
    rw [hB]
    simp only [hB2]
    rw [segment_stopped, ← segment_off hg.reg]
    exact hfit.geo.off_append (hg.reg.pieceAll hk (turnW_ordered hfit.ord _) hg.pos hle).geo.sub
      (flow_fit hk hu hfit hi hg hle).2

/-- **The characters of the field given the record of the strand.** -/
theorem flow_char (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (ha : b.permits k u)
    (hF : FibOK κ k b u S) (hd : S.done = false) (hi : i ∈ u) (hr : (S.turn k i).ready)
    {T : Stage → ℝ≥0∞} (hT : OwnT T) (φ : HTest) :
    κ[fun h : HField => cis (h φ) | observed (recT T ∘ S.strand k i)] =ᵐ[κ]
      fun h => charGaussian (κ[fun h : HField => h φ | observed (recT T ∘ S.strand k i)] h)
        (gc (offC (skFlow k S i (recT T (S.strand k i h))).q) φ φ) := by
  obtain ⟨hfit, -, hc⟩ := hF.sst.conf hd
  have hgeo := hfit.geo
  have hgood := ae_good_strand hk ha hF hd hi hr
  have hl := strand_law hk hF hd hr
  have hY := hF.sst.meas_src hd i
  have hA := hF.sst.meas_strand hd i
  have hobs : observed (recT T ∘ S.strand k i) ≤ MeasurableSpace.comap (S.src k i) inferInstance := by
    have h1 : Measurable fun g : HField => recT T (sampleStage (k, S.turn k i, g)) :=
      (measurable_recT hT.meas).comp
        (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨_, h1 hB, rfl⟩
  have hsplit := hgeo.off_split
  have hU : IsOpen (localCoord S.f '' IGBlueprint.H) := hc.isOpen QuantumZipper.isOpen_H subset_rfl
  have hoff : ∀ h, Good k (S.turn k i) (S.strand k i h) →
      IsOpen (stageOff (cutStage (S.strand k i h) (min (T (S.strand k i h)) (S.strand k i h).life))) :=
    fun h hg => stageOff_open hg.ok.reg (min_le_right _ _)
  have h1 := char_part (𝓡 := observed (recT T ∘ S.strand k i)) (κ := κ) (h := id) (Y := S.src k i)
    (D := offC S.q \ localCoord S.f '' IGBlueprint.H) (U := localCoord S.f '' IGBlueprint.H)
    (W := fun h => localCoord S.f '' stageOff (cutStage (S.strand k i h)
      (min (T (S.strand k i h)) (S.strand k i h).life)))
    (by rw [← hsplit]; exact hF.gauss) measurable_id hY hgeo.rest_open hU disjoint_sdiff_left
    (by rw [← hsplit]; exact offC_sub _) (reads_src hF.sst hd i) hobs
    (by filter_upwards [hgood] with h hg; exact hc.isOpen (hoff h hg) sdiff_subset)
    (Eventually.of_forall fun h => image_mono sdiff_subset) ?_ φ
  · refine h1.trans ?_
    filter_upwards [hgood] with h hg
    rw [off_flow hF.sst hd hk hu hi hg.ok T]
    rfl
  · intro ψ hψ
    obtain ⟨χ, rfl⟩ := hc.push_surj ψ hψ
    have h2 := fib_char hk.1 hr hA hY hl hT χ
    have h4 : κ.map (S.src k i) = (S.turn k i).field k := by
      rw [← N37_3.coupled_snd hk.1 hr.1, ← hl, Measure.map_map measurable_snd (hA.prodMk hY)]
      rfl
    have hi2 : Integrable (fun h => S.src k i h χ) κ :=
      ((gaussOn_of_map hY h4).memLp hY QuantumZipper.isOpen_H subset_rfl χ).integrable one_le_two
    have key : ∀ h : HField, h (hc.push χ) = S.src k i h χ +
        -((∫ z, S.m z * χ z) + i.θ * chi k * mass χ) := fun h => by
      unfold Skel.src Skel.fld
      rw [N25_2Pin.shift_apply, hc.pull hF.sst.cont]
      ring
    have h3 := char_add_const (hobs.trans hY.comap_le) hi2 (-((∫ z, S.m z * χ z) + i.θ * chi k * mass χ)) h2
    simp only [← key] at h3
    refine EventuallyEq.trans h3 ?_
    filter_upwards [hgood] with h hg
    rw [hc.push_cov (hoff h hg) sdiff_subset, recT_eq T (regular_of hg.ok.reg hg.ok.pos),
      recCov_core (regular_of hg.ok.reg hg.ok.pos) (min_le_right _ _)]
    rfl

/-- The pullback commutes with a constant height. -/
theorem Conf.pull_shift {f : ℂ → ℂ} (hf : Conf f) {m : ℂ → ℝ} (hm : ContinuousOn m IGBlueprint.H)
    (g : HField) (c : ℝ) : pullAdd hWin f m (shift g c) = shift (pullAdd hWin f m g) c := by
  refine N25_2Pin.fld_ext fun φ => ?_
  have h1 : mass (hf.push φ) = mass φ := by
    have h2 := hf.push_int φ fun _ => 1
    simp only [one_mul] at h2
    exact h2
  rw [hf.pull hm, N25_2Pin.shift_apply, N25_2Pin.shift_apply, hf.pull hm, h1]
  ring

end IGBlueprint.Lib.N42_1Fin
