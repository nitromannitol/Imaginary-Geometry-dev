import IGBlueprint.Lib.N63_6FinDefs
import IGBlueprint.Lib.N62_7FinMeaA
import IGBlueprint.Lib.N62_7FinWrdA
import IGBlueprint.Lib.N62_1Fin

/-!
# Node 63.6: what 62.5 gives at almost every regular landing

`meas_mem`: the word, the width, the chord and its field of a random slit are measurable together. `carry`: at almost every regular
landing the slit is known, and every full Borel set of samples contains the chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (viewed layer chord Open62_5 Slit Vers trn side glue rnd_slit width_pos slitStep)

/-- The layer of the chord. -/
abbrev lyr := layer N43_3Fin.flip

/-- **The chords of a random slit, with their words, widths and fields, are measurable.** -/
theorem meas_mem {k θ : ℝ} {b : Steps} {z : ℂ} {P : Measure HField} {h : HField → HField} (hb : b.valid)
    (hrec : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).record) P)
    (hunz : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).unzipped) P)
    (hS : ∀ᵐ g ∂P, Slit (⟨k,θ,b,z,h g⟩ : Arrival).stem z (⟨k,θ,b,z,h g⟩ : Arrival).x (⟨k,θ,b,z,h g⟩ : Arrival).port
      (⟨k,θ,b,z,h g⟩ : Arrival).seam) (j : ℕ) :
    AEMeasurable (fun g => let a : Arrival := ⟨k,θ,b,z,h g⟩; ((a.word j,a.width),(chd a j,lyr a j))) P := by
  set A := fun g => (⟨k,θ,b,z,h g⟩ : Arrival) with hA
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  obtain ⟨G, hG, hGm, hGs⟩ := ((hS.and hrec.ae_eq_mk).and hunz.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  have hS' : ∀ g ∈ G, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).stem = (hrec.mk _ g).1 ∧
      (A g).index = (hrec.mk _ g).2.1 ∧ (A g).seam = (hrec.mk _ g).2.2 := fun g hg => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hGs g hg
    have h2 : (A g).record = hrec.mk _ g := h2
    exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  have hp := (measurable_snd.comp measurable_snd).comp hrcm
  have hn := (measurable_fst.comp measurable_snd).comp hrcm
  obtain ⟨l, r, hl, hr, hlr, hR⟩ := rnd_slit (h := h) hb hGm (measurable_fst.comp hrcm) hp hS'
  have H : Vers k A G (fun g => (hrec.mk _ g).2.1) (fun g => (hrec.mk _ g).2.2) (fun s => s.select l r) (hunz.mk _) := by
    refine ⟨hGm, hn, hp, fun s => ?_, hunz.measurable_mk, fun g => rfl, fun g hg => (hS' g hg).2.2.1,
      fun g hg => (hS' g hg).2.2.2, fun g hg s => ?_, fun g hg => (hGs g hg).2, fun g hg => width_pos (hS' g hg).1⟩
    · cases s
      · exact hl
      · exact hr
    · cases s
      · exact (hlr g hg).1
      · exact (hlr g hg).2
  choose W hWm hWe using H.word hR j
  choose V hVm hVe using H.layer j
  have m1 : Measurable fun g => W (hrec.mk _ g).2.1 g := glue hn hWm
  have m2 : Measurable fun g => V (hrec.mk _ g).2.1 g := glue hn hVm
  refine ⟨fun g => ((W (hrec.mk _ g).2.1 g, r g - l g),
    (N47_2Fin.jointGraph ((k, W (hrec.mk _ g).2.1 g), V (hrec.mk _ g).2.1 g), V (hrec.mk _ g).2.1 g)), ?_, ?_⟩
  · exact (m1.prodMk (hr.sub hl)).prodMk
      ((N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk m1).prodMk m2)).prodMk m2)
  · filter_upwards [hG] with g hg
    have e1 := hWe _ g ⟨hg, rfl⟩
    have e2 := hVe _ g ⟨hg, rfl⟩
    have e3 : (A g).width = r g - l g := H.width hg
    show (((A g).word j, (A g).width), (N47_2Fin.jointGraph ((k, (A g).word j), layer N43_3Fin.flip (A g) j),
      layer N43_3Fin.flip (A g) j)) = _
    rw [e1, e2, e3]

/-- What is known at a regular landing. -/
structure Facts (a : Arrival) : Prop where
  law : a.jumpLaw
  slit : Slit a.stem a.z a.x a.port a.seam
  legal : ∀ j ≤ a.turns, (a.word j).legal

/-- **The chords lie in every full Borel set of samples.** -/
theorem carry (h62 : Open62_5) {K : ℝ} {w : Word} {u : ℂ} {θ : ℝ} (hK : narrow K) (hw : w.branching K) (hr : w.returnRange K)
    (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) {U : Set ((Word × ℝ) × (Curve × HField))} (hU : MeasurableSet U)
    (hfull : ∀ w', w'.legal → ∀ r > 0, ∀ᵐ x ∂paired (dual K) w', ((w',r),x) ∈ U) :
    ∀ᵐ g ∂w.field K, let a := outwardArrival K w u θ g
      a.regularHit → Facts a ∧ ∀ j ≤ a.turns, ((a.word j,a.width),(chd a j,lyr a j)) ∈ U := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hz := N62_7Fin.seed_mem hu
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set A := outwardArrival K w u θ with hA
  set P := (w.field K).restrict {g | (A g).regularHit} with hP
  obtain ⟨⟨κ, hG, hc⟩, hrec⟩ := h62 K w u θ hK hw hu ht
  have hrm : AEMeasurable (Arrival.record ∘ A) P := hG.1
  have hc' := ae_of_ae_map hrm hc
  have hpr := ae_of_ae_map hrm hG.2.2.2.1
  have hcon : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ ((Arrival.record ∘ A) g), (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g := by
    have hE : MeasurableSet {p : (Curve × ℤ × ℝ) × HField | hrm.mk _ p.2 = p.1} :=
      measurableSet_eq_fun (hrm.measurable_mk.comp measurable_snd) measurable_fst
    have h1 := ae_of_ae_map hrm (N5_2Fin.ae_kernel_of_ae hG hE (hrm.ae_eq_mk.mono fun x hx => hx.symm))
    have h2 := ae_of_ae_map hrm (N43_1Fin.given_all hG hrm.ae_eq_mk)
    filter_upwards [h1, h2] with g a b
    filter_upwards [a, b] with g' a' b' using b'.trans a'
  have hsame : ∀ g g', (Arrival.record ∘ A) g' = (Arrival.record ∘ A) g → SameRecord.sameSetting (A g') (A g) :=
    fun g g' h => ⟨rfl, rfl, rfl, h⟩
  -- the jumps
  have hj : ∀ᵐ g ∂P, (A g).regularHit → (A g).jumpLaw := by
    refine ae_restrict_of_ae ?_
    have h1 := N62_1Fin.jumpStep K hK (w.outerSteps K) hb (-u⁻¹) hz (θ-π)
    rw [← N56_9Fin.out_law K w] at h1
    exact ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h1
  -- the slit
  have hslit : ∀ᵐ g ∂P, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam := by
    filter_upwards [hc', hpr, hcon] with g h1 h2 h3
    have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨g', ⟨h4, h5, -⟩, h6⟩ := (h1.and h3).exists
    have h7 := hsame g g' h6
    have h8 := slitStep (A g') hz h4.1.1 h4 h5
    have e4 : (A g').x = (A g).x := by unfold Arrival.x; rw [SameRecord.stem_eq h7]
    rw [SameRecord.stem_eq h7, show (A g').port = (A g).port from funext (SameRecord.port_eq h7), SameRecord.seam_eq h7, e4] at h8
    exact h8
  have hleg : ∀ᵐ g ∂P, ∀ j ≤ (A g).turns, ((A g).word j).legal := by
    filter_upwards [hc', hpr, hcon] with g h1 h2 h3 j hj
    have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨g', ⟨-, -, -, -, h5⟩, h6⟩ := (h1.and h3).exists
    have h7 := hsame g g' h6
    have h8 := ((h5 hr).1.1 j (by rw [SameRecord.turns_eq h7]; exact hj)).1
    rwa [SameRecord.word_eq h7 j] at h8
  -- the chords
  have hchord : ∀ᵐ g ∂P, ∀ j, j ≤ (A g).turns → (((A g).word j,(A g).width),(chd (A g) j,lyr (A g) j)) ∈ U := by
    rw [ae_all_iff]; intro j
    have hun : AEMeasurable (fun g => (A g).unzipped) P := measurable_snd.comp_aemeasurable (hrec hr).1.1
    have hE : NullMeasurableSet {g | (((A g).word j,(A g).width),(chd (A g) j,lyr (A g) j)) ∈ U} P :=
      (meas_mem (h := centeredOut (dual K)) hb hrm hun hslit j).nullMeasurableSet_preimage hU
    refine N36_2Fin.of_cond hG hE (C := fun g => j ≤ (A g).turns) ?_
    filter_upwards [hc', hpr, hcon, hslit] with g h1 h2 h3 h4 hj
    have : (ae (κ ((Arrival.record ∘ A) g))).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨g', ⟨-, -, -, -, h5⟩, h6⟩ := (h1.and h3).exists
    have h7 := hsame g g' h6
    obtain ⟨h8, h9⟩ := h5 hr
    have hj' : j ≤ (A g').turns := by rw [SameRecord.turns_eq h7]; exact hj
    have hleg := (h8.1 j hj').1
    have hpath := h9 j hj'
    rw [SameRecord.word_eq h7 j] at hleg hpath
    have hgood := hfull _ hleg _ (width_pos h4)
    rw [← show _ = paired (dual K) ((A g).word j) from hpath.2] at hgood
    filter_upwards [ae_of_ae_map hpath.1 hgood, h3] with g'' h11 h12
    have h13 := hsame g g'' h12
    show (((A g'').word j,(A g'').width),_) ∈ U
    rw [SameRecord.word_eq h13 j, SameRecord.width_eq h13]; exact h11
  have hfin := (hslit.and (hleg.and (hchord.and hj)))
  filter_upwards [ae_imp_of_ae_restrict hfin] with g h1 a hreg
  obtain ⟨h2, h3, h4, h5⟩ := h1 hreg
  exact ⟨⟨h5 hreg, h2, h3⟩, h4⟩

end IGBlueprint.Lib.N63_6Fin
