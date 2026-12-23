import IGBlueprint.Lib.N46_2FinMkA
import IGBlueprint.Lib.N46_2FinZer
import IGBlueprint.Lib.N30_2FinFine

/-!
# Node 46.2: the mean on the samples with one pin disk (end)

`Frame.piece`: there is a correction `T` of the field which is known, with the field, on the event `Here k`; the corrected field is
harmonic in the domain, and `-T` is a zero-boundary field in the domain given the known information.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

theorem hd_congr {T T' : PlaneField} {A : Set ℂ} (hT : HarmonicDist T' A) (h : ∀ φ : PlaneTest, tsupport φ ⊆ A → T φ = T' φ) :
    HarmonicDist T A := by
  obtain ⟨g, h1, h2⟩ := hT
  exact ⟨g, h1, fun φ hφ => (h φ hφ).trans (h2 φ hφ)⟩

theorem hd_zero {A : Set ℂ} : HarmonicDist (0 : PlaneField) A :=
  ⟨fun _ => 0, fun _ _ => InnerProductSpace.harmonicAt_const 0, fun φ _ => by simp⟩

theorem hd_add {T T' : PlaneField} {A : Set ℂ} (h : HarmonicDist T A) (h' : HarmonicDist T' A) : HarmonicDist (T + T') A := by
  have h1 := N30_2Fin.HD.sub h (N30_2Fin.HD.sub (hd_zero (A := A)) h')
  rwa [show T - (0 - T') = T + T' by abel] at h1

/-- A field given back from the outside of the disk is harmonic where it was. -/
theorem hd_ext {k : ℕ} (e : Ext k) {N : Fld (site k)} {A : Set ℂ} (hA : ∀ z ∈ A, z ∉ points (disk k)) (h : HarmonicDist N A) :
    HarmonicDist (e.map N) A := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨g, h1, fun φ hφ => (h2 (e.L φ) ((e.supp φ).trans hφ)).trans (integral_congr_ae (ae_of_all _ fun z => ?_))⟩
  show g z * e.L φ z = g z * φ z
  by_cases hz : z ∈ points (disk k)
  · have h3 : z ∉ tsupport φ := fun h => hA z (hφ h) hz
    rw [image_eq_zero_of_notMem_tsupport h3, image_eq_zero_of_notMem_tsupport fun h => h3 (e.supp φ h)]
  · rw [e.same φ z hz]

theorem ext_same {k : ℕ} (e : Ext k) (T : PlaneField) {φ : PlaneTest} (h : ∀ z ∈ points (disk k), φ z = 0)
    (hs : tsupport φ ⊆ (points (disk k))ᶜ) : e.map (restrictField (site k) T) φ = T φ := by
  show restrictField (site k) T (e.L φ) = _
  rw [res_apply]
  congr 1
  refine N26_1Fin.test_ext fun z => ?_
  rw [up_apply]
  by_cases hz : z ∈ points (disk k)
  · rw [h z hz, image_eq_zero_of_notMem_tsupport fun h => hs (e.supp φ h) hz]
  · exact e.same φ z hz

variable {p : Seed} {S : Sight p} {i : ℕ}

/-- The correction on one event. -/
structure Piece (F : Frame S i) (k : ℕ) where
  T : WPField p.r → PlaneField
  mT : Measurable T
  H : MeasurableSpace (WPField p.r)
  mH : H ≤ ModField.instMeasurableSpace
  known : ∀ B : Set (Rec × PlaneField), MeasurableSet B → MeasurableSet[H] {g | g ∈ F.Here k ∧ (F.Z g, F.fld g + T g) ∈ B}
  harm : ∀ᵐ g ∂wpField p.r, g ∈ F.Here k → HarmonicDist (g.rep + T g) (points (F.u (F.Z g)))
  law : ∀ φ : PlaneTest, ∀ᵐ g ∂wpField p.r, g ∈ F.Here k →
    ((wpField p.r)[fun g => cis (-(T g φ)) | H]) g = charGaussian 0 (greenCov (points (F.u (F.Z g))) φ φ)

theorem Frame.piece (hs : Split) (F : Frame S i) (hr : 0 < p.r) (hS : S.Good) (k : ℕ) : Nonempty (Piece F k) := by
  have hWp := (N22_1Fin.isWPField_wpField hr).1
  by_cases hk : 0 < (pinBasis k).2
  swap
  · have h0 : ∀ g, g ∉ F.Here k := fun g hg => hk hg.2.1.1
    refine ⟨⟨fun _ => 0, measurable_const, inferInstance, le_rfl, fun B _ => ?_, ae_of_all _ fun g hg => absurd hg (h0 g),
      fun φ => ae_of_all _ fun g hg => absurd hg (h0 g)⟩⟩
    rw [show {g | g ∈ F.Here k ∧ (F.Z g, F.fld g + 0) ∈ B} = ∅ from eq_empty_of_forall_notMem fun g hg => h0 g hg.1]
    exact MeasurableSet.empty
  have hadm := adm_site hk
  obtain ⟨e⟩ := exists_ext hk
  obtain ⟨X, hXm, hXg, hXh, hX⟩ := exists_zero hr hadm
  have hI := F.meas_info hr e hXm
  have hne : (points (site k)).Nonempty := by
    refine ⟨(pinBasis k).1 + (pinBasis k).2, ?_⟩
    show ¬ dist _ _ ≤ _
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]; linarith
  have hm : Harmonic (points (site k)) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  obtain ⟨M, hrec, hMa, -, hMh, hMg⟩ := hs (wpField p.r) (site k) 0 (fun g => restrictField (site k) (X g)) (observed (F.info e X))
    (fun g => F.dom (F.info e X g)) (measurable_iff_comap_le.1 hI) (ae_of_all _ fun g => by
      unfold Frame.dom
      split_ifs with h
      · have h1 := F.info_iff.1 h
        rw [F.info_of h1]; exact pin_site h1.2
      · exact bot_le) ⟨(F.meas_dom.comp hI).aemeasurable, fun B hB => ⟨_, ⟨_, F.meas_dom hB, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩⟩
    ⟨hne, hadm⟩ hm hXg (F.projection hr hS e hXm hXh hX)
  let N := hMa.mk M
  have hN : Measurable N := hMa.measurable_mk
  let T : WPField p.r → PlaneField := fun g => e.map (N g) - e.map (restrictField (site k) (X g))
  have hT : Measurable T := N2_3R.measurable_fld_iff.2 fun φ => ((N25_2.measurable_eval φ).comp (e.measurable.comp hN)).sub
    ((N25_2.measurable_eval φ).comp (e.measurable.comp ((N2_3R.measurable_restrictField le_top).comp hXm)))
  have hHm := sup_le (measurable_iff_comap_le.1 hI) (N32_3FinSp.sig_le (P := wpField p.r) M)
  let H := observed (F.info e X) ⊔ readSigma (wpField p.r) M
  have hNH : Measurable[H] N := fun B hB => (le_sup_right : _ ≤ H) _ (MeasurableSpace.measurableSet_generateFrom
    ⟨hN hB, M ⁻¹' B, ⟨B, hB, rfl⟩, hMa.ae_eq_mk.mono fun g hg => iff_of_eq (congrArg (· ∈ B) hg.symm)⟩)
  have hIH : Measurable[H] (F.info e X) := measurable_iff_comap_le.2 le_sup_left
  have hd : ∀ g, g ∈ F.Here k → F.dom (F.info e X g) = F.u (F.Z g) := fun g hg => by
    rw [F.info_of hg]; unfold Frame.dom; exact ite_eq_left trivial
  refine ⟨⟨T, hT, H, hHm, fun B hB => ?_, ?_, fun φ => ?_⟩⟩
  · have h1 : Measurable[H] fun g => ((F.info e X g).2.1, (F.info e X g).2.2 + e.map (N g)) := by
      refine Measurable.prodMk (measurable_fst.comp (measurable_snd.comp hIH)) (N2_3R.measurable_fld_iff.2 fun φ => ?_)
      exact ((N25_2.measurable_eval φ).comp (measurable_snd.comp (measurable_snd.comp hIH))).add
        ((N25_2.measurable_eval φ).comp (e.measurable.comp hNH))
    have h2 := (hIH (measurableSet_setOfPred.2 measurable_fst)).inter (h1 hB)
    have h3 : {g | g ∈ F.Here k ∧ (F.Z g, F.fld g + T g) ∈ B} = (F.info e X) ⁻¹' {q | q.1} ∩
        (fun g => ((F.info e X g).2.1, (F.info e X g).2.2 + e.map (N g))) ⁻¹' B := by
      ext g
      show _ ↔ (F.info e X g).1 ∧ _ ∈ B
      rw [F.info_iff]
      refine and_congr_right fun hg => ?_
      beta_reduce
      rw [F.info_of hg]
      show _ ↔ (F.Z g, F.rest e X g + e.map (N g)) ∈ B
      rw [show F.rest e X g + e.map (N g) = F.fld g + T g by simp only [Frame.rest, T]; abel]
    rw [h3]; exact h2
  · filter_upwards [hXh, hMh, hMa.ae_eq_mk] with g h1 h2 h3 hg
    have hoff : ∀ z ∈ points (F.u (F.Z g)), z ∉ points (disk k) := fun z hz => pin_off hg.2 hz
    rw [hd g hg, h3] at h2
    refine hd_congr (hd_add (N30_2Fin.HD.mono h1 (pin_site hg.2)) (hd_ext e hoff h2)) fun φ hφ => ?_
    have h4 := ext_same e (X g) (fun z hz => image_eq_zero_of_notMem_tsupport fun h => hoff z (hφ h) hz) fun z hz => hoff z (hφ hz)
    show g.rep φ + (e.map (N g) φ - e.map (restrictField (site k) (X g)) φ) = g.rep φ - X g φ + e.map (N g) φ
    rw [h4]; ring
  · have h1 : (fun g => cis (-(T g φ))) =ᵐ[wpField p.r] fun g => cis ((restrictField (site k) (X g) - M g) (e.L φ)) := by
      filter_upwards [hMa.ae_eq_mk] with g hg
      rw [hg]
      show cis (-(N g (e.L φ) - restrictField (site k) (X g) (e.L φ))) = cis (restrictField (site k) (X g) (e.L φ) - N g (e.L φ))
      rw [neg_sub]
    filter_upwards [(condExp_congr_ae (m := H) h1).trans (hMg.2.2 (e.L φ))] with g h2 hg
    rw [h2]
    show charGaussian 0 (greenCov (points (F.dom (F.info e X g))) (e.L φ) (e.L φ)) = _
    rw [hd g hg, ← coe_up (e.L φ), green_congr (InteractingSLE.GFF.zbAdmissible_mono (pin_site hg.2) hadm)
      (ψ := φ) fun z hz => by rw [up_apply, e.same φ z (pin_off hg.2 hz)]]

end IGBlueprint.Lib.N46_2Fin
