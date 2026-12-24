import IGBlueprint.Lib.N46_2FinMkC
import IGBlueprint.Lib.N46_2FinGroB

/-!
# Node 46.2: the mean and its growth (`MeanStep`)

`meanStep_of`: `MeanStep` from the splitting lemma of 33.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

/-- A function read from the information. -/
theorem aesm_read {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {Q : Measure Ω} {Z : Ω → X} (hZ : AEMeasurable Z Q)
    {f : X → ℂ} (hf : Measurable f) {R : Ω → ℂ} (hR : ∀ᵐ x ∂Q, R x = f (Z x)) : AEStronglyMeasurable[readSigma Q Z] R Q := by
  have h1 : Measurable[readSigma Q Z] (hZ.mk Z) := fun B hB => N22_1Fin.mem_readSigma.2 ⟨hZ.measurable_mk hB, B, hB,
    hZ.ae_eq_mk.mono fun x hx => iff_of_eq (congrArg (· ∈ B) hx.symm)⟩
  refine ⟨f ∘ hZ.mk Z, (hf.comp h1).stronglyMeasurable, ?_⟩
  filter_upwards [hR, hZ.ae_eq_mk] with x a b
  rw [a, b]; rfl

theorem char_split (a s : ℝ) : charGaussian a s = cis a * charGaussian 0 s := by
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _

variable {p : Seed} {S : Sight p} {i : ℕ}

/-- **The mean**, on the restricted law. -/
theorem Frame.isMean (F : Frame S i) (hS : S.Good) (hr : 0 < p.r) (q : ∀ k, Piece F k) : Mean S i (F.mean q) := by
  have hWp := (N22_1Fin.isWPField_wpField hr).1
  have hE := hS.event i
  have hfin : IsFiniteMeasure (S.law i) := by unfold Sight.law; infer_instance
  have hFE : ∀ᵐ g ∂S.law i, g ∈ F.E ∧ S.Z i g = F.Z g ∧ S.U i g = F.u (F.Z g) ∧ S.f i g = F.fld g := by
    refine (ae_restrict_iff'₀ hE).2 ?_
    filter_upwards [F.ev, F.ok, F.fld_eq hr] with g h1 h2 h3 hg
    obtain ⟨a, b, -⟩ := h2 hg
    exact ⟨h1.2 hg, a.symm, (a ▸ b).symm.trans (by rw [a]), (h3 hg).symm⟩
  have hM : AEMeasurable (F.mean q) (S.law i) := (F.meas_mean q hr).aemeasurable
  have hZ : AEMeasurable (S.Z i) (S.law i) := (hS.dom i).1
  have hP : AEMeasurable (fun g => (S.Z i g, F.mean q g)) (S.law i) := hZ.prodMk hM
  have hJ := N32_3FinSp.sig_le (P := S.law i) fun g => (S.Z i g, F.mean q g)
  refine ⟨⟨hM, fun B hB => mem_read (F := fun g => (S.Z i g, F.mean q g)) hP (measurable_snd hB), fun φ => ?_⟩, ?_⟩
  · have hdm : ∀ f h : WPField p.r → PlaneField, Measurable f → Measurable h → Integrable (fun g => cis ((f g - h g) φ)) (wpField p.r) :=
      fun f h hf hh => Integrable.of_bound (N25_1Fin.measurable_cis.comp
        (((N25_2.measurable_eval φ).comp hf).sub ((N25_2.measurable_eval φ).comp hh))).aestronglyMeasurable 1
          (ae_of_all _ fun g => (norm_cis _).le)
    let R : WPField p.r → ℂ := fun g => charGaussian 0 (greenCov (points (F.win' g)) φ φ)
    have hcg : Measurable fun x : Rec × PlaneField => charGaussian 0 (greenCov (points (F.u x.1)) φ φ) := by
      have h2 : Continuous fun s : ℝ => charGaussian 0 s := by unfold charGaussian; fun_prop
      exact h2.measurable.comp ((N25_4Fin.measurable_gc φ).comp (F.mu.comp measurable_fst))
    have hR : AEStronglyMeasurable[readSigma (S.law i) fun g => (S.Z i g, F.mean q g)] R (S.law i) :=
      aesm_read hP hcg (hFE.mono fun g h => by
        show charGaussian 0 (greenCov (points (F.win' g)) φ φ) = charGaussian 0 (greenCov (points (F.u (S.Z i g))) φ φ)
        unfold Frame.win'; rw [ite_eq_left h.1, h.2.1])
    have hg := @glue (WPField p.r) Unit (readSigma (S.law i) fun g => (S.Z i g, F.mean q g)) _ (wpField p.r) _ _ (S.E i) hJ
      (fun _ => observed (F.seen q)) (fun _ => measurable_iff_comap_le.1 (F.meas_seen q hr)) (fun _ => F.E)
      (F.ev.mono fun g h => h.symm.trans ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩) (fun _ => F.mE)
      (fun k l h => absurd (Subsingleton.elim k l) h) (fun _ D hD => by
        obtain ⟨-, B, hB, h1⟩ := N22_1Fin.mem_readSigma.1 hD
        refine ⟨_, ⟨{x | x.1.1} ∩ (fun x : (Prop × Rec) × PlaneField => (x.1.2, x.2)) ⁻¹' B,
          (measurableSet_setOfPred.2 (measurable_fst.comp measurable_fst)).inter
            (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hB), rfl⟩, ?_⟩
        filter_upwards [(ae_restrict_iff'₀ hE).1 h1, F.ev, F.ok] with g a1 a2 a3
        show g ∈ D ∧ g ∈ F.E ↔ (F.rcd g).1 ∧ ((F.rcd g).2, F.mean q g) ∈ B
        by_cases hgE : g ∈ F.E
        · have h4 : F.rcd g = (True, F.Z g) := ite_eq_left hgE
          have h5 := a1 (a2.1 hgE)
          rw [← (a3 (a2.1 hgE)).1] at h5
          rw [h4]
          exact ⟨fun h => ⟨trivial, h5.1 h.1⟩, fun h => ⟨h5.2 h.2, hgE⟩⟩
        · have h4 : F.rcd g = (False, default) := ite_eq_right hgE
          rw [h4]
          exact iff_of_false (fun h => hgE h.2) fun h => h.1)
      (fun g => cis ((F.fld g - F.mean q g) φ)) R (fun _ g => cis ((g.rep - F.mean₀ q g) φ))
      (hdm _ _ (F.measurable_fld hr) (F.meas_mean q hr)) (fun _ => hdm _ _ (N21_2Fin.measurable_rep hr) (F.meas_mean₀ q hr))
      (fun _ => ae_of_all _ fun g hg => by
        rw [F.dif_eq, ite_eq_left hg]
        have h1 : F.mean q g = F.fld g + F.cor q g := ite_eq_left hg
        rw [h1]
        congr 1
        show F.fld g φ - (F.fld g φ + F.cor q g φ) = _
        ring)
      (F.green_int φ hr q) hR (fun _ => (F.green q hr φ).mono fun g h _ => h)
    have hMφ : AEStronglyMeasurable[readSigma (S.law i) fun g => (S.Z i g, F.mean q g)] (fun g => cis (F.mean q g φ)) (S.law i) :=
      aesm_read hP (f := fun x : Rec × PlaneField => cis (x.2 φ))
        (N25_1Fin.measurable_cis.comp ((N25_2.measurable_eval φ).comp measurable_snd)) (ae_of_all _ fun _ => rfl)
    have hYi : Integrable (fun g => cis ((F.fld g - F.mean q g) φ)) (S.law i) :=
      (hdm _ _ (F.measurable_fld hr) (F.meas_mean q hr)).restrict
    have e : (fun g => cis (S.f i g φ)) =ᵐ[S.law i] (fun g => cis (F.mean q g φ)) * fun g => cis ((F.fld g - F.mean q g) φ) := by
      filter_upwards [hFE] with g h
      rw [Pi.mul_apply, ← cis_add, h.2.2.2]
      congr 1
      show F.fld g φ = F.mean q g φ + (F.fld g φ - F.mean q g φ)
      ring
    have hprod : Integrable ((fun g => cis (F.mean q g φ)) * fun g => cis ((F.fld g - F.mean q g) φ)) (S.law i) :=
      Integrable.of_bound ((N25_1Fin.measurable_cis.comp ((N25_2.measurable_eval φ).comp (F.meas_mean q hr))).aestronglyMeasurable.mul
        hYi.aestronglyMeasurable) 1 (ae_of_all _ fun g => by rw [Pi.mul_apply, norm_mul, norm_cis, norm_cis, one_mul])
    have h1 : (S.law i)[(fun g => cis (F.mean q g φ)) * (fun g => cis ((F.fld g - F.mean q g) φ)) |
        readSigma (S.law i) fun g => (S.Z i g, F.mean q g)] =ᵐ[S.law i]
        (fun g => cis (F.mean q g φ)) * (S.law i)[fun g => cis ((F.fld g - F.mean q g) φ) | readSigma (S.law i) fun g => (S.Z i g, F.mean q g)] :=
      condExp_bilin_of_aestronglyMeasurable_left (B := ContinuousLinearMap.mul ℝ ℂ) hMφ hprod hYi
    filter_upwards [(condExp_congr_ae (m := readSigma (S.law i) fun g => (S.Z i g, F.mean q g)) e).trans h1, hg, hFE] with g a1 a2 a3
    have h4 : F.win' g = S.U i g := (ite_eq_left a3.1).trans a3.2.2.1.symm
    rw [a1, Pi.mul_apply, char_split]
    congr 1
    refine a2.trans ?_
    show charGaussian 0 (greenCov (points (F.win' g)) φ φ) = _
    rw [h4]; rfl
  · filter_upwards [ae_restrict_of_ae (F.split q hr).hs.2.2.2.1, hFE] with g h1 h2
    have h4 : F.win' g = S.U i g := (ite_eq_left h2.1).trans h2.2.2.1.symm
    rw [h4] at h1
    obtain ⟨j, hj⟩ := F.mean_shift q g
    rw [hj]; exact N30_2Ker.harmonicDist_shift h1 _

/-- **`MeanStep`**, from the splitting lemma of 33.2. -/
theorem meanStep_of (hs : Split) : MeanStep := by
  intro p hp S hS i
  have hr := N21_2.seed_r_pos hp
  have hWp := (N22_1Fin.isWPField_wpField hr).1
  obtain ⟨F⟩ := hS.frame i
  have hE := hS.event i
  let q : ∀ k, Piece F k := fun k => Classical.choice (F.piece hs hr hS k)
  have hM := F.isMean hS hr q
  refine ⟨F.mean q, hM, ?_⟩
  have h1 := far_log (F.split q hr)
  filter_upwards [hM.2, ae_restrict_of_ae h1, ae_restrict_of_ae (F.split q hr).hs.2.2.2.1,
    (ae_restrict_iff'₀ hE).2 (F.ev.mono fun g h hg => h.2 hg), (ae_restrict_iff'₀ hE).2 (F.ok.mono fun g h hg => (h hg).2.1)]
    with g a1 a3 a4 a5 a6
  have h4 : F.win' g = S.U i g := (ite_eq_left a5).trans a6
  rw [h4] at a3 a4
  refine ⟨a1, fun t f hf => ?_⟩
  obtain ⟨C, hC, h5⟩ := disk_of_logs a3 hf
  obtain ⟨j, hj⟩ := F.mean_shift q g
  set b := j * p.r + F.mean₀ q g (unitTest ⊤) with hb
  refine ⟨C + |b|, by positivity, fun z hz => ?_⟩
  have h6 := h5 z hz
  have h7 := (N34_5Fin.chart_val hf hz).1
  have hu : IsOpen (points (S.U i g)) := (S.U i g).isOpen
  rw [N30_2FinC1.nf_value hu a4 h7] at h6
  have h10 : hvalue (F.mean q g) (localCoord f z) = hvalue (F.mean₀ q g) (localCoord f z) + j * p.r := by
    rw [hj]; exact N30_2Fin.HD.value_shift (U := ⊤) hu (subset_univ _) a4 _ h7
  rw [h10]
  have h8 : 0 ≤ -Real.log (1 - ‖z‖) := by
    have h9 : ‖z‖ < 1 := by simpa [D] using hz
    linarith [Real.log_nonpos (show 0 ≤ 1 - ‖z‖ by linarith) (by linarith [norm_nonneg z])]
  have h9 : hvalue (F.mean₀ q g) (localCoord f z) + j * p.r =
      (hvalue (F.mean₀ q g) (localCoord f z) + -F.mean₀ q g (unitTest ⊤)) + b := by rw [hb]; ring
  rw [h9]
  refine (abs_add_le _ _).trans ?_
  nlinarith [abs_nonneg b]

end IGBlueprint.Lib.N46_2Fin
