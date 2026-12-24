import IGBlueprint.Lib.N79_1FotThn
import IGBlueprint.Lib.N79_1FotUns

/-!
# Node 79.1, second line: `ThinStep` with the time of the exit

`fit_of`: the driver of the curve in the disc fits the two lines. `thinStepL`: after rational times the second line comes back to a null set of the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog
open IGBlueprint.Lib.N79_1Foa (Inner Driven Late Thin ThinStepL left)

variable {p : PairParameters} {v : ℝ} {k : Smp p} {c : ℝ → ℂ} {W : Angle}

/-- The curve is inside the disc at a dense set of times. -/
theorem inside_of (hI : Inner v c) {σ : ℝ≥0 → ℝ} (h1 : Continuous σ) (h2 : StrictMono σ) (h3 : σ 0 = 0) (h4 : ∀ t, radialTip W t = c (σ t))
    (b d : ℝ≥0) (hbd : b < d) : ∃ u ∈ Ioo b d, ‖radialTip W u‖ < 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨b', hb1, hb2⟩ := exists_between hbd
  obtain ⟨d', hd1, hd2⟩ := exists_between hb2
  have h0 : 0 ≤ σ b' := h3 ▸ h2.monotone zero_le
  have h5 : D \ c '' Icc 0 (σ d') = D \ c '' Icc 0 (σ b') := by
    refine subset_antisymm (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right (h2 hd1).le))) fun z hz => ⟨hz.1, ?_⟩
    rintro ⟨t, ht, rfl⟩
    rcases le_total t (σ b') with h | h
    · exact hz.2 ⟨t, ⟨ht.1, h⟩, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hd1.le h1.continuousOn ⟨h, ht.2⟩
      have h6 := hno u ⟨hb1.trans_le hu.1, hu.2.trans_lt hd2⟩
      rw [h4] at h6
      exact absurd (mem_ball_zero_iff.1 hz.1) (not_lt.2 h6)
  have h6 := (hI.strict (σ b') (σ d') h0 (h2 hd1)).2
  unfold left at h6
  rw [h5] at h6
  exact h6 subset_rfl

/-- The driver of the curve fits the two lines. -/
theorem fit_of (n1 : N28_4Fin.Nice (one p k)) (n2 : N28_4Fin.Nice (two p k)) (hI : Inner v c) (hL : Late p v k c) (hW : Driven v c W) :
    ∃ R, Fit (one p k) (two p k) (rot p v k) W R := by
  obtain ⟨T, t1, t2, t3, t4⟩ := hL
  obtain ⟨σ, s1, s2, s3, s4⟩ := hW.eq
  have g1 := N29_11Fin.gen_of_nice n1
  have hσ : ∀ t : ℝ≥0, 0 < t → 0 < σ t := fun t ht => s3 ▸ s2 ht
  have hX := (N24_5Ray.atTip_of_generated g1 1).1
  have hval : ∀ y ∈ D, y ≠ 0 → (one p k).inv 1 (pt (cis (rot p v k) * y)) = pt (chart p v k y) := fun y hy h0 => by
    refine (SectorSeparation.pt_value_of_ne fun h => ?_).symm
    rw [← hX.2.1] at h
    have h1 := OnePoint.coe_injective (hX.1.1.2.2.1.injOn (mem_image_of_mem pt (rot_mem hy)) (mem_image_of_mem pt (mem_ball_self one_pos)) h)
    exact (mul_ne_zero (norm_ne_zero_iff.1 (by rw [ncis]; exact one_ne_zero)) h0) h1
  refine ⟨fun t => T (σ t), g1, N29_11Fin.gen_of_nice n2, (N29_11Fin.logProps n1).ne, (N29_11Fin.logProps n2).ne, hW.cont, hW.gen, hW.tip, ?_, inside_of hI s1 s2 s3 s4,
    t1.comp s1.continuousOn fun t ht => hσ t ht, fun t ht u hu h => t2 (hσ t ht) (hσ u hu) (s2 h), fun t ht h => ?_, fun u hu y hy he => ?_⟩
  · rw [s4, s3, hI.start, ncis]
  · have h0 := (hI.mem (σ t) (hσ t ht).le).2
    have hD : c (σ t) ∈ D := mem_ball_zero_iff.2 (s4 t ▸ h)
    rw [s4, hval _ hD h0, t3 _ (hσ t ht) ⟨hD, h0⟩]
  · have hu' : ∀ t, 0 < t → u < T t := fun t ht => by
      rcases le_total (σ 1) t with h | h
      · exact (hu 1 one_pos).trans_le (t2.monotoneOn (hσ 1 one_pos) ht h)
      · obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ 1) s1.continuousOn ⟨by rw [s3]; exact ht.le, h⟩
        exact hu r (pos_iff_ne_zero.2 fun h0 => by rw [h0, s3] at ht; exact lt_irrefl _ ht)
    have h0 : y ≠ 0 := fun h0 => by
      rw [h0, mul_zero, hX.2.1] at he
      exact OnePoint.coe_ne_infty _ he.symm
    rw [hval y hy h0] at he
    exact t4 u hu' ⟨y, ⟨hy, h0⟩, OnePoint.coe_injective he⟩

/-- The two lines have null own contacts. -/
theorem ae_owns (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, Own (one p k) 1 ∧ ∀ q : ℚ, Own (two p k) q := by
  have hg := ps_good hp
  have hr := N21_2.seed_r_pos hg
  have hσ : (ps p).σ ≠ 0 := N27_1.Q025.Items.chi_ne_zero_of_flowing (k := p.q) hp.1
  have hm : ∀ d : ℝ, Measurable fun k : Smp p => planeVersion (ps p) (k.raise d) := fun d => (one_version hp).1.comp (N29_1.measurable_modField_raise hr d)
  have h1 : (wpField (ps p).r).map (fun k => planeVersion (ps p) (k.raise 0)) = (ps p).rayLaw := by
    have := N74_0Fin.version_law hg hp.1.2 0; rwa [zero_mul] at this
  have h2 : (wpField (ps p).r).map (fun k => planeVersion (ps p) (k.raise p.d)) = (ps p).rayLaw := by
    have := N74_0Fin.version_law hg hp.1.2 (p.d / (ps p).σ); rwa [div_mul_cancel₀ _ hσ] at this
  have a1 := ae_own hg hp.1.2 1
  have a2 : ∀ᵐ e ∂(ps p).rayLaw, ∀ q : ℚ, Own e q := ae_all_iff.2 fun q => ae_own hg hp.1.2 q
  rw [← h1] at a1
  rw [← h2] at a2
  filter_upwards [ae_of_ae_map (hm 0).aemeasurable a1, ae_of_ae_map (hm p.d).aemeasurable a2] with k b1 b2
  refine ⟨?_, b2⟩
  have e : k.raise 0 = k := by unfold ModField.raise; rw [N21_2.shift_zero, N21_2.reduce_rep hr]
  rw [e] at b1; exact b1

/-- **`ThinStep` with the time of the exit.** -/
theorem thinStepL : ThinStepL := fun p hp v => by
  filter_upwards [ae_unseen hp, ae_owns hp] with k ⟨n1, n2, hU⟩ ⟨o1, o2⟩ c W hI hL hW s
  obtain ⟨R, F⟩ := fit_of n1 n2 hI hL hW
  exact thin_of_fit F n1 n2 hU o1 o2 s

end IGBlueprint.Lib.N79_1Fot
