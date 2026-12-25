import MoT.S15O3E
import MoT.S16C3BA
import MoT.S13C0

/-!
# 15.O3, part F: lateral fields, beads, wedges, cones

The lateral field is the pinned free field less its radial part, a two-sided Brownian motion in `log|z|` (`S03F3.radial_half`,
`S03F3.radial_plane`). The sampled fields are lateral fields plus radial parts of cubic growth.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15O3

open MoT.S06O2 MoT.S03F1 MoT.S03F3

variable {U : Window} {G : ℂ → ℂ → ℝ}

instance stdFld (U : Window) : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U

/-- Two-sided Brownian motion has cubic growth. -/
theorem ae_radLaw (v : ℝ) : ∀ᵐ X ∂radLaw v, GoodPath fun x => X x := by
  refine ae_map_law (p := fun X : C(ℝ, ℝ) => GoodPath fun x => X x) (measurable_radPath v).aemeasurable ?_
  filter_upwards [ae_goodTwo] with b hb
  obtain ⟨h0, C, hC, h⟩ := hb.1
  obtain ⟨h0', C', hC', h'⟩ := hb.2.1 0
  refine ⟨(radPath v b).continuous, √v * (C + C'), by positivity, fun x => ?_⟩
  show |√v * ((b.1 x.toNNReal - b.1 0) + (b.2.1 0 (-x).toNNReal - b.2.1 0 0))| ≤ _
  rw [h0, h0', sub_zero, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_assoc]
  gcongr
  have e1 : (x.toNNReal : ℝ) ≤ |x| := by rw [Real.coe_toNNReal']; exact max_le (le_abs_self x) (abs_nonneg x)
  have e2 : ((-x).toNNReal : ℝ) ≤ |x| := by rw [Real.coe_toNNReal']; exact max_le (neg_le_abs x) (abs_nonneg x)
  have g1 : |b.1 x.toNNReal| ≤ C * (1 + |x|) ^ 3 := (h _).trans (by gcongr)
  have g2 : |b.2.1 0 (-x).toNNReal| ≤ C' * (1 + |x|) ^ 3 := (h' _).trans (by gcongr)
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add g1 g2)

/-- From the pinned field to its lateral part. -/
theorem lateral {K : ℂ → ℂ → ℝ} {v : ℝ} {R : Fld U → C(ℝ, ℝ)}
    (hP : IsProbabilityMeasure (gaussField U K)) (hF : ∀ᵐ h ∂gaussField U K, NegSobolev (1 / 8) h)
    (hR : HasLawOn (gaussField U K) (fun h => (R h, h - radFld U (R h))) ((radLaw v).prod (gaussField U G))) :
    ∀ᵐ Y ∂gaussField U G, NegSobolev (1 / 8) Y := by
  have : IsProbabilityMeasure (radLaw v) := by unfold radLaw; infer_instance
  have h1 : ∀ᵐ h ∂gaussField U K, GoodPath fun x => R h x :=
    ae_of_ae_map hR.1 (p := fun q : C(ℝ, ℝ) × Fld U => GoodPath fun x => q.1 x)
      (by rw [hR.2]; exact Measure.quasiMeasurePreserving_fst.ae (ae_radLaw v))
  have h2 := ae_map_law hR.1 (p := fun q : C(ℝ, ℝ) × Fld U => NegSobolev (1 / 8) q.2) (by
    filter_upwards [hF, h1] with h hh hg
    show NegSobolev (1 / 8) (h - radFld U (R h))
    rw [sub_eq_add_neg]
    exact Lib.N9_5Fin.neg_add hh (Lib.N48_4Fin.sob_neg (neg_l2 (l2_path hg) (by norm_num))))
  rw [hR.2] at h2
  obtain ⟨X, hX⟩ := (Measure.ae_ae_of_ae_prod h2).exists
  exact hX

theorem ae_latH : ∀ᵐ Y ∂gaussField hWin latH, NegSobolev (1 / 8) Y := by
  have hG := isGaussField_pin .half semi_isPin
  obtain ⟨R, -, hR⟩ := radial_half
  exact lateral hG.1 free_half (hR (h := id) (isGauss_id.2 hG)).1

theorem ae_latC : ∀ᵐ Y ∂gaussField ⊤ latC, NegSobolev (1 / 8) Y := by
  have hG := isGaussField_pin .plane circ_isPin
  obtain ⟨R, -, hR⟩ := radial_plane
  exact lateral hG.1 free_plane (hR (h := id) (isGauss_id.2 hG)).1

theorem ae_first (hG : ∀ᵐ Y ∂gaussField U G, NegSobolev (1 / 8) Y) (γ : ℝ) {v : ℝ} (hv : 0 ≤ v) (d : ℝ) :
    ∀ᵐ h ∂(fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2, NegSobolev (1 / 8) h := by
  refine ae_map_law (SRO3.aemeasurable_firstHit G γ hv d) ?_
  filter_upwards [SRO3.ae_good_sample G, Measure.quasiMeasurePreserving_snd.ae hG] with p h1 h2
  exact radField_neg γ (SRO3.firstHit_good hv d h1) h2

/-- **Clause 2.** -/
theorem ae_bead (γ c : ℝ) : ∀ᵐ h ∂beadMeasure γ c, NegSobolev (1 / 8) h := by
  refine ae_map_law (SRO3.aemeasurable_beadOf latH γ (by norm_num) c) ?_
  have h3 : ∀ᵐ p ∂fieldSample hWin latH, NegSobolev (1 / 8) p.2 := Measure.quasiMeasurePreserving_snd.ae ae_latH
  filter_upwards [SRO3.ae_good_bead latH 2 c, Measure.quasiMeasurePreserving_fst.ae h3] with p h1 h2
  exact radField_neg γ (SRO3.GoodPath.add_const (SRO3.hat_good (by norm_num) c h1) _) h2

/-- **Clause 3.** -/
theorem ae_cone (γ W : ℝ) : ∀ᵐ h ∂coneField γ W, NegSobolev (1 / 8) h := ae_first ae_latC γ zero_le_one _

/-- **Clause 1.** -/
theorem ae_wedge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) :
    ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → NegSobolev (1 / 8) h := by
  unfold rawWedge
  split_ifs with hw
  · have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
    have h1 : ∀ᵐ h ∂thickField γ W, NegSobolev (1 / 8) h := ae_first ae_latH γ (by norm_num) _
    filter_upwards [S16C3B.ae_map_exists (RawChain.measurable_single (X := HField)) h1] with r ⟨g, hg, hr⟩ i l h hi
    rw [← hr] at hi
    exact (S13C0.single_eq hi).2 ▸ hg
  · exact S08L.ae_thin hγ (not_le.1 hw) fun c _ => ae_bead γ c

end MoT.S15O3
