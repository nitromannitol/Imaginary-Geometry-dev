import MoT.S04L5C

/-!
# 4.L5, part D: the total mass is infinite, by the invariance of the first-hit chart under a change of level
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L5

open Anc S04L4

variable {U : Window} {G : ℂ → ℂ → ℝ} {v d γ lam : ℝ} {Φ : Fld U → Measure ℝ}

/-! ## Infinite total mass -/

theorem Size.top (S : Size γ lam U G Φ) (hv : Lat U G v) (hd : 0 ≤ d)
    (h0 : ∀ᵐ h ∂(fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2, Φ h univ ≠ 0) :
    ∀ᵐ h ∂(fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2, Φ h univ = ⊤ := by
  have hv0 := pos_of_lat hv
  have hF := measurable_fieldOf (U := U) γ
  have hΦ : Measurable fun h => Φ h univ := (Measure.measurable_coe MeasurableSet.univ).comp S.meas
  rw [(firstHit_law γ hv d).2] at h0 ⊢
  set L := (radF v d).prod (gaussField U G)
  set M : C(ℝ, ℝ) × Fld U → ℝ≥0∞ := fun q => Φ (fieldOf γ q) univ with hM
  have mM : Measurable M := hΦ.comp hF
  have h0 : ∀ᵐ q ∂L, M q ≠ 0 := ae_of_ae_map hF.aemeasurable h0
  refine (ae_map_iff hF.aemeasurable (hΦ (measurableSet_singleton ⊤))).2 ?_
  show ∀ᵐ q ∂L, M q = ⊤
  have key : ∀ a : ℝ, ∀ᵐ q ∂L, M (S04L4.rec a q.1, dil U (tau a q.1) q.2) = ENNReal.ofReal (Real.exp (-(lam * a))) * M q := fun a => by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tme_F hv0.le d), Measure.quasiMeasurePreserving_snd.ae S.chart] with q hq hY
    have h1 := hY q.1 hq (tau a q.1) a
    rw [show radField γ q.1 q.2 = fieldOf γ q from (ite_eq_left hq).symm] at h1
    show Φ (fieldOf γ (shR (tau a q.1, a, q.1), dil U (tau a q.1) q.2)) univ = _
    rw [← fieldOf_chart γ hv hq]; exact h1
  have step : ∀ (K a : ℝ), L {q | M q ≤ ENNReal.ofReal K} ≤ L {q | M q ≤ ENNReal.ofReal (Real.exp (-(lam * a)) * K)} := fun K a => by
    have hs := mp_skew hv (mp_rec hv0 hd a) (measurable_tau a)
    rw [← hs.measure_preimage (s := {q | M q ≤ ENNReal.ofReal (Real.exp (-(lam * a)) * K)}) (measurableSet_le mM measurable_const).nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [key a] with q hq hK
    show M (S04L4.rec a q.1, dil U (tau a q.1) q.2) ≤ _
    rw [hq, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right (show M q ≤ _ from hK) _
  have zero : ∀ K : ℝ, 0 < K → L {q | M q ≤ ENNReal.ofReal K} = 0 := fun K hK => by
    have h1 : L {q | M q ≤ ENNReal.ofReal K} ≤ L (⋂ n : ℕ, {q | M q ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)}) := by
      have hanti : Antitone fun n : ℕ => {q | M q ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)} := fun i j hij q hq =>
        le_trans (show M q ≤ _ from hq) (ENNReal.ofReal_le_ofReal (by
          have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
          gcongr))
      refine ge_of_tendsto' (tendsto_measure_iInter_atTop (fun n => (measurableSet_le mM measurable_const).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩) fun n => ?_
      have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      refine (step K (Real.log (K * (n + 1)) / lam)).trans (le_of_eq ?_)
      congr 2
      have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [mul_div_cancel₀ _ S.pos.ne', Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    refine le_antisymm (h1.trans ?_) bot_le
    rw [nonpos_iff_eq_zero]
    refine measure_mono_null (fun q hq => ?_) h0
    simp only [mem_iInter, mem_ofPred_eq] at hq
    show ¬ M q ≠ 0
    rw [not_not]
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) ?_ hq) bot_le
    have := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def, one_div] using this
  have hall : ∀ᵐ q ∂L, ∀ n : ℕ, ¬ M q ≤ ENNReal.ofReal ((n : ℝ) + 1) := ae_all_iff.2 fun n => by
    rw [ae_iff]; simpa only [not_not] using zero ((n : ℝ) + 1) (by positivity)
  filter_upwards [hall] with q hq
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_ge (M q).toReal
  exact hq n (by rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal (by linarith))

end MoT.S04L5
