import IGBlueprint.Lib.ExtMillerWuShell

/-!
# Miller–Wu, boundary dimension: the probability of two hits, summed over a shell
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

/-- A strict lower bound multiplies through. -/
theorem ofReal_mul_le_of_lt {a : ℝ} (ha : 0 < a) {I J : ℝ≥0∞} (hI : I ≠ ⊤)
    (h : ∀ c : ℝ, 0 < c → c < a → ENNReal.ofReal c * I ≤ J) : ENNReal.ofReal a * I ≤ J := by
  have ht : Tendsto (fun c : ℝ => ENNReal.ofReal c * I) (𝓝[<] a) (𝓝 (ENNReal.ofReal a * I)) :=
    ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds)
      (Or.inr hI)
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with c hc using h c hc.1 hc.2

/-- **Two hits, summed over a shell.** The first hit is `[z - s, z]`, the second runs over the
intervals of length `s` at distance between `m s` and `2 m s`. -/
theorem Sys.shell (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hα1 : al κ ρ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z s : ℝ) (m : ℕ), 0 < s → s < z → 1 ≤ m → 8 * (m * s) ≤ z →
      ∑ j ∈ Finset.Ico m (2 * m),
        P (Hv T V (z - s) z ∩ Hv T V (z + ((j : ℝ) - 1) * s) (z + j * s)) ≤
      ENNReal.ofReal (C * (s ^ al κ ρ * (m : ℝ) ^ (1 - al κ ρ) * z ^ (-al κ ρ))) := by
  have hPp := h.bm.isProbabilityMeasure'
  have hα := al_pos h.hκ h.hρ hn
  obtain ⟨η, C, hη, hC0, hC⟩ := h.est_sep hn
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set E : ℝ := (1 / (η / al κ ρ) / Real.log 2) ^ al κ ρ with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨E * C, by positivity, fun z s m hs hsz hm hmz => ?_⟩
  have hz : 0 < z := hs.trans hsz
  have hx : 0 < z - s := sub_pos.2 hsz
  have hxz : z - s < z := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set S := Finset.Ico m (2 * m) with hS
  have hj1 : ∀ j ∈ S, (1 : ℝ) ≤ j := fun j hj => by
    exact_mod_cast hm.trans (Finset.mem_Ico.1 hj).1
  have hzj : ∀ j ∈ S, z ≤ z + ((j : ℝ) - 1) * s := fun j hj => by
    have := mul_nonneg (sub_nonneg.2 (hj1 j hj)) hs.le; linarith
  have hzj' : ∀ j ∈ S, z + ((j : ℝ) - 1) * s < z + j * s := fun j hj => by linarith
  have hHm : ∀ j ∈ S, MeasurableSet (Hv T V (z + ((j : ℝ) - 1) * s) (z + j * s)) := fun j hj =>
    h.meas_Hv (hz.trans_le (hzj j hj)) ((hz.trans_le (hzj j hj)).trans (hzj' j hj))
  have hH0 := h.meas_Hv hx hz
  set W := z ^ (-al κ ρ) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos hz _
  -- the bound at each localizing time
  have key : ∀ n, ∑ j ∈ S, ∫⁻ ω in Hv T V (z + ((j : ℝ) - 1) * s) (z + j * s),
      ENNReal.ofReal (MM κ ρ (dr T V ω) (rd T ω) (dl (z - s) n) z (rn B T V (z - s) n ω)) ∂P ≤
      ENNReal.ofReal ((m : ℝ) ^ (1 - al κ ρ) * E * (C * W)) := fun n => by
    have hδ := dl_pos hx n
    have hL := Loc.up h hδ (h.rn_loc hx n) hxz.le
    have hw := fun j (hj : j ∈ S) => h.hit_weight hn hδ hz (hzj j hj) (hzj' j hj) hL
    have e1 : ∀ j : ℕ, z + (j : ℝ) * s - (z + ((j : ℝ) - 1) * s) = s := fun j => by ring
    simp only [e1] at hw
    obtain ⟨i2, b2⟩ := hC hδ hz hL (r := m * s) (mul_pos hm0 hs) hmz
    refine (Finset.sum_le_sum fun j hj => (hw j hj).2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j hj => integral_nonneg fun ω => mul_nonneg
      (MM_pos κ ρ _ _ hδ hz _).le (Real.rpow_nonneg (le_min zero_le_one (mul_pos hs
        (qq_pos _ _ _ _ (hz.trans_le ((hzj j hj).trans (hzj' j hj).le)))).le) _),
      ← integral_finsetSum _ fun j hj => (hw j hj).1]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (integral_mono (integrable_finsetSum _ fun j hj => (hw j hj).1)
      (i2.const_mul ((m : ℝ) ^ (1 - al κ ρ) * E)) fun ω => ?_).trans ?_
    · show ∑ j ∈ S, _ * _ ≤ _
      rw [← Finset.mul_sum]
      have := (hL.reg ω).shell_le (h.pth ω) hδ hz hs ⟨NNReal.coe_nonneg _, le_rfl⟩ hm hα hα1 hη
      have := mul_le_mul_of_nonneg_left this
        (MM_pos κ ρ (dr T V ω) (rd T ω) hδ hz (rn B T V (z - s) n ω)).le
      refine this.trans (le_of_eq ?_)
      ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left b2 (by positivity)
  set I := ∑ j ∈ S, P (Hv T V (z - s) z ∩ Hv T V (z + ((j : ℝ) - 1) * s) (z + j * s)) with hI
  have hIfin : I ≠ ⊤ := (ENNReal.sum_lt_top.2 fun j _ => measure_lt_top _ _).ne
  have hmain : ENNReal.ofReal (s ^ (-al κ ρ)) * I ≤
      ENNReal.ofReal ((m : ℝ) ^ (1 - al κ ρ) * E * (C * W)) := by
    refine ofReal_mul_le_of_lt (Real.rpow_pos_of_pos hs _) hIfin fun c hc0 hc => ?_
    set G : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑ j ∈ S,
      (Hv T V (z + ((j : ℝ) - 1) * s) (z + j * s)).indicator (fun ω => ENNReal.ofReal
        (MM κ ρ (dr T V ω) (rd T ω) (dl (z - s) n) z (rn B T V (z - s) n ω))) ω with hG
    have hmm : ∀ n, Measurable fun ω => ENNReal.ofReal
        (MM κ ρ (dr T V ω) (rd T ω) (dl (z - s) n) z (rn B T V (z - s) n ω)) := fun n =>
      ((h.MM_meas (dl_pos hx n) hz (h.rn_loc hx n).st).mono (h.rn_loc hx n).st.measurableSpace_le
        le_rfl).ennreal_ofReal
    have hGm : ∀ n, Measurable (G n) := fun n =>
      Finset.measurable_fun_sum _ fun j hj => (hmm n).indicator (hHm j hj)
    have hGi : ∀ n, ∫⁻ ω, G n ω ∂P ≤ ENNReal.ofReal ((m : ℝ) ^ (1 - al κ ρ) * E * (C * W)) :=
      fun n => by
        rw [hG, lintegral_finsetSum _ fun j hj => (hmm n).indicator (hHm j hj)]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (key n)
        rw [lintegral_indicator (hHm j hj)]
    have hpt : ∀ ω, ∑ j ∈ S, (Hv T V (z - s) z ∩ Hv T V (z + ((j : ℝ) - 1) * s)
        (z + j * s)).indicator (fun _ => ENNReal.ofReal c) ω ≤ liminf (fun n => G n ω) atTop :=
      fun ω => by
      by_cases hω : ω ∈ Hv T V (z - s) z
      · refine le_liminf_of_le (by isBoundedDefault) ?_
        have hc' : c < (z - (z - s)) ^ (-al κ ρ) := by rwa [sub_sub_cancel]
        filter_upwards [h.low_at_hit hn hx hxz hω hc'] with n h1
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : ω ∈ Hv T V (z + ((j : ℝ) - 1) * s) (z + j * s)
        · rw [indicator_of_mem (Set.mem_inter hω hj), indicator_of_mem hj]
          exact ENNReal.ofReal_le_ofReal h1
        · rw [indicator_of_notMem fun hh => hj hh.2]; exact zero_le
      · rw [Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun hh => hω hh.1) _]
        exact zero_le
    calc ENNReal.ofReal c * I = ∫⁻ ω, ∑ j ∈ S, (Hv T V (z - s) z ∩ Hv T V (z + ((j : ℝ) - 1) * s)
        (z + j * s)).indicator (fun _ => ENNReal.ofReal c) ω ∂P := by
          rw [lintegral_finsetSum _ fun j hj => measurable_const.indicator (hH0.inter (hHm j hj)),
            hI, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [lintegral_indicator_const (hH0.inter (hHm j hj))]
      _ ≤ ∫⁻ ω, liminf (fun n => G n ω) atTop ∂P := lintegral_mono hpt
      _ ≤ liminf (fun n => ∫⁻ ω, G n ω ∂P) atTop := lintegral_liminf_le hGm
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ((m : ℝ) ^ (1 - al κ ρ) * E * (C * W))) atTop :=
          liminf_le_liminf (Eventually.of_forall hGi)
      _ = _ := liminf_const _
  have e : s ^ al κ ρ * s ^ (-al κ ρ) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  have hs0 := Real.rpow_nonneg hs.le (al κ ρ)
  calc I = ENNReal.ofReal (s ^ al κ ρ) * (ENNReal.ofReal (s ^ (-al κ ρ)) * I) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hs0, e, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (s ^ al κ ρ) * ENNReal.ofReal ((m : ℝ) ^ (1 - al κ ρ) * E * (C * W)) := by
        gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hs0]; congr 1; ring

end IGBlueprint.Lib.ExtMillerWu
