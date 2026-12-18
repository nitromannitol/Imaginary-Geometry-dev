import IGBlueprint.Lib.N21_1PairAffineLimit
import IGBlueprint.Lib.GapTest
import IGBlueprint.Lib.N21_1PairRawPrefix

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Finite terminal gap and force limits control the entire absolute
cotangent integral. Near an endpoint the force velocity has one sign,
and near the midpoint it is bounded. -/
theorem abs_cot_bound_of_terminal_limits {X V : Angle} {T : ℝ≥0} (hT : 0 < T)
    {x v : ℝ} (hx : Tendsto X (𝓝[<] T) (𝓝 x)) (hv : Tendsto V (𝓝[<] T) (𝓝 v))
    (hI : ∀ t < T,IntervalIntegrable (fun r : ℝ => Real.cot (X r.toNNReal/2)) volume 0 t)
    (hn : ∀ t < T,noCollisionTime X t)
    (hV : ∀ t < T,V t=V 0+cotInt X t) :
    ∃ C : ℝ, ∀ t < T,(∫ r in (0:ℝ)..t,|Real.cot (X r.toNNReal/2)|)≤C := by
  have hvnear : ∀ᶠ t in 𝓝[<] T, |V t-v|<1 :=
    hv (Metric.ball_mem_nhds v one_pos)
  have hcase : (∀ᶠ t in 𝓝[<] T, X t<π) ∨
      (∀ᶠ t in 𝓝[<] T, π<X t) ∨
      (∀ᶠ t in 𝓝[<] T, X t∈Icc (π/2) (2*π-π/2)) := by
    rcases lt_trichotomy x π with h|h|h
    · exact Or.inl (hx (Iio_mem_nhds h))
    · have hh : ∀ᶠ t in 𝓝[<] T, X t∈Ioo (π/2) (2*π-π/2) :=
        hx (Ioo_mem_nhds (show π/2<x by linarith [Real.pi_pos]) (show x<2*π-π/2 by linarith [Real.pi_pos]))
      exact Or.inr (Or.inr (hh.mono fun _ ht => Ioo_subset_Icc_self ht))
    · exact Or.inr (Or.inl (hx (Ioi_mem_nhds h)))
  have htail (p : ℝ≥0 → Prop) (hp : ∀ᶠ t in 𝓝[<] T,p t) :
      ∃ s<T, ∀ t, s ≤ t → t<T → p t ∧ |V t-v|<1 := by
    obtain ⟨l,hl,hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT).1 (hp.and hvnear)
    obtain ⟨s,hls,hst⟩ := exists_between (show l<T from hl)
    exact ⟨s,hst,fun t hst' htt => hsub ⟨hls.trans_le hst',htt⟩⟩
  let f (r : ℝ) := Real.cot (X r.toNNReal/2)
  have hsplit (s t : ℝ≥0) (hst : s ≤ t) (ht : t<T) :
      (∫ r in (s:ℝ)..t,f r)=V t-V s := by
    have hsI : IntervalIntegrable f volume 0 s := hI s (hst.trans_lt ht)
    have htI : IntervalIntegrable f volume 0 t := hI t ht
    have hh := intervalIntegral.integral_interval_sub_left htI hsI
    change (∫ r in (s:ℝ)..t,f r)=_
    rw [show V t=V 0+(∫ r in (0:ℝ)..t,f r) from hV t ht,
      show V s=V 0+(∫ r in (0:ℝ)..s,f r) from hV s (hst.trans_lt ht)]
    linarith
  have he (s t : ℝ≥0) (hst : s ≤ t) (ht : t<T)
      (hp : (∀ᵐ r ∂volume.restrict (Icc (s:ℝ) t), 0≤f r) ∨
        (∀ᵐ r ∂volume.restrict (Icc (s:ℝ) t), f r≤0)) :
      (∫ r in (s:ℝ)..t,|f r|)=|V t-V s| := by
    rcases hp with hp|hp
    · have he₁ : (∫ r in (s:ℝ)..t,|f r|)=∫ r in (s:ℝ)..t,f r := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)]
        exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp).mono fun _ hh => abs_of_nonneg hh
      have hnon := intervalIntegral.integral_nonneg_of_ae_restrict (NNReal.coe_le_coe.2 hst) hp
      rw [he₁,← abs_of_nonneg hnon,hsplit s t hst ht]
    · have he₁ : (∫ r in (s:ℝ)..t,|f r|)=∫ r in (s:ℝ)..t,-f r := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)]
        exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp).mono fun _ hh => abs_of_nonpos hh
      have hnon : 0≤∫ r in (s:ℝ)..t,-f r :=
        intervalIntegral.integral_nonneg_of_ae_restrict (NNReal.coe_le_coe.2 hst) (hp.mono fun _ hu => neg_nonneg.2 hu)
      rw [intervalIntegral.integral_neg,hsplit s t hst ht] at hnon
      rw [he₁,intervalIntegral.integral_neg,hsplit s t hst ht,abs_of_nonpos (neg_nonneg.1 hnon)]
  have hcomplete (s : ℝ≥0) (hs : s<T) (C : ℝ) (hC : 0≤C)
      (hCbound : ∀ t, s ≤ t → t<T → (∫ r in (s:ℝ)..t,|f r|)≤C) :
      ∃ K : ℝ,∀ t<T,(∫ r in (0:ℝ)..t,|f r|)≤K := by
    refine ⟨(∫ r in (0:ℝ)..s,|f r|)+C,fun t ht => ?_⟩
    by_cases hs' : t ≤ s
    · have hm := intervalIntegral.integral_mono_interval le_rfl t.2 (NNReal.coe_le_coe.2 hs')
        (ae_of_all _ fun _ => abs_nonneg _) (hI s hs).abs
      change (∫ r in (0:ℝ)..t,|f r|)≤∫ r in (0:ℝ)..s,|f r| at hm
      exact hm.trans (le_add_of_nonneg_right hC)
    · have hst := le_of_not_ge hs'
      have hI₂ : IntervalIntegrable (fun r => |f r|) volume s t := by
        apply (hI t ht).abs.mono_set
        rw [uIcc_of_le (NNReal.coe_le_coe.2 hst),uIcc_of_le (show (0:ℝ)≤t from t.2)]
        exact Icc_subset_Icc_left s.2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI s hs).abs hI₂]
      exact add_le_add le_rfl (hCbound t hst ht)
  rcases hcase with h|h|h
  · obtain ⟨s,hs,htail⟩ := htail _ h
    apply hcomplete s hs 2 (by norm_num)
    intro t hst ht
    have hp : ∀ᵐ r ∂volume.restrict (Icc (s:ℝ) t),0≤f r := by
      have hae := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left s.2) (hn t ht).1
      filter_upwards [hae,ae_restrict_mem measurableSet_Icc] with r hr hmem
      have hs' := (Real.le_toNNReal_iff_coe_le (s.2.trans hmem.1)).2 hmem.1
      have ht' := (Real.toNNReal_le_iff_le_coe.2 hmem.2).trans_lt ht
      exact GapTest.cot_half_nonneg hr.1 (htail _ hs' ht').1.le
    rw [he s t hst ht (Or.inl hp)]
    have h₁ := (htail s le_rfl hs).2
    have h₂ := (htail t hst ht).2
    exact (by
      have hh : |V t-V s| ≤|V t-v|+|V s-v| := by
        rw [show V t-V s=(V t-v)+(v-V s) by ring]
        simpa only [abs_sub_comm v (V s)] using abs_add_le (V t-v) (v-V s)
      linarith)
  · obtain ⟨s,hs,htail⟩ := htail _ h
    apply hcomplete s hs 2 (by norm_num)
    intro t hst ht
    have hp : ∀ᵐ r ∂volume.restrict (Icc (s:ℝ) t),f r≤0 := by
      have hae := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left s.2) (hn t ht).1
      filter_upwards [hae,ae_restrict_mem measurableSet_Icc] with r hr hmem
      have hs' := (Real.le_toNNReal_iff_coe_le (s.2.trans hmem.1)).2 hmem.1
      have ht' := (Real.toNNReal_le_iff_le_coe.2 hmem.2).trans_lt ht
      have hh := GapTest.cot_half_nonneg (sub_pos.2 hr.2) (by linarith [(htail _ hs' ht').1])
      rw [cot_half_turn_sub] at hh
      exact neg_nonneg.1 hh
    rw [he s t hst ht (Or.inr hp)]
    have h₁ := (htail s le_rfl hs).2
    have h₂ := (htail t hst ht).2
    rw [show V t-V s=(V t-v)+(v-V s) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_sub_comm v (V s)]; linarith)
  · obtain ⟨s,hs,htail⟩ := htail _ h
    let M := Real.cot ((π/2)/2)
    have hM : 0≤M := by
      have hh := GapTest.cot_half_nonneg (M := π/2) (by positivity) (by linarith [Real.pi_pos])
      exact hh
    apply hcomplete s hs (M*T) (mul_nonneg hM T.2)
    intro t hst ht
    -- Bound the integral of the absolute velocity itself.
    have hmono' := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s:ℝ)) (b := (t:ℝ))
      (f := fun r => |f r|) (C := M) (fun r hr => by
        rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)] at hr
        have hs' := (Real.le_toNNReal_iff_coe_le (s.2.trans hr.1.le)).2 hr.1.le
        have ht' := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans_lt ht
        have hh := GapPath.abs_cot_half_le_of_mem (ε := π/2) (by positivity) (by linarith [Real.pi_pos])
          (htail _ hs' ht').1
        simpa only [f,M,Real.norm_eq_abs,abs_abs] using hh)
    have hmono'' : |(∫ r in (s:ℝ)..t,|f r|)|≤M*((t:ℝ)-s) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] using hmono'
    calc
      _ ≤ |(∫ r in (s:ℝ)..t,|f r|)| := le_abs_self _
      _ ≤ M*((t:ℝ)-s) := hmono''
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [NNReal.coe_le_coe.2 ht.le,s.2]) hM

end IGBlueprint.Lib.N21_1Pair
