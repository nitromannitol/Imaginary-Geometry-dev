import IGBlueprint.Lib.N29_4Hull
import IGBlueprint.ForceMeans

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A convergent sequence of observation cuts gives kernel convergence of their
actual exteriors, preserving every compact survivor and the forward map and derivative. -/
theorem actual_kernel_seq {a : HalfPath} (ha : a.valid) {t T : ℝ≥0} (htT : t ≤ T)
    {s : ℕ → ℝ≥0} (hs : Tendsto s atTop (𝓝 t)) (hsT : ∀ n, s n ≤ T) :
    (∀ C : Set ℂ, IsCompact C → C ⊆ a.exterior t → ∀ᶠ n in atTop, C ⊆ a.exterior (s n)) ∧
    TendstoLocallyUniformlyOn (fun n => a.g (s n)) (a.g t) atTop (a.exterior t) ∧
    TendstoLocallyUniformlyOn (fun n => deriv (a.g (s n))) (deriv (a.g t)) atTop (a.exterior t) := by
  obtain ⟨R,hR,w₀,hbd,hker⟩ := N29_3C.kernel_seq ha.1 htT hs hsT
  have hK := prefix_hull ha t
  refine ⟨fun C hC hsub => ?_,?_,?_⟩
  · rw [exterior_eq_fill ha] at hsub
    have he := hker.eventually_subset (hK.H_diff_ne_singleton w₀) hC hsub
    exact he.mono fun n hn => by rw [exterior_eq_fill ha]; exact hn
  · rw [exterior_eq_fill ha]
    exact tendstoLocallyUniformlyOn_of_kernelConvergesTo_H (fun n => prefix_hull ha (s n)) hK hbd
      (fun n => actual_mapOut ha (s n)) (actual_mapOut ha t) hker
  · rw [exterior_eq_fill ha]
    exact tendstoLocallyUniformlyOn_deriv_of_kernelConvergesTo_H (fun n => prefix_hull ha (s n)) hK hbd
      (fun n => actual_mapOut ha (s n)) (actual_mapOut ha t) hker

/-- Every compact survivor persists over a strictly later observation cut. -/
theorem compact_survives_later {a : HalfPath} (ha : a.valid) {t : ℝ≥0} {C : Set ℂ}
    (hC : IsCompact C) (hsub : C ⊆ a.exterior t) : ∃ u > t, C ⊆ a.exterior u := by
  let s : ℕ → ℝ≥0 := fun n => t+1/((n : ℝ≥0)+1)
  have hs : Tendsto s atTop (𝓝 t) := by
    apply NNReal.tendsto_coe.1
    push_cast [s]
    simpa only [add_zero] using (tendsto_const_nhds (x := (t : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsT (n : ℕ) : s n ≤ t+1 := by
    dsimp [s]
    apply add_le_add_right
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ≥0)+1)).2
    rw [one_mul]
    exact le_add_of_nonneg_left (show 0 ≤ (n : ℝ≥0) from zero_le)
  have h := (actual_kernel_seq ha (t := t) (T := t+1) (by simp) hs hsT).1 C hC hsub
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨s n,by dsimp [s]; exact lt_add_of_pos_right _ (by positivity),hn⟩

/-- On a valid path the tests survive precisely strictly before their joint lifetime. -/
theorem survives_iff_lifetime {a : HalfPath} (ha : a.valid) (φ ψ : HTest) (t : ℝ≥0) :
    (a.survives φ t ∧ a.survives ψ t) ↔ (t : WithTop ℝ≥0) < a.lifetime φ ψ := by
  constructor
  · intro h
    obtain ⟨u,htu,hu⟩ := compact_survives_later ha
      (φ.hasCompactSupport.union ψ.hasCompactSupport) (union_subset h.1 h.2)
    have hbound : (u : WithTop ℝ≥0) ≤ a.lifetime φ ψ := by
      unfold HalfPath.lifetime
      apply le_iInf
      intro v
      apply le_iInf
      intro hv
      by_contra h
      have huv : v ≤ u := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
      have hs := hu.trans (exterior_antitone ha huv)
      exact hv ⟨subset_union_left.trans hs,subset_union_right.trans hs⟩
    exact (WithTop.coe_lt_coe.2 htu).trans_le hbound
  · intro h
    by_contra hn
    have hb : a.lifetime φ ψ ≤ (t : WithTop ℝ≥0) :=
      (iInf_le _ t).trans (iInf_le _ hn)
    exact (not_lt_of_ge hb) h

end IGBlueprint.Lib.N29_4
