import IGBlueprint.Lib.N27_6FinDia
import IGBlueprint.Lib.N27_6FinCut
import IGBlueprint.Lib.N27_6FinPth
import IGBlueprint.Lib.N27_6FinArm

/-!
# Node 27.6: the incident sectors

`Cut.arc`: the end of a cut ray, read from its end and continued by the wall, is a simple arc. `Cut.sector`: it has a sector on
each side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N24_3Fin hiding back
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall nst mem_H Rig

variable {W : WallCollar} {U : Window} {γ : Ray} {s x : ℝ} {p : Seed} {j : ℤ}

/-- After the cut the ray is simple and does not meet its past. -/
theorem Cut.free (C : Cut W U γ s x) (h : Fine U γ) (hW : bankChart (points U) W.r W.f)
    (hbc : ContinuousOn W.branch (halfDisk W.r)) (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) {t u : ℝ}
    (ht : t ∈ Alive U γ) (hst : s < t) (hut : u < t) : posAt U γ u ≠ posAt U γ t := fun he => by
  rcases le_or_gt u s with h1 | h1
  · exact C.off t ht hst u h1 he
  · exact hut.ne (simple_coll h hW hbc hba ht (fun y hy => C.inn y (low_alive ht hy.2) (h1.le.trans hy.1)) hut.le he)

/-- **The arc.** -/
theorem Cut.arc' (C : Cut W U γ s x) (h : Fine U γ) (hW : bankChart (points U) W.r W.f)
    (hbc : ContinuousOn W.branch (halfDisk W.r)) (hba : ∀ z ∈ halfDisk W.r, ArgOf (W.branch z) (W.f z)) (e : Side) :
    ∃ (p : ℝ → ℂ) (d : ℝ) (τ : ℝ → ℝ), 0 < d ∧ |x| + d < W.r ∧ ContinuousOn p (Icc (-d) d) ∧ InjOn p (Icc (-d) d) ∧
      (∀ u ∈ Icc (-d) d, e.sign * u ≤ 0 → p u = ((x + u : ℝ) : ℂ)) ∧
      StrictAntiOn τ (Ioc 0 1) ∧ MapsTo τ (Ioc 0 1) (Alive U γ ∩ Ici s) ∧
      (∀ t ∈ Alive U γ, s ≤ t → ∃ u ∈ Ioc (0 : ℝ) 1, τ u = t) ∧
      ∀ u ∈ Icc (-d) d, 0 < e.sign * u → e.sign * u / d ∈ Ioc (0 : ℝ) 1 ∧
        p u = W.inv (posAt U γ (τ (e.sign * u / d))) := by
  have hw := h.walks
  have ho := isOpen_alive hw
  obtain ⟨τ, h1, h2, h3, h4, h5, h6⟩ := clock ho (fun t ht => low_alive ht) C.mem
  have hxr : |x| < W.r := abs_lt.2 C.hx
  set σ := e.sign with hσ
  have hss : σ * σ = 1 := sgn_sq e
  have hsa : |σ| = 1 := sgn_abs e
  set d := (W.r - |x|) / 2 with hd
  have hd0 : 0 < d := by linarith
  let β : ℝ → ℂ := fun t => W.inv (posAt U γ t)
  let q : ℝ → ℂ := fun u => if 0 < σ * u then β (τ (σ * u / d)) else ((x + u : ℝ) : ℂ)
  have hβ : ∀ t ∈ Alive U γ, s ≤ t → β t ∈ halfDisk W.r ∧ W.f (β t) = posAt U γ t := fun t ht hst => winv_mem (C.inn t ht hst)
  have hdiv : ∀ u ∈ Icc (-d) d, 0 < σ * u → σ * u / d ∈ Ioc (0 : ℝ) 1 := fun u hu h0 => by
    refine ⟨div_pos h0 hd0, (div_le_one hd0).2 ?_⟩
    have := le_abs_self (σ * u); rw [abs_mul, hsa, one_mul] at this
    exact this.trans (abs_le.2 hu)
  have hneg : ∀ u, σ * u ≤ 0 → q u = ((x + u : ℝ) : ℂ) := fun u hu => ite_eq_right (not_lt.2 hu)
  have hpos : ∀ u, 0 < σ * u → q u = β (τ (σ * u / d)) := fun u hu => ite_eq_left hu
  have hpc : ∀ t ∈ Alive U γ, ContinuousAt (posAt U γ) t := fun t ht => hw.continuousAt_pos ht
  have hβc : ContinuousOn β (Alive U γ ∩ Ici s) :=
    (continuousOn_winv hW).comp (fun t ht => (hpc t ht.1).continuousWithinAt) fun t ht => C.inn t ht.1 ht.2
  refine ⟨q, d, τ, hd0, by linarith, ?_, ?_, fun u _ hu => hneg u hu, h2, h3, h5, fun u hu h0 => ⟨hdiv u hu h0, hpos u h0⟩⟩
  · -- continuity
    have hcup : Icc (-d) d = (Icc (-d) d ∩ {u | σ * u ≤ 0}) ∪ (Icc (-d) d ∩ {u | 0 ≤ σ * u}) := by
      rw [← inter_union_distrib_left]
      refine (inter_eq_left.2 fun u _ => ?_).symm
      exact le_total (σ * u) 0
    have hq0 : q 0 = (x : ℂ) := by rw [hneg 0 (by simp)]; simp
    rw [hcup]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.inter (isClosed_le (by fun_prop) continuous_const))
      (isClosed_Icc.inter (isClosed_le continuous_const (by fun_prop)))
    · refine ContinuousOn.congr (f := fun u : ℝ => ((x + u : ℝ) : ℂ)) (by fun_prop) fun u hu => hneg u hu.2
    · intro u hu
      rcases eq_or_lt_of_le (show 0 ≤ σ * u from hu.2) with h0 | h0
      · have hu0 : u = 0 := by
          have := congrArg (σ * ·) h0; simp only [mul_zero, ← mul_assoc, hss, one_mul] at this; exact this.symm
        rw [hu0]
        show Tendsto q _ (𝓝 (q 0))
        rw [hq0]
        have h7 : Tendsto (fun u : ℝ => σ * u / d) (𝓝[{u | 0 < σ * u}] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Continuous fun u : ℝ => σ * u / d := by fun_prop
            have h8 := this.tendsto 0
            simp only [mul_zero, zero_div] at h8
            exact h8.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu using div_pos hu hd0
        have h8 : Tendsto q (𝓝[{u | 0 < σ * u}] 0) (𝓝 (x : ℂ)) := by
          refine ((C.lim.comp h6).comp h7).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu using (hpos u hu).symm
        have h9 : Tendsto q (𝓝[{0}] 0) (𝓝 (x : ℂ)) := by
          rw [nhdsWithin_singleton, ← hq0]; exact tendsto_pure_nhds q 0
        refine (h9.sup h8).mono_left ?_
        rw [← nhdsWithin_union]
        refine nhdsWithin_mono _ fun u hu => ?_
        rcases eq_or_lt_of_le (show 0 ≤ σ * u from hu.2) with h0 | h0
        · left
          have := congrArg (σ * ·) h0; simp only [mul_zero, ← mul_assoc, hss, one_mul] at this; exact this.symm
        · exact Or.inr h0
      · have h7 : ContinuousWithinAt (fun u : ℝ => β (τ (σ * u / d))) (Icc (-d) d ∩ {u | 0 < σ * u}) u :=
          (hβc.comp (h1.comp (f := fun u : ℝ => σ * u / d) (by fun_prop) fun v hv => hdiv v hv.1 hv.2)
            fun v hv => h3 (hdiv v hv.1 hv.2)) u ⟨hu.1, h0⟩
        have h8 : ContinuousWithinAt q (Icc (-d) d ∩ {u | 0 < σ * u}) u :=
          h7.congr (fun v hv => hpos v hv.2) (hpos u h0)
        have h9 : IsOpen {u : ℝ | 0 < σ * u} := isOpen_lt continuous_const (by fun_prop)
        exact (h8.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (h9.mem_nhds h0))).mono inter_subset_left
  · -- injectivity
    have key : ∀ u ∈ Icc (-d) d, ∀ v ∈ Icc (-d) d, 0 < σ * u → q u = q v → u = v := fun u hu v hv h0 he => by
      have a1 := h3 (hdiv u hu h0)
      by_cases h7 : 0 < σ * v
      · have a2 := h3 (hdiv v hv h7)
        rw [hpos u h0, hpos v h7] at he
        have he := congrArg W.f he
        rw [(hβ _ a1.1 a1.2).2, (hβ _ a2.1 a2.2).2] at he
        have h8 : τ (σ * u / d) = τ (σ * v / d) := by
          have hin : ∀ {a b : ℝ}, a ∈ Alive U γ ∩ Ici s → b ∈ Alive U γ ∩ Ici s → a ≤ b → posAt U γ a = posAt U γ b → a = b :=
            fun {a b} ha hb hab hh => simple_coll h hW hbc hba hb.1
              (fun y hy => C.inn y (low_alive hb.1 hy.2) (le_trans ha.2 hy.1)) hab hh
          rcases le_total (τ (σ * u / d)) (τ (σ * v / d)) with h9 | h9
          · exact hin a1 a2 h9 he
          · exact (hin a2 a1 h9 he.symm).symm
        have h9 := h2.injOn (hdiv u hu h0) (hdiv v hv h7) h8
        have h10 := (div_left_inj' hd0.ne').1 h9
        have := congrArg (σ * ·) h10; simpa only [← mul_assoc, hss, one_mul] using this
      · rw [hpos u h0, hneg v (not_lt.1 h7)] at he
        have h8 : 0 < (β (τ (σ * u / d))).im := (hβ _ a1.1 a1.2).1.1
        rw [he, Complex.ofReal_im] at h8
        exact absurd h8 (lt_irrefl _)
    intro u hu v hv he
    by_cases h0 : 0 < σ * u
    · exact key u hu v hv h0 he
    · by_cases h7 : 0 < σ * v
      · exact (key v hv u hu h7 he.symm).symm
      · rw [hneg u (not_lt.1 h0), hneg v (not_lt.1 h7)] at he
        have := Complex.ofReal_injective he; linarith

end IGBlueprint.Lib.N27_6Fin
