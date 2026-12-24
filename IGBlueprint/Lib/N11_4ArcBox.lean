import IGBlueprint.Lib.N30_1ArcSphereChart

/-!
# Node 11.4: coordinates at a point of a simple arc

A simple planar arc is flat near each of its open points, and the coordinates can be chosen so small that the
arc meets the disc of radius ten only in one interval of the real line, traversed forwards.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations

namespace IGBlueprint.Lib.N11_4AB

/-- A straightening along which the arc runs forwards. -/
theorem exists_forward {w : ℝ → ℂ} (hw : ContinuousOn w (Icc 0 1)) (hi : InjOn w (Icc 0 1)) {s₀ : ℝ}
    (hs : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = w s₀ ∧ (∀ s ∈ Ioo (0 : ℝ) 1, G ((G.symm (w s)).re) = w s) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, w s = G t) ∧
      StrictMonoOn (fun s => (G.symm (w s)).re) (Ioo 0 1) := by
  obtain ⟨G, hG0, hG⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hw hi
    (p := w s₀) (mem_image_of_mem w hs)
  change G '' (Complex.ofReal '' Ioo (-1) 1) = w '' Ioo 0 1 at hG
  have h1 : ∀ s ∈ Ioo (0 : ℝ) 1, G ((G.symm (w s)).re) = w s := by
    intro s hs
    have : w s ∈ G '' (Complex.ofReal '' Ioo (-1) 1) := by
      rw [hG]
      exact mem_image_of_mem w hs
    obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := this
    rw [← ht, G.symm_apply_apply, Complex.ofReal_re]
  have h2 : ∀ t ∈ Ioo (-1 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, w s = G t := by
    intro t ht
    have : G t ∈ w '' Ioo 0 1 := by
      rw [← hG]
      exact mem_image_of_mem G (mem_image_of_mem Complex.ofReal ht)
    exact this
  have hc : ContinuousOn (fun s => (G.symm (w s)).re) (Ioo 0 1) :=
    Complex.continuous_re.comp_continuousOn
      (G.symm.continuous.comp_continuousOn (hw.mono Ioo_subset_Icc_self))
  have hinj : InjOn (fun s => (G.symm (w s)).re) (Ioo 0 1) := by
    intro a ha b hb h
    refine hi (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) ?_
    change (G.symm (w a)).re = (G.symm (w b)).re at h
    rw [← h1 a ha, ← h1 b hb, h]
  rcases hc.strictMonoOn_of_injOn_Ioo zero_lt_one hinj with hm | hm
  · exact ⟨G, hG0, h1, h2, hm⟩
  · set G' : ℂ ≃ₜ ℂ := (Homeomorph.neg ℂ).trans G with hG'
    have happ : ∀ z, G' z = G (-z) := fun _ => rfl
    have hsymm : ∀ z, G'.symm z = -G.symm z := fun _ => rfl
    refine ⟨G', ?_, fun s hs => ?_, fun t ht => ?_, fun a ha b hb hab => ?_⟩
    · rw [happ, neg_zero, hG0]
    · rw [happ, hsymm, Complex.neg_re, Complex.ofReal_neg, neg_neg, h1 s hs]
    · obtain ⟨s, hs, he⟩ := h2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨s, hs, ?_⟩
      rw [happ, he, Complex.ofReal_neg]
    · show (G'.symm (w a)).re < (G'.symm (w b)).re
      rw [hsymm, hsymm, Complex.neg_re, Complex.neg_re]
      exact neg_lt_neg (hm ha hb hab)

/-- **Coordinates along a simple arc.** The point `x` of the real line, `|x| ≤ 10`, is the point of the arc
at time `σ x`, and the arc meets the disc of radius ten nowhere else. -/
theorem exists_arc_box {w : ℝ → ℂ} (hw : ContinuousOn w (Icc 0 1)) (hi : InjOn w (Icc 0 1)) {s₀ : ℝ}
    (hs : s₀ ∈ Ioo (0 : ℝ) 1) {U : Set ℂ} (hU : IsOpen U) (hz : w s₀ ∈ U) :
    ∃ H : ℂ ≃ₜ ℂ, ∃ σ : ℝ → ℝ, H '' closedBall 0 10 ⊆ U ∧ σ 0 = s₀ ∧
      StrictMonoOn σ (Icc (-10) 10) ∧ ContinuousOn σ (Icc (-10) 10) ∧
      MapsTo σ (Icc (-10) 10) (Ioo 0 1) ∧ (∀ x ∈ Icc (-10 : ℝ) 10, w (σ x) = H x) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ H '' closedBall 0 10 → ∃ x ∈ Icc (-10 : ℝ) 10, s = σ x := by
  obtain ⟨G, hG0, h1, h2, hm⟩ := exists_forward hw hi hs
  set τ : ℝ → ℝ := fun s => (G.symm (w s)).re with hτ
  have hτ0 : τ s₀ = 0 := by
    show (G.symm (w s₀)).re = 0
    rw [← hG0, G.symm_apply_apply, Complex.zero_re]
  have hend : ∀ c : ℝ, c ∈ Icc (0 : ℝ) 1 → c ∉ Ioo (0 : ℝ) 1 → 0 < ‖G.symm (w c)‖ := by
    intro c hc hc'
    rw [norm_pos_iff]
    intro h
    have : w c = w s₀ := by
      rw [← hG0, ← h, G.apply_symm_apply]
    exact hc' (hi hc (Ioo_subset_Icc_self hs) this ▸ hs)
  have ha := hend 0 (left_mem_Icc.2 zero_le_one) (fun h => lt_irrefl _ h.1)
  have hb := hend 1 (right_mem_Icc.2 zero_le_one) (fun h => lt_irrefl _ h.2)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage G.continuous) 0
    (show G 0 ∈ U by rw [hG0]; exact hz)
  set m := min (min r 1) (min ‖G.symm (w 0)‖ ‖G.symm (w 1)‖) with hm'
  have hm0 : 0 < m := lt_min (lt_min hr one_pos) (lt_min ha hb)
  have hmr : m ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hma : m ≤ ‖G.symm (w 0)‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hmb : m ≤ ‖G.symm (w 1)‖ := (min_le_right _ _).trans (min_le_right _ _)
  set ε := m / 20 with hε
  have hε0 : 0 < ε := by positivity
  set H : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (ε : ℂ) (by exact_mod_cast hε0.ne')).trans G with hH
  have happ : ∀ z, H z = G ((ε : ℂ) * z) := fun _ => rfl
  have hsmall : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 10 → ‖(ε : ℂ) * z‖ < m := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have : ε * ‖z‖ ≤ ε * 10 := mul_le_mul_of_nonneg_left hz hε0.le
    exact this.trans_lt (by rw [hε]; linarith)
  have hreal : ∀ x ∈ Icc (-10 : ℝ) 10, (x : ℂ) ∈ closedBall (0 : ℂ) 10 := by
    intro x hx
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 hx
  have hrange : ∀ x ∈ Icc (-10 : ℝ) 10, ∃ s ∈ Ioo (0 : ℝ) 1, τ s = ε * x := by
    intro x hx
    have h := (hsmall _ (hreal x hx)).trans_le hm1
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h
    obtain ⟨s, hs, he⟩ := h2 (ε * x) h
    refine ⟨s, hs, ?_⟩
    show (G.symm (w s)).re = ε * x
    rw [he, G.symm_apply_apply, Complex.ofReal_re]
  set σ : ℝ → ℝ := fun x => Function.invFunOn τ (Ioo 0 1) (ε * x) with hσ
  have hσ1 : ∀ x ∈ Icc (-10 : ℝ) 10, σ x ∈ Ioo (0 : ℝ) 1 ∧ τ (σ x) = ε * x := fun x hx =>
    Function.invFunOn_pos (hrange x hx)
  have hσw : ∀ x ∈ Icc (-10 : ℝ) 10, w (σ x) = H x := by
    intro x hx
    rw [happ, ← Complex.ofReal_mul, ← (hσ1 x hx).2]
    exact (h1 _ (hσ1 x hx).1).symm
  have h00 : (0 : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨by norm_num, by norm_num⟩
  refine ⟨H, σ, ?_, ?_, ?_, ?_, fun x hx => (hσ1 x hx).1, hσw, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [happ]
    exact hrU (mem_ball_zero_iff.2 ((hsmall z hz).trans_le hmr))
  · refine hm.injOn (hσ1 0 h00).1 hs ?_
    rw [(hσ1 0 h00).2, hτ0, mul_zero]
  · intro x hx y hy hxy
    refine (hm.lt_iff_lt (hσ1 x hx).1 (hσ1 y hy).1).1 ?_
    change τ (σ x) < τ (σ y)
    rw [(hσ1 x hx).2, (hσ1 y hy).2]
    exact mul_lt_mul_of_pos_left hxy hε0
  · intro x₀ hx₀
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Icc (0 : ℝ) 1) ?_ fun y hy hc => ?_
    · exact eventually_nhdsWithin_of_forall fun x hx => Ioo_subset_Icc_self (hσ1 x hx).1
    · obtain ⟨u, hu, hut⟩ := mapClusterPt_iff_ultrafilter.1 hc
      have hmem : ∀ᶠ x in (u : Filter ℝ), x ∈ Icc (-10 : ℝ) 10 := hu self_mem_nhdsWithin
      have hA : Tendsto (fun x => w (σ x)) u (𝓝 (w y)) :=
        (hw y hy).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hut, hmem.mono fun x hx => Ioo_subset_Icc_self (hσ1 x hx).1⟩)
      have hB : Tendsto (fun x => w (σ x)) u (𝓝 (H x₀)) := by
        have : Tendsto (fun x : ℝ => H x) u (𝓝 (H x₀)) :=
          ((H.continuous.comp Complex.continuous_ofReal).tendsto x₀).mono_left
            (hu.trans nhdsWithin_le_nhds)
        exact this.congr' (hmem.mono fun x hx => (hσw x hx).symm)
      refine hi hy (Ioo_subset_Icc_self (hσ1 x₀ hx₀).1) ?_
      rw [hσw x₀ hx₀]
      exact tendsto_nhds_unique hA hB
  · rintro s hs' ⟨z, hz, he⟩
    have hsz : G.symm (w s) = (ε : ℂ) * z := by
      rw [← he, happ, G.symm_apply_apply]
    have hlt : ‖G.symm (w s)‖ < m := by
      rw [hsz]
      exact hsmall z hz
    have hsI : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hs'.1 fun h => ?_, lt_of_le_of_ne hs'.2 fun h => ?_⟩
      · rw [← h] at hlt
        exact absurd hlt (not_lt.2 hma)
      · rw [h] at hlt
        exact absurd hlt (not_lt.2 hmb)
    have hτs : G.symm (w s) = (τ s : ℂ) := by
      apply G.injective
      rw [G.apply_symm_apply]
      exact (h1 s hsI).symm
    have hz' : z = ((τ s / ε : ℝ) : ℂ) := by
      have h : (ε : ℂ) * z = (τ s : ℂ) := hsz.symm.trans hτs
      have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
      rw [Complex.ofReal_div, ← h, mul_div_cancel_left₀ z hεc]
    have hx : τ s / ε ∈ Icc (-10 : ℝ) 10 := by
      rw [hz', mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le] at hz
      exact hz
    refine ⟨τ s / ε, hx, hm.injOn hsI (hσ1 _ hx).1 ?_⟩
    rw [(hσ1 _ hx).2, mul_div_cancel₀ _ hε0.ne']

end IGBlueprint.Lib.N11_4AB
