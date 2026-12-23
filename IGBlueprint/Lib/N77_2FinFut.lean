import IGBlueprint.Lib.N77_2FinFree
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.SphereTopology

/-!
# Node 77.2: the projected line has the future property

`Cuts.acc0`, `Cuts.mem_ex` (all later points off the past are in the exterior) and `Cuts.fut`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

theorem pt_cont : Continuous pt := OnePoint.continuous_coe

/-- Connected sets off the past are in the exterior once they meet it. -/
theorem subset_ex {γ : ℝ → ℂ} {s : ℝ} {N : Set ℂ} (hN : IsPreconnected N) (hd : Disjoint N (seg γ s)) {z : ℂ}
    (hz : z ∈ N) (hzE : pt z ∈ Ex γ s) : pt '' N ⊆ Ex γ s := by
  have h1 : pt '' N ⊆ (pt '' seg γ s)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    exact disjoint_left.1 hd hw (OnePoint.coe_injective e ▸ hw')
  have h2 := (hN.image _ pt_cont.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hz) h1
  rw [Ex, unboundedComp, connectedComponentIn_eq hzE]
  exact h2

theorem not_mem_of_ex {γ : ℝ → ℂ} {s : ℝ} {z : ℂ} (h : pt z ∈ Ex γ s) : z ∉ seg γ s := fun hz =>
  connectedComponentIn_subset _ _ h (mem_image_of_mem _ hz)

theorem isOpen_ex {γ : ℝ → ℂ} (hc : Continuous γ) (h0 : Tendsto γ atBot (𝓝 0)) (s : ℝ) : IsOpen (Ex γ s) :=
  ((isCompact_seg hc h0 s).image pt_cont).isClosed.isOpen_compl.connectedComponentIn

theorem far_ex {γ : ℝ → ℂ} (hc : Continuous γ) (h0 : Tendsto γ atBot (𝓝 0)) (s : ℝ) :
    ∀ᶠ z in Bornology.cobounded ℂ, pt z ∈ Ex γ s :=
  N74_1Ray.tendsto_pt_cobounded.eventually ((isOpen_ex hc h0 s).mem_nhds (N21_3.pole_mem_unboundedComp _))

namespace Cuts

variable {f : ℝ → ℂ} (h : Cuts f)
include h

theorem gcont : Continuous (Complex.exp ∘ f) := Complex.continuous_exp.comp h.line.cont

theorem gzero : Tendsto (Complex.exp ∘ f) atBot (𝓝 0) :=
  Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 h.line.lo)

theorem ginf : Tendsto (Complex.exp ∘ f) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [Function.comp_def, Complex.norm_exp]
  exact Real.tendsto_exp_atTop.comp h.line.hi

theorem off_dense {a b : ℝ} (hab : a < b) (s : ℝ) (hs : s ≤ a) :
    ∃ u ∈ Ioo a b, (Complex.exp ∘ f) u ∉ seg (Complex.exp ∘ f) s := by
  obtain ⟨u, hu, hn⟩ := h.thin a b hab
  refine ⟨u, hu, fun hc => ?_⟩
  obtain ⟨n, v, hv, e⟩ := exp_mem_seg.1 hc
  by_cases h0 : n = 0
  · subst h0
    have : v = u := h.line.inj (by simpa [deck] using e)
    linarith [hu.1]
  · exact hn n h0 ⟨v, e⟩

/-- **Small connected sets off the past.** -/
theorem acc0 {s t : ℝ} (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Set ℂ, IsPreconnected N ∧ N ⊆ ball ((Complex.exp ∘ f) t) ε ∧ Disjoint N (seg (Complex.exp ∘ f) s) ∧
      ∀ᶠ u in 𝓝 t, s < u → (Complex.exp ∘ f) u ∉ seg (Complex.exp ∘ f) s → (Complex.exp ∘ f) u ∈ N := by
  obtain ⟨ε', hε', hexp⟩ := Metric.mem_nhds_iff.1
    (Complex.continuous_exp.continuousAt.preimage_mem_nhds (ball_mem_nhds (Complex.exp (f t)) hε))
  obtain ⟨E, hE, ρ, hρ, hfree⟩ := h.free_side hst
  obtain ⟨W, hWc, hWE, r₀, hr₀, hrW⟩ := half_disk h.line t hE (lt_min hε' hρ)
  set r := min r₀ ε'
  have hr : 0 < r := lt_min hr₀ hε'
  set O : Set ℂ := Complex.exp ⁻¹' (seg (Complex.exp ∘ f) s)ᶜ with hOdef
  have hO : IsOpen O := (isCompact_seg h.gcont h.gzero s).isClosed.isOpen_compl.preimage Complex.continuous_exp
  have hfE : ∀ u, f u ∈ closure E := fun u => by
    have := h.line.subset_closure_sides (mem_range_self u)
    rcases hE with rfl | rfl
    exacts [this.1, this.2]
  have hWO : W ⊆ O := fun z hz hz' => by
    obtain ⟨n, u, hu, e⟩ := exp_mem_seg.1 hz'
    exact hfree z ⟨(hWE hz).1, ball_subset_ball (min_le_right _ _) (hWE hz).2⟩ n u hu e
  let T : Set ℝ := {u | f u ∈ O ∩ ball (f t) r}
  have hδ : ∀ u : T, ∃ δ > 0, ball (f u) δ ⊆ O ∩ ball (f t) r := fun u =>
    Metric.mem_nhds_iff.1 ((hO.inter isOpen_ball).mem_nhds u.2)
  choose δ hδ0 hδs using hδ
  have hmeet : ∀ z d, 0 < d → z ∈ closure E → ball z d ⊆ ball (f t) r → (W ∩ ball z d).Nonempty := by
    intro z d hd hz hb
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 hz _ (ball_mem_nhds z hd)
    exact ⟨w, hrW ⟨hw2, ball_subset_ball (min_le_left _ _) (hb hw1)⟩, hw1⟩
  obtain ⟨w₀, hw₀, -⟩ := hmeet (f t) r hr (hfE t) subset_rfl
  let N' : Set ℂ := W ∪ ⋃ u : T, ball (f u) (δ u)
  have hN'c : IsPreconnected N' := by
    refine isPreconnected_of_forall w₀ fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨W, subset_union_left, hw₀, hy, hWc⟩
    · obtain ⟨u, hu⟩ := mem_iUnion.1 hy
      refine ⟨W ∪ ball (f u) (δ u), union_subset_union_right _ (subset_iUnion (fun u : T => ball (f u) (δ u)) u),
        Or.inl hw₀, Or.inr hu, ?_⟩
      exact hWc.union' (hmeet _ _ (hδ0 u) (hfE u) fun z hz => (hδs u hz).2) (convex_ball _ _).isPreconnected
  have hN'O : N' ⊆ O ∩ ball (f t) ε' := by
    refine union_subset (fun z hz => ⟨hWO hz, ball_subset_ball (min_le_left _ _) (hWE hz).2⟩) ?_
    exact iUnion_subset fun u z hz => ⟨(hδs u hz).1, ball_subset_ball (min_le_right _ _) (hδs u hz).2⟩
  refine ⟨Complex.exp '' N', hN'c.image _ Complex.continuous_exp.continuousOn, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hexp (hN'O hz).2
  · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact (hN'O hz).1
  · filter_upwards [h.line.cont.continuousAt.eventually (ball_mem_nhds (f t) hr)] with u hu _ hu2
    have huT : u ∈ T := ⟨hu2, hu⟩
    exact ⟨f u, Or.inr (mem_iUnion.2 ⟨⟨u, huT⟩, mem_ball_self (hδ0 _)⟩), rfl⟩

/-- All later points off the past are in the exterior. -/
theorem mem_ex {s u : ℝ} (hsu : s < u) (hu : (Complex.exp ∘ f) u ∉ seg (Complex.exp ∘ f) s) :
    pt ((Complex.exp ∘ f) u) ∈ Ex (Complex.exp ∘ f) s := by
  set γ := Complex.exp ∘ f with hγ
  let A : Set ℝ := {t | ∀ᶠ u in 𝓝 t, s < u → γ u ∉ seg γ s → pt (γ u) ∈ Ex γ s}
  let B : Set ℝ := {t | ∀ᶠ u in 𝓝 t, s < u → γ u ∉ seg γ s → pt (γ u) ∉ Ex γ s}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hB : IsOpen B := isOpen_setOfPred_eventually_nhds
  have hcov : Ici s ⊆ A ∪ B := fun t ht => by
    obtain ⟨N, hN, -, hNd, hNe⟩ := h.acc0 (show s ≤ t from ht) one_pos
    by_cases hm : ∃ z ∈ N, pt z ∈ Ex γ s
    · obtain ⟨z, hz, hzE⟩ := hm
      left
      filter_upwards [hNe] with v hv h1 h2
      exact subset_ex hN hNd hz hzE (mem_image_of_mem _ (hv h1 h2))
    · right
      filter_upwards [hNe] with v hv h1 h2 h3
      exact hm ⟨_, hv h1 h2, h3⟩
  have hfar : ∃ t, s ≤ t ∧ t ∈ A := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h.ginf.eventually (far_ex h.gcont h.gzero s))
    refine ⟨max s (T + 1), le_max_left _ _, ?_⟩
    filter_upwards [Ioi_mem_nhds (show T < max s (T + 1) from (lt_add_one T).trans_le (le_max_right _ _))]
      with v hv _ _ using hT v (le_of_lt hv)
  have key : Ici s ∩ B = ∅ := by
    by_contra hne
    obtain ⟨tb, htb, hBb⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨ta, hta, hAa⟩ := hfar
    obtain ⟨t, ht, htA, htB⟩ := isPreconnected_Ici A B hA hB hcov ⟨ta, hta, hAa⟩ ⟨tb, htb, hBb⟩
    obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.1 (htA.and htB)
    obtain ⟨v, hv, hvs⟩ := h.off_dense (show t < t + d by linarith) s ht
    have h1 := hb (show dist v t < d by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2])
    have h2 : s < v := lt_of_le_of_lt ht hv.1
    exact h1.2 h2 hvs (h1.1 h2 hvs)
  have huA : u ∈ A := (hcov hsu.le).resolve_right fun hb => by
    have : u ∈ Ici s ∩ B := ⟨hsu.le, hb⟩
    rw [key] at this; exact this
  exact huA.self_of_nhds hsu hu

theorem fut : Fut (Complex.exp ∘ f) where
  cont := h.gcont
  zero := h.gzero
  inf := h.ginf
  ne t := Complex.exp_ne_zero _
  dense s a b hs hab := by
    obtain ⟨u, hu, hn⟩ := h.off_dense hab s hs
    exact ⟨u, hu, h.mem_ex (hs.trans_lt hu.1) hn⟩
  acc s t hst ε hε := by
    obtain ⟨N, hN, hNb, hNd, hNe⟩ := h.acc0 hst hε
    refine ⟨N, hN, hNb, ?_, hNe.mono fun u hu h1 h2 => hu h1 (not_mem_of_ex h2)⟩
    obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.1 hNe
    obtain ⟨v, hv, hvs⟩ := h.off_dense (show t < t + d by linarith) s hst
    have h2 : s < v := lt_of_le_of_lt hst hv.1
    have h1 := hb (show dist v t < d by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2]) h2 hvs
    exact subset_ex hN hNd h1 (h.mem_ex h2 hvs)

end Cuts

end IGBlueprint.Lib.N77_2Fin
