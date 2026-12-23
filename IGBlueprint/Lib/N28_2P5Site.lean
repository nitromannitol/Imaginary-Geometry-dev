import IGBlueprint.Lib.N28_2P5Core
import IGBlueprint.Lib.N28_2P5Loop
import IGBlueprint.Lib.N27_5FinRegion

/-!
# Node 28.2, the landing chart: from a corner to the landing

`Site a u t s y δ D Γ E j τ η c`: the passage `a` lands at the time `τ` at a corner of its past, near the contact at
the time `s`. `Site.land`: all conclusions of `exists_landing` hold at such a corner.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N28_2P5

open IGBlueprint IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC)

/-- A landing of the passage at a corner of its past. -/
structure Site (a : Passage) (u t s y δ : ℝ) (D Γ E : Set ℂ) (j : ℝ → ℂ) (τ η c : ℝ) : Prop where
  corner : Corner D (a.earlier τ) Γ E j a.pos τ (s + η)
  reg : D ∈ regions
  tτ : t ≤ τ
  sτ : s - δ < τ
  τs : τ ≤ s
  gap : t < τ → ∃ r ∈ Ico t τ, ∀ v ∈ Ioo r τ, a.pos v ∉ a.pos '' Icc u t
  ηpos : 0 < η
  ret : Returns a τ
  cpos : 0 < c
  own : ∀ r ∈ Icc (-1 : ℝ) 0, j r = a.pos (τ + r * c)
  γarms : Γ ∩ D ⊆ arms a y s δ τ
  warms : a.earlier τ ∩ D ∩ E ⊆ arms a y s δ τ
  armsW : arms a y s δ τ ⊆ a.earlier τ
  enters : ∃ᶠ v in 𝓝[>] τ, a.pos v ∉ Γ
  mem : ∀ v ∈ Icc τ (s + η), v ∈ a.I

/-- The cell is bounded only by the part `M` of the wall. -/
theorem cell_eq {D W Γ E M : Set ℂ} {j p : ℝ → ℂ} {τ b : ℝ} (h : Corner D W Γ E j p τ b) (hM : M ⊆ W)
    (h1 : Γ ∩ D ⊆ M) (h2 : W ∩ D ∩ E ⊆ M) {z : ℂ} (hz : z ∈ D \ W) (hzE : z ∈ E) : cellOf D W z = cellOf D M z := by
  have hz' : z ∈ D \ M := ⟨hz.1, fun h3 => hz.2 (hM h3)⟩
  have hsub : cellOf D M z ⊆ D \ M := connectedComponentIn_subset _ _
  have hE : cellOf D M z ⊆ E := side_sub h.jor h.side isPreconnected_connectedComponentIn
    (fun w hw hΓ => (hsub hw).2 (h1 ⟨hΓ, (hsub hw).1⟩)) (mem_connectedComponentIn hz') hzE
  apply Subset.antisymm
  · exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right hM)
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz')
      fun w hw => ⟨(hsub hw).1, fun h3 => (hsub hw).2 (h2 ⟨⟨h3, (hsub hw).1⟩, hE hw⟩)⟩

/-- **The landing at a corner.** -/
theorem Site.land {a : Passage} {u t s y δ : ℝ} {D Γ E : Set ℂ} {j : ℝ → ℂ} {τ η c : ℝ}
    (h : Site a u t s y δ D Γ E j τ η c) : ∃ N ∈ Kn, ∃ (i : ℚ × ℚ) (e : Side) (τ η : ℝ) (χ : ℂ → ℂ),
      t ≤ τ ∧ s - δ < τ ∧ τ ≤ s ∧ (t < τ → ∃ r ∈ Ico t τ, ∀ v ∈ Ioo r τ, a.pos v ∉ a.pos '' Icc u t) ∧
      0 < η ∧ Returns a τ ∧ Lands D (a.earlier τ) (ratC i) N e a.pos τ χ ∧
      cellOf D (a.earlier τ) (ratC i) = cellOf D (arms a y s δ τ) (ratC i) ∧
      (∀ x ∈ N.outer.flat, χ x ∈ arms a y s δ τ) ∧
      (∀ v ∈ Icc τ (s + η), v ∈ a.I ∧
        ∃ w ∈ closure (points N.inner.inside), w ∉ value '' N.inner.edge.trace ∧ a.pos v = χ w) := by
  have hc := h.corner
  obtain ⟨i, e, N, hN, χ, hiD, hiE, a1, a2, a3, a4, a5, a6, a7, ⟨x, ρ, hρ, b1, b2, b3, b4⟩, ⟨yy, d1, d2, d3⟩, a10⟩ :=
    hc.chart
  have hjarms : ∀ z ∈ j '' Ioo (-1) 1, z ∈ arms a y s δ τ := by
    rintro _ ⟨r, hr, rfl⟩
    exact h.γarms ⟨hc.jΓ r (Ioo_subset_Icc_self hr), hc.jD r hr⟩
  have hτm : τ ∈ Icc τ (s + η) := ⟨le_rfl, hc.lt.le⟩
  refine ⟨N, hN, i, e, τ, η, χ, h.tτ, h.sτ, h.τs, h.gap, h.ηpos, h.ret, ?_, cell_eq hc h.armsW h.γarms h.warms hiD hiE,
    fun x hx => hjarms _ (a7 x hx), fun v hv => ⟨h.mem v hv, yy v, (d3 v hv).2.2.1, (d3 v hv).2.2.2, (d3 v hv).2.1.symm⟩⟩
  refine ⟨a1, a2, a3, a4, a5, fun w hw => ?_, fun x hx => h.armsW (hjarms _ (a7 x hx)), ?_, ?_, ?_⟩
  · rcases a6 w hw with h1 | ⟨r, hr, h1⟩
    · exact (connectedComponentIn_subset _ _ h1).1
    · rw [← h1]; exact hc.jD r hr
  · -- the own arc before the landing
    refine ⟨fun v => x ((v - τ) / c), ?_, ?_⟩
    · have h0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith [hρ.1], hρ.1.le⟩
      have h1 : ContinuousAt x 0 := (b1 0 h0).continuousAt (Icc_mem_nhds (by linarith [hρ.1]) hρ.1)
      have h2 : ContinuousAt (fun v : ℝ => (v - τ) / c) τ := by fun_prop
      have h3 : ContinuousAt (fun v : ℝ => x ((v - τ) / c)) τ := by
        refine ContinuousAt.comp (f := fun v : ℝ => (v - τ) / c) ?_ h2
        rw [sub_self, zero_div]; exact h1
      have h4 := h3.tendsto
      simp only [sub_self, zero_div, b2] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · have h1 : Ioo (τ - ρ * c) τ ∈ 𝓝[<] τ := Ioo_mem_nhdsLT (by linarith [mul_pos hρ.1 h.cpos])
      filter_upwards [h1] with v hv
      have h2 : -ρ < (v - τ) / c := (lt_div_iff₀ h.cpos).2 (by linarith [hv.1])
      have h3 : (v - τ) / c < 0 := div_neg_of_neg_of_pos (by linarith [hv.2]) h.cpos
      refine ⟨b3 _ ⟨h2.le, h3⟩, ?_⟩
      rw [b4 _ ⟨h2.le, by linarith [hρ.1]⟩, h.own _ ⟨by linarith [hρ.2], h3.le⟩, div_mul_cancel₀ _ h.cpos.ne']
      congr 1; ring
  · -- the path after the landing
    have h1 : Ioc τ (s + η) ∈ 𝓝[>] τ := Ioc_mem_nhdsGT hc.lt
    refine ⟨yy, ?_, ?_⟩
    · have h2 := d1 τ hτm
      rw [ContinuousWithinAt, d2] at h2
      refine h2.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset h1 Ioc_subset_Icc_self)))
    · filter_upwards [h1] with v hv
      have h3 := d3 v (Ioc_subset_Icc_self hv)
      refine ⟨?_, h3.2.1⟩
      have : closure (H : Set ℂ) = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [this]; exact h3.1
  · have h1 : Ioc τ (s + η) ∈ 𝓝[>] τ := Ioc_mem_nhdsGT hc.lt
    refine (h.enters.and_eventually h1).mono fun v hv => ?_
    rcases a10 v (Ioc_subset_Icc_self hv.2) with h2 | ⟨r, hr, h2⟩
    · exact h2
    · exact absurd (h2 ▸ hc.jΓ r (Ioo_subset_Icc_self hr)) hv.1

end IGBlueprint.Lib.N28_2P5
