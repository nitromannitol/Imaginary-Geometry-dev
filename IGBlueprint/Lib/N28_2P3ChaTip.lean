import IGBlueprint.Lib.N28_2P3ChaExt
import IGBlueprint.Lib.N27_1FinTps

/-!
# Node 28.2, piece P3a: the cell of a landing lies in the exterior, and the origin is the tip

At a landing of the plane ray `e` at the time `τ` on its past the ray enters the cell right after `τ`, so the cell is in the
exterior of the past (`lands_ext`), and the exterior coordinate of the origin of the chart is the driver `cis (-e.U τ)`
(`edge_zero`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal
open IGBlueprint IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2b
open IGBlueprint.Lib.N24_3Fin (F J ext Hull hull_trace)

namespace IGBlueprint.Lib.N28_2P3

variable {e : PlaneRay} {T τ : ℝ}

/-- The tips of the ray after the time `τ`. -/
def tipAt (e : PlaneRay) (τ t : ℝ) : ℂ := (e.inward τ).tip (t - τ).toNNReal

theorem tipAt_spec (hg : e.geometricTo T) (hτ : τ < T) :
    ∀ᶠ t in 𝓝[>] τ, ‖tipAt e τ t‖ ≤ 1 ∧ tipAt e τ t ≠ 0 ∧ F (e.trace τ) (tipAt e τ t) = e.η t := by
  filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
  have h1 : τ + ((t - τ).toNNReal : ℝ) = t := by rw [Real.coe_toNNReal _ (by linarith [ht.1])]; ring
  have h2 := N27_1Fin.inward_tip_spec hg (s := τ) (t := (t - τ).toNNReal) (by rw [h1]; exact ht.2.le)
  rwa [h1] at h2

theorem tipAt_lim (hg : e.geometricTo T) (hτ : τ < T) : Tendsto (tipAt e τ) (𝓝[>] τ) (𝓝 (cis (-e.U τ))) := by
  obtain ⟨-, -, h1, h2⟩ := hg.2.2.2 τ hτ.le
  have h3 : (e.inward τ).tip 0 = cis (-e.U τ) := by
    have h4 := N23_1.radialTip_at_zero (h2 0 (by simpa using hτ.le)).1
    have h5 := N24_3Fin.cis_inward e τ 0
    rw [NNReal.coe_zero, add_zero] at h5
    exact h4.trans h5
  rw [← h3]
  refine (h1 0 (by simpa using hτ.le)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h6 : Tendsto (fun t : ℝ => (t - τ).toNNReal) (𝓝 τ) (𝓝 (τ - τ).toNNReal) :=
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).tendsto τ
    rw [sub_self, Real.toNNReal_zero] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
    show τ + ((t - τ).toNNReal : ℝ) ≤ T
    rw [Real.coe_toNNReal _ (by linarith [ht.1])]; linarith [ht.2]

/-- A point of the ray off the past is in the exterior, and its coordinate is the tip. -/
theorem tipAt_ext {K : Set ℂ} (hK : Hull K) {v p : ℂ} (h1 : ‖v‖ ≤ 1) (h2 : v ≠ 0) (h3 : F K v = p) (hp : p ∉ K) :
    p ∈ ext K ∧ J K p = v := by
  have h4 : v ∈ (N21_3.puncDisc : Set ℂ) := by
    refine N24_3Fin.mem_punc.2 ⟨h1.lt_of_ne fun h => hp ?_, h2⟩
    rw [← h3]; exact hK.F_circle h
  rw [← h3]
  exact ⟨hK.F_mem h4, hK.J_F h4⟩

variable {D : Set ℂ} {u : ℂ} {N : Nest} {E : Side} {χ : ℂ → ℂ}

theorem cell_off {K : Set ℂ} {z : ℂ} (hz : z ∈ cellOf D K u) : z ∉ K := (connectedComponentIn_subset _ _ hz).2

/-- **The cell of a landing lies in the exterior of the past.** -/
theorem lands_ext (hg : e.geometricTo T) (hτ : τ < T) (hL : Lands D (e.trace τ) u N E e.η τ χ) :
    cellOf D (e.trace τ) u ⊆ ext (e.trace τ) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := (hL.enters.and_eventually (tipAt_spec hg hτ)).exists
  exact cell_ext h1 (tipAt_ext (hull_trace hg hτ.le) h2 h3 h4 (cell_off h1)).1

/-- **The origin of the chart is the tip.** -/
theorem edge_zero (hg : e.geometricTo T) (hτ : τ < T) (hN : N.valid) (hL : Lands D (e.trace τ) u N E e.η τ χ)
    {j : ℂ → ℂ} (hjc : ContinuousOn j (Hb N.outer)) (hj : EqOn j (J (e.trace τ) ∘ χ) H) : j 0 = cis (-e.U τ) := by
  have hK := hull_trace hg hτ.le
  obtain ⟨y, hy0, hy⟩ := hL.fwd
  have h0 := zero_mem_Ioo hN.2.2.1
  obtain ⟨ε, hε, -, h2⟩ := base_ball hN.2.2.1 h0
  have hne : NeBot (𝓝[>] τ ⊓ 𝓟 {t | e.η t ∈ cellOf D (e.trace τ) u}) := frequently_mem_iff_neBot.1 hL.enters
  have hle : 𝓝[>] τ ⊓ 𝓟 {t | e.η t ∈ cellOf D (e.trace τ) u} ≤ 𝓝[>] τ := inf_le_left
  have hcell : ∀ᶠ t in 𝓝[>] τ ⊓ 𝓟 {t | e.η t ∈ cellOf D (e.trace τ) u}, e.η t ∈ cellOf D (e.trace τ) u :=
    mem_inf_of_right (mem_principal_self _)
  have hyH : ∀ᶠ t in 𝓝[>] τ ⊓ 𝓟 {t | e.η t ∈ cellOf D (e.trace τ) u}, y t ∈ H := by
    filter_upwards [hcell, hle hy, hle (hy0.eventually (ball_mem_nhds _ hε)),
      hle (hy0.eventually (ball_mem_nhds _ (lt_min (neg_pos.2 h0.1) h0.2)))] with t a1 a2 a3 a4
    have a5 : 0 ≤ (y t).im := by simpa [clH] using a2.1
    rcases a5.lt_or_eq with a6 | a6
    · exact a6
    · exfalso
      have a7 : y t = (((y t).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using a6.symm)
      have a8 : |(y t).re| < min (-N.outer.l) N.outer.r :=
        (Complex.abs_re_le_norm _).trans_lt (by simpa using a4)
      rw [abs_lt] at a8
      have a9 := min_le_left (-N.outer.l) N.outer.r
      have b1 := min_le_right (-N.outer.l) N.outer.r
      refine cell_off a1 ?_
      rw [← a2.2, a7]
      exact hL.wall _ ⟨by linarith [a8.1], by linarith [a8.2]⟩
  have h3 : Tendsto (fun t => j (y t)) (𝓝[>] τ ⊓ 𝓟 {t | e.η t ∈ cellOf D (e.trace τ) u}) (𝓝 (j 0)) :=
    (hjc 0 (Or.inr ⟨0, h0, Complex.ofReal_zero⟩)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hy0.mono_left hle, hyH.mono fun _ h => Or.inl h⟩)
  refine tendsto_nhds_unique (h3.congr' ?_) ((tipAt_lim hg hτ).mono_left hle)
  filter_upwards [hcell, hle hy, hyH, hle (tipAt_spec hg hτ)] with t a1 a2 a3 a4
  rw [hj a3]
  show J (e.trace τ) (χ (y t)) = _
  rw [a2.2]
  exact (tipAt_ext hK a4.1 a4.2.1 a4.2.2 (cell_off a1)).2

end IGBlueprint.Lib.N28_2P3
