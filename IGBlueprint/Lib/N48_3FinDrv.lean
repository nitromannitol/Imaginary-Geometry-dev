import IGBlueprint.Lib.N48_3FinDrw
import IGBlueprint.Lib.N29_3E

/-!
# Node 48.3, `DriveStep`: the marks extend continuously in the capacity

`exists_ext`: marks at dense times, locally uniformly continuous in the time and constant on the flats of the capacity, have a continuous
extension in the capacity. `driveStep`: by `marks_unif` and `marks_eq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_1Fin (pairG)

/-- A continuous function which is constant on the flats of a monotone clock is continuous along the clock. -/
theorem comap_of_flat {κ : ℝ≥0 → ℝ≥0} (hm : Monotone κ) (hκ : Continuous κ) {b : ℝ≥0 → ℝ} (hb : Continuous b)
    (hf : ∀ t u, κ t = κ u → b t = b u) (t : ℝ≥0) : Tendsto b (comap κ (𝓝 (κ t))) (𝓝 (b t)) := by
  intro N hN
  rw [mem_map]
  -- below
  have h1 : ∀ᶠ y in 𝓝 (κ t), ∀ u ≤ t, κ u = y → b u ∈ N := by
    set Q := {v : ℝ≥0 | κ t ≤ κ v} with hQ
    have hQc : IsClosed Q := isClosed_le continuous_const hκ
    have htQ : t ∈ Q := show κ t ≤ κ t from le_rfl
    set t₁ := sInf Q with ht₁
    have ht₁Q : t₁ ∈ Q := hQc.csInf_mem ⟨t, htQ⟩ (OrderBot.bddBelow Q)
    have ht₁t : t₁ ≤ t := csInf_le (OrderBot.bddBelow Q) htQ
    have hab : ∀ u, t₁ ≤ u → u ≤ t → b u = b t := fun u h3 h4 => hf _ _ (le_antisymm (hm h4) (ht₁Q.trans (hm h3)))
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t₁) with h0 | hpos
    · exact Eventually.of_forall fun y u hu _ => by rw [hab u (h0 ▸ bot_le) hu]; exact mem_of_mem_nhds hN
    · obtain ⟨l, hl, hlS⟩ := exists_Ioc_subset_of_mem_nhds (hb.continuousAt.preimage_mem_nhds (by rw [hab t₁ le_rfl ht₁t]; exact hN)) ⟨0, hpos⟩
      obtain ⟨v₁, hv₁l, hv₁t⟩ := exists_between hl
      have hv₁ : κ v₁ < κ t := by
        by_contra h; push Not at h
        exact absurd (csInf_le (OrderBot.bddBelow Q) h) (not_le.2 hv₁t)
      filter_upwards [Ioi_mem_nhds hv₁] with y hy u hu hy'
      rcases le_total t₁ u with h3 | h3
      · rw [hab u h3 hu]; exact mem_of_mem_nhds hN
      · refine hlS ⟨hv₁l.trans ?_, h3⟩
        by_contra h4; push Not at h4
        exact absurd (hm h4) (not_le.2 (hy'.symm ▸ hy))
  have h2 : ∀ᶠ y in 𝓝 (κ t), ∀ u ≥ t, κ u = y → b u ∈ N := by
    by_cases hall : ∀ v, κ v ≤ κ t
    · exact Eventually.of_forall fun y u hu _ => by
        rw [hf u t (le_antisymm (hall u) (hm hu))]; exact mem_of_mem_nhds hN
    push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    set Q := {v : ℝ≥0 | κ v ≤ κ t} with hQ
    have hQc : IsClosed Q := isClosed_le hκ continuous_const
    have hQb : BddAbove Q := ⟨v₀, fun v hv => by
      by_contra h; push Not at h
      exact absurd (hm h.le) (not_le.2 ((show κ v ≤ κ t from hv).trans_lt hv₀))⟩
    have htQ : t ∈ Q := show κ t ≤ κ t from le_rfl
    set t₂ := sSup Q with ht₂
    have ht₂Q : t₂ ∈ Q := hQc.csSup_mem ⟨t, htQ⟩ hQb
    have ht₂t : t ≤ t₂ := le_csSup hQb htQ
    have hab : ∀ u, t ≤ u → u ≤ t₂ → b u = b t := fun u h3 h4 => hf _ _ (le_antisymm ((hm h4).trans ht₂Q) (hm h3))
    obtain ⟨l, hl, hlS⟩ := exists_Ico_subset_of_mem_nhds (hb.continuousAt.preimage_mem_nhds (by rw [hab t₂ ht₂t le_rfl]; exact hN))
      ⟨t₂ + 1, lt_add_one t₂⟩
    obtain ⟨v₁, hv₁t, hv₁l⟩ := exists_between hl
    have hv₁ : κ t < κ v₁ := by
      by_contra h; push Not at h
      exact absurd (le_csSup hQb h) (not_le.2 hv₁t)
    filter_upwards [Iio_mem_nhds hv₁] with y hy u hu hy'
    rcases le_total u t₂ with h3 | h3
    · rw [hab u hu h3]; exact mem_of_mem_nhds hN
    · refine hlS ⟨h3, lt_trans ?_ hv₁l⟩
      by_contra h4; push Not at h4
      exact absurd (hm h4) (not_le.2 (hy'.symm ▸ hy))
  rw [mem_comap]
  exact ⟨_, h1.and h2, fun u hu => (le_total u t).elim (fun h => hu.1 u h rfl) fun h => hu.2 u h rfl⟩

/-- **The continuous extension in the capacity.** -/
theorem exists_ext {κ : ℝ≥0 → ℝ≥0} (hm : Monotone κ) (hκ : Continuous κ) {T : ℕ → ℝ≥0} (hT : ∀ u v : ℝ≥0, u < v → ∃ i, T i ∈ Ioo u v) {w : ℕ → ℝ}
    (hu : ∀ (S : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ i j, T i ≤ T j → T j ≤ S → (T j : ℝ) - T i < δ → |w j - w i| ≤ ε)
    (hf : ∀ i j, κ (T i) = κ (T j) → w i = w j) :
    ∃ Y : ℝ≥0 → ℝ, (∃ c : ℝ≥0 → ℝ, ContinuousOn c (range κ) ∧ Y = c ∘ κ) ∧ ∀ i, Y (T i) = w i := by
  have hd : Dense (range T) := dense_of_exists_between fun u v h => by
    obtain ⟨i, hi⟩ := hT u v h; exact ⟨T i, ⟨i, rfl⟩, hi.1, hi.2⟩
  have hne : ∀ t, (comap T (𝓝 t)).NeBot := fun t => comap_neBot fun N hN => by
    obtain ⟨_, h1, i, rfl⟩ := mem_closure_iff_nhds.1 (hd t) N hN; exact ⟨i, h1⟩
  have hlim : ∀ t, ∃ y, Tendsto w (comap T (𝓝 t)) (𝓝 y) := fun t => by
    have := hne t
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨δ, hδ, h1⟩ := hu (t + 1) (ε / 2) (by positivity)
    refine ⟨w '' (T ⁻¹' (ball t (min (δ / 2) 1))), image_mem_map (preimage_mem_comap (ball_mem_nhds _ (by positivity))), ?_⟩
    have h2 : ∀ i, T i ∈ ball t (min (δ / 2) 1) → |(T i : ℝ) - t| < δ / 2 ∧ T i ≤ t + 1 := fun i hi => by
      rw [mem_ball, NNReal.dist_eq] at hi
      refine ⟨hi.trans_le (min_le_left _ _), ?_⟩
      have := (abs_lt.1 (hi.trans_le (min_le_right _ _))).2
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨i1, i2⟩ := h2 i hi
    obtain ⟨j1, j2⟩ := h2 j hj
    have i3 := abs_lt.1 i1
    have j3 := abs_lt.1 j1
    rw [Real.dist_eq]
    rcases le_total (T i) (T j) with h3 | h3
    · rw [abs_sub_comm]; exact (h1 i j h3 j2 (by linarith)).trans_lt (by linarith)
    · exact (h1 j i h3 i2 (by linarith)).trans_lt (by linarith)
  choose Y hY using hlim
  have hY1 : ∀ i, Y (T i) = w i := fun i => by
    have hp : pure i ≤ comap T (𝓝 (T i)) := map_le_iff_le_comap.1 (by rw [map_pure]; exact pure_le_nhds _)
    exact tendsto_nhds_unique ((hY (T i)).mono_left hp) (tendsto_pure_nhds w i)
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun ε hε => by
    have h1 := (hY t).eventually (closedBall_mem_nhds (Y t) (half_pos hε))
    obtain ⟨N, hN, h2⟩ := mem_comap.1 h1
    obtain ⟨N', h3, h4, h5⟩ := _root_.mem_nhds_iff.1 hN
    filter_upwards [h4.mem_nhds h5] with s hs
    have := hne s
    have h6 : Y s ∈ closedBall (Y t) (ε / 2) := isClosed_closedBall.mem_of_tendsto (hY s) (by
      filter_upwards [preimage_mem_comap (h4.mem_nhds hs)] with i hi using h2 (h3 hi))
    exact (mem_closedBall.1 h6).trans_lt (by linarith)
  have hYf : ∀ t u, κ t = κ u → Y t = Y u := fun t u h => by
    wlog htu : t < u generalizing t u
    · rcases (not_lt.1 htu).eq_or_lt with h1 | h1
      · rw [h1]
      · exact (this u t h.symm h1).symm
    obtain ⟨i, hi⟩ := hT t u htu
    have hk : ∀ v ∈ Icc t u, κ v = κ t := fun v hv => le_antisymm ((hm hv.2).trans h.ge) (hm hv.1)
    have h1 : closure (Ioo t u ∩ range T) ⊆ {v | Y v = w i} := closure_minimal (by
      rintro _ ⟨hj, j, rfl⟩
      show Y (T j) = w i
      rw [hY1]
      exact hf j i ((hk _ (Ioo_subset_Icc_self hj)).trans (hk _ (Ioo_subset_Icc_self hi)).symm)) (isClosed_eq hYc continuous_const)
    have h2 : Icc t u ⊆ closure (Ioo t u ∩ range T) := by
      rw [← closure_Ioo htu.ne]
      exact closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    exact (h1 (h2 ⟨le_rfl, htu.le⟩)).trans (h1 (h2 ⟨htu.le, le_rfl⟩)).symm
  exact ⟨Y, N29_3E.exists_continuousOn_comp hYf (comap_of_flat hm hκ hYc hYf), hY1⟩

/-- The label times are dense. -/
theorem times_dense {c : Curve} {x : HalfPath} {σ : ℝ≥0 → ℝ} {z : SeedList} {T : ℕ → ℝ≥0} (hx : Follows c x σ)
    (hT : ∀ i, σ (T i) = c.firstTime {pt (z i)}) (hd : c.denseVisits z) (u v : ℝ≥0) (huv : u < v) : ∃ i, T i ∈ Ioo u v := by
  have h1 := hx.mono huv
  have hu : σ u ∈ Ico (0:ℝ) 1 := hx.range ▸ mem_range_self u
  have hv : σ v ∈ Ico (0:ℝ) 1 := hx.range ▸ mem_range_self v
  obtain ⟨_, h2, i, rfl⟩ := mem_closure_iff_nhds.1 (hd.2 (show (σ u + σ v) / 2 ∈ unitInterval from ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩))
    (Ioo (σ u) (σ v)) (Ioo_mem_nhds (by linarith) (by linarith))
  beta_reduce at h2
  rw [mem_Ioo, ← hT i, hx.mono.lt_iff_lt, hx.mono.lt_iff_lt] at h2
  exact ⟨i, h2⟩

/-- **`DriveStep`.** -/
theorem driveStep : DriveStep := by
  intro K G z X τ T F W n hK hz hd hO hL
  filter_upwards [ae_apart hK hz, hd, hO.path, hL.color] with g h1 h2 h3 h4
  have ha := h3.1.valid
  refine exists_ext (N29_4Fin.cap_mono ha) (N29_4Fin.cap_cont ha) (T := fun i => T i g) (w := fun i => W i g)
    (times_dense h3.1 h3.2 h2) (fun S ε hε => ?_) fun i j h => marks_eq ha h1 h (h4 i) (h4 j)
  obtain ⟨δ, h5, h6⟩ := marks_unif ha h1 S hε
  exact ⟨δ, h5, fun i j a1 a2 a3 => h6 _ _ a1 a2 a3 _ _ (h4 i) (h4 j)⟩

end IGBlueprint.Lib.N48_3Fin
