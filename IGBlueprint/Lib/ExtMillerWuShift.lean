import IGBlueprint.Lib.ExtMillerWuTimes

/-!
# Miller–Wu, intersection dimension: flows after a restart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.ExtMillerWu

variable {w d : ℝ → ℝ} {σ S x : ℝ}

/-- The flow after `σ` solves the equation of the shifted driver. -/
theorem shift_sol (hσ : 0 ≤ σ) {X : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hX : IsPosSol w x (σ + t) X) (hd : ∀ s ∈ Icc 0 t, d s = w (σ + s) - w σ) :
    IsPosSol d (X σ) t fun s => X (σ + s) := by
  have hm : ∀ s ∈ Icc 0 t, σ + s ∈ Icc 0 (σ + t) := fun s hs =>
    ⟨add_nonneg hσ hs.1, add_le_add le_rfl hs.2⟩
  have hi : ContinuousOn (fun r => 2 / X r) (Icc 0 (σ + t)) :=
    continuousOn_const.div hX.1 fun r hr => (hX.2 r hr).1.ne'
  refine ⟨hX.1.comp (continuous_const.add continuous_id).continuousOn hm, fun s hs =>
    ⟨(hX.2 _ (hm s hs)).1, ?_⟩⟩
  have h1 := (hX.2 _ (hm s hs)).2
  have h2 := (hX.2 σ ⟨hσ, by linarith⟩).2
  have e : ∫ r in (0 : ℝ)..s, 2 / X (σ + r) = ∫ r in σ..(σ + s), 2 / X r := by
    rw [intervalIntegral.integral_comp_add_left (fun r => 2 / X r) σ, add_zero]
  have i1 : IntervalIntegrable (fun r => 2 / X r) volume 0 σ :=
    (hi.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hσ
  have i2 : IntervalIntegrable (fun r => 2 / X r) volume σ (σ + s) :=
    (hi.mono (Icc_subset_Icc hσ (by linarith [hs.2]))).intervalIntegrable_of_Icc (by linarith [hs.1])
  have h3 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  beta_reduce
  rw [e, h1, h2, hd s hs, ← h3]
  ring

/-- Two solutions glue at `σ`. -/
theorem glue_sol (hw : Continuous w) (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 ≤ t) (hx : Alive w x σ) (hdc : Continuous d)
    (hd : ∀ s ∈ Icc 0 t, d s = w (σ + s) - w σ) (hy : Alive d (cflow w x σ) t) :
    Alive w x (σ + t) := by
  -- otherwise the flow of `x` comes down to `0` before `σ + t`
  obtain ⟨m, hm, hmY⟩ := (hy.isPosSol hdc).exists_pos_le ht
  refine hx.of_forall_le_cflow hw hσ hm fun u hu hxu => ?_
  have h1 := shift_sol (d := d) hσ (t := u - σ) (by linarith [hu.1])
    (by rw [add_sub_cancel]; exact hxu.isPosSol hw) fun s hs => hd s ⟨hs.1, by linarith [hs.2, hu.2]⟩
  have h2 := cflow_eq_of_isPosSol hdc h1 (s := u - σ) ⟨by linarith [hu.1], le_rfl⟩
  simp only [add_sub_cancel] at h2
  rw [← h2]
  exact hmY _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **Points alive at `σ` are alive later exactly when their images are.** -/
theorem alive_shift (hw : Continuous w) (hdc : Continuous d) (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 ≤ t)
    (hx : Alive w x σ) (hd : ∀ s ∈ Icc 0 t, d s = w (σ + s) - w σ) :
    Alive w x (σ + t) ↔ Alive d (cflow w x σ) t :=
  ⟨fun h => ⟨_, shift_sol hσ ht (h.isPosSol hw) hd⟩, glue_sol hw hσ ht hx hdc hd⟩

theorem cflow_shift (hw : Continuous w) (hdc : Continuous d) (hσ : 0 ≤ σ) {t : ℝ} (ht : 0 ≤ t)
    (hx : Alive w x (σ + t)) (hd : ∀ s ∈ Icc 0 t, d s = w (σ + s) - w σ) :
    cflow w x (σ + t) = cflow d (cflow w x σ) t :=
  (cflow_eq_of_isPosSol hdc (shift_sol hσ ht (hx.isPosSol hw) hd) ⟨ht, le_rfl⟩).symm

/-- **The left gaps stay large as long as the pure left flow does.** -/
theorem gap_boot {ι : Type*} [Finite ι] {N δ m : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ) (hdc : Continuous d)
    (hd0 : d 0 = 0) {Z : ι → ℝ → ℝ} {z : ι → ℝ} {D : ℝ → ℝ} (hZc : ∀ i, Continuous (Z i))
    (hZ : ∀ i, ∀ t ∈ Icc 0 N, Z i t = z i + D t + ∫ s in (0 : ℝ)..t, 2 / Z i s)
    (hD0 : D 0 = 0) (hz : ∀ i, m ≤ z i) (hm : Alive (fun s => -d s) m N)
    (hY : ∀ s ∈ Icc 0 N, 2 * δ ≤ cflow (fun s => -d s) m s)
    (H : ∀ S ∈ Icc 0 N, (∀ t ∈ Icc 0 S, ∀ i, δ ≤ Z i t) → ∀ t ∈ Icc 0 S, D t = d t) :
    ∀ t ∈ Icc 0 N, (∀ i, δ ≤ Z i t) ∧ D t = d t := by
  have hn : Continuous fun s => -d s := hdc.neg
  have h0 : 2 * δ ≤ m := by
    have h1 := hY 0 ⟨le_rfl, hN⟩
    have h2 := ((hm.isPosSol hn).2 0 ⟨le_rfl, hN⟩).2
    rw [h2] at h1
    simpa [hd0] using h1
  have step : ∀ S ∈ Icc 0 N, (∀ t ∈ Icc 0 S, ∀ i, δ ≤ Z i t) → ∀ t ∈ Icc 0 S, ∀ i, 2 * δ ≤ Z i t := by
    intro S hS hgap t ht i
    have hsol : IsPosSol (fun s => -d s) (z i) S (Z i) := by
      refine ⟨(hZc i).continuousOn, fun s hs => ⟨hδ.trans_le (hgap s hs i), ?_⟩⟩
      have h1 := hZ i s ⟨hs.1, hs.2.trans hS.2⟩
      have h2 := H S hS hgap s hs
      linarith
    rw [← cflow_eq_of_isPosSol hn hsol ht]
    refine (hY t ⟨ht.1, ht.2.trans hS.2⟩).trans ?_
    rcases (hz i).eq_or_lt with h | h
    · rw [h]
    · exact (cflow_lt_and_sub_le hn (hm.mono hS.2) h hS.1 ht).1.le
  have hbad : ∀ t ∈ Icc 0 N, ∀ i, δ < Z i t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₁, ht₁, i₁, hi₁⟩ := hcon
    have hcomp : IsCompact (⋃ i, Icc 0 N ∩ {t | Z i t ≤ δ}) :=
      isCompact_iUnion fun i => isCompact_Icc.inter_right (isClosed_le (hZc i) continuous_const)
    obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isLeast ⟨t₁, mem_iUnion.2 ⟨i₁, ht₁, hi₁⟩⟩
    obtain ⟨i, ht₀N, hi⟩ := mem_iUnion.1 ht₀
    have hbef : ∀ t, 0 ≤ t → t < t₀ → ∀ j, δ ≤ Z j t := fun t h1 h2 j => by
      by_contra h3
      exact h2.not_ge (hmin (mem_iUnion.2 ⟨j, ⟨h1, h2.le.trans ht₀N.2⟩, (not_le.1 h3).le⟩))
    have hi' : Z i t₀ ≤ δ := hi
    rcases ht₀N.1.eq_or_lt with h | hpos
    · have := hZ i t₀ ht₀N
      rw [← h, hD0] at this
      rw [← h] at hi'
      simp only [intervalIntegral.integral_same, add_zero] at this
      linarith [hz i]
    · have hlim : Tendsto (Z i) (𝓝[<] t₀) (𝓝 (Z i t₀)) :=
        ((hZc i).tendsto t₀).mono_left nhdsWithin_le_nhds
      have : 2 * δ ≤ Z i t₀ := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
        exact step s ⟨hs.1.le, hs.2.le.trans ht₀N.2⟩
          (fun t ht => hbef t ht.1 (ht.2.trans_lt hs.2)) s ⟨hs.1.le, le_rfl⟩ i
      linarith
  exact fun t ht => ⟨fun i => (hbad t ht i).le, H N ⟨hN, le_rfl⟩ (fun s hs i => (hbad s hs i).le) t ht⟩

end IGBlueprint.Lib.ExtMillerWu
