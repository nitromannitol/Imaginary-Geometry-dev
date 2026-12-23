import IGBlueprint.Lib.N18_1FinBigPath
import IGBlueprint.Lib.N29_3

/-!
# Node 18.1: a big chord is the path of a stage

The capacity clock `kap` of a big chord grows from zero to infinity: a point at height `h` on the
path costs capacity `h ^ 2 / 4`. In this clock the chord has a continuous driver (`N29_3`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.StrongMarkov (GoodSt ContStage)

variable {g : ℝ≥0 → ℂ} (hg : Big g)
include hg

theorem Big.im_nonneg (t : ℝ≥0) : 0 ≤ (g t).im := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
  · rw [← h, hg.zero]; simp
  · exact (hg.pos t h).le

theorem Big.dense : Dense (g ⁻¹' QuantumZipper.H) := by
  have h : Ioi (0 : ℝ≥0) ⊆ g ⁻¹' QuantumZipper.H := fun t ht => hg.pos t ht
  refine Dense.mono h ?_
  intro t
  rw [closure_Ioi' ⟨1, zero_lt_one⟩]
  exact mem_Ici.2 (zero_le (a := t))

/-- **The capacity clock of a big chord**, with its driver. -/
theorem Big.clock : ∃ (κ : ℝ≥0 ≃o ℝ≥0) (w : ℝ≥0 → ℝ), w 0 = 0 ∧ Continuous w ∧
    ∀ t, fillH (g '' Icc 0 t) = QuantumZipper.fwdHull (fun r : ℝ => w r.toNNReal) (κ t) := by
  have hc := hg.cont
  have h0 := hg.zero
  let κ : ℝ≥0 → ℝ≥0 := fun t =>
    ⟨Hydro.hcapOf _ (N29_3.isHPHull hc h0 t) / 2, div_nonneg (Hydro.hcapOf_nonneg _ _) zero_le_two⟩
  have hκ : ∀ t (hK : IsHPHull (fillH (g '' Icc 0 t))), 2 * (κ t : ℝ) = Hydro.hcapOf _ hK :=
    fun t hK => by
      show 2 * (Hydro.hcapOf _ _ / 2) = _
      ring
  have hm := N29_3.strictMono_kappa hc h0 hg.inj hg.im_nonneg hg.lim hg.dense hκ
  have hk := N29_3.continuous_kappa hc h0 hκ
  have hk0 := N29_3.kappa_zero hc h0 hκ
  obtain ⟨w, hw0, hwc, hw⟩ := N29_3.exists_driver hc h0 hg.inj hg.im_nonneg hg.lim hg.dense hκ
  have hsub : ∀ t, Icc 0 (κ t) ⊆ range κ := fun t => by
    have := intermediate_value_Icc (zero_le (a := t)) hk.continuousOn
    rw [hk0] at this
    exact this.trans (image_subset_range _ _)
  -- height against capacity
  have hh : ∀ t, (g t).im ^ 2 ≤ 4 * (κ t : ℝ) := by
    intro t
    by_contra hlt
    push Not at hlt
    have hy : 0 < (g t).im := by
      rcases (hg.im_nonneg t).lt_or_eq with h | h
      · exact h
      · rw [← h] at hlt
        have := (κ t).2
        norm_num at hlt
        linarith
    have h1 : t < t + 1 := lt_add_of_pos_right _ one_pos
    refine Exist.notMem_fwdHull_rpath_of_four_mul_lt (w := w) (ζ := (κ (t + 1) : ℝ≥0∞))
      (hwc.mono fun s hs => hsub (t + 1) ⟨zero_le, ?_⟩) (by exact_mod_cast hm h1) hy hlt ?_
    · exact (ENNReal.coe_lt_coe.1 hs).le
    · have : g t ∈ fillH (g '' Icc 0 t) :=
        ⟨hy, Or.inl (subset_closure ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)⟩
      rw [hw t] at this
      exact this
  have hs : Function.Surjective κ := by
    intro c
    obtain ⟨t, ht⟩ := hg.top (2 * (c : ℝ) + 2)
    refine hsub t ⟨zero_le, ?_⟩
    have h1 := hh t
    have h2 : (c : ℝ) ≤ κ t := by nlinarith [c.2]
    exact h2
  refine ⟨StrictMono.orderIsoOfSurjective κ hm hs, w, hw0, ?_, hw⟩
  rw [hs.range_eq] at hwc
  exact continuousOn_univ.1 hwc

omit hg in
/-- **A big chord is the path of a stage** of infinite lifetime, without marks. -/
theorem bigStage : BigStage := by
  intro g hg
  obtain ⟨κ, w, hw0, hwc, hw⟩ := hg.clock
  have hη : Continuous (g ∘ κ.symm) := hg.cont.comp κ.symm.continuous
  have hl : Tendsto (fun t => ‖(g ∘ κ.symm) t‖) atTop atTop :=
    hg.lim.comp κ.symm.tendsto_atTop
  have h0 : κ.symm 0 = 0 := κ.symm.map_bot
  have himg : ∀ t, (g ∘ κ.symm) '' Icc 0 t = g '' Icc 0 (κ.symm t) := fun t => by
    rw [image_comp, κ.symm.image_Icc, h0]
  refine ⟨{ W := w, V := fun _ _ _ => 0, life := ⊤, η := g ∘ κ.symm }, ⟨⟨⟨?_, hη.continuousOn, ?_⟩, ?_, ?_, ?_⟩,
    rfl, ⟨hwc, fun _ _ => continuous_const⟩, hw0⟩, ⟨hwc, fun _ _ => continuous_const, fun _ _ _ => rfl, ?_⟩, ?_, ?_, ?_⟩
  · show g (κ.symm 0) = 0
    rw [h0, hg.zero]
  · intro t _
    have h1 := hw (κ.symm t)
    rw [κ.apply_symm_apply] at h1
    show IsFilling (QuantumZipper.fwdHull (fun s : ℝ => w s.toNNReal) t) ((g ∘ κ.symm) '' Icc 0 t)
    rw [himg, ← h1]
    exact isFilling_fillH (isCompact_Icc.image hg.cont)
  · exact fun t _ => hg.im_nonneg _
  · intro t ht
    exact absurd ht (by simp)
  · exact fun _ => tendsto_pole hl
  · intro t ht
    exact absurd ht (by simp)
  · exact hg.inj.comp κ.symm.injective
  · intro t ht
    refine hg.pos _ ?_
    rw [← h0]; exact κ.symm.strictMono ht
  · exact gPath_comp hg.fcont κ.symm (gF_cont hη hl)

end IGBlueprint.Lib.N18_1Fin
