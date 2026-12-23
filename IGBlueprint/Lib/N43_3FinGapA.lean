import IGBlueprint.Lib.N25_6FinCollar
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N43_2FinCst
import IGBlueprint.Lib.N43_2FinDsc
import IGBlueprint.Lib.N43_1FinHalf

/-!
# Node 43.3, the gap: wall collars at real points of an open step

`colr`: the half-disk of radius `r` around the real point `q`, read from the seed `z`, for the field `b` plus `c`. `good_colr`: it is a
wall collar if `r` is less than the height of `z` and the step is constant near it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {k c : ℝ} {b : Steps} {z : ℂ} {q r r' : ℝ}

/-- The collar of the real point `q`, read from the seed `z`. -/
def colr (b : Steps) (z : ℂ) (c q r : ℝ) : WallCollar where
  r := r
  f ζ := ζ + q - z
  arg _ := 0
  turn _ _ := 0
  branch ζ := (ζ + q - z).arg
  value := b.value q + c

/-- The mean of the field at the seed. -/
def mz (b : Steps) (z : ℂ) (c : ℝ) (u : ℂ) : ℝ := b.mean (u + z) + c

theorem colr_slit (hr : r ≤ z.im) {ζ : ℂ} (hζ : ζ ∈ halfDisk r) : ζ + q - z ∈ Complex.slitPlane := by
  refine Or.inr (ne_of_lt ?_)
  have h1 := (Complex.abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ.2)
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero]
  linarith [le_abs_self ζ.im]

/-- **The half-disk is a wall collar.** -/
theorem good_colr (hk : 0 < k) (hb : b.valid) (hr : 0 < r) (hrz : r ≤ z.im) (hrr : r < r')
    (hd : Disjoint (ball q r') (b.changes : Set ℝ)) : (colr b z c q r).good (.flow k 0 0) (around hWin z) (mz b z c) := by
  have hder : ∀ ζ : ℂ, HasDerivAt (fun ζ : ℂ => ζ + q - z) 1 ζ := fun ζ => ((hasDerivAt_id ζ).add_const _).sub_const _
  have hone : ArgOf 0 1 := ⟨one_ne_zero, by simp [cis]⟩
  have hmem : ∀ {u : ℂ}, u ∈ points (around hWin z) ↔ 0 < (u + z).im := N25_6Fin.mem_around_hWin
  refine ⟨⟨hr, fun ζ _ => (hder ζ).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩,
    ⟨continuousOn_const, fun ζ _ => ?_⟩, ⟨continuousOn_const, fun ζ _ w _ hzw => ⟨?_, rfl⟩⟩,
    fun ζ _ => tendsto_const_nhds, ?_, fun ζ hζ => ?_, ?_⟩
  · intro a _ b _ hab
    exact add_right_cancel (sub_left_injective hab)
  · intro ζ hζ
    refine hmem.2 ?_
    have : 0 < ζ.im := hζ.1
    simpa [colr] using this
  · intro x _ L hL hLc
    have h1 : (x : ℂ) + q - z ∉ L := fun h => by
      have := hmem.1 (hL h)
      simp at this
    exact ((hder x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (hLc.isClosed.isOpen_compl.mem_nhds h1)
  · show ArgOf 0 (deriv (fun ζ : ℂ => ζ + q - z) ζ)
    rw [(hder ζ).deriv]; exact hone
  · show ArgOf 0 ((w + q - z - (ζ + q - z)) / (w - ζ))
    have : (w + q - z - (ζ + q - z)) / (w - ζ) = 1 := by
      rw [show w + q - z - (ζ + q - z) = w - ζ by ring]
      exact div_self (sub_ne_zero.2 hzw.symm)
    rw [this]; exact hone
  · intro ζ hζ
    exact (ContinuousAt.comp (f := fun ζ : ℂ => ζ + q - z) (Complex.continuousAt_arg (colr_slit hrz hζ))
      (hder ζ).continuousAt).continuousWithinAt
  · exact N25_6Fin.argOf_arg (Complex.slitPlane_ne_zero (colr_slit hrz hζ))
  · obtain ⟨h1, -, h3⟩ := N25_6Fin.mean_spec hb
    have hsh : ∀ ζ : ℂ, 0 < ζ.im → 0 < (ζ + q).im := fun ζ h => by simpa using h
    have hharm : Harmonic (halfDisk r') fun ζ => b.mean (ζ + q) - b.value q := by
      intro ζ hζ
      exact (N25_2.harmonicAt_comp_add (h1 _ (hsh ζ hζ.1))).sub (InnerProductSpace.harmonicAt_const _)
    have hlim : ∀ y ∈ Ioo (-r') r', Tendsto (fun ζ => b.mean (ζ + q) - b.value q) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
      intro y hy
      have hyq : y + q ∈ ball q r' := by rw [mem_ball, Real.dist_eq, add_sub_cancel_right]; exact abs_lt.2 hy
      have h4 := h3 (y + q) (disjoint_left.1 hd hyq)
      rw [N43_2Fin.value_const hb hd hyq] at h4
      have h5 : Tendsto (fun ζ : ℂ => ζ + (q : ℂ)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝[QuantumZipper.H] ((y + q : ℝ) : ℂ)) := by
        rw [Complex.ofReal_add]
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun ζ hζ => hsh ζ hζ)
      have := (h4.comp h5).sub_const (b.value q)
      rwa [sub_self] at this
    refine N30_2Fin.oddAcross_congr (fun ζ hζ => ?_) (N30_4Fin.odd_of_tendsto hharm hlim ⟨hr, hrr⟩)
    rw [N25_6Fin.correction_eq hk]
    show b.mean (ζ + q) - b.value q = b.mean (ζ + q - z + z) + c + -chi k * 0 - (b.value q + c)
    rw [sub_add_cancel]; ring

end IGBlueprint.Lib.N43_3Fin
