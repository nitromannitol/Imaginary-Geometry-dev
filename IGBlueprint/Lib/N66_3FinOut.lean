import IGBlueprint.Lib.N66_3FinTst
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N43_5FinPie
import IGBlueprint.Lib.N44_2FinSem

/-!
# Node 66.3: the values of the mean beyond the edges of the past

`outer_lim`: at a real point beyond the edges the mean given the banks and the past has the same value as the mean given the banks only, because
their difference is odd across every bank which the past does not touch.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_4Fin (Kf Bv)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf Fi_lim Fi_out al al_free)
open IGBlueprint.Lib.N43_5Fin (word same_bank bank_conf)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {X : HalfPath} {t : ℝ≥0} {ρ : ℂ → ℂ} {a : ℂ → ℝ} {χ : ℝ} {A B V : Set ℂ} {T M : HField}

/-- A chart composed with the chart of the past is a bank chart beyond the edges. -/
theorem bank_out (ha : X.valid) (hA : IsOpen A) (hV : IsComp A V) (hρ : IsConformalBijection ρ H V) {d : Side} {y : ℝ}
    (hy : d.sign * X.edge d t < d.sign * y) : bankChart A (d.sign * y - d.sign * X.edge d t) fun w => ρ (Fi X t (w + y)) := by
  set r := d.sign * y - d.sign * X.edge d t with hr
  have hr0 : 0 < r := sub_pos.2 hy
  have hF := Fi_conf ha t
  have hsh : ∀ w ∈ halfDisk r, w + (y : ℂ) ∈ H := fun w hw => by
    show 0 < (w + (y : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw.1
  have hFH : ∀ w ∈ halfDisk r, Fi X t (w + y) ∈ H := fun w hw => (hF.2.mapsTo (hsh w hw)).1
  have hbc := bank_conf hA hV hρ one_pos
  refine ⟨hr0, ?_, ?_, fun w hw => SphereTopology.isComp_subset hV (hρ.2.mapsTo (hFH w hw)), fun s hs L hL hLc => ?_⟩
  · refine hρ.1.comp (hF.1.comp ((differentiable_id.add_const _).differentiableOn) fun w hw => hsh w hw) fun w hw => hFH w hw
  · intro w hw w' hw' e
    exact add_right_cancel (hF.2.injOn (hsh w hw) (hsh w' hw') (hρ.2.injOn (hFH w hw) (hFH w' hw') e))
  · have hs' : d.sign * X.edge d t < d.sign * (y + s) := by
      have h1 : |d.sign * s| < r := by
        rw [abs_mul, show |d.sign| = 1 by cases d <;> simp [Side.sign], one_mul]; exact abs_lt.2 hs
      have h2 := (abs_lt.1 h1).1
      rw [mul_add]; linarith
    obtain ⟨x, -, hx, -⟩ := Fi_out ha hs'
    have h3 : Tendsto (fun w : ℂ => Fi X t (w + y)) (𝓝[H] (s : ℂ)) (𝓝[H] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h4 := Fi_lim ha t (y + s)
        rw [hx] at h4
        refine h4.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have h5 : Tendsto (fun w : ℂ => w + (y : ℂ)) (𝓝 (s : ℂ)) (𝓝 (s + y)) := (continuous_add_const _).tendsto _
          rw [show ((y + s : ℝ) : ℂ) = s + y by push_cast; ring]
          exact h5.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          show 0 < (w + (y : ℂ)).im
          rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
      · filter_upwards [self_mem_nhdsWithin] with w hw
        refine (hF.2.mapsTo (show w + (y : ℂ) ∈ H from ?_)).1
        show 0 < (w + (y : ℂ)).im
        rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
    -- the chart leaves the compact sets at the point `x`
    have h6 := (bank_conf hA hV hρ (show (0:ℝ) < |x| + 1 by positivity)).2.2.2.2 x (abs_lt.1 (lt_add_one |x|)) L hL hLc
    have h7 : 𝓝[H] (x : ℂ) ≤ 𝓝[halfDisk (|x| + 1)] (x : ℂ) := by
      refine le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 ?_)
      refine inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ?_))
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact lt_add_one _
    exact (h3.mono_left (nhdsWithin_mono _ inter_subset_left)).eventually (h7 h6)

/-- **The mean beyond the edges.** -/
theorem outer_lim (ha : X.valid) (hA : IsOpen A) (hAH : A ⊆ H) (hB : IsOpen B) (hBA : B ⊆ A) (hT : HarmonicDist T A) (hM : HarmonicDist M B)
    (ho : inheritsOn A B T M) (hV : IsComp A V) (hρ : IsConformalBijection ρ H V) {V' : Set ℂ} (hV' : V' ⊆ B)
    (hF : IsConformalBijection (ρ ∘ Fi X t) H V') {d : Side} {y : ℝ} (hy : d.sign * X.edge d t < d.sign * y) :
    ∃ x : ℝ, X.extent d t < d.sign * x ∧ y = Bv X t x ∧ ∀ c, Tendsto (word ρ a χ T) (𝓝[H] (x : ℂ)) (𝓝 c) →
      Tendsto (word (ρ ∘ Fi X t) (Ta X t a) χ M) (𝓝[H] (y : ℂ)) (𝓝 c) := by
  obtain ⟨x, h1, h2, -⟩ := Fi_out ha hy
  refine ⟨x, h1, (N44_2Fin.free_edge ha h1 h2).1, fun c hc => ?_⟩
  have h3 := same_bank hAH hB hBA hT hM ho hV' hF (bank_out ha hA hV hρ hy)
  have h4 : Tendsto (Fi X t) (𝓝[H] (y : ℂ)) (𝓝[H] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by have := Fi_lim ha t y; rwa [h2] at this, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using ((Fi_conf ha t).2.mapsTo hw).1
  have h5 := (h3.add (hc.comp h4)).add ((al_free ha hy).const_mul χ)
  rw [zero_add, mul_zero, add_zero] at h5
  refine h5.congr fun w => ?_
  simp only [Function.comp_apply, word, Ta]; ring

end IGBlueprint.Lib.N66_3Fin
