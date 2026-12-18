import IGBlueprint.Lib.HarmRemovable
import InteractingSLE.Spec.Analysis.SchwarzHarmonic

/-! # Removable boundary singularities of bounded harmonic functions

* `tendsto_zero_at`: a harmonic function on an upper half-disk around a real point `t`, bounded
  there and tending to `0` at every other real point of the diameter, tends to `0` at `t` too:
  its odd reflection (Leo's `harmonicOnNhd_oddExtension`) is bounded harmonic on the punctured
  disk, so has a limit at `t` (`exists_tendsto_of_bounded`), which is `0` along the axis.
* `tendsto_zero_of_finite`: the same with finitely many exceptional boundary points, each with a
  local bound. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex InnerProductSpace
open scoped ComplexConjugate

namespace IGBlueprint.Lib.HarmRemovable

open QuantumZipper (H)
open InteractingSLE.Analysis.SchwarzHarmonic

theorem conj_mem_ball_real {t δ : ℝ} {z : ℂ} (hz : z ∈ ball (t : ℂ) δ) :
    conj z ∈ ball (t : ℂ) δ := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  rw [show conj z - (t : ℂ) = conj (z - t) by simp, Complex.norm_conj]
  exact hz

/-- **One exceptional boundary point.** -/
theorem tendsto_zero_at {u : ℂ → ℝ} {t δ M : ℝ} (hδ : 0 < δ)
    (hu : HarmonicOnNhd u (ball (t : ℂ) δ ∩ H)) (hM : ∀ z ∈ ball (t : ℂ) δ ∩ H, |u z| ≤ M)
    (hlim : ∀ s ∈ Ioo (t - δ) (t + δ), s ≠ t → Tendsto u (𝓝[H] (s : ℂ)) (𝓝 0)) :
    Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0) := by
  set U := ball (t : ℂ) δ \ {(t : ℂ)} with hU
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hconj : ∀ z ∈ U, conj z ∈ U := by
    rintro z ⟨hz, hzt⟩
    refine ⟨conj_mem_ball_real hz, fun h => hzt ?_⟩
    have := congrArg conj (mem_singleton_iff.1 h)
    rw [conj_conj, conj_ofReal] at this
    exact mem_singleton_iff.2 this
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ U → x ∈ Ioo (t - δ) (t + δ) ∧ x ≠ t := by
    rintro x ⟨hx, hxt⟩
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt] at hx
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, fun h => hxt (by rw [h]; rfl)⟩
  have hE : HarmonicOnNhd (oddExtension u) U :=
    harmonicOnNhd_oddExtension hUo hconj (hu.mono fun z hz => ⟨hz.1.1, hz.2⟩)
      (fun x hx => (hlim x (hreal x hx).1 (hreal x hx).2).mono_left
        (nhdsWithin_mono _ inter_subset_right))
  have hB : ∀ z ∈ U, |oddExtension u z| ≤ |M| := by
    intro z hz
    rcases lt_trichotomy z.im 0 with hn | h0 | hp
    · rw [oddExtension_of_neg hn, abs_neg]
      have : 0 < (conj z).im := by rw [conj_im]; linarith
      exact (hM _ ⟨conj_mem_ball_real hz.1, this⟩).trans (le_abs_self M)
    · rw [oddExtension_of_im_eq_zero h0, abs_zero]; exact abs_nonneg M
    · rw [oddExtension_of_pos hp]
      exact (hM _ ⟨hz.1, hp⟩).trans (le_abs_self M)
  obtain ⟨L, hL⟩ := exists_tendsto_of_bounded hδ hE hB
  -- the limit is `0`, along the axis
  have hL0 : L = 0 := by
    have hof : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with s hs
            exact fun h => hs (ofReal_injective h))
    have h1 := hL.comp hof
    have h2 : (oddExtension u ∘ fun s : ℝ => (s : ℂ)) = fun _ => 0 := by
      funext s; exact oddExtension_of_im_eq_zero (ofReal_im s)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  rw [hL0] at hL
  have hle : 𝓝[H] (t : ℂ) ≤ 𝓝[≠] (t : ℂ) := nhdsWithin_mono _ fun z hz h => by
    have : (0 : ℝ) < z.im := hz
    rw [mem_singleton_iff.1 h, ofReal_im] at this
    exact lt_irrefl _ this
  refine (hL.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact oddExtension_of_pos hz

/-- **Finitely many exceptional boundary points.** -/
theorem tendsto_zero_of_finite {u : ℂ → ℝ} {x ρ : ℝ} {F : Set ℝ} (hF : F.Finite)
    (hu : HarmonicOnNhd u (ball (x : ℂ) ρ ∩ H))
    (hbd : ∀ t ∈ F, t ∈ Ioo (x - ρ) (x + ρ) → ∃ δ > 0, ∃ M, ∀ z ∈ ball (t : ℂ) δ ∩ H, |u z| ≤ M)
    (hlim : ∀ s ∈ Ioo (x - ρ) (x + ρ), s ∉ F → Tendsto u (𝓝[H] (s : ℂ)) (𝓝 0)) :
    ∀ t ∈ Ioo (x - ρ) (x + ρ), Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0) := by
  intro t ht
  by_cases htF : t ∉ F
  · exact hlim t ht htF
  rw [not_not] at htF
  obtain ⟨δ, hδ, M, hM⟩ := hbd t htF ht
  obtain ⟨ε, hε, hεF⟩ := Metric.isOpen_iff.1 (hF.diff (t := {t})).isClosed.isOpen_compl t
    (fun h => h.2 rfl)
  set d := min δ (min ε (min (t - (x - ρ)) ((x + ρ) - t))) with hd
  have hd0 : 0 < d := lt_min hδ (lt_min hε (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
  have hdδ : d ≤ δ := min_le_left _ _
  have hdε : d ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : d ≤ t - (x - ρ) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd2 : d ≤ (x + ρ) - t :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub : ball (t : ℂ) d ⊆ ball (x : ℂ) ρ := by
    intro z hz
    rw [mem_ball] at hz ⊢
    have htx : dist (t : ℂ) (x : ℂ) = |t - x| := by
      rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    calc dist z x ≤ dist z t + dist (t : ℂ) x := dist_triangle _ _ _
      _ < d + |t - x| := by rw [htx]; linarith
      _ ≤ ρ := by
          rcases le_or_gt 0 (t - x) with h | h
          · rw [abs_of_nonneg h]; linarith
          · rw [abs_of_neg h]; linarith
  refine tendsto_zero_at hd0 (hu.mono fun z hz => ⟨hsub hz.1, hz.2⟩)
    (fun z hz => hM z ⟨ball_subset_ball hdδ hz.1, hz.2⟩) (fun s hs hst => ?_)
  have hs' : s ∈ Ioo (x - ρ) (x + ρ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine hlim s hs' fun hsF => hεF ?_ ⟨hsF, hst⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

end IGBlueprint.Lib.HarmRemovable
