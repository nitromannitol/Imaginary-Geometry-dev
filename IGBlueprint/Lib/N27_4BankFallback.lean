import IGBlueprint.S25Bank
import IGBlueprint.Lib.N25_5BankComplete
import IGBlueprint.Lib.N27_4TwoSlitMarkov

/-!
# Node 27.4, part 17: fallback `bankChart` on compact-complement windows and local tip-chart equality

Proves the clean geometric lemmas that let `splitMean_oddAcross_on_eq_chart` (`N27_4TwoSlitMarkov`)
fire on the two-slit separation event WITHOUT requiring `G₁ ≤ G_u`:
* `bankChart_translate_right`: for any open `W ≤ hWin` containing `H \ Metric.closedBall 0 R` (`0 ≤ R`),
  the real translation `z ↦ z + (R + 2 : ℂ)` is a genuine `bankChart (points W) 1`!
* `bankChart_of_local_ball`: if `B` is open with `points W ∩ B ⊆ points W` and `f` maps `halfDisk ρ`
  into `points W ∩ B` while satisfying `bankChart (points W ∩ B) ρ f` and keeping boundary points
  inside `B` (so compact subsets of `points W` restrict to compact subsets of `points W ∩ B` near
  the image of `Ioo (-ρ) ρ`), then `bankChart (points W) ρ f` holds as well!
* `patchedLocalChart_eq_on_ball`: patching a local-ball chart `f_loc(W ∩ B)` with a fallback
  chart `f_fb(W)` produces a function `φ(W)` of `W` alone that is ALWAYS a valid `bankChart` of `W`
  and satisfies `φ(A₁) = φ(A_u)` whenever `points A₁ ∩ B = points A_u ∩ B`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical N25Bank

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Fallback `bankChart` by translating past a bounded hull -/

/-- If `W ≤ hWin` contains `H \ Metric.closedBall 0 R` (`0 ≤ R`), then
`z ↦ z + (R + 2 : ℂ)` is a genuine `bankChart (points W) 1`. -/
theorem bankChart_translate_right {W : Window} {R : ℝ} (hR : 0 ≤ R)
    (hW_sub : points W ⊆ H)
    (hW : ∀ z ∈ H, R < ‖z‖ → z ∈ points W) :
    bankChart (points W) 1 (fun z => z + ((R + 2 : ℝ) : ℂ)) := by
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
  · exact (differentiable_id.add (differentiable_const _)).differentiableOn
  · intro z₁ _ z₂ _ h
    exact add_right_cancel h
  · intro z hz
    have hzH : z + ((R + 2 : ℝ) : ℂ) ∈ H := by
      change 0 < (z + ((R + 2 : ℝ) : ℂ)).im
      have hz_im : 0 < z.im := hz.1
      simpa using hz_im
    have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
    have hnorm : R < ‖z + ((R + 2 : ℝ) : ℂ)‖ := by
      have h1 : ‖((R + 2 : ℝ) : ℂ)‖ - ‖z‖ ≤ ‖z + ((R + 2 : ℝ) : ℂ)‖ := by
        simpa [add_comm] using norm_sub_norm_le ((R + 2 : ℝ) : ℂ) (-z)
      have h2 : ‖((R + 2 : ℝ) : ℂ)‖ = R + 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    exact hW _ hzH hnorm
  · intro x _ L hLW hLc
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · exact Eventually.of_forall fun _ h => h
    · obtain ⟨z₀, hz₀, hmin⟩ := hLc.exists_isMinOn hLne Complex.continuous_im.continuousOn
      have hpos : 0 < z₀.im := hW_sub (hLW hz₀)
      have hnhds : {w : ℂ | w.im < z₀.im} ∈ 𝓝 (x : ℂ) :=
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simpa using hpos)
      filter_upwards [nhdsWithin_le_nhds hnhds] with w hw hmem
      have hle : z₀.im ≤ (w + ((R + 2 : ℝ) : ℂ)).im := hmin hmem
      have him : (w + ((R + 2 : ℝ) : ℂ)).im = w.im := by simp
      linarith

/-- If `f` maps `halfDisk ρ` into `points W ∩ B` and stays strictly inside a compact `K ⊆ B`
near every `x ∈ Ioo (-ρ) ρ` (for example `f '' halfDisk ρ ⊆ K` with `K ⊆ B` compact), then
`bankChart (points W ∩ B) ρ f` upgrades directly to `bankChart (points W) ρ f`. -/
theorem bankChart_of_local_ball {W : Window} {B K : Set ℂ} {ρ : ℝ} {f : ℂ → ℂ}
    (hKB : K ⊆ B) (hKc : IsCompact K)
    (hf_in : MapsTo f (halfDisk ρ) K)
    (hbc : bankChart (points W ∩ B) ρ f) :
    bankChart (points W) ρ f := by
  obtain ⟨hρ, hdiff, hinj, hmap, hcol⟩ := hbc
  refine ⟨hρ, hdiff, hinj, fun z hz => (hmap hz).1, fun x hx L hLW hLc => ?_⟩
  have hLK_sub : L ∩ K ⊆ points W ∩ B := fun z hz => ⟨hLW hz.1, hKB hz.2⟩
  have hLK_cpt : IsCompact (L ∩ K) := hLc.inter hKc
  filter_upwards [hcol x hx (L ∩ K) hLK_sub hLK_cpt, self_mem_nhdsWithin] with w hw hwh hmemL
  exact hw ⟨hmemL, hf_in hwh⟩

/-- Patching a local-ball chart `f_loc : Set ℂ → ℂ → ℂ` (depending ONLY on `points W ∩ B`)
with a fallback chart `f_fb : Window → ℂ → ℂ` yields a chart `patchedLocalChart` depending
only on `W` that is ALWAYS a valid `bankChart` whenever `f_fb W` is, and satisfies
`patchedLocalChart W₁ = patchedLocalChart W₂` whenever `points W₁ ∩ B = points W₂ ∩ B`
and the local chart is valid on `points W₁ ∩ B`! -/
def patchedLocalChart (B K : Set ℂ) (ρ : ℝ)
    (f_loc : Set ℂ → ℂ → ℂ) (f_fb : Window → ℂ → ℂ) (W : Window) : ℂ → ℂ :=
  if bankChart (points W ∩ B) ρ (f_loc (points W ∩ B)) ∧
      MapsTo (f_loc (points W ∩ B)) (halfDisk ρ) K then
    f_loc (points W ∩ B)
  else
    f_fb W

theorem patchedLocalChart_bankChart {B K : Set ℂ} {ρ : ℝ}
    (hKB : K ⊆ B) (hKc : IsCompact K)
    {f_loc : Set ℂ → ℂ → ℂ} {f_fb : Window → ℂ → ℂ} {W : Window}
    (hfb : bankChart (points W) ρ (f_fb W)) :
    bankChart (points W) ρ (patchedLocalChart B K ρ f_loc f_fb W) := by
  unfold patchedLocalChart
  split_ifs with h
  · exact bankChart_of_local_ball hKB hKc h.2 h.1
  · exact hfb

theorem patchedLocalChart_eq_on_ball {B K : Set ℂ} {ρ : ℝ}
    {f_loc : Set ℂ → ℂ → ℂ} {f_fb : Window → ℂ → ℂ} {W₁ W₂ : Window}
    (heq : points W₁ ∩ B = points W₂ ∩ B)
    (hval : bankChart (points W₁ ∩ B) ρ (f_loc (points W₁ ∩ B)) ∧
      MapsTo (f_loc (points W₁ ∩ B)) (halfDisk ρ) K) :
    patchedLocalChart B K ρ f_loc f_fb W₁ = patchedLocalChart B K ρ f_loc f_fb W₂ := by
  unfold patchedLocalChart
  rw [if_pos hval, heq]
  rw [if_pos (heq ▸ hval)]

end IGBlueprint.Lib.N27_4
