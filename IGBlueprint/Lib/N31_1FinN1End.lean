import IGBlueprint.Lib.N31_1FinN1Turn
import IGBlueprint.Lib.N27_1Q13Hit
import IGBlueprint.Lib.N27_1FinRdF

/-!
# Node 31.1, piece N1: the landing point of a turned ray

`sees_land`: if a ray `γ` from `i` is the image of a landing model ray `g` under a small rotation, then `γ` goes to
the turned landing point. `exists_point`: the landing point is a Borel function of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_1FinN1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Nice Sees Lands lands_iff LogArc tm tm_eq late_tm lim_meas measurable_tm exists_fam)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt endTime_alive)
open IGBlueprint.Lib.N27_1Q13 (late_basis late_neBot image_low exists_end)

local notation "V₀" => around hWin Complex.I

variable {k s : ℝ} {d : Side} {g γ : Ray} {N : Set ℝ}

theorem sees_land (hs : |s| ≤ 1 / 8) (hg : Fine V₀ g) (hγ : Fine V₀ γ) (hl : Lands k d N g)
    (hsee : Sees k hWin Complex.I 0 (hCap 2) (rot s) (lft s) g γ) :
    ∃ x ∈ N, |x| < 2 ∧ Tendsto (Passage.ray hWin Complex.I γ k 0).pos (late (Alive V₀ γ))
      (𝓝 (((x + s) / (1 - s * x) : ℝ) : ℂ)) := by
  obtain ⟨hball, -, x, hxN, hx2, j, ⟨hpos, -⟩, -⟩ := (lands_iff hg).1 hl
  refine ⟨x, hxN, hx2, ?_⟩
  set m := Passage.ray hWin Complex.I g k 0 with hm
  set b := Passage.ray hWin Complex.I γ k 0 with hb
  set J := Alive V₀ g with hJ
  have hvA : LogArc J (deck 0 ∘ Ray.logPath V₀ g) := hg.logArc 0
  have hn : J.Nonempty := ⟨_, endTime_alive 0⟩
  have hNB := late_neBot hvA.op hn
  have hJe : {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} = J := by
    ext t
    refine ⟨fun h => h.1, fun h => ⟨h, fun s hs => ?_⟩⟩
    have h1 : s ∈ J := low_alive h hs
    rw [N27_1Q3.points_hCap]
    refine ⟨?_, mem_ball_zero_iff.2 (hball s h1)⟩
    rw [show m.pos s = _ from hg.pos_eq h1]
    exact N25_6Fin.mem_around_hWin.1 (hg.walks.pos_mem h1)
  obtain ⟨ω, o1, o2, o3, o4, o5, -⟩ := hsee
  change StrictMonoOn ω {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} at o1
  change ContinuousOn ω {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} at o2
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)}, ω t ∈ Alive V₀ γ at o4
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)}, b.pos (ω t) = rot s (m.pos t) at o5
  rw [hJe] at o1 o2 o4 o5
  have hx4 : ‖(x : ℂ)‖ < 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hlateJ : ∀ᶠ t in late J, t ∈ J := by
    obtain ⟨t, ht⟩ := hn
    exact mem_of_superset (N25_6Fin.late_mem ht) inter_subset_left
  have hblim : Tendsto (fun t => b.pos (ω t)) (late J) (𝓝 (((x + s) / (1 - s * x) : ℝ) : ℂ)) := by
    rw [← rot_real]
    refine (((rot_deriv (den_ne hs hx4)).continuousAt.tendsto.comp hpos)).congr' ?_
    filter_upwards [hlateJ] with t ht using (o5 t ht).symm
  have hbp : ∀ t ∈ Alive V₀ γ, b.pos t = posAt V₀ γ t + Complex.I := fun t ht => hγ.pos_eq ht
  -- the image of the change of time is not bounded in the live times
  have hun : ∀ v ∈ Alive V₀ γ, ∃ t ∈ J, v < ω t := by
    rintro v ⟨n, hv⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨τ, hτ, him, hωτ⟩ := exists_end hvA.op hvA.low hn o1 o2 o3 (M := v) hcon
    have hτA : τ ∈ Alive V₀ γ := ⟨n, hτ.trans hv⟩
    have h1 : Tendsto (fun t => posAt V₀ γ (ω t) + Complex.I) (late J) (𝓝 (posAt V₀ γ τ + Complex.I)) :=
      ((hγ.walks.continuousAt_pos hτA).tendsto.comp (hωτ.mono_right nhdsWithin_le_nhds)).add_const _
    have h2 := tendsto_nhds_unique (h1.congr' (by
      filter_upwards [hlateJ] with t ht using (hbp _ (o4 t ht)).symm)) hblim
    have h3 : (0 : ℝ) < (posAt V₀ γ τ + Complex.I).im := N25_6Fin.mem_around_hWin.1 (hγ.walks.pos_mem hτA)
    rw [h2, Complex.ofReal_im] at h3
    exact lt_irrefl _ h3
  have hne : (Alive V₀ γ).Nonempty := ⟨_, endTime_alive 0⟩
  refine tendsto_def.2 fun O hO => ?_
  obtain ⟨t₀, ht₀, h1⟩ := (late_basis hn).mem_iff.1 (tendsto_def.1 hblim O hO)
  refine (late_basis hne).mem_iff.2 ⟨ω t₀, o4 t₀ ht₀, fun v hv => ?_⟩
  obtain ⟨t, ht, hvt⟩ := hun v hv.1
  obtain ⟨u, hu, rfl⟩ := image_low hvA.low o2 o3 ht hvt.le
  exact h1 ⟨hu, (o1.lt_iff_lt ht₀ hu).1 hv.2⟩

/-- **The landing point is a Borel function of the ray.** -/
theorem exists_point (k : ℝ) : ∃ X : Ray → ℝ, Measurable X ∧ ∀ γ, Nice V₀ γ → ∀ y : ℝ,
    Tendsto (Passage.ray hWin Complex.I γ k 0).pos (late (Alive V₀ γ)) (𝓝 (y : ℂ)) → X γ = y := by
  obtain ⟨L, p, A, hF⟩ := exists_fam hWin Complex.I k 0
  refine ⟨fun γ => (limUnder atTop fun n => p (γ, tm V₀ n γ)).re, Complex.measurable_re.comp
    (lim_meas fun n => hF.mp.comp (measurable_id.prodMk (measurable_tm V₀ n))), fun γ h y hy => ?_⟩
  have h1 : Tendsto (fun n => p (γ, tm V₀ n γ)) atTop (𝓝 (y : ℂ)) := by
    refine (hy.comp (late_tm h)).congr fun n => ?_
    show (Passage.ray hWin Complex.I γ k 0).pos (Ray.endTime V₀ γ n) = p (γ, tm V₀ n γ)
    rw [tm_eq h, hF.ep γ h _ (endTime_alive n)]
  show (limUnder atTop fun n => p (γ, tm V₀ n γ)).re = y
  rw [h1.limUnder_eq, Complex.ofReal_re]

end IGBlueprint.Lib.N31_1FinN1
