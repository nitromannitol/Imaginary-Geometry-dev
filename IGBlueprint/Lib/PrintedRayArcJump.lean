import IGBlueprint.Lib.PrintedRayArcSide
import IGBlueprint.DiskMean

/-!
# Functions continuous up to a multiple of the argument

The calculus used at a boundary point of the half disc: `F` has a jump if `F - C arg` has a limit for some `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

/-- `F` is continuous at `0`, from the upper half plane, up to a multiple of `arg`. -/
def ArgJump (F : ℂ → ℝ) : Prop :=
  ∃ C L : ℝ, Tendsto (fun w => F w - C * arg w) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 L)

theorem argJump_of_tendsto {F : ℂ → ℝ} {L : ℝ} (h : Tendsto F (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 L)) : ArgJump F :=
  ⟨0, L, by simpa using h⟩

theorem argJump_const (c : ℝ) : ArgJump fun _ => c :=
  argJump_of_tendsto tendsto_const_nhds

theorem ArgJump.add {F G : ℂ → ℝ} (h : ArgJump F) (h' : ArgJump G) : ArgJump fun w => F w + G w := by
  obtain ⟨C, L, h⟩ := h
  obtain ⟨C', L', h'⟩ := h'
  exact ⟨C + C', L + L', (h.add h').congr fun w => by ring⟩

theorem ArgJump.sub {F G : ℂ → ℝ} (h : ArgJump F) (h' : ArgJump G) : ArgJump fun w => F w - G w := by
  obtain ⟨C, L, h⟩ := h
  obtain ⟨C', L', h'⟩ := h'
  exact ⟨C - C', L - L', (h.sub h').congr fun w => by ring⟩

theorem ArgJump.const_mul {F : ℂ → ℝ} (h : ArgJump F) (c : ℝ) : ArgJump fun w => c * F w := by
  obtain ⟨C, L, h⟩ := h
  exact ⟨c * C, c * L, (h.const_mul c).congr fun w => by ring⟩

theorem argJump_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℝ} (h : ∀ i ∈ s, ArgJump (F i)) :
    ArgJump fun w => ∑ i ∈ s, F i w := by
  classical
  induction s using Finset.induction with
  | empty => simpa using argJump_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ArgJump.harmonic {g : ℂ → ℂ} (h : ∀ t : ℝ, ArgJump fun w => arg (1 - g w * cis (-t)))
    (a : CircleWord) (q C : ℝ) : ArgJump fun w => a.harmonic q C (g w) := by
  unfold CircleWord.harmonic
  exact ((argJump_const _).sub ((h a.w).const_mul _)).sub
    (argJump_sum _ fun i _ => (h (a.v i)).const_mul _)

/-- The jump of an argument of the reflected exterior coordinate. -/
theorem argJump_coord {Φ g : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hΦ : AnalyticOnNhd ℂ Φ (ball 0 s))
    (hre : (Φ 0).re = 0) (hd : (deriv Φ 0).re = 0 ∧ 0 < (deriv Φ 0).im)
    (hexp : ∀ w ∈ halfDisk s, exp (Φ w) = g w) (t : ℝ) : ArgJump fun w => arg (1 - g w * cis (-t)) := by
  obtain ⟨C, L, h⟩ := tendsto_jump (Φ := Φ) (y := 0) (t := t)
    (by simpa using hΦ 0 (mem_ball_self hs)) (by simpa using hre) (by simpa using hd)
  refine ⟨C, L, ?_⟩
  simp only [ofReal_zero, sub_zero] at h
  refine h.congr' ?_
  have h1 : ∀ᶠ w in 𝓝[IGBlueprint.H] (0 : ℂ), w ∈ ball (0 : ℂ) s :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hs)
  filter_upwards [self_mem_nhdsWithin, h1] with w hw hws
  have h2 : exp (Φ w - t * I) = g w * cis (-t) := by
    rw [sub_eq_add_neg, exp_add, hexp w ⟨hw, hws⟩]
    unfold cis
    push_cast
    ring_nf
  rw [h2]

/-- A continuous function whose exponential tends to a nonzero limit tends to a limit. -/
theorem tendsto_of_exp {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn h (halfDisk r)) {c : ℂ} (hc0 : c ≠ 0)
    (hl : Tendsto (fun w => exp (h w)) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 c)) :
    ∃ L : ℂ, Tendsto h (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 L) := by
  have h1 : Tendsto (fun w => exp (h w) / c) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 1) := by
    simpa [div_self hc0] using hl.div_const c
  have h2 := h1.eventually (ball_mem_nhds (1 : ℂ) one_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨δ, hδ, h2⟩ := h2
  set ρ := min δ r with hρ
  have hρ0 : 0 < ρ := lt_min hδ hr
  have hsub : halfDisk ρ ⊆ halfDisk r := Lib.N30_2Fin.halfDisk_mono (min_le_right _ _)
  have hsl : ∀ w ∈ halfDisk ρ, exp (h w) / c ∈ slitPlane := by
    intro w hw
    have h3 : dist (exp (h w) / c) 1 < 1 :=
      mem_ball.1 (h2 ((mem_ball.1 hw.2).trans_le (min_le_left _ _)) hw.1)
    have h4 := mem_slitPlane_of_norm_lt_one (z := exp (h w) / c - 1) (by rwa [← dist_eq_norm])
    rwa [add_sub_cancel] at h4
  set ℓ : ℂ → ℂ := fun w => log (exp (h w) / c) with hℓ
  have hℓc : ContinuousOn ℓ (halfDisk ρ) := ((hc.mono hsub).cexp.div_const c).clog hsl
  have hk : ∀ w ∈ halfDisk ρ, exp (h w - ℓ w) = c := by
    intro w hw
    rw [exp_sub, hℓ]
    simp only
    rw [exp_log (div_ne_zero (exp_ne_zero _) hc0), div_div_cancel₀ (exp_ne_zero _)]
  obtain ⟨w0, hw0⟩ := Lib.N30_2Fin.halfDisk_nonempty hρ0
  have heq : ∀ w ∈ halfDisk ρ, h w = ℓ w + (h w0 - ℓ w0) := by
    intro w hw
    have := const_of_exp_eq_const (Lib.N30_2Fin.isPreconnected_halfDisk ρ) ((hc.mono hsub).sub hℓc) hk hw hw0
    simp only [Pi.sub_apply] at this
    linear_combination this
  have hℓl : Tendsto ℓ (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 0) := by
    have := h1.clog one_mem_slitPlane
    rwa [log_one] at this
  refine ⟨0 + (h w0 - ℓ w0), (hℓl.add_const _).congr' ?_⟩
  have h3 : ∀ᶠ w in 𝓝[IGBlueprint.H] (0 : ℂ), w ∈ ball (0 : ℂ) ρ :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ0)
  filter_upwards [self_mem_nhdsWithin, h3] with w hw hwρ
  exact (heq w ⟨hw, hwρ⟩).symm

end IGBlueprint.PrintedP5
