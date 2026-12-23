import IGBlueprint.Lib.N59_2FinTurnA
import IGBlueprint.Lib.N4_1GapLift

/-!
# Node 59.2: the turning theorem on a connected domain

`turn`: a continuous argument of `f'` on a connected domain of the upper half plane which vanishes
at one collared real end vanishes at the other, if `f` keeps the order of the two ends.
-/

set_option autoImplicit false
noncomputable section

open Set Complex Metric Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N59_2Fin

open IGBlueprint.Lib.N4_2 hiding core

/-- Near a collar the lift of `arg f'` has a limit. -/
theorem lift_limit {f g : ℂ → ℂ} {b : ℂ → ℝ} {p δ : ℝ} (hp : Collar f g p δ)
    (hb : ContinuousOn b (ball (p : ℂ) δ ∩ UH))
    (hd : ∀ z ∈ ball (p : ℂ) δ ∩ UH, IGBlueprint.ArgOf (b z) (deriv f z)) :
    ∃ n : ℤ, Tendsto b (𝓝[UH] (p : ℂ)) (𝓝 (n * (2 * π))) := by
  have hUo : IsOpen UH := isOpen_lt continuous_const continuous_im
  have hd0 : ContinuousAt (deriv g) p := (hp.diff.deriv isOpen_ball).continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self hp.pos))
  have hs : ∀ᶠ z in 𝓝 (p : ℂ), 0 < (deriv g z).re :=
    (continuous_re.continuousAt.comp hd0).eventually (lt_mem_nhds hp.re)
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 hs
  set ρ := min r δ with hρ
  have hρ0 : 0 < ρ := lt_min hr hp.pos
  set D := ball (p : ℂ) ρ ∩ UH with hD
  have hDc : IsPreconnected D := ((convex_ball _ _).inter
    (convex_halfSpace_im_gt 0)).isPreconnected
  have hDb : D ⊆ ball (p : ℂ) δ ∩ UH := fun z hz =>
    ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  have hder : ∀ z ∈ D, deriv g z = deriv f z := by
    intro z hz
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ball.mem_nhds (hDb hz).1, hUo.mem_nhds hz.2] with w hw hw'
    exact hp.eq w hw hw'
  have hre : ∀ z ∈ ball (p : ℂ) ρ, 0 < (deriv g z).re := fun z hz =>
    hrs z (ball_subset_ball (min_le_left _ _) hz)
  have hcg : ContinuousOn (fun z => arg (deriv g z)) (ball (p : ℂ) ρ) := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (hre z hz)))).comp ?_
    exact (hp.diff.deriv isOpen_ball).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (ball_subset_ball (min_le_right _ _) hz))
  have hlift : ∀ z ∈ D, IGBlueprint.ArgOf (b z) (deriv f z) ∧
      IGBlueprint.ArgOf (arg (deriv g z)) (deriv f z) := by
    intro z hz
    refine ⟨hd z (hDb hz), ?_⟩
    rw [← hder z hz]
    exact argOf_arg fun h => by have := hre z hz.1; rw [h] at this; simp at this
  set z0 : ℂ := p + (ρ / 2 : ℝ) * I with hz0
  have hz0D : z0 ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq, hz0, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · show 0 < z0.im
      simp [hz0, hρ0]
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hlift z0 hz0D).1 (hlift z0 hz0D).2
  refine ⟨n, ?_⟩
  have hargp : arg (deriv g p) = 0 := arg_eq_zero_of_pos hp.im hp.re
  have h1 : Tendsto (fun z => arg (deriv g z) + n * (2 * π)) (𝓝[UH] (p : ℂ))
      (𝓝 (n * (2 * π))) := by
    have h2 : ContinuousAt (fun z => arg (deriv g z)) (p : ℂ) :=
      hcg.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ0))
    have h3 := (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := UH))).add_const (n * (2 * π))
    simpa only [hargp, zero_add] using h3
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (p : ℂ) hρ0)] with z hz hz'
  have h4 := N4_1Gap.lifts_sub_const hDc (hb.mono hDb) (hcg.mono inter_subset_left) hlift
    ⟨hz', hz⟩ hz0D
  rw [hn] at h4
  linarith

/-- **Turning.** A continuous argument of `f'` on a connected domain which vanishes at the real
end `q` vanishes at the real end `p`, if `f` keeps the order of the two ends. -/
theorem turn {f gp gq : ℂ → ℂ} {b : ℂ → ℝ} {U : Set ℂ} {p q δ δ' : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUH : U ⊆ UH) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hmap : MapsTo f U UH) (hp : Collar f gp p δ) (hq : Collar f gq q δ')
    (hpU : ball (p : ℂ) δ ∩ UH ⊆ U) (hqU : ball (q : ℂ) δ' ∩ UH ⊆ U)
    (hb : ContinuousOn b U) (hd : ∀ z ∈ U, IGBlueprint.ArgOf (b z) (deriv f z))
    (hbq : Tendsto b (𝓝[UH] (q : ℂ)) (𝓝 0))
    (hord : 0 < (q - p) * ((gq q).re - (gp p).re)) :
    Tendsto b (𝓝[UH] (p : ℂ)) (𝓝 0) := by
  obtain ⟨n, hn⟩ := lift_limit hp (hb.mono hpU) fun z hz => hd z (hpU hz)
  have hne : q ≠ p := fun h => by rw [h] at hord; simp at hord
  set ρ := min (min δ δ') (|q - p| / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hp.pos hq.pos) (by
    have := abs_pos.2 (sub_ne_zero.2 hne); positivity)
  have hρp : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρq : ρ ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have hρ2 : 2 * ρ ≤ |q - p| := by have := min_le_right (min δ δ') (|q - p| / 2); linarith
  -- vertical segments at the two ends, joined in `U`
  have hv : ∀ x s : ℝ, 0 < s → s < ρ → (x : ℂ) + s * I ∈ ball (x : ℂ) ρ ∩ UH := by
    intro x s hs hsρ
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, abs_of_pos hs]
      exact hsρ
    · show 0 < ((x : ℂ) + s * I).im
      simpa using hs
  have hpU' : ball (p : ℂ) ρ ∩ UH ⊆ U := (inter_subset_inter_left _ (ball_subset_ball hρp)).trans hpU
  have hqU' : ball (q : ℂ) ρ ∩ UH ⊆ U := (inter_subset_inter_left _ (ball_subset_ball hρq)).trans hqU
  have hP := hpU' (hv p (ρ / 2) (by positivity) (by linarith))
  have hQ := hqU' (hv q (ρ / 2) (by positivity) (by linarith))
  have hUp : IsPathConnected U := hU.isConnected_iff_isPathConnected.1 ⟨⟨_, hP⟩, hUc⟩
  obtain ⟨σ, hσ⟩ := hUp.joinedIn _ hP _ hQ
  -- the path: vertical up, `σ`, vertical down
  let γ : ℝ → ℂ := fun t =>
    if t ≤ 1 / 3 then (p : ℂ) + ((3 * t * (ρ / 2) : ℝ) : ℂ) * I
    else if t ≤ 2 / 3 then σ.extend (3 * t - 1)
    else (q : ℂ) + ((3 * (1 - t) * (ρ / 2) : ℝ) : ℂ) * I
  have hγc : Continuous γ := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le ?_ (by fun_prop) continuous_id
      continuous_const ?_) continuous_id continuous_const ?_
    · exact σ.continuous_extend.comp (by fun_prop)
    · rintro x (rfl : x = 2 / 3)
      norm_num
    · rintro x (rfl : x = 1 / 3)
      norm_num
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by
    have h1 : ¬ (1 : ℝ) ≤ 1 / 3 := by norm_num
    have h2 : ¬ (1 : ℝ) ≤ 2 / 3 := by norm_num
    simp only [γ, h1, h2, if_false]
    simp
  have hγU : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U := by
    intro t ht
    simp only [γ]
    split_ifs with h1 h2
    · exact hpU' (hv p _ (by have := ht.1; positivity) (by nlinarith))
    · have hm : 3 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [Path.extend_apply _ hm]
      exact hσ _
    · have := ht.2
      exact hqU' (hv q _ (by have : 0 < 1 - t := by linarith
                             positivity) (by nlinarith))
  let a : ℝ → ℝ := fun t => if t ≤ 0 then n * (2 * π) else if 1 ≤ t then 0 else b (γ t)
  have ha0 : a 0 = n * (2 * π) := by simp [a]
  have ha1 : a 1 = 0 := by simp [a]
  have ham : ∀ t ∈ Ioo (0 : ℝ) 1, a t = b (γ t) := fun t ht => by
    simp only [a, if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2)]
  have hgo : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ UH := fun t ht => hUH (hγU t ht)
  have hac : ContinuousOn a (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have h1 : Tendsto γ (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[UH] (p : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hgo⟩
        rw [← hγ0]; exact hγc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto a (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (a 0)) := by
        rw [ha0]
        exact (hn.comp h1).congr' (eventually_nhdsWithin_of_forall fun t ht => (ham t ht).symm)
      have h3 : ContinuousWithinAt a (insert 0 (Ioo (0 : ℝ) 1)) 0 :=
        continuousWithinAt_insert_self.2 h2
      refine h3.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with s hs hs1
      rcases eq_or_lt_of_le hs.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hs1⟩
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'
      have h1 : Tendsto γ (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝[UH] (q : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hgo⟩
        rw [← hγ1]; exact hγc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto a (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (a 1)) := by
        rw [ha1]
        exact (hbq.comp h1).congr' (eventually_nhdsWithin_of_forall fun t ht => (ham t ht).symm)
      have h3 : ContinuousWithinAt a (insert 1 (Ioo (0 : ℝ) 1)) 1 :=
        continuousWithinAt_insert_self.2 h2
      refine h3.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with s hs hs1
      rcases eq_or_lt_of_le hs.2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hs1, h⟩
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun s => b (γ s)) t :=
        ContinuousAt.comp (f := γ) (g := b) (hb.continuousAt (hU.mem_nhds (hγU t ⟨h, h'⟩)))
          hγc.continuousAt
      refine h1.congr ?_
      filter_upwards [Ioo_mem_nhds h h'] with s hs using (ham s hs).symm
  have h := core hU (fun z hz => hUH hz) hf hinj (fun z hz => hmap hz) hρ2 (hp.mono hρ0 hρp)
    (hq.mono hρ0 hρq) hγc.continuousOn hγ0 hγ1 hγU hac ha1
    (fun t ht => by rw [ham t ht]; exact hd _ (hγU t ht)) hord
  rw [← ha0, h] at hn
  exact hn

end IGBlueprint.Lib.N59_2Fin
