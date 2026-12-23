import IGBlueprint.Lib.N53_3FinChA
import IGBlueprint.Lib.N62_8FinDetLft

/-!
# Node 53.3: two lifts of the secants of one chart

`sc2_eq`: the lift `S` of `Sc2` and a pair lift `L` in a half disc with the same diagonal agree at two real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Ba
open IGBlueprint.Lib.N62_8Fin (base)

variable {E : ℂ → ℂ} {θ : ℂ → ℝ} {x y t₀ r : ℝ} {S : ℂ × ℂ → ℝ} {L : ℂ → ℂ → ℝ}

theorem sc2_eq (h : Adm E θ x y) (hS : Sc2 E θ x y S) (hL : PairLift (base r) (fun z => E (t₀ + z)) L)
    (hd : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (θ (t₀ + z)))) (hx : x - t₀ ∈ Ioo (-r) r) (hy : y - t₀ ∈ Ioo (-r) r) :
    S (x, y) = L ((x - t₀ : ℝ) : ℂ) ((y - t₀ : ℝ) : ℂ) := by
  set P : ℝ → ℝ → ℂ := fun u s => ((x - t₀ + u * (y - x) : ℝ) : ℂ) + (s : ℂ) * Complex.I with hP
  have him : ∀ u s, (P u s).im = s := fun u s => by simp [hP]
  have hdx : ((y - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h.ne.symm
  have hPt : ∀ u s, (t₀ : ℂ) + P u s = ((x + u * (y - x) : ℝ) : ℂ) + (s : ℂ) * Complex.I := fun u s => by simp only [hP]; push_cast; ring
  have hsub : ∀ u u' s, P u' s - P u s = ((u' - u : ℝ) : ℂ) * ((y - x : ℝ) : ℂ) := fun u u' s => by simp only [hP]; push_cast; ring
  -- a height
  obtain ⟨e, he, hP0, hP1⟩ : ∃ e > 0, (∀ s ∈ Icc 0 e, P 0 s ∈ ball (0 : ℂ) r) ∧ ∀ s ∈ Icc 0 e, P 1 s ∈ ball (0 : ℂ) r := by
    have hk : ∀ u, P u 0 ∈ ball (0 : ℂ) r → ∃ e > 0, ∀ s ∈ Icc 0 e, P u s ∈ ball (0 : ℂ) r := fun u hu => by
      have hc : Continuous (P u) := by simp only [hP]; fun_prop
      obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hc) 0 hu
      exact ⟨e / 2, half_pos he, fun s hs => h1 (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])⟩
    obtain ⟨e, he, h1⟩ := hk 0 (by
      have : P 0 0 = ((x - t₀ : ℝ) : ℂ) := by simp [hP]
      rw [this, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx)
    obtain ⟨e', he', h1'⟩ := hk 1 (by
      have : P 1 0 = ((y - t₀ : ℝ) : ℂ) := by simp [hP]
      rw [this, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hy)
    exact ⟨min e e', lt_min he he', fun s hs => h1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩, fun s hs => h1' s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, P u e ∈ halfDisk r := fun u hu => by
    refine ⟨by show 0 < (P u e).im; rw [him]; exact he, ?_⟩
    have h1 := (convex_ball (0 : ℂ) r) (hP0 e ⟨he.le, le_rfl⟩) (hP1 e ⟨he.le, le_rfl⟩) (sub_nonneg.2 hu.2) hu.1 (by ring)
    convert h1 using 1
    simp only [hP, Complex.real_smul]; push_cast; ring
  have hbs : halfDisk r ⊆ base r := fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), mem_ball_zero_iff.1 hz.2⟩
  have hint : ∀ u s u' : ℝ, P u s ∈ base r → P u' s ∈ base r → (t₀ : ℂ) + P u s ∈ Hx x → (t₀ : ℂ) + P u' s ∈ Hx y → u ≠ u' →
      ∃ n : ℤ, S (t₀ + P u s, t₀ + P u' s) - L (P u s) (P u' s) = n * fullTurn := fun u s u' a1 a2 a3 a4 a5 => by
    have hne : P u s ≠ P u' s := fun e' => by
      have := hsub u u' s
      rw [← e', sub_self] at this
      rcases mul_eq_zero.1 this.symm with h1 | h1
      · exact a5 (sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h1)).symm
      · exact hdx h1
    have h1 := hS.arg _ a3 _ a4
    rw [dslope_of_ne _ (fun e' => hne (add_left_cancel e').symm), slope_def_field, add_sub_add_left_eq_sub] at h1
    exact N27_1Fin.argOf_diff h1 (hL.2 _ a1 _ a2 hne).1
  -- up
  have k1 : S (t₀ + P 0 0, t₀ + P 1 0) - L (P 0 0) (P 1 0) = S (t₀ + P 0 e, t₀ + P 1 e) - L (P 0 e) (P 1 e) := by
    have m0 : ∀ s ∈ Icc 0 e, P 0 s ∈ base r := fun s hs => ⟨by rw [him]; exact hs.1, mem_ball_zero_iff.1 (hP0 s hs)⟩
    have m1 : ∀ s ∈ Icc 0 e, P 1 s ∈ base r := fun s hs => ⟨by rw [him]; exact hs.1, mem_ball_zero_iff.1 (hP1 s hs)⟩
    have n0 : ∀ s ∈ Icc 0 e, (t₀ : ℂ) + P 0 s ∈ Hx x := fun s hs => by
      rw [hPt]
      rcases hs.1.eq_or_lt with h1 | h1
      · left; rw [← h1]; simp
      · right; show 0 < (_ : ℂ).im; simpa using h1
    have n1 : ∀ s ∈ Icc 0 e, (t₀ : ℂ) + P 1 s ∈ Hx y := fun s hs => by
      rw [hPt]
      rcases hs.1.eq_or_lt with h1 | h1
      · left; rw [← h1]; simp
      · right; show 0 < (_ : ℂ).im; simpa using h1
    have hc : ∀ u, Continuous (P u) := fun u => by simp only [hP]; fun_prop
    refine N29_1.connected_turn_constant (U := Icc 0 e) (d := fun s => S (t₀ + P 0 s, t₀ + P 1 s) - L (P 0 s) (P 1 s)) isPreconnected_Icc ?_ (fun s hs => hint 0 s 1 (m0 s hs) (m1 s hs) (n0 s hs) (n1 s hs) zero_ne_one)
      ⟨le_rfl, he.le⟩ ⟨he.le, le_rfl⟩
    refine ContinuousOn.sub ?_ ?_
    · exact hS.cont.comp (((hc 0).const_add _).prodMk ((hc 1).const_add _)).continuousOn fun s hs => ⟨n0 s hs, n1 s hs⟩
    · refine hL.1.comp ((hc 0).prodMk (hc 1)).continuousOn fun s hs => ⟨m0 s hs, m1 s hs, fun e' => hdx ?_⟩
      have := hsub 0 1 s
      rw [← show P 0 s = P 1 s from e', sub_self] at this
      simpa using this.symm
  -- to the diagonal
  have hH : ∀ u ∈ Icc (0 : ℝ) 1, (t₀ : ℂ) + P u e ∈ H := fun u _ => by rw [hPt]; show 0 < (_ : ℂ).im; simpa using he
  have hcu : Continuous fun u => P u e := by simp only [hP]; fun_prop
  set g : ℝ → ℝ := fun u => S (t₀ + P 0 e, t₀ + P u e) - L (P 0 e) (P u e) with hg
  have hne : ∀ u, 0 < u → P u e ≠ P 0 e := fun u hu e' => by
    have := hsub 0 u e
    rw [e', sub_self, sub_zero] at this
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · exact hu.ne' (Complex.ofReal_eq_zero.1 h1)
    · exact hdx h1
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have k2 : ∀ u ∈ Ioc (0 : ℝ) 1, g u = g 1 := fun u hu => by
    refine N29_1.connected_turn_constant isPreconnected_Ioc ?_ (fun v hv => ?_) hu ⟨one_pos, le_rfl⟩
    · refine ContinuousOn.sub ?_ ?_
      · exact hS.cont.comp (continuous_const.prodMk (hcu.const_add _)).continuousOn fun v hv => ⟨Or.inr (hH 0 h01), Or.inr (hH v (Ioc_subset_Icc_self hv))⟩
      · exact hL.1.comp (continuous_const.prodMk hcu).continuousOn fun v hv => ⟨hbs (hb 0 h01), hbs (hb v (Ioc_subset_Icc_self hv)), (hne v hv.1).symm⟩
    · exact hint 0 e v (hbs (hb 0 h01)) (hbs (hb v (Ioc_subset_Icc_self hv))) (Or.inr (hH 0 h01)) (Or.inr (hH v (Ioc_subset_Icc_self hv))) hv.1.ne
  have k3 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun u => S (t₀ + P 0 e, t₀ + P u e)) (𝓝[>] 0) (𝓝 (S (t₀ + P 0 e, t₀ + P 0 e))) := by
      have h1 : ContinuousWithinAt (fun u => S (t₀ + P 0 e, t₀ + P u e)) (Icc 0 1) 0 :=
        (hS.cont.comp (continuous_const.prodMk (hcu.const_add _)).continuousOn fun v hv => ⟨Or.inr (hH 0 h01), Or.inr (hH v hv)⟩) 0 h01
      exact h1.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self))
    have a2 : Tendsto (fun u => L (P 0 e) (P u e)) (𝓝[>] 0) (𝓝 (θ (t₀ + P 0 e))) :=
      (hd _ (hb 0 h01)).comp (tendsto_nhdsWithin_iff.2 ⟨(hcu.tendsto 0).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with u hu using hne u hu⟩)
    have := a1.sub a2
    rwa [hS.diag _ (hH 0 h01), sub_self] at this
  have k4 : g 1 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) k3
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with u hu using (k2 u hu).symm
  have k5 := k1.trans k4
  have p0 : P 0 0 = ((x - t₀ : ℝ) : ℂ) := by simp [hP]
  have p1 : P 1 0 = ((y - t₀ : ℝ) : ℂ) := by simp [hP]
  have q0 : (t₀ : ℂ) + P 0 0 = x := by rw [hPt]; simp
  have q1 : (t₀ : ℂ) + P 1 0 = y := by rw [hPt]; simp
  rw [q0, q1, p0, p1] at k5
  linarith

end IGBlueprint.Lib.N53_3Fin.Ch
