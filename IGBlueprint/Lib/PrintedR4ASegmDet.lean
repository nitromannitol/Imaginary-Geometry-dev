import IGBlueprint.Lib.RingStrandsDef
import IGBlueprint.Lib.PrintedR4ASegmGeom
import IGBlueprint.Lib.N25_2Harm
import IGBlueprint.S31NetsData

/-!
# From one disc to a segment

A path follows the plane line of a point. Lines of dyadic points merge into that line near each of its points, and in
a small disc the given paths are the lines of the plane field up to the exit. So the path is a segment of them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N31_1Fin

namespace IGBlueprint.PrintedIV.R4A

theorem segm_det {o o' : ℂ} {ρ s' q s r : ℝ} {z' : ℂ} {w : ℕ → ℂ} {X : ℕ → ℝ → ℂ} {L : ℂ → ℝ → ℂ}
    {A : ℝ → ℂ} {τ : ℝ → ℝ}
    (hw' : dyadicSeeds (ballWin o ρ) ⊆ range w) (hsq : s < q) (hqr : q < r) (hτ : Fol A (L z') s r τ)
    (hA : Continuous A) (hloc : IGBlueprint.Lib.RingStrands.LocAt L z')
    (hbot : ∀ l : ℕ, ∀ p ∈ mesh l, Tendsto (L p) atBot (𝓝 p))
    (hgd : IGBlueprint.Lib.RingStrands.GoodDisc (ballWin o ρ) o' s') (hq : A q ∈ ball o' s')
    (hsame : ∀ i, w i ∈ ball o' (4 * s') → IGBlueprint.Lib.RingStrands.SameTo (X i) (L (w i)) (ball o' (4 * s'))) :
    IGBlueprint.Lib.RingStrands.Segm (ballWin o ρ) w X A q := by
  have hs' : 0 < s' := hgd.2.2.1
  have hpts : points (ballWin o ρ) = ball o ρ := Lib.N25_2.points_ballWin o ρ
  have hin : ball o' (4 * s') ⊆ ball o ρ := by
    have h6 : points (ballWin o' (6 * s')) = ball o' (6 * s') := Lib.N25_2.points_ballWin o' (6 * s')
    have := hgd.2.2.2.2
    rw [h6, hpts] at this
    exact (ball_subset_ball (by linarith)).trans (subset_closure.trans this)
  -- a short interval about `q` on which the path stays near the centre
  have h1 : ∀ᶠ m in 𝓝 q, A m ∈ ball o' s' := hA.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hq)
  have hnear : ∀ᶠ m in 𝓝 q, A m ∈ ball o' s' ∧ m ∈ Ioo s r := h1.and (Ioo_mem_nhds hsq hqr)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have hI : ∀ m ∈ Icc (q - d) (q + d), A m ∈ ball o' s' ∧ m ∈ Ioo s r := by
    intro m hm
    refine hball ?_
    rw [Real.dist_eq]
    have : |m - q| ≤ d := abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
    linarith
  set q0 := q - d with hq0
  set q1 := q - d / 2 with hq1
  set b := q + d with hb
  have h01 : q0 < q1 := by linarith
  have h1q : q1 < q := by linarith
  have hqb : q < b := by linarith
  have h1b : q1 < b := h1q.trans hqb
  have hsub0 : Icc q0 b ⊆ Icc s r := fun m hm => Ioo_subset_Icc_self (hI m hm).2
  have hsub1 : Icc q1 b ⊆ Icc q0 b := Icc_subset_Icc_left h01.le
  have hτc : ContinuousOn τ (Icc q0 b) := ContinuousOn.mono hτ.cont hsub0
  have hτm : StrictMonoOn τ (Icc q0 b) := StrictMonoOn.mono hτ.mono hsub0
  have hτe : ∀ m ∈ Icc q0 b, L z' (τ m) = A m := fun m hm => hτ.pos m (hsub0 hm)
  have m0 : q0 ∈ Icc q0 b := left_mem_Icc.2 (h01.trans h1b).le
  have m1 : q1 ∈ Icc q0 b := ⟨h01.le, h1b.le⟩
  have mb : b ∈ Icc q0 b := right_mem_Icc.2 (h01.trans h1b).le
  set c := τ q1 with hc
  set ε := min s' (c - τ q0) with hε
  have hε0 : 0 < ε := lt_min hs' (sub_pos.2 (hτm m0 m1 h01))
  obtain ⟨l, p, hp, s1, hs1, t1, ⟨e, he⟩, hcl⟩ := hloc c ε hε0
  have hLc : L z' c = A q1 := hτe q1 m1
  have hcball : closedBall (L z' c) ε ⊆ ball o' (4 * s') := by
    refine closedBall_subset_ball' ?_
    have h1 := mem_ball.1 (hI q1 (hsub1 (left_mem_Icc.2 h1b.le) |> fun h => h)).1
    rw [hLc]
    have h2 : ε ≤ s' := min_le_left _ _
    linarith
  have hpc : p ∈ closedBall (L z' c) ε :=
    isClosed_closedBall.mem_of_tendsto (hbot l p hp)
      ((eventually_le_atBot t1).mono fun x hx => hcl x hx)
  have hpW : p ∈ ball o' (4 * s') := hcball hpc
  have hpw : p ∈ range w := by
    refine hw' ⟨by rw [hpts]; exact hin hpW, ?_⟩
    obtain ⟨a1, a2, h⟩ := hp
    exact ⟨l, a1, a2, h⟩
  obtain ⟨i, hi⟩ := hpw
  have hge : ∀ m ∈ Icc q1 b, s1 ≤ τ m := fun m hm =>
    hs1.2.trans (hτm.monotoneOn m1 (hsub1 hm) hm.1)
  set σ1 : ℝ → ℝ := fun m => if h : s1 ≤ τ m then (e ⟨τ m, h⟩ : ℝ) else 0 with hσ1
  have hσv : ∀ m (hm : m ∈ Icc q1 b), σ1 m = e ⟨τ m, hge m hm⟩ := fun m hm => dif_pos (hge m hm)
  have hσm : StrictMonoOn σ1 (Icc q1 b) := by
    intro x hx y hy hxy
    rw [hσv x hx, hσv y hy]
    exact e.strictMono (show (⟨τ x, hge x hx⟩ : Ici s1) < ⟨τ y, hge y hy⟩ from
      hτm (hsub1 hx) (hsub1 hy) hxy)
  have hσc : ContinuousOn σ1 (Icc q1 b) := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun m : Icc q1 b => (⟨τ m, hge m m.2⟩ : Ici s1) :=
      (continuousOn_iff_continuous_restrict.1 (hτc.mono hsub1)).subtype_mk _
    exact (continuous_subtype_val.comp (e.continuous.comp h1)).congr fun m => (hσv m m.2).symm
  have hσe : ∀ m ∈ Icc q1 b, L p (σ1 m) = A m := fun m hm => by
    rw [hσv m hm, he]
    exact hτe m (hsub1 hm)
  -- the line of `p` stays in the disc up to the image of `b`
  have hstay : ∀ x ≤ σ1 b, L p x ∈ ball o' (4 * s') := by
    intro x hx
    by_cases hxt : x ≤ t1
    · exact hcball (hcl x hxt)
    have hxt' : t1 ≤ x := (not_le.1 hxt).le
    have mb1 : b ∈ Icc q1 b := right_mem_Icc.2 h1b.le
    set y := e.symm ⟨x, hxt'⟩ with hy
    have hyx : (e y : ℝ) = x := by rw [hy, e.apply_symm_apply]
    have hyb : y ≤ ⟨τ b, hge b mb1⟩ := by
      have : (⟨x, hxt'⟩ : Ici t1) ≤ e ⟨τ b, hge b mb1⟩ := by
        change x ≤ (e ⟨τ b, hge b mb1⟩ : ℝ)
        rw [← hσv b mb1]; exact hx
      simpa [hy] using e.symm.monotone this
    have h0y : τ q0 ≤ (y : ℝ) := by
      have h1 : c - ε ≤ s1 := hs1.1
      have h2 : ε ≤ c - τ q0 := min_le_right _ _
      have h3 : s1 ≤ (y : ℝ) := y.2
      linarith
    obtain ⟨m, hm, hmy⟩ := intermediate_value_Icc (h01.trans h1b).le hτc ⟨h0y, hyb⟩
    rw [← hyx, he y, ← hmy, hτe m hm]
    exact ball_subset_ball (by linarith) (hI m hm).1
  obtain ⟨T, T', hT, hT', f, hf⟩ := hsame i (by rw [hi]; exact hpW)
  rw [hi] at hT' hf
  have hbT : σ1 b < T' := by
    by_contra h
    exact hT'.1 (hstay T' (not_lt.1 h))
  have hle : ∀ m ∈ Icc q1 b, σ1 m ≤ T' := fun m hm =>
    (hσm.monotoneOn hm (right_mem_Icc.2 h1b.le) hm.2).trans hbT.le
  set τ' : ℝ → ℝ := fun m => if h : σ1 m ≤ T' then (f.symm ⟨σ1 m, h⟩ : ℝ) else 0 with hτ'
  have hτv : ∀ m (hm : m ∈ Icc q1 b), τ' m = f.symm ⟨σ1 m, hle m hm⟩ := fun m hm => dif_pos (hle m hm)
  have hτ'm : StrictMonoOn τ' (Icc q1 b) := by
    intro x hx y hy hxy
    rw [hτv x hx, hτv y hy]
    exact f.symm.strictMono (show (⟨σ1 x, hle x hx⟩ : Iic T') < ⟨σ1 y, hle y hy⟩ from hσm hx hy hxy)
  have hτ'c : ContinuousOn τ' (Icc q1 b) := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun m : Icc q1 b => (⟨σ1 m, hle m m.2⟩ : Iic T') :=
      (continuousOn_iff_continuous_restrict.1 hσc).subtype_mk _
    exact (continuous_subtype_val.comp (f.symm.continuous.comp h1)).congr fun m => (hτv m m.2).symm
  have hτ'e : ∀ m ∈ Icc q1 b, X i (τ' m) = A m := by
    intro m hm
    rw [hτv m hm, ← hf, f.apply_symm_apply]
    exact hσe m hm
  refine ⟨q1, b, h1q, hqb, o', s', hgd, i, by rw [hi]; exact hpW, T, hT, τ', ⟨hτ'c, hτ'm, hτ'e⟩, ?_⟩
  intro m hm
  have h1 : τ' m ≤ T := by rw [hτv m hm]; exact (f.symm _).2
  refine lt_of_le_of_ne h1 fun h => hT.1 ?_
  rw [← h, hτ'e m hm]
  exact ball_subset_ball (by linarith) (hI m (hsub1 hm)).1

end IGBlueprint.PrintedIV.R4A
