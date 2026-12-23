import IGBlueprint.Lib.N79_1RulPstDtnSec
import IGBlueprint.Lib.N79_1RulWalOne

/-!
# `DiskTurn` (step 1b of 79.1): one turn of the chart

`turn_from`: two arguments of the divided differences which agree at one pair agree at all pairs with the entrance. `turn_eq`: an argument which fits the
held line and has the limits of `Walls` is the one which reads the secants of the lower wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulDtn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulWal IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1RulOrd (turn_inj)
open IGBlueprint.Lib.N79_1Rul (rail baseRange Fits RailAt BaseAt EdgeAt)

theorem half_punct : IsPreconnected {z : ℂ | z ∈ closure H ∧ z ≠ 0} := by
  have hQ : IsPreconnected {w : ℂ | w.im ∈ Icc 0 π} :=
    ((convex_Icc (0:ℝ) π).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  have e : {z : ℂ | z ∈ closure H ∧ z ≠ 0} = Complex.exp '' {w : ℂ | w.im ∈ Icc 0 π} := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      show (Complex.log z).im ∈ Icc 0 π
      rw [Complex.log_im]; exact ⟨Complex.arg_nonneg_iff.2 (mem_cl.1 hz), Complex.arg_le_pi z⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨mem_cl.2 ?_, Complex.exp_ne_zero w⟩
      rw [Complex.exp_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hw)
  rw [e]; exact hQ.image _ Complex.continuous_exp.continuousOn

/-- Agreement at one pair gives agreement at all pairs with 0. -/
theorem turn_from {f : ℂ → ℂ} {T T' : ℂ → ℂ → ℝ} (hT : PairLift (closure H) f T) (hT' : PairLift (closure H) f T') {z w : ℂ} (hz : 0 ≤ z.im)
    (hzw : z.im ≤ w.im) (hne : z ≠ w) (h : T z w = T' z w) {v : ℂ} (hv : v ∈ closure H) (hv0 : v ≠ 0) : T 0 v = T' 0 v := by
  have c0 : (0 : ℂ) ∈ closure H := mem_cl.2 le_rfl
  have p1 : ∀ s ∈ Icc (0:ℝ) 1, z - s * z ∈ closure H ∧ w - s * z ∈ closure H ∧ z - s * z ≠ w - s * z := fun s hs => by
    refine ⟨mem_cl.2 ?_, mem_cl.2 ?_, fun e => hne (by linear_combination e)⟩
    · simp; nlinarith [hs.2]
    · simp; nlinarith [hs.2]
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Icc (0:ℝ) 1) (f := fun s => T (z - s * z) (w - s * z)) (g := fun s => T' (z - s * z) (w - s * z))
    (B := fun s => (f (w - s * z) - f (z - s * z)) / ((w - s * z) - (z - s * z))) isPreconnected_Icc ⟨0, le_rfl, zero_le_one⟩
    (hT.1.comp (f := fun s : ℝ => (z - s * z, w - s * z)) (by fun_prop) p1) (hT'.1.comp (f := fun s : ℝ => (z - s * z, w - s * z)) (by fun_prop) p1)
    (fun s hs => (hT.2 _ (p1 s hs).1 _ (p1 s hs).2.1 (p1 s hs).2.2).1) fun s hs => (hT'.2 _ (p1 s hs).1 _ (p1 s hs).2.1 (p1 s hs).2.2).1
  have e0 := hk 0 ⟨le_rfl, zero_le_one⟩
  have e1 := hk 1 ⟨zero_le_one, le_rfl⟩
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one, one_mul, sub_self] at e0 e1
  have k0 : k = 0 := turn_inj (by push_cast; linarith)
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (f := fun u => T 0 u) (g := fun u => T' 0 u) (B := fun u => (f u - f 0) / (u - 0)) half_punct ⟨v, hv, hv0⟩
    (hT.1.comp (f := fun u : ℂ => ((0 : ℂ), u)) (by fun_prop) fun u hu => ⟨c0, hu.1, hu.2.symm⟩)
    (hT'.1.comp (f := fun u : ℂ => ((0 : ℂ), u)) (by fun_prop) fun u hu => ⟨c0, hu.1, hu.2.symm⟩)
    (fun u hu => (hT.2 _ c0 _ hu.1 hu.2.symm).1) fun u hu => (hT'.2 _ c0 _ hu.1 hu.2.symm).1
  have e2 := hn (w - z) ⟨mem_cl.2 (by simpa using hzw), sub_ne_zero.2 hne.symm⟩
  have n0 : n = 0 := turn_inj (by rw [k0] at e1; push_cast at e1 ⊢; linarith)
  have := hn v ⟨hv, hv0⟩
  simp only [n0] at this
  rw [this]; simp

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}
variable {l l' Fh : ℝ → ℂ} {φ τ : ℝ → ℝ} {c s₀ h₀ T₁ Y h b b' : ℝ} {T T' : ℂ → ℂ → ℝ} {α : ℂ → ℝ}

theorem turn_eq (B : Bank l (rail I A second .right) Fh φ c s₀ h₀ T₁ I.modulus Y h) (L : Flank .right (localCoord D.chart) Fh b b' T' τ)
    (P : Plane I D (localCoord D.chart) l l') (b0 : 0 ≤ b) (b1 : b' ≤ T₁) (oH : (l s₀).im < h₀) (oY : Y ≤ h)
    (hT' : PairLift (closure H) (localCoord D.chart) T') (hfit : Fits I A second D T α) (hw : N79_1Rul.Walls I A second D α)
    {v : ℂ} (hv : v ∈ closure H) (hv0 : v ≠ 0) : T 0 v = T' 0 v := by
  obtain ⟨hT, hα, hrail⟩ := hfit
  have hM : 0 < I.modulus := (P.strip Complex.I (show 0 < Complex.I.im by simp)).1.trans (P.strip Complex.I (show 0 < Complex.I.im by simp)).2
  obtain ⟨-, -, -, -, -, E, hE⟩ := hw
  set f := localCoord D.chart with hf
  have val : ∀ x : ℝ, D.chart (realPt x) = pt (f (x : ℂ)) := fun x => P.val _ (real_cl x)
  have iH := P.inj.mono (subset_closure (s := H))
  have hTH : PairLift H f T' := ⟨hT'.1.mono fun x hx => ⟨subset_closure hx.1, subset_closure hx.2.1, hx.2.2⟩,
    fun z hz w hw => hT'.2 z (subset_closure hz) w (subset_closure hw)⟩
  have hTH2 : PairLift H f T := ⟨hT.1.mono fun x hx => ⟨subset_closure hx.1, subset_closure hx.2.1, hx.2.2⟩,
    fun z hz w hw => hT.2 z (subset_closure hz) w (subset_closure hw)⟩
  obtain ⟨β, hβ, hβT⟩ := diag_lift P.diff iH hTH
  obtain ⟨γ, hγ, hγT⟩ := diag_lift P.diff iH hTH2
  have pair_ne : ∀ z : ℂ, (𝓝[{w : ℂ × ℂ | w.1 ≠ w.2}] (z,z)).NeBot := fun z => by
    have h1 : Tendsto (fun r : ℝ => (z, z + r * Complex.I)) (𝓝[>] 0) (𝓝[{w : ℂ × ℂ | w.1 ≠ w.2}] (z,z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => (z, z + r * Complex.I) := by fun_prop
        have h2 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr e
        have hr : 0 < r := hr
        have := congrArg Complex.im e
        simp at this; exact hr.ne' this
    exact h1.neBot
  have hαγ : ∀ z ∈ H, α z = γ z := fun z hz => by
    have := pair_ne z
    exact tendsto_nhds_unique (hα z hz) (hγT z hz)
  -- the case of the held line
  have railCase : ∀ x ∈ Side.right.ray, RailAt I A second D .right x → T 0 v = T' 0 v := by
    intro x hx hR
    have h1 : ∀ᶠ y in 𝓝[>] x, D.chart (realPt y) ∉ I.oneEdge ∧ ∃ s ∈ Ioo (0:ℝ) 1, D.chart (realPt y) = pt (rail I A second .right s) :=
      nhdsWithin_le_nhds hR
    obtain ⟨y, ⟨-, t, ht, e2⟩, hy⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨-, s, hs, e1⟩ := hR.self_of_nhds
    have hy : x < y := hy
    have hx' : 0 < x := by have h : 0 < Side.right.sign * x := hx; simpa [Side.sign] using h
    have hyr : y ∈ Side.right.ray := show 0 < Side.right.sign * y by simp only [Side.sign]; linarith
    have hxy : |x| < |y| := by rw [abs_of_pos hx', abs_of_pos (hx'.trans hy)]; exact hy
    have r1 := (hrail .right x hx y hyr hxy s hs t ht e1 e2).2
    have r2 := (rail_fits B L b0 hx hyr hxy hs.2 ht.2 (pt_emb.injective ((val x).symm.trans e1)) (pt_emb.injective ((val y).symm.trans e2))).2
    exact turn_from hT hT' (z := x) (w := y) (by simp) (by simp) (fun h => hy.ne (Complex.ofReal_injective h)) (by linarith) hv hv0
  -- the case of the two edges
  have limCase : ∀ (x : ℝ) (θ : ℝ), Tendsto α (𝓝[H] (x : ℂ)) (𝓝 θ) → Tendsto β (𝓝[H] (x : ℂ)) (𝓝 θ) → T 0 v = T' 0 v := by
    intro x θ h1 h2
    have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    have hIH : Complex.I ∈ H := show 0 < Complex.I.im by simp
    obtain ⟨k, hk⟩ := N29_13Fin.lift_const hHc ⟨Complex.I, hIH⟩ hγ.1 hβ.1 hγ.2 hβ.2
    have : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl x)
    have h3 : Tendsto α (𝓝[H] (x : ℂ)) (𝓝 (θ + fullTurn * k)) :=
      (h2.add_const _).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; rw [hαγ z hz, hk z hz])
    have hk0 : k = 0 := turn_inj (by have := tendsto_nhds_unique h1 h3; push_cast; linarith)
    have h4 : Tendsto (fun r : ℝ => (Complex.I, Complex.I + r * Complex.I)) (𝓝[>] 0) (𝓝[{w : ℂ × ℂ | w.1 ≠ w.2}] (Complex.I, Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => (Complex.I, Complex.I + r * Complex.I) := by fun_prop
        have h2 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr e
        have hr : 0 < r := hr
        have := congrArg Complex.im e
        simp at this; exact hr.ne' this
    have h5 := ((hγT _ hIH).sub (hβT _ hIH)).comp h4
    rw [hk _ hIH, hk0] at h5
    simp only [Int.cast_zero, mul_zero, add_zero, sub_self] at h5
    have hpi : 0 < fullTurn := by unfold fullTurn; positivity
    obtain ⟨r, h6, hr⟩ := ((h5.eventually (Metric.ball_mem_nhds 0 hpi)).and self_mem_nhdsWithin).exists
    have hr : 0 < r := hr
    simp only [Function.comp, Function.uncurry, dist_zero_right, Real.norm_eq_abs] at h6
    have hne : Complex.I ≠ Complex.I + r * Complex.I := fun e => by
      have := congrArg Complex.im e
      simp at this; exact hr.ne' this
    have c1 : Complex.I + r * Complex.I ∈ closure H := mem_cl.2 (by simp; linarith)
    obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff (hT.2 _ (subset_closure hIH) _ c1 hne).1 (hT'.2 _ (subset_closure hIH) _ c1 hne).1
    have j0 : j = 0 := by
      rw [hj, abs_mul, abs_of_pos hpi] at h6
      have h7 : |(j : ℝ)| < 1 := by by_contra h; nlinarith [not_lt.1 h]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
    refine turn_from hT hT' (z := Complex.I) (w := Complex.I + r * Complex.I) (by simp) (by simp; linarith) hne ?_ hv hv0
    rw [j0] at hj; simp at hj; linarith
  -- a place on the right wall
  have fin : ∀ t, {x ∈ Side.right.ray | τ |x| = t}.Finite := fun t => Set.Subsingleton.finite fun x hx y hy => by
    have h1 : |x| = |y| := L.run.mono.injOn (abs_nonneg x) (abs_nonneg y) (hx.2.trans hy.2.symm)
    rw [← (ray_abs hx.1).1, h1, (ray_abs hy.1).1]
  obtain ⟨x, hx, hxn⟩ := (Set.Ioi_infinite (0:ℝ)).exists_notMem_finite (E.finite_toSet.union ((fin 1).union (fin (2 - s₀))))
  have hx' : 0 < x := hx
  have hxr : x ∈ Side.right.ray := show 0 < Side.right.sign * x by simp only [Side.sign]; linarith
  simp only [mem_union, not_or, Finset.mem_coe] at hxn
  obtain ⟨n0, n1, n2⟩ := hxn
  have n1 : τ |x| ≠ 1 := fun h => n1 ⟨hxr, h⟩
  have n2 : τ |x| ≠ 2 - s₀ := fun h => n2 ⟨hxr, h⟩
  by_cases hin : 1 < τ |x| ∧ τ |x| < 2 - s₀
  · refine railCase x hxr ?_
    filter_upwards [rail_at B L hxr hin.1 hin.2] with y hy
    obtain ⟨s, hs, h3⟩ := hy.2
    refine ⟨fun h => ?_, s, hs, (val y).trans (congrArg pt h3)⟩
    rw [val y] at h
    obtain ⟨w, hw, h4⟩ := h
    have hw : w.re = I.modulus := hw
    rw [pt_emb.injective h4] at hw; exact hy.1.ne hw
  rcases hE .right x hxr n0 with h1 | ⟨y, -, h1, h2, -⟩ | ⟨y, h1, h2, -⟩
  · exact railCase x hxr h1.1
  · have r0 : (f (x:ℂ)).re = 0 := by rw [pt_emb.injective ((val x).symm.trans h1.1)]; simp
    rcases lt_or_gt_of_ne n1 with h3 | h3
    · exact limCase x _ h2 (base_at B L P.diff P.cont iH hT' hβT P.strip b0 oH hxr h3).2.2
    · have h4 : 2 - s₀ < τ |x| := lt_of_le_of_ne (not_lt.1 fun h => hin ⟨h3, h⟩) n2.symm
      have := (edge_at B L P.diff P.cont iH hT' hβT P.strip b1 oY hxr h4).1
      exact absurd (r0.symm.trans this) hM.ne
  · have r0 : (f (x:ℂ)).re = I.modulus := by rw [pt_emb.injective ((val x).symm.trans h1.1)]; simp
    rcases lt_or_gt_of_ne n1 with h3 | h3
    · have := (base_at B L P.diff P.cont iH hT' hβT P.strip b0 oH hxr h3).1
      rw [this] at r0; simp at r0; exact absurd r0 hM.ne
    · have h4 : 2 - s₀ < τ |x| := lt_of_le_of_ne (not_lt.1 fun h => hin ⟨h3, h⟩) n2.symm
      exact limCase x _ h2 (edge_at B L P.diff P.cont iH hT' hβT P.strip b1 oY hxr h4).2.2

end IGBlueprint.Lib.N79_1RulDtn

#print axioms IGBlueprint.Lib.N79_1RulDtn.turn_eq
