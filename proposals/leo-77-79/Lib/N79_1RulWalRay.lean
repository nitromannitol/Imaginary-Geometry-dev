import IGBlueprint.Lib.N79_1RulWalSec
import IGBlueprint.Lib.N79_1RulHldLst

/-!
# `WallStep` (step 1b of 79.1): the two boundary rays of a chart run along two lines

`Wall f F K a a' b b'`: `f` is a chart of the half-plane, `f 0 = F a = K b`, `f ∞ = F a' = K b'`, the real line goes into the two lines, and
`F`, `K` have no other common point there. The half-plane lies above `F`. `Wall.split`: the right ray runs along `F` from `a` to `a'`, the left ray
along `K` from `b` to `b'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet continuousOn_time)
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)

/-- The path `u` on `[0,∞)` runs along the line `G` from time `a` to time `a'`. -/
structure Runs (u : ℝ → ℂ) (G : ℝ → ℂ) (a a' : ℝ) (τ : ℝ → ℝ) : Prop where
  eq : ∀ x, 0 ≤ x → G (τ x) = u x
  zero : τ 0 = a
  cont : ContinuousOn τ (Ici 0)
  mono : StrictMonoOn τ (Ici 0)
  top : Tendsto τ atTop (𝓝 a')

namespace Runs
variable {u G : ℝ → ℂ} {a a' : ℝ} {τ : ℝ → ℝ} (h : Runs u G a a' τ)
include h

theorem lt {x : ℝ} (hx : 0 ≤ x) : τ x < a' := by
  have h1 : τ (x + 1) ≤ a' := by
    refine ge_of_tendsto h.top ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact h.mono.monotoneOn (show (0:ℝ) ≤ x + 1 by linarith) (show (0:ℝ) ≤ y by linarith) hy
  exact (h.mono hx (show (0:ℝ) ≤ x + 1 by linarith) (by linarith)).trans_le h1

theorem gt {x : ℝ} (hx : 0 < x) : a < τ x := by
  rw [← h.zero]; exact h.mono self_mem_Ici hx.le hx

theorem surj {t : ℝ} (ht : t ∈ Ioo a a') : ∃ x, 0 < x ∧ τ x = t := by
  obtain ⟨y, h1, h2⟩ := ((h.top.eventually (lt_mem_nhds ht.2)).and (eventually_ge_atTop 0)).exists
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc h2 (h.cont.mono Icc_subset_Ici_self) ⟨by rw [h.zero]; exact ht.1.le, h1.le⟩
  refine ⟨x, lt_of_le_of_ne hx.1 fun e0 => ?_, e⟩
  rw [← e0, h.zero] at e; exact ht.1.ne e

end Runs

theorem exists_runs {u G : ℝ → ℂ} {a a' : ℝ} (hG : ProperLine G) (hu : ContinuousOn u (Ici 0)) (hi : InjOn u (Ici 0))
    (hr : ∀ x, 0 ≤ x → u x ∈ range G) (h0 : u 0 = G a) (h1 : Tendsto u atTop (𝓝 (G a'))) (haa : a < a') :
    ∃ τ, Runs u G a a' τ := by
  set τ : ℝ → ℝ := fun x => Function.invFun G (u x) with hτ
  have inv : ∀ t, Function.invFun G (G t) = t := Function.leftInverse_invFun hG.inj
  have heq : ∀ x, 0 ≤ x → G (τ x) = u x := fun x hx => Function.invFun_eq (hr x hx)
  have hc : ContinuousOn τ (Ici 0) := (continuousOn_time hG).comp hu fun x hx => hr x hx
  have hz : τ 0 = a := by show Function.invFun G (u 0) = a; rw [h0, inv]
  have ht : Tendsto τ atTop (𝓝 a') := by
    have h2 := (continuousOn_time hG) (G a') ⟨a', rfl⟩
    unfold ContinuousWithinAt at h2
    rw [inv] at h2
    exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨h1, (eventually_ge_atTop 0).mono fun x hx => hr x hx⟩)
  have hinj : InjOn τ (Ici 0) := fun x hx y hy e => hi hx hy (by rw [← heq x hx, ← heq y hy, e])
  refine ⟨τ, heq, hz, hc, fun x hx y hy hxy => ?_, ht⟩
  obtain ⟨z, h2, h3⟩ := ((ht.eventually (lt_mem_nhds haa)).and (eventually_ge_atTop y)).exists
  have hz0 : 0 ≤ z := le_trans (show 0 ≤ y from hy) h3
  exact (hc.mono Icc_subset_Ici_self).strictMonoOn_of_injOn_Icc hz0 (by rw [hz]; exact h2.le) (hinj.mono Icc_subset_Ici_self)
    ⟨hx, hxy.le.trans h3⟩ ⟨hy, h3⟩ hxy

/-- The data of a chart between two lines. -/
structure Wall (f : ℂ → ℂ) (F K : ℝ → ℂ) (a a' b b' : ℝ) : Prop where
  cont : ContinuousOn f (closure H)
  inj : InjOn f (closure H)
  lim : Tendsto f (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 (F a'))
  pF : ProperLine F
  pK : ProperLine K
  zF : f 0 = F a
  zK : f 0 = K b
  top : F a' = K b'
  haa : a < a'
  hbb : b < b'
  cover : ∀ x : ℝ, f x ∈ range F ∪ range K
  two : ∀ x : ℝ, f x ∈ range F → f x ∈ range K → x = 0
  up : ∀ z ∈ H, f z ∈ upSet F

theorem mem_cl {z : ℂ} : z ∈ closure H ↔ 0 ≤ z.im := by
  have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  rw [this]; rfl

theorem real_cl (x : ℝ) : (x : ℂ) ∈ closure H := mem_cl.2 (by simp)

/-- The ray on one side: `e = 1` or `e = -1`. -/
theorem ray_lim {f : ℂ → ℂ} {q : ℂ} (h : Tendsto f (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 q)) {e : ℝ} (he : |e| = 1) :
    Tendsto (fun x : ℝ => f ((e * x : ℝ) : ℂ)) atTop (𝓝 q) := by
  refine h.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun x => real_cl _)⟩)
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
  simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul, he, one_mul]
  exact tendsto_abs_atTop_atTop

namespace Wall
variable {f : ℂ → ℂ} {F K : ℝ → ℂ} {a a' b b' : ℝ} (h : Wall f F K a a' b b')
include h

theorem ray_cont (e : ℝ) : Continuous fun x : ℝ => f ((e * x : ℝ) : ℂ) :=
  h.cont.comp_continuous (by fun_prop) fun x => real_cl _

theorem ray_inj {e : ℝ} (he : |e| = 1) : Function.Injective fun x : ℝ => f ((e * x : ℝ) : ℂ) := fun x y hxy => by
  have h1 := h.inj (real_cl _) (real_cl _) hxy
  have h2 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_left_cancel₀ h2 (by exact_mod_cast h1)

/-- Each ray runs along one of the lines. -/
theorem one {e : ℝ} (he : |e| = 1) : (∃ τ, Runs (fun x : ℝ => f ((e * x : ℝ) : ℂ)) F a a' τ) ∨
    ∃ τ, Runs (fun x : ℝ => f ((e * x : ℝ) : ℂ)) K b b' τ := by
  have hc := h.ray_cont e
  have hi := h.ray_inj he
  have h0 : e ≠ 0 := by rintro rfl; simp at he
  have hA : IsClosed ((fun x : ℝ => f ((e * x : ℝ) : ℂ)) ⁻¹' range F) := (N79_1RulHld.closed_range h.pF).preimage hc
  have hB : IsClosed ((fun x : ℝ => f ((e * x : ℝ) : ℂ)) ⁻¹' range K) := (N79_1RulHld.closed_range h.pK).preimage hc
  have hsplit := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Ioi (a := (0:ℝ))) _ _ hA hB (fun x _ => h.cover _) (by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx, h1, h2⟩
    have h3 := h.two _ h1 h2
    exact (mul_ne_zero h0 (show 0 < x from hx).ne') h3)
  have z0 : f ((e * 0 : ℝ) : ℂ) = f 0 := by simp
  rcases hsplit with h1 | h1
  · left
    refine exists_runs h.pF hc.continuousOn hi.injOn (fun x hx => ?_) (z0.trans h.zF) (ray_lim h.lim he) h.haa
    rcases hx.eq_or_lt with rfl | hx
    · exact ⟨a, (z0.trans h.zF).symm⟩
    · exact h1 hx
  · right
    refine exists_runs h.pK hc.continuousOn hi.injOn (fun x hx => ?_) (z0.trans h.zK) (h.top ▸ ray_lim h.lim he) h.hbb
    rcases hx.eq_or_lt with rfl | hx
    · exact ⟨b, (z0.trans h.zK).symm⟩
    · exact h1 hx

omit h in
/-- Both rays cannot run along one line. -/
theorem not_both {f : ℂ → ℂ} (hi : InjOn f (closure H)) {G : ℝ → ℂ} {a a' : ℝ} {τ σ : ℝ → ℝ}
    (h1 : Runs (fun x : ℝ => f ((1 * x : ℝ) : ℂ)) G a a' τ) (h2 : Runs (fun x : ℝ => f ((-1 * x : ℝ) : ℂ)) G a a' σ) : False := by
  obtain ⟨x, hx, e⟩ := h2.surj ⟨h1.gt one_pos, h1.lt zero_le_one⟩
  have h3 := (h1.eq 1 zero_le_one).symm.trans ((congrArg G e.symm).trans (h2.eq x hx.le))
  have h4 := hi (real_cl _) (real_cl _) h3
  have h5 : (1 * 1 : ℝ) = -1 * x := by exact_mod_cast h4
  linarith

/-- The left ray does not run along the line below. -/
theorem not_swap {τ : ℝ → ℝ} (h1 : Runs (fun x : ℝ => f ((-1 * x : ℝ) : ℂ)) F a a' τ) {T : ℂ → ℂ → ℝ} (hT : PairLift (closure H) f T) :
    False := by
  obtain ⟨Φ, hΦ⟩ := exists_global h.pF
  have hfin : ∀ {z w : ℂ}, z ∈ closure H → w ∈ closure H → z ≠ w → f z ≠ f w := fun hz hw hne e => hne (h.inj hz hw e)
  -- the chart after the straight chart
  let g : ℂ → ℂ := fun z => Φ.F (f z)
  let S : ℂ → ℂ → ℝ := fun z w => T z w + Φ.L (f z) (f w)
  have hS : PairLift (closure H) g S := by
    refine ⟨hT.1.add (hΦ.lift_cont (h.cont.comp continuousOn_fst fun x hx => hx.1) (h.cont.comp continuousOn_snd fun x hx => hx.2.1)
      fun x hx => hfin hx.1 hx.2.1 hx.2.2), fun z hz w hw hne => ?_⟩
    have h2 := hT.2 z hz w hw hne
    have h3 := hΦ.lift.2 (f z) (mem_univ _) (f w) (mem_univ _) (hfin hz hw hne)
    refine ⟨?_, by show T z w + _ = T w z + _; rw [h2.2, h3.2]⟩
    have h4 := N29_1.argOf_product h2.1 h3.1
    have h5 : f w - f z ≠ 0 := sub_ne_zero.2 (hfin hw hz hne.symm)
    convert h4 using 1
    show (Φ.F (f w) - Φ.F (f z)) / (w - z) = _
    field_simp
  have gup : ∀ z ∈ closure H, 0 ≤ (g z).im := by
    have h2 : ContinuousOn (fun z => (g z).im) (closure H) := Complex.continuous_im.comp_continuousOn (Φ.F.continuous.comp_continuousOn h.cont)
    intro z hz
    have : z ∈ closure H := hz
    exact (closure_minimal (s := H) (t := closure H ∩ (fun z => (g z).im) ⁻¹' Ici 0) (fun w hw => ⟨subset_closure hw, ((hΦ.up _).2 (h.up w hw)).le⟩)
      (h2.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) hz).2
  have grl : ∀ x ≤ (0:ℝ), (g x).im = 0 ∧ g x = Φ.F (F (τ (-x))) := fun x hx => by
    have h2 := h1.eq (-x) (by linarith)
    have h3 : ((-1 * -x : ℝ) : ℂ) = x := by push_cast; ring
    simp only [h3] at h2
    have h4 : g x = Φ.F (F (τ (-x))) := by show Φ.F (f x) = _; rw [h2]
    exact ⟨by rw [h4]; exact hΦ.real _, h4⟩
  have gmono : ∀ x y : ℝ, x < y → y ≤ 0 → (g y).re < (g x).re := fun x y hxy hy => by
    rw [(grl x (hxy.le.trans hy)).2, (grl y hy).2]
    exact hΦ.mono (h1.mono (show 0 ≤ -y by linarith) (show 0 ≤ -x by linarith) (by linarith))
  have gne : ∀ {z w : ℂ}, z ∈ closure H → w ∈ closure H → z ≠ w → g w - g z ≠ 0 := fun hz hw hne =>
    sub_ne_zero.2 fun e => hfin hw hz hne.symm (Φ.F.injective e)
  -- around the point -1
  set c : ℂ := ((-1 : ℝ) : ℂ) with hc
  have hcC : c ∈ closure H := real_cl _
  have cim : c.im = 0 := Complex.ofReal_im _
  have hslit : ∀ {z : ℂ}, 0 ≤ z.im → z ≠ 0 → z ∈ N29_13Fin.Cl .left := fun h1 h2 => ⟨by simpa [Side.sign] using h1, h2⟩
  let W : ℝ → ℂ := fun φ => c + (1/2 : ℝ) * Complex.exp (φ * Complex.I)
  have hWc : Continuous W := by fun_prop
  have hWim : ∀ φ ∈ Icc 0 π, 0 ≤ (W φ - c).im := fun φ hφ => by
    have : W φ - c = ((1/2 : ℝ) : ℂ) * Complex.exp (φ * Complex.I) := by simp [W]
    rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_mem_Icc hφ)
  have hWne : ∀ φ, W φ ≠ c := fun φ e => by
    have : ((1/2 : ℝ) : ℂ) * Complex.exp (φ * Complex.I) = 0 := by simp [W] at e
    exact (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) this
  have hWC : ∀ φ ∈ Icc 0 π, W φ ∈ closure H := fun φ hφ => mem_cl.2 (by have := hWim φ hφ; rwa [Complex.sub_im, cim, sub_zero] at this)
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := Icc 0 π) (f := fun φ => S c (W φ) + N29_13Fin.hf .left (W φ - c))
    (g := fun φ => N29_13Fin.hf .left (g (W φ) - g c)) (B := fun φ => g (W φ) - g c) isPreconnected_Icc ⟨0, le_rfl, Real.pi_pos.le⟩
    ((hS.1.comp (f := fun φ => (c, W φ)) (by fun_prop) fun φ hφ => ⟨hcC, hWC φ hφ, (hWne φ).symm⟩).add
      ((N29_13Fin.hf_cont .left).comp (by fun_prop) fun φ hφ => hslit (hWim φ hφ) (sub_ne_zero.2 (hWne φ))))
    ((N29_13Fin.hf_cont .left).comp (((Φ.F.continuous.comp_continuousOn h.cont).comp hWc.continuousOn hWC).sub continuousOn_const)
      fun φ hφ => hslit (by
        show 0 ≤ (g (W φ) - g c).im
        rw [Complex.sub_im, (grl (-1) (by norm_num)).1, sub_zero]; exact gup _ (hWC φ hφ)) (gne hcC (hWC φ hφ) (hWne φ).symm))
    (fun φ hφ => by
      have h2 := N29_1.argOf_product (hS.2 c hcC (W φ) (hWC φ hφ) (hWne φ).symm).1 (N29_13Fin.hf_arg .left (sub_ne_zero.2 (hWne φ)))
      rwa [div_mul_cancel₀ _ (sub_ne_zero.2 (hWne φ))] at h2)
    fun φ hφ => N29_13Fin.hf_arg .left (gne hcC (hWC φ hφ) (hWne φ).symm)
  have w0 : W 0 = ((-1/2 : ℝ) : ℂ) := by simp [W, hc]; norm_num
  have wπ : W π = ((-3/2 : ℝ) : ℂ) := by simp [W, hc, Complex.exp_pi_mul_I]; norm_num
  have e0 := hn 0 ⟨le_rfl, Real.pi_pos.le⟩
  have eπ := hn π ⟨Real.pi_pos.le, le_rfl⟩
  have sl : (-(Side.left).sign * π) = π := by simp [Side.sign]
  simp only [w0, wπ] at e0 eπ
  rw [N29_13Fin.hf_pos .left (by simp [hc]) (by simp [hc]; norm_num), N29_13Fin.hf_neg .left
    (by rw [Complex.sub_im, (grl _ (by norm_num)).1, (grl _ (by norm_num)).1, sub_zero])
    (by rw [Complex.sub_re, sub_neg]; exact gmono _ _ (by norm_num) (by norm_num)), sl] at e0
  rw [N29_13Fin.hf_neg .left (by simp [hc]) (by simp [hc]; norm_num), N29_13Fin.hf_pos .left
    (by rw [Complex.sub_im, (grl _ (by norm_num)).1, (grl _ (by norm_num)).1, sub_zero])
    (by rw [Complex.sub_re, sub_pos]; exact gmono _ _ (by norm_num) (by norm_num)), sl] at eπ
  -- the secants along the ray have one argument
  let V : Set (ℝ × ℝ) := {x | x.1 < x.2} ∩ {x | x.2 ≤ 0}
  have hV : Convex ℝ V := by
    refine Convex.inter ?_ ?_
    · intro x hx y hy s t hs ht hst
      have hx : x.1 < x.2 := hx
      have hy : y.1 < y.2 := hy
      show s * x.1 + t * y.1 < s * x.2 + t * y.2
      rcases hs.eq_or_lt with rfl | hs
      · have : t = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_lt_mul_of_pos_left hx hs, mul_le_mul_of_nonneg_left hy.le ht]
    · intro x hx y hy s t hs ht hst
      have hx : x.2 ≤ 0 := hx
      have hy : y.2 ≤ 0 := hy
      show s * x.2 + t * y.2 ≤ 0
      nlinarith
  obtain ⟨m, hm⟩ := N29_13Fin.lift_const (S := V) (f := fun x => S (x.1 : ℂ) (x.2 : ℂ)) (g := fun _ => π)
    (B := fun x => (g x.2 - g x.1) / ((x.2 : ℂ) - x.1)) hV.isPreconnected ⟨(-1, 0), by constructor <;> simp⟩
    (hS.1.comp (f := fun x : ℝ × ℝ => ((x.1 : ℂ), (x.2 : ℂ))) (by fun_prop) fun x hx => ⟨real_cl _, real_cl _, fun e => by
      have : x.1 = x.2 := Complex.ofReal_injective e
      exact (show x.1 < x.2 from hx.1).ne this⟩) continuousOn_const
    (fun x hx => (hS.2 _ (real_cl _) _ (real_cl _) fun e => by
      have : x.1 = x.2 := by exact_mod_cast e
      exact (show x.1 < x.2 from hx.1).ne this).1)
    fun x hx => by
      have hx1 : x.1 < x.2 := hx.1
      have hx2 : x.2 ≤ 0 := hx.2
      have h2 := gmono _ _ hx1 hx2
      have h3 : (g x.2 - g x.1) / ((x.2 : ℂ) - x.1) = (((g x.2).re - (g x.1).re) / (x.2 - x.1) : ℝ) := by
        have : g x.2 - g x.1 = (((g x.2).re - (g x.1).re : ℝ) : ℂ) := Complex.ext (by simp)
          (by rw [Complex.sub_im, (grl _ hx2).1, (grl _ (hx1.le.trans hx2)).1]; simp)
        rw [this]; push_cast; ring
      have h4 : ((g x.2).re - (g x.1).re) / (x.2 - x.1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      rw [h3]
      have := N27_3Fin.argOf_arg (z := (((g x.2).re - (g x.1).re) / (x.2 - x.1) : ℝ)) (by exact_mod_cast h4.ne)
      rwa [Complex.arg_ofReal_of_neg h4] at this
  have m1 := hm (-1, -1/2) ⟨show (-1:ℝ) < -1/2 by norm_num, show (-1/2:ℝ) ≤ 0 by norm_num⟩
  have m2 := hm (-3/2, -1) ⟨show (-3/2:ℝ) < -1 by norm_num, show (-1:ℝ) ≤ 0 by norm_num⟩
  have sy := (hS.2 c hcC ((-3/2 : ℝ) : ℂ) (real_cl _) (by rw [← wπ]; exact (hWne π).symm)).2
  simp only at m1 m2
  rw [← sy] at m2
  have := Real.pi_pos
  linarith

/-- **The right ray runs along the line below, the left ray along the line above.** -/
theorem split {T : ℂ → ℂ → ℝ} (hT : PairLift (closure H) f T) : ∃ τ σ : ℝ → ℝ,
    Runs (fun x : ℝ => f ((1 * x : ℝ) : ℂ)) F a a' τ ∧ Runs (fun x : ℝ => f ((-1 * x : ℝ) : ℂ)) K b b' σ := by
  rcases h.one (e := 1) (by simp) with ⟨τ, h1⟩ | ⟨τ, h1⟩ <;> rcases h.one (e := -1) (by simp) with ⟨σ, h2⟩ | ⟨σ, h2⟩
  · exact (not_both h.inj h1 h2).elim
  · exact ⟨τ, σ, h1, h2⟩
  · exact (h.not_swap h2 hT).elim
  · exact (not_both h.inj h1 h2).elim

end Wall

end IGBlueprint.Lib.N79_1RulWal
