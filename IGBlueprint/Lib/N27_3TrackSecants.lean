import IGBlueprint.Geometry
import IGBlueprint.Traversals
import IGBlueprint.Lib.N5_3LiftBase

/-!
A continuous argument of the forward secants of a simple path which starts on the real line and
otherwise stays in the upper half plane, principal from the start.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

theorem exists_track_secants {p : ℝ → ℂ} {u r : ℝ} (hur : u < r)
    (hc : ContinuousOn p (Icc u r)) (hinj : InjOn p (Icc u r)) (h0 : (p u).im = 0)
    (him : ∀ t ∈ Ioc u r, 0 < (p t).im) :
    ∃ L : ℝ → ℝ → ℝ, liftedSecants (Icc u r) p L ∧
      ∀ i ∈ Ioc u r, L u i = (p i - p u).arg := by
  have hru : 0 < r - u := sub_pos.2 hur
  set e : ℝ → ℝ := fun t => u + t * (r - u) with he
  have heI : MapsTo e (Icc 0 1) (Icc u r) := by
    intro t ht
    have h1 : 0 ≤ t * (r - u) := mul_nonneg ht.1 hru.le
    have h2 : t * (r - u) ≤ 1 * (r - u) := mul_le_mul_of_nonneg_right ht.2 hru.le
    constructor <;> simp only [he] <;> linarith
  have he0 : e 0 = u := by simp [he]
  have he1 : e 1 = r := by simp [he]
  have hc' : ContinuousOn e (Icc 0 1) := by
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hei : InjOn e (Icc 0 1) := by
    intro a _ b _ hab
    exact mul_right_cancel₀ hru.ne' (add_left_cancel hab)
  have hw : p r - p u ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    exact hur.ne' (hinj (right_mem_Icc.2 hur.le) (left_mem_Icc.2 hur.le) h)
  set w : ℂ := p r - p u with hwdef
  set γ : ℝ → ℂ := fun t => (2 * p (e t) - p u - p r) / w with hγ
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (((continuousOn_const.mul (hc.comp hc' heI)).sub continuousOn_const).sub
      continuousOn_const).div_const w
  have hγd : ∀ a b : ℝ, γ b - γ a = 2 * (p (e b) - p (e a)) / w := by
    intro a b
    simp only [hγ]
    ring
  have hγi : InjOn γ (Icc 0 1) := by
    intro a ha b hb hab
    refine hei ha hb (hinj (heI ha) (heI hb) ?_)
    have h := hγd a b
    rw [hab, sub_self, eq_comm, div_eq_zero_iff, mul_eq_zero] at h
    rcases h with (h | h) | h
    · exact absurd h two_ne_zero
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hw
  have hγ0 : γ 0 = -1 := by
    simp only [hγ, he0]
    rw [div_eq_iff hw, hwdef]
    ring
  have hγ1 : γ 1 = 1 := by
    simp only [hγ, he1]
    rw [div_eq_iff hw, hwdef]
    ring
  obtain ⟨a, hac, -, haA⟩ := N5_3LiftBase.exists_secant_lift hγc hγi hγ0 hγ1
  set q : ℝ → ℝ := fun t => (t - u) / (r - u) with hq
  have hqc : Continuous q := (continuous_id.sub continuous_const).div_const _
  have heq : ∀ t, e (q t) = t := by
    intro t
    simp only [he, hq]
    rw [div_mul_cancel₀ _ hru.ne']
    ring
  have hqtri : ∀ x ∈ secantDomain (Icc u r), (q x.1, q x.2) ∈ N5_3LiftBase.orderedTriangle := by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨div_nonneg (sub_nonneg.2 h1.1) hru.le, ?_, ?_⟩
    · exact div_lt_div_of_pos_right (sub_lt_sub_right h3 u) hru
    · exact (div_le_one hru).2 (sub_le_sub_right h2.2 u)
  set b : ℝ → ℝ → ℝ := fun i j => a (q i, q j) + w.arg with hb
  have hbc : ContinuousOn (Function.uncurry b) (secantDomain (Icc u r)) := by
    refine (hac.comp ?_ fun x hx => hqtri x hx).add continuousOn_const
    exact ((hqc.comp continuous_fst).prodMk (hqc.comp continuous_snd)).continuousOn
  have hbA : ∀ x ∈ secantDomain (Icc u r),
      p x.2 - p x.1 = ((‖p x.2 - p x.1‖ : ℝ) : ℂ) * cis (b x.1 x.2) := by
    intro x hx
    have h := (haA _ (hqtri x hx)).2
    have hs : N5_3LiftBase.secant γ (q x.1, q x.2) = 2 * (p x.2 - p x.1) / w := by
      unfold N5_3LiftBase.secant
      rw [hγd, heq, heq]
    rw [hs] at h
    have hpn : p x.2 - p x.1 = (w / 2) * (2 * (p x.2 - p x.1) / w) := by
      field_simp
    have hwp : w = ((‖w‖ : ℝ) : ℂ) * cis w.arg := (norm_mul_exp_arg_mul_I w).symm
    have hcis : cis (b x.1 x.2) = cis (a (q x.1, q x.2)) * cis w.arg := by
      simp only [cis, hb]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hn : ‖p x.2 - p x.1‖ = ‖w‖ / 2 * ‖2 * (p x.2 - p x.1) / w‖ := by
      conv_lhs => rw [hpn]
      rw [norm_mul, norm_div w 2, show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [hn, hcis]
    conv_lhs => rw [hpn, h]
    conv_lhs => arg 1; arg 1; rw [hwp]
    push_cast
    ring
  have hne : ∀ x ∈ secantDomain (Icc u r), p x.2 - p x.1 ≠ 0 := by
    rintro x ⟨h1, h2, h3⟩
    exact sub_ne_zero.2 fun h => h3.ne' (hinj h2 h1 h)
  have hui : ∀ i ∈ Ioc u r, (u, i) ∈ secantDomain (Icc u r) := fun i hi =>
    ⟨left_mem_Icc.2 hur.le, ⟨hi.1.le, hi.2⟩, hi.1⟩
  have him' : ∀ i ∈ Ioc u r, 0 < (p i - p u).im := by
    intro i hi
    rw [sub_im, h0, sub_zero]
    exact him i hi
  set g : ℝ → ℝ := fun i => (b u i - (p i - p u).arg) / (2 * π) with hg
  have hgc : ContinuousOn g (Ioc u r) := by
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
    · exact hbc.comp (continuousOn_const.prodMk continuousOn_id) fun i hi => hui i hi
    · intro i hi
      have harg : ContinuousAt Complex.arg (p i - p u) :=
        continuousAt_arg (Or.inr (him' i hi).ne')
      exact ContinuousAt.comp_continuousWithinAt (f := fun y => p y - p u) (g := Complex.arg) harg
        (((hc i ⟨hi.1.le, hi.2⟩).mono Ioc_subset_Icc_self).sub continuousWithinAt_const)
  have hgint : ∀ i ∈ Ioc u r, ∃ k : ℤ, g i = k := by
    intro i hi
    have h1 := hbA _ (hui i hi)
    have h2 := (norm_mul_exp_arg_mul_I (p i - p u)).symm
    have h3 : cis (b u i) = cis (p i - p u).arg := by
      have hn : ((‖p i - p u‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.2 (hne _ (hui i hi))).ne'
      exact mul_left_cancel₀ hn (h1.symm.trans h2)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨k, ?_⟩
    have h4 : b u i = (p i - p u).arg + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    simp only [hg]
    rw [h4, add_sub_cancel_left, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have hr : r ∈ Ioc u r := ⟨hur, le_rfl⟩
  obtain ⟨k, hk⟩ := hgint r hr
  have hgk : ∀ i ∈ Ioc u r, g i = k := by
    intro i hi
    obtain ⟨m, hm⟩ := hgint i hi
    by_contra hcon
    have hmk : m ≠ k := fun h => hcon (by rw [hm, h])
    have hmid : ∃ c : ℝ, c ∈ uIcc (g i) (g r) ∧ ∀ n : ℤ, c ≠ n := by
      refine ⟨min (m : ℝ) k + 1 / 2, ?_, ?_⟩
      · rw [hm, hk, mem_uIcc]
        rcases lt_or_gt_of_ne hmk with h | h
        · have h' : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
          left
          rw [min_eq_left (by linarith)]
          constructor <;> linarith
        · have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
          right
          rw [min_eq_right (by linarith)]
          constructor <;> linarith
      · intro n hn
        rw [← Int.cast_min] at hn
        have h2 : (2 * min m k + 1 : ℤ) = 2 * n := by
          have : (2 : ℝ) * (min m k : ℤ) + 1 = 2 * (n : ℝ) := by linarith
          exact_mod_cast this
        omega
    obtain ⟨c, hc1, hc2⟩ := hmid
    obtain ⟨j, hj, hjc⟩ := (isPreconnected_Ioc.image g hgc).ordConnected.uIcc_subset
      (mem_image_of_mem g hi) (mem_image_of_mem g hr) hc1
    obtain ⟨n, hn⟩ := hgint j hj
    exact hc2 n (hjc.symm.trans hn)
  refine ⟨fun i j => b i j - k * (2 * π), ⟨hbc.sub continuousOn_const, fun x hx => ?_⟩,
    fun i hi => ?_⟩
  · refine ⟨hne x hx, ?_⟩
    have h : cis (b x.1 x.2 - k * (2 * π)) = cis (b x.1 x.2) := by
      simp only [cis]
      push_cast
      rw [sub_mul, Complex.exp_sub, mul_assoc,
        Complex.exp_int_mul_two_pi_mul_I, div_one]
    rw [h]
    exact hbA x hx
  · have h := hgk i hi
    simp only [hg] at h
    rw [div_eq_iff Real.two_pi_pos.ne'] at h
    show b u i - k * (2 * π) = _
    linarith

end IGBlueprint.Lib.N27_3
