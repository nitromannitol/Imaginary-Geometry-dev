import IGBlueprint.Lib.N79_1RulRaiCht
import IGBlueprint.Lib.N79_1RulRaiFit
import IGBlueprint.Lib.ExtZhanChart

/-!
# Node 78.1, `pair_agree_boundary`: two charts of one side

`turn_change`: `f = F ∘ ψ` on a half disc, `ψ` real and increasing on the real segment. If the arguments `T`, `S` of the divided differences of `f` and `F` agree
on the real segment, their diagonals `a` and `b ∘ ψ` have difference 0 in the limit at the segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N27_6Fin (mem_clHalf clHalf_sub)

theorem argOf_int {x y : ℝ} {w : ℂ} (h : ArgOf x w) (h' : ArgOf y w) : ∃ n : ℤ, x = y + n * (2 * π) := by
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h.1)
  have e : cis x = cis y := mul_left_cancel₀ hn (h.2.symm.trans h'.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

theorem argOf_arg {w : ℂ} (h : w ≠ 0) : ArgOf w.arg w := ⟨h, (Complex.norm_mul_exp_arg_mul_I w).symm⟩

theorem argOf_div {x y : ℝ} {w z : ℂ} (h : ArgOf x w) (h' : ArgOf y z) : ArgOf (x - y) (w / z) := by
  refine ⟨div_ne_zero h.1 h'.1, ?_⟩
  have h1 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h'.1)
  have h2 : cis y ≠ 0 := Complex.exp_ne_zero _
  have h3 : cis (x - y) = cis x / cis y := by
    unfold cis; rw [← Complex.exp_sub]; congr 1; push_cast; ring
  conv_lhs => rw [h.2, h'.2]
  rw [h3, norm_div, Complex.ofReal_div]; field_simp

/-- A continuous function with values in `2πℤ` on a preconnected set is constant. -/
theorem int_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {g : X → ℝ} (hg : ContinuousOn g S)
    (hi : ∀ x ∈ S, ∃ n : ℤ, g x = n * (2 * π)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : g x = g y := by
  have h0 : (0 : ℝ) < 2 * π := by positivity
  have key : ∀ {x y : X}, x ∈ S → y ∈ S → ¬ g x < g y := fun {x y} hx hy h => by
    obtain ⟨n, hn⟩ := hi x hx
    obtain ⟨m, hm⟩ := hi y hy
    have h1 : (n : ℝ) < m := by rw [hn, hm] at h; exact lt_of_mul_lt_mul_right h h0.le
    have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n < m by exact_mod_cast h1)
    obtain ⟨u, hu, e⟩ := hS.intermediate_value hx hy hg (show (n + 1 / 2 : ℝ) * (2 * π) ∈ Icc (g x) (g y) by
      rw [hn, hm]; constructor <;> gcongr <;> linarith)
    obtain ⟨k, hk⟩ := hi u hu
    have h3 : (n : ℝ) + 1 / 2 = k := mul_right_cancel₀ h0.ne' (e.symm.trans hk)
    have h4 : (2 * n + 1 : ℤ) = 2 * k := by
      have : (2 * n + 1 : ℝ) = 2 * k := by linarith
      exact_mod_cast this
    omega
  exact le_antisymm (not_lt.1 (key hy hx)) (not_lt.1 (key hx hy))

/-- **Two charts of one side.** -/
theorem turn_change {r : ℝ} (hr : 0 < r) {f F ψ : ℂ → ℂ} (hψc : ContinuousOn ψ (closure (halfDisk r))) (hψd : DifferentiableOn ℂ ψ (halfDisk r))
    (hψi : InjOn ψ (halfDisk r)) (hψm : MapsTo ψ (halfDisk r) H) {σ : ℝ → ℝ} (hσ : ∀ x ∈ Icc (-r) r, ψ (x : ℝ) = (σ x : ℂ))
    (hσm : StrictMonoOn σ (Icc (-r) r)) (hf : ∀ z ∈ closure (halfDisk r), f z = F (ψ z)) {T S : ℂ → ℂ → ℝ} (hT : PairLift (closure (halfDisk r)) f T)
    (hS : PairLift (closure H) F S) {a b : ℂ → ℝ} (ha : ∀ z ∈ halfDisk r, Tendsto (T z) (𝓝[≠] z) (𝓝 (a z)))
    (hb : ∀ z ∈ H, Tendsto (S z) (𝓝[≠] z) (𝓝 (b z)))
    (h : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, x < y → T (x : ℝ) (y : ℝ) = S (σ x : ℂ) (σ y : ℂ)) :
    Tendsto (fun z => a z - b (ψ z)) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  have hHc : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have rl : ∀ y : ℝ, (y : ℂ) ∈ closure H := fun y => by rw [hHc]; simp
  have hψcl : ∀ z ∈ closure (halfDisk r), ψ z ∈ closure H := fun z hz =>
    closure_mono hψm.image_subset (hψc.image_closure ⟨z, hz, rfl⟩)
  -- the reflected map
  have hmem : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r → z ∈ closure (halfDisk r) := fun z h1 h2 => mem_clHalf h1 h2
  have hR : InteractingSLE.R16.IsRealBoundaryConformal ψ 0 r := by
    have e : H ∩ ball ((0 : ℝ) : ℂ) r = halfDisk r := by rw [Complex.ofReal_zero]; rfl
    refine ⟨e ▸ hψd, hψc.mono fun z hz => hmem z hz.1 ?_, fun z hz h1 => ?_, e ▸ hψm, e ▸ hψi⟩
    · simpa using hz.2
    · have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1)
      have h3 : ‖z‖ < r := by simpa using hz
      rw [h2, hσ z.re (abs_le.1 ((Complex.abs_re_le_norm z).trans h3.le)), Complex.ofReal_im]
  set G := QuantumZipper.CA.schwarzReflect ψ with hGd
  have hGe : ∀ z : ℂ, 0 ≤ z.im → G z = ψ z := fun z hz => by rw [hGd]; unfold QuantumZipper.CA.schwarzReflect; exact ite_eq_left hz
  have hb0 : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := mem_ball_self hr
  have hdp := hR.deriv_schwarzReflect_pos (y := 0) hb0
  set d := deriv G ((0 : ℝ) : ℂ) with hd
  have hst : HasStrictDerivAt G d ((0 : ℝ) : ℂ) := (hR.differentiableOn_schwarzReflect.analyticAt (isOpen_ball.mem_nhds hb0)).hasStrictDerivAt
  rw [Complex.ofReal_zero] at hst
  have hdr : d = (d.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hdp.1)
  have harg : Complex.arg d = 0 := by rw [hdr]; exact Complex.arg_ofReal_of_nonneg hdp.2.le
  have hslit : d ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl hdp.2)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  -- quotients near d
  obtain ⟨ε, hε, hq⟩ : ∃ ε > 0, ∀ q : ℂ, ‖q - d‖ < ε → q ∈ Complex.slitPlane ∧ |q.arg| < η / 2 := by
    have h1 : ∀ᶠ q in 𝓝 d, q ∈ Complex.slitPlane ∧ |q.arg| < η / 2 := by
      have h2 := (Complex.continuousAt_arg hslit).abs.tendsto.eventually_lt_const (u := η / 2) (by rw [harg, abs_zero]; positivity)
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hslit, h2] with q a b using ⟨a, b⟩
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun q hq => h2 (by rwa [dist_eq_norm])⟩
  have hlo := hst.isLittleO.def (half_pos hε)
  obtain ⟨δ, hδ, hQ⟩ := Metric.eventually_nhds_iff.1 hlo
  set r₁ := min δ r with hr₁
  have hr₁0 : 0 < r₁ := lt_min hδ hr
  let q : ℂ → ℂ → ℂ := fun z w => (ψ w - ψ z) / (w - z)
  have hqd : ∀ z w : ℂ, 0 ≤ z.im → 0 ≤ w.im → ‖z‖ < r₁ → ‖w‖ < r₁ → z ≠ w → q z w ∈ Complex.slitPlane ∧ |(q z w).arg| < η / 2 := by
    intro z w hz hw nz nw hne
    refine hq _ ?_
    have h1 : dist (w, z) ((0 : ℂ), (0 : ℂ)) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using nw.trans_le (min_le_left _ _)) (by simpa using nz.trans_le (min_le_left _ _))
    have h2 := hQ h1
    have h0 : w - z ≠ 0 := sub_ne_zero.2 hne.symm
    simp only [hGe z hz, hGe w hw, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
    have h3 : q z w - d = (ψ w - ψ z - (w - z) * d) / (w - z) := by
      show (ψ w - ψ z) / (w - z) - d = _
      field_simp
    rw [h3, norm_div, div_lt_iff₀ (norm_pos_iff.2 h0)]
    exact h2.trans_lt (by gcongr; linarith)
  -- the difference is an argument of the quotient
  have hdiff : ∀ z ∈ closure (halfDisk r), ∀ w ∈ closure (halfDisk r), z ≠ w → ψ z ≠ ψ w →
      ArgOf (T z w - S (ψ z) (ψ w)) (q z w) := fun z hz w hw hne hψ => by
    have h1 := (hT.2 z hz w hw hne).1
    have h2 := (hS.2 _ (hψcl z hz) _ (hψcl w hw) hψ).1
    rw [hf z hz, hf w hw] at h1
    have h3 := argOf_div h1 h2
    have h4 : F (ψ w) - F (ψ z) ≠ 0 := fun h => h2.1 (by rw [h, zero_div])
    have h5 : ψ w - ψ z ≠ 0 := sub_ne_zero.2 hψ.symm
    have h6 : w - z ≠ 0 := sub_ne_zero.2 hne.symm
    convert h3 using 1
    show (ψ w - ψ z) / (w - z) = _
    field_simp
  have hint : ∀ z ∈ closure (halfDisk r), ∀ w ∈ closure (halfDisk r), z ≠ w → ψ z ≠ ψ w →
      ∃ n : ℤ, T z w - S (ψ z) (ψ w) - (q z w).arg = n * (2 * π) := fun z hz w hw hne hψ => by
    have h1 := hdiff z hz w hw hne hψ
    obtain ⟨n, hn⟩ := argOf_int h1 (argOf_arg h1.1)
    exact ⟨n, by linarith⟩
  refine ⟨r₁, hr₁0, fun {w} hw hwd => ?_⟩
  have hwn : ‖w‖ < r₁ := by simpa using hwd
  have hw0 : w ≠ 0 := fun h => by have : 0 < w.im := hw; rw [h] at this; simp at this
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwr : ‖w‖ < r := hwn.trans_le (min_le_right _ _)
  have hwH : w ∈ halfDisk r := ⟨hw, by simpa using hwr⟩
  have hwc := subset_closure hwH
  have hψ0 : ψ 0 = (σ 0 : ℂ) := by have := hσ 0 h0r; rwa [Complex.ofReal_zero] at this
  have h0c : (0 : ℂ) ∈ closure (halfDisk r) := hmem 0 (by simp) (by simpa using hr)
  have ne0 : ∀ z ∈ halfDisk r, ψ 0 ≠ ψ z := fun z hz e => by
    have h1 : 0 < (ψ z).im := hψm hz
    rw [← e, hψ0, Complex.ofReal_im] at h1; exact lt_irrefl _ h1
  -- first path: from the real point `‖w‖` to `w`, with the other end at 0
  set θ := w.arg with hθ
  have hθ0 : 0 < θ ∧ θ < π := by
    have h1 : 0 ≤ θ := Complex.arg_nonneg_iff.2 (le_of_lt hw)
    refine ⟨lt_of_le_of_ne h1 fun h => ?_, lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_⟩
    · have := (Complex.arg_eq_zero_iff.1 h.symm).2
      exact (show 0 < w.im from hw).ne' this
    · exact (show 0 < w.im from hw).ne' (Complex.arg_eq_pi_iff.1 h).2
  let c : ℝ → ℂ := fun s => (‖w‖ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)
  have hcc : Continuous c := by fun_prop
  have hcn : ∀ s, ‖c s‖ = ‖w‖ := fun s => by
    simp only [c, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  have hci : ∀ s, (c s).im = ‖w‖ * Real.sin (s * θ) := fun s => by
    simp only [c, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hc1 : c 1 = w := by simp only [c, one_mul]; exact Complex.norm_mul_exp_arg_mul_I w
  have hc0 : c 0 = ((‖w‖ : ℝ) : ℂ) := by simp [c]
  have hcp : ∀ s ∈ Ioc (0 : ℝ) 1, c s ∈ halfDisk r := fun s hs => by
    refine ⟨?_, by simpa [hcn] using hwr⟩
    show 0 < (c s).im
    rw [hci]
    refine mul_pos hwp (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs.1 hθ0.1) ?_)
    calc s * θ ≤ 1 * θ := by gcongr; exacts [hθ0.1.le, hs.2]
      _ < π := by linarith [hθ0.2]
  have hcz : ∀ s, (0 : ℂ) ≠ c s := fun s e => by have := hcn s; rw [← e, norm_zero] at this; exact hwp.ne this
  have hx : ‖w‖ ∈ Icc (-r) r := ⟨by linarith, hwr.le⟩
  have hcm : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ closure (halfDisk r) ∧ ψ 0 ≠ ψ (c s) := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, hc0]
      refine ⟨hmem _ (by simp) (by simpa using hwr), ?_⟩
      rw [hψ0, hσ _ hx]
      exact fun e => (hσm h0r hx hwp).ne (by exact_mod_cast e)
    · exact ⟨subset_closure (hcp s ⟨h1, hs.2⟩), ne0 _ (hcp s ⟨h1, hs.2⟩)⟩
  have him : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (c s).im := fun s hs => (clHalf_sub (hcm s hs).1).1
  have P1 : T 0 w - S (ψ 0) (ψ w) - (q 0 w).arg = 0 := by
    have hcont : ContinuousOn (fun s => T 0 (c s) - S (ψ 0) (ψ (c s)) - (q 0 (c s)).arg) (Icc 0 1) := by
      have k0 : ContinuousOn (fun s => ψ (c s)) (Icc 0 1) := hψc.comp hcc.continuousOn fun s hs => (hcm s hs).1
      have k1 : ContinuousOn (fun s => T 0 (c s)) (Icc 0 1) :=
        hT.1.comp (f := fun s => ((0 : ℂ), c s)) (by fun_prop) fun s hs => ⟨h0c, (hcm s hs).1, hcz s⟩
      have k2 : ContinuousOn (fun s => S (ψ 0) (ψ (c s))) (Icc 0 1) :=
        hS.1.comp (f := fun s => (ψ 0, ψ (c s))) (continuousOn_const.prodMk k0) fun s hs => ⟨hψcl _ h0c, hψcl _ (hcm s hs).1, (hcm s hs).2⟩
      have k3 : ContinuousOn (fun s => q 0 (c s)) (Icc 0 1) :=
        (k0.sub continuousOn_const).div (hcc.continuousOn.sub continuousOn_const) fun s _ => sub_ne_zero.2 (hcz s).symm
      refine (k1.sub k2).sub fun s hs => ?_
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun s => q 0 (c s))
        (Complex.continuousAt_arg (hqd 0 (c s) (by simp) (him s hs) (by simpa using hr₁0) (by rw [hcn]; exact hwn) (hcz s)).1) (k3 s hs)
    have h1 := int_const isPreconnected_Icc hcont (fun s hs => hint 0 h0c _ (hcm s hs).1 (hcz s) (hcm s hs).2)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    simp only [hc1, hc0] at h1
    rw [h1]
    have h2 := h 0 h0r _ hx hwp
    rw [Complex.ofReal_zero] at h2
    have h3 : q 0 ((‖w‖ : ℝ) : ℂ) = (((σ ‖w‖ - σ 0) / ‖w‖ : ℝ) : ℂ) := by
      show (ψ _ - ψ 0) / (_ - 0) = _
      rw [hσ _ hx, hψ0]; push_cast; ring
    rw [h2, hψ0, hσ _ hx, h3, Complex.arg_ofReal_of_nonneg (div_nonneg (sub_nonneg.2 (hσm h0r hx hwp).le) hwp.le)]
    ring
  -- second path: from 0 to `w`, with the other end at `w`
  let g : ℝ → ℂ := fun t => (t : ℂ) * w
  have hgc : Continuous g := by fun_prop
  have hgn : ∀ t ∈ Ico (0 : ℝ) 1, ‖g t‖ < r₁ := fun t ht => by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left hwp.le ht.2.le).trans_lt hwn
  have hgi : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (g t).im := fun t ht => by
    simp only [g, Complex.im_ofReal_mul]; exact mul_nonneg ht.1 (le_of_lt hw)
  have hgw : ∀ t ∈ Ico (0 : ℝ) 1, g t ≠ w := fun t ht e => by
    have h1 : (t : ℂ) = 1 := mul_right_cancel₀ hw0 (e.trans (one_mul w).symm)
    exact ht.2.ne (by exact_mod_cast h1)
  have hgm : ∀ t ∈ Ico (0 : ℝ) 1, g t ∈ closure (halfDisk r) ∧ ψ (g t) ≠ ψ w := fun t ht => by
    refine ⟨hmem _ (hgi t ht) ((hgn t ht).trans_le (min_le_right _ _)), ?_⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1]; simp only [g, Complex.ofReal_zero, zero_mul]; exact ne0 w hwH
    · refine fun e => hgw t ht (hψi ⟨?_, by simpa using (hgn t ht).trans_le (min_le_right _ _)⟩ hwH e)
      show 0 < (g t).im
      simp only [g, Complex.im_ofReal_mul]; exact mul_pos h1 hw
  have P2 : ∀ t ∈ Ico (0 : ℝ) 1, T (g t) w - S (ψ (g t)) (ψ w) = (q (g t) w).arg := by
    have hcont : ContinuousOn (fun t => T (g t) w - S (ψ (g t)) (ψ w) - (q (g t) w).arg) (Ico 0 1) := by
      have k0 : ContinuousOn (fun s => ψ (g s)) (Ico 0 1) := hψc.comp hgc.continuousOn fun s hs => (hgm s hs).1
      have k1 : ContinuousOn (fun s => T (g s) w) (Ico 0 1) :=
        hT.1.comp (f := fun s => (g s, w)) (by fun_prop) fun s hs => ⟨(hgm s hs).1, hwc, hgw s hs⟩
      have k2 : ContinuousOn (fun s => S (ψ (g s)) (ψ w)) (Ico 0 1) :=
        hS.1.comp (f := fun s => (ψ (g s), ψ w)) (k0.prodMk continuousOn_const) fun s hs => ⟨hψcl _ (hgm s hs).1, hψcl _ hwc, (hgm s hs).2⟩
      have k3 : ContinuousOn (fun s => q (g s) w) (Ico 0 1) :=
        (continuousOn_const.sub k0).div (continuousOn_const.sub hgc.continuousOn) fun s hs => sub_ne_zero.2 (hgw s hs).symm
      refine (k1.sub k2).sub fun s hs => ?_
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun s => q (g s) w)
        (Complex.continuousAt_arg (hqd (g s) w (hgi s hs) (le_of_lt hw) (hgn s hs) hwn (hgw s hs)).1) (k3 s hs)
    intro t ht
    have h1 := int_const isPreconnected_Ico hcont (fun s hs => hint _ (hgm s hs).1 w hwc (hgw s hs) (hgm s hs).2) ht
      (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp)
    have h2 : g 0 = 0 := by simp [g]
    simp only [h2, P1] at h1
    linarith
  have L1 : Tendsto g (𝓝[<] 1) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hgc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa [g] using this
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using hgw t ⟨ht.1.le, ht.2⟩
  have hw' : ψ w ∈ H := hψm hwH
  have L2 : Tendsto (fun t => ψ (g t)) (𝓝[<] 1) (𝓝[≠] (ψ w)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((hψd.continuousOn.continuousAt ((N26_2.isOpen_halfDisk r).mem_nhds hwH)).tendsto.mono_left nhdsWithin_le_nhds).comp L1
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using (hgm t ⟨ht.1.le, ht.2⟩).2
  have L3 : Tendsto (fun t => T (g t) w - S (ψ (g t)) (ψ w)) (𝓝[<] 1) (𝓝 (a w - b (ψ w))) := by
    refine Tendsto.sub (((ha w hwH).comp L1).congr' ?_) (((hb _ hw').comp L2).congr' ?_)
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      exact ((hT.2 _ (hgm t ht').1 w hwc (hgw t ht')).2).symm
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      exact ((hS.2 _ (hψcl _ (hgm t ht').1) _ (hψcl w hwc) (hgm t ht').2).2).symm
  have L4 : |a w - b (ψ w)| ≤ η / 2 := by
    refine le_of_tendsto L3.abs ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [P2 t ht']
    exact (hqd (g t) w (hgi t ht') (le_of_lt hw) (hgn t ht') hwn (hgw t ht')).2.le
  rw [dist_zero_right, Real.norm_eq_abs]
  linarith

end IGBlueprint.Lib.N78_Mue
