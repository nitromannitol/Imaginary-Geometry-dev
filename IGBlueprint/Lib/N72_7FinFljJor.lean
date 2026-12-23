import IGBlueprint.Lib.N72_3FinLapUni
import IGBlueprint.Lib.N74_1Jordan
import InteractingSLE.Spec.ZhanGT4.CrosscutJordan

/-!
# Node 72.7, `InjStep`: the pocket of two accesses to one point

`pocket`: if `em` has the same value `q` at the two real points `x < y`, then the half circle over `[x, y]` goes to a Jordan curve through `q`. Its inside `G` is in the
half-plane, the boundary of `G` is, up to `q`, in the lifted domain, and `em` maps `(x, y)` into the closure of `G`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Flk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_bij em_off em_near)

/-- The upper half circle over `[c - ρ, c + ρ]`. -/
def hc (c ρ : ℝ) (u : ℝ) : ℂ := c + ρ * Complex.exp ((π * u : ℝ) * Complex.I)

variable {c ρ : ℝ}

theorem hc_im (u : ℝ) : (hc c ρ u).im = ρ * Real.sin (π * u) := by
  unfold hc; rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem hc_norm (hρ : 0 < ρ) (u : ℝ) : ‖hc c ρ u - c‖ = ρ := by
  unfold hc; rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]

theorem hc_cont : Continuous (hc c ρ) := by unfold hc; fun_prop

theorem hc_zero : hc c ρ 0 = ((c + ρ : ℝ) : ℂ) := by unfold hc; simp
theorem hc_one : hc c ρ 1 = ((c - ρ : ℝ) : ℂ) := by unfold hc; rw [mul_one, Complex.exp_pi_mul_I]; push_cast; ring

theorem hc_pos (hρ : 0 < ρ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : hc c ρ u ∈ QuantumZipper.H := by
  show 0 < (hc c ρ u).im
  rw [hc_im]
  exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2]))

theorem hc_inj (hρ : 0 < ρ) : InjOn (hc c ρ) (Icc 0 1) := by
  intro a ha b hb h
  have h1 : Complex.exp ((π * a : ℝ) * Complex.I) = Complex.exp ((π * b : ℝ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel h)
  have h2 := congrArg Complex.re h1
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h2
  have hp := Real.pi_pos
  have := Real.injOn_cos (x₁ := π * a) ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩ (x₂ := π * b) ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩ h2
  exact mul_left_cancel₀ hp.ne' this

theorem hc_mem {z : ℂ} (hz : 0 < z.im) (hn : ‖z - c‖ = ρ) : ∃ u ∈ Ioo (0 : ℝ) 1, hc c ρ u = z := by
  have hp := Real.pi_pos
  have him : (z - c).im = z.im := by simp
  have h1 : 0 < (z - c).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by rw [him]; exact hz.le)) fun e => by
    have := (Complex.arg_eq_zero_iff.1 e.symm).2; rw [him] at this; exact hz.ne' this
  have h2 : (z - c).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _) fun e => by
    have := (Complex.arg_eq_pi_iff.1 e).2; rw [him] at this; exact hz.ne' this
  refine ⟨(z - c).arg / π, ⟨div_pos h1 hp, (div_lt_one hp).2 h2⟩, ?_⟩
  unfold hc
  rw [mul_div_cancel₀ _ hp.ne', ← hn, Complex.norm_mul_exp_arg_mul_I]; ring

/-- The half-plane off a half disk is connected. -/
theorem out_pre (hρ : 0 < ρ) : IsPreconnected {z : ℂ | 0 < z.im ∧ ρ < ‖z - c‖} := by
  have hp := Real.pi_pos
  have h1 : IsPreconnected ({z : ℂ | Real.log ρ < z.re} ∩ ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < π})) :=
    ((convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))).isPreconnected
  have h2 : {z : ℂ | 0 < z.im ∧ ρ < ‖z - c‖} = (fun z => (c : ℂ) + Complex.exp z) '' ({z : ℂ | Real.log ρ < z.re} ∩ ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < π})) := by
    ext z; constructor
    · rintro ⟨hz, hn⟩
      obtain ⟨u, hu, e⟩ := hc_mem hz rfl
      have h0 : 0 < ‖z - c‖ := hρ.trans hn
      refine ⟨(Real.log ‖z - c‖ : ℝ) + ((π * u : ℝ) : ℂ) * Complex.I, ⟨?_, ?_, ?_⟩, ?_⟩
      · show _ < (_ : ℂ).re; simpa using Real.log_lt_log hρ hn
      · show 0 < (_ : ℂ).im; simpa using mul_pos hp hu.1
      · show (_ : ℂ).im < π; simpa using (mul_lt_iff_lt_one_right hp).2 hu.2
      · show (c : ℂ) + Complex.exp _ = z
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h0]; exact e
    · rintro ⟨w, ⟨h3, h4, h5⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · show 0 < ((c : ℂ) + Complex.exp w).im
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h4 h5)
      · show ρ < ‖(c : ℂ) + Complex.exp w - c‖
        rw [add_sub_cancel_left, Complex.norm_exp, ← Real.log_lt_iff_lt_exp hρ]; exact h3
  rw [h2]
  exact h1.image _ (by fun_prop)

theorem in_pre : IsPreconnected {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ} := by
  have : {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ} = {z : ℂ | 0 < z.im} ∩ ball (c : ℂ) ρ := by ext z; simp [dist_eq_norm]
  rw [this]; exact ((convex_halfSpace_im_gt _).inter (convex_ball _ _)).isPreconnected

/-- **The pocket of two accesses to one point.** -/
theorem pocket {θ : Angle} {T : ℝ≥0} (g : AllGen θ) {x y : ℝ} (hxy : x < y) (he : em θ T x = em θ T y) :
    ∃ G : Set ℂ, IsOpen G ∧ Bornology.IsBounded G ∧ (∀ z ∈ G, 0 < z.im) ∧
      (∀ w ∈ frontier G, w = em θ T x ∨ Complex.exp (Complex.I * w) ∈ radialDomain θ T) ∧ ∀ t ∈ Ioo x y, em θ T (t : ℂ) ∈ closure G := by
  set c := (x + y) / 2 with hcd
  set ρ := (y - x) / 2 with hρd
  have hρ : 0 < ρ := by rw [hρd]; linarith
  have e0 : hc c ρ 0 = (y : ℂ) := by rw [hc_zero]; congr 1; rw [hcd, hρd]; ring
  have e1 : hc c ρ 1 = (x : ℂ) := by rw [hc_one]; congr 1; rw [hcd, hρd]; ring
  have hcp : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (hc c ρ u).im := fun u hu => by
    rw [hc_im]; exact mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1) (by nlinarith [Real.pi_pos, hu.2]))
  have hF := em_cont (T := T) g
  have hB := em_bij (T := T) g
  let l : ℝ → ℂ := fun u => em θ T (hc c ρ u)
  have hlc : ContinuousOn l (Icc 0 1) := hF.comp hc_cont.continuousOn hcp
  have hl0 : l 0 = em θ T x := by simp only [l]; rw [e0, he]
  have hl1 : l 1 = em θ T x := by simp only [l]; rw [e1]
  have hli : InjOn l (Ico 0 1) := by
    intro a ha b hb h
    rcases ha.1.eq_or_lt with ha0 | ha0 <;> rcases hb.1.eq_or_lt with hb0 | hb0
    · rw [← ha0, ← hb0]
    · rw [← ha0, hl0] at h; exact (em_off g (hc_pos hρ ⟨hb0, hb.2⟩) x h.symm).elim
    · rw [← hb0, hl0] at h; exact (em_off g (hc_pos hρ ⟨ha0, ha.2⟩) x h).elim
    · exact hc_inj hρ ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ (hB.injOn (hc_pos hρ ⟨ha0, ha.2⟩) (hc_pos hρ ⟨hb0, hb.2⟩) h)
  have hJ := N74_1Jordan.jordan_of_loop hlc hli (hl0.trans hl1.symm)
  have hJq : ∀ w ∈ l '' Icc 0 1, w = em θ T x ∨ Complex.exp (Complex.I * w) ∈ radialDomain θ T := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with h | h
    · left; rw [← h, hl0]
    rcases hu.2.eq_or_lt with h' | h'
    · left; rw [h', hl1]
    · right; exact hB.mapsTo (hc_pos hρ ⟨h, h'⟩)
  obtain ⟨G, E, hGo, hEo, -, -, -, hGb, hGH, hd, hu, hfr, R, hR⟩ := InteractingSLE.ZhanGT4.exists_inside_of_subset_Hbar hJ (by
    rintro _ ⟨u, hu, rfl⟩
    have := (N23_1.radialCoverInv_spec g.cont (g.gen0 T)).2.2.1 (N72_3Fin.Lap.em_nonneg (θ := θ) (T := T) (hcp u hu))
    exact this)
  have hdis : ∀ A : Set ℂ, A ⊆ QuantumZipper.H → (∀ z ∈ A, ‖z - c‖ ≠ ρ) → em θ T '' A ⊆ G ∪ E := by
    rintro A hA h _ ⟨z, hz, rfl⟩
    rw [← hu]
    rintro ⟨u, hu, e⟩
    rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1, hl0] at e; exact em_off g (hA hz) x e.symm
    rcases hu.2.eq_or_lt with h2 | h2
    · rw [h2, hl1] at e; exact em_off g (hA hz) x e.symm
    · exact h z hz (by rw [← hB.injOn (hc_pos hρ ⟨h1, h2⟩) (hA hz) e]; exact hc_norm hρ u)
  have hOE : em θ T '' {z : ℂ | 0 < z.im ∧ ρ < ‖z - c‖} ⊆ E := by
    obtain ⟨C, hC⟩ := em_near (T := T) g
    refine IsPreconnected.subset_right_of_subset_union hGo hEo hd (hdis _ (fun z hz => hz.1) fun z hz => hz.2.ne') ?_
      ((out_pre hρ).image _ ((em_diff g).continuousOn.mono fun z hz => hz.1))
    set M : ℝ := |R| + |C| + |c| + ρ + 1 with hM
    have hM0 : 0 < M := by positivity
    have hn : ‖((c : ℂ) + (M : ℂ) * Complex.I) - c‖ = M := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    have him : ((c : ℂ) + (M : ℂ) * Complex.I).im = M := by simp
    refine ⟨em θ T (c + (M : ℂ) * Complex.I), ⟨_, ⟨by rw [him]; exact hM0, by rw [hn, hM]; linarith [abs_nonneg R, abs_nonneg C, abs_nonneg c]⟩, rfl⟩, hR _ ?_⟩
    have h1 := hC _ (by rw [him]; exact hM0.le)
    have h2 := (Complex.abs_im_le_norm _).trans h1
    rw [Complex.sub_im, show (2 * π * ((c : ℂ) + (M : ℂ) * Complex.I)).im = 2 * π * M by
      rw [show (2 * π * ((c : ℂ) + (M : ℂ) * Complex.I) : ℂ) = ((2 * π : ℝ) : ℂ) * (c + (M : ℂ) * Complex.I) by push_cast; ring, Complex.im_ofReal_mul, him]] at h2
    have h3 := (abs_le.1 h2).1
    have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm (em θ T (c + (M : ℂ) * Complex.I)))
    have h5 : M ≤ 2 * π * M := by nlinarith [Real.pi_gt_three]
    linarith [le_abs_self R, le_abs_self C, abs_nonneg c]
  have hIG : em θ T '' {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ} ⊆ G := by
    refine IsPreconnected.subset_left_of_subset_union hGo hEo hd (hdis _ (fun z hz => hz.1) fun z hz => hz.2.ne) ?_
      (in_pre.image _ ((em_diff g).continuousOn.mono fun z hz => hz.1))
    have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hUo : IsOpen {z : ℂ | Complex.exp (Complex.I * z) ∈ radialDomain θ T} :=
      (RadGen.isOpen_radialDomain (RadSew.contW g.cont T)).preimage (by fun_prop)
    have hm : l (1 / 2) ∈ closure G := by
      have : l (1 / 2) ∈ frontier G := by rw [hfr]; exact ⟨_, Ioo_subset_Icc_self hh, rfl⟩
      exact frontier_subset_closure this
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hm _ hUo (hB.mapsTo (hc_pos hρ hh))
    obtain ⟨z, hz, rfl⟩ := hB.surjOn hw1
    refine ⟨_, ⟨z, ⟨hz, ?_⟩, rfl⟩, hw2⟩
    rcases lt_trichotomy ‖z - c‖ ρ with h | h | h
    · exact h
    · exfalso
      obtain ⟨u, hu', rfl⟩ := hc_mem hz h
      have : l u ∈ (l '' Icc 0 1)ᶜ := by rw [hu]; exact Or.inl hw2
      exact this ⟨u, Ioo_subset_Icc_self hu', rfl⟩
    · exact (disjoint_left.1 hd hw2 (hOE ⟨z, ⟨hz, h⟩, rfl⟩)).elim
  refine ⟨G, hGo, hGb, fun z hz => hGH hz, by rw [hfr]; exact hJq, fun t ht => ?_⟩
  refine closure_mono hIG ?_
  have h1 : ContinuousWithinAt (em θ T) {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ} t := (hF t (by simp)).mono fun z hz => (show 0 < z.im from hz.1).le
  refine h1.mem_closure_image ?_
  refine mem_closure_iff_nhdsWithin_neBot.2 ?_
  have h2 : (t : ℂ) ∈ ball (c : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, hcd, hρd]
    constructor <;> linarith [ht.1, ht.2]
  have h3 : {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ} = QuantumZipper.H ∩ ball (c : ℂ) ρ := by ext z; simp [dist_eq_norm, QuantumZipper.H]
  rw [h3, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h2))]
  exact mem_closure_iff_nhdsWithin_neBot.1 (N72_3Fin.Lap.real_adh t)

end IGBlueprint.Lib.N72_7Fin.Flk
