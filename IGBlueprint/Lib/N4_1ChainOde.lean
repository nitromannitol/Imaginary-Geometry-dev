import IGBlueprint.Lib.N4_1ChainRate
import InteractingSLE.Foundations.Loewner.ConformalImageFullCircle

/-!
# The clock and the flow equation of the image chain

For the image chain (`N4_1Chain`). With `F t = rf ψ (K t)` and the image capacity clock `cap (ψ (K t))`:
`Chain.cap_integral` is `cap t = ∫₀ᵗ ((F u)' (W u))² du` and `Chain.flow_integral` is the integrated equation
`∂ₜ F t z = 2 (F t)' (W t)² / (F t z − F t (W t)) − 2 (F t)' z / (z − W t)`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open InteractingSLE.Aux10 (rect isOpen_rect convex_rect conj_mem_rect re_mem_rect rect_mono exists_near_of_mem_rect)
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain.Chain

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ} {K : ℝ → Set ℂ} {W : ℝ → ℝ} {S ρ M κ : ℝ}

/-- The derivative of the comparison map at the driver. -/
def A (ψ : ℂ → ℂ) (K : ℝ → Set ℂ) (W : ℝ → ℝ) (t : ℝ) : ℝ := (deriv (rf ψ (K t)) (W t)).re

theorem ofReal_A (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ((A ψ K W t : ℝ) : ℂ) = deriv (rf ψ (K t)) (W t) :=
  Complex.ext (by simp [A]) (by simp [((h.refl ht).dpos _ (h.W_mem ht h.ρpos)).1])

theorem A_pos (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    0 < A ψ K W t := ((h.refl ht).dpos _ (h.W_mem ht h.ρpos)).2

theorem continuousOn_A (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) :
    ContinuousOn (A ψ K W) (Icc 0 S) := by
  have := h.continuousOn_deriv_drv 1
  simp only [iteratedDeriv_one] at this
  exact Complex.continuous_re.comp_continuousOn this

/-- Convergence in time of all derivatives at a fixed point. -/
theorem tendsto_iteratedDeriv (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc 0 S) {w : ℂ} (hw : w ∈ P K L R s (ρ / 8)) :
    Tendsto (fun t => iteratedDeriv n (rf ψ (K t)) w) (𝓝[Icc 0 S] s) (𝓝 (iteratedDeriv n (rf ψ (K s)) w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := h.closeD n (half_pos hε)
  filter_upwards [inter_mem_nhdsWithin (Icc 0 S) (closedBall_mem_nhds s hδ)] with t ht
  rw [dist_eq_norm]
  have := (hc s hs t ht.1 (by rw [← Real.dist_eq]; exact ht.2)).2 w hw
  linarith

theorem nhdsGT_le {s : ℝ} (hs : s ∈ Ico 0 S) : 𝓝[>] s ≤ 𝓝[Icc 0 S] s :=
  nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hs.2) fun _ ht => ⟨hs.1.trans ht.1.le, ht.2.le⟩)

/-- **The capacity rate** of the image increments. -/
theorem tendsto_rate (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ)
    (hcap : ∀ t ∈ Icc 0 S, hcapSet (K t) = 2 * t) {s : ℝ} (hs : s ∈ Ico 0 S) :
    Tendsto (fun t => kap ψ K s t / (2 * (t - s))) (𝓝[>] s) (𝓝 (A ψ K W s ^ 2)) := by
  have hρ := h.ρpos
  have hs' : s ∈ Icc 0 S := ⟨hs.1, hs.2.le⟩
  have hFs := h.refl hs'
  have hW := h.drv s hs'
  set r : ℝ := ρ / 16 with hr
  have hr0 : 0 < r := by positivity
  have hball : closedBall (W s : ℂ) r ⊆ P K L R s (ρ / 8) := fun u hu =>
    ball_subset_rect hW (closedBall_subset_ball (by linarith) hu)
  have hball' : ball (W s : ℂ) (2 * r) ⊆ P K L R s (ρ / 8) :=
    (ball_subset_ball (by linarith)).trans (ball_subset_rect hW)
  have hsubρ : P K L R s (ρ / 8) ⊆ P K L R s ρ := rect_mono (by linarith)
  have hne : ∀ w ∈ closedBall (W s : ℂ) r, w ≠ W s → rf ψ (K s) w ≠ (U ψ K W s : ℂ) := fun w hw hw1 heq => by
    rw [h.ofReal_U hs'] at heq
    exact hw1 (hFs.inj (hsubρ (hball hw)) (h.W_mem hs' hρ) heq)
  have hsph : sphere (W s : ℂ) r ⊆ closedBall (W s : ℂ) r := sphere_subset_closedBall
  have hnes : ∀ w ∈ sphere (W s : ℂ) r, w ≠ W s := fun w hw he => by
    rw [mem_sphere, he, dist_self] at hw; exact hr0.ne hw
  have hFc : ContinuousOn (rf ψ (K s)) (sphere (W s : ℂ) r) :=
    hFs.diff.continuousOn.mono (hsph.trans (hball.trans hsubρ))
  obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ∀ w ∈ sphere (W s : ℂ) r, d ≤ ‖rf ψ (K s) w - (U ψ K W s : ℂ)‖ := by
    have hcomp : IsCompact (sphere (W s : ℂ) r) := isCompact_sphere _ _
    obtain ⟨w, hw, hmin⟩ := hcomp.exists_isMinOn (NormedSpace.sphere_nonempty.2 hr0.le)
      (hFc.sub continuousOn_const).norm
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hne w (hsph hw) (hnes w hw))), fun v hv => hmin hv⟩
  have hA := h.ofReal_A hs'
  refine tendsto_of_implicit (h.A_pos hs') (c := fun t => deriv (rf ψ (K t)) (W s)) ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht
    exact div_nonneg (h.kap_nonneg hs' ⟨hs.1.trans ht.1.le, ht.2.le⟩ ht.1.le) (by linarith [ht.1])
  · have := (h.tendsto_iteratedDeriv 1 hs' (h.W_mem hs' (show 0 < ρ / 8 by positivity))).mono_left (nhdsGT_le hs)
    simp only [iteratedDeriv_one] at this
    rwa [← hA] at this
  · intro η hη
    obtain ⟨δ, hδ, hcl⟩ := h.close one_pos
    have hev : ∀ᶠ t in 𝓝[>] s, t ∈ closedBall s δ := nhdsWithin_le_nhds (closedBall_mem_nhds s hδ)
    filter_upwards [h.expand hcap hs hr0 hd (div_pos hη hr0), self_mem_nhdsWithin, hev] with t hE hst htδ
    obtain ⟨htS, hE⟩ := hE
    have hst' : 0 < t - s := sub_pos.2 hst
    have hsubt : P K L R s (ρ / 4) ⊆ P K L R t (3 * ρ / 8) := (hcl s hs' t htS (by rw [← Real.dist_eq]; exact htδ)).1
    have hGd : DifferentiableOn ℂ (rf ψ (K t)) (P K L R s (ρ / 8)) :=
      (h.refl htS).diff.mono (((rect_mono (by linarith)).trans hsubt).trans (rect_mono (by linarith)))
    set hh : ℝ := 2 * (t - s) with hhh
    have hhpos : 0 < hh := by positivity
    have hG'c : ContinuousOn (deriv (rf ψ (K t))) (sphere (W s : ℂ) r) :=
      (hGd.deriv (isOpen_rect _ _ _)).continuousOn.mono (hsph.trans hball)
    have hb : ∀ w ∈ sphere (W s : ℂ) r, ‖(rf ψ (K t) w - rf ψ (K s) w) -
        ((kap ψ K s t : ℂ) / (rf ψ (K s) w - (U ψ K W s : ℂ)) -
          deriv (rf ψ (K t)) w * (hh : ℂ) / (w - W s))‖ ≤ η / r * (kap ψ K s t + hh) := by
      refine ConformalImageFull.norm_le_of_sphere_im_ne hr0 ?_ fun w hw hw0 =>
        hE w (rect_mono (by linarith) (hball (hsph hw))) hw0 ?_ (hdb w hw)
      · refine ((hGd.continuousOn.mono (hsph.trans hball)).sub hFc).sub (((continuousOn_const).div
          (hFc.sub continuousOn_const) fun w hw => ?_).sub ((hG'c.mul continuousOn_const).div
            (continuousOn_id.sub continuousOn_const) fun w hw => ?_))
        · exact sub_ne_zero.2 (hne w (hsph hw) (hnes w hw))
        · exact sub_ne_zero.2 (hnes w hw)
      · rw [← dist_eq_norm]; exact (mem_sphere.1 hw).ge
    have hFx : rf ψ (K s) (W s) = (U ψ K W s : ℂ) := (h.ofReal_U hs').symm
    have hd0 : deriv (rf ψ (K s)) (W s) ≠ 0 := by
      rw [← hA]; exact Complex.ofReal_ne_zero.2 (h.A_pos hs').ne'
    have hmain := ConformalImageFull.norm_div_deriv_sub_mul_deriv_le hr0 (show r < 2 * r by linarith)
      (hFs.diff.mono (hball'.trans hsubρ)) (hGd.mono hball') hFx hne hd0 hb
    have e1 : r * (η / r * (kap ψ K s t + hh)) = η * (kap ψ K s t + hh) := by field_simp
    rw [e1, ← hA] at hmain
    have hhC : (hh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hhpos.ne'
    have e2 : ((kap ψ K s t / hh : ℝ) : ℂ) / (A ψ K W s : ℂ) - deriv (rf ψ (K t)) (W s) =
        ((kap ψ K s t : ℂ) / (A ψ K W s : ℂ) - (hh : ℂ) * deriv (rf ψ (K t)) (W s)) / (hh : ℂ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hhC, Complex.ofReal_div]
      ring
    rw [e2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhpos, div_le_iff₀ hhpos]
    refine hmain.trans (le_of_eq ?_)
    field_simp

theorem hasDerivWithinAt_cap (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ)
    (hcap : ∀ t ∈ Icc 0 S, hcapSet (K t) = 2 * t) {s : ℝ} (hs : s ∈ Ico 0 S) :
    HasDerivWithinAt (cap fun t => ψ '' K t) (A ψ K W s ^ 2) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine (h.tendsto_rate hcap hs).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht
  have := h.grow'.cap_sub_eq ⟨hs.1, hs.2.le⟩ ⟨hs.1.trans ht.1.le, ht.2.le⟩ ht.1.le
  rw [slope_def_field, this]
  have h0 : t - s ≠ 0 := (sub_pos.2 ht.1).ne'
  field_simp

theorem intervalIntegrable_of_continuousOn {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

/-- **The clock** of the image chain. -/
theorem cap_integral (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ)
    (hcap : ∀ t ∈ Icc 0 S, hcapSet (K t) = 2 * t) {t : ℝ} (ht : t ∈ Icc 0 S) :
    cap (fun t => ψ '' K t) t = ∫ u in (0 : ℝ)..t, A ψ K W u ^ 2 := by
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := 0) (b := t) (f := cap fun t => ψ '' K t)
    (f' := fun u => A ψ K W u ^ 2) (by rw [uIcc_of_le ht.1]; exact h.grow'.continuousOn_cap.mono hsub)
    (fun u hu => by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hu
      exact h.hasDerivWithinAt_cap hcap ⟨hu.1.le, hu.2.trans_le ht.2⟩)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact (h.continuousOn_A.mono hsub).pow 2))
  rw [this, h.grow'.cap_zero h.nonneg, sub_zero]

/-- The right-hand side of the flow equation. -/
def rhs (ψ : ℂ → ℂ) (K : ℝ → Set ℂ) (W : ℝ → ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  2 * deriv (rf ψ (K u)) (W u) ^ 2 / (rf ψ (K u) z - rf ψ (K u) (W u)) - 2 * deriv (rf ψ (K u)) z / (z - W u)

/-- **The right derivative in time** at a fixed non-real point. -/
theorem hasDerivWithinAt_flow (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ)
    (hcap : ∀ t ∈ Icc 0 S, hcapSet (K t) = 2 * t) {s : ℝ} (hs : s ∈ Ico 0 S) {z : ℂ}
    (hz : z ∈ P K L R s (ρ / 8)) (h0 : z.im ≠ 0) :
    HasDerivWithinAt (fun t => rf ψ (K t) z) (rhs ψ K W z s) (Ioi s) s := by
  have hρ := h.ρpos
  have hs' : s ∈ Icc 0 S := ⟨hs.1, hs.2.le⟩
  have hzW : z - W s ≠ 0 := fun he => h0 (by
    have : z = W s := sub_eq_zero.1 he
    rw [this, Complex.ofReal_im])
  have hFW : rf ψ (K s) z - (U ψ K W s : ℂ) ≠ 0 := by
    rw [h.ofReal_U hs']
    exact sub_ne_zero.2 fun he => hzW (sub_eq_zero.2
      ((h.refl hs').inj (rect_mono (by linarith) hz) (h.W_mem hs' hρ) he))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have hrate := h.tendsto_rate hcap hs
  have hmain : Tendsto (fun t => 2 * ((kap ψ K s t / (2 * (t - s)) : ℝ) : ℂ) / (rf ψ (K s) z - (U ψ K W s : ℂ)) -
      2 * deriv (rf ψ (K t)) z / (z - W s)) (𝓝[>] s) (𝓝 (rhs ψ K W z s)) := by
    have h1 : Tendsto (fun t => ((kap ψ K s t / (2 * (t - s)) : ℝ) : ℂ)) (𝓝[>] s) (𝓝 ((A ψ K W s ^ 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hrate
    have h2 := (h.tendsto_iteratedDeriv 1 hs' hz).mono_left (nhdsGT_le hs)
    simp only [iteratedDeriv_one] at h2
    have h3 := ((h1.const_mul 2).div_const (rf ψ (K s) z - (U ψ K W s : ℂ))).sub
      ((h2.const_mul 2).div_const (z - W s))
    rw [Complex.ofReal_pow, h.ofReal_A hs', h.ofReal_U hs'] at h3
    rw [h.ofReal_U hs']
    exact h3
  have hdiff : Tendsto (fun t => slope (fun t => rf ψ (K t) z) s t -
      (2 * ((kap ψ K s t / (2 * (t - s)) : ℝ) : ℂ) / (rf ψ (K s) z - (U ψ K W s : ℂ)) -
      2 * deriv (rf ψ (K t)) z / (z - W s))) (𝓝[>] s) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set m : ℝ := 2 * (A ψ K W s ^ 2 + 1) + 2 with hm
    have hmpos : 0 < m := by positivity
    have hb : ∀ᶠ t in 𝓝[>] s, kap ψ K s t / (2 * (t - s)) < A ψ K W s ^ 2 + 1 :=
      hrate.eventually_lt_const (by linarith)
    filter_upwards [h.expand hcap hs (norm_pos_iff.2 hzW) (norm_pos_iff.2 hFW) (show 0 < ε / (2 * m) by positivity),
      hb, self_mem_nhdsWithin] with t hE hbt hst
    have hst' : 0 < t - s := sub_pos.2 hst
    have hstC : ((t - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hst'.ne'
    have hE' := hE.2 z (rect_mono (by linarith) hz) h0 le_rfl le_rfl
    have e : slope (fun t => rf ψ (K t) z) s t -
        (2 * ((kap ψ K s t / (2 * (t - s)) : ℝ) : ℂ) / (rf ψ (K s) z - (U ψ K W s : ℂ)) -
          2 * deriv (rf ψ (K t)) z / (z - W s)) =
        ((rf ψ (K t) z - rf ψ (K s) z) - ((kap ψ K s t : ℂ) / (rf ψ (K s) z - (U ψ K W s : ℂ)) -
          deriv (rf ψ (K t)) z * ((2 * (t - s) : ℝ) : ℂ) / (z - W s))) / ((t - s : ℝ) : ℂ) := by
      rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_mul]
      have h2C : ((2 : ℝ) : ℂ) = 2 := by norm_num
      rw [h2C]
      field_simp
    rw [dist_zero_right, e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hst', div_lt_iff₀ hst']
    rw [div_lt_iff₀ (by positivity)] at hbt
    refine hE'.trans_lt ?_
    have : kap ψ K s t + 2 * (t - s) ≤ m * (t - s) := by rw [hm]; nlinarith
    calc ε / (2 * m) * (kap ψ K s t + 2 * (t - s)) ≤ ε / (2 * m) * (m * (t - s)) := by gcongr
      _ = ε / 2 * (t - s) := by field_simp
      _ < ε * (t - s) := by nlinarith
  have := hdiff.add hmain
  simpa using this

/-- **The integrated flow equation.** -/
theorem flow_integral (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ)
    (hcap : ∀ t ∈ Icc 0 S, hcapSet (K t) = 2 * t) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ S) {z : ℂ}
    (hz : ∀ t ∈ Icc t₁ t₂, z ∈ P K L R t (ρ / 8)) (h0 : z.im ≠ 0) :
    rf ψ (K t₂) z = rf ψ (K t₁) z + ∫ u in t₁..t₂, rhs ψ K W z u := by
  have hρ := h.ρpos
  have hsub : Icc t₁ t₂ ⊆ Icc 0 S := Icc_subset_Icc h1 h2
  have hc : ∀ n, ContinuousOn (fun t => iteratedDeriv n (rf ψ (K t)) z) (Icc t₁ t₂) := fun n t ht =>
    (h.tendsto_iteratedDeriv n (hsub ht) (hz t ht)).mono_left (nhdsWithin_mono _ hsub)
  have hc0 := hc 0
  have hc1 := hc 1
  have hd0 := (h.continuousOn_deriv_drv 0).mono hsub
  have hd1 := (h.continuousOn_deriv_drv 1).mono hsub
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hc0 hc1 hd0 hd1
  have hWc : ContinuousOn (fun t => (W t : ℂ)) (Icc t₁ t₂) :=
    Complex.continuous_ofReal.comp_continuousOn (h.grow.continuousOn.mono hsub)
  have hzW : ∀ t ∈ Icc t₁ t₂, z - W t ≠ 0 := fun t _ he => h0 (by
    have : z = W t := sub_eq_zero.1 he
    rw [this, Complex.ofReal_im])
  have hrhs : ContinuousOn (rhs ψ K W z) (Icc t₁ t₂) := by
    refine ((continuousOn_const.mul (hd1.pow 2)).div (hc0.sub hd0) fun t ht => ?_).sub
      ((continuousOn_const.mul hc1).div (continuousOn_const.sub hWc) hzW)
    exact sub_ne_zero.2 fun he => hzW t ht (sub_eq_zero.2
      ((h.refl (hsub ht)).inj (rect_mono (by linarith) (hz t ht)) (h.W_mem (hsub ht) hρ) he))
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := t₁) (b := t₂) (f := fun t => rf ψ (K t) z)
    (f' := rhs ψ K W z) (by rwa [uIcc_of_le h12])
    (fun u hu => by
      rw [min_eq_left h12, max_eq_right h12] at hu
      exact h.hasDerivWithinAt_flow hcap ⟨h1.trans hu.1.le, hu.2.trans_le h2⟩ (hz u ⟨hu.1.le, hu.2.le⟩) h0)
    (intervalIntegrable_of_continuousOn h12 hrhs)
  rw [this]
  ring

end IGBlueprint.Lib.N4_1Chain.Chain
