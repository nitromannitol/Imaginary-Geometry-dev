import IGBlueprint.Lib.N80_5FinBnkBr
import IGBlueprint.DiskMean

/-!
# Bank lemma, file 2: the canonical argument on a half-plane and at an edge

`half_turn`, `half_branch`: a univalent map `F` of the disk with `F 0 = 0`, `F' 0 > 0`, read in logarithmic coordinates, `Z σ = σ + log (F u / u)`, `u = exp σ`.
Its canonical argument is `Im (log F' u - log (F u / u))`, both logarithms real at `u = 0`.
`edge_small`: at an edge where the derivative has positive limits the canonical argument tends to 0.
`strip_edge`: a logarithm of a strip map which is of modulus 1 on the left edge is such a map (with sign `-`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N80_5FinBnk

open IGBlueprint.Lib.N79_2 (strip isOpen_strip convex_strip neBot_left left_edge)

/-! ### The half-plane -/

/-- A univalent map of the disk with its two logarithms, both equal to the real number `t` at 0. -/
structure DiskLogs (F l d : ℂ → ℂ) (t : ℝ) : Prop where
  dF : DifferentiableOn ℂ F (ball 0 1)
  iF : InjOn F (ball 0 1)
  F0 : F 0 = 0
  dl : DifferentiableOn ℂ l (ball 0 1)
  l0 : l 0 = t
  el : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → exp (l u) = F u / u
  dd : DifferentiableOn ℂ d (ball 0 1)
  d0 : d 0 = t
  ed : ∀ u ∈ ball (0 : ℂ) 1, exp (d u) = deriv F u

def halfL : Set ℂ := {σ | σ.re < 0}

/-- `F` in logarithmic coordinates. -/
def logForm (l : ℂ → ℂ) (σ : ℂ) : ℂ := σ + l (exp σ)

variable {F l d : ℂ → ℂ} {t : ℝ}

theorem exp_mem {σ : ℂ} (h : σ ∈ halfL) : exp σ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]; exact h

theorem tau_re : tau.re = 0 := by simp [tau]

theorem exp_add_tau (σ : ℂ) : exp (σ + tau) = exp σ := by
  rw [exp_add, show tau = 2 * π * I by simp [tau], exp_two_pi_mul_I, mul_one]

theorem logForm_exp (H : DiskLogs F l d t) {σ : ℂ} (h : σ ∈ halfL) : exp (logForm l σ) = F (exp σ) := by
  rw [logForm, exp_add, H.el _ (exp_mem h) (exp_ne_zero _)]; field_simp

theorem half_turn (H : DiskLogs F l d t) : TurnMap halfL (logForm l) where
  op := isOpen_lt continuous_re continuous_const
  cx := convex_halfSpace_re_lt 0
  ne := ⟨-1, by simp [halfL]⟩
  up w hw := by show (w + tau).re < 0; rw [add_re, tau_re, add_zero]; exact hw
  dn w hw := by show (w - tau).re < 0; rw [sub_re, tau_re, sub_zero]; exact hw
  dg := differentiableOn_id.add (H.dl.comp differentiable_exp.differentiableOn fun _ h => exp_mem h)
  inj x hx y hy h := by
    have h1 : F (exp x) = F (exp y) := by rw [← logForm_exp H hx, ← logForm_exp H hy, h]
    have h2 := H.iF (exp_mem hx) (exp_mem hy) h1
    unfold logForm at h; rw [h2] at h; exact add_right_cancel h
  eq w _ := by unfold logForm; rw [exp_add_tau]; ring

theorem logForm_deriv (H : DiskLogs F l d t) {σ : ℂ} (h : σ ∈ halfL) : deriv (logForm l) σ = exp (d (exp σ) - l (exp σ)) := by
  have hu := exp_mem h
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 (exp σ) := isOpen_ball.mem_nhds hu
  have h1 := (H.dl.differentiableAt hn).hasDerivAt
  have h2 : HasDerivAt (logForm l) (1 + deriv l (exp σ) * exp σ) σ := (hasDerivAt_id σ).add (h1.comp σ (hasDerivAt_exp σ))
  have h3 : HasDerivAt (fun u => u * exp (l u)) (1 * exp (l (exp σ)) + exp σ * (exp (l (exp σ)) * deriv l (exp σ))) (exp σ) :=
    (hasDerivAt_id _).mul h1.cexp
  have h4 : F =ᶠ[𝓝 (exp σ)] fun u => u * exp (l u) := by
    filter_upwards [hn, isOpen_ne.mem_nhds (exp_ne_zero σ)] with u hu hu0
    rw [H.el u hu hu0]; field_simp
  have h5 := H.ed _ hu
  rw [(h3.congr_of_eventuallyEq h4).deriv] at h5
  rw [h2.deriv, exp_sub, h5, eq_div_iff (exp_ne_zero _)]; ring

/-- **The canonical argument on the half-plane.** -/
theorem half_branch (H : DiskLogs F l d t) {Λ : ℂ × ℂ → ℂ} (h : Branch halfL (logForm l) Λ) {σ : ℂ} (hσ : σ ∈ halfL) :
    (Λ (σ, σ)).im = (d (exp σ)).im - (l (exp σ)).im := by
  have T := half_turn H
  have hX : ContinuousOn (fun u => d u - l u) (ball 0 1) := H.dd.continuousOn.sub H.dl.continuousOn
  have hc : ContinuousOn (fun σ => (Λ (σ, σ)).im - ((d (exp σ) - l (exp σ)).im)) halfL :=
    (continuous_im.comp_continuousOn (h.cont.comp (by fun_prop) fun x hx => ⟨hx, hx⟩)).sub
      (continuous_im.comp_continuousOn (hX.comp continuous_exp.continuousOn fun x hx => exp_mem hx))
  have hv : ∀ σ ∈ halfL, ∃ k : ℤ, (Λ (σ, σ)).im - ((d (exp σ) - l (exp σ)).im) = k * (2 * π) := fun x hx => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((h.diag x hx).trans (logForm_deriv H hx))
    exact ⟨n, by rw [hn]; simp⟩
  -- a point far to the left
  obtain ⟨r, hr, hr1⟩ : ∃ r > 0, ∀ u ∈ ball (0 : ℂ) r, u ∈ ball (0 : ℂ) 1 ∧ ‖d u - l u‖ < 1 := by
    have h0 : ContinuousAt (fun u => d u - l u) 0 := hX.continuousAt (ball_mem_nhds 0 one_pos)
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖d u - l u‖ < 1 := by
      have := h0.norm.tendsto
      simp only [H.d0, H.l0, sub_self, norm_zero] at this
      exact this.eventually_lt_const one_pos
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (0 : ℂ) one_pos) h1)
    exact ⟨r, hr, fun u hu => hs hu⟩
  set x₀ : ℂ := ((min (-1) (Real.log r - 1) : ℝ) : ℂ) with hx₀
  have hx0 : x₀ ∈ halfL := by show ((_ : ℝ) : ℂ).re < 0; rw [ofReal_re]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hball : ∀ s : ℝ, exp (x₀ + s * tau) ∈ ball (0 : ℂ) r := fun s => by
    rw [mem_ball_zero_iff, norm_exp, add_re, mul_re, tau_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, hx₀, ofReal_re,
      ← Real.lt_log_iff_exp_lt hr]
    exact (min_le_right _ _).trans_lt (by linarith)
  have him : ∀ u ∈ ball (0 : ℂ) r, |(d u - l u).im| < 1 := fun u hu => (abs_im_le_norm _).trans_lt (hr1 u hu).2
  have hpi := Real.pi_gt_three
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (logForm l) (x₀ + s * tau)).re := fun s _ => by
    have hm : x₀ + s * tau ∈ halfL := by
      show (x₀ + s * tau).re < 0
      rw [add_re, mul_re, tau_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]; exact hx0
    rw [logForm_deriv H hm, exp_re]
    have := abs_lt.1 (him _ (hball s))
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have h1 := branch_small T h hx0 hpos
  have h2 : (deriv (logForm l) x₀).arg = (d (exp x₀) - l (exp x₀)).im := by
    have := abs_lt.1 (him _ (by simpa using hball 0))
    rw [logForm_deriv H hx0, ← log_im, log_exp (by linarith) (by linarith)]
  have h3 := N79_2.const_of_two_pi T.cx.isPreconnected hc hv σ hσ x₀ hx0
  rw [h1, h2, sub_self] at h3
  rw [sub_im] at h3; linarith

/-! ### The edge -/

/-- **At an edge where the derivative has positive limits the canonical argument tends to 0.** -/
theorem edge_small {m b : ℝ} {g : ℂ → ℂ} (hg : TurnMap (strip m) g) {Λ : ℂ × ℂ → ℂ} (h : Branch (strip m) g Λ)
    (hl : ∀ y : ℝ, ∃ θ : ℝ, 0 < θ ∧ Tendsto (deriv g) (𝓝[strip m] ((b : ℂ) + y * I)) (𝓝 (θ : ℂ))) (y : ℝ) :
    Tendsto (fun w => (Λ (w, w)).im) (𝓝[strip m] ((b : ℂ) + y * I)) (𝓝 0) := by
  have h1 : ∀ᶠ w in 𝓝 ((b : ℂ) + y * I), ∀ s ∈ Icc (0 : ℝ) 1, w ∈ strip m → 0 < (deriv g (w + s * tau)).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    obtain ⟨θ, hθ, ht⟩ := hl (y + 2 * π * s)
    have h2 : ∀ᶠ v in 𝓝[strip m] ((b : ℂ) + (y + 2 * π * s : ℝ) * I), 0 < (deriv g v).re :=
      ((continuous_re.tendsto _).comp ht).eventually_const_lt (by simpa using hθ)
    have h3 : Tendsto (fun x : ℂ × ℝ => x.1 + x.2 * tau) (𝓝 ((b : ℂ) + y * I, s)) (𝓝 ((b : ℂ) + (y + 2 * π * s : ℝ) * I)) := by
      have e : (b : ℂ) + (y + 2 * π * s : ℝ) * I = ((b : ℂ) + y * I) + s * tau := by simp only [tau]; push_cast; ring
      rw [e]
      exact (show Continuous fun x : ℂ × ℝ => x.1 + x.2 * tau by fun_prop).tendsto _
    filter_upwards [h3.eventually (eventually_nhdsWithin_iff.1 h2)] with x hx hxm
    refine hx ?_
    show (x.1 + x.2 * tau).re ∈ Ioo 0 m
    rw [add_re, mul_re, tau_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]; exact hxm
  obtain ⟨θ, hθ, ht⟩ := hl y
  have h2 : Tendsto (fun w => (deriv g w).arg) (𝓝[strip m] ((b : ℂ) + y * I)) (𝓝 0) := by
    have := (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (by simpa using hθ : 0 < (θ : ℂ).re)))).tendsto.comp ht
    rwa [arg_ofReal_of_nonneg hθ.le] at this
  refine h2.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hm
  exact (branch_small hg h hm fun s hs => hw s hs hm).symm

/-- A logarithm of a strip map of modulus 1 on the left edge, with the sign `-`. -/
theorem strip_edge {m : ℝ} (hm : 0 < m) {G L : ℂ → ℂ} (hLd : DifferentiableOn ℂ L (strip m))
    (hLe : ∀ w ∈ strip m, exp (L w) = G w) (hlt : ∀ w ∈ strip m, ‖G w‖ < 1)
    (hper : ∀ w ∈ strip m, G (w + (2 * π : ℝ) * I) = G w)
    (hinj : ∀ w ∈ strip m, ∀ w' ∈ strip m, G w = G w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I)
    (hmod : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 1)) :
    TurnMap (strip m) (fun w => -L w) ∧
      (∃ α : ℝ → ℝ, StrictMono α ∧ (∀ y, α (y + 2 * π) = α y + 2 * π) ∧
        ∀ y : ℝ, Tendsto L (𝓝[strip m] ((y : ℂ) * I)) (𝓝 (((-α y : ℝ) : ℂ) * I))) ∧
      ∀ y : ℝ, ∃ θ : ℝ, 0 < θ ∧ Tendsto (deriv fun w => -L w) (𝓝[strip m] (((0 : ℝ) : ℂ) + y * I)) (𝓝 (θ : ℂ)) := by
  obtain ⟨θ, θ', -, -, hθa, -, hθn, hθp, hlim, hdlim⟩ := left_edge hm hLd hLe hlt hper hinj hmod
  have up : ∀ w ∈ strip m, w + tau ∈ strip m := fun w hw => by
    show (w + tau).re ∈ Ioo 0 m; rw [add_re, tau_re, add_zero]; exact hw
  have dn : ∀ w ∈ strip m, w - tau ∈ strip m := fun w hw => by
    show (w - tau).re ∈ Ioo 0 m; rw [sub_re, tau_re, sub_zero]; exact hw
  have hne : (strip m).Nonempty := ⟨((m / 2 : ℝ) : ℂ), by show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m; rw [ofReal_re]; exact ⟨by linarith, by linarith⟩⟩
  -- one turn
  have hc : ContinuousOn (fun w => (L (w + tau) - L w).im) (strip m) :=
    continuous_im.comp_continuousOn ((hLd.continuousOn.comp (by fun_prop) up).sub hLd.continuousOn)
  have hj : ∀ w ∈ strip m, ∃ j : ℤ, L (w + tau) - L w = j * (2 * π * I) := fun w hw => by
    refine exp_eq_one_iff.1 ?_
    rw [exp_sub, hLe _ (up w hw), hLe w hw, hper w hw, div_self]
    rw [← hLe w hw]; exact exp_ne_zero _
  have hk := N79_2.const_of_two_pi (convex_strip m).isPreconnected hc fun w hw => by
    obtain ⟨j, e⟩ := hj w hw; exact ⟨j, by rw [e]; simp⟩
  have hturn : ∀ w ∈ strip m, L (w + tau) = L w - tau := fun w hw => by
    have s1 : Tendsto (fun w : ℂ => w + tau) (𝓝[strip m] (((0 : ℝ) : ℂ) * I)) (𝓝[strip m] (((0 + 2 * π : ℝ) : ℂ) * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall up⟩
      have := (show Continuous fun w : ℂ => w + tau by fun_prop).tendsto (((0 : ℝ) : ℂ) * I)
      rw [show ((0 : ℝ) : ℂ) * I + tau = ((0 + 2 * π : ℝ) : ℂ) * I by simp [tau]] at this
      exact this.mono_left nhdsWithin_le_nhds
    have s2 := (continuous_im.tendsto _).comp (((hlim (0 + 2 * π)).comp s1).sub (hlim 0))
    have := neBot_left hm 0
    have s3 := tendsto_nhds_unique (s2.congr' (eventually_nhdsWithin_of_forall fun v hv => hk v hv w hw)) tendsto_const_nhds
    rw [hθp] at s3
    obtain ⟨j, e⟩ := hj w hw
    have e2 : (L (w + tau) - L w).im = -(2 * π) := by rw [← s3]; simp
    rw [e] at e2
    have e3 : (j : ℝ) * (2 * π) = -(2 * π) := by simpa using e2
    have e4 : (j : ℝ) = -1 := by have := Real.two_pi_pos; field_simp at e3 ⊢; linarith
    have e5 : (j : ℂ) = -1 := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) e4
    rw [e5] at e
    have ht : tau = 2 * π * I := by simp [tau]
    linear_combination e + ht
  have hz : ∀ n : ℕ, ∀ w ∈ strip m, L (w + n * tau) = L w - n * tau := fun n => by
    induction n with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have e : w + ((n + 1 : ℕ) : ℂ) * tau = (w + tau) + n * tau := by push_cast; ring
      rw [e, ih _ (up w hw), hturn w hw]; push_cast; ring
  have T : TurnMap (strip m) (fun w => -L w) :=
    { op := isOpen_strip m
      cx := convex_strip m
      ne := hne
      up := up
      dn := dn
      dg := hLd.neg
      eq := fun w hw => by show -L (w + tau) = -L w + tau; rw [hturn w hw]; ring
      inj := fun x hx y hy e => by
        have e' : L x = L y := neg_injective e
        obtain ⟨j, e1⟩ := hinj x hx y hy (by rw [← hLe x hx, ← hLe y hy, e'])
        have e2 : y = x + j * tau := by rw [e1]; simp only [tau]; push_cast; ring
        have key : (j : ℂ) * tau = 0 := by
          rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
          · have := hz n x hx
            rw [e2] at e'; push_cast at e' ⊢; rw [this] at e'; linear_combination e'
          · have := hz n y hy
            have e3 : y + n * tau = x := by rw [e2]; push_cast; ring
            rw [e3] at this; push_cast; linear_combination e' - this
        rw [e2, key, add_zero] }
  refine ⟨T, ⟨fun y => -θ y, fun a b hab => neg_lt_neg (hθa hab), fun y => by simp only; rw [hθp]; ring, fun y => ?_⟩, fun y => ?_⟩
  · simp only [neg_neg]; exact hlim y
  · refine ⟨-θ' y, neg_pos.2 (hθn y), ?_⟩
    have e : (deriv fun w => -L w) = fun w => -deriv L w := funext fun w => deriv.fun_neg
    rw [e, ofReal_zero, zero_add]; push_cast; exact (hdlim y).neg

/-- The mirror image of the strip. -/
theorem TurnMap.mirror {m : ℝ} {g : ℂ → ℂ} (h : TurnMap (strip m) g) : TurnMap (strip m) fun w => -g (m - w) := by
  have hm : MapsTo (fun w : ℂ => (m : ℂ) - w) (strip m) (strip m) := fun w hw => by
    show ((m : ℂ) - w).re ∈ Ioo 0 m
    rw [sub_re, ofReal_re]; exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  refine ⟨h.op, h.cx, h.ne, h.up, h.dn, (h.dg.comp (by fun_prop) hm).neg, fun x hx y hy e => ?_, fun w hw => ?_⟩
  · have := h.inj (hm hx) (hm hy) (neg_injective e)
    exact sub_right_injective this
  · have := h.eq _ (h.dn _ (hm hw))
    rw [sub_add_cancel] at this
    show -g (m - (w + tau)) = -g (m - w) + tau
    rw [show (m : ℂ) - (w + tau) = m - w - tau by ring, this]; ring

end IGBlueprint.Lib.N80_5FinBnk
