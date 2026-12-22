import IGBlueprint.Lib.N24_3FinMap
import Mathlib.Analysis.Complex.BorelCaratheodory

/-! # Node 24.3: bounds and convergence of strip lifts

A holomorphic function on the strip with bounded imaginary part has bounded first and second
derivatives on narrower strips. Lifts of convergent collar maps converge up to the real line. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib

theorem norm_deriv_le_of_im {G : ℂ → ℂ} {z : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hd : DifferentiableOn ℂ G (ball z r)) (him : ∀ w ∈ ball z r, |(G w).im| ≤ M) : ‖deriv G z‖ ≤ 8*M/r := by
  have hs : ∀ v ∈ ball (0 : ℂ) r, z+v ∈ ball z r := fun v hv => by simpa using hv
  let k : ℂ → ℂ := fun v => -Complex.I*(G (z+v) - G z)
  have hkd : DifferentiableOn ℂ k (ball 0 r) :=
    ((hd.comp ((differentiable_const z).add differentiable_id).differentiableOn hs).sub_const _).const_mul _
  have hz : z ∈ ball z r := mem_ball_self hr
  have key : ∀ v : ℂ, ‖v‖ ≤ r/2 → ‖G (z+v) - G z‖ ≤ 8*M/r*‖v‖ := by
    intro v hv
    have hvr : v ∈ ball (0 : ℂ) r := by simp; linarith
    have h1 := Complex.borelCaratheodory_zero (f := k) (M := 2*M) (R := r) (z := v) (by positivity) hkd (fun w hw => by
      have h2 : (k w).re = (G (z+w)).im - (G z).im := by simp [k]
      show (k w).re ≤ 2*M
      rw [h2]
      linarith [abs_le.1 (him _ (hs w hw)),abs_le.1 (him z hz)]) hr hvr (by simp [k])
    have h3 : ‖k v‖ = ‖G (z+v) - G z‖ := by simp [k]
    rw [h3] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h4 : 0 ≤ M/r*‖v‖ := by positivity
    have h5 : M*‖v‖ = M/r*‖v‖*r := by field_simp
    have h6 := mul_le_mul_of_nonneg_left (show r/2 ≤ r-‖v‖ by linarith) h4
    have h7 : 8*M/r*‖v‖*(r-‖v‖) = 8*(M/r*‖v‖*(r-‖v‖)) := by ring
    rw [h7]; linarith
  refine norm_deriv_le_of_lip' (by positivity) ?_
  filter_upwards [closedBall_mem_nhds z (half_pos hr)] with w hw
  have := key (w-z) (by simpa [dist_eq_norm] using hw)
  simpa using this

theorem ball_sub_T {h r : ℝ} {z : ℂ} (hz : |z.im| + r ≤ h) : ball z r ⊆ T h := fun w hw => by
  have h1 : ‖w-z‖ < r := by simpa [dist_eq_norm] using hw
  have h2 := (Complex.abs_im_le_norm (w-z)).trans_lt h1
  rw [Complex.sub_im] at h2
  have h3 : |w.im| ≤ |w.im-z.im| + |z.im| := by simpa using abs_add_le (w.im-z.im) z.im
  show |w.im| < h
  linarith

section Bounds
variable {G : ℂ → ℂ} {h M : ℝ} (h0 : 0 < h) (hM : 0 < M) (hd : DifferentiableOn ℂ G (T h))
  (him : ∀ w ∈ T h, |(G w).im| ≤ M)
include h0 hM hd him

theorem strip_deriv {z : ℂ} (hz : z ∈ T (h/2)) : ‖deriv G z‖ ≤ 16*M/h := by
  have hz' : |z.im| < h/2 := hz
  have hs : ball z (h/2) ⊆ T h := ball_sub_T (by linarith)
  have h1 := norm_deriv_le_of_im (half_pos h0) hM (hd.mono hs) fun w hw => him w (hs hw)
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

theorem strip_deriv2 {z : ℂ} (hz : z ∈ T (h/4)) : ‖deriv (deriv G) z‖ ≤ 16*M/h/(h/8) := by
  have hz' : |z.im| < h/4 := hz
  have hs : closedBall z (h/8) ⊆ T (h/2) :=
    (closedBall_subset_ball (by linarith : h/8 < h/4)).trans (ball_sub_T (by linarith))
  have hs' : T (h/2) ⊆ T h := fun w hw => by have : |w.im| < h/2 := hw; show |w.im| < h; linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (((hd.deriv (isOpen_T h)).mono (hs.trans hs')).diffContOnCl_ball subset_rfl) fun w hw => ?_
  exact strip_deriv h0 hM hd him (hs (sphere_subset_closedBall hw))

theorem strip_lip {z w : ℂ} (hz : z ∈ T (h/2)) (hw : w ∈ T (h/2)) : ‖G w - G z‖ ≤ 16*M/h*‖w-z‖ := by
  have hs' : T (h/2) ⊆ T h := fun w hw => by have : |w.im| < h/2 := hw; show |w.im| < h; linarith
  exact (convex_T (h/2)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt ((isOpen_T h).mem_nhds (hs' hx))) (fun x hx => strip_deriv h0 hM hd him hx) hz hw

theorem strip_deriv_lip {z w : ℂ} (hz : z ∈ T (h/4)) (hw : w ∈ T (h/4)) :
    ‖deriv G w - deriv G z‖ ≤ 16*M/h/(h/8)*‖w-z‖ := by
  have hs' : T (h/4) ⊆ T h := fun w hw => by have : |w.im| < h/4 := hw; show |w.im| < h; linarith
  exact (convex_T (h/4)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd.deriv (isOpen_T h)).differentiableAt ((isOpen_T h).mem_nhds (hs' hx)))
    (fun x hx => strip_deriv2 h0 hM hd him hx) hz hw

end Bounds

theorem StripLift.im_le {L G : ℂ → ℂ} {κ : ℂ → ℝ} {h M : ℝ} (l : StripLift L κ h G) (hM : 0 ≤ M)
    (him : ∀ ζ ∈ S h, (G ζ).im ≤ M) : ∀ w ∈ T h, |(G w).im| ≤ M := by
  intro w hw
  have hw' : |w.im| < h := hw
  rcases lt_trichotomy w.im 0 with h1 | h1 | h1
  · have hc : conj w ∈ S h := ⟨by simpa using h1,by rw [abs_of_neg h1] at hw'; simpa using hw'⟩
    have h2 := l.symm w hw
    have h3 : (G w).im = -(G (conj w)).im := by rw [h2]; simp
    rw [h3,abs_neg,abs_of_pos (l.upper _ hc)]
    exact him _ hc
  · have hre : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [h1])
    have := l.real w.re
    rw [hre] at this
    rw [this,abs_zero]; exact hM
  · have hc : w ∈ S h := ⟨h1,by rwa [abs_of_pos h1] at hw'⟩
    rw [abs_of_pos (l.upper _ hc)]; exact him _ hc

/-- Convergence along all moving arguments and subsequences is locally uniform. -/
theorem tlu_of_seq {Fn : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ} {O : Set ℂ} (hF : ContinuousOn F₀ O)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w ∈ O, ∀ u : ℕ → ℂ, (∀ n, u n ∈ O) → Tendsto u atTop (𝓝 w) →
      Tendsto (fun n => Fn (φ n) (u n)) atTop (𝓝 (F₀ w))) : TendstoLocallyUniformlyOn Fn F₀ atTop O := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  by_contra! hn
  obtain ⟨ε,hε,x,hx,hx'⟩ := hn
  have hfr : ∀ k : ℕ, ∃ᶠ n in atTop, ∃ y ∈ O ∩ ball x (1/((k : ℝ)+1)), ε ≤ dist (F₀ y) (Fn n y) := fun k => by
    have := hx' (O ∩ ball x (1/((k : ℝ)+1))) (inter_mem_nhdsWithin O (ball_mem_nhds x (by positivity)))
    simpa only [Filter.not_eventually,not_forall,not_lt,exists_prop] using this
  obtain ⟨φ,hφ,hφ'⟩ := Filter.extraction_forall_of_frequently hfr
  choose y hy hyε using hφ'
  have hyx : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hy n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := h φ hφ x hx y (fun n => (hy n).1) hyx
  have h2 : Tendsto (fun n => F₀ (y n)) atTop (𝓝 (F₀ x)) :=
    (hF x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hyx,Eventually.of_forall fun n => (hy n).1⟩)
  have h3 := h2.dist h1
  rw [dist_self] at h3
  obtain ⟨n,hn⟩ := (h3.eventually (Iio_mem_nhds hε)).exists
  exact absurd (hyε n) (not_le.2 hn)

section Conv
variable {L G : ℕ → ℂ → ℂ} {κ : ℕ → ℂ → ℝ} {L₀ G₀ : ℂ → ℂ} {κ₀ : ℂ → ℝ} {h M : ℝ}
  (cn : ∀ n, CollarMap (L n) (κ n) h) (ln : ∀ n, StripLift (L n) (κ n) h (G n))
  (c : CollarMap L₀ κ₀ h) (l : StripLift L₀ κ₀ h G₀) (hM : 0 < M) (him : ∀ n, ∀ ζ ∈ S h, (G n ζ).im ≤ M)
  (hL : TendstoLocallyUniformlyOn L L₀ atTop (Col h)) (hκ : ∀ w ∈ Col h, Tendsto (fun n => κ n w) atTop (𝓝 (κ₀ w)))
include cn ln c l hL

theorem lift_deriv_tendsto {ζ : ℂ} (hζ : ζ ∈ S h) :
    Tendsto (fun n => deriv (G n) ζ) atTop (𝓝 (deriv G₀ ζ)) := by
  have hE := E_mem hζ
  have h1 := hL.tendsto_at hE
  have h2 := (hL.deriv (Eventually.of_forall fun n => (cn n).diff) (isOpen_Col h)).tendsto_at hE
  have hne : L₀ (E ζ) ≠ 0 := norm_pos_iff.1 (c.maps _ hE).1
  have hf : ∀ {L G : ℂ → ℂ} {κ : ℂ → ℝ}, CollarMap L κ h → StripLift L κ h G →
      deriv G ζ = deriv L (E ζ) * E ζ/L (E ζ) := fun c l => by
    rw [eq_div_iff (norm_pos_iff.1 (c.maps _ hE).1),mul_comm]
    exact lift_deriv c.diff (l.diff.mono S_sub_T) l.exp hζ
  simp only [hf (cn _) (ln _),hf c l]
  exact (h2.mul_const _).div h1 hne

include hM him hκ in
/-- **Convergence of strip lifts up to the real line.** -/
theorem lift_tendsto {ζ : ℂ} (hζ0 : 0 ≤ ζ.im) (hζ : ζ.im < h/2) {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 ζ)) :
    Tendsto (fun n => G n (z n)) atTop (𝓝 (G₀ ζ)) := by
  have h0 := c.pos
  have him' : ∀ n, ∀ w ∈ T h, |(G n w).im| ≤ M := fun n => (ln n).im_le hM.le (him n)
  have hS2T : ∀ y : ℝ, 0 < y → y < h → ((y : ℂ)*Complex.I) ∈ S h := fun y h1 h2 => by constructor <;> simpa
  set B := 16*M/h
  set B' := 16*M/h/(h/8)
  have hB' : 0 < B' := by positivity
  -- a height where the derivatives are in the right half plane along the vertical segment
  set p := (deriv G₀ 0).re
  have hp : 0 < p := by simpa using (l.dpos 0).1
  have hd0 : deriv G₀ 0 = (p : ℂ) := Complex.ext (by simp [p]) (by simpa using (l.dpos 0).2)
  have hcd : ContinuousAt (deriv G₀) 0 :=
    ((l.diff.deriv (isOpen_T h)).differentiableAt ((isOpen_T h).mem_nhds (by simp [T,h0]))).continuousAt
  obtain ⟨δ₁,hδ₁,hδ₁'⟩ := Metric.continuousAt_iff.1 hcd (p/4) (by positivity)
  obtain ⟨δ,hδ,hδ1,hδ2,hδ3⟩ : ∃ δ > 0, δ < δ₁ ∧ δ < h/4 ∧ B'*δ < p/4 := by
    refine ⟨min (min (δ₁/2) (h/8)) (p/8/B'),by positivity,?_,?_,?_⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    · have := mul_le_mul_of_nonneg_left (min_le_right (min (δ₁/2) (h/8)) (p/8/B')) hB'.le
      rw [mul_div_cancel₀ _ hB'.ne'] at this
      linarith
  set ζ₀ : ℂ := (δ : ℂ)*Complex.I
  have hζ₀ : ζ₀ ∈ S h := hS2T δ hδ (by linarith)
  have hseg : ∀ y ∈ Icc (0 : ℝ) δ, (y : ℂ)*Complex.I ∈ T (h/4) := fun y hy => by
    show |((y : ℂ)*Complex.I).im| < h/4
    simp [abs_of_nonneg hy.1]; linarith [hy.2]
  have hlim₀ : ∀ y ∈ Icc (0 : ℝ) δ, ‖deriv G₀ ((y : ℂ)*Complex.I) - p‖ < p/4 := fun y hy => by
    have := hδ₁' (x := (y : ℂ)*Complex.I) (by simp [abs_of_nonneg hy.1]; linarith [hy.2])
    rwa [hd0,dist_eq_norm] at this
  have hlimn : ∀ᶠ n in atTop, ∀ y ∈ Icc (0 : ℝ) δ, 0 < (deriv (G n) ((y : ℂ)*Complex.I)).re := by
    filter_upwards [Metric.tendsto_nhds.1 (lift_deriv_tendsto cn ln c l hL hζ₀) (p/4) (by positivity)] with n hn y hy
    have h1 := strip_deriv_lip h0 hM (ln n).diff (him' n) (hseg δ ⟨hδ.le,le_rfl⟩) (hseg y hy)
    have h2 : ‖(y : ℂ)*Complex.I - ζ₀‖ ≤ δ := by
      rw [← sub_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hy.1,hy.2]
    have h3 : ‖deriv (G n) ((y : ℂ)*Complex.I) - deriv (G n) ζ₀‖ ≤ B'*δ := h1.trans (mul_le_mul_of_nonneg_left h2 hB'.le)
    have h4 : ‖deriv G₀ ζ₀ - p‖ < p/4 := hlim₀ δ ⟨hδ.le,le_rfl⟩
    rw [dist_eq_norm] at hn
    have h5 : ‖deriv (G n) ((y : ℂ)*Complex.I) - p‖ < p := by
      calc _ = ‖(deriv (G n) ((y : ℂ)*Complex.I) - deriv (G n) ζ₀) + (deriv (G n) ζ₀ - deriv G₀ ζ₀) +
          (deriv G₀ ζ₀ - p)‖ := by congr 1; ring
        _ ≤ _ := norm_add₃_le
        _ < p := by linarith
    have h6 := (Complex.abs_re_le_norm _).trans_lt h5
    rw [Complex.sub_re,Complex.ofReal_re,abs_lt] at h6
    linarith [h6.1]
  -- the logarithm of the derivative is the principal one on the segment
  have hlog : ∀ {L G : ℂ → ℂ} {κ : ℂ → ℝ}, StripLift L κ h G →
      (∀ y ∈ Icc (0 : ℝ) δ, 0 < (deriv G ((y : ℂ)*Complex.I)).re) →
      (G ζ₀).re = κ (E ζ₀) + (Complex.log (deriv G ζ₀)).im := by
    intro L G κ l hre
    obtain ⟨A,hAd,hAe,hAr,hAκ⟩ := l.branch
    have hT : ∀ y ∈ Icc (0 : ℝ) δ, (y : ℂ)*Complex.I ∈ T h := fun y hy => by
      have : |((y : ℂ)*Complex.I).im| < h/4 := hseg y hy
      show _ < h; linarith
    have hc1 : ContinuousOn (fun y : ℝ => (y : ℂ)*Complex.I) (Icc 0 δ) := by fun_prop
    have h1 := eqOn_of_exp (S := Icc (0 : ℝ) δ) (a := fun y => A ((y : ℂ)*Complex.I))
      (b := fun y => Complex.log (deriv G ((y : ℂ)*Complex.I))) isPreconnected_Icc (hAd.continuousOn.comp hc1 hT)
      (((l.diff.deriv (isOpen_T h)).continuousOn.comp hc1 hT).clog fun y hy => Or.inl (hre y hy))
      (fun y hy => by
        have hne : deriv G ((y : ℂ)*Complex.I) ≠ 0 := fun h => by
          have := hre y hy; rw [h] at this; simp at this
        rw [hAe _ (hT y hy),Complex.exp_log hne]) (left_mem_Icc.2 hδ.le) (by
        have h2 : (A 0).im = 0 := by simpa using hAr 0
        have h3 : 0 < (deriv G 0).re := by simpa using (l.dpos 0).1
        have h4 : (deriv G 0).im = 0 := by simpa using (l.dpos 0).2
        have h5 := hAe 0 (by simp [T,h0])
        have h6 : deriv G 0 = ((deriv G 0).re : ℂ) := Complex.ext (by simp) (by simp [h4])
        have h7 : A 0 = ((A 0).re : ℂ) := Complex.ext (by simp) (by simp [h2])
        simp only [Complex.ofReal_zero,zero_mul]
        rw [← h5,h7,← Complex.ofReal_exp,← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp])
    have h2 := hAκ ζ₀ hζ₀
    have h3 : A ζ₀ = Complex.log (deriv G ζ₀) := h1 (right_mem_Icc.2 hδ.le)
    rw [h2,h3]
    simp [ζ₀]
  have hbase : Tendsto (fun n => G n ζ₀) atTop (𝓝 (G₀ ζ₀)) := by
    have hdlim := lift_deriv_tendsto cn ln c l hL hζ₀
    have hpos₀ : ∀ y ∈ Icc (0 : ℝ) δ, 0 < (deriv G₀ ((y : ℂ)*Complex.I)).re := fun y hy => by
      have h6 := (Complex.abs_re_le_norm _).trans_lt (hlim₀ y hy)
      rw [Complex.sub_re,Complex.ofReal_re,abs_lt] at h6
      linarith [h6.1]
    have hre : Tendsto (fun n => (G n ζ₀).re) atTop (𝓝 (G₀ ζ₀).re) := by
      rw [hlog l hpos₀]
      refine Tendsto.congr' (f₁ := fun n => κ n (E ζ₀) + (Complex.log (deriv (G n) ζ₀)).im) ?_ ?_
      · filter_upwards [hlimn] with n hn using (hlog (ln n) hn).symm
      · exact (hκ _ (E_mem hζ₀)).add ((Complex.continuous_im.tendsto _).comp
          ((continuousAt_clog (Or.inl (hpos₀ δ ⟨hδ.le,le_rfl⟩))).tendsto.comp hdlim))
    have hi : Tendsto (fun n => (G n ζ₀).im) atTop (𝓝 (G₀ ζ₀).im) := by
      have hf : ∀ {L G : ℂ → ℂ} {κ : ℂ → ℝ}, StripLift L κ h G → (G ζ₀).im = -Real.log ‖L (E ζ₀)‖ := fun l => by
        rw [← l.exp ζ₀ hζ₀,norm_E,Real.log_exp,neg_neg]
      rw [hf l]
      simp only [hf (ln _)]
      exact ((Real.continuousAt_log (c.maps _ (E_mem hζ₀)).1.ne').tendsto.comp (hL.tendsto_at (E_mem hζ₀)).norm).neg
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I)
    simpa only [Function.comp_def,Complex.re_add_im] using h1
  -- interior points by integration of the derivative
  have hS2 : ∀ w : ℂ, 0 < w.im → w.im < h/2 → Tendsto (fun n => G n w) atTop (𝓝 (G₀ w)) := by
    intro w hw0 hw
    have hsub : ∀ t ∈ Icc (0 : ℝ) 1, ζ₀ + t*(w-ζ₀) ∈ S h ∧ ζ₀ + t*(w-ζ₀) ∈ T (h/2) := fun t ht => by
      have h1 : (ζ₀ + t*(w-ζ₀)).im = (1-t)*δ + t*w.im := by simp [ζ₀]; ring
      have h2 : 0 < (1-t)*δ + t*w.im := by
        rcases ht.1.eq_or_lt with h3 | h3
        · rw [← h3]; simpa using hδ
        · have := mul_nonneg (sub_nonneg.2 ht.2) hδ.le; have := mul_pos h3 hw0; linarith
      have h3 : (1-t)*δ + t*w.im < h/2 := by
        have : max δ w.im < h/2 := max_lt (by linarith) hw
        calc _ ≤ (1-t)*max δ w.im + t*max δ w.im := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 ht.2))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
          _ < h/2 := by linarith
      refine ⟨⟨h1 ▸ h2,by rw [h1]; linarith⟩,?_⟩
      show |(ζ₀ + t*(w-ζ₀)).im| < h/2
      rw [h1,abs_of_pos h2]; exact h3
    have hint : ∀ {L G : ℂ → ℂ} {κ : ℂ → ℝ}, StripLift L κ h G →
        G w = G ζ₀ + ∫ t in (0 : ℝ)..1, deriv G (ζ₀ + t*(w-ζ₀))*(w-ζ₀) := by
      intro L G κ l
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (ζ₀ + t*(w-ζ₀)))
          (deriv G (ζ₀ + t*(w-ζ₀))*(w-ζ₀)) t := fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have h1 := (l.diff.differentiableAt ((isOpen_T h).mem_nhds (S_sub_T (hsub t ht).1))).hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => ζ₀ + t*(w-ζ₀)) (w-ζ₀) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w-ζ₀)).const_add ζ₀
        exact h1.comp_of_eq t h2 rfl
      have hc : ContinuousOn (fun t : ℝ => deriv G (ζ₀ + t*(w-ζ₀))*(w-ζ₀)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact ((l.diff.deriv (isOpen_T h)).continuousOn.comp (by fun_prop) fun t ht => S_sub_T (hsub t ht).1).mul
          continuousOn_const
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      rw [h1]; simp
    have hI := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := MeasureTheory.volume)
      (a := 0) (b := 1) (l := atTop) (F := fun n (t : ℝ) => deriv (G n) (ζ₀ + t*(w-ζ₀))*(w-ζ₀))
      (f := fun t : ℝ => deriv G₀ (ζ₀ + t*(w-ζ₀))*(w-ζ₀)) (fun _ => B*‖w-ζ₀‖)
      (Eventually.of_forall fun n => by
        have hc : ContinuousOn (fun t : ℝ => deriv (G n) (ζ₀ + t*(w-ζ₀))*(w-ζ₀)) (Icc 0 1) :=
          (((ln n).diff.deriv (isOpen_T h)).continuousOn.comp (by fun_prop) fun t ht => S_sub_T (hsub t ht).1).mul
            continuousOn_const
        rw [uIoc_of_le zero_le_one]
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall fun n => Eventually.of_forall fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (strip_deriv h0 hM (ln n).diff (him' n)
          (hsub t (Ioc_subset_Icc_self ht)).2) (norm_nonneg _))
      intervalIntegrable_const
      (Eventually.of_forall fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        exact (lift_deriv_tendsto cn ln c l hL (hsub t (Ioc_subset_Icc_self ht)).1).mul_const _)
    rw [hint l]
    simp only [hint (ln _)]
    exact hbase.add hI
  -- up to the real line by the Lipschitz bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB : 0 < B := by positivity
  have hc₀ : ContinuousAt G₀ ζ := (l.diff.differentiableAt ((isOpen_T h).mem_nhds (by
    show |ζ.im| < h; rw [abs_of_nonneg hζ0]; linarith))).continuousAt
  obtain ⟨η₁,hη₁,hη₁'⟩ := Metric.continuousAt_iff.1 hc₀ (ε/4) (by positivity)
  obtain ⟨η,hη,hη1,hη2,hη3⟩ : ∃ η > 0, η < η₁ ∧ ζ.im + η < h/2 ∧ B*(2*η) < ε/4 := by
    refine ⟨min (min (η₁/2) ((h/2-ζ.im)/2)) (ε/16/B),by have := sub_pos.2 hζ; positivity,?_,?_,?_⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · have := (min_le_left (min (η₁/2) ((h/2-ζ.im)/2)) (ε/16/B)).trans (min_le_right _ _)
      linarith
    · have := mul_le_mul_of_nonneg_left (min_le_right (min (η₁/2) ((h/2-ζ.im)/2)) (ε/16/B)) hB.le
      rw [mul_div_cancel₀ _ hB.ne'] at this
      linarith
  set w : ℂ := ζ + (η : ℂ)*Complex.I
  have hwim : w.im = ζ.im + η := by simp [w]
  have hwT : w ∈ T (h/2) := by show |w.im| < h/2; rw [hwim,abs_of_pos (by linarith)]; exact hη2
  have hwd : dist w ζ = η := by simp [w,dist_eq_norm,abs_of_pos hη]
  have hzT : ∀ᶠ n in atTop, z n ∈ T (h/2) := hz.eventually ((isOpen_T _).mem_nhds (by
    show |ζ.im| < h/2; rwa [abs_of_nonneg hζ0]))
  filter_upwards [hzT,Metric.tendsto_nhds.1 hz η hη,
    Metric.tendsto_nhds.1 (hS2 w (by rw [hwim]; linarith) (by rw [hwim]; exact hη2)) (ε/4) (by positivity)]
    with n hn1 hn2 hn3
  have h1 := strip_lip h0 hM (ln n).diff (him' n) hwT hn1
  have h2 : ‖z n - w‖ ≤ 2*η := by
    rw [← dist_eq_norm]
    have := dist_triangle_right (z n) w ζ
    linarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hB.le)
  rw [← dist_eq_norm] at h3
  have h4 := hη₁' (hwd ▸ hη1)
  have h5 := dist_triangle4 (G n (z n)) (G n w) (G₀ w) (G₀ ζ)
  linarith

end Conv

end IGBlueprint.Lib.N24_3Fin
