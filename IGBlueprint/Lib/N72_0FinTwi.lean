import IGBlueprint.Lib.N72_0FinStr
import IGBlueprint.Lib.N24_3FinBank
import IGBlueprint.Lib.N77_3FinChart

/-!
# Node 72.0: the logarithm of a chart at the source

`Twist U f a ℓ`: `ℓ` is a logarithm of `f z / z`; its sheet is the one of the argument `a` of the inverse derivative. `gap` compares it with
the exterior logarithms of a hull and of its image, and with the lift `Lam` of the image map of the circle. It is a multiple of `2πi`
(`gap_exp`), it does not change along converging hulls (`gap_tendsto`), and it is `0` for the trace of a ray (`gap_trace`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- A logarithm of `f z / z` on the sheet of `a`. -/
structure Twist (U : Set ℂ) (f : ℂ → ℂ) (a : ℂ → ℝ) (ℓ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ℓ U
  exp : ∀ z ∈ U, z * Complex.exp (ℓ z) = f z
  zero : (ℓ 0).im = -a 0

def gap (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (ℓ : ℂ → ℂ) (K : Set ℂ) (ζ : ℂ) : ℂ :=
  -logD (denQ (f '' K)) (LL f K (E ζ)) + logD (denQ K) (E ζ) - ℓ (F K (E ζ)) + ((capOf (f '' K) - capOf K : ℝ) : ℂ) -
    Complex.I * (Lam f a h K ζ - ζ)

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ} (cl : Collar U C O h)
  {ℓ : ℂ → ℂ} (t : Twist U f a ℓ)

theorem denQ_eq {K : Set ℂ} (h : Hull K) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    denQ K w = Real.exp (capOf K) * ((F K w)⁻¹/w) := by
  rw [denQ, dslope_of_ne _ hw.2, slope_def_field, h.R_zero, sub_zero, sub_zero, h.R_eq hw]

include c cl t

section One
variable {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C)
include hK hKC

theorem gap_exp {ζ : ℂ} (hζ : ζ ∈ S h) : Complex.exp (gap f a h ℓ K ζ) = 1 := by
  have hw := E_mem hζ
  have hp := Col_sub hw
  have hK' := c.hull hK (cl.KU hKC)
  have hz := cl.memU hK hKC hw
  have hL := LL_mem c cl hK hKC hw
  have hF := F_LL c cl hK hKC hw
  have q3 := (logD_spec hK'.denQ_props).2.2 _ hL.1
  have q3' := (logD_spec hK.denQ_props).2.2 _ hp.1
  rw [denQ_eq hK' hL, hF] at q3
  rw [denQ_eq hK hp] at q3'
  have hz0 := hK.F_ne hp
  have hfz := t.exp _ hz
  have hfz0 : f (F K (E ζ)) ≠ 0 := by rw [← hfz]; exact mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have e1 : Complex.exp (Complex.I * (Lam f a h K ζ - ζ)) = LL f K (E ζ) / E ζ := by
    rw [mul_sub, Complex.exp_sub, ← (Lam_spec c cl hK hKC (a := a)).exp ζ hζ, mul_comm, mul_comm Complex.I ζ]; rfl
  have e2 : ((capOf (f '' K) - capOf K : ℝ) : ℂ) = (capOf (f '' K) : ℂ) - capOf K := by push_cast; ring
  have w0 := hp.2
  have w0' := hL.2
  have c0 : (Real.exp (capOf K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have c0' : (Real.exp (capOf (f '' K)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  unfold gap
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_neg, q3, q3', e1, e2, Complex.exp_sub,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← hfz]
  have := Complex.exp_ne_zero (ℓ (F K (E ζ)))
  have w1 : E ζ ≠ 0 := w0
  have w1' : LL f K (E ζ) ≠ 0 := w0'
  field_simp

theorem gap_cont : ContinuousOn (gap f a h ℓ K) (S h) := by
  have hK' := c.hull hK (cl.KU hKC)
  have hE : ContinuousOn E (S h) := E_cont.continuousOn
  have h1 : ContinuousOn (fun ζ => LL f K (E ζ)) (S h) := (LL_diff c cl hK hKC).continuousOn.comp hE fun _ hζ => E_mem hζ
  have h2 := (logD_spec hK'.denQ_props).1.continuousOn.comp h1 fun ζ hζ => (LL_mem c cl hK hKC (E_mem hζ)).1
  have h3 := (logD_spec hK.denQ_props).1.continuousOn.comp hE fun ζ hζ => (Col_sub (E_mem hζ)).1
  have h4 : ContinuousOn (fun ζ => ℓ (F K (E ζ))) (S h) := t.diff.continuousOn.comp
    (hK.F_diff.continuousOn.comp hE fun ζ hζ => Col_sub (E_mem hζ)) fun ζ hζ => cl.memU hK hKC (E_mem hζ)
  have h5 := (Lam_spec c cl hK hKC (a := a)).diff.continuousOn.mono S_sub_T
  exact (((h2.neg.add h3).sub h4).add continuousOn_const).sub (continuousOn_const.mul (h5.sub continuousOn_id))

theorem gap_const {ζ ζ' : ℂ} (hζ : ζ ∈ S h) (hζ' : ζ' ∈ S h) : gap f a h ℓ K ζ = gap f a h ℓ K ζ' :=
  eqOn_of_exp (convex_S h).isPreconnected (gap_cont c cl t hK hKC) (continuousOn_const (c := gap f a h ℓ K ζ'))
    (fun x hx => by rw [gap_exp c cl t hK hKC hx, gap_exp c cl t hK hKC hζ']) hζ' rfl hζ

end One

/-- The gap is continuous along converging hulls. -/
theorem gap_tendsto {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK : ∀ n, Hull (K n)) (hKC : ∀ n, K n ⊆ C) (h₀ : Hull K₀) (h₀C : K₀ ⊆ C)
    (hc : HConv K K₀) {ζ : ℂ} (hζ : ζ ∈ S (h/2)) :
    Tendsto (fun n => gap f a h ℓ (K n) ζ) atTop (𝓝 (gap f a h ℓ K₀ ζ)) := by
  have hζ' : ζ ∈ S h := ⟨hζ.1, hζ.2.trans (half_lt_self cl.pos)⟩
  have hw := E_mem hζ'
  have hK' := fun n => c.hull (hK n) (cl.KU (hKC n))
  have h₀' := c.hull h₀ (cl.KU h₀C)
  have hc' := image_hconv c cl hKC h₀C hc
  have k1 := log_tendsto (denQ_tendsto hK' h₀' hc') (fun n => (hK' n).denQ_props.1.continuousOn)
    (fun n => (logD_spec (hK' n).denQ_props).1.continuousOn) (logD_spec h₀'.denQ_props).1.continuousOn
    (fun n => (logD_spec (hK' n).denQ_props).2.1) (logD_spec h₀'.denQ_props).2.1
    (fun n => (logD_spec (hK' n).denQ_props).2.2) (logD_spec h₀'.denQ_props).2.2 (LL_mem c cl h₀ h₀C hw).1
    (LL_tendsto c cl hK hKC h₀ h₀C hc hw tendsto_const_nhds)
  have k2 := log_tendsto (denQ_tendsto hK h₀ hc) (fun n => (hK n).denQ_props.1.continuousOn)
    (fun n => (logD_spec (hK n).denQ_props).1.continuousOn) (logD_spec h₀.denQ_props).1.continuousOn
    (fun n => (logD_spec (hK n).denQ_props).2.1) (logD_spec h₀.denQ_props).2.1
    (fun n => (logD_spec (hK n).denQ_props).2.2) (logD_spec h₀.denQ_props).2.2 (Col_sub hw).1 tendsto_const_nhds
  have hU := cl.memU h₀ h₀C hw
  have k3 := (t.diff.continuousOn.continuousAt (c.oU.mem_nhds hU)).tendsto.comp
    (F_tendsto hK h₀ hc (Col_sub hw) (tendsto_const_nhds (x := E ζ)))
  have k4 := (Complex.continuous_ofReal.tendsto _).comp ((capOf_tendsto hK' h₀' hc').sub (capOf_tendsto hK h₀ hc))
  have k5 := Lam_tendsto c cl hK hKC h₀ h₀C hc hζ.1.le hζ.2 (tendsto_const_nhds (x := ζ)) (a := a)
  exact (((k1.neg.add k2).sub k3).add k4).sub ((k5.sub_const ζ).const_mul Complex.I)

omit cl in
/-- Small disks have star shaped images. -/
theorem exists_star : ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < δ → closedBall (0 : ℂ) ρ ⊆ U ∧ Star (f '' closedBall 0 ρ) ∧
    ∀ z ∈ closedBall (0 : ℂ) ρ, |a (f z) + (ℓ z).im| < π/4 := by
  have hV := c.oV.mem_nhds c.zV
  have hgd := c.gd
  have hk : ContinuousAt (dslope g 0) 0 := continuousAt_dslope_same.2 (hgd.differentiableAt hV)
  have hg' : ContinuousAt (deriv g) 0 := (hgd.deriv c.oV).continuousOn.continuousAt hV
  have h1 : ContinuousAt (fun w => (conj (dslope g 0 w) * deriv g w).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp hk).mul hg')
  have h2 : 0 < (conj (dslope g 0 0) * deriv g 0).re := by
    rw [dslope_same, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (c.symm.deriv_f_ne c.zV)
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (h1.eventually (lt_mem_nhds h2)))
  have hU := c.oU.mem_nhds c.zU
  have hfc : ContinuousAt f 0 := c.fd.continuousOn.continuousAt hU
  have h3 : ContinuousAt (fun z => a (f z) + (ℓ z).im) 0 := by
    refine ContinuousAt.add (ContinuousAt.comp (g := a) ?_ hfc)
      (Complex.continuous_im.continuousAt.comp (t.diff.continuousOn.continuousAt hU))
    rw [c.f0]; exact c.acont.continuousAt hV
  have h4 : |a (f 0) + (ℓ 0).im| < π/4 := by
    rw [c.f0, t.zero, add_neg_cancel, abs_zero]; have := Real.pi_pos; linarith
  have h5 : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ ball (0 : ℂ) δ₁ := hfc.eventually (by rw [c.f0]; exact ball_mem_nhds _ hδ₁)
  obtain ⟨δ, hδ, hb'⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hU h5) (h3.abs.eventually (gt_mem_nhds h4)))
  refine ⟨δ, hδ, fun ρ hρ hρδ => ?_⟩
  have hB : closedBall (0 : ℂ) ρ ⊆ ball 0 δ := closedBall_subset_ball hρδ
  refine ⟨fun z hz => (hb' (hB hz)).1.1, ?_, fun z hz => (hb' (hB hz)).2⟩
  rintro _ ⟨z, hz, rfl⟩ s hs
  have hzU := (hb' (hB hz)).1.1
  have hx : f z ∈ ball (0 : ℂ) δ₁ := (hb' (hB hz)).1.2
  set x := f z
  have hsx : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * x ∈ ball (0 : ℂ) δ₁ := fun s hs => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hx
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => ‖g (s * x)‖ ^ 2)
      (2 * inner ℝ (g (s * x)) (deriv g (s * x) * x)) s := fun s hs => by
    have h6 : HasDerivAt (fun u : ℂ => u * x) x (s : ℂ) := by simpa using (hasDerivAt_id (s : ℂ)).mul_const x
    exact ((HasDerivAt.comp (h := fun u : ℂ => u * x) (h₂ := g) (s : ℂ) (c.gderiv (hb (hsx s hs)).1) h6).comp_ofReal).norm_sq
  have hmono : MonotoneOn (fun s : ℝ => ‖g (s * x)‖ ^ 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    rw [(hder s hs').deriv, Complex.inner]
    set w := (s : ℂ) * x
    have hk' : g w = w * dslope g 0 w := by
      have := sub_smul_dslope g 0 w
      rw [c.g0, sub_zero, sub_zero, smul_eq_mul] at this
      exact this.symm
    have h7 : 0 < (conj (dslope g 0 w) * deriv g w).re := (hb (hsx s hs')).2
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
    have e : deriv g w * x * conj (g w) = ((s * ‖x‖ ^ 2 : ℝ) : ℂ) * (conj (dslope g 0 w) * deriv g w) := by
      rw [hk', map_mul]
      have e1 : conj w = s * conj x := by rw [map_mul, Complex.conj_ofReal]
      have e2 : x * conj x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e1, Complex.ofReal_mul, ← e2]; ring
    rw [e, Complex.re_ofReal_mul]
    have := hs.1
    positivity
  have h8 := hmono hs (right_mem_Icc.2 zero_le_one) hs.2
  simp only [Complex.ofReal_one, one_mul] at h8
  have h9 : g x = z := c.gf hzU
  rw [h9] at h8
  have h10 := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h8
  exact ⟨g (s * x), by rw [mem_closedBall_zero_iff] at hz ⊢; exact h10.trans hz, c.fg (hb (hsx s hs)).1⟩

end IGBlueprint.Lib.N72_0Fin.Cov
