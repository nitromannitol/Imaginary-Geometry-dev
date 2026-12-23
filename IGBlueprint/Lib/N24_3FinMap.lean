import IGBlueprint.Lib.N24_3FinLift

/-! # Node 24.3: the image of a hull read in the collars

For a hull `K` in a level `C` of the domain, `LL f K = J (f K) ∘ f ∘ F K` is a collar map with
continuous argument `kap f a K ∘ F K`, on a collar independent of `K`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-! ### The angle correction as a harmonic function -/

def turnC (K : Set ℂ) (z : ℂ) : ℂ := logD (denL K) (J K z) - 2*logD (denQ K) (J K z)

theorem turn_eq_im (K : Set ℂ) (z : ℂ) : turn K z = (turnC K z).im := by simp [turn,turnD,turnC]

theorem Hull.turnC_diff {K : Set ℂ} (h : Hull K) : DifferentiableOn ℂ (turnC K) (ext K) := by
  have hm : MapsTo (J K) (ext K) (ball 0 1) := fun z hz => (h.J_mem hz).1
  exact ((logD_spec h.denL_props).1.comp h.J_diff hm).sub
    (((logD_spec h.denQ_props).1.comp h.J_diff hm).const_mul 2)

theorem Hull.turn_harmonic {K : Set ℂ} (h : Hull K) : Harmonic (ext K) (turn K) := fun z hz => by
  have h1 := (h.turnC_diff.analyticAt (h.isOpen_ext.mem_nhds hz)).harmonicAt_im
  have h2 : turn K = fun z => (turnC K z).im := funext (turn_eq_im K)
  rw [h2]; exact h1

theorem Hull.turn_cont {K : Set ℂ} (h : Hull K) : ContinuousOn (turn K) (ext K) := by
  have h2 : turn K = fun z => (turnC K z).im := funext (turn_eq_im K)
  rw [h2]
  exact Complex.continuous_im.comp_continuousOn h.turnC_diff.continuousOn

theorem Hull.J_tendsto_inf {K : Set ℂ} (h : Hull K) : Tendsto (J K) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨e,he⟩ := h.exists_ray
  obtain ⟨h1,h2,h3⟩ := Hull.ray_eq he
  have := N21_3.tendsto_jCoord (e := e) (s := capOf K) (by rw [he,h1]; exact h.spec)
  rwa [h3] at this

/-- `turn` is a continuous argument of `-w² F'(w)`. -/
theorem Hull.turn_rel {K : Set ℂ} (h : Hull K) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    ∃ r : ℝ, 0 < r ∧ -w^2 * deriv (F K) w = r * E (turn K (F K w)) := by
  have hw1 : w ∈ ball (0 : ℂ) 1 := hw.1
  have hw0 : w ≠ 0 := hw.2
  have hR := h.R_eq hw
  have hF := h.F_ne hw
  have hFd : HasDerivAt (F K) (deriv (F K) w) w :=
    (h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hw)).hasDerivAt
  have hRd : deriv (R K) w = -deriv (F K) w/(F K w)^2 := by
    have h1 : R K =ᶠ[𝓝 w] fun v => (F K v)⁻¹ :=
      eventuallyEq_of_mem (N21_3.isOpen_puncDisc.mem_nhds hw) fun v hv => h.R_eq hv
    exact ((hFd.inv hF).congr_of_eventuallyEq h1).deriv
  obtain ⟨-,-,hL⟩ := logD_spec h.denL_props
  obtain ⟨-,-,hQ⟩ := logD_spec h.denQ_props
  set c : ℂ := (Real.exp (capOf K) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hLw : Complex.exp (logD (denL K) w) = c * (-deriv (F K) w/(F K w)^2) := by rw [hL w hw1,denL,hRd]
  have hQw : Complex.exp (logD (denQ K) w) = c * ((F K w)⁻¹/w) := by
    rw [hQ w hw1,denQ,dslope_of_ne _ hw0,slope_def_field,h.R_zero,sub_zero,sub_zero,hR]
  have hT : turnC K (F K w) = logD (denL K) w - 2*logD (denQ K) w := by rw [turnC,h.J_F hw]
  have hexp : Complex.exp (turnC K (F K w)) = c⁻¹ * (-w^2 * deriv (F K) w) := by
    rw [hT,Complex.exp_sub,hLw,show (2 : ℂ)*logD (denQ K) w = logD (denQ K) w + logD (denQ K) w by ring,
      Complex.exp_add,hQw]
    field_simp
  refine ⟨Real.exp (capOf K) * Real.exp (turnC K (F K w)).re,by positivity,?_⟩
  have h2 : Complex.exp (turnC K (F K w)) = Real.exp (turnC K (F K w)).re * E (turn K (F K w)) := by
    rw [turn_eq_im]
    conv_lhs => rw [← Complex.re_add_im (turnC K (F K w)),Complex.exp_add,← Complex.ofReal_exp]
    rfl
  rw [Complex.ofReal_mul,mul_assoc,← h2,hexp,mul_inv_cancel_left₀ hc]

/-! ### The collar map of a chart -/

def LL (f : ℂ → ℂ) (K : Set ℂ) (w : ℂ) : ℂ := J (f '' K) (f (F K w))
def kap (f : ℂ → ℂ) (a : ℂ → ℝ) (K : Set ℂ) (z : ℂ) : ℝ := turn (f '' K) (f z) - turn K z + a (f z)

/-- A common collar for all hulls in one level. -/
structure Collar (U C O : Set ℂ) (h : ℝ) : Prop where
  level : Level U C
  open_ : IsOpen O
  relc : ∃ B, IsCompact B ∧ O ⊆ B ∧ B ⊆ U
  C_sub : C ⊆ O
  pos : 0 < h
  le : h ≤ 1
  mem : ∀ K, Hull K → K ⊆ C → ∀ w : ℂ, Real.exp (-h) < ‖w‖ → ‖w‖ ≤ 1 → F K w ∈ O

theorem Collar.sub {U C O : Set ℂ} {h : ℝ} (c : Collar U C O h) : O ⊆ U := by
  obtain ⟨B,-,h1,h2⟩ := c.relc
  exact h1.trans h2

theorem Level.exists_collar' {U C O B : Set ℂ} (hC : Level U C) (hO : IsOpen O) (hB : IsCompact B) (hOB : O ⊆ B)
    (hBU : B ⊆ U) (hCO : C ⊆ O) : ∃ h, Collar U C O h := by
  obtain ⟨ρ,hρ1,hρ0,hρ⟩ := exists_collar hC.hull hC.full hO hCO
  refine ⟨min 1 (-Real.log ρ),hC,hO,⟨B,hB,hOB,hBU⟩,hCO,lt_min one_pos (neg_pos.2 (Real.log_neg hρ0 hρ1)),min_le_left _ _,
    fun K hK hs w hw hw1 => hρ K hK hs w (lt_of_le_of_lt ?_ hw) hw1⟩
  rw [← Real.exp_log hρ0]
  refine Real.exp_le_exp.2 ?_
  rw [Real.log_exp]
  linarith [min_le_right (1 : ℝ) (-Real.log ρ)]

theorem Collar.mono {U C O : Set ℂ} {h h' : ℝ} (c : Collar U C O h) (h0 : 0 < h') (hh : h' ≤ h) : Collar U C O h' :=
  ⟨c.level,c.open_,c.relc,c.C_sub,h0,hh.trans c.le,fun K hK hs w hw hw1 =>
    c.mem K hK hs w ((Real.exp_le_exp.2 (neg_le_neg hh)).trans_lt hw) hw1⟩

theorem Col_sub {h : ℝ} : Col h ⊆ (puncDisc : Set ℂ) := fun _ hw =>
  mem_punc.2 ⟨hw.2,norm_pos_iff.1 ((Real.exp_pos _).trans hw.1)⟩

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ} (cl : Collar U C O h)
  {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C)
include c cl hK hKC

omit c in
theorem Collar.memU {w : ℂ} (hw : w ∈ Col h) : F K w ∈ U := cl.sub (cl.mem K hK hKC w hw.1 hw.2.le)

omit c hK in
theorem Collar.KU : K ⊆ U := hKC.trans cl.level.sub

theorem image_mem {w : ℂ} (hw : w ∈ Col h) : f (F K w) ∈ ext (f '' K) :=
  (c.ext_iff hK (cl.KU hKC) (cl.memU hK hKC hw)).2 (hK.F_mem (Col_sub hw))

theorem F_LL {w : ℂ} (hw : w ∈ Col h) : F (f '' K) (LL f K w) = f (F K w) :=
  (c.hull hK (cl.KU hKC)).F_J (image_mem c cl hK hKC hw)

theorem LL_mem {w : ℂ} (hw : w ∈ Col h) : LL f K w ∈ (puncDisc : Set ℂ) :=
  (c.hull hK (cl.KU hKC)).J_mem (image_mem c cl hK hKC hw)

theorem LL_diff : DifferentiableOn ℂ (LL f K) (Col h) :=
  (c.hull hK (cl.KU hKC)).J_diff.comp ((c.fd).comp (hK.F_diff.mono Col_sub) fun _ hw => cl.memU hK hKC hw)
    fun _ hw => image_mem c cl hK hKC hw

theorem LL_inj : InjOn (LL f K) (Col h) := fun u hu v hv he => by
  have h1 := congrArg (F (f '' K)) he
  rw [F_LL c cl hK hKC hu,F_LL c cl hK hKC hv] at h1
  exact hK.F_inj (Col_sub hu) (Col_sub hv) (c.bij.injOn (cl.memU hK hKC hu) (cl.memU hK hKC hv) h1)

theorem LL_lim {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) : Tendsto (fun w => ‖LL f K w‖) (𝓝[ball 0 1] w₀) (𝓝 1) := by
  have hK' := c.hull hK (cl.KU hKC)
  have hw0 : w₀ ≠ 0 := by rintro rfl; simp at hw₀
  have hcol : ∀ᶠ w in 𝓝[ball 0 1] w₀, w ∈ Col h := by
    have h1 : ∀ᶠ w in 𝓝 w₀, Real.exp (-h) < ‖w‖ := continuous_norm.continuousAt.eventually
      (Ioi_mem_nhds (by show _ < ‖w₀‖; rw [hw₀]; exact Real.exp_lt_one_iff.2 (by linarith [cl.pos])))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h1] with w hw hw'
    exact ⟨hw',by simpa using hw⟩
  have hlim : Tendsto (fun w => f (F K w)) (𝓝[ball 0 1] w₀) (𝓝 (f (F K w₀))) := by
    have h1 : ContinuousAt f (F K w₀) :=
      (c.fd.continuousOn _ (cl.KU hKC (hK.F_circle hw₀))).continuousAt (c.oU.mem_nhds (cl.KU hKC (hK.F_circle hw₀)))
    refine h1.tendsto.comp (((hK.F_cont w₀ ⟨by simp [hw₀],hw0⟩).tendsto).mono_left ?_)
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [hcol] with w hw
    exact ⟨by simpa using hw.2.le,(mem_punc.1 (Col_sub hw)).2⟩
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb => ?_⟩
  · obtain ⟨ε,hε,hn⟩ := hK'.J_near hb
    filter_upwards [hcol,Metric.tendsto_nhds.1 hlim ε hε] with w hw hd
    exact hn _ (image_mem c cl hK hKC hw) ⟨_,⟨_,hK.F_circle hw₀,rfl⟩,hd⟩
  · filter_upwards [hcol] with w hw
    exact ((mem_punc.1 (LL_mem c cl hK hKC hw)).1).trans hb

theorem kap_cont : ContinuousOn (kap f a K) (ext K ∩ U) := by
  have hK' := c.hull hK (cl.KU hKC)
  have hf : ContinuousOn f (ext K ∩ U) := c.fd.continuousOn.mono inter_subset_right
  exact ((hK'.turn_cont.comp hf fun z hz => (c.ext_iff hK (cl.KU hKC) hz.2).2 hz.1).sub
    (hK.turn_cont.mono inter_subset_left)).add (c.acont.comp hf fun z hz => c.fmem hz.2)

theorem LL_rel {w : ℂ} (hw : w ∈ Col h) :
    ∃ r : ℝ, 0 < r ∧ LL f K w^2 = r * E (kap f a K (F K w)) * w^2 * deriv (LL f K) w := by
  have hK' := c.hull hK (cl.KU hKC)
  have hp := Col_sub hw
  have hU := cl.memU hK hKC hw
  have hLp := LL_mem c cl hK hKC hw
  obtain ⟨r₁,hr₁,h1⟩ := hK'.turn_rel hLp
  obtain ⟨r₂,hr₂,h2⟩ := hK.turn_rel hp
  rw [F_LL c cl hK hKC hw] at h1
  have hLd : HasDerivAt (LL f K) (deriv (LL f K) w) w :=
    ((LL_diff c cl hK hKC).differentiableAt ((isOpen_Col h).mem_nhds hw)).hasDerivAt
  have hFd : HasDerivAt (F K) (deriv (F K) w) w :=
    (hK.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hp)).hasDerivAt
  have hF'd : HasDerivAt (F (f '' K)) (deriv (F (f '' K)) (LL f K w)) (LL f K w) :=
    (hK'.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hLp)).hasDerivAt
  have h3 : deriv (F (f '' K)) (LL f K w) * deriv (LL f K) w = deriv f (F K w) * deriv (F K) w :=
    (hF'd.comp w hLd).unique (((c.fderiv hU).comp w hFd).congr_of_eventuallyEq
      (eventuallyEq_of_mem ((isOpen_Col h).mem_nhds hw) fun v hv => F_LL c cl hK hKC hv))
  obtain ⟨hg0,hg⟩ := c.arg _ (c.fmem hU)
  have h4 := c.deriv_mul hU
  set α := a (f (F K w))
  set d := deriv g (f (F K w))
  have hr₃ : 0 < ‖d‖ := norm_pos_iff.2 hg0
  refine ⟨r₁*‖d‖/r₂,by positivity,?_⟩
  have h5 : E (kap f a K (F K w)) * E (turn K (F K w)) = E (turn (f '' K) (f (F K w))) * E α := by
    rw [← E_add,← E_add]; congr 1; simp only [kap,α]; push_cast; ring
  have hE := E_ne (turn K (F K w) : ℝ)
  have hr₂' : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₂.ne'
  have hg' : d = ‖d‖ * E α := hg
  -- both sides times r₂ E(turn K z)
  have h6 : LL f K w^2 * (r₂ * E (turn K (F K w))) =
      r₁ * ‖d‖ * (E (turn (f '' K) (f (F K w))) * E α) * w^2 * deriv (LL f K) w := by
    have h7 : r₁ * ‖d‖ * (E (turn (f '' K) (f (F K w))) * E α) = (r₁ * E (turn (f '' K) (f (F K w)))) * d := by
      rw [hg']
      simp only [norm_mul,Complex.norm_real,norm_norm]
      rw [show ‖E (α : ℂ)‖ = 1 by simp [norm_E]]
      push_cast; ring
    rw [h7,← h1,← h2]
    linear_combination (w^2 * LL f K w^2 * d)*h3 + (w^2 * LL f K w^2 * deriv (F K) w)*h4
  refine mul_right_cancel₀ (mul_ne_zero hr₂' hE) ?_
  rw [h6,← h5]
  push_cast
  field_simp

theorem collarMap : CollarMap (LL f K) (fun w => kap f a K (F K w)) h where
  pos := cl.pos
  le := cl.le
  diff := LL_diff c cl hK hKC
  maps := fun _ hw => ⟨norm_pos_iff.2 (mem_punc.1 (LL_mem c cl hK hKC hw)).2,(mem_punc.1 (LL_mem c cl hK hKC hw)).1⟩
  inj := LL_inj c cl hK hKC
  lim := fun _ hw => LL_lim c cl hK hKC hw
  kc := (kap_cont c cl hK hKC).comp (hK.F_diff.continuousOn.mono Col_sub)
    fun _ hw => ⟨hK.F_mem (Col_sub hw),cl.memU hK hKC hw⟩
  rel := fun _ hw => LL_rel c cl hK hKC hw

omit c cl hK hKC in
/-- The lift of the collar map of a hull. -/
def Lam (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (K : Set ℂ) : ℂ → ℂ :=
  Classical.epsilon (StripLift (LL f K) (fun w => kap f a K (F K w)) h)

theorem Lam_spec : StripLift (LL f K) (fun w => kap f a K (F K w)) h (Lam f a h K) :=
  Classical.epsilon_spec (collarMap c cl hK hKC).exists_lift

end IGBlueprint.Lib.N24_3Fin
