import IGBlueprint.Lib.N27_1FinCapC
import IGBlueprint.Lib.N27_1FinBank
import IGBlueprint.Lib.N27_1FinRegion

/-!
# Node 27.1: arguments along the corridor

`Corr` collects the data of the conformal corridor. `Corr.exists_logs` gives the logarithms of the
opening map, of its derivative and of the derivative of the corridor map, normalized at the tip.
`aC` is the resulting argument of the derivative of the physical corridor map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

/-! ### Logarithms on the half-plane with a disk at the origin -/

def S0 (δ : ℝ) : Set ℂ := H ∪ ball 0 δ

theorem isOpen_S0 (δ : ℝ) : IsOpen (S0 δ) := isOpen_H.union isOpen_ball

theorem zero_mem_S0 {δ : ℝ} (hδ : 0 < δ) : (0 : ℂ) ∈ S0 δ := Or.inr (mem_ball_self hδ)

theorem star_S0 {δ : ℝ} (hδ : 0 < δ) :
    ((δ / 2 : ℝ) * Complex.I : ℂ) ∈ S0 δ ∧ StarConvex ℝ ((δ / 2 : ℝ) * Complex.I : ℂ) (S0 δ) := by
  have h1 : ((δ / 2 : ℝ) * Complex.I : ℂ) ∈ H := by
    show 0 < (((δ / 2 : ℝ) : ℂ) * Complex.I).im
    simpa using hδ
  have h2 : ((δ / 2 : ℝ) * Complex.I : ℂ) ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨Or.inl h1, ?_⟩
  rintro y (hy | hy) a b ha hb hab
  · exact Or.inl (convex_H h1 hy ha hb hab)
  · exact Or.inr ((convex_ball _ _) h2 hy ha hb hab)

theorem simply_S0 {δ : ℝ} (hδ : 0 < δ) : IsSimplyConnected (S0 δ) := by
  have hc := (star_S0 hδ).2.contractibleSpace ⟨_, (star_S0 hδ).1⟩
  exact (inferInstance : SimplyConnectedSpace (S0 δ))

theorem log_S0 {δ : ℝ} (hδ : 0 < δ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (S0 δ))
    (h0 : ∀ u ∈ S0 δ, g u ≠ 0) {c : ℂ} (hc : Complex.exp c = g 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (S0 δ) ∧ (∀ u ∈ S0 δ, Complex.exp (L u) = g u) ∧ L 0 = c := by
  obtain ⟨L, hL, he⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected
    (isOpen_S0 δ) (simply_S0 hδ) hg h0
  have h1 : Complex.exp (c - L 0) = 1 := by
    rw [Complex.exp_sub, hc, he 0 (zero_mem_S0 hδ), div_self (h0 0 (zero_mem_S0 hδ))]
  refine ⟨fun u => L u + (c - L 0), hL.add_const _, fun u hu => ?_, by ring⟩
  rw [Complex.exp_add, h1, mul_one, he u hu]

/-! ### The corridor data -/

structure Corr (K : Set ℂ) (o : Opening) (s : ℝ) (G k₀ Q : ℂ → ℂ) (δ : ℝ) : Prop where
  hull : Hull K
  hz : 0 < o.z.im
  chart : CapChart G δ k₀
  ne : ∀ u ∈ H, o.f (G u) ≠ 0
  conf : ∀ u ∈ H, phys K o (G u) ∈ physB
  small : ∀ u ∈ ball (0 : ℂ) δ, ‖k₀ u‖ < o.z.im
  flat1 : FlatAt Q s δ
  Qs : Q s = 0
  eq1 : EqOn (fun u => phys K o (G u) + Complex.I) Q (H ∩ ball (s : ℂ) δ)

theorem exists_corr' {K : Set ℂ} (h : Hull K) (hK : K ⊆ closedBall 0 (1 / 2)) (o : Opening)
    (hz : 0 < o.z.im) {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ G k₀ Q δ, Corr K o s G k₀ Q δ := by
  obtain ⟨G, k₀, Q, δ, hδ, h1, h2, h3, ⟨h4, h5, h6⟩, h7, h8, h9⟩ := exists_corr h hK o hz hs
  have hc : ContinuousAt k₀ 0 := h4.diff.continuousOn.continuousAt
    (by rw [Complex.ofReal_zero]; exact ball_mem_nhds _ hδ)
  have h10 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖k₀ u‖ < o.z.im := by
    have := hc.norm
    rw [ContinuousAt, h5, norm_zero] at this
    exact this.eventually (gt_mem_nhds hz)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h10
  have hm : 0 < min δ ε := lt_min hδ hε
  have hs1 : ∀ c : ℂ, ball c (min δ ε) ⊆ ball c δ := fun c => ball_subset_ball (min_le_left _ _)
  exact ⟨G, k₀, Q, min δ ε, h, hz, ⟨hm, h1, h2, fun u hu => (h3 u hu).1, h4.mono (hs1 _), h5,
    fun u hu => h6 ⟨hu.1, hs1 _ hu.2⟩⟩, fun u hu => (h3 u hu).2.1, fun u hu => (h3 u hu).2.2,
    fun u hu => hb u (ball_subset_ball (min_le_right _ _) hu), h7.mono (hs1 _), h8,
    fun u hu => h9 ⟨hu.1, hs1 _ hu.2⟩⟩

section Data

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
include C

theorem Corr.dom {u : ℂ} (hu : u ∈ S0 δ) : 0 < u.im ∨ u ∈ ball (0 : ℂ) δ := hu

theorem Corr.hat_diff : DifferentiableOn ℂ (hat G k₀) (S0 δ) := fun u hu =>
  (C.chart.analyticAt (C.dom hu)).differentiableAt.differentiableWithinAt

theorem Corr.hat_deriv_ne {u : ℂ} (hu : u ∈ S0 δ) : deriv (hat G k₀) u ≠ 0 := by
  rcases hu with h1 | h1
  · have h2 : hat G k₀ =ᶠ[𝓝 u] G := eventuallyEq_of_mem (isOpen_H.mem_nhds h1) fun w hw => hat_up hw
    rw [h2.deriv_eq]
    exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_H C.chart.diff C.chart.inj h1
  · have h2 : hat G k₀ =ᶠ[𝓝 u] k₀ :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds h1) fun w hw => C.chart.hat_ball hw
    rw [h2.deriv_eq]
    have hd := C.chart.flat.diff
    have hi := C.chart.flat.inj
    rw [ball_zero_cast] at hd hi
    exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h1

/-- The opening map is holomorphic without zeros along the corridor. -/
theorem Corr.hat_pole {u : ℂ} (hu : u ∈ S0 δ) : hat G k₀ u - star o.z ≠ 0 := by
  have hz := C.hz
  intro h
  have h1 : (hat G k₀ u).im = -o.z.im := by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  rcases hu with h2 | h2
  · have h3 : 0 < (hat G k₀ u).im := by rw [hat_up h2]; exact C.chart.maps h2
    linarith
  · have h3 := C.small u h2
    rw [← C.chart.hat_ball h2] at h3
    have h4 := Complex.abs_im_le_norm (hat G k₀ u)
    rw [h1, abs_neg, abs_of_pos hz] at h4
    linarith

theorem Corr.f_ne {u : ℂ} (hu : u ∈ S0 δ) : o.f (hat G k₀ u) ≠ 0 := by
  have hz := C.hz
  rcases hu with h2 | h2
  · rw [hat_up h2]; exact C.ne u h2
  · intro h
    have h1 := C.hat_pole (Or.inr h2)
    have h3 : hat G k₀ u = o.z := by
      unfold Opening.f at h
      rcases div_eq_zero_iff.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · have := N24_1Fin.norm_pole hz; rw [h, norm_zero] at this; norm_num at this
        · exact sub_eq_zero.1 h
      · exact absurd h h1
    have h4 := C.small u h2
    rw [← C.chart.hat_ball h2, h3] at h4
    have h5 := (le_abs_self _).trans (Complex.abs_im_le_norm o.z)
    linarith

omit C in
theorem f_diffAt {w : ℂ} (hw : w - star o.z ≠ 0) : DifferentiableAt ℂ o.f w := by
  have a1 : DifferentiableAt ℂ (fun w : ℂ => o.poleImage * (w - o.z)) w := by fun_prop
  have a2 : DifferentiableAt ℂ (fun w : ℂ => w - star o.z) w := by fun_prop
  exact a1.div a2 hw

/-- The three normalized logarithms. -/
theorem Corr.exists_logs : ∃ ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ,
    (DifferentiableOn ℂ ℓ₁ (S0 δ) ∧ (∀ u ∈ S0 δ, Complex.exp (ℓ₁ u) = o.f (hat G k₀ u)) ∧
      ℓ₁ 0 = o.a.w * Complex.I) ∧
    (DifferentiableOn ℂ ℓ₂ (S0 δ) ∧ (∀ u ∈ S0 δ, Complex.exp (ℓ₂ u) = deriv o.f (hat G k₀ u)) ∧
      (ℓ₂ 0).im = o.a.w + π / 2) ∧
    (DifferentiableOn ℂ ℓ₃ (S0 δ) ∧ (∀ u ∈ S0 δ, Complex.exp (ℓ₃ u) = deriv (hat G k₀) u) ∧
      (ℓ₃ 0).im = 0) := by
  have hz := C.hz
  have hδ := C.chart.pos
  have h0 : hat G k₀ 0 = 0 := C.chart.hat_zero
  have hform : ∀ u ∈ S0 δ, deriv o.f (hat G k₀ u) =
      o.poleImage * (o.z - star o.z) / (hat G k₀ u - star o.z) ^ 2 := fun u hu =>
    N24_1Fin.deriv_f o (C.hat_pole hu)
  obtain ⟨ℓ₁, a1, a2, a3⟩ := log_S0 (g := fun u => o.f (hat G k₀ u)) hδ
    (fun u hu => ((f_diffAt (C.hat_pole hu)).comp u
      (C.chart.analyticAt (C.dom hu)).differentiableAt).differentiableWithinAt) (fun u hu => C.f_ne hu)
    (c := o.a.w * Complex.I) (by rw [h0, N24_1Fin.f_zero hz]; rfl)
  obtain ⟨ℓ₂, b1, b2, b3⟩ := log_S0 (g := fun u => o.poleImage * (o.z - star o.z) / (hat G k₀ u - star o.z) ^ 2) hδ
    (by
      have e1 : DifferentiableOn ℂ (fun u => (hat G k₀ u - star o.z) ^ 2) (S0 δ) :=
        (C.hat_diff.sub_const _).pow 2
      exact (differentiableOn_const _).div e1 fun u hu => pow_ne_zero 2 (C.hat_pole hu))
    (fun u hu => by
      refine div_ne_zero (mul_ne_zero (N24_1Fin.pole_ne_zero hz) ?_) (pow_ne_zero 2 (C.hat_pole hu))
      intro h
      have := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
      linarith)
    (c := (Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + π / 2) * Complex.I)
    (by rw [← hform 0 (zero_mem_S0 hδ), h0]; exact (N24_1Fin.deriv_f_zero o hz).symm)
  have hd : ∀ u ∈ S0 δ, AnalyticAt ℂ (hat G k₀) u := fun u hu => C.chart.analyticAt (C.dom hu)
  obtain ⟨a, ha, hda⟩ := C.chart.hat_deriv (x := 0) ⟨by linarith, hδ⟩
  rw [Complex.ofReal_zero] at hda
  obtain ⟨ℓ₃, c1, c2, c3⟩ := log_S0 (g := deriv (hat G k₀)) hδ
    (fun u hu => (hd u hu).deriv.differentiableAt.differentiableWithinAt) (fun u hu => C.hat_deriv_ne hu)
    (c := (Real.log a : ℂ)) (by rw [hda.deriv, ← Complex.ofReal_exp, Real.exp_log ha])
  refine ⟨ℓ₁, ℓ₂, ℓ₃, ⟨a1, a2, a3⟩, ⟨b1, fun u hu => ?_, ?_⟩, c1, c2, ?_⟩
  · rw [hform u hu]; exact b2 u hu
  · rw [b3]; simp
  · rw [c3]; exact Complex.ofReal_im _

end Data

/-! ### The argument of the derivative of the corridor -/

/-- The angular coordinate `ζ` with `E ζ = o.f p`. -/
def zet (ℓ₁ : ℂ → ℂ) (u : ℂ) : ℂ := -Complex.I * ℓ₁ u

theorem E_zet (ℓ₁ : ℂ → ℂ) (u : ℂ) : E (zet ℓ₁ u) = Complex.exp (ℓ₁ u) := by
  unfold E zet
  congr 1
  linear_combination (-ℓ₁ u) * Complex.I_sq

theorem zet_re (ℓ₁ : ℂ → ℂ) (u : ℂ) : (zet ℓ₁ u).re = (ℓ₁ u).im := by simp [zet]
theorem zet_im (ℓ₁ : ℂ → ℂ) (u : ℂ) : (zet ℓ₁ u).im = -(ℓ₁ u).re := by simp [zet]

/-- The argument of the derivative of the physical corridor map. -/
def aC (K : Set ℂ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (u : ℂ) : ℝ :=
  turnArg K (zet ℓ₁ u) - (zet ℓ₁ u).re - π / 2 + (ℓ₂ u).im + (ℓ₃ u).im

structure Logs (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) : Prop where
  d1 : DifferentiableOn ℂ ℓ₁ (S0 δ)
  e1 : ∀ u ∈ S0 δ, Complex.exp (ℓ₁ u) = o.f (hat G k₀ u)
  n1 : ℓ₁ 0 = o.a.w * Complex.I
  d2 : DifferentiableOn ℂ ℓ₂ (S0 δ)
  e2 : ∀ u ∈ S0 δ, Complex.exp (ℓ₂ u) = deriv o.f (hat G k₀ u)
  n2 : (ℓ₂ 0).im = o.a.w + π / 2
  d3 : DifferentiableOn ℂ ℓ₃ (S0 δ)
  e3 : ∀ u ∈ S0 δ, Complex.exp (ℓ₃ u) = deriv (hat G k₀) u
  n3 : (ℓ₃ 0).im = 0

theorem Corr.logs {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ) :
    ∃ ℓ₁ ℓ₂ ℓ₃, Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃ := by
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, ⟨a, b, c⟩, ⟨a', b', c'⟩, a'', b'', c''⟩ := C.exists_logs
  exact ⟨ℓ₁, ℓ₂, ℓ₃, a, b, c, a', b', c', a'', b'', c''⟩

section Lift

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
include C L

theorem Corr.zet_mem {u : ℂ} (hu : u ∈ H) : zet ℓ₁ u ∈ H := by
  have h1 : o.f (G u) ∈ D := N24_1Fin.f_mem_D C.hz (C.chart.maps hu)
  have h2 := L.e1 u (Or.inl hu)
  rw [hat_up hu] at h2
  have h3 : ‖o.f (G u)‖ < 1 := mem_ball_zero_iff.1 h1
  rw [← h2, Complex.norm_exp, Real.exp_lt_one_iff] at h3
  show 0 < (zet ℓ₁ u).im
  rw [zet_im]; linarith

theorem Corr.phys_zet {u : ℂ} (hu : u ∈ H) : phys K o (G u) = F K (E (zet ℓ₁ u)) := by
  unfold phys
  rw [E_zet, L.e1 u (Or.inl hu), hat_up hu]

omit C in
theorem Corr.zet_cont : ContinuousOn (zet ℓ₁) H :=
  (L.d1.continuousOn.mono subset_union_left).const_mul _ |>.congr fun _ _ => rfl

theorem Corr.aC_lift : Lift H (fun u => phys K o (G u)) (aC K ℓ₁ ℓ₂ ℓ₃) := by
  have hz := Corr.zet_cont L
  constructor
  · have c1 : ContinuousOn (fun u => turnArg K (zet ℓ₁ u)) H :=
      (continuousOn_turnArg C.hull).comp hz fun u hu => C.zet_mem L hu
    have c2 : ContinuousOn (fun u => (zet ℓ₁ u).re) H := Complex.continuous_re.comp_continuousOn hz
    have c3 : ContinuousOn (fun u => (ℓ₂ u).im) H :=
      Complex.continuous_im.comp_continuousOn (L.d2.continuousOn.mono subset_union_left)
    have c4 : ContinuousOn (fun u => (ℓ₃ u).im) H :=
      Complex.continuous_im.comp_continuousOn (L.d3.continuousOn.mono subset_union_left)
    exact (((c1.sub c2).sub continuousOn_const).add c3).add c4
  · intro u hu
    have hu0 : u ∈ S0 δ := Or.inl hu
    have hζ := C.zet_mem L hu
    -- derivatives of the two sides of `E (zet u) = o.f (G u)`
    have g1 : HasDerivAt G (deriv G u) u :=
      (C.chart.diff.differentiableAt (isOpen_H.mem_nhds hu)).hasDerivAt
    have hG : deriv (hat G k₀) u = deriv G u :=
      (eventuallyEq_of_mem (isOpen_H.mem_nhds hu) fun w hw => hat_up hw).deriv_eq
    have hpole := C.hat_pole hu0
    rw [hat_up hu] at hpole
    have g2 : HasDerivAt o.f (deriv o.f (G u)) (G u) := (f_diffAt hpole).hasDerivAt
    have g3 : DifferentiableAt ℂ (F K) (o.f (G u)) :=
      C.hull.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds
        (mem_punc.2 ⟨mem_ball_zero_iff.1 (N24_1Fin.f_mem_D C.hz (C.chart.maps hu)), C.ne u hu⟩))
    have g4 : HasDerivAt (fun u => phys K o (G u)) (deriv (F K) (o.f (G u)) * (deriv o.f (G u) * deriv G u)) u :=
      g3.hasDerivAt.comp (h := fun u => o.f (G u)) u (g2.comp u g1)
    rw [g4.deriv]
    have hE : E (zet ℓ₁ u) = o.f (G u) := by rw [E_zet, L.e1 u hu0, hat_up hu]
    -- the angular derivative
    have t1 := argOf_turnArg C.hull hζ
    have g5 : HasDerivAt (fun w => F K (E w)) (deriv (F K) (E (zet ℓ₁ u)) * (E (zet ℓ₁ u) * Complex.I)) (zet ℓ₁ u) := by
      rw [← hE] at g3
      exact g3.hasDerivAt.comp _ (E_deriv _)
    rw [g5.deriv, hE] at t1
    have hne : o.f (G u) * Complex.I ≠ 0 := mul_ne_zero (C.ne u hu) Complex.I_ne_zero
    have t2 : ArgOf (-((zet ℓ₁ u).re + π / 2)) (o.f (G u) * Complex.I)⁻¹ := by
      have e : (o.f (G u) * Complex.I)⁻¹ = Complex.exp (-(ℓ₁ u + (π / 2 : ℝ) * Complex.I)) := by
        rw [Complex.exp_neg, Complex.exp_add, L.e1 u hu0, hat_up hu]
        congr 2
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
          Real.sin_pi_div_two]; simp
      have := argOf_im e.symm
      rw [zet_re]
      convert this using 1
      simp
    have t3 : ArgOf (ℓ₂ u).im (deriv o.f (G u)) := argOf_im (by rw [L.e2 u hu0, hat_up hu])
    have t4 : ArgOf (ℓ₃ u).im (deriv G u) := argOf_im (by rw [L.e3 u hu0, hG])
    have := N29_1.argOf_product (N29_1.argOf_product (N29_1.argOf_product t1 t2) t3) t4
    unfold aC
    have e1 : deriv (F K) (o.f (G u)) * (o.f (G u) * Complex.I) * (o.f (G u) * Complex.I)⁻¹ *
        deriv o.f (G u) * deriv G u = deriv (F K) (o.f (G u)) * (deriv o.f (G u) * deriv G u) := by
      rw [mul_assoc (deriv (F K) (o.f (G u))), mul_inv_cancel₀ hne]; ring
    rw [e1] at this
    convert this using 1
    ring

end Lift

end IGBlueprint.Lib.N27_1Fin
