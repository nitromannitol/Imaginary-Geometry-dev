import IGBlueprint.Lib.N27_3FinFam
import IGBlueprint.Lib.N24_3FinStrip
import IGBlueprint.Lib.N7_3FinFld
import IGBlueprint.Lib.N37_4FinLawInhB

/-!
# Node 37.4: the field in the coordinates of a random chart

`exists_view_family`: a family of charts of the half plane into a window, which misses the origin and is measurable in a parameter, has branches
of its logarithm and of the argument of its derivative such that the field in the coordinates of the chart is a measurable function of the
parameter and the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib

theorem cis_pi_sub (x y : ℝ) : cis (x - y + π) = -(cis x * (cis y)⁻¹) := by
  unfold cis
  push_cast
  rw [show ((x : ℂ) - y + (Real.pi : ℂ)) * Complex.I = x * Complex.I + (-(y * Complex.I)) + Real.pi * Complex.I by ring, Complex.exp_add,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg]
  ring

/-- The unit part of a nonzero number. -/
def un (w : ℂ) : ℂ := w / ‖w‖

/-- Twice the argument of a chart, from the arguments of the derivatives of the chart and of its inverse. -/
theorem twice_arg {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (h0 : f z ≠ 0) {x y : ℝ} (hx : ArgOf x (deriv f z))
    (hy : ArgOf y (deriv (fun w => (f w)⁻¹) z)) : cis (x - y + π) = un (f z) ^ 2 := by
  have h1 : deriv (fun w => (f w)⁻¹) z = -deriv f z / f z ^ 2 := by
    have := hf.hasDerivAt.inv h0
    exact this.deriv
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  set d := deriv f z with hd
  rw [h1] at hy0 hy1
  have hn : ‖-d / f z ^ 2‖ = ‖d‖ / ‖f z‖ ^ 2 := by rw [norm_div, norm_neg, norm_pow]
  rw [hn] at hy1
  have nd : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx0
  have nf : (‖f z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have cx : cis x = d / ‖d‖ := by rw [eq_div_iff nd, mul_comm]; exact hx1.symm
  have cy : cis y = -d / f z ^ 2 / (‖d‖ / ‖f z‖ ^ 2) := by
    push_cast at hy1
    rw [eq_div_iff (div_ne_zero nd (pow_ne_zero 2 nf)), mul_comm]
    exact hy1.symm
  rw [cis_pi_sub, cx, cy]
  unfold un
  field_simp

theorem un_exp (w : ℂ) : un (Complex.exp w) = cis w.im := by
  unfold un cis
  have h : (‖Complex.exp w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (Complex.exp_ne_zero w)
  rw [div_eq_iff h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

theorem cis_two {x y : ℝ} (h : cis (2 * x) = cis y ^ 2) : 2 * (x - y) ∈ N4_5.TT := by
  have h1 : cis (2 * x) = cis (2 * y) := by
    rw [h]; unfold cis; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  unfold cis at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have him := congrArg Complex.im hn
  simp [Complex.mul_im] at him
  have hdiff : 2 * (x - y) = (n : ℝ) * (2 * Real.pi) := by linarith
  rw [hdiff]; exact N4_5.mem_TT n

/-- The sign which turns half of twice the argument into an argument. -/
def sgnA (x : ℝ) (w : ℂ) : ℝ := if cis x = un w then 0 else π

/-- **A branch of the logarithm from twice the argument.** -/
theorem branch_of_twice {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H) (h0 : ∀ z ∈ H, f z ≠ 0) {β : ℂ → ℝ} (hβ : ContinuousOn β H)
    (h : ∀ z ∈ H, cis (2 * β z) = un (f z) ^ 2) :
    let Λ := fun z => (Real.log ‖f z‖ : ℂ) + (β z + sgnA (β Complex.I) (f Complex.I) : ℝ) * Complex.I
    DifferentiableOn ℂ Λ H ∧ ∀ z ∈ H, Complex.exp (Λ z) = f z := by
  intro Λ
  have hI : Complex.I ∈ (H : Set ℂ) := by show 0 < Complex.I.im; simp
  have hc : Convex ℝ (H : Set ℂ) := convex_halfSpace_im_gt 0
  obtain ⟨g, hg, hge⟩ := N24_3Fin.log_on_convex QuantumZipper.isOpen_H hc ⟨_, hI⟩ hf h0
  have hu : ∀ z ∈ H, un (f z) = cis (g z).im := fun z hz => by rw [← hge z hz, un_exp]
  have hT : ∀ z ∈ H, 2 * (β z - (g z).im) ∈ N4_5.TT := fun z hz => cis_two (by rw [h z hz, hu z hz])
  have hgc : ContinuousOn (fun z => (g z).im) H := Complex.continuous_im.comp_continuousOn hg.continuousOn
  have hcon : ∀ z ∈ H, 2 * (β z - (g z).im) = 2 * (β Complex.I - (g Complex.I).im) := fun z hz =>
    hc.isPreconnected.constant_of_mapsTo N4_5.isDiscrete_TT (continuousOn_const.mul (hβ.sub hgc)) hT hz hI
  set c := β Complex.I - (g Complex.I).im + sgnA (β Complex.I) (f Complex.I) with hcd
  have hcc : cis c = 1 := by
    have h1 : β Complex.I = (g Complex.I).im + (β Complex.I - (g Complex.I).im) := by ring
    have h2 : cis (β Complex.I) = cis (g Complex.I).im * cis (β Complex.I - (g Complex.I).im) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : cis (β Complex.I - (g Complex.I).im) ^ 2 = 1 := by
      obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * (β Complex.I - (g Complex.I).im) = (n : ℝ) * (2 * π) := by
        obtain ⟨n, hn⟩ := hT _ hI
        exact ⟨n, by rw [← hn]; simp⟩
      unfold cis; rw [← Complex.exp_nat_mul]
      refine Complex.exp_eq_one_iff.2 ⟨n, ?_⟩
      have := congrArg (fun x : ℝ => (x : ℂ)) hn
      push_cast at this ⊢
      linear_combination Complex.I * this
    have hne : cis (g Complex.I).im ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h3) with h4 | h4
    · have h5 : cis (β Complex.I) = un (f Complex.I) := by rw [h2, h4, mul_one, hu _ hI]
      have h6 : sgnA (β Complex.I) (f Complex.I) = 0 := ite_eq_left h5
      rw [hcd, h6, add_zero, h4]
    · have h5 : cis (β Complex.I) ≠ un (f Complex.I) := by
        rw [h2, h4, hu _ hI]
        intro h6
        have h7 : (2 : ℂ) * cis (g Complex.I).im = 0 := by linear_combination -h6
        exact hne ((mul_eq_zero.1 h7).resolve_left two_ne_zero)
      have h6 : sgnA (β Complex.I) (f Complex.I) = π := ite_eq_right h5
      rw [hcd, h6]
      have h7 : cis (β Complex.I - (g Complex.I).im + π) = -cis (β Complex.I - (g Complex.I).im) := by
        unfold cis; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [h7, h4]; ring
  have hΛ : ∀ z ∈ H, Λ z = g z + c * Complex.I := fun z hz => by
    have h1 : Real.log ‖f z‖ = (g z).re := by rw [← hge z hz, Complex.norm_exp, Real.log_exp]
    have h2 : β z + sgnA (β Complex.I) (f Complex.I) = (g z).im + c := by
      have := hcon z hz; rw [hcd]; linarith
    show (Real.log ‖f z‖ : ℂ) + (β z + sgnA (β Complex.I) (f Complex.I) : ℝ) * Complex.I = _
    rw [h1, h2]
    conv_rhs => rw [← Complex.re_add_im (g z)]
    push_cast; ring
  refine ⟨(hg.add_const _).congr hΛ, fun z hz => ?_⟩
  rw [hΛ z hz, Complex.exp_add, hge z hz]
  have : Complex.exp (c * Complex.I) = 1 := hcc
  rw [this, mul_one]

/-- A family of charts is jointly measurable. -/
theorem joint_chart {S : Type} [MeasurableSpace S] {F : S → ℂ → ℂ} (hF : ∀ z ∈ H, Measurable fun s => F s z)
    (hc : ∀ s, ContinuousOn (F s) H) : Measurable fun q : S × ℂ => if q.2 ∈ H then F q.1 q.2 else 0 := by
  have hHm : MeasurableSet (H : Set ℂ) := QuantumZipper.isOpen_H.measurableSet
  let A : Set (S × ℂ) := Prod.snd ⁻¹' H
  refine measurable_of_restrict_of_restrict_compl (s := A) (measurable_snd hHm) ?_ ?_
  · have h1 : Measurable fun q : H × S => F q.2 q.1 :=
      measurable_uncurry_of_continuous_of_measurable (u := fun (z : H) (s : S) => F s z)
        (fun s => continuousOn_iff_continuous_domRestrict.1 (hc s)) fun z => hF z z.2
    have h2 : Measurable fun q : A => ((⟨q.1.2, q.2⟩ : H), q.1.1) :=
      ((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_fst.comp measurable_subtype_coe)
    have h3 := h1.comp h2
    have : A.domRestrict (fun q : S × ℂ => if q.2 ∈ H then F q.1 q.2 else 0) =
        (fun q : H × S => F q.2 q.1) ∘ fun q : A => ((⟨q.1.2, q.2⟩ : H), q.1.1) := funext fun q => ite_eq_left q.2
    rw [this]; exact h3
  · have : (Aᶜ : Set (S × ℂ)).domRestrict (fun q : S × ℂ => if q.2 ∈ H then F q.1 q.2 else 0) = fun _ => 0 :=
      funext fun q => ite_eq_right q.2
    rw [this]; exact measurable_const

theorem measurable_un {S : Type} [MeasurableSpace S] {f : S → ℂ} (hf : Measurable f) : Measurable fun s => un (f s) :=
  hf.div (Complex.measurable_ofReal.comp hf.norm)

theorem measurable_sgnA {S : Type} [MeasurableSpace S] {x : S → ℝ} {f : S → ℂ} (hx : Measurable x) (hf : Measurable f) :
    Measurable fun s => sgnA (x s) (f s) := by
  have h1 : Measurable fun s => cis (x s) := by unfold cis; fun_prop
  exact Measurable.ite (measurableSet_eq_fun h1 (measurable_un hf)) measurable_const measurable_const

/-- **The branches and the field for a family of charts**, on all parameters. -/
theorem view_family_aux {S : Type} [MeasurableSpace S] {Φ : S → ℂ → ℂ} (hΦ : ∀ z ∈ H, Measurable fun s => Φ s z) {U : Window}
    (hd : ∀ s, DifferentiableOn ℂ (Φ s) H) (hi : ∀ s, InjOn (Φ s) H) (hU : ∀ s, MapsTo (Φ s) H (points U)) (h0 : ∀ s, ∀ z ∈ H, Φ s z ≠ 0)
    (p : Seed) (φ : ℝ) : ∃ (Λ : S → ℂ → ℂ) (α : S → ℂ → ℝ),
      (∀ s, DifferentiableOn ℂ (Λ s) H ∧ (∀ z ∈ H, Complex.exp (Λ s z) = Φ s z) ∧ Lift H (Φ s) (α s)) ∧
      Measurable fun q : Fld U × S => pullAdd hWin (Φ q.2) (fun z => φ * p.σ - p.A * (Λ q.2 z).im - p.b * (Λ q.2 z).re - p.σ * α q.2 z) q.1 := by
  have hHo : IsOpen (H : Set ℂ) := QuantumZipper.isOpen_H
  have hI : Complex.I ∈ (H : Set ℂ) := by show 0 < Complex.I.im; simp
  let F₁ : S → ℂ → ℂ := fun s z => if z ∈ H then Φ s z else 0
  let F₂ : S → ℂ → ℂ := fun s z => if z ∈ H then (Φ s z)⁻¹ else 0
  have e1 : ∀ s, EqOn (F₁ s) (Φ s) H := fun s z hz => ite_eq_left hz
  have e2 : ∀ s, EqOn (F₂ s) (fun z => (Φ s z)⁻¹) H := fun s z hz => ite_eq_left hz
  have d2 : ∀ s, DifferentiableOn ℂ (fun z => (Φ s z)⁻¹) H := fun s => (hd s).inv (h0 s)
  have m1 : Measurable fun q : S × ℂ => F₁ q.1 q.2 := joint_chart hΦ fun s => (hd s).continuousOn
  have m2 : Measurable fun q : S × ℂ => F₂ q.1 q.2 := joint_chart (F := fun s z => (Φ s z)⁻¹) (fun z hz => (hΦ z hz).inv)
    fun s => (d2 s).continuousOn
  obtain ⟨θ₁, t1, l1⟩ := N4_6LiftCode.exists_physical_lift_code m1
  obtain ⟨θ₂, t2, l2⟩ := N4_6LiftCode.exists_physical_lift_code m2
  have L1 : ∀ s, Lift H (Φ s) fun z => θ₁ (s, z) := fun s => by
    obtain ⟨h1, h2⟩ := l1 s ((hd s).congr (e1 s)) ((hi s).congr (e1 s).symm)
    refine ⟨h1, fun z hz => ?_⟩
    have h3 : F₁ s =ᶠ[𝓝 z] Φ s := eventuallyEq_of_mem (hHo.mem_nhds hz) (e1 s)
    rw [← h3.deriv_eq]; exact h2 z hz
  have L2 : ∀ s, Lift H (fun z => (Φ s z)⁻¹) fun z => θ₂ (s, z) := fun s => by
    obtain ⟨h1, h2⟩ := l2 s ((d2 s).congr (e2 s)) (InjOn.congr (fun z hz w hw h => hi s hz hw (inv_injective h)) (e2 s).symm)
    refine ⟨h1, fun z hz => ?_⟩
    have h3 : F₂ s =ᶠ[𝓝 z] fun z => (Φ s z)⁻¹ := eventuallyEq_of_mem (hHo.mem_nhds hz) (e2 s)
    rw [← h3.deriv_eq]; exact h2 z hz
  let β : S → ℂ → ℝ := fun s z => (θ₁ (s, z) - θ₂ (s, z) + π) / 2
  have hβ : ∀ s, ContinuousOn (β s) H := fun s => (((L1 s).1.sub (L2 s).1).add continuousOn_const).div_const _
  have hβ2 : ∀ s, ∀ z ∈ H, cis (2 * β s z) = un (Φ s z) ^ 2 := fun s z hz => by
    rw [show 2 * β s z = θ₁ (s, z) - θ₂ (s, z) + π by simp only [β]; ring]
    exact twice_arg ((hd s).differentiableAt (hHo.mem_nhds hz)) (h0 s z hz) ((L1 s).2 z hz) ((L2 s).2 z hz)
  let N : S → ℝ := fun s => sgnA (β s Complex.I) (Φ s Complex.I)
  let Λ : S → ℂ → ℂ := fun s z => (Real.log ‖Φ s z‖ : ℂ) + (β s z + N s : ℝ) * Complex.I
  have hΛ : ∀ s, DifferentiableOn ℂ (Λ s) H ∧ ∀ z ∈ H, Complex.exp (Λ s z) = Φ s z := fun s =>
    branch_of_twice (hd s) (h0 s) (hβ s) (hβ2 s)
  refine ⟨Λ, fun s z => θ₁ (s, z), fun s => ⟨(hΛ s).1, (hΛ s).2, L1 s⟩, ?_⟩
  have mθ₁ : ∀ z, Measurable fun s => θ₁ (s, z) := fun z => t1.comp measurable_prodMk_right
  have mθ₂ : ∀ z, Measurable fun s => θ₂ (s, z) := fun z => t2.comp measurable_prodMk_right
  have mβ : ∀ z, Measurable fun s => β s z := fun z => (((mθ₁ z).sub (mθ₂ z)).add_const _).div_const _
  have mN : Measurable N := measurable_sgnA (mβ _) (hΦ _ hI)
  have mΛ : ∀ z ∈ H, Measurable fun s => Λ s z := fun z hz =>
    (Complex.measurable_ofReal.comp (Real.measurable_log.comp (hΦ z hz).norm)).add
      ((Complex.measurable_ofReal.comp ((mβ z).add mN)).mul_const _)
  refine N29_2.measurable_pullAdd_chartFamily (V := hWin) Φ
    (fun s z => φ * p.σ - p.A * (Λ s z).im - p.b * (Λ s z).re - p.σ * θ₁ (s, z)) hd hi hU hΦ (fun s => ?_) fun z hz => ?_
  · have c1 := (hΛ s).1.continuousOn
    exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c1))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c1))).sub (continuousOn_const.mul (L1 s).1)
  · exact ((measurable_const.sub (measurable_const.mul (Complex.measurable_im.comp (mΛ z hz)))).sub
      (measurable_const.mul (Complex.measurable_re.comp (mΛ z hz)))).sub (measurable_const.mul (mθ₁ z))

/-- **The field in the coordinates of a chart which depends on a parameter.** -/
theorem exists_view_family {S : Type} [MeasurableSpace S] {Φ : S → ℂ → ℂ} {G : Set S} (hG : MeasurableSet G) {U : Window}
    (hΦ : ∀ z ∈ H, Measurable fun s : G => Φ s z)
    (h : ∀ s ∈ G, DifferentiableOn ℂ (Φ s) H ∧ InjOn (Φ s) H ∧ MapsTo (Φ s) H (points U) ∧ ∀ z ∈ H, Φ s z ≠ 0) (p : Seed) (φ : ℝ) :
    ∃ (Λ : S → ℂ → ℂ) (α : S → ℂ → ℝ) (𝒳 : S × Fld U → HField), Measurable 𝒳 ∧
      ∀ s ∈ G, DifferentiableOn ℂ (Λ s) H ∧ (∀ z ∈ H, Complex.exp (Λ s z) = Φ s z) ∧ Lift H (Φ s) (α s) ∧
        ∀ f, 𝒳 (s, f) = pullAdd hWin (Φ s) (fun z => φ * p.σ - p.A * (Λ s z).im - p.b * (Λ s z).re - p.σ * α s z) f := by
  obtain ⟨Λ, α, h1, h2⟩ := view_family_aux (Φ := fun s : G => Φ s) hΦ (fun s => (h s s.2).1) (fun s => (h s s.2).2.1)
    (fun s => (h s s.2).2.2.1) (fun s => (h s s.2).2.2.2) p φ
  set Y : Fld U × G → HField := fun q => pullAdd hWin (Φ q.2) (fun z => φ * p.σ - p.A * (Λ q.2 z).im - p.b * (Λ q.2 z).re - p.σ * α q.2 z) q.1
    with hY
  refine ⟨fun s z => if hs : s ∈ G then Λ ⟨s, hs⟩ z else 0, fun s z => if hs : s ∈ G then α ⟨s, hs⟩ z else 0,
    fun q => if hs : q.1 ∈ G then Y (q.2, ⟨q.1, hs⟩) else 0, ?_, fun s hs => ?_⟩
  · refine measurable_of_restrict_of_restrict_compl (s := Prod.fst ⁻¹' G) (measurable_fst hG) ?_ ?_
    · have h3 : Measurable fun q : (Prod.fst ⁻¹' G : Set (S × Fld U)) => (q.1.2, (⟨q.1.1, q.2⟩ : G)) :=
        (measurable_snd.comp measurable_subtype_coe).prodMk (measurable_fst.comp measurable_subtype_coe).subtype_mk
      have h4 := h2.comp h3
      have : (Prod.fst ⁻¹' G : Set (S × Fld U)).domRestrict (fun q : S × Fld U => if hs : q.1 ∈ G then Y (q.2, ⟨q.1, hs⟩) else 0) =
          Y ∘ fun q : (Prod.fst ⁻¹' G : Set (S × Fld U)) => (q.1.2, (⟨q.1.1, q.2⟩ : G)) := funext fun q => dite_eq_left q.2
      rw [this]; exact h4
    · have : ((Prod.fst ⁻¹' G : Set (S × Fld U))ᶜ).domRestrict (fun q : S × Fld U => if hs : q.1 ∈ G then Y (q.2, ⟨q.1, hs⟩) else 0) =
          fun _ => 0 := funext fun q => dite_eq_right q.2
      rw [this]; exact measurable_const
  · obtain ⟨h3, h4, h5⟩ := h1 ⟨s, hs⟩
    simp only [dite_eq_left hs]
    exact ⟨h3, h4, h5, fun f => rfl⟩

end IGBlueprint.Lib.N37_4Fin
