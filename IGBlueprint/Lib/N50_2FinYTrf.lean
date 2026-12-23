import IGBlueprint.Lib.N50_2FinYCel

/-!
# Node 50.2, step `LowStep`: the field of a lower disk under a similarity of the plane

`low_sim`: if the charts of two lenses agree up to a similarity of the plane and a dilation of the half-plane, then the lower fields agree up to the
dilation and a multiple of the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N4_6FieldCompose (pullAdd_comp pullAdd_rule)
open IGBlueprint.Lib.N36_2Fin (prj arl)

theorem id_shift {U : Window} (c : ℝ) (h : Fld U) : pullAdd U (fun z => z) (fun _ => c) h = shift h c := by
  obtain ⟨P, h1, h2, -, h4⟩ := pullAdd_rule (U := U) (V := U) (f := fun z => z) (b := fun _ => c) differentiable_id.differentiableOn (injOn_id _) (mapsTo_id _)
    continuousOn_const
  refine N25_2.fld_ext fun φ => ?_
  have e : P φ = φ := by
    ext z
    by_cases hz : z ∈ points U
    · have := h4 φ z hz
      simpa using this
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hz (φ.tsupport_subset ht),
        image_eq_zero_of_notMem_tsupport fun ht => hz ((P φ).tsupport_subset ht)]
  rw [h2, e, N25_2Pin.shift_apply, integral_const_mul]; rfl

variable {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}

theorem pull_sh (hf : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (c : ℝ) (h : Fld U) : pullAdd V f b (shift h c) = pullAdd V f (fun z => c + b z) h := by
  rw [← id_shift c h]
  exact pullAdd_comp (f := fun z => z) (a := fun _ => c) differentiable_id.differentiableOn (injOn_id _) (mapsTo_id _) continuousOn_const hf hi hm hb h

theorem sh_pull (hf : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (c : ℝ) (h : Fld U) : shift (pullAdd V f b h) c = pullAdd V f (fun z => b z + c) h := by
  rw [← id_shift c]
  exact pullAdd_comp (g := fun z => z) (b := fun _ => c) hf hi hm hb differentiable_id.differentiableOn (injOn_id _) (mapsTo_id _) continuousOn_const h

theorem in_shift (k c : ℝ) (g : HField) : signedIn k (shift g c) = shift (signedIn k g) (-c) := by
  have hb : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) H :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul fun z hz => (Complex.continuousAt_arg (.inr (ne_of_gt hz))).continuousWithinAt))
  have e : -(shift g c) = shift (-g) (-c) := by
    refine N25_2.fld_ext fun φ => ?_
    show -(shift g c φ) = _
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
    show _ = -(g φ) + _
    ring
  show pullAdd hWin _ _ (-(shift g c)) = shift (pullAdd hWin _ _ _) _
  rw [e]
  refine (pull_sh N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J hb _ _).trans ((sh_pull N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J hb _ _).trans ?_).symm
  congr 1; funext z; ring

theorem scale_shift {s : ℝ} (hs : 0 < s) (c : ℝ) (g : HField) : scaleField s (shift g c) = shift (scaleField s g) c := by
  obtain ⟨h1, h2⟩ := N36_2Fin.Scl.bij_scale hs
  show pullAdd hWin _ (0 : ℂ → ℝ) _ = shift (pullAdd hWin _ (0 : ℂ → ℝ) _) c
  refine (pull_sh (U := hWin) (V := hWin) h1 h2.injOn h2.mapsTo continuousOn_const c g).trans
    ((sh_pull (U := hWin) (V := hWin) h1 h2.injOn h2.mapsTo continuousOn_const c g).trans ?_).symm
  congr 1; funext z; exact add_comm _ _

theorem in_scale (k : ℝ) {s : ℝ} (hs : 0 < s) (g : HField) : signedIn k (scaleField s g) = scaleField s⁻¹ (signedIn k g) := by
  have hb : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) H :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul fun z hz => (Complex.continuousAt_arg (.inr (ne_of_gt hz))).continuousWithinAt))
  obtain ⟨h1, h2⟩ := N36_2Fin.Scl.bij_scale hs
  obtain ⟨g1, g2⟩ := N36_2Fin.Scl.bij_scale (inv_pos.2 hs)
  have e : -(scaleField s g) = scaleField s (-g) := by
    refine Eq.trans ?_ (N34_5FinDsk.pull_neg (U := hWin) (V := hWin) (b := fun _ => 0) h1 h2.injOn h2.mapsTo continuousOn_const g).symm
    show -(pullAdd hWin _ _ _) = -(pullAdd hWin _ _ _)
    congr 2; funext z; simp
  show pullAdd hWin _ _ (-(scaleField s g)) = pullAdd hWin _ _ (pullAdd hWin _ _ _)
  rw [e]
  refine (pullAdd_comp (U := hWin) (V := hWin) (W := hWin) h1 h2.injOn h2.mapsTo continuousOn_const N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J hb _).trans
    ((pullAdd_comp (U := hWin) (V := hWin) (W := hWin) N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J hb g1 g2.injOn g2.mapsTo continuousOn_const _).trans ?_).symm
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z _ => ?_) fun z _ => ?_
  · show -(((s⁻¹ : ℝ) : ℂ) * z)⁻¹ = (s : ℂ) * -z⁻¹
    push_cast; rw [mul_inv, inv_inv]; ring
  · show chi k * (π - 2 * (((s⁻¹ : ℝ) : ℂ) * z).arg) + 0 = 0 + chi k * (π - 2 * z.arg)
    rw [Complex.arg_real_mul _ (inv_pos.2 hs)]; ring

variable {k : ℝ} {l₁ l₂ : Lens} {a β w p : ℂ} {s : ℝ}

/-- The regular field, in the plane, of two lenses. -/
theorem uns_sim (hk : 0 < k) (v₁ : l₁.valid) (v₂ : l₂.valid) (i₁ : InjOn l₁.project H) (i₂ : InjOn l₂.project H) (ha : a ≠ 0) (hs : 0 < s)
    (e : ∀ x ∈ H, a * (l₂.project x + p) + β = l₁.project (s * x) + w) :
    ∃ n : ℤ, ∀ h : PlaneField, l₂.unsigned k p (pullAdd ⊤ (fun z => a * z) (fun _ => -chi k * a.arg) (moveField ⊤ β 0 h)) =
      shift (scaleField s (l₁.unsigned k w h)) (n * period k) := by
  have ab := N34_5FinDsk.lift_conf v₂
  have hF₁ : DifferentiableOn ℂ (prj l₁ w) H := (N36_2Fin.prj_diff v₁).add_const w
  have hF₂ : DifferentiableOn ℂ (prj l₂ p) H := (N36_2Fin.prj_diff v₂).add_const p
  have j₁ : InjOn (prj l₁ w) H := fun x hx y hy h => i₁ hx hy (add_right_cancel h)
  have j₂ : InjOn (prj l₂ p) H := fun x hx y hy h => i₂ hx hy (add_right_cancel h)
  obtain ⟨h1, h2⟩ := N36_2Fin.Scl.bij_scale hs
  obtain ⟨c1, c2⟩ := N36_2Fin.arl_spec v₁ w
  obtain ⟨d1, d2⟩ := N36_2Fin.arl_spec v₂ p
  obtain ⟨n, hn⟩ := N29_7Fin.arg_const N29_7Fin.convex_H.isPreconnected (x := fun x => a.arg + arl l₂ x) (y := fun x => arl l₁ (s * x))
    (z := fun x => a * deriv (prj l₂ p) x) (continuousOn_const.add d1) (c1.comp h1.continuousOn h2.mapsTo)
    (fun x hx => N27_2.arg_mul ⟨ha, (Complex.norm_mul_exp_arg_mul_I a).symm⟩ (d2 x hx)) fun x hx => by
      have o : H ∈ 𝓝 x := hWin.isOpen.mem_nhds hx
      have e1 : HasDerivAt (fun x => a * prj l₂ p x + β) (a * deriv (prj l₂ p) x) x :=
        (((hF₂ x hx).differentiableAt o).hasDerivAt.const_mul a).add_const β
      have hx' : (s : ℂ) * x ∈ H := h2.mapsTo hx
      have e2 : HasDerivAt (fun x => prj l₁ w (s * x)) (deriv (prj l₁ w) (s * x) * s) x :=
        (((hF₁ _ hx').differentiableAt (hWin.isOpen.mem_nhds hx')).hasDerivAt).comp x (by simpa using (hasDerivAt_id x).const_mul (s : ℂ))
      have e3 : a * deriv (prj l₂ p) x = deriv (prj l₁ w) (s * x) * s :=
        (e1.congr_of_eventuallyEq (by filter_upwards [o] with y hy; exact (e y hy).symm)).unique e2
      rw [e3]
      obtain ⟨q1, q2⟩ := c2 _ hx'
      refine ⟨mul_ne_zero q1 (Complex.ofReal_ne_zero.2 hs.ne'), ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      conv_lhs => rw [q2]
      push_cast; ring
  refine ⟨-n, fun h => ?_⟩
  have m1 : ContinuousOn (fun x => -chi k * arl l₂ x) H := continuousOn_const.mul d1
  have m2 : ContinuousOn (fun x => -chi k * arl l₁ x) H := continuousOn_const.mul c1
  have m3 : ContinuousOn (fun x => -chi k * arl l₁ (s * x) + 0) H := (m2.comp h1.continuousOn h2.mapsTo).add continuousOn_const
  have hsF : DifferentiableOn ℂ (prj l₁ w ∘ fun x : ℂ => (s : ℂ) * x) H := hF₁.comp h1 h2.mapsTo
  have hsj : InjOn (prj l₁ w ∘ fun x : ℂ => (s : ℂ) * x) H := j₁.comp h2.injOn h2.mapsTo
  have r1 : l₂.unsigned k p (pullAdd ⊤ (fun z => a * z) (fun _ => -chi k * a.arg) (moveField ⊤ β 0 h)) =
      pullAdd hWin (fun x => a * prj l₂ p x + β) (fun x => (0 + -chi k * a.arg) + -chi k * arl l₂ x) h := by
    rw [N36_2Fin.uns_eq hk v₂ i₂]
    unfold moveField
    rw [pullAdd_comp (by fun_prop) (add_left_injective β).injOn (fun _ _ => mem_univ _) continuousOn_const (by fun_prop)
      (mul_right_injective₀ ha).injOn (fun _ _ => mem_univ _) continuousOn_const,
      pullAdd_comp (W := hWin) (by fun_prop) ((add_left_injective β).comp (mul_right_injective₀ ha)).injOn (fun _ _ => mem_univ _) continuousOn_const
        hF₂ j₂ (fun _ _ => mem_univ _) m1]
    rfl
  have r2 : scaleField s (l₁.unsigned k w h) = pullAdd hWin (prj l₁ w ∘ fun x : ℂ => (s : ℂ) * x) (fun x => -chi k * arl l₁ (s * x) + 0) h := by
    rw [N36_2Fin.uns_eq hk v₁ i₁]
    exact pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) hF₁ j₁ (fun _ _ => mem_univ _) m2 h1 h2.injOn h2.mapsTo continuousOn_const h
  rw [r1, r2, sh_pull (U := ⊤) (V := hWin) hsF hsj (fun _ _ => mem_univ _) m3]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun x hx => e x hx) fun x hx => ?_
  have h3 : a.arg + arl l₂ x = arl l₁ (s * x) + n * (2 * π) := hn x hx
  show (0 + -chi k * a.arg) + -chi k * arl l₂ x = -chi k * arl l₁ (s * x) + 0 + (((-n : ℤ) : ℝ)) * (2 * π * chi k)
  push_cast
  linear_combination -chi k * h3

end IGBlueprint.Lib.N50_2Fin.LowY
