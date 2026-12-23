import IGBlueprint.Lib.N53_1FinEPas

/-!
# Node 53.1, `BoundStep`: a loop around zero

`wind`: a closed curve `exp ∘ g` whose logarithm grows by `2πi` meets each path from zero to a point farther away than the curve. `loop_bdd`: so if the path in the
logarithmic plane has been at two points which differ by `2πi`, the component of zero is bounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin

/-- **The winding argument.** -/
theorem wind {g : ℝ → ℂ} (hg : Continuous g) (h1 : g 1 = deck 1 (g 0)) {y : ℝ → ℂ} (hy : Continuous y) (y0 : y 0 = 0)
    (hR : ∀ s ∈ Icc (0:ℝ) 1, ‖Complex.exp (g s)‖ < ‖y 1‖) : ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, Complex.exp (g s) = y t := by
  by_contra hn
  push Not at hn
  -- the homotopy of the distance vector and its logarithm
  let F : C(I × I, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨Complex.exp (g x.2) - y x.1, sub_ne_zero.2 (hn x.2 x.2.2 x.1 x.1.2)⟩, by fun_prop⟩
  let f : C(I, ℂ) := ⟨fun s => g s, by fun_prop⟩
  have F0 : ∀ a : I, F (0, a) = (⟨Complex.exp (f a), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := fun a => Subtype.ext (by
    show Complex.exp (g a) - y ((0:I):ℝ) = Complex.exp (g a); rw [show ((0:I):ℝ) = 0 from rfl, y0, sub_zero])
  let M := Complex.isCoveringMap_exp.liftHomotopy F f F0
  have hM : ∀ t s : I, Complex.exp (M (t, s)) = Complex.exp (g s) - y t := fun t s =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F f F0) (t, s))
  have hM0 : ∀ s : I, M (0, s) = g s := fun s => Complex.isCoveringMap_exp.liftHomotopy_zero F f F0 s
  -- the difference of the ends is constant
  let e : ℝ → I := projIcc 0 1 zero_le_one
  have he : Continuous e := continuous_projIcc
  have ee : ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1), e t = ⟨t, ht⟩ := fun ht => projIcc_of_mem _ ht
  have e1 : Complex.exp (g 1) = Complex.exp (g 0) := by rw [h1, N29_1.exp_deck]
  obtain ⟨n, hn1⟩ := lift_deck (f := fun t => M (e t, 1)) (g := fun t => M (e t, 0)) (by fun_prop) (by fun_prop) fun t ht => by
    show Complex.exp (M (e t, 1)) = Complex.exp (M (e t, 0))
    rw [hM, hM]; show Complex.exp (g 1) - _ = Complex.exp (g 0) - _; rw [e1]
  have i0' : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1' : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have n1 : n = 1 := by
    have h2 : M (e 0, 1) = deck n (M (e 0, 0)) := hn1 0 i0'
    rw [ee i0', show (⟨0, i0'⟩ : I) = 0 from rfl, hM0, hM0] at h2
    have h3 : g 1 = deck n (g 0) := h2
    rw [h1] at h3
    exact (deck_inj' h3).symm
  -- far away there is a single-valued logarithm
  have hy1 : y 1 ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hR 0 i0'))
  have hsl : ∀ s ∈ Icc (0:ℝ) 1, 1 - Complex.exp (g s) / y 1 ∈ Complex.slitPlane := fun s hs => by
    refine .inl ?_
    have h2 : ‖Complex.exp (g s) / y 1‖ < 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hy1)).2 (hR s hs)
    have := (Complex.re_le_norm (Complex.exp (g s) / y 1)).trans_lt h2
    simp only [Complex.sub_re, Complex.one_re]; linarith
  obtain ⟨m, hm⟩ := lift_deck (f := fun s => M (1, e s)) (g := fun s => Complex.log (1 - Complex.exp (g s) / y 1) + Complex.log (-y 1)) (by fun_prop)
    (((by fun_prop : Continuous fun s => 1 - Complex.exp (g s) / y 1).continuousOn.clog hsl).add continuousOn_const) fun s hs => by
      show Complex.exp (M (1, e s)) = _
      rw [hM, ee hs, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hsl s hs)), Complex.exp_log (neg_ne_zero.2 hy1)]
      show Complex.exp (g s) - y 1 = _
      field_simp; ring
  have k0 : M (1, e 0) = _ := hm 0 i0'
  have k1 : M (1, e 1) = _ := hm 1 i1'
  simp only [e1] at k1
  have k2 : M (e 1, 1) = deck n (M (e 1, 0)) := hn1 1 i1'
  rw [ee i0'] at k0
  rw [ee i1'] at k1 k2
  have k3 : M (1, 1) = deck 0 (M (1, 0)) := by
    rw [show deck 0 (M (1, 0)) = M (1, 0) by simp [deck]]
    exact k1.trans k0.symm
  have k4 : M (1, 1) = deck n (M (1, 0)) := k2
  rw [k4] at k3
  have := deck_inj' k3
  omega

/-- **The component of zero is bounded** after a turn. -/
theorem loop_bdd {S : ℝ → ℂ} (cS : Continuous S) {x t₁ t₂ : ℝ} (hc : IsClosed (Phy S x)) (h1 : t₁ ≤ x) (h2 : t₂ ≤ x) (e : S t₂ = deck 1 (S t₁)) :
    Bornology.IsBounded (pt ⁻¹' Zc (Phy S x)) := by
  set g : ℝ → ℂ := fun s => S (t₁ + s * (t₂ - t₁)) with hg
  have cg : Continuous g := by fun_prop
  have hgP : ∀ s ∈ Icc (0:ℝ) 1, pt (Complex.exp (g s)) ∈ Phy S x := fun s hs => by
    refine .inr ⟨t₁ + s * (t₂ - t₁), ?_, rfl⟩
    show _ ≤ x
    nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h1)]
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) (Complex.continuous_exp.comp cg).continuousOn
  set U : Set ℂ := pt ⁻¹' Zc (Phy S x) with hU
  have oU : IsOpen U := (zc_open hc).preimage OnePoint.continuous_coe
  have eU : pt '' U = Zc (Phy S x) := image_preimage_eq_of_subset fun y hy => by
    induction y using OnePoint.rec with
    | infty => exact absurd (.inl rfl) (zc_sub _ hy)
    | coe w => exact ⟨w, rfl⟩
  have h0 : (0:ℂ) ∈ U := mem_connectedComponentIn (F := (Phy S x)ᶜ) (zero_off S x)
  have cU : IsConnected U := ⟨⟨0, h0⟩, OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 (by
    rw [show OnePoint.some '' U = _ from eU]; exact isPreconnected_connectedComponentIn)⟩
  refine isBounded_iff_forall_norm_le.2 ⟨R, fun z hz => ?_⟩
  by_contra hzR
  obtain ⟨γ, hγ⟩ := ((oU.isConnected_iff_isPathConnected).1 cU).joinedIn 0 h0 z hz
  obtain ⟨s, hs, t, ht, est⟩ := wind cg (by simp [hg, e]) (y := γ.extend) γ.continuous_extend (by simp) fun s hs => by
    rw [γ.extend_one]; exact (hR s hs).trans_lt (not_le.1 hzR)
  have h3 : γ.extend t ∈ U := by rw [γ.extend_apply ht]; exact hγ _
  rw [← est] at h3
  exact zc_sub _ h3 (hgP s hs)

end IGBlueprint.Lib.N53_1Fin
