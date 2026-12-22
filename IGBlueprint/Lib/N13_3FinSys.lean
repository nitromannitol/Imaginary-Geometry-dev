import IGBlueprint.Lib.N13_3FinSym

/-!
# Node 13.3: two conditional laws, abstractly

`Sys`: points `x` with a label `e x` (the pair of end segments), shields `s` drawn from `x` by `ks`, a new point drawn
by `kg` from the shields and the label, and a reference law `kb` that depends on the label only. The functions `a` and
`b` are the densities of the conditional laws of a point given its label, without and with the shields. `Bal`: the law
of a point with its shields has the density `b` given the shields and the label. `sym_TT`: the exchange of the point
with a second point drawn given the shields and the label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace IGBlueprint.Lib.N13_3Fin

variable {X S E : Type} [MeasurableSpace X] [MeasurableSpace S]

/-- The data of the two conditional laws. -/
structure Sys (X S E : Type) [MeasurableSpace X] [MeasurableSpace S] where
  e : X → E
  X₀ : Set X
  Gd : Set (X × S)
  kb : Kernel X X
  ks : Kernel X S
  kg : Kernel (X × S) X
  a : X → ℝ≥0∞
  b : X × S → ℝ≥0∞

namespace Sys

structure Ok (T : Sys X S E) : Prop where
  pb : IsMarkovKernel T.kb
  ps : IsMarkovKernel T.ks
  pg : IsMarkovKernel T.kg
  mX : MeasurableSet T.X₀
  mG : MeasurableSet T.Gd
  mE : MeasurableSet {w : X × X | T.e w.1 = T.e w.2}
  ma : Measurable T.a
  mb : Measurable T.b
  a0 : ∀ x, T.a x ≠ 0
  at' : ∀ x, T.a x ≠ ⊤
  b0 : ∀ w, T.b w ≠ 0
  bt : ∀ w, T.b w ≠ ⊤
  hs : ∀ x ∈ T.X₀, ∀ᵐ s ∂T.ks x, (x, s) ∈ T.Gd
  g0 : ∀ w ∈ T.Gd, w.1 ∈ T.X₀
  hg : ∀ w ∈ T.Gd, ∀ᵐ y ∂T.kg w, (y, w.2) ∈ T.Gd ∧ T.e y = T.e w.1
  hb : ∀ x ∈ T.X₀, ∀ᵐ y ∂T.kb x, y ∈ T.X₀ ∧ T.e y = T.e x
  eg : ∀ x y s, (x, s) ∈ T.Gd → (y, s) ∈ T.Gd → T.e x = T.e y → T.kg (x, s) = T.kg (y, s)
  eb : ∀ x y, x ∈ T.X₀ → y ∈ T.X₀ → T.e x = T.e y → T.kb x = T.kb y
  dm : ∀ w ∈ T.Gd, T.kg w ≪ T.kb w.1
  ov : ∀ x y, x ∈ T.X₀ → y ∈ T.X₀ → T.e x = T.e y →
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ μ ≪ T.ks x ∧ μ ≪ T.ks y

variable (T : Sys X S E)

/-- The product of the two densities, and its share. -/
def l (z : (X × S) × X) : ℝ≥0∞ := T.a z.1.1 * T.b (z.2, z.1.2)
def θ (z : (X × S) × X) : ℝ≥0∞ := T.l z * (T.l z + T.l (sw z))⁻¹
/-- The two total masses. -/
def q (w : X × S) : ℝ≥0∞ := ∫⁻ y, T.b (y, w.2) ∂T.kg w
def q0 (x : X) : ℝ≥0∞ := ∫⁻ y, T.a y ∂T.kb x

/-- Both points fit the shields and have the same label. -/
def W (z : (X × S) × X) : Prop := z.1 ∈ T.Gd ∧ (z.2, z.1.2) ∈ T.Gd ∧ T.e z.2 = T.e z.1.1

/-- The conditional law of the point given the shields and the label. -/
def Bal (ν : Measure X) : Prop := (∀ᵐ w ∂ν ⊗ₘ T.ks, T.q w < ⊤) ∧ ∀ Λ : X × S → ℝ≥0∞, Measurable Λ →
  ∫⁻ w, Λ w ∂ν ⊗ₘ T.ks = ∫⁻ w, (T.q w)⁻¹ * ∫⁻ y, T.b (y, w.2) * Λ (y, w.2) ∂T.kg w ∂ν ⊗ₘ T.ks

/-- A point, its shields, and a second point drawn given the shields and the label. -/
def TT (ν : Measure X) : Measure ((X × S) × X) :=
  (Sg T.ks T.kg ν).withDensity fun z => T.b (z.2, z.1.2) * (T.q z.1)⁻¹

variable {T} (h : T.Ok)
include h

theorem mb2 : Measurable fun z : (X × S) × X => T.b (z.2, z.1.2) :=
  h.mb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

theorem ml : Measurable T.l := (h.ma.comp (measurable_fst.comp measurable_fst)).mul (mb2 h)

theorem mθ : Measurable T.θ := (ml h).mul ((ml h).add ((ml h).comp measurable_sw)).inv

theorem mq : Measurable T.q := by
  have := h.pg
  exact (mb2 h).lintegral_kernel_prod_right' (κ := T.kg)

theorem mq0 : Measurable T.q0 := h.ma.lintegral_kernel

theorem l_pos (z : (X × S) × X) : T.l z ≠ 0 := mul_ne_zero (h.a0 _) (h.b0 _)
theorem l_top (z : (X × S) × X) : T.l z ≠ ⊤ := ENNReal.mul_ne_top (h.at' _) (h.bt _)
theorem ls_pos (z : (X × S) × X) : T.l z + T.l (sw z) ≠ 0 := fun h' => l_pos h z (add_eq_zero.1 h').1
theorem ls_top (z : (X × S) × X) : T.l z + T.l (sw z) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨l_top h _, l_top h _⟩

theorem θ_pos (z : (X × S) × X) : T.θ z ≠ 0 :=
  mul_ne_zero (l_pos h z) (ENNReal.inv_ne_zero.2 (ls_top h z))

theorem θ_le (z : (X × S) × X) : T.θ z ≤ 1 := by
  unfold θ
  rw [← ENNReal.mul_inv_cancel (ls_pos h z) (ls_top h z)]
  exact mul_le_mul_left (le_add_right le_rfl) _

theorem q_pos (w : X × S) : T.q w ≠ 0 := by
  have := h.pg
  intro h0
  have h1 : Measurable fun y => T.b (y, w.2) := h.mb.comp measurable_prodMk_right
  obtain ⟨y, hy⟩ := ((lintegral_eq_zero_iff h1).1 h0).exists
  exact h.b0 _ hy

theorem q_eq {x y : X} {s : S} (h1 : (x, s) ∈ T.Gd) (h2 : (y, s) ∈ T.Gd) (h3 : T.e x = T.e y) :
    T.q (x, s) = T.q (y, s) := by unfold q; rw [h.eg x y s h1 h2 h3]

theorem q0_eq {x y : X} (h1 : x ∈ T.X₀) (h2 : y ∈ T.X₀) (h3 : T.e x = T.e y) : T.q0 x = T.q0 y := by
  unfold q0; rw [h.eb x y h1 h2 h3]

theorem mW : MeasurableSet {z | T.W z} :=
  (measurable_fst h.mG).inter (((measurable_snd.prodMk (measurable_snd.comp measurable_fst)) h.mG).inter
    ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)) h.mE))

omit h in
theorem W_sw {z : (X × S) × X} (hz : T.W z) : T.W (sw z) := ⟨hz.2.1, hz.1, hz.2.2.symm⟩

theorem ae_Gd {μ : Measure X} [SFinite μ] (hμ : ∀ᵐ x ∂μ, x ∈ T.X₀) : ∀ᵐ w ∂μ ⊗ₘ T.ks, w ∈ T.Gd := by
  have := h.ps
  exact (Measure.ae_compProd_iff h.mG).2 (hμ.mono fun x hx => h.hs x hx)

theorem ae_W {μ : Measure X} [SFinite μ] (hμ : ∀ᵐ x ∂μ, x ∈ T.X₀) : ∀ᵐ z ∂Sg T.ks T.kg μ, T.W z := by
  have := h.ps
  have := h.pg
  refine (Sg_ae μ (mW h)).2 (hμ.mono fun x hx => (h.hs x hx).mono fun s hs => ?_)
  exact (h.hg _ hs).mono fun y hy => ⟨hs, hy.1, hy.2⟩

omit h in
theorem ae_bind {μ : Measure X} {p : X → Prop} (hp : MeasurableSet {x | p x}) (h1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂T.kb x, p y) :
    ∀ᵐ y ∂μ.bind T.kb, p y := by
  refine ae_iff.2 ?_
  change μ.bind T.kb {x | p x}ᶜ = 0
  rw [Measure.bind_apply hp.compl T.kb.aemeasurable]
  refine (lintegral_eq_zero_iff (T.kb.measurable_coe hp.compl)).2 (h1.mono fun x hx => ae_iff.1 hx)

theorem bind_X₀ {μ : Measure X} (hμ : ∀ᵐ x ∂μ, x ∈ T.X₀) : ∀ᵐ y ∂μ.bind T.kb, y ∈ T.X₀ :=
  ae_bind h.mX (hμ.mono fun x hx => (h.hb x hx).mono fun _ hy => hy.1)

/-- The law of the second point, symmetric in the two points. -/
theorem TT_form {ν : Measure X} [SFinite ν] (h0 : ∀ᵐ x ∂ν, x ∈ T.X₀) (hB : T.Bal ν) {Λ : (X × S) × X → ℝ≥0∞}
    (hΛ : Measurable Λ) : ∫⁻ z, Λ z ∂T.TT ν = ∫⁻ w, (T.q w)⁻¹ * ((T.q w)⁻¹ *
      ∫⁻ y, ∫⁻ y', T.b (y, w.2) * (T.b (y', w.2) * Λ ((y, w.2), y')) ∂T.kg w ∂T.kg w) ∂ν ⊗ₘ T.ks := by
  have := h.ps
  have := h.pg
  have m1 := mb2 h
  have m2 : Measurable fun z : (X × S) × X => (T.q z.1)⁻¹ := ((mq h).comp measurable_fst).inv
  have m3 : Measurable fun z : (X × S) × X => T.b (z.2, z.1.2) * Λ z := m1.mul hΛ
  set Λ1 : X × S → ℝ≥0∞ := fun w => (T.q w)⁻¹ * ∫⁻ y, T.b (y, w.2) * Λ (w, y) ∂T.kg w with hΛ1
  have mΛ1 : Measurable Λ1 := (mq h).inv.mul (m3.lintegral_kernel_prod_right' (κ := T.kg))
  have e1 : ∫⁻ z, Λ z ∂T.TT ν = ∫⁻ w, Λ1 w ∂ν ⊗ₘ T.ks := by
    have m7 : Measurable fun z : (X × S) × X => T.b (z.2, z.1.2) * (T.q z.1)⁻¹ := m1.mul m2
    unfold TT Sg
    rw [wd_lint m7 hΛ, Measure.lintegral_compProd (f := fun z => _ * Λ z) (m7.mul hΛ)]
    refine lintegral_congr fun w => ?_
    show _ = (T.q w)⁻¹ * _
    have m8 : Measurable fun y => T.b (y, w.2) * Λ (w, y) := m3.comp measurable_prodMk_left
    rw [← lintegral_const_mul _ m8]
    refine lintegral_congr fun y => ?_
    show T.b (y, w.2) * (T.q w)⁻¹ * Λ (w, y) = (T.q w)⁻¹ * (T.b (y, w.2) * Λ (w, y))
    ring
  rw [e1, hB.2 _ mΛ1]
  refine lintegral_congr_ae ((ae_Gd h h0).mono fun w hw => ?_)
  show (T.q w)⁻¹ * _ = (T.q w)⁻¹ * _
  congr 1
  have m4 : Measurable fun z : X × X => T.b (z.2, w.2) * Λ ((z.1, w.2), z.2) :=
    (h.mb.comp (measurable_snd.prodMk measurable_const)).mul
      (hΛ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  have m5 : Measurable fun y => T.b (y, w.2) := h.mb.comp measurable_prodMk_right
  have m7 : ∀ y, Measurable fun y' => T.b (y', w.2) * Λ ((y, w.2), y') := fun y => m4.comp measurable_prodMk_left
  have m6 : Measurable fun y => ∫⁻ y', T.b (y', w.2) * Λ ((y, w.2), y') ∂T.kg w := m4.lintegral_prod_right'
  have e2 : ∀ᵐ y ∂T.kg w, T.b (y, w.2) * Λ1 (y, w.2) =
      (T.q w)⁻¹ * ∫⁻ y', T.b (y, w.2) * (T.b (y', w.2) * Λ ((y, w.2), y')) ∂T.kg w := by
    filter_upwards [h.hg w hw] with y hy
    show T.b (y, w.2) * ((T.q (y, w.2))⁻¹ * ∫⁻ y', T.b (y', w.2) * Λ ((y, w.2), y') ∂T.kg (y, w.2)) = _
    rw [q_eq h hy.1 hw hy.2, h.eg _ _ _ hy.1 hw hy.2, lintegral_const_mul _ (m7 y)]
    exact mul_left_comm _ _ _
  rw [lintegral_congr_ae e2, lintegral_const_mul]
  simp only [fun y => lintegral_const_mul (μ := T.kg w) (T.b (y, w.2)) (m7 y)]
  exact m5.mul m6

/-- **The exchange of the two points.** -/
theorem sym_TT {ν : Measure X} [SFinite ν] (h0 : ∀ᵐ x ∂ν, x ∈ T.X₀) (hB : T.Bal ν) : Sym (T.TT ν) := fun Λ hΛ => by
  have := h.pg
  have hΛ' : Measurable fun z => Λ (sw z) := hΛ.comp measurable_sw
  rw [TT_form h h0 hB hΛ, TT_form h h0 hB hΛ']
  refine lintegral_congr fun w => ?_
  congr 2
  have m4 : Measurable fun z : X × X => T.b (z.1, w.2) * (T.b (z.2, w.2) * Λ ((z.1, w.2), z.2)) :=
    (h.mb.comp (measurable_fst.prodMk measurable_const)).mul ((h.mb.comp (measurable_snd.prodMk measurable_const)).mul
      (hΛ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)))
  rw [lintegral_lintegral_swap m4.aemeasurable]
  refine lintegral_congr fun y => lintegral_congr fun y' => ?_
  show T.b (y', w.2) * (T.b (y, w.2) * Λ ((y', w.2), y)) = T.b (y, w.2) * (T.b (y', w.2) * Λ ((y', w.2), y))
  exact mul_left_comm _ _ _

end Sys

end IGBlueprint.Lib.N13_3Fin
