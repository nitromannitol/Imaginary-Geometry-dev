import IGBlueprint.Lib.N13_3FinCts

/-!
# Node 13.3: the exchange at every pair of end segments

`stc_mul`: the share `θ` times a bounded continuous test is continuous when the end segments converge as well.
`ext_all`: if the exchange is symmetric at almost every label of a law whose end segments have full support, then it is
symmetric at every label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory BoundedContinuousFunction

namespace IGBlueprint.Lib.N13_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N13_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k n : ℝ} {p : Profile} {T : Sys Curve Shields StubPair}

theorem fa_lim (hp : p.valid) (hw : p.one = none) (hn : 0 < n) {x : ℕ → Curve} {a : Curve} (hx : ∀ i, Middle (x i))
    (ha : Middle a) (hl : Tendsto x atTop (𝓝 a))
    (hs : Tendsto (fun i => takeStubs n (x i)) atTop (𝓝 (takeStubs n a))) :
    Tendsto (fun i => fa k n p (x i)) atTop (𝓝 (fa k n p a)) := by
  have e : ∀ {x}, Middle x → fa k n p x = whole.density p k (takeStubs n x) x := fun {x} hx =>
    ite_eq_left (show x ∈ Md from hx)
  rw [e ha]
  simp only [fun i => e (hx i)]
  exact (dens_lim hp hw k (adm_none ha hn) (U := fun _ => whole) (fun i => adm_none (hx i) hn) (approaches_self whole)
    ((continuous_fst.tendsto _).comp hs) ((continuous_snd.tendsto _).comp hs) hl).2

theorem fb_lim (hp : p.valid) (hw : p.one = none) (hn : 0 < n) {x : ℕ → Curve × Shields} {a : Curve × Shields}
    (hx : ∀ i, x i ∈ GP) (ha : a ∈ GP) (hl : Tendsto x atTop (𝓝 a))
    (hs : Tendsto (fun i => takeStubs n (x i).1) atTop (𝓝 (takeStubs n a.1))) :
    Tendsto (fun i => fb k n p (x i)) atTop (𝓝 (fb k n p a)) := by
  have e : ∀ {x}, x ∈ GP → fb k n p x = (ch x.2).density p k (takeStubs n x.1) x.1 := fun {x} hx => ite_eq_left hx
  rw [e ha]
  simp only [fun i => e (hx i)]
  exact (dens_lim hp hw k (adm_gp ha hn) (U := fun i => ch (x i).2) (fun i => adm_gp (hx i) hn) (appr hl)
    ((continuous_fst.tendsto _).comp hs) ((continuous_snd.tendsto _).comp hs) ((continuous_fst.tendsto _).comp hl)).2

/-- The product of the two densities, as a real number. -/
def lr (k n : ℝ) (p : Profile) (z : (Curve × Shields) × Curve) : ℝ := fa k n p z.1.1 * fb k n p (z.2, z.1.2)
/-- Its share, as a real number. -/
def th (k n : ℝ) (p : Profile) (z : (Curve × Shields) × Curve) : ℝ := lr k n p z * (lr k n p z + lr k n p (sw z))⁻¹

theorem lr_pos (hp : p.valid) (hw : p.one = none) (hn : 0 < n) (z : (Curve × Shields) × Curve) : 0 < lr k n p z :=
  mul_pos (fa_pos hp hw hn _) (fb_pos hp hw hn _)

theorem th_pos (hp : p.valid) (hw : p.one = none) (hn : 0 < n) (z : (Curve × Shields) × Curve) : 0 < th k n p z :=
  mul_pos (lr_pos hp hw hn _) (inv_pos.2 (add_pos (lr_pos hp hw hn _) (lr_pos hp hw hn _)))

theorem th_le (hp : p.valid) (hw : p.one = none) (hn : 0 < n) (z : (Curve × Shields) × Curve) : th k n p z ≤ 1 := by
  have h1 := lr_pos (k := k) hp hw hn z
  have h2 := lr_pos (k := k) hp hw hn (sw z)
  unfold th
  rw [← div_eq_mul_inv, div_le_one (add_pos h1 h2)]
  linarith

theorem measurable_lr (hp : p.valid) (hw : p.one = none) (hn : 0 < n) : Measurable (lr k n p) :=
  ((measurable_fa hp hw hn).comp (measurable_fst.comp measurable_fst)).mul
    ((measurable_fb hp hw hn).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

theorem measurable_th (hp : p.valid) (hw : p.one = none) (hn : 0 < n) : Measurable (th k n p) :=
  (measurable_lr hp hw hn).mul ((measurable_lr hp hw hn).add ((measurable_lr hp hw hn).comp measurable_sw)).inv

theorem θ_real (hT : Spec k n p T) (hp : p.valid) (hw : p.one = none) (hn : 0 < n) (z : (Curve × Shields) × Curve) :
    T.θ z = ENNReal.ofReal (th k n p z) := by
  have e : ∀ z, T.l z = ENNReal.ofReal (lr k n p z) := fun z => by
    unfold Sys.l lr
    rw [hT.ha, hT.hb, ENNReal.ofReal_mul (fa_pos hp hw hn _).le]
  have h1 := lr_pos (k := k) hp hw hn z
  have h2 := lr_pos (k := k) hp hw hn (sw z)
  unfold Sys.θ th
  rw [e, e, ← ENNReal.ofReal_add h1.le h2.le, ← ENNReal.ofReal_inv_of_pos (add_pos h1 h2), ← ENNReal.ofReal_mul h1.le]

theorem continuous_sw : Continuous (sw : (Curve × Shields) × Curve → (Curve × Shields) × Curve) :=
  (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).prodMk (continuous_fst.comp continuous_fst)

theorem lr_stc (hp : p.valid) (hw : p.one = none) (hn : 0 < n) : StC n (lr k n p) := fun z w hz hw' hl hs => by
  have c1 : Continuous fun z : (Curve × Shields) × Curve => (z.2, z.1.2) :=
    continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  refine (fa_lim hp hw hn (fun i => gp_middle (hz i).1) (gp_middle hw'.1)
    (((continuous_fst.comp continuous_fst).tendsto w).comp hl) hs).mul ?_
  refine fb_lim hp hw hn (fun i => (hz i).2.1) hw'.2.1 ((c1.tendsto w).comp hl) ?_
  show Tendsto (fun i => takeStubs n (z i).2) atTop (𝓝 (takeStubs n w.2))
  rw [hw'.2.2]
  simp only [fun i => (hz i).2.2]
  exact hs

theorem stc_sw {Ψ : (Curve × Shields) × Curve → ℝ} (h : StC n Ψ) : StC n fun z => Ψ (sw z) := fun z w hz hw hl hs => by
  refine h (fun i => sw (z i)) (sw w) (fun i => ⟨(hz i).2.1, (hz i).1, (hz i).2.2.symm⟩)
    ⟨hw.2.1, hw.1, hw.2.2.symm⟩ ((continuous_sw.tendsto w).comp hl) ?_
  show Tendsto (fun i => takeStubs n (z i).2) atTop (𝓝 (takeStubs n w.2))
  rw [hw.2.2]
  simp only [fun i => (hz i).2.2]
  exact hs

theorem th_stc (hp : p.valid) (hw : p.one = none) (hn : 0 < n) : StC n (th k n p) := fun z w hz hw' hl hs => by
  have h1 := lr_stc (k := k) hp hw hn z w hz hw' hl hs
  have h2 := stc_sw (lr_stc (k := k) hp hw hn) z w hz hw' hl hs
  exact h1.mul ((h1.add h2).inv₀ (add_pos (lr_pos hp hw hn _) (lr_pos hp hw hn _)).ne')

theorem stc_mul (hp : p.valid) (hw : p.one = none) (hn : 0 < n) {f : (Curve × Shields) × Curve → ℝ}
    (hf : Continuous f) : StC n fun z => th k n p z * f z := fun z w hz hw' hl hs =>
  (th_stc hp hw hn z w hz hw' hl hs).mul ((hf.tendsto w).comp hl)

/-- Near every middle path there is one with a property that holds almost surely. -/
theorem exists_near {Q : Measure Curve} (hsup : ∀ x, Middle x → ∀ ε > 0,
    0 < (Q.map (takeStubs n)) {f | (takeStubs n x).dist f < ε}) {q : Curve → Prop} (hq : ∀ᵐ x ∂Q, q x) {a : Curve}
    (ha : Middle a) : ∃ x : ℕ → Curve, (∀ i, q (x i)) ∧
      Tendsto (fun i => takeStubs n (x i)) atTop (𝓝 (takeStubs n a)) := by
  have h1 : ∀ i : ℕ, ∃ x, q x ∧ dist (takeStubs n a) (takeStubs n x) < 1 / ((i : ℝ) + 1) := fun i => by
    have h2 := hsup a ha (1 / ((i : ℝ) + 1)) (by positivity)
    have hS : MeasurableSet {f : StubPair | (takeStubs n a).dist f < 1 / ((i : ℝ) + 1)} := by
      have : IsOpen {f : StubPair | dist (takeStubs n a) f < 1 / ((i : ℝ) + 1)} :=
        isOpen_lt (continuous_const.dist continuous_id) continuous_const
      exact this.measurableSet
    rw [Measure.map_apply (measurable_stubs n) hS] at h2
    by_contra hno
    exact h2.ne' (measure_mono_null (fun x hx hqx => hno ⟨x, hqx, hx⟩) (ae_iff.1 hq))
  choose x hx1 hx2 using h1
  refine ⟨x, hx1, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  rw [dist_comm]; exact (hx2 i).le

/-- The integral of a test with the share `θ`, as a real number. -/
theorem lint_real (hT : Spec k n p T) (hp : p.valid) (hw : p.one = none) (hn : 0 < n)
    {f : (Curve × Shields) × Curve → ℝ≥0} (hf : Continuous f) {C : ℝ≥0} (hC : ∀ z, f z ≤ C) (x : Curve) :
    ∫⁻ z, T.θ z * f z ∂Sg T.ks T.kg (T.kb x) =
      ENNReal.ofReal (∫ z, th k n p z * (f z : ℝ) ∂Sg T.ks T.kg (T.kb x)) := by
  have := hT.ok.pb
  have := hT.ok.ps
  have := hT.ok.pg
  have hm : Measurable fun z => th k n p z * (f z : ℝ) :=
    (measurable_th hp hw hn).mul (NNReal.continuous_coe.comp hf).measurable
  rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun z => ?_))
    (.of_forall fun z => mul_nonneg (th_pos hp hw hn z).le (f z).coe_nonneg)]
  · refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (th_pos hp hw hn z).le, θ_real hT hp hw hn, ENNReal.ofReal_coe_nnreal]
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (th_pos hp hw hn z).le (f z).coe_nonneg)]
    exact (mul_le_mul (th_le hp hw hn z) (NNReal.coe_le_coe.2 (hC z)) (f z).coe_nonneg zero_le_one).trans (one_mul _).le

/-- **The exchange is symmetric at every pair of end segments.** -/
theorem ext_all (hT : Spec k n p T) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n)
    {Q : Measure Curve} (hQ : ∀ᵐ x ∂Q, Middle x)
    (hsup : ∀ x, Middle x → ∀ ε > 0, 0 < (Q.map (takeStubs n)) {f | (takeStubs n x).dist f < ε})
    (hstep : ∀ Φ : (Curve × Shields) × Curve → ℝ≥0∞, Measurable Φ → ∀ C : ℝ≥0∞, C ≠ ⊤ → (∀ z, Φ z ≤ C) →
      ∀ᵐ x ∂Q, ∫⁻ z, T.θ z * Φ z ∂Sg T.ks T.kg (T.kb x) = ∫⁻ z, T.θ z * Φ (sw z) ∂Sg T.ks T.kg (T.kb x))
    {a : Curve} (ha : Middle a) : Sym ((Sg T.ks T.kg (T.kb a)).withDensity T.θ) := by
  have := hT.ok.pb
  have := hT.ok.ps
  have := hT.ok.pg
  have hfin := Sys.fin_θ hT.ok (T.kb a)
  have mθ := Sys.mθ hT.ok
  have key : (Sg T.ks T.kg (T.kb a)).withDensity T.θ = ((Sg T.ks T.kg (T.kb a)).withDensity T.θ).map sw := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun Φ => ?_
    have mΦ : Measurable fun z => (Φ z : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp Φ.continuous.measurable
    have mΦ' : Measurable fun z => (Φ (sw z) : ℝ≥0∞) := mΦ.comp measurable_sw
    have hC := BoundedContinuousFunction.NNReal.upper_bound Φ
    have cs : Continuous fun z => Φ (sw z) := Φ.continuous.comp continuous_sw
    rw [lintegral_map mΦ measurable_sw, wd_lint mθ mΦ, wd_lint mθ mΦ',
      lint_real hT hp hw hn Φ.continuous hC, lint_real hT hp hw hn cs (fun z => hC _)]
    obtain ⟨x, hx, hl⟩ := exists_near (n := n) hsup
      (hQ.and (hstep _ mΦ (nndist Φ 0 : ℝ≥0) ENNReal.coe_ne_top fun z => ENNReal.coe_le_coe.2 (hC z))) ha
    have bd : ∀ {f : (Curve × Shields) × Curve → ℝ≥0}, (∀ z, f z ≤ nndist Φ 0) → ∀ z,
        |th k n p z * (f z : ℝ)| ≤ (nndist Φ 0 : ℝ≥0) := fun {f} hf z => by
      rw [abs_of_nonneg (mul_nonneg (th_pos hp hw hn z).le (f z).coe_nonneg)]
      exact (mul_le_mul (th_le hp hw hn z) (NNReal.coe_le_coe.2 (hf z)) (f z).coe_nonneg zero_le_one).trans
        (one_mul _).le
    have lim : ∀ {f : (Curve × Shields) × Curve → ℝ≥0}, Continuous f → (∀ z, f z ≤ nndist Φ 0) →
        Tendsto (fun i => ENNReal.ofReal (∫ z, th k n p z * (f z : ℝ) ∂Sg T.ks T.kg (T.kb (x i)))) atTop
          (𝓝 (ENNReal.ofReal (∫ z, th k n p z * (f z : ℝ) ∂Sg T.ks T.kg (T.kb a)))) := fun {f} hf hb =>
      (ENNReal.continuous_ofReal.tendsto _).comp (sig_lim hT hk hp hn (bd hb)
        ((measurable_th hp hw hn).mul (NNReal.continuous_coe.comp hf).measurable)
        (stc_mul hp hw hn (NNReal.continuous_coe.comp hf)) (fun i => (hx i).1) ha hl)
    refine tendsto_nhds_unique (lim Φ.continuous hC) ((lim cs fun z => hC _).congr
      fun i => ?_)
    have h1 := (hx i).2
    rw [lint_real hT hp hw hn Φ.continuous hC] at h1
    exact ((lint_real hT hp hw hn cs (fun z => hC _) _).symm.trans h1.symm)
  intro Λ hΛ
  conv_lhs => rw [key]
  exact lintegral_map hΛ measurable_sw

end IGBlueprint.Lib.N13_3Fin
