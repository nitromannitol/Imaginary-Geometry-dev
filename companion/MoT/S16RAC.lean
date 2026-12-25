import MoT.S03A11A

/-!
# 16.Ra, part C: a Borel invariant which separates the orbits of `ℂˣ`

`X` is a standard Borel space on which the nonzero complex numbers act (`act a p`, jointly Borel), and `r : X → (0, ∞)` a Borel radius. On the points for which `r (act s p) = r p / |s|`, all `s`, the
orbit is read from a Borel function `J`, exactly invariant on all of `X` (`exists_invariant`). First the rotations: `spin p` is the law of `act (r p · u) p` for uniform `u` on the circle, written by
its distribution function on a copy of `X` in `ℝ`; two orbits with the same law meet, because disjoint analytic sets are separated by a Borel set. No point of a curve has to be chosen. Then all `s`:
the value which almost all charts give.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace MoT.S16RA

/-! ## Almost all charts -/

/-- A probability measure with the null sets of the area. -/
def nu : Measure ℂ := (volume : Measure ℂ).toFinite

instance : IsProbabilityMeasure nu := by unfold nu; infer_instance

theorem ae_nu {p : ℂ → Prop} : (∀ᵐ s ∂nu, p s) ↔ ∀ᵐ s, p s := by unfold nu; rw [ae_toFinite]

theorem ae_ne : ∀ᵐ s ∂nu, s ≠ 0 := ae_nu.2 (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ)))

theorem ae_mul {p : ℂ → Prop} (h : ∀ᵐ s ∂nu, p s) {b : ℂ} (hb : b ≠ 0) : ∀ᵐ s ∂nu, p (b * s) := by
  have hbij : Function.Bijective (LinearMap.mulLeft ℝ b) :=
    ⟨mul_right_injective₀ hb, fun z => ⟨b⁻¹ * z, mul_inv_cancel_left₀ hb z⟩⟩
  have hd : LinearMap.det (LinearMap.mulLeft ℝ b) ≠ 0 := (LinearEquiv.ofBijective _ hbij).isUnit_det'.ne_zero
  exact ae_nu.2 ((Measure.LinearMap.quasiMeasurePreserving volume _ hd).ae (ae_nu.1 h))

section Avg

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {act : ℂ → X → X}

/-- A Borel function `Θ` has an exactly invariant Borel version `Θ'`, right on a Borel invariant set `E` which contains all points at which `Θ` is invariant. -/
theorem exists_avg (hA : Measurable fun q : ℂ × X => act q.1 q.2) (hAA : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ∀ p, act b (act a p) = act (a * b) p)
    {Θ : X → Z} (hΘ : Measurable Θ) :
    ∃ (Θ' : X → Z) (E : Set X), Measurable Θ' ∧ MeasurableSet E ∧ (∀ s : ℂ, s ≠ 0 → ∀ p, Θ' (act s p) = Θ' p ∧ (act s p ∈ E ↔ p ∈ E)) ∧
      (∀ p, (∀ s : ℂ, s ≠ 0 → Θ (act s p) = Θ p) → p ∈ E) ∧ ∀ p ∈ E, ∃ s : ℂ, s ≠ 0 ∧ Θ' p = Θ (act s p) := by
  obtain ⟨pick, hpick, hp⟩ := S03A11.exists_pick Z
  have hF : Measurable fun q : X × ℂ => Θ (act q.2 q.1) := hΘ.comp (hA.comp measurable_swap)
  have hs : ∀ p : X, Measurable fun s : ℂ => Θ (act s p) := fun p => hF.comp measurable_prodMk_left
  let avg : X → Z := fun p => pick (nu.map fun s => Θ (act s p))
  have havg : Measurable avg := by
    have h1 : Measurable fun p : X => nu.map (Prod.mk p) := Measurable.map_prodMk_left
    have h2 : Measurable fun m : Measure (X × ℂ) => m.map fun q => Θ (act q.2 q.1) := Measure.measurable_map _ hF
    have e : (fun p : X => nu.map fun s => Θ (act s p)) = fun p => (nu.map (Prod.mk p)).map fun q : X × ℂ => Θ (act q.2 q.1) := by
      funext p; rw [Measure.map_map hF measurable_prodMk_left]; rfl
    refine hpick.comp ?_
    rw [e]; exact h2.comp h1
  have eq : ∀ p y, (∀ᵐ s ∂nu, Θ (act s p) = y) → avg p = y := fun p y h => by
    have : IsProbabilityMeasure (nu.map fun s => Θ (act s p)) := (Measure.isProbabilityMeasure_map_iff (hs p).aemeasurable).2 inferInstance
    exact hp _ _ ((ae_map_iff (hs p).aemeasurable (measurableSet_singleton y)).2 h)
  let E : Set X := {p | ∀ᵐ s ∂nu, Θ (act s p) = avg p}
  have hE : MeasurableSet E := by
    have h1 : MeasurableSet {q : X × ℂ | Θ (act q.2 q.1) = avg q.1} := measurableSet_eq_fun hF (havg.comp measurable_fst)
    exact (measurable_measure_prodMk_left (ν := nu) h1.compl) (measurableSet_singleton 0)
  have mv : ∀ s : ℂ, s ≠ 0 → ∀ p ∈ E, act s p ∈ E ∧ avg (act s p) = avg p := fun s h0 p hpE => by
    have h1 : ∀ᵐ t ∂nu, Θ (act t (act s p)) = avg p := by
      filter_upwards [ae_mul hpE h0, ae_ne] with t ht ht0
      rw [hAA s t h0 ht0]; exact ht
    have h2 := eq _ _ h1
    exact ⟨show ∀ᵐ t ∂nu, _ = _ by rw [h2]; exact h1, h2⟩
  have back : ∀ s : ℂ, s ≠ 0 → ∀ p, act s p ∈ E → p ∈ E := fun s h0 p h => by
    have h1 : ∀ᵐ t ∂nu, Θ (act t p) = avg (act s p) := by
      filter_upwards [ae_mul h (inv_ne_zero h0), ae_ne] with t ht ht0
      rwa [hAA s _ h0 (mul_ne_zero (inv_ne_zero h0) ht0), mul_inv_cancel_left₀ h0] at ht
    have h2 := eq _ _ h1
    exact show ∀ᵐ t ∂nu, _ = _ by rw [h2]; exact h1
  classical
  obtain ⟨z⟩ := ‹Nonempty Z›
  refine ⟨fun p => if p ∈ E then avg p else z, E, Measurable.ite hE havg measurable_const, hE, fun s h0 p => ?_, fun p h => ?_, fun p h => ?_⟩
  · have h1 : act s p ∈ E ↔ p ∈ E := ⟨back s h0 p, fun h => (mv s h0 p h).1⟩
    refine ⟨?_, h1⟩
    by_cases h : p ∈ E
    · simp only [h1.2 h, h, ite_true, (mv s h0 p h).2]
    · simp only [mt h1.1 h, h, ite_false]
  · have h1 : ∀ᵐ s ∂nu, Θ (act s p) = Θ p := ae_ne.mono fun s hs => h s hs
    exact show ∀ᵐ s ∂nu, _ = _ by rw [eq _ _ h1]; exact h1
  · have h' : ∀ᵐ s ∂nu, Θ (act s p) = avg p := h
    obtain ⟨s, h1, h2⟩ := (h'.and ae_ne).exists
    exact ⟨s, h2, by rw [h1]; exact ite_eq_left_iff.2 fun h3 => (h3 h).elim⟩

end Avg

/-! ## Rotations -/

/-- The uniform probability measure on the circle. -/
def unif : Measure Circle := Measure.haarMeasure ⊤

instance : unif.IsHaarMeasure := by unfold unif; infer_instance
instance : IsProbabilityMeasure unif := ⟨by unfold unif; exact Measure.haarMeasure_self⟩

section Spin

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {act : ℂ → X → X} {r : X → ℝ}

/-- The point `act (r p · u) p`, read in a copy of `X` in the real line. -/
def turned (act : ℂ → X → X) (r : X → ℝ) (p : X) (u : Circle) : ℝ := embeddingReal X (act (r p * u) p)

/-- The distribution function of the turned point. -/
def spin (act : ℂ → X → X) (r : X → ℝ) (p : X) (q : ℚ) : ℝ≥0∞ := unif {u | turned act r p u ≤ q}

theorem measurable_turned (hA : Measurable fun q : ℂ × X => act q.1 q.2) (hr : Measurable r) :
    Measurable fun q : X × Circle => turned act r q.1 q.2 := by
  have h : Measurable fun q : X × Circle => ((r q.1 : ℂ) * q.2, q.1) :=
    ((Complex.measurable_ofReal.comp (hr.comp measurable_fst)).mul (Circle.measurable_coe.comp measurable_snd)).prodMk measurable_fst
  exact (measurable_embeddingReal X).comp (hA.comp h)

theorem measurable_spin (hA : Measurable fun q : ℂ × X => act q.1 q.2) (hr : Measurable r) : Measurable (spin act r) := by
  refine measurable_pi_iff.2 fun q => ?_
  have h : MeasurableSet {z : X × Circle | turned act r z.1 z.2 ≤ q} := measurableSet_le (measurable_turned hA hr) measurable_const
  exact measurable_measure_prodMk_left h

/-- Two points with the same law of the turned point are in one orbit. -/
theorem spin_inj (hA : Measurable fun q : ℂ × X => act q.1 q.2) (hr : Measurable r) (h0 : ∀ p, 0 < r p) {p p' : X}
    (h : spin act r p = spin act r p') : ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ act a p = act b p' := by
  have hm : ∀ p, Measurable (turned act r p) := fun p => (measurable_turned hA hr).comp measurable_prodMk_left
  have hl : unif.map (turned act r p) = unif.map (turned act r p') := by
    have : IsProbabilityMeasure (unif.map (turned act r p)) := (Measure.isProbabilityMeasure_map_iff (hm p).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (unif.map (turned act r p')) := (Measure.isProbabilityMeasure_map_iff (hm p').aemeasurable).2 inferInstance
    refine ext_of_generate_finite _ (Real.borelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat (fun s hs => ?_) (by simp only [measure_univ])
    obtain ⟨q, hq⟩ := mem_iUnion.1 hs
    rw [mem_singleton_iff.1 hq, Measure.map_apply (hm p) measurableSet_Iic, Measure.map_apply (hm p') measurableSet_Iic]
    exact congrFun h q
  have hne : ¬ Disjoint (turned act r p '' univ) (turned act r p' '' univ) := fun hd => by
    obtain ⟨B, h1, h2, hB⟩ := (MeasurableSet.univ.analyticSet_image (hm p)).measurablySeparable (MeasurableSet.univ.analyticSet_image (hm p')) hd
    have e1 : unif.map (turned act r p) B = 1 := by
      rw [Measure.map_apply (hm p) hB, show turned act r p ⁻¹' B = univ from eq_univ_of_forall fun u => h1 ⟨u, trivial, rfl⟩, measure_univ]
    have e2 : unif.map (turned act r p') B = 0 := by
      rw [Measure.map_apply (hm p') hB, show turned act r p' ⁻¹' B = ∅ from eq_empty_of_forall_notMem fun u hu =>
        disjoint_left.1 h2 ⟨u, trivial, rfl⟩ hu, measure_empty]
    rw [hl, e2] at e1
    exact zero_ne_one e1
  obtain ⟨_, ⟨u, -, rfl⟩, ⟨u', -, hu⟩⟩ := not_disjoint_iff.1 hne
  have hn : ∀ (p : X) (u : Circle), (r p : ℂ) * u ≠ 0 := fun p u => mul_ne_zero (Complex.ofReal_ne_zero.2 (h0 p).ne') u.coe_ne_zero
  exact ⟨_, _, hn p u, hn p' u', ((measurableEmbedding_embeddingReal X).injective hu).symm⟩

theorem spin_act (hAA : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ∀ p, act b (act a p) = act (a * b) p) (h0 : ∀ p, 0 < r p) {p : X} {s : ℂ} (hs : s ≠ 0)
    (h : r (act s p) = r p / ‖s‖) : spin act r (act s p) = spin act r p := by
  have hn : (‖s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hs)
  have hr : (r p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0 p).ne'
  obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = s / ‖s‖ := ⟨⟨s / ‖s‖, by
    show s / ‖s‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hs)]⟩, rfl⟩
  funext q
  have e : {u | turned act r (act s p) u ≤ q} = (fun u => c * u) ⁻¹' {u | turned act r p u ≤ q} := by
    ext u
    have : turned act r (act s p) u = turned act r p (c * u) := by
      unfold turned
      rw [h, hAA s _ hs (mul_ne_zero (Complex.ofReal_ne_zero.2 (div_pos (h0 p) (norm_pos_iff.2 hs)).ne') u.coe_ne_zero)]
      congr 2
      push_cast
      rw [hc]; ring
    show turned act r (act s p) u ≤ q ↔ turned act r p (c * u) ≤ q
    rw [this]
  unfold spin
  rw [e, measure_preimage_mul]

/-- **A Borel invariant of the orbits.** -/
theorem exists_invariant (hA : Measurable fun q : ℂ × X => act q.1 q.2) (hAA : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ∀ p, act b (act a p) = act (a * b) p)
    (h1 : ∀ p, act 1 p = p) (hr : Measurable r) (h0 : ∀ p, 0 < r p) :
    ∃ (J : X → ℚ → ℝ≥0∞) (E : Set X), Measurable J ∧ MeasurableSet E ∧ (∀ s : ℂ, s ≠ 0 → ∀ p, J (act s p) = J p ∧ (act s p ∈ E ↔ p ∈ E)) ∧
      (∀ p, (∀ s : ℂ, s ≠ 0 → r (act s p) = r p / ‖s‖) → p ∈ E) ∧ ∀ p ∈ E, ∀ p' ∈ E, J p = J p' → ∃ a : ℂ, a ≠ 0 ∧ p' = act a p := by
  obtain ⟨J, E, hJ, hE, h2, h3, h4⟩ := exists_avg hA hAA (measurable_spin hA hr)
  refine ⟨J, E, hJ, hE, h2, fun p h => h3 p fun s hs => spin_act hAA h0 hs (h s hs), fun p hp p' hp' h => ?_⟩
  obtain ⟨s, hs, e⟩ := h4 p hp
  obtain ⟨s', hs', e'⟩ := h4 p' hp'
  obtain ⟨a, b, ha, hb, hab⟩ := spin_inj hA hr h0 (e.symm.trans (h.trans e'))
  rw [hAA s a hs ha, hAA s' b hs' hb] at hab
  have hb' := mul_ne_zero hs' hb
  have h5 := congrArg (act (s' * b)⁻¹) hab
  rw [hAA _ _ hb' (inv_ne_zero hb'), mul_inv_cancel₀ hb', h1, hAA _ _ (mul_ne_zero hs ha) (inv_ne_zero hb')] at h5
  exact ⟨_, mul_ne_zero (mul_ne_zero hs ha) (inv_ne_zero hb'), h5.symm⟩

end Spin

end MoT.S16RA
