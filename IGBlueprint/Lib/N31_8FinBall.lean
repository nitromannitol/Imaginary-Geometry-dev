import IGBlueprint.Lib.N31_8FinDefs
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N28_3Rank

/-!
# Node 31.8: one ball

`ball_const`: two step functions for the same distribution, with interfaces on the rays of two plane fields which obey the
rule of 31.5: the distribution is constant on the ball. Everything here is for one sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {U : Window} {d : Fld U} {g g' : ℂ → ℝ} {B : Set ℂ}

theorem repr_congr (h : Represents d B g) {A : Set ℂ} (hA : A ⊆ B) (hAo : IsOpen A)
    (he : ∀ᵐ w ∂volume.restrict A, g w = g' w) : Represents d A g' := by
  intro φ hφ
  rw [h φ (hφ.trans hA)]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hAo.measurableSet).1 he] with w hw
  by_cases h1 : w ∈ A
  · rw [hw h1]
  · rw [image_eq_zero_of_notMem_tsupport fun h => h1 (hφ h), mul_zero, mul_zero]

theorem repr_unique (hB : IsOpen B) (hBU : B ⊆ points U) (hg : Measurable g) (hg' : Measurable g')
    (hb : ∃ C, ∀ z ∈ B, |g z| ≤ C) (hb' : ∃ C, ∀ z ∈ B, |g' z| ≤ C) (h : Represents d B g) (h' : Represents d B g') :
    ∀ᵐ w ∂volume.restrict B, g w = g' w := by
  have hl : ∀ f : ℂ → ℝ, Measurable f → (∃ C, ∀ z ∈ B, |f z| ≤ C) → LocallyIntegrableOn f B := by
    rintro f hf ⟨C, hC⟩ x hx
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB x hx
    refine ⟨B ∩ ball x ε, inter_mem_nhdsWithin _ (ball_mem_nhds x hε), ?_⟩
    refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
    · exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    · exact (ae_restrict_iff' (hB.inter isOpen_ball).measurableSet).2 (ae_of_all _ fun w hw => hC w hw.1)
  have h1 := hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hl g hg hb).sub (hl g' hg' hb')) fun φ hφ hk hs => ?_
  · exact (ae_restrict_iff' hB.measurableSet).2 (h1.mono fun w hw hwB => sub_eq_zero.1 (hw hwB))
  let ψ : Test U := ⟨φ, hφ, hk, hs.trans hBU⟩
  have hint : ∀ f : ℂ → ℝ, Measurable f → (∃ C, ∀ z ∈ B, |f z| ≤ C) → Integrable fun w => f w * ψ w := by
    rintro f hf ⟨C, hC⟩
    refine Integrable.mono' ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul C)
      (hf.aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    by_cases hw : w ∈ B
    · exact mul_le_mul_of_nonneg_right (hC w hw) (norm_nonneg _)
    · have : ψ w = 0 := image_eq_zero_of_notMem_tsupport (f := φ) fun h => hw (hs h)
      rw [this]; simp
  have h2 : ∀ w, φ w • (g - g') w = g w * ψ w - g' w * ψ w := fun w => by
    show φ w * (g w - g' w) = g w * φ w - g' w * φ w
    ring
  simp_rw [h2]
  rw [integral_sub (hint g hg hb) (hint g' hg' hb'), ← h ψ hs, ← h' ψ hs, sub_self]

/-- Two values on a set of positive measure. -/
theorem value_unique {A : Set ℂ} (hA : IsOpen A) (hne : A.Nonempty) {a b : ℝ}
    (h : ∀ᵐ w ∂volume.restrict A, g w = a) (h' : ∀ᵐ w ∂volume.restrict A, g w = b) : a = b := by
  have : NeBot (ae (volume.restrict A)) := by
    rw [ae_neBot]
    intro h0
    exact (hA.measure_pos volume hne).ne' (Measure.restrict_eq_zero.1 h0)
  obtain ⟨w, h1, h2⟩ := (h.and h').exists
  exact h1.symm.trans h2

theorem side_open (F : Flattening) (e : Side) (R : ℝ) : IsOpen (incidentSide F e R) := by
  have h1 : Continuous fun z => ‖F.F z‖ := F.F.continuous.norm
  have h2 : Continuous fun z => e.sign * (F.F z).im := continuous_const.mul (Complex.continuous_im.comp F.F.continuous)
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem side_nonempty (F : Flattening) (e : Side) {R : ℝ} (hR : 0 < R) : (incidentSide F e R).Nonempty := by
  refine ⟨F.F.symm (((-e.sign * (R / 2) : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
  · rw [F.F.apply_symm_apply, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have : |-e.sign| = 1 := by cases e <;> simp [Side.sign]
    rw [this, one_mul, abs_of_pos (half_pos hR)]
    exact half_lt_self hR
  · rw [F.F.apply_symm_apply]
    have : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    nlinarith

/-- What the interfaces give: the function is flat off the rays, and its values are multiples of the period. -/
theorem skel_flat {k θ : ℝ} {o : ℂ} {s : ℝ} {H : PlaneField} {Z : Set ℂ} (hZ : Z ⊆ dyadicSeeds ⊤) (hZf : Z.Finite)
    (hZd : Disjoint Z (closure (ball o s))) (ht : ∀ z ∈ dyadicSeeds ⊤, Tame k (θ + π) H z)
    (hc : ∀ A, IsComp (ball o s \ ⋃ z ∈ Z, (planeGraphAt k (θ + π) H z).finiteTrace) A →
        ∃ c : ℤ, ∀ᵐ z ∂volume.restrict A, g z = period k * c) :
    (∀ p ∈ ball o s, p ∉ ⋃ z ∈ Z, range (path k (θ + π) H z) → ∃ W ∈ 𝓝 p, ∃ c : ℤ,
      ∀ᵐ w ∂volume.restrict W, g w = period k * c) ∧
    ∀ A, IsOpen A → A.Nonempty → A ⊆ ball o s → ∀ a : ℝ, (∀ᵐ w ∂volume.restrict A, g w = a) → ∃ c : ℤ, a = period k * c := by
  set S := ⋃ z ∈ Z, (planeGraphAt k (θ + π) H z).finiteTrace with hS
  have hScl : IsClosed S := hZf.isClosed_biUnion fun z _ =>
    (N9_8.isClosed_trace _).preimage OnePoint.continuous_coe
  have hmem : ∀ p ∈ ball o s, p ∉ ⋃ z ∈ Z, range (path k (θ + π) H z) → p ∉ S := by
    intro p hp hpn hpS
    obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 hpS
    rw [(ht z (hZ hz)).trace] at hpz
    rcases hpz with rfl | hpz
    · exact disjoint_left.1 hZd hz (subset_closure hp)
    · exact hpn (mem_iUnion₂.2 ⟨z, hz, hpz⟩)
  have h1 : ∀ p ∈ ball o s, p ∉ ⋃ z ∈ Z, range (path k (θ + π) H z) → ∃ W ∈ 𝓝 p, ∃ c : ℤ,
      ∀ᵐ w ∂volume.restrict W, g w = period k * c := by
    intro p hp hpn
    have hpD : p ∈ ball o s \ S := ⟨hp, hmem p hp hpn⟩
    have hDo : IsOpen (ball o s \ S) := isOpen_ball.sdiff hScl
    obtain ⟨c, hc'⟩ := hc _ ⟨p, hpD, rfl⟩
    exact ⟨_, hDo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpD), c, hc'⟩
  refine ⟨h1, fun A hA hne hAB a ha => ?_⟩
  have hnull : volume (⋃ z ∈ Z, range (path k (θ + π) H z)) = 0 :=
    (measure_biUnion_null_iff hZf.countable).2 fun z hz => (ht z (hZ hz)).null
  obtain ⟨p, hpA, hpn⟩ : ∃ p ∈ A, p ∉ ⋃ z ∈ Z, range (path k (θ + π) H z) := by
    by_contra hcon
    push Not at hcon
    exact (hA.measure_pos volume hne).ne' (measure_mono_null hcon hnull)
  obtain ⟨W, hW, c, hc'⟩ := h1 p (hAB hpA) hpn
  obtain ⟨W', hW', hWo, hpW⟩ := _root_.mem_nhds_iff.1 hW
  exact ⟨c, value_unique (hA.inter hWo) ⟨p, hpA, hpW⟩ (ae_restrict_of_ae_restrict_of_subset inter_subset_left ha)
    (ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans hW') hc')⟩

/-- The relation of the two plane fields: they complete the two fields of the difference `d`, or one of them twice. -/
def Linked (k θ φ : ℝ) (d : Fld U) (B : Set ℂ) (H : PlaneField) : Prop :=
  ((¬ ∃ i : ℤ, 2 / (4 - k) = i) ∧ φ = θ ∧ ∃ j : ℤ, ∀ A ⊆ B, ∀ c : ℝ, Represents d A (fun _ => c) →
      Represents H A fun _ => c + j * period k) ∨
    (differentAngles θ φ ∧ ∃ j : ℤ, ∀ A ⊆ B, Represents H A fun _ => j * period k)

theorem four_lam {k : ℝ} (hk : flowing k) : 4 * lam k ≠ period k := by
  have h1 := N28_3.four_sub_mul_lam hk.1
  have h2 : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have h3 : (4 - k) * lam k = period k := h1
  intro h
  have : k * lam k = 0 := by linarith
  exact (mul_pos hk.1 h2).ne' this

/-- **One ball.** -/
theorem ball_const (hJ : JumpArc) {k θ φ : ℝ} (hk : flowing k) {o : ℂ} {s : ℝ} {H₁ H₂ : PlaneField}
    (hBU : ball o s ⊆ points U) (h₁ : Skel k θ d o s H₁) (h₂ : Skel k φ d o s H₂)
    (hR : Rules k (θ + π) (φ + π) H₁ H₂) (hL : Linked k θ φ d (ball o s) (H₁ - H₂)) :
    ∃ c, Represents d (ball o s) fun _ => c := by
  obtain ⟨Z₁, z1, z2, z3, g₁, m1, b1, r1, c1⟩ := h₁
  obtain ⟨Z₂, w1, w2, w3, g₂, m2, b2, r2, c2⟩ := h₂
  have h0 : (0 : ℂ) ∈ dyadicSeeds ⊤ := ⟨trivial, 0, 0, 0, by simp⟩
  have t1 : ∀ z ∈ dyadicSeeds ⊤, Tame k (θ + π) H₁ z := fun z hz => (hR z hz 0 h0).1
  have t2 : ∀ z ∈ dyadicSeeds ⊤, Tame k (φ + π) H₂ z := fun z hz => (hR 0 h0 z hz).2.1
  obtain ⟨f1, v1⟩ := skel_flat z1 z2 z3 t1 c1
  obtain ⟨f2, -⟩ := skel_flat w1 w2 w3 t2 c2
  have he := repr_unique isOpen_ball hBU m1 m2 b1 b2 r1 r2
  have q1 : ∀ p ∈ ball o s, p ∉ ⋃ z ∈ Z₁, range (path k (θ + π) H₁ z) → Flat g₁ p := fun p hp hpn => by
    obtain ⟨W, hW, c, hc⟩ := f1 p hp hpn
    exact ⟨_, W, hW, hc⟩
  have q2 : ∀ p ∈ ball o s, p ∉ ⋃ z ∈ Z₂, range (path k (φ + π) H₂ z) → Flat g₁ p := fun p hp hpn => by
    obtain ⟨W, hW, c, hc⟩ := f2 p hp hpn
    refine ⟨period k * c, W ∩ ball o s, inter_mem hW (isOpen_ball.mem_nhds hp), ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hc,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right he] with w hw1 hw2
    rw [hw2, hw1]
  rcases hJ (ball o s) isOpen_ball (convex_ball o s).isPreconnected g₁ Z₁ Z₂ (path k (θ + π) H₁) (path k (φ + π) H₂)
    z2.countable w2.countable (fun z hz => ⟨(t1 z (z1 hz)).ridge.arc, (t1 z (z1 hz)).null⟩)
    (fun z hz => (t2 z (w1 hz)).ridge.arc) q1 q2 with ⟨c, hc⟩ | ⟨z, hz, w, hw, s', t, u, v, hal, i, hi, j, hj, hij, F, hF, R, hR0, c, hne, hside⟩
  · exact ⟨c, repr_congr r1 subset_rfl isOpen_ball hc⟩
  exfalso
  obtain ⟨n, hn⟩ := (hR z (z1 hz) w (w1 hw)).2.2 s' t u v hal
  have hd : ∀ e, Represents d (incidentSide F e R) fun _ => c e := fun e =>
    repr_congr r1 (hside e).1 (side_open F e R) (hside e).2
  have hval : ∀ e, ∀ y₀ : ℝ, Represents (H₁ - H₂) (incidentSide F e R) (fun _ => y₀) →
      y₀ = interfaceValue k (chi k * (φ - θ) + n * period k) (u < v) e := fun e y₀ h => by
    have := hn i hi j hj hij e F hF R hR0 y₀ h
    rwa [add_sub_add_right_eq_sub] at this
  rcases hL with ⟨hni, rfl, N, hN⟩ | ⟨hdif, N, hN⟩
  · have e1 := hval .left _ (hN _ (hside _).1 _ (hd .left))
    have e2 := hval .right _ (hN _ (hside _).1 _ (hd .right))
    by_cases huv : u < v
    · rw [interfaceValue, ite_eq_left huv] at e1 e2
      exact hne (by linarith)
    · rw [interfaceValue, ite_eq_right huv] at e1
      simp only [Side.select, ite_true, sub_self, mul_zero, zero_add] at e1
      obtain ⟨m, hm⟩ := v1 _ (side_open F .left R) (side_nonempty F .left hR0) (hside .left).1 _ (hside .left).2
      refine hni ⟨n - N - m, ?_⟩
      have h3 : (4 - k) * lam k = period k := N28_3.four_sub_mul_lam hk.1
      have h4 : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
      have h5 : 0 < 4 - k := by linarith [hk.2]
      have h6 : (2 - ((n - N - m : ℤ) : ℝ) * (4 - k)) * lam k = 0 := by
        push_cast
        rw [hm] at e1
        linear_combination e1 - ((n : ℝ) - N - m) * h3
      rw [div_eq_iff h5.ne']
      linarith [(mul_eq_zero.1 h6).resolve_right h4.ne']
  · have e1 := hval .left _ (hN _ (hside _).1)
    have e2 := hval .right _ (hN _ (hside _).1)
    by_cases huv : u < v
    · rw [interfaceValue, ite_eq_left huv] at e1
      refine hdif ⟨N - n, ?_⟩
      have hχ : 0 < chi k := chi_pos' hk
      have h3 : chi k * (φ - θ - ((N - n : ℤ) : ℝ) * fullTurn) = 0 := by
        push_cast
        have : period k = fullTurn * chi k := rfl
        rw [this] at e1
        linear_combination (-1 : ℝ) * e1
      linarith [(mul_eq_zero.1 h3).resolve_left hχ.ne']
    · rw [interfaceValue, ite_eq_right huv] at e1 e2
      simp only [Side.select, ite_true, reduceCtorEq, ite_false] at e1 e2
      exact four_lam hk (by linarith)

end IGBlueprint.Lib.N31_8Fin
