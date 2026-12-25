import MoT.S04B2A
import MoT.S03F5A

/-!
# P6, part C: the modes seen from a section at the distance `u` beyond the cut, and the error `eq:outerr`

A mode is the pair (value at the section, path started at zero after it). The two are independent, the second one has always the law `mixMode n`, and only
the values have different laws: `N(α e^{-nu}, (2/n)(1 - e^{-2nu}))` beyond the cut, `N(0, 2/n)` in the stationary field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 S03F3 S03F5

/-- The path seen from the section `u`. -/
def sh (u : ℝ) (Y : C(ℝ, ℝ)) : C(ℝ, ℝ) := Y.comp ⟨fun x => x + u, by fun_prop⟩

theorem measurable_sh (u : ℝ) : Measurable (sh u) := measurable_pathMap fun t => measurable_coord (t + u)

/-- Linear combinations of two values of a Gaussian path. -/
theorem two_values {T : Type} {μ : Measure C(ℝ, ℝ)} (h : IsGaussianProcess (fun (t : ℝ) (X : C(ℝ, ℝ)) => X t) μ) (s₁ s₂ : T → ℝ) (p q : T → ℝ) :
    IsGaussianProcess (fun (i : T) (X : C(ℝ, ℝ)) => p i * X (s₁ i) + q i * X (s₂ i)) μ :=
  h.of_isGaussianProcess fun i => ⟨{s₁ i, s₂ i},
    { toFun := fun x => p i * x ⟨s₁ i, by simp⟩ + q i * x ⟨s₂ i, by simp⟩
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, fun Y => by simp⟩

theorem cov_two {n : ℕ} (hn : 0 < n) (p q a b s₁ s₂ t₁ t₂ : ℝ) :
    cov[fun Y : C(ℝ, ℝ) => p * Y s₁ + q * Y s₂, fun Y : C(ℝ, ℝ) => a * Y t₁ + b * Y t₂; modeLaw 2 n] =
      p * a * covO 2 n s₁ t₁ + p * b * covO 2 n s₁ t₂ + q * a * covO 2 n s₂ t₁ + q * b * covO 2 n s₂ t₂ := by
  have H := gpath_mode (v := 2) zero_le_two hn
  have := H.prob
  have m : ∀ (c u : ℝ), MemLp (fun Y : C(ℝ, ℝ) => c * Y u) 2 (modeLaw 2 n) := fun c u => (H.memLp u).const_mul c
  have h12 : MemLp (fun Y : C(ℝ, ℝ) => a * Y t₁ + b * Y t₂) 2 (modeLaw 2 n) := (m a t₁).add (m b t₂)
  rw [covariance_fun_add_left (m p s₁) (m q s₂) h12, covariance_fun_add_right (m p s₁) (m a t₁) (m b t₂),
    covariance_fun_add_right (m q s₂) (m a t₁) (m b t₂)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, H.cov]
  ring

/-- The variance of `p Y(u) + q Y(0)`. -/
def varO (n : ℕ) (u p q : ℝ) : ℝ := 2 / n * (p ^ 2 + q ^ 2 + 2 * p * q * Real.exp (-(n * |u|)))

/-- **The Markov property of a mode**: a combination of the values at `0` and at `u ≥ 0` is normal and independent of the path after `u`, started at zero. -/
theorem mode_markov {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) (p q : ℝ) :
    (modeLaw 2 n).map (fun Y => (p * Y u + q * Y 0, startMode n (sh u Y))) =
      (gaussianReal 0 (varO n u p q).toNNReal).prod (mixMode n) := by
  have H := gpath_mode (v := 2) zero_le_two hn
  have := H.prob
  have mz : Measurable fun Y : C(ℝ, ℝ) => p * Y u + q * Y 0 := ((measurable_coord u).const_mul p).add ((measurable_coord 0).const_mul q)
  have ms : Measurable fun Y : C(ℝ, ℝ) => startMode n (sh u Y) := (measurable_startMode n).comp (measurable_sh u)
  have es : ∀ (Y : C(ℝ, ℝ)) (t : ℝ≥0), startMode n (sh u Y) t = 1 * Y (t + u) + -Real.exp (-(n * (t : ℝ))) * Y u := fun Y t => by
    show Y (t + u) - Real.exp (-(n * (t : ℝ))) * Y (0 + u) = _
    rw [zero_add]; ring
  have hj : IsGaussianProcess (Sum.elim (fun (_ : Unit) (Y : C(ℝ, ℝ)) => p * Y u + q * Y 0)
      fun (t : ℝ≥0) (Y : C(ℝ, ℝ)) => 1 * Y (t + u) + -Real.exp (-(n * (t : ℝ))) * Y u) (modeLaw 2 n) := by
    have h := two_values H.gauss (T := Unit ⊕ ℝ≥0) (Sum.elim (fun _ => u) fun t => t + u) (Sum.elim (fun _ => 0) fun _ => u)
      (Sum.elim (fun _ => p) fun _ => 1) (Sum.elim (fun _ => q) fun t => -Real.exp (-(n * (t : ℝ))))
    refine h.congr fun i => Eventually.of_forall fun Y => ?_
    cases i <;> rfl
  have hi := hj.indepFun_of_covariance_eq_zero (fun _ => mz.aemeasurable)
    (fun t => (((measurable_coord _).const_mul _).add ((measurable_coord _).const_mul _)).aemeasurable) fun _ t => by
      rw [cov_two hn]
      unfold covO
      have ht := t.coe_nonneg
      rw [show |u - (t + u)| = t by rw [show u - (t + u) = -(t : ℝ) by ring, abs_neg, abs_of_nonneg ht], sub_self, abs_zero, mul_zero, neg_zero,
        Real.exp_zero, show |0 - (t + u)| = t + u by rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)],
        show |0 - u| = u by rw [zero_sub, abs_neg, abs_of_nonneg hu], show -(n * ((t : ℝ) + u)) = -(n * (t : ℝ)) + -(n * u) by ring, Real.exp_add]
      ring
  have law1 : (modeLaw 2 n).map (fun Y => p * Y u + q * Y 0) = gaussianReal 0 (varO n u p q).toNNReal := by
    have hg : HasGaussianLaw (fun Y : C(ℝ, ℝ) => p * Y u + q * Y 0) (modeLaw 2 n) := hj.hasGaussianLaw_eval (Sum.inl ())
    rw [IsGaussian.eq_gaussianReal _ hg.isGaussian_map]
    have i1 : ∀ s, Integrable (fun Y : C(ℝ, ℝ) => Y s) (modeLaw 2 n) := fun s => (H.memLp s).integrable one_le_two
    congr 1
    · rw [integral_map mz.aemeasurable aestronglyMeasurable_id]
      show ∫ Y : C(ℝ, ℝ), (p * Y u + q * Y 0) ∂modeLaw 2 n = 0
      rw [integral_add ((i1 u).const_mul p) ((i1 0).const_mul q), integral_const_mul, integral_const_mul, H.mean, H.mean]; ring
    · rw [variance_map aemeasurable_id mz.aemeasurable]
      show (Var[fun Y : C(ℝ, ℝ) => p * Y u + q * Y 0; modeLaw 2 n]).toNNReal = _
      rw [← covariance_self mz.aemeasurable, cov_two hn]
      congr 1
      unfold covO varO
      simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, sub_zero, zero_sub, abs_neg]
      ring
  have law2 : (modeLaw 2 n).map (fun Y => startMode n (sh u Y)) = mixMode n := by
    have e : (fun Y => startMode n (sh u Y)) = startMode n ∘ sh u := rfl
    rw [e, ← Measure.map_map (measurable_startMode n) (measurable_sh u)]
    unfold mixMode; congr 1
    exact mode_shift zero_le_two hn u
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  obtain ⟨B', hB', rfl⟩ := S04B2.exists_preimage hB
  have h1 := hi.measure_inter_preimage_eq_mul {f | f () ∈ A} B' (measurable_pi_apply () hA) hB'
  have h2 : (fun Y : C(ℝ, ℝ) => startMode n (sh u Y)) ⁻¹' ((fun (w : HalfPath) (t : ℝ≥0) => w t) ⁻¹' B') =
      (fun (Y : C(ℝ, ℝ)) (t : ℝ≥0) => 1 * Y (t + u) + -Real.exp (-(n * (t : ℝ))) * Y u) ⁻¹' B' := by
    ext Y
    show (fun t : ℝ≥0 => startMode n (sh u Y) t) ∈ B' ↔ _
    rw [funext (es Y)]; rfl
  rw [Measure.map_apply (mz.prodMk ms) (hA.prod hB), ← law1, ← law2, Measure.map_apply mz hA, Measure.map_apply ms hB, h2]
  refine Eq.trans ?_ h1
  rw [← h2]
  rfl

/-- The `n`-th mode beyond the cut, with the value `α` at the cut, seen from the distance `u`. -/
def cutMode (n : ℕ) (α : ℝ) (u : ℝ≥0) (X : HalfPath) : ℝ × HalfPath :=
  (α * Real.exp (-(n * (u : ℝ))) + X u, ⟨fun t => X (u + t) - Real.exp (-(n * (t : ℝ))) * X u, by fun_prop⟩)

/-- The stationary mode, seen from the section `s`. -/
def statMode (n : ℕ) (s : ℝ) (Y : C(ℝ, ℝ)) : ℝ × HalfPath := (Y s, startMode n (sh s Y))

theorem measurable_cutMode (n : ℕ) (α : ℝ) : Measurable fun q : ℝ≥0 × HalfPath => cutMode n α q.1 q.2 := by
  have h1 : Measurable fun q : ℝ≥0 × HalfPath => q.2 q.1 := (by fun_prop : Continuous fun q : ℝ≥0 × HalfPath => q.2 q.1).measurable
  refine (Measurable.add (by fun_prop) h1).prodMk (ContinuousMap.measurable_iff_eval.2 fun t => ?_)
  exact ((by fun_prop : Continuous fun q : ℝ≥0 × HalfPath => q.2 (q.1 + t)).measurable).sub (h1.const_mul _)

theorem measurable_statMode (n : ℕ) (s : ℝ) : Measurable (statMode n s) :=
  (measurable_coord s).prodMk ((measurable_startMode n).comp (measurable_sh s))

theorem map_cutMode {n : ℕ} (hn : 0 < n) (α : ℝ) (u : ℝ≥0) : (mixMode n).map (cutMode n α u) =
    (gaussianReal (α * Real.exp (-(n * (u : ℝ)))) (2 / n * (1 - Real.exp (-(2 * n * (u : ℝ))))).toNNReal).prod (mixMode n) := by
  have : IsProbabilityMeasure (mixMode n) := (mode_spec hn).1
  have mc : Measurable (cutMode n α u) := (measurable_cutMode n α).comp measurable_prodMk_left
  set β := α * Real.exp (-(n * (u : ℝ))) with hβ
  have ma : Measurable fun x : ℝ => β + x := measurable_const_add β
  have h := mode_markov hn u.coe_nonneg 1 (-Real.exp (-(n * (u : ℝ))))
  have hv : varO n u 1 (-Real.exp (-(n * (u : ℝ)))) = 2 / n * (1 - Real.exp (-(2 * n * (u : ℝ)))) := by
    unfold varO
    rw [abs_of_nonneg u.coe_nonneg, show -(2 * n * (u : ℝ)) = -(n * (u : ℝ)) + -(n * (u : ℝ)) by ring, Real.exp_add]; ring
  rw [hv] at h
  have e : cutMode n α u ∘ startMode n = Prod.map (fun x => β + x) id ∘ fun Y =>
      (1 * Y u + -Real.exp (-(n * (u : ℝ))) * Y 0, startMode n (sh u Y)) := by
    funext Y
    refine Prod.ext ?_ (ContinuousMap.ext fun t => ?_)
    · show β + (Y u - Real.exp (-(n * (u : ℝ))) * Y 0) = β + (1 * Y u + -Real.exp (-(n * (u : ℝ))) * Y 0)
      ring
    · show (Y ((u + t : ℝ≥0) : ℝ) - Real.exp (-(n * ((u + t : ℝ≥0) : ℝ))) * Y 0) - Real.exp (-(n * (t : ℝ))) * (Y u - Real.exp (-(n * (u : ℝ))) * Y 0) =
        Y (t + u) - Real.exp (-(n * (t : ℝ))) * Y (0 + u)
      rw [zero_add, NNReal.coe_add, add_comm (u : ℝ) t, show -(n * ((t : ℝ) + u)) = -(n * (t : ℝ)) + -(n * (u : ℝ)) by ring, Real.exp_add]; ring
  have mp : Measurable fun Y : C(ℝ, ℝ) => (1 * Y u + -Real.exp (-(n * (u : ℝ))) * Y 0, startMode n (sh u Y)) :=
    (((measurable_coord _).const_mul _).add ((measurable_coord _).const_mul _)).prodMk ((measurable_startMode n).comp (measurable_sh u))
  conv_lhs => unfold mixMode
  rw [Measure.map_map mc (measurable_startMode n), e, ← Measure.map_map (ma.prodMap measurable_id) mp, h, ← Measure.map_prod_map _ _ ma measurable_id,
    Measure.map_id, gaussianReal_map_const_add, zero_add]

theorem map_statMode {n : ℕ} (hn : 0 < n) (s : ℝ) :
    (modeLaw 2 n).map (statMode n s) = (gaussianReal 0 (2 / n : ℝ).toNNReal).prod (mixMode n) := by
  have h := mode_markov hn le_rfl 1 0
  have hv : varO n 0 1 0 = 2 / n := by unfold varO; ring
  rw [hv] at h
  have h1 : (modeLaw 2 n).map (sh s) = modeLaw 2 n := mode_shift (v := 2) zero_le_two hn s
  have mp : Measurable fun Y : C(ℝ, ℝ) => (1 * Y 0 + 0 * Y 0, startMode n (sh 0 Y)) :=
    (((measurable_coord _).const_mul _).add ((measurable_coord _).const_mul _)).prodMk ((measurable_startMode n).comp (measurable_sh 0))
  rw [← h]
  conv_rhs => rw [← h1]
  rw [Measure.map_map mp (measurable_sh s)]
  congr 1
  funext Y
  refine Prod.ext ?_ (ContinuousMap.ext fun t => ?_)
  · show Y s = 1 * Y (0 + s) + 0 * Y (0 + s)
    rw [zero_add]; ring
  · show Y (t + s) - Real.exp (-(n * (t : ℝ))) * Y (0 + s) = Y ((t : ℝ) + 0 + s) - Real.exp (-(n * (t : ℝ))) * Y ((0 : ℝ) + 0 + s)
    rw [add_zero, add_zero]

end MoT.S06P6
