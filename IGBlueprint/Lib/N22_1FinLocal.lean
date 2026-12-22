import IGBlueprint.Lib.N22_1FinGerm
import IGBlueprint.Lib.N21_2FinMod
import IGBlueprint.Lib.N2_3Restrict

/-!
# Node 22.1: locality on the whole plane

A bounded function of the whole-plane field modulo `r` that is unchanged (in the sense of
characters) by every Cameron--Martin direction vanishing near a compact set `K` is a function of
the field on any neighbourhood of `K` (`plane_local`). The proof is orthogonality in `L²` of the
quotient law: each resonant character splits by `exists_split` into a scalar times a character
limit read near `K`, plus a function orthogonal to the given one and to all such limits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric

/-! ### Hilbert space -/

/-- If each `X i` is a multiple of an element `Y i` of `S` plus a vector orthogonal to `b` and to
all `Y j`, and the `X i` are total, then `b` lies in `S`. -/
theorem mem_of_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ι : Type*} (X Y : ι → E) (c : ι → ℂ) (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    (hY : ∀ i, Y i ∈ S) (hXY : ∀ i j, inner ℂ (X i - c i • Y i) (Y j) = 0)
    (htot : ∀ f : E, (∀ i, inner ℂ (X i) f = 0) → f = 0) {b : E}
    (hb : ∀ i, inner ℂ (X i - c i • Y i) b = 0) : b ∈ S := by
  set L : Submodule ℂ E := (Submodule.span ℂ (range Y)).topologicalClosure with hL
  have : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hYL : ∀ j, Y j ∈ L := fun j =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
  have hLS : L ≤ S := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (range_subset_iff.2 hY)) hS
  have horth : ∀ i, ∀ v ∈ L, inner ℂ (X i - c i • Y i) v = 0 := fun i v hv => by
    have hle : L ≤ (Submodule.span ℂ {X i - c i • Y i})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (Submodule.isClosed_orthogonal _)
      rintro _ ⟨j, rfl⟩
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).2 (hXY i j)
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hle hv)
  have h0 : b - L.starProjection b = 0 := htot _ fun i => by
    have h1 : inner ℂ (Y i) (b - L.starProjection b) = 0 :=
      (Submodule.mem_orthogonal L _).1 (L.sub_starProjection_mem_orthogonal b) _ (hYL i)
    have h2 : inner ℂ (X i - c i • Y i) (b - L.starProjection b) = 0 := by
      rw [inner_sub_right, hb i, horth i _ (L.starProjection_apply_mem b), sub_zero]
    rw [inner_sub_left, inner_smul_left, h1, mul_zero, sub_zero] at h2
    exact h2
  rw [sub_eq_zero.1 h0]
  exact hLS (L.starProjection_apply_mem b)

/-! ### Characters as vectors -/

variable {V : Window} {r : ℝ}

theorem cis_neg' (x : ℝ) : cis (-x) = starRingEnd ℂ (cis x) := by
  unfold cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

theorem norm_cis' (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I x

theorem norm_character (x : ModField V r) (φ : Test V) : ‖x.character φ‖ = 1 := norm_cis' _

theorem character_add (x : ModField V r) (φ ψ : Test V) :
    x.character (φ + ψ) = x.character φ * x.character ψ := by
  unfold ModField.character
  rw [map_add, N21_2.cis_add]

theorem character_neg (x : ModField V r) (φ : Test V) :
    x.character (-φ) = starRingEnd ℂ (x.character φ) := by
  unfold ModField.character
  rw [map_neg, cis_neg']

theorem resonant_add {φ ψ : Test V} (h : resonant r φ) (h' : resonant r ψ) :
    resonant r (φ + ψ) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨n + k, ?_⟩
  rw [N21_2Fin.mass_eq, map_add, ← N21_2Fin.mass_eq, ← N21_2Fin.mass_eq, mul_add, hn, hk]
  push_cast; ring

theorem mass_neg (φ : Test V) : mass (-φ) = -mass φ := by
  rw [N21_2Fin.mass_eq, map_neg, ← N21_2Fin.mass_eq]

theorem mass_add (φ ψ : Test V) : mass (φ + ψ) = mass φ + mass ψ := by
  rw [N21_2Fin.mass_eq, map_add, ← N21_2Fin.mass_eq, ← N21_2Fin.mass_eq]

theorem resonant_neg {φ : Test V} (h : resonant r φ) : resonant r (-φ) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨-n, ?_⟩
  rw [mass_neg, mul_neg, hn]; push_cast; ring

theorem resonant_of_mass {φ : Test V} (h : mass φ = 0) : resonant r φ := ⟨0, by simp [h]⟩

variable [hV : Fact (points V).Nonempty]

theorem memLp_character (hr : 0 < r) (W : Measure (ModField V r)) [IsFiniteMeasure W]
    {φ : Test V} (hφ : resonant r φ) : MemLp (fun x : ModField V r => x.character φ) 2 W :=
  MemLp.of_bound (N21_2Fin.measurable_character hr hφ).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_character x φ).le)

/-- A resonant character as a vector of `L²`. -/
def chv (hr : 0 < r) (W : Measure (ModField V r)) [IsFiniteMeasure W]
    (φ : {φ : Test V // resonant r φ}) : Lp ℂ 2 W :=
  (memLp_character hr W φ.2).toLp _

/-- **Resonant characters are total.** -/
theorem chv_total (hr : 0 < r) (W : Measure (ModField V r)) [IsFiniteMeasure W] (f : Lp ℂ 2 W)
    (hf : ∀ φ, inner ℂ (chv hr W φ) f = 0) : f = 0 := by
  have hfi : Integrable f W := (Lp.memLp f).integrable (by norm_num)
  have h1 : ∀ φ : Test V, resonant r φ → ∫ x, x.character φ * f x ∂W = 0 := fun φ hφ => by
    have h := hf ⟨-φ, (resonant_neg hφ)⟩
    rw [L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_character hr W (resonant_neg hφ)).coeFn_toLp] with x hx
    rw [RCLike.inner_apply]
    show _ = f x * starRingEnd ℂ ((memLp_character hr W (resonant_neg hφ)).toLp _ x)
    rw [hx, character_neg, Complex.conj_conj, mul_comm]
  have hci : ∀ φ : Test V, resonant r φ → ∀ g : ModField V r → ℂ, Integrable g W →
      Integrable (fun x => x.character φ * g x) W := fun φ hφ g hg =>
    hg.bdd_mul (N21_2Fin.measurable_character hr hφ).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_character x φ).le)
  have h2 : ∀ φ : Test V, resonant r φ → ∫ x, x.character φ * starRingEnd ℂ (f x) ∂W = 0 :=
    fun φ hφ => by
      have h := congrArg (starRingEnd ℂ) (h1 (-φ) (resonant_neg hφ))
      rw [← integral_conj, map_zero] at h
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [map_mul, character_neg, Complex.conj_conj]
  -- a real integrable function with vanishing resonant coefficients vanishes
  have key : ∀ u : ModField V r → ℝ, Integrable u W →
      (∀ φ : Test V, resonant r φ → ∫ x, x.character φ * (u x : ℂ) ∂W = 0) → u =ᵐ[W] 0 := by
    intro u hu h
    have hp : ∀ v : ModField V r → ℝ, Integrable v W → IsFiniteMeasure
        (W.withDensity fun x => ENNReal.ofReal (v x)) := fun v hv =>
      isFiniteMeasure_withDensity_ofReal hv.2
    have hun : Integrable (fun x => -u x) W := hu.neg
    have := hp u hu
    have := hp (fun x => -u x) hun
    have hint : ∀ v : ModField V r → ℝ, Integrable v W → ∀ φ : Test V, resonant r φ →
        ∫ x, x.character φ ∂(W.withDensity fun x => ENNReal.ofReal (v x)) =
          ∫ x, x.character φ * ((max (v x) 0 : ℝ) : ℂ) ∂W := fun v hv φ hφ => by
      have e : (W.withDensity fun x => ENNReal.ofReal (v x)) =
          W.withDensity fun x => ((v x).toNNReal : ℝ≥0∞) := rfl
      rw [e, integral_withDensity_eq_integral_smul₀ hv.1.aemeasurable.real_toNNReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show (v x).toNNReal • _ = _
      rw [NNReal.smul_def, Real.coe_toNNReal', Complex.real_smul, mul_comm]
    have he : (W.withDensity fun x => ENNReal.ofReal (u x)) =
        W.withDensity fun x => ENNReal.ofReal (-u x) := by
      refine N21_2Fin.finite_law hr fun φ hφ => ?_
      have i1 : Integrable (fun x => ((max (u x) 0 : ℝ) : ℂ)) W := hu.pos_part.ofReal
      have i2 : Integrable (fun x => ((max (-u x) 0 : ℝ) : ℂ)) W := hun.pos_part.ofReal
      rw [hint u hu φ hφ, hint _ hun φ hφ, ← sub_eq_zero, ← integral_sub
        (hci φ hφ _ i1) (hci φ hφ _ i2), ← h φ hφ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show _ * ((max (u x) 0 : ℝ) : ℂ) - _ * ((max (-u x) 0 : ℝ) : ℂ) = _
      rw [← mul_sub, ← Complex.ofReal_sub]
      congr 2
      have := max_zero_sub_max_neg_zero_eq_self (u x)
      linarith
    have hae := (withDensity_eq_iff hu.1.aemeasurable.ennreal_ofReal
      hun.1.aemeasurable.ennreal_ofReal hu.lintegral_lt_top.ne).1 he
    filter_upwards [hae] with x hx
    show u x = 0
    rcases le_total 0 (u x) with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h0)] at hx
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx) h0
    · rw [ENNReal.ofReal_of_nonpos h0] at hx
      have := ENNReal.ofReal_eq_zero.1 hx.symm
      linarith
  have hconj : Integrable (fun x => starRingEnd ℂ (f x)) W :=
    (LinearIsometryEquiv.integrable_comp_iff (Complex.conjLIE)).2 hfi
  have hre := key (fun x => (f x).re) hfi.re fun φ hφ => by
    have e : ∀ x, x.character φ * (((f x).re : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (x.character φ * f x + x.character φ * starRingEnd ℂ (f x)) := fun x => by
      rw [Complex.re_eq_add_conj]; ring
    simp only [e]
    rw [integral_const_mul, integral_add (hci φ hφ _ hfi) (hci φ hφ _ hconj), h1 φ hφ, h2 φ hφ,
      add_zero, mul_zero]
  have him := key (fun x => (f x).im) hfi.im fun φ hφ => by
    have e : ∀ x, x.character φ * (((f x).im : ℝ) : ℂ) =
        (1 / (2 * Complex.I) : ℂ) * (x.character φ * f x - x.character φ * starRingEnd ℂ (f x)) :=
      fun x => by
        rw [Complex.im_eq_sub_conj]; ring
    simp only [e]
    rw [integral_const_mul, integral_sub (hci φ hφ _ hfi) (hci φ hφ _ hconj), h1 φ hφ, h2 φ hφ,
      sub_zero, mul_zero]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hre, him] with x hx hx'
  exact Complex.ext hx hx'

end IGBlueprint.Lib.N22_1Fin
