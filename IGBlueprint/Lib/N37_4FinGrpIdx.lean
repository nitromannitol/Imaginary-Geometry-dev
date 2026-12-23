import IGBlueprint.Lib.N29_7FinCond
import IGBlueprint.Lib.N28_4FinJoint

/-!
# Node 37.4, `LocalStep`: the turn of the ray with respect to the field

`exists_index`: almost surely the integer of the alignment of a ray of the plane with its field is read from the ray and from the field near
the origin. If two fields have the same ray, and near the origin they differ by `k` periods, the integers differ by `k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_3Fin

variable {p : Seed} {ν : Measure (PlanePair p)}

/-- What is known from the past of the ray is almost surely a function of the ray. -/
theorem same_of_past {τ : PlaneRay → ℝ} {f : PlanePair p → ℝ} (hf : AEStronglyMeasurable[Fst ν τ] f ν) :
    ∃ S : Set (PlanePair p), (∀ᵐ x ∂ν, x ∈ S) ∧ ∀ x ∈ S, ∀ x' ∈ S, x.1 = x'.1 → f x = f x' := by
  have h1 : ∀ q : ℚ, ∃ C, ∀ᵐ x ∂ν, x ∈ {x | hf.mk f x < q} ↔ hist τ x ∈ C := fun q => by
    have h2 : MeasurableSet[Fst ν τ] {x | hf.mk f x < q} := hf.stronglyMeasurable_mk.measurable measurableSet_Iio
    obtain ⟨-, C, -, h3⟩ := mem_readSigma.1 h2
    exact ⟨C, h3⟩
  choose C hC using h1
  refine ⟨{x | f x = hf.mk f x ∧ ∀ q : ℚ, x ∈ {x | hf.mk f x < q} ↔ hist τ x ∈ C q}, ?_, ?_⟩
  · filter_upwards [hf.ae_eq_mk, ae_all_iff.2 hC] with x h2 h3 using ⟨h2, h3⟩
  · rintro x ⟨h2, h3⟩ x' ⟨h4, h5⟩ h
    have h6 : hist τ x = hist τ x' := by unfold hist; rw [h]
    rw [h2, h4]
    refine le_antisymm (le_of_forall_lt_rat_imp_le fun q hq => ?_) (le_of_forall_lt_rat_imp_le fun q hq => ?_)
    · exact ((h3 q).2 (h6 ▸ (h5 q).1 hq)).le
    · exact ((h5 q).2 (h6 ▸ (h3 q).1 hq)).le

/-- **The integer of the alignment.** -/
theorem exists_index (hp : p.good) (hk : p.q < 4) : ∃ (I : PlanePair p → ℤ) (S : Set (PlanePair p)), (∀ᵐ x ∂entrance p, x ∈ S) ∧
    (∀ x ∈ S, ∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) → i = I x + m) ∧
    ∀ x ∈ S, ∀ x' ∈ S, x.1 = x'.1 → ∀ k : ℤ, (∀ᶠ j in atTop, x'.2.rep (nearTest j) = x.2.rep (nearTest j) + k * p.r) → I x' = I x + k := by
  have := N24_5.Closed.isProb_entrance hp
  have hJ := (N24_5.Closed.isEntrance hp).2.1
  have hr := r_pos hp
  obtain ⟨M, n, hM⟩ := exists_stopData hJ (N25_1Fin.stop_const (ν := entrance p) ((0 : ℕ) : ℝ))
  have hM0 := hM
  simp only [Nat.cast_zero] at hM0
  have hn := N29_7Fin.aesm_int hJ hM (N29_7Fin.aesm_U hp hk 0) (N29_7Fin.aesm_X 0)
  obtain ⟨S₀, hS₀, h0⟩ := same_of_past hn
  choose S hS h1 using fun j : ℕ => same_of_past (mean_aesm hM.green (nearTest j))
  have h2 := N22_1Fin.exists_index (F := hist fun _ => (0 : ℝ)) hr measurable_snd.aemeasurable hM0.green (ae_pit hp hJ fun _ => 0)
  refine ⟨idx M n, {x | x ∈ S₀ ∧ (∀ j, x ∈ S j) ∧ (∀ i m : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (m * p.r)) → i = idx M n x + m) ∧
    Tendsto (fun j => dif Prod.snd M (nearTest j) x) atTop (𝓝 (p.r * nIdx p.r fun j => dif Prod.snd M (nearTest j) x))}, ?_,
    fun x hx => hx.2.2.1, ?_⟩
  · filter_upwards [hS₀, ae_all_iff.2 hS, N25_1Fin.align_idx hp hJ hM0, h2] with x a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  · rintro x ⟨a1, a2, -, a4⟩ x' ⟨b1, b2, -, b4⟩ hx k hk
    have e1 : n x' = n x := by
      have := h0 x a1 x' b1 hx
      exact_mod_cast (mul_right_cancel₀ hr.ne' this).symm
    have e2 : Tendsto (fun j => dif Prod.snd M (nearTest j) x') atTop
        (𝓝 (p.r * nIdx p.r (fun j => dif Prod.snd M (nearTest j) x) + k * p.r)) := by
      refine (a4.add_const (k * p.r)).congr' (hk.mono fun j hj => ?_)
      show x.2.rep (nearTest j) - M x (nearTest j) + k * p.r = x'.2.rep (nearTest j) - M x' (nearTest j)
      rw [hj, h1 j x (a2 j) x' (b2 j) hx]; ring
    have e3 := tendsto_nhds_unique b4 e2
    have e4 : (nIdx p.r (fun j => dif Prod.snd M (nearTest j) x') : ℝ) = nIdx p.r (fun j => dif Prod.snd M (nearTest j) x) + k := by
      have e5 : p.r * (nIdx p.r (fun j => dif Prod.snd M (nearTest j) x') : ℝ) =
        p.r * (nIdx p.r (fun j => dif Prod.snd M (nearTest j) x) + k) := by rw [e3]; ring
      exact mul_left_cancel₀ hr.ne' e5
    have e6 : nIdx p.r (fun j => dif Prod.snd M (nearTest j) x') = nIdx p.r (fun j => dif Prod.snd M (nearTest j) x) + k := by
      exact_mod_cast e4
    unfold idx
    rw [e6, e1]; ring

/-- A function which vanishes near the origin is not seen by the tests near the origin. -/
theorem near_zero {ψ : ℂ → ℝ} (h : (0 : ℂ) ∉ tsupport ψ) : ∀ᶠ j in atTop, ∫ z, nearTest j z * ψ z = 0 := by
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 (isClosed_tsupport ψ).isOpen_compl 0 h
  have h1 : Tendsto (fun j : ℕ => 2 * ((4 : ℝ)⁻¹) ^ j) atTop (𝓝 (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2))] with j hj
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  by_cases hz : nearTest j z = 0
  · show _ * _ = 0; rw [hz, zero_mul]
  · have h2 := nearTest_supp hz
    have h3 : ‖z‖ ^ 2 < δ ^ 2 := by
      have h4 : ‖z‖ ^ 2 < 2 * ((4 : ℝ)⁻¹) ^ j := by
        rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; linarith
      exact h4.trans hj
    have h5 : z ∈ Metric.ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff]; exact lt_of_pow_lt_pow_left₀ 2 hδ.le h3
    show _ * _ = 0
    rw [image_eq_zero_of_notMem_tsupport (hd h5), mul_zero]

end IGBlueprint.Lib.N37_4Fin
