import MoT.LevBasic
import MoT.POIHDef

/-!
# part C: joint independence over cells, regrouping, small cells of a path, additive functions
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIH

variable {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Independent vectors of independent Poisson variables together. -/
theorem isPC_prod {r : κ → ι → ℝ≥0} {Z : κ → Ω → ι → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P) (hi : iIndepFun Z P)
    (h : ∀ k, IsPC (r k) (fun i ω => Z k ω i) P) :
    IsPC (fun p : κ × ι => r p.1 p.2) (fun p ω => Z p.1 ω p.2) P := by
  intro θ
  have h1 := hi.integral_fun_prod_comp (f := fun k (x : ι → ℝ) => Complex.exp (∑ i, (θ (k, i) * x i : ℝ) * Complex.I)) hZ
    (fun k => (Continuous.aestronglyMeasurable (by fun_prop)))
  simp_rw [fun k => h k fun i => θ (k, i)] at h1
  rw [Fintype.sum_prod_type, Complex.exp_sum, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [Fintype.sum_prod_type, Complex.exp_sum]

/-- Regrouping of independent discrete variables. -/
theorem indep_group {D : κ × ι → Ω → ℕ} (hD : ∀ p, AEMeasurable (D p) P) (h : iIndepFun D P) :
    iIndepFun (fun (i : ι) ω (k : κ) => D (k, i) ω) P := by
  have hm : ∀ i, AEMeasurable (fun ω (k : κ) => D (k, i) ω) P := fun i => AEMeasurable.of_eval fun k => hD _
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  refine Measure.ext_of_singleton fun x => ?_
  have h1 : ∀ i, (P.map fun ω (k : κ) => D (k, i) ω) {x i} = ∏ k, (P.map (D (k, i))) {x i k} := by
    intro i
    rw [(h.precomp (g := fun k : κ => (k, i)) fun a b hab => (Prod.ext_iff.1 hab).1).map_fun_eq_pi_map fun k => hD _,
      Measure.pi_singleton]
  have h2 : (P.map fun ω i (k : κ) => D (k, i) ω) {x} = (P.map fun ω p => D p ω) {fun p => x p.2 p.1} := by
    rw [Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hm) (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hD) (measurableSet_singleton _)]
    congr 1
    ext ω
    simp only [mem_preimage, mem_singleton_iff, funext_iff, Prod.forall]
    exact forall_comm
  rw [h2, h.map_fun_eq_pi_map hD, Measure.pi_singleton, Measure.pi_singleton, Fintype.prod_prod_type, Finset.prod_comm]
  simp_rw [h1]

/-- An additive function on `[0,∞)` is linear. -/
theorem additive_linear {f : ℝ≥0 → ℝ≥0} (h : ∀ s t, f (s + t) = f s + f t) (t : ℝ≥0) : f t = f 1 * t := by
  have hm : Monotone f := fun a b hab => by
    rw [← add_tsub_cancel_of_le hab, h]; exact le_self_add
  have h0 : f 0 = 0 := by simpa using h 0 0
  have hn : ∀ (n : ℕ) x, f (n * x) = n * f x := by
    intro n x
    induction n with
    | zero => simp [h0]
    | succ n ih => push_cast; rw [add_mul, add_mul, h, ih, one_mul, one_mul]
  have hb : ∀ n : ℕ, (n : ℝ) * |(f t : ℝ) - f 1 * t| ≤ f 1 := by
    intro n
    have h1 := Nat.floor_le (zero_le (a := (n : ℝ≥0) * t))
    have h2 := (Nat.lt_floor_add_one ((n : ℝ≥0) * t)).le
    set m := ⌊(n : ℝ≥0) * t⌋₊
    have h3 := hm h1
    have h4 := hm h2
    rw [hn, ← mul_one (m : ℝ≥0), hn] at h3
    rw [hn, h, ← mul_one (m : ℝ≥0), hn] at h4
    have h1' : (m : ℝ) ≤ n * t := by exact_mod_cast h1
    have h2' : (n : ℝ) * t ≤ m + 1 := by exact_mod_cast h2
    have h3' : (m : ℝ) * f 1 ≤ n * f t := by exact_mod_cast h3
    have h4' : (n : ℝ) * f t ≤ m * f 1 + f 1 := by exact_mod_cast h4
    have h5 : (0 : ℝ) ≤ f 1 := (f 1).2
    rw [← abs_of_nonneg (n.cast_nonneg (α := ℝ)), ← abs_mul, abs_le]
    constructor <;> nlinarith
  have h6 : |(f t : ℝ) - f 1 * t| = 0 := by
    by_contra hc
    have hc' : 0 < |(f t : ℝ) - f 1 * t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hc)
    obtain ⟨n, hn'⟩ := exists_nat_gt ((f 1 : ℝ) / |(f t : ℝ) - f 1 * t|)
    rw [div_lt_iff₀ hc'] at hn'
    exact absurd (hb n) (not_le.2 hn')
  have h7 := sub_eq_zero.1 (abs_eq_zero.1 h6)
  exact_mod_cast h7

/-- A right continuous nondecreasing path in `ℕ^ι` with unit jumps, never two at once: short intervals contain at most one jump. -/
theorem small_cells {c : ℝ≥0 → ι → ℕ} (mono : Monotone c) (rcont : ∀ t, ContinuousWithinAt c (Ici t) t)
    (unit : ∀ t, ∑ i, jump c t i ≤ 1) (T : ℝ≥0) :
    ∃ δ > 0, ∀ s t, s ≤ t → t ≤ T → (t : ℝ) - s < δ → ∑ i, (c t i - c s i) ≤ 1 := by
  have key : ∀ x : ℝ≥0, ∃ ε > 0, ∀ s ∈ Metric.ball x ε, ∀ t ∈ Metric.ball x ε, s ≤ t → ∑ i, (c t i - c s i) ≤ 1 := by
    intro x
    have h1 : ∀ᶠ t in 𝓝[≥] x, c t = c x := (rcont x).eventually_mem (s := {c x}) (by simp)
    have h2 : ∀ᶠ s in 𝓝[<] x, c s = Function.leftLim c x := by
      rcases eq_or_neBot (𝓝[<] x) with h | h
      · rw [h]; exact eventually_bot
      · have h3 : Tendsto c (𝓝[<] x) (𝓝 fun i => Function.leftLim (fun s => c s i) x) :=
          tendsto_pi_nhds.2 fun i => Monotone.tendsto_leftLim (fun a b hab => mono hab i) x
        have h4 := leftLim_eq_of_tendsto h3
        rw [h4]
        exact h3.eventually_mem (s := {fun i => Function.leftLim (fun s => c s i) x}) (by simp)
    have h5 : ∀ᶠ s in 𝓝 x, (x ≤ s → c s = c x) ∧ (s < x → c s = Function.leftLim c x) :=
      (eventually_nhdsWithin_iff.1 h1).and (eventually_nhdsWithin_iff.1 h2)
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    refine ⟨ε, hε, fun s hs t ht hst => ?_⟩
    rcases lt_or_ge t x with h | h
    · rw [(h6 s hs).2 (hst.trans_lt h), (h6 t ht).2 h]; simp
    · rcases lt_or_ge s x with h' | h'
      · rw [(h6 s hs).2 h', (h6 t ht).1 h]
        exact unit x
      · rw [(h6 s hs).1 h', (h6 t ht).1 h]; simp
  choose ε hε h using key
  obtain ⟨δ, hδ, h1⟩ := lebesgue_number_lemma_of_metric (s := Icc 0 T) isCompact_Icc (c := fun x => Metric.ball x (ε x))
    (fun x => Metric.isOpen_ball) (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hε x)⟩)
  refine ⟨δ, hδ, fun s t hst htT hd => ?_⟩
  obtain ⟨x, hx⟩ := h1 t ⟨zero_le, htT⟩
  refine h x s (hx ?_) t (hx (Metric.mem_ball_self hδ)) hst
  rw [Metric.mem_ball, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hst))]
  exact hd

end MoT.POIH
