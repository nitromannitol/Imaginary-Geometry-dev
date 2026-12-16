import IGBlueprint.Lib.SemimartFreeze
import IGBlueprint.Lib.SemimartBrD

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Smooth images of Itô data

`ItoData.comp`: if the Itô data `(M, b, a)` of `X` vanish after a horizon `T` (as for a frozen
process, `ItoData.freeze`) and the bracket densities `a` are positive semidefinite, then for
`C³` maps `F_k` with bounded derivatives the process `F(X)` carries the Itô data

* martingale parts `itoProc F_k X b a`,
* drifts `itoGen F_k (X) b a`,
* brackets `brGen F_k F_l (X) a = ∇F_k · a ∇F_l`.

The martingale and bracket properties are `martingale_itoProc` and `martingale_bracket`; the
horizon makes the martingale parts bounded. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A bounded density vanishing after `T` has primitives bounded by `B T`. -/
theorem abs_integral_le_of_vanish {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ u, |g u| ≤ B)
    {T : ℝ≥0} (h0 : ∀ u, (T : ℝ) < u → g u = 0) (t : ℝ≥0) :
    |∫ u in (0 : ℝ)..t, g u| ≤ B * T := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have e : g = trunc T g := funext fun u => by
    unfold trunc; split_ifs with hu
    · rfl
    · exact h0 u (not_le.1 hu)
  rw [e, integral_trunc T hg hB0 hB t]
  refine (abs_integral_le_of_bdd hB (NNReal.coe_nonneg _)).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (min_le_right _ _)) hB0

/-- Truncation keeps the bracket densities positive semidefinite. -/
theorem psd_trunc {a : ι → ι → ℝ → Ω → ℝ}
    (hpsd : ∀ u ω (v : ι → ℝ), 0 ≤ ∑ i, ∑ j, a i j u ω * (v i * v j)) (T : ℝ≥0) (u : ℝ) (ω : Ω)
    (v : ι → ℝ) : 0 ≤ ∑ i, ∑ j, trunc T (fun w => a i j w ω) u * (v i * v j) := by
  unfold trunc
  split_ifs
  · exact hpsd u ω v
  · simp

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ}

theorem measurable_brGen_path (h : ItoData P 𝓕 X M b a K) {F G : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G) (ω : Ω) :
    Measurable fun u : ℝ => brGen F G (X u.toNNReal ω) (fun i j => a i j u ω) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (h.a_meas i j ω).mul ((((continuous_D1 hF i).comp (h.continuous_X_real ω)).mul
      ((continuous_D1 hG j).comp (h.continuous_X_real ω))).measurable)

/-- **Smooth images.** -/
theorem comp (h : ItoData P 𝓕 X M b a K) {T : ℝ≥0}
    (hbT : ∀ i u ω, (T : ℝ) < u → b i u ω = 0) (haT : ∀ i j u ω, (T : ℝ) < u → a i j u ω = 0)
    (hpsd : ∀ u ω (v : ι → ℝ), 0 ≤ ∑ i, ∑ j, a i j u ω * (v i * v j))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ k, ContDiff ℝ 3 (F k)) {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ k x, |F k x| ≤ C)
    (hD1 : ∀ k x, ‖fderiv ℝ (F k) x‖ ≤ C) (hD2 : ∀ k x, ‖fderiv ℝ (fderiv ℝ (F k)) x‖ ≤ C)
    (hLip : ∀ k x y, ‖iteratedFDeriv ℝ 2 (F k) x - iteratedFDeriv ℝ 2 (F k) y‖ ≤ C * ‖x - y‖) :
    ∃ K', ItoData P 𝓕 (fun t ω k => F k (X t ω)) (fun k => itoProc (F k) X b a)
      (fun k u ω => itoGen (F k) (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω))
      (fun k l u ω => brGen (F k) (F l) (X u.toNNReal ω) (fun i j => a i j u ω)) K' := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set Bg : ℝ := C * K * (n + n ^ 2) with hBg
  set Bb : ℝ := n ^ 2 * (K * (C * C)) with hBb
  have hK := h.K_nonneg
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hBg0 : 0 ≤ Bg := by positivity
  have hBb0 : 0 ≤ Bb := by positivity
  have hgen : ∀ k u ω, |itoGen (F k) (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)|
      ≤ Bg := fun k u ω =>
    abs_itoGen_le hC hK (hD1 k) (hD2 k) _ _ _ (fun i => h.b_bdd i u ω) (fun i j => h.a_bdd i j u ω)
  have hbr : ∀ k l u ω, |brGen (F k) (F l) (X u.toNNReal ω) (fun i j => a i j u ω)| ≤ Bb :=
    fun k l u ω => abs_brGen_le hC hK (hD1 k) (hD1 l) _ _ fun i j => h.a_bdd i j u ω
  have hvan : ∀ k u ω, (T : ℝ) < u →
      itoGen (F k) (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω) = 0 :=
    fun k u ω hu => by
      rw [itoGen_eq]
      simp only [hbT _ u ω hu, haT _ _ u ω hu, zero_mul, Finset.sum_const_zero, mul_zero,
        add_zero]
  have hgenI : ∀ k t ω, |genInt (F k) X b a 0 t ω| ≤ Bg * T := fun k t ω => by
    unfold genInt
    rw [NNReal.coe_zero]
    exact abs_integral_le_of_vanish (h.measurable_itoGen_path (hF k) ω) (hgen k · ω)
      (fun u hu => hvan k u ω hu) t
  refine ⟨C + Bg * (T + 1) + Bb, ?_⟩
  have hT : (0 : ℝ) ≤ T := NNReal.coe_nonneg T
  have hle1 : C + Bg * T ≤ C + Bg * (T + 1) + Bb := by nlinarith
  have hle2 : Bg ≤ C + Bg * (T + 1) + Bb := by nlinarith
  have hle3 : Bb ≤ C + Bg * (T + 1) + Bb := by nlinarith
  exact {
    K_nonneg := by positivity
    mart := fun k => h.martingale_itoProc (hF k) hC (hF0 k) (hD1 k) (hD2 k) (hLip k)
    bdd := fun k t ω => by
      unfold itoProc
      exact ((abs_sub _ _).trans (add_le_add (hF0 k _) (hgenI k t ω))).trans hle1
    cont := fun k ω => by
      unfold itoProc genInt
      refine ((hF k).continuous.comp (h.continuous_X ω)).sub ?_
      simp only [NNReal.coe_zero]
      exact (intervalIntegral.continuous_primitive
        (fun p q => h.intervalIntegrable_itoGen (hF k) hC (hD1 k) (hD2 k) ω p q) 0).comp
        NNReal.continuous_coe
    bracket := fun k l => by
      have := h.martingale_bracket (hF k) (hF l) hC (hF0 k) (hD1 k) (hD2 k) (hLip k) (hF0 l)
        (hD1 l) (hD2 l) (hLip l)
      unfold brInt at this
      simp only [NNReal.coe_zero] at this
      exact this
    a_bdd := fun k l u ω => (hbr k l u ω).trans hle3
    a_nonneg := fun k u ω => hpsd u ω (fun i => D1 (F k) (X u.toNNReal ω) i)
    a_meas := fun k l ω => h.measurable_brGen_path (hF k) (hF l) ω
    b_bdd := fun k u ω => (hgen k u ω).trans hle2
    b_meas := fun k ω => h.measurable_itoGen_path (hF k) ω
    eq := fun t ω => by
      funext k
      simp only [Mv, Dv, itoProc, genInt, NNReal.coe_zero, Pi.add_apply, sub_add_cancel]
    adapted := fun t => by
      refine Continuous.comp_stronglyMeasurable (g := fun x k => F k x)
        (continuous_pi fun k => (hF k).continuous) (h.adapted t) }

/-- **Smooth images of a frozen process.** -/
theorem comp_freeze (h : ItoData P 𝓕 X M b a K) (T : ℝ≥0)
    (hpsd : ∀ u ω (v : ι → ℝ), 0 ≤ ∑ i, ∑ j, a i j u ω * (v i * v j))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ k, ContDiff ℝ 3 (F k)) {C : ℝ} (hC : 0 ≤ C) (hF0 : ∀ k x, |F k x| ≤ C)
    (hD1 : ∀ k x, ‖fderiv ℝ (F k) x‖ ≤ C) (hD2 : ∀ k x, ‖fderiv ℝ (fderiv ℝ (F k)) x‖ ≤ C)
    (hLip : ∀ k x y, ‖iteratedFDeriv ℝ 2 (F k) x - iteratedFDeriv ℝ 2 (F k) y‖ ≤ C * ‖x - y‖) :
    ∃ K', ItoData P 𝓕 (fun t ω k => F k (X (min t T) ω))
      (fun k => itoProc (F k) (fun t => X (min t T)) (fun i u ω => trunc T (fun v => b i v ω) u)
        (fun i j u ω => trunc T (fun v => a i j v ω) u))
      (fun k u ω => itoGen (F k) (X (min u.toNNReal T) ω)
        (fun i => trunc T (fun v => b i v ω) u) (fun i j => trunc T (fun v => a i j v ω) u))
      (fun k l u ω => brGen (F k) (F l) (X (min u.toNNReal T) ω)
        (fun i j => trunc T (fun v => a i j v ω) u)) K' :=
  (h.freeze T).comp (fun i u ω hu => if_neg (not_le.2 hu))
    (fun i j u ω hu => if_neg (not_le.2 hu)) (psd_trunc hpsd T) hF hC hF0 hD1 hD2 hLip

end ItoData

end IGBlueprint.Lib.Semimart
