import IGBlueprint.Lib.N2_2Act3

/-! Elementary old-clock martingale increments and their mixed bracket.
A bounded coefficient known at the start of an interval can be retained
when the terminal variable is later read through a stopping-time clock. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {X Y D : ℝ≥0 → Ω → ℝ}

/-- Freeze a martingale at a deterministic time. -/
theorem ambient_martingale_min (hX : Martingale X F P) (T : ℝ≥0) :
    Martingale (fun r => X (min r T)) F P := by
  refine ⟨fun r => (hX.1 _).mono (F.mono (min_le_left _ _)),fun i j hij => ?_⟩
  change P[X (min j T) | F i] =ᵐ[P] X (min i T)
  by_cases hi : i ≤ T
  · rw [min_eq_left hi]
    exact hX.2 i (min j T) (le_min hij hi)
  · have hTi : T ≤ i := le_of_not_ge hi
    rw [min_eq_right hTi,min_eq_right (hTi.trans hij)]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le i)
      ((hX.1 T).mono (F.mono hTi)) (hX.integrable T))

/-- A bounded coefficient known at the left end of a deterministic
interval multiplies the martingale increment on that interval. -/
def ambientMartCut (X : ℝ≥0 → Ω → ℝ) (c : Ω → ℝ) (s t : ℝ≥0) (r : ℝ≥0) (ω : Ω) :=
  c ω * (X (min r t) ω - X (min r s) ω)

theorem martingale_ambientMartCut (hX : Martingale X F P) {s t : ℝ≥0} (hst : s ≤ t)
    {c : Ω → ℝ} (hc : StronglyMeasurable[F s] c) {C : ℝ} (hC : ∀ ω, |c ω| ≤ C) :
    Martingale (ambientMartCut X c s t) F P := by
  let M := ambientMartCut X c s t
  have hzero (r : ℝ≥0) (hr : r ≤ s) : M r = 0 := by
    funext ω
    simp [M,ambientMartCut,min_eq_left hr,min_eq_left (hr.trans hst)]
  have he (r : ℝ≥0) (hr : s ≤ r) : M r = fun ω => c ω * (X (min r t) ω-X s ω) := by
    funext ω
    simp [M,ambientMartCut,min_eq_right hr]
  have hM (r : ℝ≥0) : StronglyMeasurable[F r] (M r) := by
    rcases le_total r s with hr | hr
    · rw [hzero r hr]; exact stronglyMeasurable_const
    · rw [he r hr]
      exact (hc.mono (F.mono hr)).mul (((hX.1 _).mono (F.mono (min_le_left _ _))).sub
        ((hX.1 s).mono (F.mono hr)))
  have hfuture (i j : ℝ≥0) (hsi : s ≤ i) (hij : i ≤ j) : P[M j | F i] =ᵐ[P] M i := by
    rw [he j (hsi.trans hij),he i hsi]
    have hmul := condExp_stronglyMeasurable_mul_of_bound (F.le i)
      (hc.mono (F.mono hsi)) ((hX.integrable (min j t)).sub (hX.integrable s)) C
        (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC ω)
    have hsub := condExp_sub (hX.integrable (min j t)) (hX.integrable s) (F i)
    have hstop := (ambient_martingale_min hX t).2 i j hij
    have hs := condExp_of_stronglyMeasurable (F.le i) ((hX.1 s).mono (F.mono hsi)) (hX.integrable s)
    filter_upwards [hmul,hsub,hstop] with ω ha hb hd
    change (P[c * (X (min j t)-X s) | F i]) ω = _
    change (P[X (min j t) | F i]) ω = X (min i t) ω at hd
    rw [ha,Pi.mul_apply,hb,Pi.sub_apply,hd,hs]
  refine ⟨hM,fun i j hij => ?_⟩
  change P[M j | F i] =ᵐ[P] M i
  by_cases hi : s ≤ i
  · exact hfuture i j hi hij
  · have his : i ≤ s := le_of_not_ge hi
    rw [hzero i his]
    by_cases hj : s ≤ j
    · have h := condExp_condExp_of_le (μ := P) (F.mono his) (F.le s) (f := M j)
      refine h.symm.trans ((condExp_congr_ae (hfuture s j le_rfl hj)).trans ?_)
      rw [hzero s le_rfl,condExp_zero]
    · rw [hzero j (le_of_not_ge hj),condExp_zero]

/-- The mixed bracket of a single adapted elementary old-clock integral
with the image martingale, using the cross compensator of the two noises. -/
theorem martingale_ambientMartCut_cross (hX : Martingale X F P) (hY : Martingale Y F P)
    (hXY : Martingale (fun r ω => X r ω * Y r ω - D r ω) F P)
    {K : ℝ} (hK : 0 ≤ K) (hXK : ∀ r ω, |X r ω| ≤ K)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (hYf : ∀ r ω, Y (min r T) ω = Y r ω)
    {c : Ω → ℝ} (hc : StronglyMeasurable[F s] c) {C : ℝ} (hC : 0 ≤ C)
    (hcC : ∀ ω, |c ω| ≤ C) :
    Martingale (fun r ω => ambientMartCut X c s t r ω * Y r ω -
      c ω * (D (min r t) ω-D (min r s) ω)) F P := by
  have h₁ := martingale_ambientMartCut hXY hst hc hcC
  have h₂ := martingale_ambientMartCut hY hst (hc.mul (hX.1 s))
    (C := C*K) (fun ω => by
      change |c ω * X s ω| ≤ C*K
      rw [abs_mul]; exact mul_le_mul (hcC ω) (hXK s ω) (abs_nonneg _) hC)
  have h₃ := martingale_ambientMartCut hY htT
    ((hc.mono (F.mono hst)).mul ((hX.1 t).sub ((hX.1 s).mono (F.mono hst))))
    (C := C*(2*K)) (fun ω => by
      change |c ω * (X t ω-X s ω)| ≤ C*(2*K)
      rw [abs_mul]
      exact mul_le_mul (hcC ω) ((abs_sub _ _).trans (by linarith [hXK t ω,hXK s ω])) (abs_nonneg _) hC)
  have he : (fun r ω => ambientMartCut X c s t r ω * Y r ω -
      c ω * (D (min r t) ω-D (min r s) ω)) =
      fun r ω => ambientMartCut (fun u ω => X u ω*Y u ω-D u ω) c s t r ω -
        ambientMartCut Y (fun ω => c ω*X s ω) s t r ω +
        ambientMartCut Y (fun ω => c ω*(X t ω-X s ω)) t T r ω := by
    funext r ω
    unfold ambientMartCut
    rcases le_total r s with hrs | hsr
    · simp [min_eq_left hrs,min_eq_left (hrs.trans hst), min_eq_left (hrs.trans (hst.trans htT))]
    · rcases le_total r t with hrt | htr
      · simp only [min_eq_left hrt,min_eq_right hsr,min_eq_left (hrt.trans htT)]
        ring
      · simp only [min_eq_right htr,min_eq_right (hst.trans htr),hYf]
        ring
  rw [he]
  exact (h₁.sub h₂).add h₃

end IGBlueprint.Lib.N4_1
