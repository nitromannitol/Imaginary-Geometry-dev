import IGBlueprint.Lib.N78_MseLev
import IGBlueprint.Lib.N78_MseCpy
import IGBlueprint.Lib.N78_MseAna

/-!
# Node 78.1, the Markov step: the difference of two copies at an exit through one set

`one_side`: at the exit from `lev U₁ (l₁ n) ∩ lev U₂ (l₂ n)` through the level of `U₁`, the difference of the two joint means is a sum of four
fluctuations: of the first record and of the joint record, for both copies. These have bounded second moments and weak limit `0` (`FluctStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_not_mem exitPoint_mem_closure)
open InteractingSLE.GFF (bumpMass bumpMass_pos bumpFun integral_mul_bumpFun_of_harmonic)

/-- The conclusion of `GreenStep` for one constant. -/
def GreenAt (c C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ U : Set ℂ, IsOpen U → U ⊆ H → Att U →
    (∀ (y : ℂ) (r : ℝ), 0 < r → closedBall y r ⊆ U → c * room U y ≤ r → greenCov U (tst y r) (tst y r) ≤ C) ∧
    ∀ (y : ℂ) (r : ℝ), 0 < r → closedBall y r ⊆ U → ∀ p ∉ U, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (z : ℂ) (s : ℝ), 0 < s → closedBall z s ⊆ U → c * room U z ≤ s → dist z p < δ → |greenCov U (tst y r) (tst z s)| ≤ ε

/-- **The mean value property**, for the average as a test. -/
theorem tst_apply {T : HField} {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) {u : ℂ → ℝ} (hu : Harmonic U u) (hr : Represents T U u) {y : ℂ} {r : ℝ}
    (h0 : 0 < r) (hB : closedBall y r ⊆ U) : T (tst y r) = u y := by
  have hc : 0 < r ^ 2 * bumpMass := mul_pos (by positivity) bumpMass_pos
  unfold tst
  rw [dite_eq_left (show 0 < r ∧ closedBall y r ⊆ points hWin from ⟨h0, hB.trans hH⟩), map_smul, hr _ (by
    exact (InteractingSLE.GFF.tsupport_bumpFun_subset h0).trans hB)]
  have h1 : ∫ z, u z * bumpFun y r z = u y * (r ^ 2 * bumpMass) := integral_mul_bumpFun_of_harmonic hU hu h0 hB
  show (r ^ 2 * bumpMass)⁻¹ • ∫ z, u z * bumpFun y r z = u y
  rw [h1, smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]

/-- Covariances along places which tend to a point outside. -/
theorem cov_decay {c C : ℝ} (hG : GreenAt c C) {U : Set ℂ} (hU : IsOpen U) (hH : U ⊆ H) (hA : Att U) {y : ℕ → ℂ} {r : ℕ → ℝ} {B : ℕ → Prop} {p : ℂ}
    (hp : p ∉ U) (hy : Tendsto y atTop (𝓝 p)) (hB : ∀ n, B n → 0 < r n ∧ closedBall (y n) (r n) ⊆ U ∧ c * room U (y n) ≤ r n) (i : ℕ) (hi : B i)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, B n → |greenCov U (tst (y i) (r i)) (tst (y n) (r n))| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := (hG.2 U hU hH hA).2 (y i) (r i) (hB i hi).1 (hB i hi).2.1 p hp ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hy) δ hδ] with n hn hBn
  exact h _ _ (hB n hBn).1 (hB n hBn).2.1 (hB n hBn).2.2 hn

variable {q : ℝ} {w : Word} {Ω : Type} [MeasurableSpace Ω] {W : Measure Ω}

/-- The fluctuation at the place `n`. -/
def fl {Y : Type} (F : HField → Y) (T : HField → HField) (y : ℕ → Y × Ω → ℂ) (r : ℕ → Y × Ω → ℝ) (B : ℕ → Set (Y × Ω)) (n : ℕ) : HField × Ω → ℝ :=
  {z | (F z.1, z.2) ∈ B n}.indicator fun z => (z.1 - T z.1) (tst (y n (F z.1, z.2)) (r n (F z.1, z.2)))

/-- `FluctStep` for one of two copies. -/
theorem fluct_copy (hF : FluctStep) (hq : flowing q) {Y : Type} [MeasurableSpace Y] {F : HField → Y} {S : Y → Set ℂ} {T : HField → HField}
    (mF : Measurable F) (k : Kern (w.field q) F S T) [IsProbabilityMeasure W] {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {η : Ξ → HField} {ξ : Ξ → Ω} (mη : Measurable η) (mξ : Measurable ξ) (hmap : Q.map (fun x => (η x, ξ x)) = (w.field q).prod W)
    {y : ℕ → Y × Ω → ℂ} {r : ℕ → Y × Ω → ℝ} {B : ℕ → Set (Y × Ω)} {C : ℝ} (hC : 0 ≤ C) (my : ∀ n, Measurable (y n)) (mr : ∀ n, Measurable (r n))
    (mB : ∀ n, MeasurableSet (B n))
    (h1 : ∀ᵐ z ∂(w.field q).prod W, ∀ n, (F z.1, z.2) ∈ B n → 0 < r n (F z.1, z.2) ∧ closedBall (y n (F z.1, z.2)) (r n (F z.1, z.2)) ⊆ H \ S (F z.1) ∧
      greenCov (H \ S (F z.1)) (tst (y n (F z.1, z.2)) (r n (F z.1, z.2))) (tst (y n (F z.1, z.2)) (r n (F z.1, z.2))) ≤ C)
    (h2 : ∀ᵐ z ∂(w.field q).prod W, ∀ i, (F z.1, z.2) ∈ B i → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (F z.1, z.2) ∈ B n →
      |greenCov (H \ S (F z.1)) (tst (y i (F z.1, z.2)) (r i (F z.1, z.2))) (tst (y n (F z.1, z.2)) (r n (F z.1, z.2)))| ≤ ε) :
    (∀ n, MemLp (fun x => fl F T y r B n (η x, ξ x)) 2 Q ∧ ∫ x, fl F T y r B n (η x, ξ x) ^ 2 ∂Q ≤ C) ∧
      ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * fl F T y r B n (η x, ξ x) ∂Q) atTop (𝓝 0) := by
  have mm := (mη.prodMk mξ).aemeasurable (μ := Q)
  exact hF q w hq F S T mF k W Q η ξ mη mξ hmap y r B C hC my mr mB (ae_of_ae_map mm (by rw [hmap]; exact h1)) (ae_of_ae_map mm (by rw [hmap]; exact h2))

/-- Four such functions. -/
theorem four {Ξ : Type} [MeasurableSpace Ξ] {Q : Measure Ξ} {f g f' g' : ℕ → Ξ → ℝ} {C : ℝ}
    (hf : (∀ n, MemLp (f n) 2 Q ∧ ∫ x, f n x ^ 2 ∂Q ≤ C) ∧ ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * f n x ∂Q) atTop (𝓝 0))
    (hg : (∀ n, MemLp (g n) 2 Q ∧ ∫ x, g n x ^ 2 ∂Q ≤ C) ∧ ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * g n x ∂Q) atTop (𝓝 0))
    (hf' : (∀ n, MemLp (f' n) 2 Q ∧ ∫ x, f' n x ^ 2 ∂Q ≤ C) ∧ ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * f' n x ∂Q) atTop (𝓝 0))
    (hg' : (∀ n, MemLp (g' n) 2 Q ∧ ∫ x, g' n x ^ 2 ∂Q ≤ C) ∧ ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * g' n x ∂Q) atTop (𝓝 0))
    [IsProbabilityMeasure Q] :
    (∀ n, MemLp (fun x => f n x - g n x - (f' n x - g' n x)) 2 Q ∧ ∫ x, (f n x - g n x - (f' n x - g' n x)) ^ 2 ∂Q ≤ 16 * C) ∧
      ∀ X : Ξ → ℝ, Measurable X → (∀ x, |X x| ≤ 1) → Tendsto (fun n => ∫ x, X x * (f n x - g n x - (f' n x - g' n x)) ∂Q) atTop (𝓝 0) := by
  have hm : ∀ n, MemLp (fun x => f n x - g n x - (f' n x - g' n x)) 2 Q := fun n =>
    ((hf.1 n).1.sub (hg.1 n).1).sub ((hf'.1 n).1.sub (hg'.1 n).1)
  refine ⟨fun n => ⟨hm n, ?_⟩, fun X hX hb => ?_⟩
  · have i1 := (hf.1 n).1.integrable_sq
    have i2 := (hg.1 n).1.integrable_sq
    have i3 := (hf'.1 n).1.integrable_sq
    have i4 := (hg'.1 n).1.integrable_sq
    have key : ∫ x, (f n x - g n x - (f' n x - g' n x)) ^ 2 ∂Q ≤ ∫ x, 4 * ((f n x ^ 2 + g n x ^ 2) + (f' n x ^ 2 + g' n x ^ 2)) ∂Q :=
      integral_mono (hm n).integrable_sq (((i1.add i2).add (i3.add i4)).const_mul 4) fun x => by
        show (f n x - g n x - (f' n x - g' n x)) ^ 2 ≤ 4 * ((f n x ^ 2 + g n x ^ 2) + (f' n x ^ 2 + g' n x ^ 2))
        nlinarith [sq_nonneg (f n x + g n x), sq_nonneg (f' n x + g' n x), sq_nonneg (f n x - g n x + (f' n x - g' n x))]
    have e : ∫ x, 4 * ((f n x ^ 2 + g n x ^ 2) + (f' n x ^ 2 + g' n x ^ 2)) ∂Q =
        4 * ((∫ x, f n x ^ 2 ∂Q + ∫ x, g n x ^ 2 ∂Q) + (∫ x, f' n x ^ 2 ∂Q + ∫ x, g' n x ^ 2 ∂Q)) := by
      rw [integral_const_mul, ← integral_add i1 i2, ← integral_add i3 i4]
      exact congrArg _ (integral_add (i1.add i2) (i3.add i4))
    linarith [(hf.1 n).2, (hg.1 n).2, (hf'.1 n).2, (hg'.1 n).2]
  · have h := ((hf.2 X hX hb).sub (hg.2 X hX hb)).sub ((hf'.2 X hX hb).sub (hg'.2 X hX hb))
    simp only [sub_zero] at h
    refine h.congr fun n => ?_
    have j1 := (bmul hX hb (hf.1 n).1).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have j2 := (bmul hX hb (hg.1 n).1).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have j3 := (bmul hX hb (hf'.1 n).1).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have j4 := (bmul hX hb (hg'.1 n).1).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [← integral_sub j1 j2, ← integral_sub j3 j4]
    refine (integral_sub (j1.sub j2) (j3.sub j4)).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    show X x * f n x - X x * g n x - (X x * f' n x - X x * g' n x) = _
    ring

/-! ### Measurability of the exits from the levels -/

theorem gauge_meas {K : Type} [MeasurableSpace K] {S : K → Set ℂ} (hS : ∀ O : Set ℂ, IsOpen O → O ⊆ H → MeasurableSet {y | Disjoint (S y) O}) :
    Measurable fun x : K × ℂ => gauge (H \ S x.1) x.2 :=
  (measurable_room hS).div (measurable_const.add ((measurable_norm.comp measurable_snd).pow_const 2))

theorem exit_meas_of {K : Type} [MeasurableSpace K] {Z : ℝ≥0 → Ω → ℂ} (hZ : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous (Z · ω)) {D : K → Set ℂ}
    {G : K × ℂ → ℝ} (hG : Measurable G) (hGc : ∀ k, Continuous fun z => G (k, z)) (h : ∀ k, D k = {z | 0 < G (k, z)}) :
    Measurable fun x : K × Ω => exitPoint (D x.1) (Z · x.2) := by
  have e : D = fun k => {z | 0 < G (k, z)} := funext h
  subst e
  exact measurable_exitPoint hZ hc hG hGc

theorem lev_eq (U : Set ℂ) (a : ℕ) : lev U a = {z | 0 < gauge U z - (1 / 2 : ℝ) ^ a} := ext fun z =>
  (sub_pos (a := gauge U z) (b := (1 / 2 : ℝ) ^ a)).symm

theorem lev_eq₂ (U V : Set ℂ) (a b : ℕ) : lev U a ∩ lev V b = {z | 0 < min (gauge U z - (1 / 2 : ℝ) ^ a) (gauge V z - (1 / 2 : ℝ) ^ b)} := by
  ext z
  show (1 / 2 : ℝ) ^ a < gauge U z ∧ (1 / 2 : ℝ) ^ b < gauge V z ↔ 0 < min (gauge U z - (1 / 2 : ℝ) ^ a) (gauge V z - (1 / 2 : ℝ) ^ b)
  rw [lt_min_iff, sub_pos, sub_pos]

theorem lev_exit_meas {K : Type} [MeasurableSpace K] {U : K → Set ℂ} (hU : Measurable fun x : K × ℂ => gauge (U x.1) x.2)
    {Z : ℝ≥0 → Ω → ℂ} (hZ : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous (Z · ω)) (a : ℕ) :
    Measurable fun x : K × Ω => exitPoint (lev (U x.1) a) (Z · x.2) := by
  have h1 : Measurable fun x : K × ℂ => gauge (U x.1) x.2 - (1 / 2 : ℝ) ^ a := hU.sub_const _
  have h2 : ∀ k : K, Continuous fun z => gauge (U k) z - (1 / 2 : ℝ) ^ a := fun _ => (gauge_cont _).sub continuous_const
  exact exit_meas_of hZ hc (D := fun k => lev (U k) a) h1 h2 fun _ => lev_eq _ _

theorem lev_exit_meas₂ {K : Type} [MeasurableSpace K] {U V : K → Set ℂ} (hU : Measurable fun x : K × ℂ => gauge (U x.1) x.2)
    (hV : Measurable fun x : K × ℂ => gauge (V x.1) x.2) {Z : ℝ≥0 → Ω → ℂ} (hZ : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous (Z · ω)) (a b : ℕ) :
    Measurable fun x : K × Ω => exitPoint (lev (U x.1) a ∩ lev (V x.1) b) (Z · x.2) := by
  have h1 : Measurable fun x : K × ℂ => min (gauge (U x.1) x.2 - (1 / 2 : ℝ) ^ a) (gauge (V x.1) x.2 - (1 / 2 : ℝ) ^ b) :=
    (hU.sub_const _).min (hV.sub_const _)
  have h2 : ∀ k : K, Continuous fun z => min (gauge (U k) z - (1 / 2 : ℝ) ^ a) (gauge (V k) z - (1 / 2 : ℝ) ^ b) := fun _ =>
    ((gauge_cont _).sub continuous_const).min ((gauge_cont _).sub continuous_const)
  exact exit_meas_of hZ hc (D := fun k => lev (U k) a ∩ lev (V k) b) h1 h2 fun _ => lev_eq₂ _ _ _ _

/-- The event that a measurable place is in a level. -/
theorem lev_event {K : Type} [MeasurableSpace K] {U : K → Set ℂ} (hU : Measurable fun x : K × ℂ => gauge (U x.1) x.2) {y : K × Ω → ℂ}
    (my : Measurable y) (a : ℕ) : MeasurableSet {x : K × Ω | y x ∈ lev (U x.1) a} :=
  measurableSet_lt measurable_const (hU.comp (measurable_fst.prodMk my))

end IGBlueprint.Lib.N78_Mse
