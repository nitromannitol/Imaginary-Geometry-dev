import IGBlueprint.Lib.N21_1PairPositiveWidth
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Positive-width strong existence for an arbitrary measurable random
initial width. The countable deterministic lower bounds are selected
using only the time-zero state. -/
theorem exists_extended_random_width {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {z : Ω → ℝ × (ℝ × ℝ)} (hzm : Measurable[F 0] z)
    (hz : ∀ ω, 0 ≤ (z ω).1 ∧ 0 ≤ (z ω).2.1)
    (hzw : ∀ ω, 0 < (z ω).1+(z ω).2.1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x) (T : ℝ≥0) :
    ∃ U : IterPaths F z, ∀ᵐ ω ∂P,
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U.1 t ω).1)
        (fun t => (U.1 t ω).2.1) (fun t => (U.1 t ω).2.2) T := by
  classical
  let S (ω : Ω) := (z ω).1+(z ω).2.1
  have hSm : Measurable[F 0] S := hzm.fst.add hzm.snd.fst
  let m (n : ℕ) := 1/((n:ℝ)+1)
  have hm (n : ℕ) : 0 < m n := by dsimp [m]; positivity
  let ix (ω : Ω) := ⌈(S ω)⁻¹⌉₊
  have hix : Measurable[F 0] ix := by
    letI : MeasurableSpace Ω := F 0
    exact hSm.inv.nat_ceil
  have hwidth (ω : Ω) : m (ix ω) ≤ S ω := by
    have h₁ : (S ω)⁻¹ ≤ (ix ω:ℝ) := Nat.le_ceil _
    have h₂ : 0 < (ix ω:ℝ)+1 := by positivity
    dsimp only [m]
    apply (div_le_iff₀ h₂).2
    have hp := hzw ω
    have h₃ := mul_le_mul_of_nonneg_left h₁ hp.le
    rw [mul_inv_cancel₀ hp.ne'] at h₃
    nlinarith
  let Z (n : ℕ) (ω : Ω) := if m n ≤ S ω then z ω else (m n,(0,(z ω).2.2))
  have hZm (n : ℕ) : Measurable[F 0] (Z n) := by
    letI : MeasurableSpace Ω := F 0
    exact Measurable.ite (measurableSet_le measurable_const hSm) hzm
      (measurable_const.prodMk (measurable_const.prodMk hzm.snd.snd))
  have hZ (n : ℕ) (ω : Ω) : 0 ≤ (Z n ω).1 ∧ 0 ≤ (Z n ω).2.1 := by
    by_cases h : m n ≤ S ω
    · simpa only [Z,h,if_true] using hz ω
    · simp only [Z,h,if_false]
      exact ⟨(hm n).le,le_rfl⟩
  have hZw (n : ℕ) (ω : Ω) : m n ≤ (Z n ω).1+(Z n ω).2.1 := by
    by_cases h : m n ≤ S ω
    · simpa only [Z,h,if_true,S] using h
    · simp [Z,h]
  have hExists (n : ℕ) := exists_extended_positive_width (μ := μ) (l := l) (r := r) hq hl hr (hm n)
    (hZm n) (hZ n) (hZw n) hnull hB hBc hB₀ hR hRb hRpos T
  choose U hU using hExists
  let V (t : ℝ≥0) (ω : Ω) := (U (ix ω)).1 t ω
  have hVm (t : ℝ≥0) : Measurable[F t] (V t) := by
    intro E hE
    have he : V t ⁻¹' E = ⋃ n : ℕ, {ω | ix ω = n} ∩ ((U n).1 t) ⁻¹' E := by
      ext ω
      constructor
      · intro hw
        exact mem_iUnion.2 ⟨ix ω,rfl,hw⟩
      · intro hw
        obtain ⟨n,hn,he⟩ := mem_iUnion.1 hw
        change (U (ix ω)).1 t ω ∈ E
        rwa [hn]
    rw [he]
    exact MeasurableSet.iUnion fun n => (((hix.mono (F.mono zero_le) le_rfl) (measurableSet_singleton n))).inter ((U n).2.1 t hE)
  have hVc (ω : Ω) : Continuous (V · ω) := (U (ix ω)).2.2.1 ω
  have hV0 (ω : Ω) : V 0 ω = z ω := by
    change (U (ix ω)).1 0 ω = _
    rw [(U (ix ω)).2.2.2]
    simp only [Z,hwidth ω,if_true]
  refine ⟨⟨V,hVm,hVc,hV0⟩,?_⟩
  filter_upwards [ae_all_iff.2 hU] with ω hw
  exact hw (ix ω)

end IGBlueprint.Lib.N21_1Pair
