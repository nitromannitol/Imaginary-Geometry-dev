import IGBlueprint.Lib.N76_1FinRefl
import MoT.Sk06Def

/-!
# P1, part A: values of progressive processes at stopping times; events before a grid time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1

open Anc6 Sk06

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} {σ : Ω → WithTop ℝ≥0}

/-! ## The filtration of the legal observations -/

theorem le_plus (P : Measure Ω) (𝒢 : Filtration ℝ≥0 mΩ) : 𝒢 ≤ plus P 𝒢 := fun t =>
  le_trans (le_sup_left : 𝒢 t ≤ withNull P 𝒢 t) ((withNull P 𝒢).le_rightCont t)

/-- An event of `𝒢⁺_r` is an event of the completed filtration at every later time. -/
theorem plus_le {r t : ℝ≥0} (h : r < t) : plus P 𝒢 r ≤ withNull P 𝒢 t := by
  unfold plus
  rw [Filtration.rightCont_eq]
  exact iInf₂_le t h

/-- Up to null sets the completed σ-algebra has the same events. -/
theorem exists_ae_eq {t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[withNull P 𝒢 t] A) :
    ∃ A', MeasurableSet[𝒢 t] A' ∧ A =ᵐ[P] A' := by
  have h : withNull P 𝒢 t ≤ eventuallyMeasurableSpace (𝒢 t) (ae P) := by
    refine sup_le (fun s hs => ⟨s, hs, EventuallyEq.rfl⟩) (MeasurableSpace.generateFrom_le fun N hN => ?_)
    exact ⟨∅, @MeasurableSet.empty _ (𝒢 t), ae_eq_empty.2 hN.2⟩
  exact h A hA

theorem Prog.mono {β : Type} [MeasurableSpace β] {ℱ 𝒦 : Filtration ℝ≥0 mΩ} (h : ℱ ≤ 𝒦) {u : ℝ≥0 → Ω → β}
    (hu : Prog ℱ u) : Prog 𝒦 u := fun T =>
  (hu T).mono (sup_le_sup_left (MeasurableSpace.comap_mono (h T)) _) le_rfl

/-! ## The value at a stopping time -/

theorem measurable_tm {ℱ : Filtration ℝ≥0 mΩ} (hσ : IsStoppingTime ℱ σ) : Measurable[hσ.measurableSpace] (tm σ) :=
  (WithTop.measurable_untopD 0).comp hσ.measurable

/-- `min σ T` as a number is known at `T`. -/
theorem measurable_minT {ℱ : Filtration ℝ≥0 mΩ} (hσ : IsStoppingTime ℱ σ) (T : ℝ≥0) :
    Measurable[ℱ T] fun ω => (min (σ ω) T).untopD 0 :=
  (WithTop.measurable_untopD 0).comp ((hσ.min_const T).measurable_of_le fun _ => min_le_right _ _)

/-- **A progressive process at a stopping time** is known at that time; `none` where the time is infinite. -/
theorem measurable_stop {β : Type} [MeasurableSpace β] {ℱ : Filtration ℝ≥0 mΩ} (hσ : IsStoppingTime ℱ σ)
    {u : ℝ≥0 → Ω → β} (hu : Prog ℱ u) (b : β) :
    Measurable[hσ.measurableSpace] fun ω => if σ ω ≠ ⊤ then u (tm σ ω) ω else b := by
  intro B hB
  have key : ∀ T : ℝ≥0, MeasurableSet[ℱ T]
      ((fun ω => if σ ω ≠ ⊤ then u (tm σ ω) ω else b) ⁻¹' B ∩ {ω | σ ω ≤ T}) := by
    intro T
    have hle : ∀ ω, (min (σ ω) (T : WithTop ℝ≥0)).untopD 0 ≤ T := fun ω => by
      cases h : σ ω with
      | top => rw [min_eq_right le_top]; exact le_rfl
      | coe x => rw [← WithTop.coe_min]; exact min_le_right _ _
    have hm : @Measurable Ω β (ℱ T) _ fun ω => u ((min (σ ω) T).untopD 0) ω := by
      have h1 : @Measurable Ω (Iic T × Ω) (ℱ T) (@Prod.instMeasurableSpace _ _ inferInstance (ℱ T))
          fun ω => (⟨(min (σ ω) T).untopD 0, hle ω⟩, ω) :=
        @Measurable.prodMk _ (ℱ T) _ _ _ (ℱ T) _ _ ((measurable_minT hσ T).subtype_mk) (@measurable_id _ (ℱ T))
      exact (hu T).comp h1
    have h2 : (fun ω => if σ ω ≠ ⊤ then u (tm σ ω) ω else b) ⁻¹' B ∩ {ω | σ ω ≤ T} =
        (fun ω => u ((min (σ ω) T).untopD 0) ω) ⁻¹' B ∩ {ω | σ ω ≤ T} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_congr_left_iff]
      intro h
      have h3 : σ ω ≠ ⊤ := fun h' => by rw [h'] at h; exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
      rw [ite_eq_left h3, min_eq_left h]; rfl
    rw [h2]
    exact MeasurableSet.inter (hm hB) (hσ T)
  refine ⟨?_, key⟩
  have h4 : (fun ω => if σ ω ≠ ⊤ then u (tm σ ω) ω else b) ⁻¹' B =
      (⋃ n : ℕ, (fun ω => if σ ω ≠ ⊤ then u (tm σ ω) ω else b) ⁻¹' B ∩ {ω | σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) ∪
        ({ω | σ ω = ⊤} ∩ {_ω | b ∈ B}) := by
    ext ω
    simp only [mem_union, mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    cases h : σ ω with
    | top => simp
    | coe x =>
      obtain ⟨n, hn⟩ := exists_nat_ge x
      simp only [WithTop.coe_ne_top, false_and, or_false]
      exact ⟨fun h => ⟨n, h, WithTop.coe_le_coe.2 hn⟩, fun ⟨_, h, _⟩ => h⟩
  rw [h4]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => ?_) (hσ.measurableSet_eq_top'.inter (MeasurableSet.const _))
  exact (le_iSup (fun t => (ℱ t : MeasurableSpace Ω)) (n : ℝ≥0)) _ (key n)

/-! ## Grid times strictly after the stopping time -/

/-- The number of the cell of mesh `2^{-n}`, and the grid point `(k + 2) / 2^n`, which is strictly later than the cell `k`. -/
def cell (n : ℕ) (t : ℝ≥0) : ℕ := ⌊t * 2 ^ n⌋₊
def grid (n k : ℕ) : ℝ≥0 := ((k : ℝ≥0) + 2) / 2 ^ n

/-- The grid time used for `t`. -/
def up (n : ℕ) (t : ℝ≥0) : ℝ≥0 := grid n (cell n t)

theorem le_up' (n : ℕ) (t : ℝ≥0) : t ≤ ((cell n t : ℝ≥0) + 1) / 2 ^ n := by
  rw [le_div_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le

theorem lt_up (n : ℕ) (t : ℝ≥0) : t < up n t := by
  refine (le_up' n t).trans_lt ?_
  unfold up grid
  gcongr
  exact one_lt_two

theorem up_le (n : ℕ) (t : ℝ≥0) : up n t ≤ t + 2 / 2 ^ n := by
  unfold up grid
  rw [add_div]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

theorem tendsto_up (t : ℝ≥0) : Tendsto (fun n => up n t) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => t + 2 / 2 ^ n) atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ≥0) * (1 / 2) ^ n) atTop (𝓝 (2 * 0)) :=
      Tendsto.const_mul _ (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [div_lt_one (by norm_num)]; exact one_lt_two))
    have h2 := h1.const_add t
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (lt_up n t).le) fun n => up_le n t

/-- For an event known at `σ`, on which `σ` is finite, the part in the cell `k` is known at the grid time in the completed filtration
before right augmentation ("by the strict inequality in the approximation"). -/
theorem measurableSet_cell (hσ : IsStoppingTime (plus P 𝒢) σ) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hfin : ∀ ω ∈ A, σ ω ≠ ⊤) (n k : ℕ) :
    MeasurableSet[withNull P 𝒢 (grid n k)] (A ∩ {ω | cell n (tm σ ω) = k}) := by
  have hr : ((k : ℝ≥0) + 1) / 2 ^ n < grid n k := by unfold grid; gcongr; exact one_lt_two
  have hc : Measurable (cell n) := Nat.measurable_floor.comp (measurable_id.mul_const _)
  have h1 : MeasurableSet[hσ.measurableSpace] (A ∩ {ω | cell n (tm σ ω) = k}) :=
    MeasurableSet.inter hA ((hc.comp (measurable_tm hσ)) (measurableSet_singleton k))
  have h2 := plus_le hr _ (h1.2 (((k : ℝ≥0) + 1) / 2 ^ n))
  rwa [inter_eq_left.2] at h2
  rintro ω ⟨hω, hk⟩
  have h3 := le_up' n (tm σ ω)
  rw [show cell n (tm σ ω) = k from hk] at h3
  have h4 : σ ω = (tm σ ω : WithTop ℝ≥0) := by
    unfold tm
    cases h : σ ω with
    | top => exact absurd h (hfin ω hω)
    | coe x => rfl
  show σ ω ≤ _
  rw [h4]; exact WithTop.coe_le_coe.2 h3

end MoT.S06P1
