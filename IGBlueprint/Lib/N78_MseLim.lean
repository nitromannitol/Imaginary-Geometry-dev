import IGBlueprint.Lib.N78_MseEvt

/-!
# Node 78.1, the Markov step: a harmonic function along the levels

`path_zero`: a harmonic function `u` on `U₁ ∩ U₂` which depends on a parameter, whose values at the exits through the levels of `U₁` and of `U₂` have
bounded second moments and weak limit `0`. Then `u = 0` at the start, by `mart_zero` with the exits along the even and along the odd numbers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_not_mem exitPoint_mem_closure)

/-- The levels of the first set. -/
def ev₁ (m n : ℕ) : ℕ := m * (2 * ((n + 1) / 2))

/-- The levels of the second set. -/
def ev₂ (m n : ℕ) : ℕ := m * (2 * (n / 2) + 1)

theorem ev_le (m n : ℕ) : ev₂ m n ≤ ev₁ m n + m ∧ ev₁ m n ≤ ev₂ m n + m := by
  constructor
  · exact (Nat.mul_le_mul_left m (by omega : 2 * (n / 2) + 1 ≤ 2 * ((n + 1) / 2) + 1)).trans (by rw [ev₁, Nat.mul_add, Nat.mul_one])
  · exact (Nat.mul_le_mul_left m (by omega : 2 * ((n + 1) / 2) ≤ (2 * (n / 2) + 1) + 1)).trans (by rw [ev₂, Nat.mul_add m _ 1, Nat.mul_one])

theorem ev_mono (m : ℕ) : Monotone (ev₁ m) ∧ Monotone (ev₂ m) :=
  ⟨fun a b h => Nat.mul_le_mul_left m (by omega), fun a b h => Nat.mul_le_mul_left m (by omega)⟩

theorem ev_lim {m : ℕ} (hm : 0 < m) : Tendsto (ev₁ m) atTop atTop ∧ Tendsto (ev₂ m) atTop atTop :=
  ⟨tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * ((n + 1) / 2)).trans (Nat.le_mul_of_pos_left _ hm)) tendsto_id,
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * (n / 2) + 1).trans (Nat.le_mul_of_pos_left _ hm)) tendsto_id⟩

theorem ev_even (m k : ℕ) : ev₂ m (2 * k) = ev₁ m (2 * k) + m := by
  rw [ev₁, ev₂, show 2 * (2 * k / 2) + 1 = 2 * ((2 * k + 1) / 2) + 1 by omega, Nat.mul_add, Nat.mul_one]

theorem ev_odd (m k : ℕ) : ev₁ m (2 * k + 1) = ev₂ m (2 * k + 1) + m := by
  rw [ev₁, ev₂, show 2 * ((2 * k + 1 + 1) / 2) = (2 * ((2 * k + 1) / 2) + 1) + 1 by omega, Nat.mul_add m _ 1, Nat.mul_one]

theorem meas_ev {Ξ : Type} [MeasurableSpace Ξ] {A : ℕ → Set Ξ} (h : ∀ n, MeasurableSet (A n)) : MeasurableSet {x | ∀ᶠ n in atTop, x ∈ A n} := by
  have e : {x | ∀ᶠ n in atTop, x ∈ A n} = ⋃ N, ⋂ n, ⋂ _ : N ≤ n, A n := by
    ext x
    simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [e]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => h n

variable {Ω Θ : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace Θ] {W : Measure Ω}

/-- The start is in both levels. -/
def evs (Ω : Type) (x₀ : ℂ) (U₁ U₂ : Θ → Set ℂ) (m n : ℕ) : Set (Θ × Ω) := {x | x₀ ∈ lev (U₁ x.1) (ev₁ m n) ∩ lev (U₂ x.1) (ev₂ m n)}

/-- The values of the function at the exits. -/
def dval (Z : ℝ≥0 → Ω → ℂ) (x₀ : ℂ) (U₁ U₂ : Θ → Set ℂ) (u : Θ × ℂ → ℝ) (m n : ℕ) : Θ × Ω → ℝ :=
  (evs Ω x₀ U₁ U₂ m n).indicator fun x => u (x.1, plc₂ Z U₁ U₂ (ev₁ m) (ev₂ m) n x)

omit [MeasurableSpace Θ] in
/-- **The values are orthogonal**, for a fixed parameter. -/
theorem dval_orth (hO : OrthStep) {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W) {x₀ : ℂ} (hx : ∀ ω, Z 0 ω = x₀)
    {U₁ U₂ : Θ → Set ℂ} {u : Θ × ℂ → ℝ} {θ : Θ} (o₁ : IsOpen (U₁ θ)) (s₁ : U₁ θ ⊆ H) (o₂ : IsOpen (U₂ θ)) (s₂ : U₂ θ ⊆ H)
    (hu : Harmonic (U₁ θ ∩ U₂ θ) fun z => u (θ, z)) (m : ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∫ ω, dval Z x₀ U₁ U₂ u m i (θ, ω) * dval Z x₀ U₁ U₂ u m j (θ, ω) ∂W = ∫ ω, dval Z x₀ U₁ U₂ u m i (θ, ω) ^ 2 ∂W := by
  have hmon : lev (U₁ θ) (ev₁ m i) ∩ lev (U₂ θ) (ev₂ m i) ⊆ lev (U₁ θ) (ev₁ m j) ∩ lev (U₂ θ) (ev₂ m j) :=
    inter_subset_inter (lev_mono _ ((ev_mono m).1 hij)) (lev_mono _ ((ev_mono m).2 hij))
  by_cases h : x₀ ∈ lev (U₁ θ) (ev₁ m i) ∩ lev (U₂ θ) (ev₂ m i)
  · have e : ∀ {n}, x₀ ∈ lev (U₁ θ) (ev₁ m n) ∩ lev (U₂ θ) (ev₂ m n) → ∀ ω, dval Z x₀ U₁ U₂ u m n (θ, ω) =
        u (θ, exitPoint (lev (U₁ θ) (ev₁ m n) ∩ lev (U₂ θ) (ev₂ m n)) (Z · ω)) := fun {n} hn ω =>
      indicator_of_mem (s := evs Ω x₀ U₁ U₂ m n) (a := (θ, ω)) hn _
    simp only [e h, e (hmon h)]
    exact hO W 𝓕 Z hZ x₀ hx _ _ _ (fun z => u (θ, z)) ((lev_open _ _).inter (lev_open _ _)) ((lev_open _ _).inter (lev_open _ _)) (o₁.inter o₂) h hmon
      ((lev_bounded o₁ s₁ _).subset inter_subset_left)
      (subset_inter ((closure_mono inter_subset_left).trans (closure_lev o₁ s₁ _)) ((closure_mono inter_subset_right).trans (closure_lev o₂ s₂ _))) hu
  · have e : ∀ ω, dval Z x₀ U₁ U₂ u m i (θ, ω) = 0 := fun ω => indicator_of_notMem (s := evs Ω x₀ U₁ U₂ m i) (a := (θ, ω)) h _
    simp [e]

/-- **The side of the exits** at almost every path. -/
theorem side_ae {c : ℝ} {m : ℕ} (hm : 0 < m) (hmc : (1 / 2 : ℝ) ^ m < c) {U₁ U₂ : Set ℂ} (o₁ : IsOpen U₁) (s₁ : U₁ ⊆ H) (o₂ : IsOpen U₂) (s₂ : U₂ ⊆ H)
    {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian 𝓕 Z W) {x₀ : ℂ} (hx : ∀ ω, Z 0 ω = x₀) (hxA : x₀ ∈ U₁ ∩ U₂)
    (a₁ : ∀ᵐ ω ∂W, exitPoint (U₁ ∩ U₂) (Z · ω) ∉ U₁ → ∃ t : ℝ≥0, (t : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) ∧
      ∀ s : ℝ≥0, t ≤ s → (s : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) → c * room U₁ (Z s ω) ≤ room U₂ (Z s ω))
    (a₂ : ∀ᵐ ω ∂W, exitPoint (U₁ ∩ U₂) (Z · ω) ∉ U₂ → ∃ t : ℝ≥0, (t : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) ∧
      ∀ s : ℝ≥0, t ≤ s → (s : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) → c * room U₂ (Z s ω) ≤ room U₁ (Z s ω)) :
    ∀ᵐ ω ∂W, (∀ᶠ k in atTop, x₀ ∈ lev U₁ (ev₁ m (2 * k)) ∩ lev U₂ (ev₂ m (2 * k)) ∧
        exitPoint (lev U₁ (ev₁ m (2 * k)) ∩ lev U₂ (ev₂ m (2 * k))) (Z · ω) ∉ lev U₁ (ev₁ m (2 * k))) ∨
      ∀ᶠ k in atTop, x₀ ∈ lev U₁ (ev₁ m (2 * k + 1)) ∩ lev U₂ (ev₂ m (2 * k + 1)) ∧
        exitPoint (lev U₁ (ev₁ m (2 * k + 1)) ∩ lev U₂ (ev₂ m (2 * k + 1))) (Z · ω) ∉ lev U₂ (ev₂ m (2 * k + 1)) := by
  filter_upwards [a₁, a₂, hZ.ae_exitTime_H_lt_top hx (s₁ hxA.1)] with ω b₁ b₂ hf
  have hfA : exitTime (U₁ ∩ U₂) (Z · ω) ≠ ⊤ := fin_of hf.ne (inter_subset_left.trans s₁)
  have hγ := hZ.continuous ω
  have h0 : Z 0 ω ∈ U₁ ∩ U₂ := by rw [hx]; exact hxA
  have t1 : Tendsto (fun k : ℕ => 2 * k) atTop atTop := tendsto_atTop_mono (fun k => (by omega : k ≤ 2 * k)) tendsto_id
  have t2 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := tendsto_atTop_mono (fun k => (by omega : k ≤ 2 * k + 1)) tendsto_id
  by_cases hE : exitPoint (U₁ ∩ U₂) (Z · ω) ∈ U₁
  · right
    have hE2 : exitPoint (U₁ ∩ U₂) (Z · ω) ∉ U₂ := fun h => exitPoint_not_mem (o₁.inter o₂) hγ hfA ⟨hE, h⟩
    obtain ⟨t, ht, hs⟩ := b₂ hE2
    have key := evt_type o₂ s₂ o₁ s₁ hγ h0.symm (by rw [inter_comm]; exact hfA) hmc (by rw [inter_comm]; exact ht)
      (by rw [inter_comm]; exact hs) ((ev_lim hm).2.comp t2) (b := fun k => ev₁ m (2 * k + 1)) (fun k => ev_odd m k)
    rw [hx] at key
    refine key.mono fun k hk => ?_
    rw [inter_comm (lev U₁ _)]
    exact hk
  · left
    obtain ⟨t, ht, hs⟩ := b₁ hE
    have key := evt_type o₁ s₁ o₂ s₂ hγ h0 hfA hmc ht hs ((ev_lim hm).1.comp t1) (b := fun k => ev₂ m (2 * k)) (fun k => ev_even m k)
    rw [hx] at key
    exact key

end IGBlueprint.Lib.N78_Mse
