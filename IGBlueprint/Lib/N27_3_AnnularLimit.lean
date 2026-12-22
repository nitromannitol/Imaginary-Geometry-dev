import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_3_AnnularChoice

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem annular_limit {X : Type} [MeasurableSpace X] {U : X → Set ℂ}
    (ho : ∀ x, IsOpen (U x))
    (hu : ∀ K : Set ℂ, IsCompact K → MeasurableSet {x | K ⊆ U x})
    {p : X → ℂ} (hp : Measurable p) (b : ℂ) (z : ℕ → ℂ) :
    ∃ i : X → ℕ → ℕ, Measurable i ∧ ∀ x,
      let C := connectedComponentIn (U x) b
      b ∈ U x → p x ∉ U x → p x ∈ closure C →
      C ⊆ closure (range fun j : ℕ => z (j+1)) →
      Function.Injective (z ∘ i x) ∧ (∀ n, i x n ≠ 0) ∧
      (∀ n, z (i x n) ∈ C) ∧ Tendsto (z ∘ i x) atTop (𝓝 (p x)) := by
  obtain ⟨i, hi, h⟩ := annular_choice ho hu hp b z
  refine ⟨i, hi, fun x => ?_⟩
  intro C hb hpU hcl hdense
  set d : ℝ := dist b (p x) with hd
  have hd0 : 0 < d := dist_pos.2 fun e => hpU (e ▸ hb)
  set R : ℕ → ℝ := fun m => d / ((m : ℝ)+1) with hR
  have hRpos : ∀ n, 0 < R n := fun n => div_pos hd0 (by positivity)
  have hRanti : StrictAnti R := by
    intro m n hmn
    have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
    exact div_lt_div_of_pos_left hd0 (by positivity) (by linarith)
  have hRle : ∀ n, R n ≤ d := by
    intro n
    have h1 : (1 : ℝ) ≤ (n : ℝ)+1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact div_le_self hd0.le h1
  have hex : ∀ n, ∃ j, z (j+1) ∈ C ∧ dist (z (j+1)) (p x) ∈ Ioo (R (n+1)) (R n) := by
    intro n
    set y : ℝ := (R (n+1) + R n) / 2 with hy
    have hlt : R (n+1) < R n := hRanti (Nat.lt_succ_self n)
    have hy1 : R (n+1) < y := by rw [hy]; linarith
    have hy2 : y < R n := by rw [hy]; linarith
    have hy0 : 0 < y := (hRpos _).trans hy1
    obtain ⟨c, hcC, hc⟩ := Metric.mem_closure_iff.1 hcl y hy0
    have hbC : b ∈ C := mem_connectedComponentIn hb
    have hcont : ContinuousOn (fun w => dist w (p x)) C :=
      (continuous_id.dist continuous_const).continuousOn
    have hmem : y ∈ Icc (dist c (p x)) (dist b (p x)) := by
      refine ⟨?_, ?_⟩
      · rw [dist_comm]; exact hc.le
      · exact hy2.le.trans (hRle n)
    obtain ⟨w, hwC, hwy⟩ :=
      isPreconnected_connectedComponentIn.intermediate_value hcC hbC hcont hmem
    have hwy' : dist w (p x) = y := hwy
    have hopen : IsOpen (C ∩ (fun v => dist v (p x)) ⁻¹' Ioo (R (n+1)) (R n)) :=
      (ho x).connectedComponentIn.inter
        (isOpen_Ioo.preimage (continuous_id.dist continuous_const))
    have hwin : w ∈ C ∩ (fun v => dist v (p x)) ⁻¹' Ioo (R (n+1)) (R n) :=
      ⟨hwC, show dist w (p x) ∈ Ioo (R (n+1)) (R n) by rw [hwy']; exact ⟨hy1, hy2⟩⟩
    obtain ⟨v, hv, ⟨j, rfl⟩⟩ := mem_closure_iff.1 (hdense hwC) _ hopen hwin
    exact ⟨j, hv.1, hv.2⟩
  have hspec : ∀ n, i x n ≠ 0 ∧ z (i x n) ∈ C ∧ dist (z (i x n)) (p x) ∈ Ioo (R (n+1)) (R n) :=
    fun n => h x n (hex n)
  have hsep : ∀ m n, m < n → dist (z (i x n)) (p x) < dist (z (i x m)) (p x) := by
    intro m n hmn
    have h1 : R n ≤ R (m+1) := hRanti.antitone hmn
    exact ((hspec n).2.2.2.trans_le h1).trans (hspec m).2.2.1
  refine ⟨?_, fun n => (hspec n).1, fun n => (hspec n).2.1, ?_⟩
  · intro m n hmn
    have hmn' : z (i x m) = z (i x n) := hmn
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact absurd (hsep m n hlt) (by rw [hmn']; exact lt_irrefl _)
    · rfl
    · exact absurd (hsep n m hlt) (by rw [hmn']; exact lt_irrefl _)
  · rw [tendsto_iff_dist_tendsto_zero]
    have hR0 : Tendsto R atTop (𝓝 0) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d
      rw [mul_zero] at h0
      refine h0.congr fun n => ?_
      rw [hR]
      exact mul_one_div d _
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (hspec n).2.2.2.le) hR0

end IGBlueprint.Lib.N27_3

