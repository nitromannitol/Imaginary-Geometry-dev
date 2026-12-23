import IGBlueprint.Lib.N56_6FinDefs
import IGBlueprint.Lib.N38_6FinDC
import IGBlueprint.Lib.N38_6FinGap
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N54_1FinDefs
import IGBlueprint.S20

/-!
# Node 56.6: the assembly

`lt_M`, `dim_pos`, `dim_anti`: the numbers. `original_eq`: the exact levels. `n56_6_of_steps`: the node from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis le_visits_disk)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {k ρ : ℝ}

theorem lam_pos (hk : flowing k) : 0 < lam k := by
  unfold lam InteractingSLE.sleLambda; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)

theorem lt_M (hk : flowing k) (hr : -2 < ρ) {j : ℕ} : j < Mx k ρ ↔ (j : ℝ) * (ρ + 2) < k / 2 := by
  have h1 := lam_pos hk
  have h2 : 0 < ρ + 2 := by linarith
  unfold Mx sourceMax
  rw [Nat.lt_ceil, lt_div_iff₀ (mul_pos h2 h1), N54_1Fin.half_lam hk, ← mul_assoc]
  exact mul_lt_mul_iff_left₀ h1

theorem one_le_M (hk : flowing k) (hr : -2 < ρ) : 1 ≤ Mx k ρ :=
  (lt_M (j := 0) hk hr).2 (by have := hk.1; push_cast; linarith)

theorem dim_pos (hk : flowing k) (hr : -2 < ρ) {j : ℕ} (hj : j < Mx k ρ) : 0 < circleDimension k ρ j := by
  have h2 := (lt_M hk hr).1 hj
  have h3 : 0 ≤ (j : ℝ) * (ρ + 2) := mul_nonneg j.cast_nonneg (by linarith)
  obtain ⟨h4, h5⟩ := hk
  unfold circleDimension
  rw [sub_pos, div_lt_one h4]
  nlinarith

theorem dim_anti (hk : flowing k) (hr : -2 < ρ) {i j : ℕ} (hij : i < j) : circleDimension k ρ j < circleDimension k ρ i := by
  have h3 : 0 < ρ + 2 := by linarith
  have h5 : 0 ≤ (i : ℝ) * (ρ + 2) := mul_nonneg i.cast_nonneg h3.le
  have h6 : (i : ℝ) * (ρ + 2) < j * (ρ + 2) := mul_lt_mul_of_pos_right (by exact_mod_cast hij) h3
  obtain ⟨h1, h2⟩ := hk
  unfold circleDimension
  rw [sub_lt_sub_iff_left]
  refine div_lt_div_of_pos_right ?_ h1
  nlinarith

theorem vis_mono {W : Angle} {i m : ℕ} (h : i ≤ m) {z : ℂ} (hv : Vis W m z) : Vis W i z := by
  obtain ⟨t, ht, h1⟩ := hv
  exact ⟨fun i => t (Fin.castLE h i), fun i j hij => ht (by exact hij), fun i => h1 _⟩

theorem lv_mono {W : Angle} {i m : ℕ} (h : i ≤ m) : Lv W m ⊆ Lv W i := fun _ hz => ⟨hz.1, hz.2.1, vis_mono h hz.2.2⟩

theorem circle_ne {z : ℂ} (hz : z ∈ circle) : z ≠ 0 := fun h => by
  have := mem_sphere_zero_iff_norm.1 hz
  rw [h, norm_zero] at this
  exact zero_ne_one this

section
variable {r : Radial} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0))
include hA hl

theorem original_eq (j : ℕ) : r.originalLevel j = Lv r.W j \ Lv r.W (j+1) := by
  have key : ∀ z ∈ r.original, (r.path.visits (pt z) = j ↔ (Vis r.W j z ∧ ¬ Vis r.W (j+1) z)) := fun z hz => by
    have h := fun i => le_visits_disk hA hl (circle_ne hz.1) i
    rw [← h, ← h]
    constructor
    · intro e; rw [e]; exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self j⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm (Order.le_of_lt_add_one (not_le.1 (by push_cast at h2; exact h2))) h1
  ext z
  constructor
  · rintro ⟨hz, h⟩
    obtain ⟨h1, h2⟩ := (key z hz).1 h
    exact ⟨⟨hz.1, hz.2, h1⟩, fun h3 => h2 h3.2.2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, h2⟩, (key z ⟨h1, h2⟩).2 ⟨h3, fun h => h4 ⟨h1, h2, h⟩⟩⟩

theorem lv_top (hM1 : 1 ≤ Mx k ρ) (hM : diskMultiplicity r (Mx k ρ)) : Lv r.W (Mx k ρ) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun z hz => by
    have h1 := hM.2 (pt z) ⟨z, hz.1, rfl⟩ fun e => hz.2.1 (OnePoint.coe_injective e)
    have h2 := ((le_visits_disk hA hl (circle_ne hz.1) _).2 hz.2.2).trans h1
    have h3 : Mx k ρ ≤ Mx k ρ - 1 := by exact_mod_cast h2
    omega

/-- The next level is smaller. -/
theorem level_dim (hk : flowing k) (hr : -2 < ρ) (h : Dm k ρ r.W) (hJ : Lv r.W (Mx k ρ) = ∅) {j : ℕ} (h1 : 1 ≤ j) (hj : j < Mx k ρ)
    (hne : (Lv r.W j).Nonempty) : dimH (r.originalLevel j) = ENNReal.ofReal (circleDimension k ρ j) := by
  have hp := dim_pos hk hr hj
  have hd := h j h1 hj univ isOpen_univ (by simpa using hne)
  rw [inter_univ] at hd
  have h2 : dimH (Lv r.W (j+1)) < ENNReal.ofReal (circleDimension k ρ j) := by
    rcases (Lv r.W (j+1)).eq_empty_or_nonempty with h0 | h0
    · rw [h0, dimH_empty]; exact ENNReal.ofReal_pos.2 hp
    · have h3 : j + 1 < Mx k ρ := lt_of_le_of_ne hj fun e => by rw [e, hJ] at h0; exact not_nonempty_empty h0
      have h4 := h (j+1) (by omega) h3 univ isOpen_univ (by simpa using h0)
      rw [inter_univ] at h4
      rw [h4]
      exact (ENNReal.ofReal_lt_ofReal_iff hp).2 (dim_anti hk hr (Nat.lt_succ_self j))
  rw [original_eq hA hl]
  refine le_antisymm (hd ▸ dimH_mono sdiff_subset) ?_
  have h3 : dimH (Lv r.W j) ≤ max (dimH (Lv r.W j \ Lv r.W (j+1))) (dimH (Lv r.W (j+1))) := by
    rw [← dimH_union]; exact dimH_mono fun z hz => by
      by_cases h : z ∈ Lv r.W (j+1)
      exacts [.inr h, .inl ⟨hz, h⟩]
  rw [hd] at h3
  exact (le_max_iff.1 h3).resolve_right (not_le.2 h2)

theorem level_ne (hk : flowing k) (hr : -2 < ρ) (h : Dm k ρ r.W) (hJ : Lv r.W (Mx k ρ) = ∅) {j : ℕ} (h1 : 1 ≤ j) (hj : j < Mx k ρ) :
    (r.originalLevel j).Nonempty ↔ (Lv r.W j).Nonempty := by
  refine ⟨fun h => by rw [original_eq hA hl] at h; exact h.mono sdiff_subset, fun hne => nonempty_iff_ne_empty.2 fun he => ?_⟩
  have h4 := level_dim hA hl hk hr h hJ h1 hj hne
  rw [he, dimH_empty] at h4
  exact (ENNReal.ofReal_pos.2 (dim_pos hk hr hj)).ne h4
end

theorem sided_Icc {v : ℝ} (hv : sidedStart v) : v ∈ Icc (0 : ℝ) (2 * π) := by
  rcases hv with rfl | rfl
  · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
  · exact ⟨le_rfl, by positivity⟩

/-- **The assembly.** -/
theorem n56_6_of_steps (s1 : TraceStep) (s2 : PlaneStep) (s3 : DiskStep) (s4 : CutStep) (s5 : AllStep) (s6 : BackStep) (s7 : InvStep)
    (s8 : FirstStep) (s9 : RichStep) (s10 : DriftStep) (s11 : TurnStep) (s12 : HitStep) (s13 : LawStep) : Shared56_6 := by
  intro k ρ μ hk hr r M
  have hk0 := hk.1
  have hM1 := one_le_M hk hr
  have hpl := s2 s1 k ρ μ hk hr
  have hdisk := s3 k ρ μ (Mx k ρ) hk0 hr (hpl.mono fun a h => h.1)
  have hdm : ∀ w, ∀ x ∈ Icc (0:ℝ) (2 * π), ∀ᵐ r ∂OneRadial k ρ (-μ) w x, Dm k ρ r.W := fun w x hx => by
    filter_upwards [s5 _ (s7 k ρ) k ρ μ hk0 hr (s4 k ρ μ hk hr) w x hx, N23_1Fin.ae_allGen (w := w) (μ := -μ) hk0 hr hx] with r h1 h2
    exact s6 k ρ r.W h2 h1
  refine ⟨hpl, hdisk, fun w v hv => ?_⟩
  have hv' := sided_Icc hv
  intro P
  have : IsProbabilityMeasure P := N20_1G.prob (w := w) (μ := -μ) hr hv'
  have hgood : ∀ᵐ a ∂P, AllGen a.W ∧ Tendsto a.tip atTop (𝓝 0) ∧ Dm k ρ a.W ∧ diskMultiplicity a (Mx k ρ) ∧ Lv a.W (Mx k ρ) = ∅ := by
    filter_upwards [N23_1Fin.ae_allGen (w := w) (μ := -μ) hk0 hr hv', (n20_1 k ρ (-μ) hk0 hr).1 w v hv', hdm w v hv', hdisk w v hv']
      with a a1 a2 a3 a4 using ⟨a1, a2.1, a3, a4, lv_top a1 a2.1 hM1 a4⟩
  have hbd : ∀ᵐ a ∂P, a.circleBound (Mx k ρ - 1) := hgood.mono fun a ha z hz =>
    ha.2.2.2.1.2 (pt z) ⟨z, hz.1, rfl⟩ fun e => hz.2 (OnePoint.coe_injective e)
  have hpos : ∀ j : ℕ, 1 ≤ j → j < Mx k ρ → 0 < P {a | (a.originalLevel j).Nonempty} := fun j h1 h2 => by
    by_contra hn
    have hn0 : P {a | (a.originalLevel j).Nonempty} = 0 := le_antisymm (not_lt.1 hn) bot_le
    set m := Mx k ρ - 1 with hm
    have e1 : ∀ᵐ r ∂OneRadial k ρ (-μ) w v, Lv r.W m = ∅ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn0, hgood] with a a1 a2
      have : Lv a.W j = ∅ := not_nonempty_iff_eq_empty.1 fun h => a1 ((level_ne a2.1 a2.2.1 hk hr a2.2.2.1 a2.2.2.2.2 h1 h2).2 h)
      exact subset_empty_iff.1 (this ▸ lv_mono (by omega))
    obtain ⟨e2, e3⟩ := s11 k ρ (-μ) w v m hk0 hr hv' e1
    have hv2 : 2 * π - v ∈ Icc (0:ℝ) (2 * π) := ⟨by linarith [hv'.2], by linarith [hv'.1]⟩
    have e4 : ∀ w', ∀ᵐ r ∂OneRadial k ρ (-μ) w' (2 * π - v), Lv r.W m = ∅ := fun w' => s10 k ρ (- -μ) (-μ) w' _ m hk0 hr hv2 (e3 w')
    have e5 : ∀ v', sidedStart v' → ∀ w, ∀ᵐ r ∂OneRadial k ρ (-μ) w v', Lv r.W m = ∅ := fun v' hs' w' => by
      by_cases hvv : v' = v
      · rw [hvv]; exact e2 w'
      · have : v' = 2 * π - v := by
          rcases hv with rfl | rfl <;> rcases hs' with rfl | rfl
          · exact absurd rfl hvv
          · unfold fullTurn; ring
          · unfold fullTurn; ring
          · exact absurd rfl hvv
        rw [this]; exact e4 w'
    have e6 := s13 k ρ μ m hk0 hr (by omega) fun w x hx => s12 k ρ (-μ) m hk hr (by omega) (by omega) e5 w x hx (hdm w x hx)
    have := (N38_6Fin.wp_law' (q := k) (ρ := ρ) μ hk0 hr).1
    obtain ⟨e, h3, s, h4⟩ := (e6.and (s9 k ρ μ hk hr (by omega))).exists
    exact not_nonempty_empty (h3 s ▸ h4)
  refine ⟨⟨hbd, ?_⟩, hpos, ?_⟩
  · by_cases h0 : Mx k ρ - 1 = 0
    · have : P {a | a.circlePeak (Mx k ρ - 1)} = 1 := by
        rw [← measure_univ (μ := P)]
        exact measure_congr (eventuallyEqSet_univ.2 (hbd.mono fun a h => ⟨h, .inl h0⟩))
      show 0 < P {a | a.circlePeak (Mx k ρ - 1)}
      rw [this]; exact one_pos
    · refine (hpos (Mx k ρ - 1) (by omega) (by omega)).trans_le (measure_mono_ae ?_)
      filter_upwards [hbd] with a h1 h2 using ⟨h1, .inr h2⟩
  · have hf : ∀ᵐ a ∂P, 1 < Mx k ρ → (Lv a.W 1).Nonempty := by
      by_cases h1 : 1 < Mx k ρ
      · have := (lt_M hk hr).1 h1
        push_cast at this
        exact (s8 k ρ (-μ) w v hk hr (by unfold avoid; linarith) hv).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => absurd h h1
    filter_upwards [hgood, hf] with a ⟨a1, a2, a3, _, a5⟩ a6
    refine ⟨fun h => (level_ne a1 a2 hk hr a3 a5 le_rfl h).2 (a6 h), fun j h1 h2 hne => ?_⟩
    exact level_dim a1 a2 hk hr a3 a5 h1 h2 ((level_ne a1 a2 hk hr a3 a5 h1 h2).1 hne)

end IGBlueprint.Lib.N56_6Fin
