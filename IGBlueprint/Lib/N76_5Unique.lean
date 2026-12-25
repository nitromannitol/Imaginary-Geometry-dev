import IGBlueprint.Lib.N76_5Steps

/-! At most one bead qualifies in the event of `smallBead`; used in steps (5) and (6) of Lemma 76.5. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

/-- Of two qualifying beads the earlier one cannot exist: its right length alone overshoots the
window of the later one. No finiteness of the bead lengths is assumed. -/
theorem not_beadAt_lt {γ r ℓ : ℝ} {D : BeadSequence} (hℓ : 0 ≤ ℓ) {n m : ℕ}
    (hn : beadAt γ r D ℓ n) (hm : beadAt γ r D ℓ m) (h : (D n).1 < (D m).1) : False := by
  obtain ⟨hTn, -, hzn, -, hkn⟩ := hn
  obtain ⟨-, -, hzm, -, -⟩ := hm
  have hδ : 0 < Real.exp (-γ*r/2) := Real.exp_pos _
  have h1 := (div_pos_iff_of_pos_right hδ).1 hzn.1
  have h2 := (div_lt_iff₀ hδ).1 hzm.2
  have h3 := (lt_div_iff₀ hδ).1 hkn.1
  simp only [beadTotals] at h1 h2
  have htop : sideMass γ D .right (Ioo 0 (D m).1) ≠ ⊤ := by
    intro htop
    have h4 := (div_pos_iff_of_pos_right hδ).1 hzm.1
    simp only [beadTotals] at h4
    rw [htop, ENNReal.toReal_top] at h4
    linarith
  have hle : sideMass γ D .right (Ioo 0 (D n).1) + (D n).2.length γ .right univ ≤
      sideMass γ D .right (Ioo 0 (D m).1) := by
    unfold sideMass
    rw [← tsum_ite_eq n (fun _ => (D n).2.length γ .right univ), ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hi : i = n
    · subst hi
      have h0 : (0 : ℝ) < (D i).1 := lt_of_lt_of_le one_pos hTn.1
      simp [h, h0]
    · simp only [hi, if_false, add_zero]
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd ⟨ha.1, ha.2.trans h⟩ hb
      · exact zero_le
      · exact le_rfl
  have hfin := ne_top_of_le_ne_top htop hle
  have h5 := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hfin).1 (ENNReal.add_ne_top.1 hfin).2] at h5
  linarith

theorem beadAt_unique {γ r ℓ : ℝ} {D : BeadSequence} (hℓ : 0 ≤ ℓ)
    (hinj : Function.Injective fun n => (D n).1) {n m : ℕ}
    (hn : beadAt γ r D ℓ n) (hm : beadAt γ r D ℓ m) : n = m := by
  rcases lt_trichotomy (D n).1 (D m).1 with h | h | h
  · exact (not_beadAt_lt hℓ hn hm h).elim
  · exact hinj h
  · exact (not_beadAt_lt hℓ hm hn h).elim

theorem beadTime_eq {γ r ℓ : ℝ} {D : BeadSequence} (hℓ : 0 ≤ ℓ)
    (hinj : Function.Injective fun n => (D n).1) {n : ℕ} (hn : beadAt γ r D ℓ n) :
    beadTime γ r D ℓ = (D n).1 := by
  have h := Classical.epsilon_spec (p := beadAt γ r D ℓ) ⟨n, hn⟩
  unfold beadTime
  rw [beadAt_unique hℓ hinj h hn]

/-- Almost every marked sample has distinct bead times and a nonnegative mark. -/
theorem ae_marked_good {γ W : ℝ} {P : Measure (C(ℝ, ℝ) × PlaneField)}
    {D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence} {q : ℝ → ℝ × ℝ → ℝ}
    {K : (ℝ × ℝ) → Measure Curve} (S : Setup γ W P D q K) :
    ∀ᵐ x ∂marked γ W P, (Function.Injective fun n => (D x.1 n).1) ∧ 0 ≤ x.2 := by
  have hinj : ∀ᵐ y ∂(zipperOrientedLaw γ W).prod P, Function.Injective fun n => (D y n).1 := by
    obtain ⟨_, _, _, h, _⟩ := S.hLaw
    exact (ae_of_ae_map S.hD h).mono fun _ h => h.1
  have hmark : ∀ᵐ ℓ ∂normalize (volume.restrict (Icc (1 : ℝ) 2)), 0 ≤ ℓ :=
    Measure.smul_absolutelyContinuous.ae_le
      ((ae_restrict_mem measurableSet_Icc).mono fun ℓ hℓ => zero_le_one.trans hℓ.1)
  have : SFinite (normalize (volume.restrict (Icc (1 : ℝ) 2))) := by unfold normalize; infer_instance
  exact (Measure.quasiMeasurePreserving_fst.ae hinj).and (Measure.quasiMeasurePreserving_snd.ae hmark)

end IGBlueprint.N765
