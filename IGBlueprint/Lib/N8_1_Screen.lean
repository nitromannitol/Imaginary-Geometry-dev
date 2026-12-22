import IGBlueprint.Lib.N8_1_Types

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! A swallowed real point is never visited again (8.1, card 04). -/

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint InteractingSLE IGBlueprint.Lib

/-- Finite-horizon version of `GW4Leaf.trace_ne_of_real_swallowed`: if `γ` is a generating trace up
to horizon `ζ`, visits `a` at time `T < t < ζ`, and `b` lies strictly between `0` and `a` without
being visited on `[0, T]`, then `γ t ≠ b`! -/
theorem trace_ne_of_real_swallowed_lt {W : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hW : Continuous W) (hW0 : W 0 = 0) (hγ : IsGeneratingTrace W ζ γ)
    {T t : ℝ≥0} (htζ : (t : ℝ≥0∞) < ζ) {a b : ℝ} (ha : γ T = a)
    (hab : (a < b ∧ b < 0) ∨ (0 < b ∧ b < a)) (hoff : ∀ s : ℝ≥0, s ≤ T → γ s ≠ b) :
    γ t ≠ b := by
  intro ht
  have hTt : T < t := by
    by_contra h
    exact hoff t (not_lt.1 h) ht
  obtain ⟨L, htL, hLζ⟩ := exists_between htζ
  have hLtop : L ≠ ⊤ := ne_top_of_lt hLζ
  let L0 : ℝ≥0 := L.toNNReal
  have hL0_eq : (L0 : ℝ≥0∞) = L := ENNReal.coe_toNNReal hLtop
  have htL0 : t < L0 := ENNReal.coe_lt_coe.1 (hL0_eq.symm ▸ htL)
  have hTL0 : (T : ℝ) < L0 := NNReal.coe_lt_coe.2 (hTt.trans htL0)
  have hL0ζ : (L0 : ℝ≥0∞) ≤ ζ := (hL0_eq.symm ▸ hLζ).le
  set U : ℝ → ℝ := fun s => W s.toNNReal
  have hU : Continuous U := hW.comp continuous_real_toNNReal
  have hU0 : U 0 = 0 := by simp [U, hW0]
  have ha0 : a ≠ 0 := by rcases hab with h | h <;> [exact (h.1.trans h.2).ne; exact (h.1.trans h.2).ne']
  have hb0 : b ≠ 0 := by rcases hab with h | h <;> [exact h.2.ne; exact h.1.ne']
  have hγ0 : γ 0 = 0 := by simpa using hγ.1
  have hT0 : (0 : ℝ) < T := NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h => ha0 (by rw [h, hγ0] at ha; exact_mod_cast ha.symm))
  have hL : InteractingSLE.IsLoewnerTraceLT U (L0 : ℝ) (fun s : ℝ => γ s.toNNReal) :=
    InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hγ hL0ζ fun _ _ _ => rfl
  have hacl : (a : ℂ) ∈ closure (QuantumZipper.fwdHull U T) := by
    have h := InteractingSLE.Supp7.G12.trace_mem_closure_fwdHull hU hU0 hL hT0 hTL0
    simpa [Real.toNNReal_coe, ha] using h
  have hadead : ¬ ∃ v, QuantumZipper.IsForwardSol U (a : ℂ) T v := fun ⟨v, hv⟩ =>
    InteractingSLE.ZhanGT4.A2TipSep.not_mem_closure_fwdHull_of_isForwardSol hU T.coe_nonneg hv hacl
  have hbdead : ¬ ∃ v, QuantumZipper.IsForwardSol U (b : ℂ) T v := fun hb => hadead <| by
    rcases hab with h | h
    · exact InteractingSLE.Theorem14.GW4Leaf.exists_isForwardSol_of_lt_of_isForwardSol_neg hU hU0 h.2 h.1 T.coe_nonneg hb
    · exact InteractingSLE.Theorem14.GW4Leaf.exists_isForwardSol_of_lt_of_isForwardSol hU hU0 h.1 h.2 T.coe_nonneg hb
  have hbη : (b : ℂ) ∉ (fun s : ℝ => γ s.toNNReal) '' Icc 0 (T : ℝ) := by
    rintro ⟨s, hs, hse⟩
    exact hoff s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) hse
  have hcl : (b : ℂ) ∉ closure (QuantumZipper.H \ QuantumZipper.fwdHull U T) := fun hcl =>
    hbdead (InteractingSLE.GB7a.exists_isForwardSol_of_mem_closure hU hU0 hL T.coe_nonneg hTL0 hb0 hbη hcl)
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ QuantumZipper.H \ QuantumZipper.fwdHull U T, r ≤ dist (b : ℂ) z := by
    by_contra hne; push_neg at hne
    exact hcl (Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨z, hz, hzd⟩ := hne ε hε; exact ⟨z, hz, hzd⟩)
  refine InteractingSLE.Supp7.G11.false_of_hull_stable hγ hW.continuousOn hW0 (lt_of_le_of_lt zero_le hTt) htζ.le
    (U := Metric.ball (b : ℂ) r) Metric.isOpen_ball (by rw [ht]; exact Metric.mem_ball_self hr)
    (ε := (t : ℝ) - T) (by have : (T : ℝ) < t := hTt; linarith) fun s₁ s₂ hs₁ _ _ z hz => ?_
  have hzH : z ∈ QuantumZipper.H := (QuantumZipper.fwdHull_mono.2 _) hz.2
  have hzK : z ∈ QuantumZipper.fwdHull U T := by
    by_contra hzK
    have := hball z ⟨hzH, hzK⟩
    have hz1 := hz.1
    rw [Metric.mem_ball, dist_comm] at hz1
    linarith
  exact QuantumZipper.fwdHull_mono.1 (show (T : ℝ) ≤ s₁ by linarith) hzK

end IGBlueprint.Lib.N8_1StageAlign
