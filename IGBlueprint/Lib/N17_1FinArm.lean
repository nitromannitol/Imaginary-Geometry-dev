import IGBlueprint.Lib.N17_1FinSplit

/-!
# Node 17.1: the arms as functions of the past and of the future

`front_unique`: a path determines its left wall. `exists_arm`, `exists_back`: the arm of the past and the second
arm are measurable functions of the past and of the future.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N5_3Fin (Good)

variable {K : ℝ}

/-- **A path determines its left wall.** -/
theorem front_unique {L L' c : Curve} (h : Front L (alongRay .right) c) (h' : Front L' (alongRay .right) c) :
    L = L' := by
  have hsub : ∀ {L L' : Curve}, Front L (alongRay .right) c → Front L' (alongRay .right) c →
      L.trace ⊆ L'.trace := by
    intro L L' h h'
    have hg : Good L := ⟨h.order.1, h.order.2.2.1⟩
    have hg' : Good L' := ⟨h'.order.1, h'.order.2.2.1⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with h0 | rfl
    swap
    · rw [show L.run 0 = pt 0 from hg.2.1, ← hg'.2.1]; exact start_mem L'
    rcases ht.2.lt_or_eq with h1 | rfl
    swap
    · rw [show L.run 1 = pole from hg.2.2.1, ← hg'.2.2.1]; exact finish_mem L'
    by_contra hn
    have ho : IsOpen (L.run ⁻¹' L'.traceᶜ) :=
      (N9_8.isClosed_trace L').isOpen_compl.preimage (N17_2Window.continuous_run L)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ho.inter isOpen_Ioo) t ⟨hn, h0, h1⟩
    have hs : ∀ s ∈ Icc (t - ε / 2) (t + ε / 2), L.run s ∉ L'.trace ∧ s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    have hu := (hs (t - ε / 2) ⟨le_rfl, by linarith⟩).2
    have hv := (hs (t + ε / 2) ⟨by linarith, le_rfl⟩).2
    refine h.order.2.2.2.2.2.1 (L.part (t - ε / 2) (t + ε / 2))
      (N4_5B.simple_part hg.1 hu.1.le (by linarith) hv.2.le) ?_
    rw [N15_1.trace_part L hu.1.le (by linarith) hv.2.le]
    rintro _ ⟨s, hs', rfl⟩
    obtain ⟨h2, h3⟩ := hs s hs'
    have hm : L.run s ∈ L.trace := ⟨s, ⟨h3.1.le, h3.2.le⟩, rfl⟩
    refine ⟨hm, ?_⟩
    rcases N5_2Fin.closure_half_cases' (hg.2.2.2 hm) with ⟨z, hz, he⟩ | he | ⟨x, he⟩
    · exfalso
      have h4 : z ∈ L.finiteTrace := by show pt z ∈ L.trace; rw [he]; exact hm
      have h5 := (h'.rimL.subset (h.rimL.symm.subset ⟨h4, hz⟩)).1
      exact h2 (he ▸ h5)
    · exact absurd he (fun he => h2 (by rw [he, ← hg'.2.2.1]; exact finish_mem L'))
    · rcases le_or_gt x 0 with hx | hx
      · exfalso
        have h4 : (x : ℂ) ∈ L.finiteTrace := by show realPt x ∈ L.trace; rw [← he]; exact hm
        have h5 := (h'.floorL.symm.subset (h.floorL.subset ⟨h4, x, hx, rfl⟩)).1
        exact h2 (by rw [he]; exact h5)
      · rw [he]; exact ray_mem.2 hx.le
  exact ext_trace h.order.1 h'.order.1 (h.order.2.2.1.1.trans h'.order.2.2.1.1.symm)
    ((hsub h h').antisymm (hsub h' h))

/-- A first coordinate which is determined by the second is a measurable function of it. -/
theorem exists_inverse {J : Measure (Curve × Curve)} [IsProbabilityMeasure J] {p : Curve → Curve → Prop}
    (hp : ∀ᵐ z ∂J, p z.1 z.2) (hu : ∀ a a' c, p a c → p a' c → a = a') :
    ∃ α : Curve → Curve, Measurable α ∧ ∀ᵐ z ∂J, z.1 = α z.2 := by
  classical
  have : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨g, h1, -, h3⟩ := AeFactor.ae_factor (P := J) (π := Prod.snd) (φ := Prod.fst) measurable_snd measurable_fst
    (ψ := fun c => Classical.epsilon fun a => p a c) (hp.mono fun z hz =>
      hu _ _ _ hz (Classical.epsilon_spec (p := fun a => p a z.2) ⟨_, hz⟩))
  exact ⟨g, h1, h3⟩

end IGBlueprint.Lib.N17_1Fin
