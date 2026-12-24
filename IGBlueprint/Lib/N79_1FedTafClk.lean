import IGBlueprint.Lib.N79_1FedLaw
import IGBlueprint.Lib.N79_1RulPstStp

/-!
# `follows_edge` of node 79.1: the clock of a piece in a stopped line

`exit_clock`: a simple piece of a line stopped at its first visit of `S` has a strictly increasing continuous clock in the line, and the line has not
visited `S` before the end of the piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines

variable {g : ℝ → Sph} {N L : Curve} {S : Set Sph}

/-- A simple piece of a simple line has a clock. -/
theorem line_clock (hg : ContinuousOn g (Icc 0 1)) (hi : InjOn g (Icc 0 1)) (hN : N.Simple) (h : (Curve.ofFun g).subarc N) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧ StrictMonoOn F (Icc 0 1) ∧ MapsTo F (Icc 0 1) (Icc 0 1) ∧ ∀ u ∈ Icc (0:ℝ) 1, N.run (F u) = g u := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  have m0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ, hφ⟩ := N27_5.run_param hg hi
  have hab : a < b := by
    refine hb.1.lt_of_ne fun e' => ?_
    have h1 : ∀ x ∈ (Curve.ofFun g).trace, x = N.run a := fun x hx => by
      rw [← e, ← e', N15_1.trace_part N ha.1 le_rfl ha.2] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      rw [le_antisymm hs.2 hs.1]
    have h2 : g 0 = g 1 := by
      have h3 : ∀ u : unitInterval, g u = N.run a := fun u => by
        rw [← h1 _ ⟨(φ.symm u : unitInterval), (φ.symm u).2, rfl⟩, hφ, φ.apply_symm_apply]
      exact (h3 ⟨0, m0⟩).trans (h3 ⟨1, m1⟩).symm
    exact zero_ne_one (hi m0 m1 h2)
  have hmp : ∀ s ∈ unitInterval, a + (b - a) * s ∈ Icc a b := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hab' : Icc a b ⊆ unitInterval := Icc_subset_Icc ha.1 hb.2
  have hc : ContinuousOn (fun s => N.run (a + (b - a) * s)) unitInterval :=
    (N27_5.continuousOn_run N).comp (by fun_prop) fun s hs => hab' (hmp s hs)
  obtain ⟨ψ, hψ⟩ := N27_5.run_param hc fun s hs t ht e1 => by
    have h1 := hN (hab' (hmp s hs)) (hab' (hmp t ht)) e1
    have h2 : (b - a) * s = (b - a) * t := by linarith
    exact mul_left_cancel₀ (by linarith) h2
  refine ⟨fun u => a + (b - a) * (ψ (φ.symm (projIcc 0 1 zero_le_one u)) : ℝ), ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous fun u : ℝ => (ψ (φ.symm (projIcc 0 1 zero_le_one u)) : ℝ) :=
      continuous_subtype_val.comp (ψ.continuous.comp (φ.symm.continuous.comp continuous_projIcc))
    fun_prop
  · intro u hu v hv huv
    have h1 : projIcc 0 1 zero_le_one u < projIcc 0 1 zero_le_one v := by
      rw [projIcc_of_mem _ hu, projIcc_of_mem _ hv]; exact huv
    have h2 : (ψ (φ.symm (projIcc 0 1 zero_le_one u)) : ℝ) < ψ (φ.symm (projIcc 0 1 zero_le_one v)) := ψ.strictMono (φ.symm.strictMono h1)
    show _ < _
    dsimp only
    nlinarith
  · exact fun u _ => hab' (hmp _ (ψ _).2)
  · intro u hu
    have h1 := hφ (φ.symm (projIcc 0 1 zero_le_one u))
    rw [φ.apply_symm_apply, projIcc_of_mem _ hu] at h1
    show N.run (a + (b - a) * (ψ (φ.symm (projIcc 0 1 zero_le_one u)) : ℝ)) = g u
    rw [projIcc_of_mem _ hu]
    have h5 : (Curve.ofFun fun s => N.run (a + (b - a) * s)) = Curve.ofFun g := e
    rw [h5] at hψ
    exact (hψ _).symm.trans h1

/-- **A piece of a stopped line.** -/
theorem exit_clock (hg : ContinuousOn g (Icc 0 1)) (hi : InjOn g (Icc 0 1)) (hL : L.Simple) (h : (Curve.ofFun g).subarc (L.through S)) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧ StrictMonoOn F (Icc 0 1) ∧ MapsTo F (Icc 0 1) (Icc 0 1) ∧ (∀ u ∈ Icc (0:ℝ) 1, L.run (F u) = g u) ∧
      ∀ u ∈ Ico (0:ℝ) 1, g u ∉ S := by
  have hT := N37_3.firstTime_mem L S
  have h1 : (Curve.ofFun g).subarc L := N63_1Fin.subarc_trans h ⟨0, ⟨le_rfl, zero_le_one⟩, _, ⟨hT.1, hT.2⟩, rfl⟩
  obtain ⟨F, f1, f2, f3, f4⟩ := line_clock hg hi hL h1
  refine ⟨F, f1, f2, f3, f4, fun u hu hS => ?_⟩
  have mu : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : L.firstTime S ≤ F u := N37_3.firstTime_le (f3 mu) (by rw [f4 u mu]; exact hS)
  -- the end of the piece is in the stopped line
  have h3 : g 1 ∈ (L.through S).trace := by
    refine sub_trace h ?_
    obtain ⟨φ, hφ⟩ := N27_5.run_param hg hi
    exact ⟨(φ.symm ⟨1, m1⟩ : unitInterval), (φ.symm ⟨1, m1⟩).2, by rw [hφ, φ.apply_symm_apply]⟩
  rw [N79_1RulPst.through_trace] at h3
  obtain ⟨s, hs, e⟩ := h3
  have h4 : s = F 1 := hL ⟨hs.1, hs.2.trans hT.2⟩ (f3 m1) (by rw [e, f4 1 m1])
  linarith [f2 mu m1 hu.2, hs.2]

end IGBlueprint.Lib.N79_1Fed.Taf
