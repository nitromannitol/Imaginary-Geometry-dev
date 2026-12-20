import IGBlueprint.Lib.N30_1CommonBanks
import IGBlueprint.Lib.N30_1DiskExceptions

/-! On the interior of a compact simple record, an ambient chart
straightening a local piece identifies the entire record with its real
axis on a sufficiently small neighborhood. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1RecordedFlattening

/-- Local containment of a simple arc in the real line is locally an
equality with that line, because an interior point has two distinct
incident ends and all other compact portions have positive clearance. -/
theorem exists_real_bank_of_local_line {w : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (f : ℂ ≃ₜ ℂ) (h0 : f (w t) = 0)
    (hline : ∀ᶠ u in 𝓝 t, (f (w u)).im = 0) :
    ∃ N : Set ℂ, IsOpen N ∧ w t ∈ N ∧ ∀ z ∈ N, z ∈ arc w ↔ (f z).im = 0 := by
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.1 (hline.and (isOpen_Ioo.mem_nhds ht))
  let a := t-δ/2
  let b := t+δ/2
  have hab : a < b := by dsimp [a,b]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hsub : Icc a b ⊆ ball t δ := by
    intro u hu
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [a,b] at hu
    constructor <;> linarith [hu.1,hu.2]
  have hN (u : ℝ) (hu : u ∈ Icc a b) : (f (w u)).im = 0 ∧ u ∈ Ioo (0 : ℝ) 1 := hδsub (hsub hu)
  have ha : 0 ≤ a := (hN a ⟨le_rfl,hab.le⟩).2.1.le
  have hb : b ≤ 1 := (hN b ⟨hab.le,le_rfl⟩).2.2.le
  let x (u : ℝ) := (f (w u)).re
  have hxc : ContinuousOn x (Icc a b) := Complex.continuous_re.comp_continuousOn
    (f.continuous.comp_continuousOn (hwc.mono (Icc_subset_Icc ha hb)))
  have hxi : InjOn x (Icc a b) := by
    intro u hu v hv he
    exact hwi (Icc_subset_Icc ha hb hu) (Icc_subset_Icc ha hb hv) (f.injective
      (Complex.ext he ((hN u hu).1.trans (hN v hv).1.symm)))
  have hxt : x t = 0 := by simp [x,h0]
  have hRange : ∃ ε > (0 : ℝ), Ioo (-ε) ε ⊆ x '' Icc a b := by
    rcases hxc.strictMonoOn_of_injOn_Icc' hab.le hxi with h | h
    · have hl := h (left_mem_Icc.2 hab.le) ⟨hat.le,htb.le⟩ hat
      have hr := h ⟨hat.le,htb.le⟩ (right_mem_Icc.2 hab.le) htb
      rw [hxt] at hl hr
      refine ⟨min (-(x a)) (x b),lt_min (neg_pos.2 hl) hr,?_⟩
      intro y hy
      exact intermediate_value_Icc hab.le hxc ⟨by linarith [min_le_left (-(x a)) (x b),hy.1],
        hy.2.le.trans (min_le_right _ _)⟩
    · have hl := h (left_mem_Icc.2 hab.le) ⟨hat.le,htb.le⟩ hat
      have hr := h ⟨hat.le,htb.le⟩ (right_mem_Icc.2 hab.le) htb
      rw [hxt] at hl hr
      refine ⟨min (-(x b)) (x a),lt_min (neg_pos.2 hr) hl,?_⟩
      intro y hy
      exact intermediate_value_Icc' hab.le hxc ⟨by linarith [min_le_left (-(x b)) (x a),hy.1],
        hy.2.le.trans (min_le_right _ _)⟩
  obtain ⟨ε,hε,hx⟩ := hRange
  obtain ⟨M,hMo,htM,hMe⟩ := N30_1CommonBanks.exists_local_subarc hwc hwi ha hab hb
    (show w t ∈ w '' Ioo a b from ⟨t,⟨hat,htb⟩,rfl⟩)
  let N := M ∩ f ⁻¹' (Complex.re ⁻¹' Ioo (-ε) ε)
  have hNo : IsOpen N := hMo.inter ((isOpen_Ioo.preimage Complex.continuous_re).preimage f.continuous)
  refine ⟨N,hNo,⟨htM,by change x t ∈ Ioo (-ε) ε; rw [hxt]; exact ⟨neg_neg_of_pos hε,hε⟩⟩,?_⟩
  intro z hz
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := (hMe z hz.1).1 h
    exact (hN u hu).1
  · intro h
    obtain ⟨u,hu,he⟩ := hx hz.2
    have heq : w u = z := f.injective (Complex.ext he ((hN u hu).1.trans h.symm))
    exact (hMe z hz.1).2 ⟨u,hu,heq⟩

end IGBlueprint.Lib.N30_1RecordedFlattening
