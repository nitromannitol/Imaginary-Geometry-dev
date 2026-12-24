import IGBlueprint.Lib.N59_1FinPar
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N43_4FinClk

/-!
# Node 67.1: the image of a simple curve under the exchange

`Xch B φ`: `φ` is the change of clock between `B` and `B.map exchange`. Pieces of the image are images of pieces (`Xch.part`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin

/-- The change of clock between a curve and its image under the exchange. -/
abbrev Xch (B : Curve) (φ : ℝ → ℝ) : Prop := Param (B.map exchange) (fun s => exchange (B.run s)) φ 0 1

theorem ex_cont : Continuous exchange := N17_2Rev.continuous_exchange
theorem ex_inj : Function.Injective exchange := N7_1C.exchange_injective

theorem simple_map {B : Curve} (hB : B.Simple) {F : SphereMap} (hF : Continuous F) (hi : Function.Injective F) : (B.map F).Simple := by
  have h1 : Continuous fun t => F (B.run t) := hF.comp (N17_2Window.continuous_run B)
  have h2 : B.map F = Curve.ofFun fun t => F (B.run t) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run B]
    exact N62_7Fin.map_ofFun (N17_2Window.continuous_run B).continuousOn h1.continuousOn
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj h1.continuousOn fun x hx y hy e => hB hx hy (hi e)
  rw [h2]
  exact hφ.simple fun x hx y hy e => hB hx hy (hi e)

theorem ex_simple {B : Curve} (hB : B.Simple) : (B.map exchange).Simple := simple_map hB ex_cont ex_inj

theorem exists_xch {B : Curve} (hB : B.Simple) : ∃ φ, Xch B φ := by
  refine map_param (ex_simple hB) le_rfl zero_lt_one le_rfl ex_cont.continuousOn ex_inj.injOn hB ?_
  exact (N1_1.part_zero_one _).symm

theorem Xch.mem {B : Curve} {φ : ℝ → ℝ} (h : Xch B φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ t ∈ Icc (0 : ℝ) 1 := by
  have h1 := Param.maps h ht.1 ht.2 le_rfl
  have h2 := Param.maps h le_rfl zero_le_one le_rfl
  rw [h.zero, h.one] at h2
  exact h2 ▸ mem_image_of_mem φ ht

theorem Xch.memo {B : Curve} {φ : ℝ → ℝ} (h : Xch B φ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : φ t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := h.mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have h1 := h.mono ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2
  rw [h.zero] at h0; rw [h.one] at h1
  exact ⟨h0, h1⟩

/-- **Pieces of the image are images of pieces.** -/
theorem Xch.part {B : Curve} {φ : ℝ → ℝ} (h : Xch B φ) (hB : B.Simple) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (B.map exchange).part (φ a) (φ b) = (B.part a b).map exchange := by
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  have hs := ex_simple (arc_simple hB ha hab hb)
  rw [← N1_1.part_zero_one ((B.part a b).map exchange)]
  have ht : ∀ X : Curve, (X.map exchange).trace = exchange '' X.trace := fun X =>
    N4_1.trace_map_compact (N4_1.isCompact_trace X) subset_rfl ex_cont.continuousOn
  have h0 : ((B.part a b).map exchange).run 0 = exchange ((B.part a b).run 0) := by
    show ((B.part a b).map exchange).start = _
    rw [N17_2Chart.map_eq (N4_1.isCompact_trace _) subset_rfl ex_cont.continuousOn, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
    exact congrArg exchange (N17_2Chart.run_coe _ 0).symm
  refine arc_eq (ex_simple hB) hs (h.mem ha').1 (h.mono ha' hb' hab) (h.mem hb').2 le_rfl zero_lt_one le_rfl ?_ ?_
  · rw [h.run a ha', h0]; exact congrArg exchange (N47_3Fin.run_part_zero ..).symm
  · rw [← Param.image h ha hab.le hb]
    show _ = ((B.part a b).map exchange).trace
    rw [ht, N47_3Fin.trace_part B ha hab.le hb, image_image]

end IGBlueprint.Lib.N67_1Fin
