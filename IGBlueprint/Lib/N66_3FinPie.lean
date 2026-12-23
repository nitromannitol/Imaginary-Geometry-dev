import IGBlueprint.Lib.N66_3FinSpl
import IGBlueprint.Lib.N29_8FinGraph
import IGBlueprint.Lib.N11_3FinMix
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 66.3: from the clock of the capacity to the piece

`Trv.fun_eq`: the chart sends the path of the stage, in the clock `chg` of the capacity, to the lift between its visits of the ends of the disk.
`pieceStep`: so the piece of the lift in the disk is the image of the path of the stage.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_8Fin (Tra)
open IGBlueprint.Lib.N66_2Fin (rho rho_cap)
open IGBlueprint.Lib.N29_8Fin (chg chg_lt chg_mono chg_cont fromTime_cont)

variable {r : Radial} {j : Tra}

/-- The lift between its visits of the ends stays in the closed disk. -/
theorem Trv.in_cl (h : Trv r j) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : j.X.run (j.a + (j.b - j.a) * s) ∈ closure j.C.U := by
  have hab : j.a < j.b := h.grow.1
  have ha0 : 0 ≤ j.a := (N15_4Fin.ft_mem _ _).1
  have hb1 : j.b ≤ 1 := (N15_4Fin.ft_mem _ _).2
  refine h.grow.2.1.2.2.2.1 ?_
  show _ ∈ (j.X.part j.a j.b).trace
  rw [N15_1.trace_part j.X ha0 hab.le hb1]
  exact ⟨_, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩

/-- The chart sends the half path to the lift. -/
theorem Trv.raw_eq (h : Trv r j) (hF : StripChart j.F j.C.U j.C.enter j.C.leave) (q : ℝ≥0) :
    j.F (pt (j.raw.η q)) = j.X.run (j.time q) := by
  have hq : (q:ℝ) / (1 + q) ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have h1 := h.in_cl hq
  rw [← N11_3Fin.strip_image hF] at h1
  obtain ⟨h2, h3⟩ : InverseOn j.F (closure half) (j.X.run (j.time q)) ∈ closure half ∧
      j.F (InverseOn j.F (closure half) (j.X.run (j.time q))) = j.X.run (j.time q) := Classical.epsilon_spec h1
  have h4 : InverseOn j.F (closure half) (j.X.run (j.time q)) ≠ pole := fun e => by
    rw [e, hF.1.2.2] at h3
    have h5 := N64_8Fin.tm_mem h.grow.1 q
    have hb1 : j.b ≤ 1 := (N15_4Fin.ft_mem _ _).2
    have ha0 : 0 ≤ j.a := (N15_4Fin.ft_mem _ _).1
    have h6 : j.b ≤ j.time q := N6_5Fin.first_le ⟨ha0.trans h5.1, h5.2.le.trans hb1⟩ h3.symm
    exact absurd h6 (not_le.2 h5.2)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h4
  have h5 : pt (j.raw.η q) = InverseOn j.F (closure half) (j.X.run (j.time q)) := by
    show pt (value (InverseOn j.F (closure half) (j.X.run (j.time q)))) = _
    rw [← hz]; rfl
  rw [h5, h3]

/-- **The path of the stage in the clock of the capacity.** -/
theorem Trv.fun_eq (h : Trv r j) (hF : StripChart j.F j.C.U j.C.enter j.C.leave) {Y : Stage} (hc : (hatX j).collapse Y) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : j.F (Y.fromTime (chg j.raw s)) = j.X.run (j.a + (j.b - j.a) * s) := by
  obtain ⟨hl, -, -, he⟩ := hc
  rcases hs.2.lt_or_eq with h1 | h1
  · obtain ⟨h2, -, h3⟩ := chg_lt (X := j.raw) h1
    set q := (s / (1 - s)).toNNReal with hq
    have h4 : (hatX j).η (j.raw.cap q) = Y.η (j.raw.cap q) := by
      have := he (j.raw.cap q) fun ⟨u, v, a1, a2, a3⟩ => (h.hstrict (a1.trans a2)).ne a3
      rwa [h.hcap] at this
    have h5 : (hatX j).η (j.raw.cap q) = j.raw.η q := by
      show j.raw.η (rho j.raw (j.raw.cap q)) = _
      rw [rho_cap h.strict]
    have h6 : (q:ℝ) / (1 + q) = s := by
      have h7 : 0 < 1 - s := by linarith
      rw [hq, Real.coe_toNNReal _ (div_nonneg hs.1 h7.le)]; field_simp; ring
    unfold Stage.fromTime
    rw [ite_eq_left h2, h3, ← h4, h5, h.raw_eq hF]
    show j.X.run (j.a + (j.b - j.a) * ((q:ℝ) / (1 + q))) = _
    rw [h6]
  · have h2 : chg j.raw s = 1 := by unfold chg; rw [ite_eq_right (by linarith)]
    unfold Stage.fromTime Stage.endPoint
    rw [h2, ite_eq_right (lt_irrefl _), ite_eq_left hl, hF.1.2.2, h1, mul_one, add_sub_cancel]
    exact (N47_2Fin.first_run h.grow.2.1.2.1).symm

/-- **`PieceStep`.** -/
theorem pieceStep : PieceStep := by
  intro r j h hF Y hc hY
  have hl : Y.life = ⊤ := hc.1
  have ht : Tendsto j.raw.cap atTop atTop := h.strict.monotone.tendsto_atTop_atTop fun c => (h.surj c).imp fun _ e => e.ge
  have hcl : ∀ s ∈ Icc (0:ℝ) 1, Y.fromTime s ∈ closure half := fun s hs => by
    rcases hs.2.lt_or_eq with h1 | h1
    · unfold Stage.fromTime
      rw [ite_eq_left h1]
      exact N9_4Fin.mem_shut.2 (hY.2.1 _ (by rw [hl]; exact le_top))
    · unfold Stage.fromTime Stage.endPoint
      rw [ite_eq_right (by linarith), ite_eq_left hl]
      exact N17_2Chart.pole_mem
  have hY1 := fromTime_cont hY hl
  have hY2 : ContinuousOn (fun s => j.F (Y.fromTime s)) (Icc 0 1) := hF.1.1.2.comp hY1 hcl
  have h0 : chg j.raw 0 = 0 := by unfold chg; simp [N29_4Fin.cap_zero h.val]
  have h1 : chg j.raw 1 = 1 := by unfold chg; rw [ite_eq_right (lt_irrefl _)]
  have hm : ∀ s ∈ Icc (0:ℝ) 1, chg j.raw s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rcases hs.2.lt_or_eq with h2 | h2
    · exact ⟨(chg_lt h2).2.1, (chg_lt h2).1.le⟩
    · rw [h2, h1]; exact ⟨zero_le_one, le_rfl⟩
  have e1 : Y.path.map j.F = Curve.ofFun fun s => j.F (Y.fromTime s) := N62_7Fin.map_ofFun hY1 hY2
  rw [e1, ← StrongMarkov.ofFun_comp' hY2 hm (chg_cont h.val ht) (chg_mono h.val) h0 h1]
  show Curve.ofFun (fun s => j.X.run (j.a + (j.b - j.a) * s)) = _
  exact N1_2.ofFun_congr fun s hs => (h.fun_eq hF hc hs).symm

end IGBlueprint.Lib.N66_3Fin
