import IGBlueprint.Lib.N64_5FinLap

/-!
# Node 64.5: the lap in the coordinates of the intrinsic cover (`LapStep`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_all join_adj join_split sub_part part_tr)

local notation "I" => unitInterval

section

variable {d : Fusion}

/-- The number of the foot. -/
theorem foot_lap (h : footRecord d) : lapOf (foot d) ∈ Ioo (-1 : ℝ) 0 ∧ lapAt (lapOf (foot d)) = foot d ∧ foot d ∈ frontier half := by
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨h2, lapAt_of h1.2 h2.2.ne, h1.2⟩

theorem lap_facts (h : N65_2Fin.Good d) : (lap d).Simple ∧ (lap d).start = rPlus d ∧ (lap d).finish = rMinus d ∧
    (lap d).trace = upp d '' (lapAt '' Icc (-1) 0) := by
  obtain ⟨h1, h2, h3, -⟩ := seg_facts h (a := 0) (b := -1) (by norm_num)
  exact ⟨h1, h2.trans (up_zero h), h3.trans (up_one h), seg_trace h (by norm_num)⟩

/-- **The lap of 60.4 is the image of the boundary.** -/
theorem lap_eq (h : N65_2Fin.Good d) {J T : Curve} (hl : oldLap d (Fusion.side d) J T) : lap d = J := by
  obtain ⟨-, -, h0, h1, -, -, -, -, hJ, hΓ⟩ := hl
  obtain ⟨l1, l2, l3, l4⟩ := lap_facts h
  refine same_of_sub l1 hJ (l2.trans h0.symm) (l3.trans h1.symm) ?_
  rw [l4]
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rw [h.upp_lap]
  exact h.lap_sub h0 h1 (hΓ ▸ inter_subset_right) hw

theorem side_simple {J T : Curve} (hl : oldLap d (Fusion.side d) J T) (s : Side) : (oldBanks d s).Simple := (hl.1.2.1.1.1 s).1

theorem tail_eq (h : N65_2Fin.Good d) {J T : Curve} (hl : oldLap d (Fusion.side d) J T) : tail d = T ∧
    ∃ θ ∈ I, (oldBanks d (Fusion.side d)).part 0 θ = lap d ∧ (oldBanks d (Fusion.side d)).part θ 1 = T := by
  obtain ⟨θ, hθ, j1, j2⟩ := join_split (X := J) (Y := T) (hl.2.2.2.1.trans hl.2.2.2.2.1.symm)
  rw [← hl.2.2.2.2.2.2.2.1] at j1 j2
  refine ⟨?_, θ, hθ, j1.trans (lap_eq h hl).symm, j2⟩
  unfold tail
  rw [lap_eq h hl, ← j1, after_simple (side_simple hl _) hθ, j2]

/-- `back` and `ahead` are the two pieces of the lap. -/
theorem lap_pieces (h : N65_2Fin.Good d) (hf : footRecord d) : ∃ x ∈ I, (back d).rev = (lap d).part 0 x ∧ ahead d = (lap d).part x 1 := by
  obtain ⟨hw, -, -⟩ := foot_lap hf
  set w := lapOf (foot d)
  have h1 : ∀ a b : ℝ, ContinuousOn (fun t : ℝ => lapAt (a + (b - a) * t)) (Icc 0 1) := fun a b => (lapAt_cont.comp (by fun_prop)).continuousOn
  have h2 : ∀ a b : ℝ, ContinuousOn (fun t : ℝ => upp d (lapAt (a + (b - a) * t))) (Icc 0 1) := fun a b =>
    (upp_cont h).comp (h1 a b) fun t _ => lapAt_cl _
  have e : ∀ a b : ℝ, (lapArc a b).map (upp d) = Curve.ofFun fun t => upp d (lapAt (a + (b - a) * t)) := fun a b => N62_7Fin.map_ofFun (h1 a b) (h2 a b)
  obtain ⟨κ, hκ⟩ := exists_clocked (h2 0 (-1))
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, (lap d).run (κ t) = upp d (lapAt (0 + (-1 - 0) * t)) := fun t ht => by
    rw [show lap d = _ from e 0 (-1)]; exact hκ.run t ht
  have hv : -w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have p1 := N47_2Fin.part_of (d := lap d) hv.1 (hκ.cont.mono (Icc_subset_Icc_right hv.2)) (hκ.mono.mono (Icc_subset_Icc_right hv.2)) fun t ht =>
    hr t ⟨ht.1, ht.2.trans hv.2⟩
  have p2 := N47_2Fin.part_of (d := lap d) hv.2 (hκ.cont.mono (Icc_subset_Icc_left hv.1)) (hκ.mono.mono (Icc_subset_Icc_left hv.1)) fun t ht =>
    hr t ⟨hv.1.trans ht.1, ht.2⟩
  rw [hκ.zero] at p1
  rw [hκ.one] at p2
  have e1 : (lap d).part 0 (κ (-w)) = (lapArc 0 w).map (upp d) := by
    rw [p1, e]; exact N1_2.ofFun_congr fun t _ => by show upp d (lapAt _) = upp d (lapAt _); congr 2; ring
  have e2 : (lap d).part (κ (-w)) 1 = ahead d := by
    rw [p2, show ahead d = _ from e w (-1)]; exact N1_2.ofFun_congr fun t _ => by show upp d (lapAt _) = upp d (lapAt _); congr 2; ring
  refine ⟨κ (-w), hκ.maps hv, ?_, e2.symm⟩
  rw [e1]
  obtain ⟨b1, b2, b3, -⟩ := seg_facts h (a := w) (b := 0) hw.2.ne
  obtain ⟨c1, c2, c3, -⟩ := seg_facts h (a := 0) (b := w) hw.2.ne'
  obtain ⟨r1, r2, r3, r4⟩ := rev_facts b1
  exact same_of_sub r1 c1 (r3.trans (b3.trans c2.symm)) (r4.trans (b2.trans c3.symm)) (r2.trans ((seg_trace' h hw.2).trans (seg_trace h hw.2).symm)).subset

theorem lapStep : LapStep := by
  intro d hB
  obtain ⟨h, hf, ⟨J, T, hl⟩, -, -, -⟩ := hB
  obtain ⟨hT, θ, hθ, t1, t2⟩ := tail_eq h hl
  have eL := lap_eq h hl
  obtain ⟨hw, ew, -⟩ := foot_lap hf
  set W := oldBanks d (Fusion.side d)
  have hWs : W.Simple := side_simple hl _
  obtain ⟨x, hx, q1, q2⟩ := lap_pieces h hf
  obtain ⟨κ, κ0, κ1, κs, -, hκ⟩ := sub_part W 0 θ
  obtain ⟨a, ha, rfl⟩ := κs hx
  have g1 := hκ 0 a le_rfl ha.1 ha.2
  have g2 := hκ a 1 ha.1 ha.2 le_rfl
  rw [κ0, t1, ← q1] at g1
  rw [κ1, t1, ← q2] at g2
  simp only [sub_zero, zero_add, mul_zero, mul_one] at g1 g2
  have hle : θ * a ≤ θ := mul_le_of_le_one_right hθ.1 ha.2
  have hwI : θ * a ∈ I := ⟨mul_nonneg hθ.1 ha.1, hle.trans hθ.2⟩
  obtain ⟨c1, c2, c3, -⟩ := seg_facts h (a := lapOf (foot d)) (b := -1) hw.1.ne'
  have hs : W.run (θ * a) = upp d (foot d) := by
    rw [← part_start W (θ * a) θ, ← g2, ← ew]; exact c2
  have hend : W.run θ = upp d (lapAt (-1)) := by
    rw [← part_finish W (θ * a) θ, ← g2]; exact c3
  have h0 : W.run 0 = upp d (lapAt 0) := by rw [up_zero h]; exact (hl.1.2.2.1 _).1
  have hinj : ∀ u v : ℝ, upp d (lapAt u) = upp d (lapAt v) → u = v := fun u v e => lapAt_inj (upp_inj h (lapAt_cl _) (lapAt_cl _) e)
  have n0 : 0 < θ * a := hwI.1.lt_of_ne fun e => by
    rw [← e, h0, ← ew] at hs; exact hw.2.ne' (hinj _ _ hs)
  have n1 : θ * a < 1 := lt_of_le_of_ne hwI.2 fun e => by
    have h1 : θ = 1 := le_antisymm hθ.2 (e ▸ hle)
    rw [e, ← ew] at hs
    rw [h1, hs] at hend
    exact hw.1.ne' (hinj _ _ hend)
  refine ⟨?_, ?_, θ * a, ⟨n0, n1⟩, hs, ?_, g1⟩
  · rw [hT, eL]; exact hl
  · rw [g1, g2, join_adj W n0.le hle, t1]
  · change (ahead d).join (tail d) = W.part (θ * a) 1
    rw [hT, ← t2, g2, join_adj W hle hθ.2]

end

end IGBlueprint.Lib.N64_5Fin
