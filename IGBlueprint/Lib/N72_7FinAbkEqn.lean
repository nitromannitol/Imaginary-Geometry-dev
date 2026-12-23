import IGBlueprint.Lib.N72_7FinAbkPrt
import IGBlueprint.Lib.N72_7FinFnrBnk
import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N72_7FinFnrGlu
import IGBlueprint.Lib.N72_7FinCwaOrd

/-!
# Node 72.7, `AbkNew`: the wall piece is a piece of the bank

`bank_pc`: the piece of the left wall in the angle coordinate of the time `v` goes to the left bank just before the start of the lap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_3Fin.Lap (dn em_cont em_nonneg)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)

/-- The rest of the rest. -/
theorem rest_rest (r : Radial) {v t : ℝ≥0} (h : v ≤ t) : ((r.rest v).rest (t - v)).W = (r.rest t).W := by
  funext u
  show r.W (v + (t - v + u)) = r.W (t + u)
  rw [← add_assoc, add_tsub_cancel_of_le h]

/-- The chart of the collision, seen from the time `v`. -/
theorem em_from {r : Radial} (hA : N23_1Fin.AllGen r.W) {v t : ℝ≥0} (h : v ≤ t) {z : ℂ} (hz : 0 ≤ z.im) :
    N72_3Fin.Lap.em r.W t z = radialCoverInv r.W v (N72_3Fin.Lap.em (r.rest v).W (t - v) z) := by
  have e : v + (t - v) = t := add_tsub_cancel_of_le h
  have h1 := N23_1.radialCoverInv_add hA.cont (s := v) (t := t - v) (hA.gen0 v) ((N28_1Fin.allGen_shift hA v).gen0 _) (hA.gen0 _) (z := (r.W t + 2 * π * z : ℂ)) (em_nonneg hz)
  rw [e] at h1
  unfold N72_3Fin.Lap.em
  rw [h1, show (r.rest v).W (t - v) = r.W t by show r.W (v + (t - v)) = _; rw [e]]
  rfl

/-- A part of an image is the image of a part. -/
theorem map_part {A : Curve} {F : SphereMap} (hF : ContinuousOn F A.trace) (hm : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F (A.run c) ≠ F (A.run a)) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    ∃ l' ∈ Ioo (0 : ℝ) 1, (A.map F).part l' 1 = (A.part l 1).map F := by
  have h1 : ContinuousOn (fun s => F (A.run s)) (Icc 0 1) := hF.comp (N17_2Window.continuous_run A).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked h1
  have hs := hφ.strict hm
  obtain ⟨h2, h3⟩ := N62_7Fin.part_ofFun hφ hs ⟨hl.1.le, hl.2⟩
  have h4 := hs ⟨le_rfl, zero_le_one⟩ ⟨hl.1.le, hl.2.le⟩ hl.1
  rw [hφ.zero] at h4
  exact ⟨φ l, ⟨h4, h2.2⟩, h3.trans (N60_4Fin.part_map hl.1.le hl.2.le le_rfl hF).symm⟩

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision}

/-- **The wall piece in the angle coordinate is a piece of the left bank.** -/
theorem bank_pc (hG : Good p x.1) (hd : Cur p S x d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h0 : (banks p x .left).part 0 t = (d.walls .left).map d.embed)
    {v : ℝ≥0} (hv : v < T p x.1) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    ∃ l' ∈ Ioo (0 : ℝ) t, (pc (x.1.rest v) (T p x.1 - v) (d.walls .left) l).map (fun z => dn (radialCoverInv x.1.W v (value z))) = (banks p x .left).part l' t := by
  set A := d.walls .left with hA
  have hR := hd.root
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have hAh : A.trace ⊆ closure half := fun y hy => hR.inside (Or.inr (Or.inl hy))
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, d.embed (A.run s) = d.embed (A.run s') → s = s' := fun s hs s' hs' e =>
    (hR.walls .left).2.1 hs hs' ((emb_em hG hd.rcd).1 (hAh ⟨s, hs, rfl⟩) (hAh ⟨s', hs', rfl⟩) e)
  obtain ⟨l', hl', e1⟩ := map_part (hE.mono hAh) (fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e => hab.ne' (hi b ⟨ha.trans hab.le, hb⟩ a ⟨ha, hab.le.trans hb⟩ e)⟩) hl
  have hg := hG.sound.gen
  have hgv : N23_1Fin.AllGen (x.1.rest v).W := N28_1Fin.allGen_shift hg v
  have hsub : (A.part l 1).trace = A.run '' Icc l 1 := N60_4Fin.part_tr A hl.1.le hl.2.le le_rfl
  have hpt : ∀ y ∈ (A.part l 1).trace, ∃ z : ℂ, 0 ≤ z.im ∧ y = pt z := fun y hy => by
    rw [hsub] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hl.1.le.trans hu.1, hu.2⟩
    have hne : A.run u ≠ pole := fun e => by
      have := (hR.walls .left).2.1 hu' ⟨le_rfl, zero_le_one⟩ (e.trans (hR.walls .left).1.symm)
      linarith [hu.1, hl.1]
    have h1 := (N17_2Chart.pt_value hne).symm
    exact ⟨_, N1_1.mem_closure_half (h1 ▸ hAh ⟨u, hu', rfl⟩), h1⟩
  have hf : ContinuousOn (fun z => pt (N72_3Fin.Lap.em (x.1.rest v).W (T p x.1 - v) (value z))) (A.part l 1).trace := by
    refine OnePoint.continuous_coe.comp_continuousOn ((em_cont hgv).comp (fun y hy => ?_) fun y hy => ?_)
    · obtain ⟨z, -, rfl⟩ := hpt y hy; exact N59_2Fin.continuousAt_value.continuousWithinAt
    · obtain ⟨z, hz, rfl⟩ := hpt y hy; exact hz
  refine ⟨t * l', ⟨mul_pos ht.1 hl'.1, by have := mul_lt_mul_of_pos_left hl'.2 ht.1; linarith⟩, ?_⟩
  have h2 := N50_2Fin.TailE.part_part (banks p x .left) ⟨ht.1.le, ht.2.le⟩ ⟨hl'.1.le, hl'.2.le⟩ (b := 1) ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at h2
  rw [← h2, h0, e1]
  unfold pc
  rw [N60_4Fin.map_comp hf]
  · refine N60_4Fin.map_congr fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hpt y hy
    show dn (radialCoverInv x.1.W v (N72_3Fin.Lap.em (x.1.rest v).W (T p x.1 - v) z)) = _
    rw [← em_from hg hv.le hz, Fnr.emb_pt hG hd.rcd hz]
  · refine N72_3Fin.Lap.dn_cont.comp_continuousOn ((radialCoverInv_spec hg.cont (hg.gen0 v)).1.comp (fun y hy => ?_) fun y hy => ?_)
    · obtain ⟨y, -, rfl⟩ := hy; exact N59_2Fin.continuousAt_value.continuousWithinAt
    · obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨z, hz, rfl⟩ := hpt y hy
      exact (radialCoverInv_spec hgv.cont (hgv.gen0 _)).2.2.1 (em_nonneg hz)

/-- **The path after `τ` in the coordinate of the root.** -/
theorem tip_em {r : Radial} (hA : N23_1Fin.AllGen r.W) (τ u : ℝ≥0) : r.tip (τ + u) = Complex.exp (Complex.I * N72_3Fin.Lap.em r.W τ (N72_3Fin.Roo.cv (r.rest τ) u)) := by
  show radialTip r.W _ = _
  have h1 := N23_1Fin.coverTip_step hA (u := τ) (v := τ + u) le_self_add
  rw [add_tsub_cancel_left] at h1
  have h2 := Fnr.tip_cv (r.rest τ) u
  rw [← N23_1.radialCoverTip_exp hA.cont (hA.gen0 _), h1]
  unfold N72_3Fin.Lap.em
  rw [show (r.W τ : ℂ) + 2 * π * N72_3Fin.Roo.cv (r.rest τ) u = _ from ?_]
  rw [show N23_1.radialCoverTip (RadSew.shiftW r.W τ) u = _ from h2, show (r.rest τ).W 0 = r.W τ by show r.W (τ + 0) = _; rw [add_zero]]
  unfold fullTurn; push_cast; rfl

end IGBlueprint.Lib.N72_7Fin.Abk
