import IGBlueprint.Lib.N72_8FinHelCur
import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N72_6FinCrtDet

/-!
# Node 72.8, `LandStage`: the clocks of a bank and of the old right side

`bank_clock`: before the seam the bank is the image of the wall, on two clocks. `old_clock`: the lap is the image of the interval `(-1, 0)`, on the clock of the old right side.
`cone_int`: one turn on the line is one turn of the cover.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good shape banks)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (seam Cur)
open IGBlueprint.Lib.N72_3Fin (real_cl)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked)

/-- The inverse of a strict clock. -/
theorem inv_clk {κ : ℝ → ℝ} (h : Clk κ) (hs : StrictMonoOn κ (Icc 0 1)) : ∃ φ, Clk φ ∧ StrictMonoOn φ (Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, κ (φ u) = u := by
  have hex : ∀ u : ℝ, ∃ v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 ∧ κ v = u := fun u => by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · obtain ⟨v, hv, e⟩ := h.surj hu; exact ⟨v, fun _ => ⟨hv, e⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose φ hφ using hex
  have hm : StrictMonoOn φ (Icc 0 1) := fun a ha b hb hab => by
    refine (hs.lt_iff_lt (hφ a ha).1 (hφ b hb).1).1 ?_
    rwa [(hφ a ha).2, (hφ b hb).2]
  refine ⟨φ, ⟨hm.monotoneOn, fun u hu => (hφ u hu).1, fun v hv => ⟨κ v, h.maps hv, ?_⟩⟩, hm, fun u hu => (hφ u hu).2⟩
  exact hs.injOn (hφ _ (h.maps hv)).1 hv (hφ _ (h.maps hv)).2

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side}

theorem emb_cont (hd : d.record p x) : ContinuousOn d.embed (closure half) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.1; exact h1.2

/-- **The bank before the seam, on the clock of the wall.** -/
theorem bank_clock (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 c) ∧ StrictMonoOn φ (Icc 0 c) ∧ MapsTo φ (Ioo 0 c) (Ioo 0 1) ∧ ∀ v ∈ Icc 0 c, d.embed ((d.walls s).run (φ v)) = (banks p x s).run v := by
  obtain ⟨θ, hθ, e1, h0⟩ := wall_part hg hp hs hd s
  obtain rfl : θ = c := (bank_half hs s).1 (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hc) (e1.trans e.symm)
  have hi := N72_6Fin.emb_inj hg hd.rcd
  have hWm : ∀ u ∈ Icc (0 : ℝ) 1, (d.walls s).run u ∈ closure half := fun u hu => (hd.root.walls s).2.2.1.trans hd.root.sub ⟨u, hu, rfl⟩
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun u => d.embed ((d.walls s).run u)) ((emb_cont hd.rcd).comp (N17_2Window.continuous_run (d.walls s)).continuousOn hWm)
  have hs1 : StrictMonoOn κ (Icc 0 1) := hκ.strict fun a b h0 hab h1 => ⟨b, ⟨hab.le, le_rfl⟩, fun e =>
    hab.ne' ((hd.root.walls s).2.1 ⟨h0.trans hab.le, h1⟩ ⟨h0, hab.le.trans h1⟩ (hi (hWm b ⟨h0.trans hab.le, h1⟩) (hWm a ⟨h0, hab.le.trans h1⟩) e))⟩
  obtain ⟨φ, h1, h2, h3⟩ := inv_clk hκ.toClk hs1
  have m : ∀ v ∈ Icc 0 θ, v / θ ∈ Icc (0 : ℝ) 1 := fun v hv => ⟨div_nonneg hv.1 hθ.1.le, (div_le_one hθ.1).2 hv.2⟩
  have hd1 : ∀ a b : ℝ, a < b → a / θ < b / θ := fun a b h => div_lt_div_of_pos_right h hθ.1
  refine ⟨fun v => φ (v / θ), h1.cont.comp (by fun_prop) m, fun a ha b hb hab => h2 (m a ha) (m b hb) (hd1 a b hab), fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · have := h2 ⟨le_rfl, zero_le_one⟩ (m v (Ioo_subset_Icc_self hv)) (div_pos hv.1 hθ.1)
    rwa [h1.zero] at this
  · have := h2 (m v (Ioo_subset_Icc_self hv)) ⟨zero_le_one, le_rfl⟩ ((div_lt_one hθ.1).2 hv.2)
    rwa [h1.one] at this
  · have h4 := hκ.run _ (h1.maps (m v hv))
    rw [h3 _ (m v hv)] at h4
    refine h4.symm.trans ?_
    have h5 := N17_1Fin.part_run (banks p x s) ⟨hθ.1.le, hθ.2.le⟩ (m v hv)
    rw [h0, mul_div_cancel₀ _ hθ.1.ne'] at h5
    exact h5

/-- **The lap on the clock of the old right side.** -/
theorem old_clock (hg : Good p x.1) (hd : d.record p x) : ∃ ν : ℝ → ℝ, ContinuousOn ν (Ioo (-1) 0) ∧ StrictAntiOn ν (Ioo (-1) 0) ∧ MapsTo ν (Ioo (-1) 0) (Ioo 0 1) ∧
    ∀ y ∈ Ioo (-1 : ℝ) 0, d.embed (realPt y) = (d.old .right).run (ν y) := by
  have hi := N72_6Fin.emb_inj hg hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, -⟩ := hd.1
  have hr : Continuous fun u : ℝ => realPt (0 + u * (-1 - 0)) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have hF : ContinuousOn (fun u : ℝ => d.embed (realPt (0 + u * (-1 - 0)))) (Icc 0 1) := (emb_cont hd).comp hr.continuousOn fun u _ => real_cl _
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hF
  have hs1 : StrictMonoOn κ (Icc 0 1) := hκ.strict fun a b h0 hab h1 => ⟨b, ⟨hab.le, le_rfl⟩, fun e => by
    have := N43_3Fin.realPt_injective (hi (real_cl _) (real_cl _) e)
    linarith⟩
  have el : d.lap = Curve.ofFun fun u : ℝ => d.embed (realPt (0 + u * (-1 - 0))) := by
    rw [h1]
    exact N62_7Fin.map_ofFun hr.continuousOn hF
  obtain ⟨θ, hθ, a1, -⟩ := N60_4Fin.join_split h4.symm
  rw [← h3] at a1
  have hθ0 : 0 < θ := hθ.1.lt_of_ne fun h => h2 (by
    rw [← a1, ← h, N60_4Fin.part_start, N60_4Fin.part_finish])
  have hm : ∀ y ∈ Ioo (-1 : ℝ) 0, -y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨fun y => θ * κ (-y), continuousOn_const.mul (hκ.toClk.cont.comp continuous_neg.continuousOn hm), fun a ha b hb hab => ?_, fun y hy => ⟨?_, ?_⟩, fun y hy => ?_⟩
  · exact mul_lt_mul_of_pos_left (hs1 (hm b hb) (hm a ha) (neg_lt_neg hab)) hθ0
  · have := hs1 ⟨le_rfl, zero_le_one⟩ (hm y hy) (by linarith [hy.2])
    rw [hκ.toClk.zero] at this
    exact mul_pos hθ0 this
  · have := hs1 (hm y hy) ⟨zero_le_one, le_rfl⟩ (by linarith [hy.1])
    rw [hκ.toClk.one] at this
    have h5 := mul_lt_mul_of_pos_left this hθ0
    rw [mul_one] at h5; exact h5.trans_le hθ.2
  · have h5 := hκ.run _ (hm y hy)
    rw [← el, ← a1, N17_1Fin.part_run _ hθ (hκ.maps (hm y hy))] at h5
    rw [h5]; congr 2; ring

/-- **Turns of the line.** -/
theorem cone_int (hd : d.record p x) (y : ℝ) (n : ℕ) : coneProjection (d.embed (realPt (y + n))) = coneProjection (d.embed (realPt y)) := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero]
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, N72_7Fin.cone_turn hd, ih]

end IGBlueprint.Lib.N72_8Fin.Lst
