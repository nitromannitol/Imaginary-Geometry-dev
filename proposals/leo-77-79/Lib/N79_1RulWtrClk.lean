import IGBlueprint.Lib.N79_1RulWtrEnd
import IGBlueprint.Lib.N79_1RulWllGeo

/-!
# Step 1b of 79.1, `TrackStep`: clocks

`place X w` is the point of the half path `X` at the place `w` of `[0,1]`. `track_curve`: if the line `L` runs from the entrance through the
points `D.chart (place X w)`, `w ≤ v`, and ends there or `v = 1`, then `L` is from the entrance on the half path up to a time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N29_8Fin (hcurve time_tendsto time_cont)

/-- The point of a half path at the place `w`. -/
def place (X : HalfPath) (w : ℝ) : Sph := if w < 1 then pt (X.η (w / (1 - w)).toNNReal) else pole

variable {X : HalfPath}

theorem place_lt {w : ℝ} (h : w < 1) : place X w = pt (X.η (w / (1 - w)).toNNReal) := ite_eq_left_iff.2 fun hn => absurd h hn

theorem place_cont (hX : X.valid) : ContinuousOn (place X) (Icc 0 1) := by
  intro w hw
  rcases hw.2.lt_or_eq with h | rfl
  · have h1 : ContinuousAt (fun w : ℝ => pt (X.η (w / (1 - w)).toNNReal)) w :=
      (OnePoint.continuous_coe.comp hX.1).continuousAt.comp (time_cont h)
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with x hx
    show _ = place X x
    rw [place_lt hx]
  · have h1 : place X 1 = pole := by simp [place]
    have h2 : Tendsto (place X) (𝓝[<] 1) (𝓝 pole) := by
      refine (hX.2.2.2.1.comp time_tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      show _ = place X x
      rw [place_lt hx]; rfl
    have h3 : ContinuousWithinAt (place X) (Iio 1) 1 := by rw [ContinuousWithinAt, h1]; exact h2
    exact (continuousWithinAt_insert_self.2 h3).mono fun x hx => by
      rcases hx.2.lt_or_eq with h | h
      · exact Or.inr h
      · exact Or.inl h

theorem place_zero (hX : X.valid) : place X 0 = pt 0 := by simp [place, hX.2.1]

theorem place_ne (hX : X.valid) (hi : Function.Injective X.η) {v : ℝ} (hv : 0 < v) : place X v ≠ pt 0 := by
  unfold place
  split_ifs with h
  · intro e
    have h1 : X.η (v / (1 - v)).toNNReal = X.η 0 := by rw [hX.2.1]; exact OnePoint.coe_injective e
    have h2 := hi h1
    rw [Real.toNNReal_eq_zero] at h2
    exact absurd h2 (not_le.2 (div_pos hv (by linarith)))
  · exact OnePoint.infty_ne_coe _

theorem place_mem (hX : X.valid) (w : ℝ) : place X w ∈ closure half := by
  unfold place
  split_ifs
  · exact N59_2Fin.pt_mem_closure (hX.2.2.1 _)
  · exact N1_1.pole_mem_closure_half

theorem ending_surj {e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1) : ∃ c : ℝ≥0∞, 0 < c ∧ (e = 1 → c = ⊤) ∧ ending c = e := by
  rcases he.2.lt_or_eq with h | rfl
  · have h1 : 0 < e / (1 - e) := div_pos he.1 (by linarith)
    refine ⟨ENNReal.ofReal (e / (1 - e)), ENNReal.ofReal_pos.2 h1, fun h' => absurd h' h.ne, ?_⟩
    rw [ending, ite_eq_right_iff.2 fun h' => absurd h' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h1.le]
    have : 1 - e ≠ 0 := by linarith
    field_simp
    ring
  · exact ⟨⊤, ENNReal.zero_lt_top, fun _ => rfl, by simp [ending]⟩

/-- **The half path up to a place, read by a map.** -/
theorem upTo_read (hX : X.valid) (hi : Function.Injective X.η) {F : SphereMap} (hF : ContinuousOn F (closure half)) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) :
    ∃ c : ℝ≥0∞, 0 < c ∧ (v = 1 → c = ⊤) ∧ (upTo X c).map F = Curve.ofFun fun s => F (place X (0 + (v - 0) * s)) := by
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
  have hsub : Icc (0 : ℝ) v ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hv.2
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (place_cont hX)
  have hκv := hκ.maps hvI
  have hpos : 0 < κ v := lt_of_le_of_ne hκv.1 fun h => place_ne hX hi hv.1 (by
    rw [← hκ.run v hvI, ← h, ← hκ.zero, hκ.run 0 ⟨le_rfl, zero_le_one⟩, place_zero hX])
  obtain ⟨c, h1, h2, h3⟩ := ending_surj ⟨hpos, hκv.2⟩
  refine ⟨c, h1, fun h => h2 (by rw [h, hκ.one]), ?_⟩
  have h4 : (hcurve X).part (κ 0) (κ v) = Curve.ofFun fun s => place X (0 + (v - 0) * s) :=
    N47_2Fin.part_of hv.1.le (hκ.cont.mono hsub) (hκ.mono.mono hsub) fun t ht => hκ.run t (hsub ht)
  rw [hκ.zero] at h4
  rw [upTo, h3, h4]
  have hm : MapsTo (fun s : ℝ => 0 + (v - 0) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by simp only [zero_add, sub_zero]; exact mul_nonneg hv.1.le hs.1, by simp only [zero_add, sub_zero]; nlinarith [hs.1, hs.2, hv.1, hv.2]⟩
  refine N47_2Fin.map_ofFun ((place_cont hX).comp (by fun_prop) hm) (hF.mono ?_)
  rintro _ ⟨s, -, rfl⟩
  exact place_mem hX _

/-- **The line is a piece of the half path.** -/
theorem track_curve {D : Chamber} {L : Curve} (hL : L.Simple) (hX : X.valid) (hi : Function.Injective X.η) (hF : ContinuousOn D.chart (closure half)) {v : ℝ}
    {θ : ℝ → ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) (h0 : θ 0 = D.first L) (hθ : ContinuousOn θ (Icc 0 v)) (hm : StrictMonoOn θ (Icc 0 v))
    (hf : 0 ≤ D.first L) (h1 : θ v ≤ 1) (hor : v = 1 ∨ θ v = 1) (hr : ∀ w ∈ Icc 0 v, L.run (θ w) = D.chart (place X w)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ t ∈ Ioc (0 : ℝ) 1, (t = 1 ∨ c = ⊤) ∧ (onward D L).part 0 t = (upTo X c).map D.chart := by
  obtain ⟨c, c0, c1, c2⟩ := upTo_read hX hi hF hv
  have hlt : D.first L < θ v := by rw [← h0]; exact hm ⟨le_rfl, hv.1.le⟩ ⟨hv.1.le, le_rfl⟩ hv.1
  have ha : 0 < 1 - D.first L := by linarith
  have ht0 : 0 < (θ v - D.first L) / (1 - D.first L) := div_pos (by linarith) ha
  have ht1 : (θ v - D.first L) / (1 - D.first L) ≤ 1 := by rw [div_le_one ha]; linarith
  obtain ⟨κ, k0, k1, -, km, -, hk⟩ := N63_1Fin.sub_clock L (D.first L) 1
  have h6 := hk 0 _ le_rfl ht0.le ht1
  rw [k0, mul_div_cancel₀ _ ha.ne', mul_zero, add_zero, add_sub_cancel, ← h0] at h6
  have h7 : (onward D L).part 0 (κ ((θ v - D.first L) / (1 - D.first L))) = (upTo X c).map D.chart := by
    rw [c2]
    have : onward D L = L.part (θ 0) 1 := by rw [h0]; rfl
    rw [this, h0]; rw [h0] at h6; rw [h6, ← h0]
    exact N47_2Fin.part_of hv.1.le hθ hm.monotoneOn hr
  have hκ := km ⟨ht0.le, ht1⟩
  refine ⟨c, c0, _, ⟨lt_of_le_of_ne hκ.1 fun e => ?_, hκ.2⟩, ?_, h7⟩
  · rw [h0, ← e] at h6
    have a1 := congrArg Curve.finish h6
    have a2 : ((L.part (D.first L) 1).part 0 0).finish = L.run (D.first L) := by
      rw [N60_4Fin.part_finish]; exact N60_4Fin.part_start L _ _
    rw [a2, N60_4Fin.part_finish] at a1
    exact hlt.ne (hL ⟨hf, by linarith⟩ ⟨by linarith, h1⟩ a1)
  · rcases hor with h | h
    · exact Or.inr (c1 h)
    · left; rw [h, div_self ha.ne', k1]

end IGBlueprint.Lib.N79_1RulWtr
