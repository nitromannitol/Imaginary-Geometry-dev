import IGBlueprint.Lib.N79_1PmtEdg
import IGBlueprint.Lib.N79_1PdvStp

/-!
# `DoorMarksT` of node 79.1

Port of `N79_1FedPdm` and of `door_arc` in `N79_1FedPtb` for a mark `v` with `Rv r v`. `door_arc`: the flat side is between `v + 2πk` and `v + 2π + 2πk`, with the `k` of the wall.
The marks `V 2` and `V 0 - 2π` together give the arc `(V 2 + 2πk, V 0 + 2πk)`. The mark `V 1` is not needed. **`doorMarksT : DoorMarksT`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pmt

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.Lib.N79_1FedPdm (side mem_side side_nhds flat_mono flat_ball flat_real place arc_up arc_down back_times free_time)
open IGBlueprint.Lib.N79_1FedSnf (Rs ae_rs)
open IGBlueprint.Lib.N79_1Pdv (DoorMarksT OnPast)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)

variable {I : AnnularCut} {x : ℝ} {r : Radial} {v : ℝ≥0 → ℝ} {s : ℝ≥0} {k : ℤ} {o ρ : ℝ} {d : Door} {f : ℂ → ℂ} {a : ℂ → ℝ}

theorem place_cont (hr : Rv r v) (hf : After I r s d f a) : ContinuousOn (place r s k f) (side d) := by
  have h1 : ContinuousOn (fun t : ℝ => f t) (side d) :=
    hf.into.good.cht.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => flat_ball (mem_side.1 ht)
  refine ContinuousOn.sub ((radialCoverInv_spec hr.gen.cont (hr.gen.gen0 s)).1.comp h1 fun t ht => ?_) continuousOn_const
  rw [mem_ofPred_eq, flat_real hf (mem_side.1 ht)]; simp

theorem place_time (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {t : ℝ}
    (h : t ∈ side d) : ∃ u ≤ s, place r s k f t = radialCoverTip r.W u := by
  obtain ⟨u, hu, e, -⟩ := edge_read hI ht hr hd hf (mem_side.1 h)
  exact ⟨u, hu, by unfold place; rw [e]; ring⟩

theorem place_inj (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) :
    InjOn (place r s k f) (side d) := fun _ h1 _ h2 e => flat_inj hI ht hr hd hf (mem_side.1 h1) (mem_side.1 h2) (sub_left_inj.1 e)

/-- The times of the places of an arc of the flat side are connected. -/
theorem place_times (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {b c : ℝ}
    (h : Icc b c ⊆ side d) : IsPreconnected (Icc 0 s ∩ radialCoverTip r.W ⁻¹' (place r s k f '' Icc b c)) := by
  refine back_times hr.cont hr.inj (isPreconnected_Icc.image _ ((place_cont hr hf).mono h)) ?_
  rintro _ ⟨t, htt, rfl⟩
  obtain ⟨u, hu, e⟩ := place_time hI ht hr hd hf (h htt)
  exact ⟨u, ⟨zero_le, hu⟩, e.symm⟩

/-- **No arc of the flat side goes to two turns.** -/
theorem one_turn (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {b c : ℝ}
    (hbc : b < c) (h : Icc b c ⊆ side d) (j : ℤ) (hj : ∀ t ∈ Icc b c, v s + j * (2 * π) ≤ (f t).re ∧ (f t).re ≤ v s + 2 * π + j * (2 * π)) : j = k := by
  by_contra hne
  have hb : b ∈ Icc b c := ⟨le_rfl, hbc.le⟩
  have hc : c ∈ Icc b c := ⟨hbc.le, le_rfl⟩
  have hP := place_times hI ht hr hd hf h
  obtain ⟨u₁, k1, e1⟩ := place_time hI ht hr hd hf (h hb)
  obtain ⟨u₂, k2, e2⟩ := place_time hI ht hr hd hf (h hc)
  have m1 : u₁ ∈ Icc 0 s ∩ radialCoverTip r.W ⁻¹' (place r s k f '' Icc b c) := ⟨⟨zero_le, k1⟩, b, hb, e1⟩
  have m2 : u₂ ∈ Icc 0 s ∩ radialCoverTip r.W ⁻¹' (place r s k f '' Icc b c) := ⟨⟨zero_le, k2⟩, c, hc, e2⟩
  have hu : u₁ ≠ u₂ := fun e => hbc.ne (place_inj hI ht hr hd hf (h hb) (h hc) (by rw [e1, e2, e]))
  obtain ⟨l, m, hlm, hsub⟩ : ∃ l m, l < m ∧ Icc l m ⊆ Icc 0 s ∩ radialCoverTip r.W ⁻¹' (place r s k f '' Icc b c) := by
    rcases lt_or_gt_of_ne hu with h' | h'
    · exact ⟨_, _, h', hP.Icc_subset m1 m2⟩
    · exact ⟨_, _, h', hP.Icc_subset m2 m1⟩
  obtain ⟨z, hv, v1, v2⟩ := free_time (B := s) hr.gen hr.cont hr.inj (m := j - k) (sub_ne_zero.2 hne) hlm
  obtain ⟨-, t, htt, e⟩ := hsub (Ioo_subset_Icc_self hv)
  have e' : radialCoverInv r.W s (((f t).re : ℝ) : ℂ) = radialCoverTip r.W z + k * (2 * π) := by
    rw [← flat_real hf (mem_side.1 (h htt)), ← e]; unfold place; ring
  rcases arc_turn hr s j (hj t htt).1 (hj t htt).2 with ⟨u, hu, e3⟩ | h3
  · refine v2 u hu ?_
    rw [e'] at e3
    push_cast; linear_combination e3
  · rw [e', Complex.add_im] at h3
    have : ((k : ℂ) * (2 * π)).im = 0 := by simp
    rw [this, add_zero] at h3
    exact v1.ne' h3

/-- **No turn of the force point.** -/
theorem off_force (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {t : ℝ}
    (h : t ∈ side d) (j : ℤ) : (f t).re ≠ v s + j * (2 * π) := by
  intro e
  have hpi := Real.pi_pos
  obtain ⟨c, h1, h2, h3⟩ := arc_up hf h (β := v s + 2 * π + j * (2 * π)) (by linarith)
  obtain ⟨b, h4, h5, h6⟩ := arc_down hf h (β := v s + (j - 1 : ℤ) * (2 * π)) (by push_cast; linarith)
  have k1 := one_turn hI ht hr hd hf h1 h2 j fun w hw => ⟨by linarith [(h3 w hw).1], (h3 w hw).2⟩
  have k2 := one_turn hI ht hr hd hf h4 h5 (j - 1) fun w hw => ⟨(h6 w hw).1, by push_cast; linarith [(h6 w hw).2]⟩
  omega

/-- **No turn of the driver.** -/
theorem off_driver (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {t : ℝ}
    (h : t ∈ side d) (j : ℤ) : (f t).re ≠ r.W s + j * (2 * π) := by
  intro e
  have hgap : 0 ≤ v s + 2 * π - r.W s ∧ v s + 2 * π - r.W s ≤ 2 * π := hr.force.mem s
  rcases hgap.1.eq_or_lt with g1 | g1
  · exact off_force hI ht hr hd hf h (j + 1) (by push_cast; linarith)
  rcases hgap.2.eq_or_lt with g2 | g2
  · exact off_force hI ht hr hd hf h j (by linarith)
  obtain ⟨c, h1, h2, h3⟩ := arc_up hf h (β := v s + 2 * π + j * (2 * π)) (by linarith)
  obtain ⟨b, h4, h5, h6⟩ := arc_down hf h (β := v s + j * (2 * π)) (by linarith)
  obtain rfl := one_turn hI ht hr hd hf h1 h2 j fun w hw => ⟨by linarith [(h3 w hw).1], (h3 w hw).2⟩
  -- the edge folds back at the tip
  have ht0 : place r s j f t = radialCoverTip r.W s := by
    unfold place
    rw [flat_real hf (mem_side.1 h), e]
    have := deck_at hr.gen s (r.W s : ℂ) j
    rw [show ((r.W s + j * (2 * π) : ℝ) : ℂ) = (r.W s : ℂ) + j * (2 * π) by push_cast; ring, this]
    unfold radialCoverTip; ring
  have hinj := place_inj hI ht hr hd hf
  have hb : b ∈ Icc b t := ⟨le_rfl, h4.le⟩
  have hc : c ∈ Icc t c := ⟨h1.le, le_rfl⟩
  obtain ⟨u₁, k1, e1⟩ := place_time hI ht hr hd hf (h5 hb)
  obtain ⟨u₂, k2, e2⟩ := place_time hI ht hr hd hf (h2 hc)
  have l1 : u₁ < s := lt_of_le_of_ne k1 fun e' => h4.ne (hinj (h5 hb) h (by rw [e1, ht0, e']))
  have l2 : u₂ < s := lt_of_le_of_ne k2 fun e' => h1.ne' (hinj (h2 hc) h (by rw [e2, ht0, e']))
  have P1 := (place_times hI ht hr hd hf h5).Icc_subset (a := u₁) (b := s) ⟨⟨zero_le, k1⟩, b, hb, e1⟩ ⟨⟨zero_le, le_rfl⟩, t, ⟨h4.le, le_rfl⟩, ht0⟩
  have P2 := (place_times hI ht hr hd hf h2).Icc_subset (a := u₂) (b := s) ⟨⟨zero_le, k2⟩, c, hc, e2⟩ ⟨⟨zero_le, le_rfl⟩, t, ⟨le_rfl, h1.le⟩, ht0⟩
  have hm : max u₁ u₂ < s := max_lt l1 l2
  obtain ⟨-, t₁, a1, b1⟩ := P1 ⟨le_max_left _ _, hm.le⟩
  obtain ⟨-, t₂, a2, b2⟩ := P2 ⟨le_max_right _ _, hm.le⟩
  have h7 : t₁ = t₂ := hinj (h5 a1) (h2 a2) (b1.trans b2.symm)
  have h8 : t₁ = t := le_antisymm a1.2 (h7 ▸ a2.1)
  rw [h8, ht0] at b1
  exact hm.ne' (hr.inj b1)

/-- **The arc of the flat side**: between the turns `k` and `k + 1` of the force point. -/
theorem door_arc (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a) {ξ : ℝ}
    (h : |ξ + d.c| < 2 * (d.ε : ℝ)) : (f ξ).re ∈ Ioo (v s + k * (2 * π)) (v s + 2 * π + k * (2 * π)) := by
  have hs : ξ ∈ side d := mem_side.2 h
  have h2 := Real.two_pi_pos
  set j : ℤ := ⌊((f ξ).re - v s) / (2 * π)⌋ with hj
  have h3 : (j : ℝ) * (2 * π) ≤ (f ξ).re - v s := (le_div_iff₀ h2).1 (Int.floor_le _)
  have h4 : (f ξ).re - v s < (j + 1) * (2 * π) := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one _)
  obtain ⟨c, h5, h6, h7⟩ := arc_up hf hs (β := v s + 2 * π + j * (2 * π)) (by linarith)
  have h8 : j = k := one_turn hI ht hr hd hf h5 h6 j fun w hw => ⟨by linarith [(h7 w hw).1], (h7 w hw).2⟩
  rw [h8] at h3 h4
  exact ⟨lt_of_le_of_ne (by linarith) (off_force hI ht hr hd hf hs k).symm, by linarith⟩

/-! ### The two marks of the second line -/

theorem rv_high {p : PairParameters} (h : Rs p I r) : Rv r (r.V 2) := ⟨h.gen, h.high, h.cont, h.inj, h.exp⟩

theorem rv_low {p : PairParameters} (h : Rs p I r) : Rv r fun t => r.V 0 t - 2 * π := by
  refine ⟨h.gen, ?_, h.cont, h.inj, h.exp⟩
  have e : (fun t => r.V 0 t - 2 * π + 2 * π - r.W t) = fun t => r.V 0 t - r.W t := by funext t; ring
  rw [e]; exact h.low

/-- **`DoorMarksT`.** -/
theorem doorMarksT : DoorMarksT := by
  intro p I hp hI hs ht x _ L hL
  filter_upwards [ae_rs hp hI hs ht hL] with y hr s A τ Pt _ _ k o ρ d f a hd hf t htt
  have h1 := door_arc hI ht (rv_high hr) hd hf htt
  have h2 := door_arc hI ht (rv_low hr) hd hf htt
  exact ⟨⟨h1.1, by linarith [h2.2]⟩, off_driver hI ht (rv_high hr) hd hf (mem_side.2 htt) k⟩

end IGBlueprint.Lib.N79_1Pmt
