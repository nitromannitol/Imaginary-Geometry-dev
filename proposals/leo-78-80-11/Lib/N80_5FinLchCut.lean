import IGBlueprint.Lib.N80_5FinLchSid

/-!
# Node 80.5, `LiftChoice`: the reading of a boundary point at a passive separator

`side_low`, `side_high`: a point before (beyond) a passive separator does not meet the driver from below (above).
`arc`: a point off the separator is an old point, or it reads the lifted path, on the sheet given by its side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N80_5FinLch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep)
open IGBlueprint.Lib.N64_7Fin (value_at value_zero)

variable {e : PlaneRay} {S : ℝ}

/-- An old point stays below a point which meets the driver one turn up. -/
theorem old_below (he : e.generated) (T : ℝ≥0) {z b : ℝ} (hb : 0 ≤ b) (hbT : b < T) (hL : ∀ u ∈ Ioc b (T : ℝ), Live (e.inward S).W T z u)
    (h2 : hgt (e.inward S).W T z b = 2 * π) {x v : ℝ} (h : e.oldPoint (S + b) (S + T) x v) : v ≤ z - (e.inward S).W T := by
  have hA := N28_1Fin.inward_allGen he S
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨g, h1, h3, h4⟩ := h
  have hne : (𝓝[Ioc b T] b).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hbT]; infer_instance
  have hs : Ioc b (T : ℝ) ⊆ Icc 0 T := fun u hu => ⟨hb.trans hu.1.le, hu.2⟩
  have hgc : ContinuousOn g (Icc (S + b) (S + T)) := fun u hu => (h4 u hu).2.continuousWithinAt
  have t1 := (hgt_cont hA T z b ⟨hb, hbT.le⟩).mono_left (nhdsWithin_mono _ hs)
  have t2 : Tendsto (fun u : ℝ => g (S + u)) (𝓝[Ioc b T] b) (𝓝 (g (S + b))) :=
    (hgc.comp (by fun_prop : Continuous fun u : ℝ => S + u).continuousOn (fun u (hu : u ∈ Icc b (T : ℝ)) =>
      ⟨by show S + b ≤ S + u; linarith [hu.1], by show S + u ≤ S + T; linarith [hu.2]⟩) b ⟨le_rfl, hbT.le⟩).mono_left
      (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hU : Continuous e.U := N28_1Fin.continuous_U he
  have t3 : Tendsto (fun u : ℝ => g (S + u) + e.U (S + u)) (𝓝[Ioc b T] b) (𝓝 (g (S + b) + e.U (S + b))) :=
    t2.add (((hU.comp (by fun_prop : Continuous fun u : ℝ => S + u)).tendsto b).mono_left nhdsWithin_le_nhds)
  have h5 := le_of_tendsto_of_tendsto t1 t3 (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hsub : Icc (S + u) (S + T) ⊆ Icc (S + b) (S + T) := Icc_subset_Icc_left (by linarith [hu.1])
    have h6 := N21_3.old_path_order (e := e) (by linarith [hu.2] : S + u ≤ S + T)
      (path_of he T z (hb.trans hu.1.le) fun r hr => hL r ⟨hu.1.trans_le hr.1, hr.2⟩)
      (fun r hr => ⟨(h4 r (hsub hr)).1, (h4 r (hsub hr)).2.mono hsub⟩)
      (by unfold pth; rw [add_sub_cancel_left, hgt_top hA]; linarith)
    unfold pth at h6
    rw [add_sub_cancel_left] at h6
    show hgt _ T z u ≤ _
    linarith)
  have h7 := (h4 (S + b) ⟨le_rfl, by linarith⟩).1.2
  rw [h2] at h5
  unfold fullTurn at h7
  linarith

/-- An old point stays above a point which meets the driver. -/
theorem old_above (he : e.generated) (T : ℝ≥0) {z b : ℝ} (hb : 0 ≤ b) (hbT : b < T) (hL : ∀ u ∈ Ioc b (T : ℝ), Live (e.inward S).W T z u)
    (h2 : hgt (e.inward S).W T z b = 0) {x v : ℝ} (h : e.oldPoint (S + b) (S + T) x v) : z - (e.inward S).W T ≤ v := by
  have hA := N28_1Fin.inward_allGen he S
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨g, h1, h3, h4⟩ := h
  have hne : (𝓝[Ioc b T] b).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hbT]; infer_instance
  have hs : Ioc b (T : ℝ) ⊆ Icc 0 T := fun u hu => ⟨hb.trans hu.1.le, hu.2⟩
  have hgc : ContinuousOn g (Icc (S + b) (S + T)) := fun u hu => (h4 u hu).2.continuousWithinAt
  have t1 := (hgt_cont hA T z b ⟨hb, hbT.le⟩).mono_left (nhdsWithin_mono _ hs)
  have t2 : Tendsto (fun u : ℝ => g (S + u)) (𝓝[Ioc b T] b) (𝓝 (g (S + b))) :=
    (hgc.comp (by fun_prop : Continuous fun u : ℝ => S + u).continuousOn (fun u (hu : u ∈ Icc b (T : ℝ)) =>
      ⟨by show S + b ≤ S + u; linarith [hu.1], by show S + u ≤ S + T; linarith [hu.2]⟩) b ⟨le_rfl, hbT.le⟩).mono_left
      (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hU : Continuous e.U := N28_1Fin.continuous_U he
  have t3 : Tendsto (fun u : ℝ => g (S + u) + e.U (S + u)) (𝓝[Ioc b T] b) (𝓝 (g (S + b) + e.U (S + b))) :=
    t2.add (((hU.comp (by fun_prop : Continuous fun u : ℝ => S + u)).tendsto b).mono_left nhdsWithin_le_nhds)
  have h5 := le_of_tendsto_of_tendsto t3 t1 (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hsub : Icc (S + u) (S + T) ⊆ Icc (S + b) (S + T) := Icc_subset_Icc_left (by linarith [hu.1])
    have h6 := N21_3.old_path_order (e := e) (by linarith [hu.2] : S + u ≤ S + T)
      (fun r hr => ⟨(h4 r (hsub hr)).1, (h4 r (hsub hr)).2.mono hsub⟩)
      (path_of he T z (hb.trans hu.1.le) fun r hr => hL r ⟨hu.1.trans_le hr.1, hr.2⟩)
      (by unfold pth; rw [add_sub_cancel_left, hgt_top hA]; linarith)
    unfold pth at h6
    rw [add_sub_cancel_left] at h6
    show _ ≤ hgt _ T z u
    linarith)
  have h7 := (h4 (S + b) ⟨le_rfl, by linarith⟩).1.1
  rw [h2] at h5
  linarith

variable (he : e.generated) {T : ℝ≥0} (hp : e.passiveTo (S + T))
include he hp

/-- **A point before a passive separator does not meet the driver one turn up.** -/
theorem side_low {y a : ℝ} (hy : y - (e.inward S).W T ∈ Ioo 0 (2 * π)) (hc : y - (e.inward S).W T < e.cut (S + T)) (hX : e.X (S + T) ∈ Icc 0 fullTurn)
    (ha : a ∈ Icc (0 : ℝ) T) (hL : ∀ u ∈ Ioc a (T : ℝ), Live (e.inward S).W T y u) (h2 : hgt (e.inward S).W T y a = 2 * π) : False := by
  have hA := N28_1Fin.inward_allGen he S
  set W := (e.inward S).W with hW
  have hft : fullTurn = 2 * π := rfl
  have hcI : e.cut (S + T) ≤ 2 * π := by unfold PlaneRay.cut; linarith [hX.1]
  have haT : a < T := lt_of_le_of_ne ha.2 fun h => by rw [h, hgt_top hA] at h2; linarith [hy.2]
  set y2 := (y + (W T + e.cut (S + T))) / 2 with hy2
  have hyy : y < y2 := by rw [hy2]; linarith
  have hy2c : y2 - W T < e.cut (S + T) := by rw [hy2]; linarith
  by_cases hall : ∀ z ∈ Icc y y2, (coverStep W a.toNNReal T z).im = 0 ∧ hgt W T z a = 2 * π
  · exact no_common he T hyy ha.2 _ hall
  push Not at hall
  obtain ⟨z, hz, hz1⟩ := hall
  have hzI : z - W T ∈ Ioo 0 (2 * π) := ⟨by linarith [hy.1, hz.1], by linarith [hz.2]⟩
  obtain ⟨b, hb, hLb, him, hb3⟩ := follow hA T hzI
  rcases lt_trichotomy b a with h | h | h
  · have h3 := hgt_le' he T hz.1 ha.1 haT hL fun u hu => hLb u ⟨h.trans hu.1, hu.2⟩
    rw [h2] at h3
    linarith [(hLb a ⟨h, haT.le⟩).2.2]
  · subst h
    have h3 := hgt_le' he T hz.1 ha.1 haT hL hLb
    rw [h2] at h3
    rcases hb3 with h4 | h4 | ⟨-, h4⟩
    · rw [h4] at h3; linarith [Real.pi_pos]
    · exact hz1 him h4
    · linarith [h4.2]
  · have hbT : b < T := lt_of_le_of_ne hb.2 fun h' => by
      rw [h', hgt_top hA] at hb3
      rcases hb3 with h4 | h4 | ⟨h4, -⟩
      · linarith [hzI.1]
      · linarith [hzI.2]
      · linarith [ha.1]
    have h3 := hgt_le' he T hz.1 hb.1 hbT (fun u hu => hL u ⟨h.trans hu.1, hu.2⟩) hLb
    have h5 := (hL b ⟨h, hb.2⟩).2.1
    have h6 : hgt W T z b = 2 * π := by
      rcases hb3 with h4 | h4 | ⟨h4, -⟩
      · linarith
      · exact h4
      · linarith [ha.1]
    have h7 := (hp.2 (S + b) (S + T) (by linarith) le_rfl ⟨_, _, old_of he T y hb.1 fun u hu => hL u ⟨h.trans_le hu.1, hu.2⟩⟩).1
    have h8 := closure_minimal (t := Iic (z - W T)) (by rintro v ⟨x, hx⟩; exact old_below he T hb.1 hbT hLb h6 hx) isClosed_Iic h7
    linarith [mem_Iic.1 h8, hz.2]

/-- **A point beyond a passive separator does not meet the driver from above.** -/
theorem side_high {y a : ℝ} (hy : y - (e.inward S).W T ∈ Ioo 0 (2 * π)) (hc : e.cut (S + T) < y - (e.inward S).W T) (hX : e.X (S + T) ∈ Icc 0 fullTurn)
    (ha : a ∈ Icc (0 : ℝ) T) (hL : ∀ u ∈ Ioc a (T : ℝ), Live (e.inward S).W T y u) (h2 : hgt (e.inward S).W T y a = 0) : False := by
  have hA := N28_1Fin.inward_allGen he S
  set W := (e.inward S).W with hW
  have hft : fullTurn = 2 * π := rfl
  have hcI : 0 ≤ e.cut (S + T) := by unfold PlaneRay.cut; linarith [hX.2]
  have haT : a < T := lt_of_le_of_ne ha.2 fun h => by rw [h, hgt_top hA] at h2; linarith [hy.1]
  set y2 := (y + (W T + e.cut (S + T))) / 2 with hy2
  have hyy : y2 < y := by rw [hy2]; linarith
  have hy2c : e.cut (S + T) < y2 - W T := by rw [hy2]; linarith
  by_cases hall : ∀ z ∈ Icc y2 y, (coverStep W a.toNNReal T z).im = 0 ∧ hgt W T z a = 0
  · exact no_common he T hyy ha.2 _ hall
  push Not at hall
  obtain ⟨z, hz, hz1⟩ := hall
  have hzI : z - W T ∈ Ioo 0 (2 * π) := ⟨by linarith [hz.1], by linarith [hz.2, hy.2]⟩
  obtain ⟨b, hb, hLb, him, hb3⟩ := follow hA T hzI
  rcases lt_trichotomy b a with h | h | h
  · have h3 := hgt_le' he T hz.2 ha.1 haT (fun u hu => hLb u ⟨h.trans hu.1, hu.2⟩) hL
    rw [h2] at h3
    linarith [(hLb a ⟨h, haT.le⟩).2.1]
  · subst h
    have h3 := hgt_le' he T hz.2 ha.1 haT hLb hL
    rw [h2] at h3
    rcases hb3 with h4 | h4 | ⟨-, h4⟩
    · exact hz1 him h4
    · rw [h4] at h3; linarith [Real.pi_pos]
    · linarith [h4.1]
  · have hbT : b < T := lt_of_le_of_ne hb.2 fun h' => by
      rw [h', hgt_top hA] at hb3
      rcases hb3 with h4 | h4 | ⟨h4, -⟩
      · linarith [hzI.1]
      · linarith [hzI.2]
      · linarith [ha.1]
    have h3 := hgt_le' he T hz.2 hb.1 hbT hLb (fun u hu => hL u ⟨h.trans hu.1, hu.2⟩)
    have h5 := (hL b ⟨h, hb.2⟩).2.2
    have h6 : hgt W T z b = 0 := by
      rcases hb3 with h4 | h4 | ⟨h4, -⟩
      · exact h4
      · linarith
      · linarith [ha.1]
    have h7 := (hp.2 (S + b) (S + T) (by linarith) le_rfl ⟨_, _, old_of he T y hb.1 fun u hu => hL u ⟨h.trans_le hu.1, hu.2⟩⟩).1
    have h8 := closure_minimal (t := Ici (z - W T)) (by rintro v ⟨x, hx⟩; exact old_above he T hb.1 hbT hLb h6 hx) isClosed_Ici h7
    linarith [mem_Ici.1 h8, hz.1]

/-- **The reading of a boundary point off the separator.** -/
theorem arc {y : ℝ} (hy : y - (e.inward S).W T ∈ Ioo 0 (2 * π)) (hc : y - (e.inward S).W T ≠ e.cut (S + T)) (hX : e.X (S + T) ∈ Icc 0 fullTurn) :
    (∃ x ∈ Ioo 0 (2 * π), e.oldPoint S (S + T) x (y - (e.inward S).W T) ∧ radialCoverInv (e.inward S).W T y = ((e.w S + x : ℝ) : ℂ)) ∨
    (y - (e.inward S).W T < e.cut (S + T) ∧ ∃ a ≤ T, radialCoverInv (e.inward S).W T y = radialCoverTip (e.inward S).W a) ∨
    (e.cut (S + T) < y - (e.inward S).W T ∧ ∃ a ≤ T, radialCoverInv (e.inward S).W T y = radialCoverTip (e.inward S).W a + 2 * π) := by
  have hA := N28_1Fin.inward_allGen he S
  set W := (e.inward S).W with hW
  obtain ⟨a, ha, hL, him, h3⟩ := follow hA T hy
  have haT : a.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ha.2
  have hv := value_at hA ha.2 him
  have hre : (coverStep W a.toNNReal T y).re = W a.toNNReal + hgt W T y a := by unfold hgt; ring
  rw [hre] at hv
  rcases h3 with h | h | ⟨h0, h⟩
  · refine Or.inr (Or.inl ⟨lt_of_le_of_ne (not_lt.1 fun h' => side_high he hp hy h' hX ha hL h) hc, _, haT, ?_⟩)
    rw [hv, h, add_zero]; rfl
  · refine Or.inr (Or.inr ⟨lt_of_le_of_ne (not_lt.1 fun h' => side_low he hp hy h' hX ha hL h) hc.symm, _, haT, ?_⟩)
    have hd := (radialCoverInv_spec hA.cont (hA.gen0 a.toNNReal)).2.2.2.2.2.2 (W a.toNNReal : ℂ) 1
    rw [hv, h, show ((W a.toNNReal + 2 * π : ℝ) : ℂ) = (W a.toNNReal : ℂ) + 2 * π * ((1 : ℤ) : ℂ) by push_cast; ring, hd]
    push_cast; rw [mul_one]; rfl
  · subst h0
    refine Or.inl ⟨hgt W T y 0, h, ?_, ?_⟩
    · have := old_of (S := S) he T y le_rfl fun u hu => by
        rcases hu.1.eq_or_lt with h5 | h5
        · rw [← h5]; exact ⟨him, h⟩
        · exact hL u ⟨h5, hu.2⟩
      rwa [add_zero] at this
    · rw [hv, Real.toNNReal_zero, value_zero hA]
      have := N28_1Fin.inward_W0 e S
      rw [← hW] at this; rw [this]

end IGBlueprint.Lib.N80_5FinLch
