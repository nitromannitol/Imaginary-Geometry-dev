import IGBlueprint.Lib.N60_4FinAsm

/-!
# Node 72.0: the bands of late cuts

`X` is a path in the disc with a band `Z`, and `W` is a band of the cut of `X` at a late time `σ`. `tail_late`: a tail of a walk of `Z` is a tail of the walk of `W`.
`same_late`: the walks agree at the points visited before `t`. `disk_late`: so do the disks. `last_late`: the disk of `Z` which ends at the end of `X` becomes
the last disk of `W`, or there is a late cut time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Lat

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_mono prefix_first first_run prec_iff contact_on edge_free)

variable {X : Curve} {Z W : BankPair} {K t σ : ℝ}

/-- **Tails.** -/
theorem tail_late (hF : Fresh K X) (hZ : Z.bandLaw K X) (s : Side) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ σ₀ ∈ Ico (0 : ℝ) 1, ∀ σ ∈ Ioo σ₀ 1, ∀ W : BankPair, W.bandLaw K (X.part 0 σ) → ((Z s).part θ 1).suffixOf (W s) := by
  have hAs : (Z s).Simple := (hZ.1.1 s).1
  have hfin : X.finish ∉ (Z s).run '' Icc θ 1 := by
    rintro ⟨v, hv, e⟩
    have := hAs ⟨hθ.1.le.trans hv.1, hv.2⟩ mem0 (e.trans (hZ.1.1 s).2.1.symm)
    linarith [hv.1, hθ.1]
  have hTc : IsClosed ((Z s).run '' Icc θ 1) := (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  obtain ⟨B, hB, hBc, hBs⟩ := exists_mem_nhds_isClosed_subset (hTc.isOpen_compl.mem_nhds hfin)
  obtain ⟨O, hOB, hO, hfO⟩ := mem_nhds_iff.1 hB
  obtain ⟨σ₀, hσ₀, hrun, hfill⟩ := fillStep K X hF O hO hfO
  refine ⟨σ₀, hσ₀, fun σ hσ W hW => ?_⟩
  have hs0 : (0 : ℝ) ≤ σ := hσ₀.1.trans hσ.1.le
  have hYtr : (X.part 0 σ).trace = X.run '' Icc 0 σ := cut_trace X ⟨hs0, hσ.2.le⟩
  have hYX : (X.part 0 σ).trace ⊆ X.trace := by rw [hYtr]; exact image_mono (Icc_subset_Icc_right hσ.2.le)
  have hf1 := hfill _ hσ ⟨_, hW⟩ 1 ⟨hσ.2.le, le_rfl⟩
  rw [part_all] at hf1
  have hf2 : planarFill (X.part 0 σ).trace ⊆ planarFill X.trace := fill_mono hYX
  have hd1 : X.trace \ B = (X.part 0 σ).trace \ B := by
    refine Subset.antisymm ?_ (sdiff_subset_sdiff_left hYX)
    rintro _ ⟨⟨v, hv, rfl⟩, hvB⟩
    refine ⟨?_, hvB⟩
    rw [hYtr]
    exact ⟨v, ⟨hv.1, not_lt.1 fun hlt => hvB (hOB (hrun ⟨v, ⟨(hσ.1.trans hlt).le, hv.2⟩, rfl⟩))⟩, rfl⟩
  have hd2 : planarFill X.trace \ B = planarFill (X.part 0 σ).trace \ B :=
    Subset.antisymm (fun x hx => ⟨hf1 ⟨hx.1, fun hxO => hx.2 (hOB hxO)⟩, hx.2⟩) (sdiff_subset_sdiff_left hf2)
  exact tailStep K X _ _ _ B hF.start hF.sub ⟨_, ⟨hs0, hσ.2.le⟩, rfl⟩ hZ hW hBc hd1 hd2
    (by rw [cut_finish X ⟨hs0, hσ.2.le⟩]; exact hOB (hrun ⟨_, ⟨hσ.1.le, hσ.2.le⟩, rfl⟩)) s θ hθ fun r hr hrB => hBs hrB ⟨r, hr, rfl⟩

theorem bk_of (hZ : Z.bandLaw K X) : Bk X Z := ⟨fun s => (hZ.1.1 s).1, hZ.1.2.2.2.2.2.2.1⟩

theorem bk_cut (h0 : 0 < σ) (h1 : σ ≤ 1) (hW : W.bandLaw K (X.part 0 σ)) : Bk X W := by
  have hb := hW.1.2.2.2.2.2.2.1
  refine ⟨fun s => (hW.1.1 s).1, fun s => ⟨fun z hz => (prefix_first ⟨h0.le, h1⟩ ((hb s).1 hz)).1, fun x hx y hy => ?_⟩⟩
  rw [walk_prec h0 h1 hW hx hy]
  exact ⟨fun h => ⟨(prefix_first ⟨h0.le, h1⟩ ((hb s).1 hy)).1, (prefix_first ⟨h0.le, h1⟩ ((hb s).1 hx)).1, h⟩, fun h => h.2.2⟩

/-- **The walks agree at the points visited early.** -/
theorem same_side (hF : Fresh K X) (hZ : Z.bandLaw K X) (ht : t < 1) (s : Side) : ∃ σ₀ ∈ Ico (0 : ℝ) 1, ∀ σ ∈ Ioo σ₀ 1, ∀ W : BankPair,
    W.bandLaw K (X.part 0 σ) → ∀ z ∈ X.trace, ft X z ≤ t → (z ∈ (W s).trace ↔ z ∈ (Z s).trace) := by
  have hb := bk_of hZ
  -- a point of the walk which is visited after `t`
  obtain ⟨θ, hθ, hθt⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1, t < ft X ((Z s).run θ) := by
    have hcl : IsClosed (X.run '' Icc 0 t) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
    have h0 : (Z s).run 0 ∈ (X.run '' Icc 0 t)ᶜ := by
      rintro ⟨r, hr, e⟩; exact hF.ne hr.1 (hr.2.trans_lt ht) (e.trans (hZ.1.1 s).2.1)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hcl.isOpen_compl.preimage (N17_2Window.continuous_run (Z s))) 0 h0
    have h1 : min (ε / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
    refine ⟨_, h1, not_le.1 fun h => ?_⟩
    refine hball (show _ ∈ ball (0 : ℝ) ε from ?_) ((in_run (hb.sub (run_mem _ (Ioo_subset_Icc_self h1)))).1 h)
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h1.1.le]
    linarith [min_le_left (ε / 2) (1 / 2)]
  have hθI := Ioo_subset_Icc_self hθ
  obtain ⟨σ₀, h0, h⟩ := tail_late hF hZ s hθ
  refine ⟨σ₀, h0, fun σ hσ W hW z hz hzt => ?_⟩
  obtain ⟨p, hp, e⟩ := h σ hσ W hW
  have hbW := bk_cut (h0.1.trans_lt hσ.1) hσ.2.le hW
  have htr : (W s).run '' Icc p 1 = (Z s).run '' Icc θ 1 := by
    rw [← N15_1.trace_part _ hp.1 hp.2 le_rfl, ← N15_1.trace_part _ hθI.1 hθI.2 le_rfl, e]
  have hst : (W s).run p = (Z s).run θ := by
    have := congrArg Curve.start e
    rwa [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at this
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h2 : p ≤ r := by
      refine (prec_iff (hbW.simple s) hp hr).1 ((hbW.prec (run_mem _ hp) (run_mem _ hr)).2 ?_)
      rw [hst]; exact hzt.trans hθt.le
    have : (W s).run r ∈ (Z s).run '' Icc θ 1 := htr ▸ ⟨r, ⟨h2, hr.2⟩, rfl⟩
    exact image_mono (Icc_subset_Icc_left hθI.1) this
  · rintro ⟨r, hr, rfl⟩
    have h2 : θ ≤ r := (prec_iff (hb.simple s) hθI hr).1 ((hb.prec (run_mem _ hθI) (run_mem _ hr)).2 (hzt.trans hθt.le))
    have : (Z s).run r ∈ (W s).run '' Icc p 1 := htr ▸ ⟨r, ⟨h2, hr.2⟩, rfl⟩
    exact image_mono (Icc_subset_Icc_left hp.1) this

theorem same_late (hF : Fresh K X) (hZ : Z.bandLaw K X) (ht : t < 1) : ∃ σ₀ ∈ Ico (0 : ℝ) 1, t ≤ σ₀ ∧ ∀ σ ∈ Ioo σ₀ 1, ∀ W : BankPair,
    W.bandLaw K (X.part 0 σ) → ∀ s, ∀ z ∈ X.trace, ft X z ≤ t → (z ∈ (W s).trace ↔ z ∈ (Z s).trace) := by
  obtain ⟨σ₁, h1, h1'⟩ := same_side hF hZ ht .left
  obtain ⟨σ₂, h2, h2'⟩ := same_side hF hZ ht .right
  refine ⟨max t (max σ₁ σ₂), ⟨h1.1.trans ((le_max_left _ _).trans (le_max_right _ _)), max_lt ht (max_lt h1.2 h2.2)⟩, le_max_left _ _, fun σ hσ W hW s => ?_⟩
  have h3 := (le_max_right _ _).trans_lt hσ.1
  cases s
  · exact h1' σ ⟨(le_max_left _ _).trans_lt h3, hσ.2⟩ W hW
  · exact h2' σ ⟨(le_max_right _ _).trans_lt h3, hσ.2⟩ W hW

/-- A contact is visited once. -/
theorem once {Y : Curve} (hW : W.ordered Y) {q : Sph} (hq : q ∈ W.contacts) {a b : ℝ} (ha : a ∈ Y.times q) (hb : b ∈ Y.times q) : a = b := by
  obtain ⟨u, hu⟩ := encard_eq_one.1 (hW.2.2.2.2.2.2.2.2.1 q hq)
  rw [hu] at ha hb
  exact ha.trans hb.symm

theorem end_con (hW : W.bandLaw K (X.part 0 σ)) : (X.part 0 σ).finish ∈ W.contacts := by
  constructor <;> [rw [← (hW.1.1 .left).2.1]; rw [← (hW.1.1 .right).2.1]] <;> exact run_mem _ mem0

/-- The end of the cut is visited once. -/
theorem end_time (h0 : 0 < σ) (h1 : σ ≤ 1) (hW : W.bandLaw K (X.part 0 σ)) : ft X (X.run σ) = σ := by
  have hI : σ ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1⟩
  have h2 : (X.part 0 σ).finish ∈ (X.part 0 σ).trace := ⟨1, mem1, rfl⟩
  have h3 := (prefix_first hI h2).2
  rw [once hW.1 (end_con hW) (a := (X.part 0 σ).firstTime {(X.part 0 σ).finish}) (b := 1) ⟨ft_mem _ _, first_run h2⟩ ⟨mem1, rfl⟩, mul_one,
    cut_finish X hI] at h3
  exact h3

/-- **A contact is a cut time.** -/
theorem contact_cut (h0 : 0 < σ) (h1 : σ ≤ 1) (hW : W.bandLaw K (X.part 0 σ)) {q : Sph} (hq : q ∈ W.contacts) {a b : ℝ} (ha : a ∈ Ico 0 (ft X q))
    (hb : b ∈ Ioc (ft X q) σ) : X.run a ≠ X.run b := by
  intro e
  set Y := X.part 0 σ with hY
  have hI : σ ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1⟩
  have hbW := bk_cut h0 h1 hW
  have hb0 : 0 ≤ b := (ft_mem X q).1.trans hb.1.le
  have ha1 : a ≤ σ := ha.2.le.trans (hb.1.le.trans hb.2)
  have hr : ∀ c, 0 ≤ c → c ≤ σ → c / σ ∈ Icc (0 : ℝ) 1 ∧ Y.run (c / σ) = X.run c := fun c c0 c1 => by
    have hc : c / σ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 c1⟩
    exact ⟨hc, by rw [hY, N17_1Fin.part_run X hI hc, mul_div_cancel₀ _ h0.ne']⟩
  obtain ⟨a1, a2⟩ := hr a ha.1 ha1
  obtain ⟨b1, b2⟩ := hr b hb0 hb.2
  have mb : b / σ ∈ Y.times (Y.run (a / σ)) := ⟨b1, by rw [a2, b2, e]⟩
  have ma : a / σ ∈ Y.times (Y.run (a / σ)) := ⟨a1, rfl⟩
  have hlt : a / σ < b / σ := div_lt_div_of_pos_right (ha.2.trans hb.1) h0
  by_cases hz : Y.run (a / σ) ∈ W.contacts
  · exact hlt.ne (once hW.1 hz ma mb)
  obtain ⟨C, ⟨hC, -, hCt⟩, -⟩ := hW.1.2.2.2.2.2.2.2.2.2.1 _ ⟨run_mem _ a1, hz⟩
  have k1 := (hCt ma).1
  have k2 := (hCt mb).2
  have f1 := (prefix_first hI (hW.1.2.2.2.2.2.2.1 .left |>.1 hC.1.1)).2
  have f2 := (prefix_first hI (hW.1.2.2.2.2.2.2.1 .left |>.1 hC.2.1.1)).2
  have k3 : ft X C.enter ≤ a := by
    rw [show ft X C.enter = _ from f1, mul_comm]; exact (le_div_iff₀ h0).1 k1
  have k4 : b ≤ ft X C.leave := by
    rw [show ft X C.leave = _ from f2, mul_comm]; exact (div_le_iff₀ h0).1 k2
  exact absurd (hbW.free hC hq (k3.trans_lt ha.2)) (not_le.2 (hb.1.trans_le k4))

/-- **The end of a late cut is off the disks with an early exit.** -/
theorem end_off (hF : Fresh K X) (h0 : 0 < σ) (h1 : σ < 1) (hW : W.bandLaw K (X.part 0 σ)) {C : Chamber} (hC : C ∈ W.disks) (hl : ft X C.leave < σ) :
    X.run σ ∉ closure C.U := by
  intro h
  have hI : σ ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  by_cases hU : X.run σ ∈ C.U
  · exact not_inside hF h0.le h1 ⟨le_rfl, h1.le⟩ (disk_interior hW hC hU)
  have h2 : X.run σ ∈ frontier C.U := by rw [(disk_open hC).frontier_eq]; exact ⟨h, hU⟩
  have hc := (hW.1.2.2.2.2.2.1.1 C hC).2
  have h3 : X.run σ ∈ ((X.part 0 σ).between C.enter C.leave).trace := hc.2.2.2.2 h2
  rw [N47_2Fin.trace_between ⟨hc.1, hc.2.1, hc.2.2.1.le⟩] at h3
  obtain ⟨u, hu, e⟩ := h3
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨(ft_mem _ _).1.trans hu.1, hu.2.trans (ft_mem _ _).2⟩
  rw [N17_1Fin.part_run X hI hu1] at e
  have f2 : ft X C.leave = σ * (X.part 0 σ).firstTime {C.leave} := (prefix_first hI hc.2.1).2
  have h4 : ft X (X.run σ) ≤ σ * u := (in_run (run_mem X hI)).2 ⟨σ * u, ⟨mul_nonneg h0.le hu1.1, le_rfl⟩, e⟩
  rw [end_time h0 h1.le hW] at h4
  exact absurd (h4.trans ((mul_le_mul_of_nonneg_left hu.2 h0.le).trans_eq f2.symm)) (not_le.2 hl)

/-- **The last disk.** -/
theorem last_late (hF : Fresh K X) (hZ : Z.bandLaw K X) {C : Chamber} (hC : C ∈ Z.disks) (hl : C.leave = X.finish) (ht : t < 1) :
    ∃ σ₀ ∈ Ico (0 : ℝ) 1, ∀ σ ∈ Ioo σ₀ 1, ∀ W : BankPair, W.bandLaw K (X.part 0 σ) → ∃ E ∈ W.disks, E.enter = C.enter ∧
      (E.leave = X.run σ ∨ ∃ q ∈ Ioo t σ, ∀ a ∈ Ico 0 q, ∀ b ∈ Ioc q σ, X.run a ≠ X.run b) := by
  have hb := bk_of hZ
  have hl1 : ft X C.leave = 1 := by rw [hl]; exact first_end hF
  have hfree : ∀ w ∈ Z.contacts, ft X w < 1 → ft X w ≤ ft X C.enter := fun w hw hw1 => by
    by_contra h
    exact (hb.free hC hw (not_le.1 h)).not_gt (hl1 ▸ hw1)
  set z := (Z.across C .left).run (1 / 2) with hzd
  obtain ⟨z1, z2, z3⟩ := (hb.mem_edge (s := .left) (z := z) hC).1 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [hl1] at z3
  obtain ⟨σ₀, h0, htσ, h⟩ := same_late hF hZ (max_lt ht z3)
  refine ⟨σ₀, h0, fun σ hσ W hW => ?_⟩
  have hs0 : 0 < σ := h0.1.trans_lt hσ.1
  have hbW := bk_cut hs0 hσ.2.le hW
  have hcon : ∀ w ∈ X.trace, ft X w ≤ max t (ft X z) → (w ∈ W.contacts ↔ w ∈ Z.contacts) := fun w hw hwt =>
    and_congr (h σ hσ W hW .left w hw hwt) (h σ hσ W hW .right w hw hwt)
  have hzW : z ∈ (W .left).trace := (h σ hσ W hW .left z (hb.sub z1) (le_max_right _ _)).2 z1
  have hzc : z ∉ W.contacts := fun h3 => (hfree z ((hcon z (hb.sub z1) (le_max_right _ _)).1 h3) z3).not_gt z2
  have heW : C.enter ∈ W.contacts := (hcon _ (hb.sub hC.1.1) (z2.le.trans (le_max_right _ _))).2 hC.1
  obtain ⟨D, ⟨hD, hzD⟩, -⟩ := hW.1.2.2.2.1 .left z ⟨hzW, hzc⟩
  obtain ⟨-, d1, d2⟩ := (hbW.mem_edge hD).1 hzD
  have hDe : D.enter ∈ Z.contacts := (hcon _ (hbW.sub hD.1.1) (d1.le.trans (le_max_right _ _))).1 hD.1
  have he : D.enter = C.enter := by
    refine ft_inj (hbW.sub hD.1.1) (hb.sub hC.1.1) (le_antisymm (hfree _ hDe (d1.trans z3)) ?_)
    by_contra h3
    exact (hbW.free hD heW (not_le.1 h3)).not_gt (z2.trans d2)
  refine ⟨D, hD, he, or_iff_not_imp_left.2 fun hne => ⟨ft X D.leave, ⟨?_, ?_⟩, fun a ha b hb' => contact_cut hs0 hσ.2.le hW hD.2.1 ha hb'⟩⟩
  · by_contra h3
    have h4 := (hcon _ (hbW.sub hD.2.1.1) ((not_lt.1 h3).trans (le_max_left _ _))).1 hD.2.1
    exact (hfree _ h4 ((not_lt.1 h3).trans_lt ht)).not_gt (z2.trans d2)
  · have h3 : ft X D.leave ≤ σ := (in_run (hbW.sub hD.2.1.1)).2 (walk_sub ⟨hs0.le, hσ.2.le⟩ hW .left hD.2.1.1)
    refine h3.lt_of_ne fun e => hne ?_
    rw [← first_run (hbW.sub hD.2.1.1)]; exact congrArg X.run e

end IGBlueprint.Lib.N72_0Fin.Lat
