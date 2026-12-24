import IGBlueprint.Lib.N69_2FinBnkSit
import IGBlueprint.Lib.N69_2FinBnkGrm
import IGBlueprint.Lib.N65_4FinIGo
import IGBlueprint.Lib.N65_4FinIStp
import IGBlueprint.Lib.N65_4FinJ1

/-!
# Node 69.2, `BankStep`: the walks of the copies run along listed rays

`germ_all`: at each inner time at which the outward image of a walk of a copy is in the open half-plane, it has the germ of a listed ray of the outward field, except on the right
bank of the first copy for the right walk (there the walk follows the line).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_3Fin (toO toO_cont toO_maps)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

variable {K : ℝ} {w : Word} {a : Arrival} {i : ℕ} {s : Side} {z : ℕ → ℂ} {g : HField} {E : Set (Word × (Stage × HField))} {t y : ℝ}

/-- The facts about one field used for the walks of the copies. -/
structure LowGood (E : Set (Word × (Stage × HField))) (K : ℝ) (w : Word) (z : ℕ → ℂ) (a : Arrival) (g : HField) : Prop where
  narrow : narrow K
  dense : ∀ j, z j ∈ H
  good : GoodE E
  ek : a.k = dual K
  eθ : a.θ = Side.right.θ
  eb : a.b = w.outerSteps K
  eh : a.h = centeredOut (dual K) g
  ray : N65_4Fin.RayGood K w z g
  slit : N62_7Fin.Slit a.stem a.z a.x a.port a.seam
  wlk : N62_2Fin.Wlk a.z a.ray a.stem (realPt a.x)
  stage : LowStage E K a
  near : LowNear K a
  hold : StemHold E K w z a.z g
  tri : ∀ i ≤ a.index.natAbs, N47_2Fin.Wal.Tri (wlkV K a i .left) (wlkV K a i .right) (chdV a i K)
  germ : ∀ i ≤ a.index.natAbs, ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, (wlkV K a i s).run t ∈ half → GermV K w z g a i s t

theorem LowGood.simple (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (s : Side) : (wlkV K a i s).Simple := by
  cases s; exacts [(h.tri i hi).sL, (h.tri i hi).sR]

theorem LowGood.chord (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (s : Side) : halfChord (wlkV K a i s) := by
  cases s; exacts [(h.tri i hi).hL, (h.tri i hi).hR]

theorem real_out (y : ℝ) : realPt y ∉ half := fun ⟨p, hp, e⟩ => by
  have e1 : p = (y : ℂ) := OnePoint.coe_injective e
  rw [e1] at hp
  have hp : 0 < ((y : ℝ) : ℂ).im := hp
  simp at hp

/-- The slit chart sends only points between the ports to the half-plane. -/
theorem hyd_mid (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) {v : ℝ} (h : a.stem.hydroChart (realPt v) ∈ half) : v ∈ Ioo (a.port .left) (a.port .right) := by
  by_contra hn
  by_cases hI : v ∈ Icc (a.port .left) (a.port .right)
  · have : v = a.port .left ∨ v = a.port .right := by
      by_contra h2
      push Not at h2
      exact hn ⟨hI.1.lt_of_ne h2.1.symm, hI.2.lt_of_ne h2.2⟩
    rw [(hz.corner v).2 this] at h
    exact real_out _ h
  · obtain ⟨y, -, hy⟩ := (N62_7Fin.geomStep _ _ _ _ _ hz).2.1 v hI
    rw [hy] at h
    exact real_out _ h

/-- **A real point of a walk with image in the half-plane** is on the far bank. -/
theorem LowGood.far (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (hy0 : y ≠ 0) (hp : realPt y ∈ (wlkV K a i s).trace) (hh : toO a i (realPt y) ∈ half) : FarAt a i y := by
  have hz := h.slit
  have hg := gap_ne (i := i) hz.mid
  have hf : fin a i y := by
    by_contra hn
    rw [show toO a i (realPt y) = a.stem.hydroChart (Rm a i (realPt y)) from rfl, Rm_real_pole hn, hz.f_pole] at hh
    exact N47_2Fin.pole_not_image hh
  have e : toO a i (realPt y) = a.stem.hydroChart (realPt (imR a i y)) := by
    rw [show toO a i (realPt y) = a.stem.hydroChart (Rm a i (realPt y)) from rfl, Rm_real hf]
  have hm := hyd_mid hz (e ▸ hh)
  have hsrc : 0 < i → srcV a i ≠ imR a i y := fun h0 e1 => by
    have : srcV a i = a.port .left ∨ srcV a i = a.port .right := by
      unfold srcV; rw [ite_eq_right h0.ne']; split_ifs; exacts [.inr rfl, .inl rfl]
    rw [e1] at this
    rcases this with h1 | h1
    · exact hm.1.ne' h1
    · exact hm.2.ne h1
  have hfar : 0 < i → imR a i y ∉ uIcc a.seam (srcV a i) := fun h0 hu =>
    hsrc h0 (h.near i hi h0 s _ hu _ hp (Rm_real hf)).symm
  refine ⟨hf, hm, hfar, fun e1 => ?_⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · have e2 : srcV a i = a.seam := by unfold srcV; rw [ite_eq_left h0]
    rcases im_eq hg hz.mid hi hf hm with h1 | h1
    · rw [e1, e2, sub_self, mul_zero] at h1; exact lt_irrefl _ h1
    · exact hy0 h1.2
  · exact hfar h0 (e1 ▸ left_mem_uIcc)

/-- **The contact**: the side, the far bank, and the stage. -/
theorem LowGood.contact (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : toO a i ((wlkV K a i s).run t) ∈ half)
    (hn : (wlkV K a i s).run t ∉ half) (hex : ∀ y : ℝ, (wlkV K a i s).run t = realPt y → ¬ (i = 0 ∧ s = .right ∧ 0 < y)) :
    ∃ y σ, y ∈ Side.ray σ ∧ (wlkV K a i s).run t = realPt y ∧ FarAt a i y ∧ Stage0 E (dual K) s σ (ofV a i) (wlkV K a i s) t y := by
  have hfl := N47_2Fin.dual_flowing h.narrow.1
  have hsim := h.simple hi s
  have hc := h.chord hi s
  have htI := Ioo_subset_Icc_self ht
  have hmem : (wlkV K a i s).run t ∈ (wlkV K a i s).trace := mem_image_of_mem _ htI
  rcases N7_3Fin.closed_cases (hc.2.2 hmem) with h1 | h1 | ⟨y, hy⟩
  · exact absurd h1 hn
  · exact absurd (hsim htI ⟨zero_le_one, le_rfl⟩ (h1.trans hc.2.1.symm)) ht.2.ne
  have hy0 : y ≠ 0 := fun e => by
    rw [e] at hy
    exact ht.1.ne' (hsim htI ⟨le_rfl, zero_le_one⟩ (hy.trans hc.1.symm))
  have hF := h.far hi hy0 (hy ▸ hmem) (hy ▸ hh)
  obtain ⟨σ, h2, h3, h4, h5, -⟩ := far_loc h.slit hi hF
  have hex' : ¬ (i = 0 ∧ s = .right ∧ σ = .right) := fun ⟨e1, e2, e3⟩ => hex y hy ⟨e1, e2, by
    rw [e3] at h2; have h2 : 0 < (1 : ℝ) * y := h2; linarith⟩
  have h6 := far_read (h.ek ▸ hfl) h.eθ h.slit hi hF h3 h5 h4 hex'
  obtain ⟨h7, h8⟩ := far_clean h.slit (h.eb ▸ N47_2Fin.outerSteps_valid K w) hi hF
  refine ⟨y, σ, h2, hy, hF, (h.stage i hi s σ t ht y h2 hy h7).resolve_right fun h9 => ?_⟩
  unfold Steps.reading at h9 h6
  rw [h8] at h9
  rw [h.ek] at h6
  linarith

theorem LowGood.img_cts (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (ht : t ∈ Ioo (0 : ℝ) 1) : ContinuousAt (fun x => toO a i ((wlkV K a i s).run x)) t := by
  have hg := gap_ne (i := i) h.slit.mid
  refine ((toO_cont h.slit hg).comp (s := Icc 0 1) (N17_2Window.continuous_run _).continuousOn fun x hx => ?_).continuousAt (Icc_mem_nhds ht.1 ht.2)
  exact (h.chord hi s).2.2 (mem_image_of_mem _ hx)

theorem LowGood.img_near (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : toO a i ((wlkV K a i s).run t) ∈ half) :
    ∀ᶠ x in 𝓝 t, toO a i ((wlkV K a i s).run x) ∈ half :=
  (h.img_cts hi ht).preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hh)

theorem LowGood.val_cts (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : toO a i ((wlkV K a i s).run t) ∈ half) :
    ContinuousAt (fun x => value (toO a i ((wlkV K a i s).run x))) t :=
  ContinuousAt.comp (f := fun x => toO a i ((wlkV K a i s).run x))
    (N4_5.continuousAt_value (by rw [← N67_1Fin.pt_val hh]; exact OnePoint.coe_ne_infty _)) (h.img_cts hi ht)

theorem LowGood.loc (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : toO a i ((wlkV K a i s).run t) ∈ half)
    {O : Set ℝ} (hO : O ∈ 𝓝 t) (hj : InjOn (fun x => value (toO a i ((wlkV K a i s).run x))) O) : LocArc (fun x => value (toO a i ((wlkV K a i s).run x))) t := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem hO (inter_mem (h.img_near hi ht hh) (Ioo_mem_nhds ht.1 ht.2)))
  rw [Real.ball_eq_Ioo] at h1
  have h2 : Icc (t - ε / 2) (t + ε / 2) ⊆ Ioo (t - ε) (t + ε) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨ε / 2, by linarith, fun x hx => (h.val_cts hi (h1 (h2 hx)).2.2 (h1 (h2 hx)).2.1).continuousWithinAt, hj.mono fun x hx => (h1 (h2 hx)).1⟩

theorem LowGood.loc_in (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : (wlkV K a i s).run t ∈ half) :
    LocArc (fun x => value (toO a i ((wlkV K a i s).run x))) t := by
  have hg := gap_ne (i := i) h.slit.mid
  refine h.loc hi ht (toO_half h.slit hg hh) (inter_mem (N67_1Fin.near_half hh) (Icc_mem_nhds ht.1 ht.2)) ?_
  rintro x ⟨h1, h2⟩ x' ⟨h1', h2'⟩ e
  refine h.simple hi s h2 h2' (toO_inj h.slit hg h1 h1' ?_)
  rw [← N67_1Fin.pt_val (toO_half h.slit hg h1), ← N67_1Fin.pt_val (toO_half h.slit hg h1')]; exact congrArg pt e

/-- **The walks run along listed rays.** -/
theorem LowGood.germ_all (h : LowGood E K w z a g) (hi : i ≤ a.index.natAbs) (ht : t ∈ Ioo (0 : ℝ) 1) (hh : toO a i ((wlkV K a i s).run t) ∈ half)
    (hex : ∀ y : ℝ, (wlkV K a i s).run t = realPt y → ¬ (i = 0 ∧ s = .right ∧ 0 < y)) : GermV K w z g a i s t := by
  by_cases hn : (wlkV K a i s).run t ∈ half
  · exact h.germ i hi s t ht hn
  obtain ⟨y, σ, h1, h2, h3, h4⟩ := h.contact hi ht hh hn hex
  -- the times near `t`
  have h5 : ∀ᶠ x in 𝓝 t, 0 < y * (value ((wlkV K a i s).run x)).re := by
    have h6 : ContinuousAt (fun x => y * (value ((wlkV K a i s).run x)).re) t := by
      refine continuousAt_const.mul (Complex.continuous_re.continuousAt.comp ?_)
      exact ContinuousAt.comp (f := (wlkV K a i s).run) (N4_5.continuousAt_value (by rw [h2]; exact OnePoint.coe_ne_infty _)) (N17_2Window.continuous_run _).continuousAt
    refine h6.eventually (lt_mem_nhds ?_)
    show 0 < y * (value ((wlkV K a i s).run t)).re
    rw [h2]
    show 0 < y * y
    have : y ≠ 0 := fun e => by rw [e] at h1; have h1 : 0 < σ.sign * 0 := h1; simp at h1
    exact mul_self_pos.2 this
  obtain ⟨ε, hε, h6⟩ := Metric.mem_nhds_iff.1 (inter_mem h5 (inter_mem (h.img_near hi ht hh) (Ioo_mem_nhds ht.1 ht.2)))
  rw [Real.ball_eq_Ioo] at h6
  obtain ⟨c, hc, hch⟩ := stage_up h.good h4 (c := t - ε) (by linarith)
  have hI : ∀ x ∈ Icc c t, x ∈ Ioo (0 : ℝ) 1 ∧ toO a i ((wlkV K a i s).run x) ∈ half ∧
      ∀ y' : ℝ, (wlkV K a i s).run x = realPt y' → ¬ (i = 0 ∧ s = .right ∧ 0 < y') := fun x hx => by
    obtain ⟨b1, b2, b3⟩ := h6 (show x ∈ Ioo (t - ε) (t + ε) from ⟨by linarith [hx.1, hc.1], by linarith [hx.2]⟩)
    refine ⟨b3, b2, fun y' e ⟨e1, e2, e3⟩ => hex y h2 ⟨e1, e2, ?_⟩⟩
    have b1 : 0 < y * (value ((wlkV K a i s).run x)).re := b1
    rw [e] at b1
    have b1 : 0 < y * y' := b1
    exact pos_of_mul_pos_left b1 e3.le
  have hcts : ContinuousOn (fun x => value (toO a i ((wlkV K a i s).run x))) (Icc c t) := fun x hx => (h.val_cts hi (hI x hx).1 (hI x hx).2.1).continuousWithinAt
  exact N65_4Fin.ride_on (x := fun x => value (toO a i ((wlkV K a i s).run x)))
    (y := fun j => Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g))
    (B := fun j => Lv (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g)) (c := c) (U := t)
    (fun j b hb x hx => N65_4Fin.lv_down hb hx) (fun j => (N43_2Fin.path_of_fine (h.ray.good j s).1.1).op) (fun j => N43_2Fin.locArc_of_fine (h.ray.good j s).1.1)
    (fun j V hV => N65_4Fin.good_stay (h.dense j) (h.ray.good j s) (isCompact_Icc.image_of_continuousOn (hcts.mono (Icc_subset_Icc le_rfl hV))) (by
      rintro _ ⟨x, hx, rfl⟩; exact (N65_4Fin.val_half (hI x ⟨hx.1, hx.2.trans hV⟩).2.1).2))
    (fun x hx => by
      obtain ⟨b1, b2, b3⟩ := hI x hx
      by_cases hx' : (wlkV K a i s).run x ∈ half
      · exact h.loc_in hi b1 hx'
      · obtain ⟨y', σ', c1, c2, c3, c4⟩ := h.contact hi b1 b2 hx' b3
        obtain ⟨O, hO, hj⟩ := far_arc h.good h.ek h.eθ h.eb h.eh h.slit h.wlk hi c3 c1 c4 (h.img_near hi b1 b2)
        exact h.loc hi b1 b2 hO hj)
    (fun j j' x hx x' hx' e hc' => h.ray.keep j j' s x hx x' hx' e hc')
    (h.germ i hi s c (hI c ⟨le_rfl, hc.2.le⟩).1 hch)
    (fun x hx => by
      obtain ⟨b1, b2, b3⟩ := hI x ⟨hx.1.le, hx.2⟩
      by_cases hx' : (wlkV K a i s).run x ∈ half
      · exact Or.inl (h.germ i hi s x b1 hx')
      · obtain ⟨y', σ', c1, c2, c3, c4⟩ := h.contact hi b1 b2 hx' b3
        exact Or.inr fun j τ hτ e hc' => far_keeps h.good h.ek h.eθ h.eb h.eh h.slit h.wlk hi c3 c1 c4 h.hold (fun j => (h.ray.good j s).1.1) j hτ hc')
    hc.2.le

end IGBlueprint.Lib.N69_2Fin
