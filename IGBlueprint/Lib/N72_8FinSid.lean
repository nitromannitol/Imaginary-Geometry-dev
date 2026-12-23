import IGBlueprint.Lib.N72_8FinLin

/-!
# Node 72.8: the banks are the edges of the outer regions of the path

`Bd Z X`: `Z` are banks of `X` in the closed half-plane, `X` runs from `pole` to `pt 0`. In the strip the right bank is the edge of the component of the complement of the path which contains
the far upper points (`out_right`), and the left bank that of the far lower points (`out_left`). The disks lie on the right side of each bank by the orientation of their charts
(`disk_down`, `disk_up`; `orient_up`, `orient_down` of 72.3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N47_2Fin (run_mem rim_trace trace_closed disk_closed pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (rim_of disk_rim)
open IGBlueprint.Lib.N72_3Fin.Lap (dn cu bank_par cha cha_mem cha_diff cha_inj cha_tend half_ne)
open IGBlueprint.Lib.N72_3Fin.Lap.Wl (H_pre)

/-- `Z` are banks of `X` in the closed half-plane. -/
structure Bd (Z : BankPair) (X : Curve) : Prop where
  ord : Z.ordered X
  sub : Z.closed ⊆ closure half
  disk : ∀ C ∈ Z.disks, C.U ⊆ half
  start : X.start = pole
  fin : X.finish = pt 0

variable {Z : BankPair} {X : Curve} {C : Chamber}

namespace Bd
variable (h : Bd Z X)
include h

theorem wal (s : Side) : Wal (Z s) :=
  ⟨(h.ord.1 s).1, (h.ord.1 s).2.1.trans h.fin, (h.ord.1 s).2.2.trans h.start, fun _ hw => h.sub (Or.inr (rim_of hw))⟩

/-- A disk lies on one side of a bank. -/
theorem disk_side (hC : C ∈ Z.disks) (s : Side) : (∀ x ∈ C.U, Lh (cu x) ∈ upSet (ln (Z s))) ∨ ∀ x ∈ C.U, Lh (cu x) ∈ downSet (ln (Z s)) := by
  have hU := h.disk C hC
  have hne : ∀ x ∈ C.U, x ≠ pole ∧ x ≠ pt 0 := fun x hx => ⟨fun e => N17_2Comp.pole_not_mem_half (e ▸ hU hx), half_ne (hU hx)⟩
  obtain ⟨o1, o2, d, cv, -⟩ := (h.wal s).line.sides
  obtain ⟨f, hf, -⟩ := hC.2.2.2
  have hc : IsPreconnected C.U := by
    have h1 := hf.1.1.1.2.2.1.image_eq
    rw [← h1]
    have h2 : IsPreconnected (half : Set Sph) := H_pre.image _ OnePoint.continuous_coe.continuousOn
    exact h2.image _ (hf.1.1.2.mono subset_closure)
  have h1 : (fun x => Lh (cu x)) '' C.U ⊆ upSet (ln (Z s)) ∪ downSet (ln (Z s)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [cv, (h.wal s).range_ln]
    intro hk
    have h2 := hk.2
    rw [dL_Lh (hne x hx).1 (hne x hx).2] at h2
    exact disjoint_left.1 (disk_rim h.ord hC) hx (rim_of h2)
  rcases (hc.image _ fun x hx => (Lh_cont (subset_closure (hU hx)) (hne x hx).1 (hne x hx).2).continuousWithinAt).subset_or_subset o1 o2 d h1 with h2 | h2
  · exact Or.inl fun x hx => h2 ⟨x, hx, rfl⟩
  · exact Or.inr fun x hx => h2 ⟨x, hx, rfl⟩

/-- The chart of a disk in the strip. -/
theorem strip_chart (hC : C ∈ Z.disks) (s : Side) : ∃ (Φ : ℂ → ℂ) (q : ℝ → ℝ), DifferentiableOn ℂ Φ H ∧ InjOn Φ H ∧ (∀ w ∈ H, ∃ x ∈ C.U, Φ w = Lh (cu x)) ∧
    StrictAntiOn q (Ioi 0) ∧ ∀ x > 0, Tendsto Φ (𝓝[H] ((s.sign * x : ℝ) : ℂ)) (𝓝 (ln (Z s) (q x))) := by
  have hU := h.disk C hC
  obtain ⟨f, hf⟩ := hC.2.2.2
  obtain ⟨β, b1, b2, b3⟩ := bank_par h.ord hC hf s
  have b2' : ∀ x > 0, β x ∈ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨(b2 (x/2) (half_pos hx)).1.trans_lt (b1 (show (0:ℝ) < x/2 from half_pos hx) hx (half_lt_self hx)),
      (b1 hx (show (0:ℝ) < x+1 by linarith [show (0:ℝ) < x from hx]) (lt_add_one x)).trans_le (b2 (x+1) (by linarith [show (0:ℝ) < x from hx])).2⟩
  have hq : ∀ x, ∃ t, 0 < x → Real.sigmoid (-t) = β x := fun x => by
    by_cases hx : 0 < x
    · obtain ⟨t, ht⟩ := (h.wal s).exists_time (b2' x hx); exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => absurd h' hx⟩
  choose q hq using hq
  have hcu : ∀ w ∈ H, cu (f (pt w)) ≠ 0 := fun w hw =>
    cu_ne (fun e => N17_2Comp.pole_not_mem_half (e ▸ hU (cha_mem hf.1 hU hw))) (half_ne (hU (cha_mem hf.1 hU hw)))
  have hsl : ∀ w ∈ H, -Complex.I * cha f w ∈ Complex.slitPlane := fun w hw => by
    rw [Complex.mem_slitPlane_iff]; left; rw [re_rot]
    refine lt_of_le_of_ne (cu_im (subset_closure (hU (cha_mem hf.1 hU hw)))) fun e => ?_
    obtain ⟨z, hz, e1⟩ := hU (cha_mem hf.1 hU hw)
    have hz0 : z ≠ 0 := fun e2 => half_ne (hU (cha_mem hf.1 hU hw)) (by rw [← e1, e2])
    have hz' : 0 < z.im := hz
    have e2 : cha f w = -z⁻¹ := by show cu (f (pt w)) = _; rw [← e1]; exact cu_pt hz0
    rw [e2, Complex.neg_im, Complex.inv_im, neg_div, neg_neg] at e
    exact (div_pos hz' (Complex.normSq_pos.2 hz0)).ne e
  refine ⟨fun w => Lh (cha f w), q, ?_, fun w hw w' hw' e => ?_, fun w hw => ⟨_, cha_mem hf.1 hU hw, rfl⟩, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · exact ((cha_diff hf.1 hU).const_mul _).clog hsl
  · refine cha_inj hf.1 hU hw hw' ?_
    have h1 : Complex.exp (Complex.log (-Complex.I * cu (f (pt w)))) = Complex.exp (Complex.log (-Complex.I * cu (f (pt w')))) := congrArg Complex.exp e
    rw [Complex.exp_log (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hcu w hw)), Complex.exp_log (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hcu w' hw'))] at h1
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1
  · have h1 := b1 hx hy hxy
    rw [← hq x hx, ← hq y hy, Real.sigmoid_lt_iff] at h1
    exact neg_lt_neg_iff.1 h1
  · have hn := (h.wal s).ne (b2' x hx)
    have e : f (realPt (s.sign * x)) = (Z s).run (β x) := b3 x hx
    have h1 := cha_tend hf.1 (s.sign * x) (by rw [e]; exact hn.2)
    have h2 : ContinuousAt Lh (cu (f (realPt (s.sign * x)))) := by
      rw [e]
      have h3 : -Complex.I * cu ((Z s).run (β x)) ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (cu_ne hn.1 hn.2)
      refine (continuousAt_clog ?_).comp (continuousAt_const.mul continuousAt_id)
      rw [Complex.mem_slitPlane_iff]
      rcases (cu_im ((h.wal s).mem (b2' x hx))).eq_or_lt with h4 | h4
      · right; intro h5; exact h3 (Complex.ext (by rw [re_rot, ← h4]; rfl) h5)
      · left; show 0 < (-Complex.I * _).re; rw [re_rot]; exact h4
    have h3 := h2.tendsto.comp h1
    rw [e, show Lh (cu ((Z s).run (β x))) = ln (Z s) (q x) by unfold ln; rw [hq x hx]] at h3
    exact h3

theorem im_lt {x : Sph} (hx : x ∈ closure half) : |(Lh (cu x)).im| < 2 := (Lh_im hx).trans_lt (by linarith [Real.pi_lt_d2])

/-- **The disks lie below the right bank.** -/
theorem disk_down (hC : C ∈ Z.disks) : ∀ x ∈ C.U, Lh (cu x) ∈ downSet (ln (Z .right)) := by
  refine (h.disk_side hC .right).resolve_left fun hu => ?_
  obtain ⟨Φ, q, a1, a2, a3, a4, a5⟩ := h.strip_chart hC .right
  have h1 := N72_3Fin.orient_up (h.wal .right).line (M := 2) (fun t => ((h.wal .right).im t).trans_lt (by linarith [Real.pi_lt_d2])) a1 a2
    (fun w hw => by obtain ⟨x, hx, e⟩ := a3 w hw; rw [e]; exact hu x hx)
    (fun w hw => by obtain ⟨x, hx, e⟩ := a3 w hw; rw [e]; exact (le_abs_self _).trans_lt (h.im_lt (subset_closure (h.disk C hC hx))))
    (L := 0) (R := 3) (q := q) fun x hx => by have := a5 x hx.1; rwa [show Side.right.sign * x = x from one_mul x] at this
  exact lt_asymm (h1 (a := 1) ⟨by norm_num, by norm_num⟩ (b := 2) ⟨by norm_num, by norm_num⟩ (by norm_num))
    (a4 (a := 1) (by simp) (b := 2) (by simp) (by norm_num))

/-- **The disks lie above the left bank.** -/
theorem disk_up (hC : C ∈ Z.disks) : ∀ x ∈ C.U, Lh (cu x) ∈ upSet (ln (Z .left)) := by
  refine (h.disk_side hC .left).resolve_right fun hu => ?_
  obtain ⟨Φ, q, a1, a2, a3, a4, a5⟩ := h.strip_chart hC .left
  have h1 := N72_3Fin.orient_down (h.wal .left).line (M := 2) (fun t => ((h.wal .left).im t).trans_lt (by linarith [Real.pi_lt_d2])) a1 a2
    (fun w hw => by obtain ⟨x, hx, e⟩ := a3 w hw; rw [e]; exact hu x hx)
    (fun w hw => by obtain ⟨x, hx, e⟩ := a3 w hw; rw [e]; exact (abs_lt.1 (h.im_lt (subset_closure (h.disk C hC hx)))).1)
    (L := -3) (R := 0) (q := fun x => q (-x)) fun x hx => by
      have := a5 (-x) (by linarith [hx.2]); rwa [show Side.left.sign * -x = x by show (-1) * -x = x; ring] at this
  have h2 := h1 (a := -2) ⟨by norm_num, by norm_num⟩ (b := -1) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h3 := a4 (a := 1) (by simp) (b := 2) (by simp) (by norm_num)
  simp only [neg_neg] at h2
  exact lt_asymm h2 h3

/-- The path in the strip lies on the line of a bank or in the closure of the disks. -/
theorem path_cases {w : ℂ} (hw : w ∈ Ko X) (s : Side) {S : Set ℂ} (hS : ∀ C ∈ Z.disks, ∀ x ∈ C.U, Lh (cu x) ∈ S) : w ∈ range (ln (Z s)) ∨ w ∈ closure S := by
  have hP := pre_of_ordered h.ord
  by_cases hc : dL w ∈ Z.contacts
  · exact Or.inl (by rw [(h.wal s).range_ln]; exact ⟨hw.1, N47_2Fin.contact_on s hc⟩)
  · right
    obtain ⟨C, ⟨hC, h1, -⟩, -⟩ := hP.inside _ ⟨hw.2, hc⟩
    have hC' := hP.fit hC
    have h2 := Lh_cont (h.sub (trace_closed hP hw.2)) (dL_nep w) (dL_ne0 w)
    have h3 := h2.continuousWithinAt (s := C.U) |>.mem_closure_image h1
    rw [Lh_dL hw.1] at h3
    exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hS C hC' x hx) h3

theorem bank_path (s : Side) : range (ln (Z s)) ⊆ Ko X := by
  rw [(h.wal s).range_ln]
  exact fun w hw => ⟨hw.1, rim_trace (pre_of_ordered h.ord) (rim_of hw.2)⟩

/-- **The region outside of the right bank.** -/
theorem out_right : connectedComponentIn (Ko X)ᶜ (2 * Complex.I) = upSet (ln (Z .right)) := by
  have hl := (h.wal .right).line
  obtain ⟨o1, o2, d, cv, p1, -⟩ := hl.sides
  have h2 : (2 * Complex.I : ℂ) ∈ upSet (ln (Z .right)) := (h.wal .right).up_far (by show π / 2 < (2 * Complex.I).im; simp; linarith [Real.pi_lt_d2])
  have h3 : upSet (ln (Z .right)) ⊆ (Ko X)ᶜ := fun w hw hk => by
    rcases h.path_cases hk .right (S := downSet (ln (Z .right))) fun C hC => h.disk_down hC with h4 | h4
    · have : w ∈ (range (ln (Z .right)))ᶜ := cv ▸ Or.inl hw
      exact this h4
    · obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 h4 _ o1 hw
      exact disjoint_left.1 d hy hy'
  refine Subset.antisymm ?_ (p1.subset_connectedComponentIn h2 h3)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union o1 o2 d ?_ ⟨_, mem_connectedComponentIn (h3 h2), h2⟩
  rw [cv]
  exact (connectedComponentIn_subset _ _).trans (compl_subset_compl.2 (h.bank_path .right))

/-- **The region outside of the left bank.** -/
theorem out_left : connectedComponentIn (Ko X)ᶜ (-(2 * Complex.I)) = downSet (ln (Z .left)) := by
  have hl := (h.wal .left).line
  obtain ⟨o1, o2, d, cv, -, p1, -⟩ := hl.sides
  have h2 : (-(2 * Complex.I) : ℂ) ∈ downSet (ln (Z .left)) := (h.wal .left).down_far (by show (-(2 * Complex.I)).im < -(π / 2); simp; linarith [Real.pi_lt_d2])
  have h3 : downSet (ln (Z .left)) ⊆ (Ko X)ᶜ := fun w hw hk => by
    rcases h.path_cases hk .left (S := upSet (ln (Z .left))) fun C hC => h.disk_up hC with h4 | h4
    · have : w ∈ (range (ln (Z .left)))ᶜ := cv ▸ Or.inr hw
      exact this h4
    · obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 h4 _ o2 hw
      exact disjoint_left.1 d hy' hy
  refine Subset.antisymm ?_ (p1.subset_connectedComponentIn h2 h3)
  refine isPreconnected_connectedComponentIn.subset_right_of_subset_union o1 o2 d ?_ ⟨_, mem_connectedComponentIn (h3 h2), h2⟩
  rw [cv]
  exact (connectedComponentIn_subset _ _).trans (compl_subset_compl.2 (h.bank_path .left))

end Bd

end IGBlueprint.Lib.N72_8Fin
