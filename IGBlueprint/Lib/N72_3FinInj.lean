import IGBlueprint.Lib.N72_3FinOrd
import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.N57_2FinOcc
import IGBlueprint.Lib.N62_6FinGst

/-!
# Node 72.3: the cone projection on the joined band

`cone_eq`: the cone projection is `coverDisk 1`. `F_inj`: it separates a point of a disk of the joined band from all other points of the band.
`F_cont`: it is continuous on the joined band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem first_run prec_iff)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed cov_zero cov_ne cov_cont)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_8Fin (Bas)
open IGBlueprint.Lib.N64_5Fin
open IGBlueprint.ConeCollision (raw)

local notation "I" => unitInterval

/-! ### The projection and the turn coordinate -/

theorem arg_I : (2 : ℝ) * Complex.I.arg = Real.pi := by rw [Complex.arg_I]; ring
theorem arg_1 : (2 : ℝ) * (1 : ℂ).arg = 0 := by rw [Complex.arg_one, mul_zero]

theorem cis_pi : cis Real.pi = -1 := by unfold cis; exact Complex.exp_pi_mul_I
theorem cis_0 : cis 0 = 1 := by unfold cis; simp

theorem dil_pt (z : ℂ) : dilation (-1) (pt z) = pt (-z) := by
  show pt (((-1 : ℝ) : ℂ) * z) = _
  push_cast; rw [neg_one_mul]

/-- The cone projection is the cover from `1`. -/
theorem cone_eq : coneProjection = coverDisk 1 := by
  funext x
  show dilation (-1) (coverDisk Complex.I x) = _
  unfold coverDisk
  by_cases hx : x = pt 0
  · rw [ite_eq_left hx, ite_eq_left hx, dil_pt, neg_zero]
  · rw [ite_eq_right hx, ite_eq_right hx, dil_pt, arg_I, arg_1, cis_pi, cis_0]
    congr 1; ring

theorem raw_pole : raw pole = pt 0 := ite_eq_left rfl
theorem raw_pt (z : ℂ) : raw (pt z) = pt (Complex.exp (fullTurn * Complex.I * z)) := ite_eq_right (OnePoint.coe_ne_infty _)

theorem norm_raw (z : ℂ) : ‖Complex.exp (fullTurn * Complex.I * z)‖ = Real.exp (-(fullTurn * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem full_pos : 0 < fullTurn := Real.two_pi_pos

/-- The turn coordinate has period one. -/
theorem raw_int (y : ℝ) (m : ℤ) : raw (realPt (y + m)) = raw (realPt y) := by
  show raw (pt _) = raw (pt _)
  rw [raw_pt, raw_pt]
  congr 1
  have : (fullTurn : ℂ) * Complex.I * ((y + m : ℝ) : ℂ) = fullTurn * Complex.I * (y : ℝ) + m * (2 * Real.pi * Complex.I) := by
    unfold fullTurn; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The chart maps the boundary off the domain. -/
theorem rad_off {A : Angle} (hA : AllGen A) (s : ℝ≥0) {v : ℂ} (hv : v ∈ closure D) (hvD : v ∉ D) : radialInv A s v ∉ radialDomain A s := by
  have hc := RadSew.contW hA.cont s
  rw [← (RadGen.bijOn_radialInv hc).image_eq]
  exact RadSew.not_mem_image_of_frontier (hA.gen0 s).1 (RadGen.injOn_radialInv hc) (fun s hs ho => RadGen.isOpen_image_radialInv hc ho hs) hv hvD

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n θ s v : ℝ} {V C D B : Chamber}
  {x y z w : Sph} (h : Pair K e r r' t E W X R Y Z q V)

section
include h

theorem F_E (hx : x ∈ closure half) : coneProjection (E x) = chartAt r t (raw x) := h.old.cover hx

theorem F_real {y : ℝ} (m : ℤ) : coneProjection (E (realPt (y + m))) = coneProjection (E (realPt y)) := by
  rw [h.F_E (real_cl _), h.F_E (real_cl _), raw_int]

omit h in
/-- The turn coordinate of an interior point. -/
theorem raw_disc (hx : x ∈ half) : raw x ∈ disc := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [raw_pt]
  refine ⟨_, ?_, rfl⟩
  rw [D, Metric.mem_ball, dist_zero_right, norm_raw, Real.exp_lt_one_iff]
  have : 0 < z.im := hz
  have := mul_pos full_pos this
  linarith

/-- Interior points go into the domain. -/
theorem F_dom (hx : x ∈ half) : coneProjection (E x) ∈ pt '' r.dom t := by
  rw [h.F_E (subset_closure hx)]
  exact h.old.chart.1.2.2.1.mapsTo (raw_disc hx)

variable (hA : AllGen r.W)
include hA

/-- Real points do not go into the domain. -/
theorem F_not {y : ℝ} : coneProjection (E (realPt y)) ∉ pt '' r.dom t := by
  rw [h.F_E (real_cl _), show realPt y = pt (y : ℂ) from rfl, raw_pt]
  rintro ⟨w, hw, e1⟩
  have e2 := OnePoint.coe_injective e1
  rw [N59_2Fin.value_pt] at e2
  rw [e2] at hw
  have hn : ‖cis (r.W t) * Complex.exp (fullTurn * Complex.I * (y : ℂ))‖ = 1 := by
    rw [norm_mul, show ‖cis (r.W t)‖ = 1 by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I (r.W t), one_mul, norm_raw, Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero]
  refine rad_off hA t (v := cis (r.W t) * Complex.exp (fullTurn * Complex.I * (y : ℂ))) ?_ ?_ hw
  · rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hn]
  · rw [D, Metric.mem_ball, dist_zero_right, hn]; exact lt_irrefl _

omit hA in
theorem F_pole : coneProjection (E pole) = pt 0 := by rw [h.old.pole, cone_eq]; exact cov_zero 1

omit hA in
theorem zero_off : pt 0 ∉ W.closed := fun h1 => by
  rw [← h.old.pole] at h1
  obtain ⟨y, -, e1⟩ := h.common N17_2Chart.pole_mem h1
  exact real_ne y e1.symm

omit h hA in
theorem F_ne (hx : x ≠ pt 0) : coneProjection x ≠ pt 0 := by rw [cone_eq]; exact cov_ne 1 hx

omit h hA in
theorem cl_cases (hx : x ∈ closure half) : x ∈ half ∨ x = pole ∨ ∃ y : ℝ, x = realPt y := by
  by_cases h1 : x = pole
  · exact Or.inr (Or.inl h1)
  obtain ⟨z, hz, rfl⟩ := N62_6Fin.closure_half_im hx h1
  rcases hz.eq_or_lt with h2 | h2
  · refine Or.inr (Or.inr ⟨z.re, congrArg pt (Complex.ext rfl ?_)⟩)
    rw [← h2, Complex.ofReal_im]
  · exact Or.inl ⟨z, h2, rfl⟩

omit hA in
/-- The rest of the lap is on the tail. -/
theorem lap_tail (hn : AtFoot E W q n) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) q) : E (realPt y) ∈ (W .right).run '' Icc n 1 := by
  obtain ⟨u, hu, eu⟩ := h.lap_right ⟨_, ⟨y, ⟨hy.1, hy.2.trans h.q0.le⟩, rfl⟩, rfl⟩
  rcases le_total n u with h1 | h1
  · exact ⟨u, ⟨h1, hu.2⟩, eu⟩
  · have h2 : E (realPt y) ∈ (W .right).run '' Icc 0 n := ⟨u, ⟨hu.1, h1⟩, eu⟩
    rw [hn.img] at h2
    obtain ⟨_, ⟨y', hy', rfl⟩, e1⟩ := h2
    have e2 := real_inj (h.old.inj (real_cl _) (real_cl _) e1)
    have e3 : y = q := le_antisymm hy.2 (e2 ▸ hy'.1)
    rw [e3]; exact ⟨n, ⟨le_rfl, hn.mem.2.le⟩, hn.run⟩

variable (hk : Two (whole X Y E) X Y E θ) (hn : AtFoot E W q n)
include hk hn

omit hA hk in
theorem tail_rim (hx : x ∈ (W .right).run '' Icc n 1) : x ∈ (join E Z W n).rim :=
  rim_of (s := .right) (by rw [(h.J_facts hn).2.2]; exact Or.inr hx)

omit hA in
theorem occ_rim (hx : x ∈ (join E Z W n).occupied) : x ∉ (join E Z W n).rim := by
  obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hx
  exact disjoint_left.1 ((h.basJ hk hn).clean hC) h1

omit hA hk hn in
/-- A real point of the band from the root goes to a point of the tail, or is on the segment. -/
theorem real_tail {y : ℝ} (hy : realPt y ∈ (filled Z q).closed) :
    y ∈ Icc (-1 : ℝ) 0 ∨ ∃ y' ∈ Icc (-1 : ℝ) q, coneProjection (E (realPt y)) = coneProjection (E (realPt y')) := by
  rcases hy with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    exact absurd (h.root.disks C hC h2) (real_off y)
  obtain ⟨s, h2⟩ : ∃ s, realPt y ∈ (Z s).trace ∪ realPt '' Icc q 0 := by
    rcases h1 with h1 | h1
    · exact ⟨.left, Or.inl h1⟩
    · rw [h.fr_trace] at h1; exact ⟨.right, h1⟩
  have hend : ∀ {y' : ℝ}, realPt y = realPt y' → y' ∈ Icc (-1 : ℝ) 0 → y ∈ Icc (-1 : ℝ) 0 := fun e1 h3 => real_inj e1 ▸ h3
  rcases h2 with ⟨u, hu, eu⟩ | ⟨y', hy', e1⟩
  · rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0] at eu
      exact absurd (eu.symm.trans (h.root.walls s).1) (real_ne _)
    rcases hu.2.eq_or_lt with h1 | h1
    · left
      have e2 : realPt y = (Z s).finish := by rw [← eu, h1]; rfl
      cases s
      · exact hend (e2.trans h.root.endL) ⟨by norm_num, le_rfl⟩
      · exact hend (e2.trans h.root.endR) ⟨h.q1.le, h.q0.le⟩
    have key : ∀ j : ℤ, y - j ∈ Icc (-1 : ℝ) q → ∃ y' ∈ Icc (-1 : ℝ) q, coneProjection (E (realPt y)) = coneProjection (E (realPt y')) := fun j hj =>
      ⟨_, hj, by have := h.F_real (y := y - j) j; rwa [sub_add_cancel] at this⟩
    rcases h.root.real s u ⟨h0, h1⟩ ⟨y, eu.symm⟩ with ⟨j, -, x, hx, ex⟩ | ⟨-, -, hx⟩
    · have : x = y := real_inj (ex.trans eu)
      subst this
      right
      refine key j ⟨?_, ?_⟩ <;> push_cast <;> linarith [hx.1, hx.2]
    · rw [eu] at hx
      have hx' : (y : ℝ) ∈ Icc 0 (1 + q) := hx
      right
      refine key 1 ⟨?_, ?_⟩ <;> push_cast <;> linarith [hx'.1, hx'.2]
  · exact Or.inl (hend e1.symm ⟨h.q1.le.trans hy'.1, hy'.2⟩)

omit hA in
/-- A point of a disk which is on the old band. -/
theorem F_inj_old (hx : x ∈ (join E Z W n).occupied) (hxW : x ∈ W.closed) (hy : y ∈ (join E Z W n).closed) (he : coneProjection x = coneProjection y) : x = y := by
  have hxr := h.occ_rim hk hn hx
  have two : ∀ w ∈ W.closed, coneProjection x = coneProjection w → x = w := fun w hw e1 => by
    rcases h.old.once x hxW w hw e1 with h1 | h1 | h1
    · exact h1
    · refine absurd (rim_of (s := .left) ?_) hxr
      rw [(h.J_facts hn).2.1, h1, ← h.W0 .left]; exact Or.inr (run_mem _ mem0)
    · exact absurd (h.tail_rim hn (mem_singleton_iff.1 h1 ▸ h.lap_tail hn ⟨le_rfl, h.q1.le⟩)) hxr
  rw [(h.joined hn).2.1] at hy
  rcases hy with ⟨b, hb, rfl⟩ | hy
  · rcases cl_cases (h.root.inside hb) with h1 | h1 | ⟨y, rfl⟩
    · exact absurd (he ▸ h.F_dom h1) (h.old.off x hxW)
    · rw [h1, h.F_pole] at he
      exact absurd he (F_ne fun h2 => h.zero_off (h2 ▸ hxW))
    · rcases h.real_tail hb with h1 | ⟨y', hy', e1⟩
      · exact two _ (h.lap_old h1) he
      · have h2 := two _ (h.lap_old ⟨hy'.1, hy'.2.trans h.q0.le⟩) (he.trans e1)
        exact absurd (h.tail_rim hn (h2 ▸ h.lap_tail hn hy')) hxr
  · exact two y hy he

/-- **The projection separates the points of the disks from all points of the band.** -/
theorem F_inj (hx : x ∈ (join E Z W n).occupied) (hy : y ∈ (join E Z W n).closed) (he : coneProjection x = coneProjection y) : x = y := by
  by_cases hxW : x ∈ W.closed
  · exact h.F_inj_old hk hn hx hxW hy he
  have hxr := h.occ_rim hk hn hx
  have hxJ : x ∈ (join E Z W n).closed := Or.inl hx
  rw [(h.joined hn).2.1] at hxJ hy
  obtain ⟨a, ha, rfl⟩ := hxJ.resolve_right hxW
  have hao : a ∈ (filled Z q).occupied := by
    refine ha.resolve_right fun h1 => ?_
    rcases h1 with h1 | h1
    · exact hxr (rim_of (s := .left) (h.side_img hn h1))
    · rw [h.fr_trace] at h1
      rcases h1 with h1 | ⟨y, hy, rfl⟩
      · exact hxr (rim_of (s := .right) (h.side_img hn h1))
      · exact hxW (h.lap_old ⟨h.q1.le.trans hy.1, hy.2⟩)
  obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hao
  have hah := h.root.disks C hC h1
  rcases hy with ⟨b, hb, rfl⟩ | hy
  · rcases cl_cases (h.root.inside hb) with h2 | h2 | ⟨y, rfl⟩
    · rw [h.F_E (subset_closure hah), h.F_E (subset_closure h2)] at he
      exact congrArg E (h.root.inj a hao b hb (h.old.chart.1.2.2.1.injOn (raw_disc hah) (raw_disc h2) he))
    · rw [h2, h.F_pole] at he
      exact absurd he (F_ne fun h3 => pole_not_half ((h.old.inj (subset_closure hah) N17_2Chart.pole_mem (h3.trans h.old.pole.symm)) ▸ hah))
    · exact absurd (he ▸ h.F_dom hah) (h.F_not hA)
  · exact absurd (he ▸ h.F_dom hah) (h.old.off y hy)

omit hA hk in
/-- **The projection is continuous on the band.** -/
theorem F_cont : ContinuousOn coneProjection (join E Z W n).closed := by
  intro x hx
  by_cases hx0 : x = pt 0
  · subst hx0
    have hc : IsCompact (filled Z q).closed := (band_closed _).isCompact
    have hEc := h.Ec.mono h.root.inside
    -- the projection on the image of the band from the root
    have h1 : ContinuousOn coneProjection (E '' (filled Z q).closed) := by
      have h2 : ContinuousOn (coneProjection ∘ E) (filled Z q).closed := by
        refine ContinuousOn.congr (f := proj r t) ?_ fun x hx => h.old.cover (h.root.inside hx)
        refine h.old.chart.2.comp h.root.cont fun x hx => ?_
        rcases cl_cases (h.root.inside hx) with h3 | rfl | ⟨y, rfl⟩
        · exact subset_closure (raw_disc h3)
        · rw [raw_pole]; exact subset_closure ⟨0, Metric.mem_ball_self one_pos, rfl⟩
        · rw [show realPt y = pt (y : ℂ) from rfl, raw_pt, disc]
          refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, ?_, rfl⟩
          rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_raw, Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero]
      refine continuousOn_iff_isClosed.2 fun A hA => ?_
      obtain ⟨u, hu, eu⟩ := continuousOn_iff_isClosed.1 h2 A hA
      have h3 : IsCompact (u ∩ (filled Z q).closed) := hc.inter_left hu
      refine ⟨E '' (u ∩ (filled Z q).closed), (h3.image_of_continuousOn (hEc.mono inter_subset_right)).isClosed, ?_⟩
      rw [← eu]
      ext z; constructor
      · rintro ⟨h4, a, ha, rfl⟩; exact ⟨⟨a, ⟨h4, ha⟩, rfl⟩, a, ha, rfl⟩
      · rintro ⟨⟨a, ⟨h4, ha⟩, rfl⟩, -⟩; exact ⟨h4, a, ha, rfl⟩
    rw [(h.joined hn).2.1] at hx ⊢
    have h2 : pt 0 ∈ E '' (filled Z q).closed := hx.resolve_right h.zero_off
    have h3 := h1 _ h2
    refine h3.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((band_closed W).isOpen_compl.mem_nhds h.zero_off)] with z hz1 hz2
    exact hz1.resolve_right hz2
  · rw [cone_eq]; exact (cov_cont 1 hx0).continuousWithinAt

end

end Pair

end IGBlueprint.Lib.N72_3Fin
