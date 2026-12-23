import IGBlueprint.Lib.N11_4RusTop

/-!
# Node 11.4, the departure of the redrawn chord, part R9: the rails of a gate which cuts off the pole

Along each rail the distance from the origin grows towards the far side of the gate. So from one of the two rails the
line runs outwards from the far side of the gate to the pole without meeting the gate (`far_rail`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {N : ℕ} {B δ : ℝ} {Q : Partition 1}

theorem mem_rail {t j : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hj : j = 0 ∨ j = 1) : (⟨t, j⟩ : ℂ) ∈ withRails \ rect := by
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · show |t| < 4
    exact (abs_le.2 ht).trans_lt (by norm_num)
  · rcases hj with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · have h2 : j ∈ Ioo (0 : ℝ) 1 := h.2
    rcases hj with rfl | rfl
    · exact lt_irrefl _ h2.1
    · exact lt_irrefl _ h2.2

theorem mem_vert {t v : ℝ} (ht : t = 1 ∨ t = -1) (hv : v ∈ Icc (0 : ℝ) 1) : (⟨t, v⟩ : ℂ) ∈ withRails := by
  refine ⟨?_, hv⟩
  show |t| < 4
  rcases ht with rfl | rfl <;> norm_num

/-- A rail runs on one ray, and the distance from the origin is monotone along it. -/
theorem rail_data (hQ : Partition.validW Q N B δ) {j : ℝ} (hj : j = 0 ∨ j = 1) : ∃ (s : Side) (x : ℝ → ℝ),
    (∀ t ∈ Icc (-1 : ℝ) 1, x t ∈ s.ray ∧ Q.gate 0 ⟨t, j⟩ = realPt (x t)) ∧
      (StrictMonoOn (fun t => |x t|) (Icc (-1) 1) ∨ StrictAntiOn (fun t => |x t|) (Icc (-1) 1)) := by
  obtain ⟨hc, hi, -, hr, -⟩ := hQ.2.2.1 0
  set x : ℝ → ℝ := fun t => (value (Q.gate 0 ⟨t, j⟩)).re with hx
  have h1 : ∀ t ∈ Icc (-1 : ℝ) 1, (∃ s : Side, x t ∈ s.ray) ∧ Q.gate 0 ⟨t, j⟩ = realPt (x t) := by
    intro t ht
    obtain ⟨s, y, hy, e, -⟩ := hr _ (mem_rail ht hj)
    have e1 : x t = y := by
      show (value (Q.gate 0 ⟨t, j⟩)).re = y
      rw [e]
      rfl
    exact ⟨⟨s, e1 ▸ hy⟩, e1 ▸ e⟩
  have hxc : ContinuousOn x (Icc (-1) 1) := by
    intro t ht
    have h2 : ContinuousWithinAt (fun t : ℝ => Q.gate 0 ⟨t, j⟩) (Icc (-1) 1) t := by
      refine ContinuousWithinAt.comp (hc _ (mem_rail ht hj).1) ?_ fun u hu => (mem_rail hu hj).1
      have : Continuous fun t : ℝ => (⟨t, j⟩ : ℂ) := by
        have e : (fun t : ℝ => (⟨t, j⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (j : ℂ) * I := by
          funext t
          apply Complex.ext <;> simp
        rw [e]
        fun_prop
      exact this.continuousWithinAt
    have h3 : ContinuousAt value (Q.gate 0 ⟨t, j⟩) := N4_5.continuousAt_value (by
      rw [(h1 t ht).2]
      exact OnePoint.coe_ne_infty _)
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => Q.gate 0 ⟨t, j⟩) h3 h2)
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, x t ≠ 0 := by
    intro t ht h
    obtain ⟨s, hs⟩ := (h1 t ht).1
    have : 0 < s.sign * x t := hs
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  have I0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨s, hs⟩ := (h1 0 I0).1
  have hall : ∀ t ∈ Icc (-1 : ℝ) 1, x t ∈ s.ray := by
    intro t ht
    obtain ⟨s', hs'⟩ := (h1 t ht).1
    by_contra h
    have hss : s' ≠ s := fun e => h (e ▸ hs')
    have h5 : 0 < s.sign * x 0 := hs
    have h6 : 0 < s'.sign * x t := hs'
    have key : (0 : ℝ) ∈ x '' Icc (-1) 1 := by
      have hp := isPreconnected_Icc (a := (-1 : ℝ)) (b := 1)
      cases s <;> cases s' <;> first | exact absurd rfl hss | skip
      · simp only [Side.sign, neg_mul, one_mul, Left.neg_pos_iff] at h5 h6
        exact hp.intermediate_value I0 ht hxc ⟨h5.le, h6.le⟩
      · simp only [Side.sign, neg_mul, one_mul, Left.neg_pos_iff] at h5 h6
        exact hp.intermediate_value ht I0 hxc ⟨h6.le, h5.le⟩
    obtain ⟨u, hu, e⟩ := key
    exact hne u hu e
  refine ⟨s, x, fun t ht => ⟨hall t ht, (h1 t ht).2⟩, ?_⟩
  refine (continuous_abs.comp_continuousOn hxc).strictMonoOn_of_injOn_Icc' (by norm_num) fun u hu v hv e => ?_
  have e1 := ray_same (hall u hu) (hall v hv) e
  have e2 := hi (mem_rail hu hj).1 (mem_rail hv hj).1 (by rw [(h1 u hu).2, (h1 v hv).2, e1])
  exact congrArg Complex.re e2

/-- The two vertical cross lines of the gate are connected and miss the middle one. -/
theorem vert_conn (hQ : Partition.validW Q N B δ) {t : ℝ} (ht : t = 1 ∨ t = -1) :
    IsPreconnected ((fun v : ℝ => Q.gate 0 ⟨t, v⟩) '' Icc 0 1) ∧
      Disjoint ((fun v : ℝ => Q.gate 0 ⟨t, v⟩) '' Icc 0 1) (Q.gate 0 '' transverse) ∧
      (fun v : ℝ => Q.gate 0 ⟨t, v⟩) '' Icc 0 1 ⊆ fitDom Q ∧ IsCompact ((fun v : ℝ => Q.gate 0 ⟨t, v⟩) '' Icc 0 1) := by
  obtain ⟨hc, hi, -⟩ := hQ.2.2.1 0
  have hv0 : Continuous fun v : ℝ => (⟨t, v⟩ : ℂ) := by
    have e : (fun v : ℝ => (⟨t, v⟩ : ℂ)) = fun v : ℝ => (t : ℂ) + (v : ℂ) * I := by
      funext v
      apply Complex.ext <;> simp
    rw [e]
    fun_prop
  have hcont : ContinuousOn (fun v : ℝ => Q.gate 0 ⟨t, v⟩) (Icc 0 1) :=
    ContinuousOn.comp (g := Q.gate 0) hc hv0.continuousOn fun v hv => mem_vert ht hv
  refine ⟨isPreconnected_Icc.image _ hcont, disjoint_left.2 ?_, ?_, isCompact_Icc.image_of_continuousOn hcont⟩
  · rintro _ ⟨v, hv, rfl⟩ ⟨z, hz, e⟩
    have h1 := hi hz.1 (mem_vert ht hv) e
    have h2 : z.re = t := congrArg Complex.re h1
    rw [hz.2] at h2
    rcases ht with rfl | rfl <;> norm_num at h2
  · rintro _ ⟨v, hv, rfl⟩
    exact gate_mem_fitDom Q 0 (mem_vert ht hv)

/-- The two ends of the wall are its only points on the line. -/
theorem wall_line (hQ : Partition.validW Q N B δ) {z : Sph} (hz : z ∈ Q.gate 0 '' transverse) (hn : z ∉ half) :
    z = Q.gate 0 ⟨0, 0⟩ ∨ z = Q.gate 0 ⟨0, 1⟩ := by
  obtain ⟨w, ⟨hw, h0⟩, rfl⟩ := hz
  have h1 : ¬ (w.im ∈ Ioo (0 : ℝ) 1) := fun h => hn ((hQ.2.2.1 0).2.2.1 ⟨hw.1, h⟩)
  have h2 : w.im = 0 ∨ w.im = 1 := by
    rcases hw.2.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases hw.2.2.eq_or_lt with k | k
      · exact Or.inr k
      · exact absurd ⟨h, k⟩ h1
  rcases h2 with h | h
  · left; congr 1; exact Complex.ext h0 h
  · right; congr 1; exact Complex.ext h0 h

theorem half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem half_rect {t : ℝ} (ht : t = 1 ∨ t = -1) : (⟨t, 1 / 2⟩ : ℂ) ∈ rect := by
  refine ⟨?_, by norm_num, by norm_num⟩
  show |t| < 4
  rcases ht with rfl | rfl <;> norm_num

theorem far_eq : (1 + rCenter : ℂ) = ⟨1, 1 / 2⟩ := by
  apply Complex.ext <;> simp [rCenter]

/-- No connected set off the wall joins the far side of the gate to the near one or to the origin. -/
theorem no_join (hQ : Partition.validW Q N B δ) {E : Set Sph} (hE : IsPreconnected E) (hEc : E ⊆ closure half)
    (hd : Disjoint E (Q.gate 0 '' transverse)) (h1 : Q.gate 0 ⟨1, 1 / 2⟩ ∈ E) :
    pt 0 ∉ E ∧ Q.gate 0 ⟨-1, 1 / 2⟩ ∉ E := by
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h1c : Q.gate 0 ⟨-1, 1 / 2⟩ ∈ closure Q.common :=
    subset_closure ((hQ.2.2.2.2.2.2 0 _ (half_rect (Or.inr rfl))).2 (show (-1 : ℝ) < 0 by norm_num))
  exact ⟨fun h => apart_common hQ hE hEc hd h h0c (half_rect (Or.inl rfl)) zero_le_one h1,
    fun h => apart_common hQ hE hEc hd h h1c (half_rect (Or.inl rfl)) zero_le_one h1⟩

/-- **The distance from the origin grows along each rail**, when the gate cuts off the pole. -/
theorem rail_grows (hQ : Partition.validW Q N B δ) (hcap : Q.inCap 0 pole) {j k : ℝ} (hj : j = 0 ∨ j = 1)
    (hjk : k = 0 ∨ k = 1) (hw : ∀ z ∈ Q.gate 0 '' transverse, z ∉ half → z = Q.gate 0 ⟨0, j⟩ ∨ z = Q.gate 0 ⟨0, k⟩)
    {s : Side} {x : ℝ → ℝ} (hx : ∀ t ∈ Icc (-1 : ℝ) 1, x t ∈ s.ray ∧ Q.gate 0 ⟨t, j⟩ = realPt (x t))
    (hm : StrictMonoOn (fun t => |x t|) (Icc (-1) 1) ∨ StrictAntiOn (fun t => |x t|) (Icc (-1) 1)) : |x 0| < |x 1| := by
  have I0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have I1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have Im : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rcases hm with h | h
  · exact h I0 I1 zero_lt_one
  exfalso
  have a1 : |x 1| < |x 0| := h I0 I1 zero_lt_one
  have a2 : |x 0| < |x (-1)| := h Im I0 (by norm_num)
  obtain ⟨s', x', hx', -⟩ := rail_data hQ hjk
  -- the points of the wall on the line
  have hline : ∀ (t : Side) (y : ℝ), 0 ≤ y → realPt (t.sign * y) ∈ Q.gate 0 '' transverse →
      (t = s ∧ y = |x 0|) ∨ (t = s' ∧ y = |x' 0|) := by
    intro t y hy hg
    have key : ∀ {u : Side} {v : ℝ}, v ∈ u.ray → realPt (t.sign * y) = realPt v → t = u ∧ y = |v| := by
      intro u v hv e
      have e1 := real_inj e
      have hy0 : 0 < y := by
        refine lt_of_le_of_ne hy fun h0 => ?_
        have : 0 < u.sign * v := hv
        rw [← e1, ← h0, mul_zero, mul_zero] at this
        exact lt_irrefl _ this
      obtain ⟨b1, b2⟩ := ray_mk t hy0
      exact ⟨ray_side b1 (e1 ▸ hv), by rw [← e1, b2]⟩
    rcases hw _ hg (real_not_half _) with e | e
    · exact Or.inl (key (hx 0 I0).1 (e.trans (hx 0 I0).2))
    · exact Or.inr (key (hx' 0 I0).1 (e.trans (hx' 0 I0).2))
  have hpos : ∀ t ∈ Icc (-1 : ℝ) 1, realPt (x t) = realPt (s.sign * |x t|) := fun t ht => congrArg realPt (ray_abs (hx t ht).1)
  have hjI : j ∈ Icc (0 : ℝ) 1 := by rcases hj with rfl | rfl <;> norm_num
  obtain ⟨p1, p2, p3, -⟩ := vert_conn hQ (Or.inl rfl)
  obtain ⟨m1, m2, m3, -⟩ := vert_conn hQ (Or.inr rfl)
  have hfc := fitDom_subset_closure hQ
  by_cases hb : s' = s ∧ |x 0| < |x' 0|
  · -- inwards from the far side
    have hin : Disjoint (inw s |x 1|) (Q.gate 0 '' transverse) := by
      rw [disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hg
      rcases hline s r hr.1 hg with ⟨-, e⟩ | ⟨-, e⟩
      · linarith [hr.2]
      · linarith [hr.2, hb.2]
    have q1 : Q.gate 0 ⟨1, j⟩ ∈ (fun v : ℝ => Q.gate 0 ⟨1, v⟩) '' Icc 0 1 := ⟨j, hjI, rfl⟩
    have q2 : Q.gate 0 ⟨1, j⟩ ∈ inw s |x 1| := ⟨|x 1|, ⟨abs_nonneg _, le_rfl⟩, ((hx 1 I1).2.trans (hpos 1 I1)).symm⟩
    have hE := IsPreconnected.union (Q.gate 0 ⟨1, j⟩) q1 q2 p1 (inw_conn s |x 1|)
    refine (no_join hQ hE (union_subset (p3.trans hfc) (inw_cl _ _)) (disjoint_union_left.2 ⟨p2, hin⟩)
      (Or.inl ⟨1 / 2, half_mem, rfl⟩)).1 (Or.inr ⟨0, ⟨le_rfl, abs_nonneg _⟩, ?_⟩)
    simp [realPt]
  · -- outwards from the near side
    have hout : Disjoint (outw s |x (-1)|) (Q.gate 0 '' transverse) := by
      rw [disjoint_left]
      rintro _ (⟨r, hr, rfl⟩ | rfl) hg
      · have hr' : |x (-1)| ≤ r := hr
        rcases hline s r ((abs_nonneg _).trans hr') hg with ⟨-, e⟩ | ⟨e1, e⟩
        · linarith
        · exact hb ⟨e1.symm, by linarith⟩
      · exact (connectedComponentIn_subset _ _ hcap).2 hg
    set E0 := connectedComponentIn (closure half \ (Q.gate 0 '' transverse)) (Q.gate 0 (1 + rCenter)) with hE0
    have hfar : Q.gate 0 ⟨1, 1 / 2⟩ ∈ E0 := by
      rw [← far_eq]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hcap⟩)
    have q1 : Q.gate 0 ⟨-1, j⟩ ∈ (fun v : ℝ => Q.gate 0 ⟨-1, v⟩) '' Icc 0 1 := ⟨j, hjI, rfl⟩
    have q2 : Q.gate 0 ⟨-1, j⟩ ∈ outw s |x (-1)| :=
      Or.inl ⟨|x (-1)|, self_mem_Ici, ((hx (-1) Im).2.trans (hpos (-1) Im)).symm⟩
    have hE1 := IsPreconnected.union (Q.gate 0 ⟨-1, j⟩) q1 q2 m1 (outw_conn s |x (-1)|)
    have hE2 := IsPreconnected.union pole (Or.inr (Or.inr rfl)) hcap hE1 isPreconnected_connectedComponentIn
    refine (no_join hQ hE2 (union_subset (union_subset (m3.trans hfc) (outw_cl _ _))
      ((connectedComponentIn_subset _ _).trans sdiff_subset)) (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨m2, hout⟩,
        disjoint_left.2 fun q hq => (connectedComponentIn_subset _ _ hq).2⟩) (Or.inr hfar)).2 (Or.inl (Or.inl ⟨1 / 2, half_mem, rfl⟩))

/-- **From one rail the line runs from the far side of the gate to the pole.** -/
theorem far_rail (hQ : Partition.validW Q N B δ) (hcap : Q.inCap 0 pole) : ∃ (s : Side) (y₁ : ℝ), y₁ ∈ s.ray ∧
    realPt y₁ ∈ (fun v : ℝ => Q.gate 0 ⟨1, v⟩) '' Icc 0 1 ∧
      ∀ z ∈ Q.gate 0 '' transverse, z ∉ half → ∃ (s' : Side) (y : ℝ), y ∈ s'.ray ∧ z = realPt y ∧ (s' = s → |y| < |y₁|) := by
  have I0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have I1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hw := fun z hz hn => wall_line hQ (z := z) hz hn
  obtain ⟨s, x, hx, hm⟩ := rail_data hQ (j := 0) (Or.inl rfl)
  obtain ⟨s', x', hx', hm'⟩ := rail_data hQ (j := 1) (Or.inr rfl)
  have g0 := rail_grows hQ hcap (Or.inl rfl) (Or.inr rfl) hw hx hm
  have g1 := rail_grows hQ hcap (Or.inr rfl) (Or.inl rfl) (fun z hz hn => (hw z hz hn).symm) hx' hm'
  by_cases h : s' = s ∧ |x 0| < |x' 0|
  · refine ⟨s', x' 1, (hx' 1 I1).1, ⟨1, ⟨zero_le_one, le_rfl⟩, (hx' 1 I1).2⟩, fun z hz hn => ?_⟩
    rcases hw z hz hn with e | e
    · exact ⟨s, x 0, (hx 0 I0).1, e.trans (hx 0 I0).2, fun _ => h.2.trans g1⟩
    · exact ⟨s', x' 0, (hx' 0 I0).1, e.trans (hx' 0 I0).2, fun _ => g1⟩
  · refine ⟨s, x 1, (hx 1 I1).1, ⟨0, ⟨le_rfl, zero_le_one⟩, (hx 1 I1).2⟩, fun z hz hn => ?_⟩
    rcases hw z hz hn with e | e
    · exact ⟨s, x 0, (hx 0 I0).1, e.trans (hx 0 I0).2, fun _ => g0⟩
    · exact ⟨s', x' 0, (hx' 0 I0).1, e.trans (hx' 0 I0).2, fun k => (not_lt.1 fun l => h ⟨k, l⟩).trans_lt g0⟩

end Lib.N11_4Rus
end IGBlueprint
