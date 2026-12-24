import IGBlueprint.Lib.N11_4TgnAlt

/-! # Node 11.4, the banks of the alternative chord: the plane theorem

`Shore`: a chart `Φ` of `V` from the tip to the goal; a connected set `S` (the slit) with the tip, which reaches the line; a set `Y` (what is at the
first end: closings, flanks, the wall there), and for each side of the chart a set `Z s` (the late part of the flank of that side, closed up at the
other end) and a part `W s` of the wall at the other end.  Each side sees a late point of its own flank (`see`).
`other_side`: then no side sees the set `Z` of the other side, but for the goal; `wall_seen`: and no point of the wall away from these sets. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F
open IGBlueprint.R11w.Rrd (below below_conn below_half compl_below)
open IGBlueprint.Lib.N11_4Rch (turn_turn turn_inj)

theorem turn_cl (e : End) {p : Sph} (h : p ∈ closure half) : e.turn p ∈ closure half :=
  map_mem_closure (turnHomeo e).continuous h fun q hq => (turn_mem_half e q).2 hq

theorem goal_line (e : End) : e.turn (pt 0) ∉ half := fun h => by
  obtain ⟨w, hw, h'⟩ := (turn_mem_half e (pt 0)).1 h
  rw [OnePoint.coe_injective h'] at hw
  exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)

/-- A connected set which reaches the line, together with the lower half plane and any points of the line. -/
theorem hub {S F : Set Sph} (hS : IsPreconnected S) {r : Sph} (hr : r ∈ S) (hr' : r ∉ half) (hF : F ⊆ halfᶜ) :
    IsPreconnected (S ∪ (below ∪ F)) := by
  have h : IsPreconnected (below ∪ insert r F) := below_conn.subset_closure subset_union_left
    (union_subset subset_closure (insert_subset (compl_below hr') (hF.trans compl_below)))
  have e : S ∪ (below ∪ F) = S ∪ (below ∪ insert r F) := by
    ext p
    simp only [mem_union, mem_insert_iff]
    constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro (h | h | rfl | h)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inl hr, Or.inr (Or.inr h)]
  rw [e]
  exact hS.union r hr (Or.inr (Or.inl rfl)) h

/-- Two points of the line are joined below it. -/
theorem jn_under (e : End) {w : Sph} (hc : w ∈ closure half) (hn : w ∉ half) (h0 : w ≠ e.turn (pt 0)) (h1 : w ≠ e.turn pole) :
    Jn ((closure half)ᶜ ∪ {e.turn (pt 0), w}) (e.turn (pt 0)) w := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, e.turn w = realPt x := by
    have k1 : e.turn w ≠ pole := fun k => h1 (by rw [← k, turn_turn])
    have k2 := turn_cl e hc
    have k3 : e.turn w ∉ half := fun k => hn ((turn_mem_half e w).1 k)
    generalize e.turn w = q at k1 k2 k3
    induction q using OnePoint.rec with
    | infty => exact absurd rfl k1
    | coe z =>
      have h2 : 0 ≤ z.im := im_nonneg_of_mem_closure_half k2
      have h3 : ¬ 0 < z.im := fun k => k3 ⟨z, k, rfl⟩
      exact ⟨z.re, congrArg pt (Complex.ext rfl (by simpa using le_antisymm (not_lt.1 h3) h2))⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    refine h0 ?_
    rw [← turn_turn e w, hx, N7_3Fin.realPt_zero]
  have ew : w = e.turn (realPt x) := by rw [← hx, turn_turn]
  set γ : ℝ → ℂ := fun t => ⟨x * t, -(t * (1 - t))⟩ with hγ
  have hγc : Continuous γ := by
    have h : γ = fun t : ℝ => ((x * t : ℝ) : ℂ) + ((-(t * (1 - t)) : ℝ) : ℂ) * Complex.I := by
      ext t
      apply Complex.ext <;> simp [hγ]
    rw [h]; fun_prop
  have g0 : γ 0 = 0 := by apply Complex.ext <;> simp [hγ]
  have g1 : γ 1 = (x : ℂ) := by apply Complex.ext <;> simp [hγ]
  refine ⟨fun t => e.turn (pt (γ t)), ((turnHomeo e).continuous.comp (OnePoint.continuous_coe.comp hγc)).continuousOn, fun s _ t _ h => ?_,
    by simp only [g0], by simp only [g1]; exact ew.symm, fun t ht => ?_⟩
  · have h2 : γ s = γ t := OnePoint.coe_injective (turn_inj e h)
    exact mul_left_cancel₀ hx0 (congrArg Complex.re h2)
  · rcases ht.1.eq_or_lt with rfl | h2
    · right; left; simp only [g0]
    rcases ht.2.eq_or_lt with rfl | h3
    · right; right; simp only [g1]; exact ew.symm
    · left
      intro k
      have k2 := turn_cl e k
      simp only [turn_turn] at k2
      have h4 : 0 ≤ (γ t).im := im_nonneg_of_mem_closure_half k2
      have h5 : (γ t).im = -(t * (1 - t)) := rfl
      nlinarith [mul_pos h2 (sub_pos.2 h3)]

/-- What the two sides of a chart look at. -/
structure Shore (e : End) (Φ : SphereMap) (V S Y : Set Sph) (E Z W : Side → Set Sph) : Prop where
  chart : Extended Φ half V
  sub : V ⊆ half
  goal : Φ pole = e.turn (pt 0)
  slit : IsPreconnected S
  clS : S ⊆ closure half
  tip : Φ (pt 0) ∈ S
  root : ∃ r ∈ S, r ∉ half
  offS : Disjoint S V
  offY : Disjoint Y V
  offZ : ∀ s, Disjoint (Z s) V
  goalS : e.turn (pt 0) ∉ S
  goalY : e.turn (pt 0) ∉ Y
  first : e.turn pole ∈ Y
  clY : Y ⊆ closure half
  clZ : ∀ s, Z s ⊆ closure half
  lateZ : ∀ s, E s ⊆ Z s
  lateY : ∀ s, E s ⊆ Y
  slitZ : ∀ s, Disjoint (Z s \ {e.turn (pt 0)}) S
  arcZ : ∀ s, ∀ p ∈ Z s \ {e.turn (pt 0)}, ∀ q ∈ Z s \ {e.turn (pt 0)}, Wj (Z s \ {e.turn (pt 0)}) p q
  arcY : ∀ p ∈ Y, ∀ q ∈ Y, Wj Y p q
  arcW : ∀ s, ∀ y ∈ E s, Jn (Z s ∪ W s) (e.turn (pt 0)) y
  wall : ∀ s, W s ⊆ closure half \ half
  slitW : ∀ s, Disjoint (W s) S
  farZ : ∀ s, e.turn pole ∉ Z s ∪ W s
  see : ∀ s : Side, ∃ v : ℝ, 0 < v ∧ Φ (realPt (s.sign * v)) ∈ E s

namespace Shore
variable {e : End} {Φ : SphereMap} {V S Y : Set Sph} {E Z W : Side → Set Sph}

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem below_cl {A B : Set Sph} (hA : A ⊆ closure half) (h : Disjoint A B) : Disjoint A (B ∪ below) :=
  h.union_right (below_half.symm.mono_left hA)

theorem below_off (h : Shore e Φ V S Y E Z W) : Disjoint below V := below_half.mono_right (h.sub.trans subset_closure)

theorem line_offV (h : Shore e Φ V S Y E Z W) {F : Set Sph} (hF : F ⊆ halfᶜ) : Disjoint F V :=
  disjoint_left.2 fun _ hp hv => hF hp (h.sub hv)

/-- **No side sees the late part of the other flank.** -/
theorem other_side (h : Shore e Φ V S Y E Z W) {s : Side} {u : ℝ} (hu : 0 < u) (hp : Φ (realPt (s.sign * u)) ∈ Z s.opp) :
    Φ (realPt (s.sign * u)) = e.turn (pt 0) := by
  by_contra hne
  obtain ⟨v, hv, hy⟩ := h.see s.opp
  obtain ⟨r, hr, hr'⟩ := h.root
  have hF : ({e.turn (pt 0)} : Set Sph) ⊆ halfᶜ := singleton_subset_iff.2 (goal_line e)
  have hy' : Φ (realPt (s.opp.sign * v)) ≠ e.turn (pt 0) := fun k => h.goalY (k ▸ h.lateY _ hy)
  refine two_sides (N := S ∪ (below ∪ {e.turn (pt 0)})) (A := Z s.opp \ {e.turn (pt 0)}) h.chart h.sub h.goal (hub h.slit hr hr' hF) ?_
    ((h.offZ _).mono_left sdiff_subset) ?_ (Or.inl h.tip) (Or.inr (Or.inr h.goal)) hu hv
    (h.arcZ s.opp _ ⟨hp, hne⟩ _ ⟨h.lateZ _ hy, hy'⟩)
  · exact h.offS.union_left (h.below_off.union_left (h.line_offV hF))
  · refine (h.slitZ _).union_right ((below_half.symm.mono_left (sdiff_subset.trans (h.clZ _))).union_right ?_)
    exact disjoint_left.2 fun _ hq hq' => hq.2 hq'

/-- **The slit meets what is at the first end.** -/
theorem meet (h : Shore e Φ V S Y E Z W) : (S ∩ Y).Nonempty := by
  by_contra hne
  obtain ⟨v, hv, hy⟩ := h.see .left
  obtain ⟨v', hv', hy'⟩ := h.see .right
  obtain ⟨r, hr, hr'⟩ := h.root
  have hF : ({e.turn (pt 0)} : Set Sph) ⊆ halfᶜ := singleton_subset_iff.2 (goal_line e)
  refine two_sides (N := S ∪ (below ∪ {e.turn (pt 0)})) (A := Y) (s := .left) h.chart h.sub h.goal (hub h.slit hr hr' hF) ?_
    h.offY ?_ (Or.inl h.tip) (Or.inr (Or.inr h.goal)) hv hv' (h.arcY _ (h.lateY _ hy) _ (h.lateY _ hy'))
  · exact h.offS.union_left (h.below_off.union_left (h.line_offV hF))
  · refine (disjoint_iff_inter_eq_empty.2 (inter_comm S Y ▸ not_nonempty_iff_eq_empty.1 hne)).union_right
      ((below_half.symm.mono_left h.clY).union_right (disjoint_singleton_right.2 h.goalY))

theorem connY (h : Shore e Φ V S Y E Z W) : IsPreconnected Y := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  rcases h.arcY p hp q hq with ⟨rfl, -⟩ | ⟨γ, h1, -, h3, h4, h5⟩
  · exact ⟨{p}, singleton_subset_iff.2 hp, rfl, rfl, isPreconnected_singleton⟩
  · exact ⟨γ '' Icc 0 1, image_subset_iff.2 h5, ⟨0, ⟨le_rfl, zero_le_one⟩, h3⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, h4⟩, isPreconnected_Icc.image _ h1⟩

/-- **The wall which is seen.** -/
theorem wall_seen (h : Shore e Φ V S Y E Z W) {s : Side} {u : ℝ} (hu : 0 < u) (hw : Φ (realPt (s.sign * u)) ∈ closure half \ half) :
    Φ (realPt (s.sign * u)) ∈ S ∪ Y ∪ Z s ∪ W s ∪ {e.turn (pt 0)} := by
  by_contra hne
  simp only [mem_union, not_or] at hne
  obtain ⟨⟨⟨⟨nS, nY⟩, nZ⟩, nW⟩, ng⟩ := hne
  obtain ⟨v, hv, hy⟩ := h.see s
  obtain ⟨r, hr, hr'⟩ := h.root
  have huv : u ≠ v := by rintro rfl; exact nY (h.lateY _ hy)
  rcases lt_or_gt_of_ne huv with huv | huv
  · -- before the late point: an arc below the line from the goal
    have nf : Φ (realPt (s.sign * u)) ≠ e.turn pole := fun k => nY (k ▸ h.first)
    obtain ⟨q, hqS, hqY⟩ := h.meet
    refine past (N := S ∪ Y) h.chart h.sub h.goal (h.slit.union q hqS hqY h.connY) (h.offS.union_left h.offY)
      (A := (closure half)ᶜ ∪ {e.turn (pt 0), Φ (realPt (s.sign * u))}) ?_ ?_ ?_ s hu huv (jn_under e hw.1 hw.2 ng nf) (Or.inl h.tip)
      (Or.inr (h.lateY _ hy))
    · refine Disjoint.union_left (disjoint_left.2 fun p h1 h2 => h1 (subset_closure (h.sub h2))) (h.line_offV ?_)
      rintro _ (rfl | rfl)
      exacts [goal_line e, hw.2]
    · refine disjoint_left.2 ?_
      rintro p (h1 | rfl | rfl) (h2 | h2)
      exacts [h1 (h.clS h2), h1 (h.clY h2), h.goalS h2, h.goalY h2, nS h2, nY h2]
    · rintro (h1 | h1 | h1)
      exacts [h1 (h.clY h.first), h.goalY (h1 ▸ h.first), nf h1.symm]
  · refine past (N := S ∪ (below ∪ {Φ (realPt (s.sign * u))})) h.chart h.sub h.goal (hub h.slit hr hr' (singleton_subset_iff.2 hw.2)) ?_
      (A := Z s ∪ W s) ?_ ?_ (h.farZ s) s hv huv (h.arcW s _ hy) (Or.inl h.tip) (Or.inr (Or.inr rfl))
    · exact h.offS.union_left (h.below_off.union_left (h.line_offV (singleton_subset_iff.2 hw.2)))
    · exact (h.offZ s).union_left (h.line_offV fun p hp => (h.wall s hp).2)
    · refine Disjoint.union_right ?_ (Disjoint.union_right ?_ ?_)
      · refine Disjoint.union_left (disjoint_left.2 fun p h1 h2 => ?_) (h.slitW s)
        by_cases k : p = e.turn (pt 0)
        · exact h.goalS (k ▸ h2)
        · exact disjoint_left.1 (h.slitZ s) ⟨h1, k⟩ h2
      · exact below_half.symm.mono_left (union_subset (h.clZ s) fun p hp => (h.wall s hp).1)
      · exact disjoint_singleton_right.2 fun k => k.elim nZ nW

end Shore
end IGBlueprint.Lib.N11_4Tgn
