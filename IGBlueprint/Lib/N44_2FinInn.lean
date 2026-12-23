import IGBlueprint.Lib.N44_2FinOne

/-!
# Node 44.2, step `EdgeStep`: between the edges the chart runs along the arms
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N43_5Fin (Arcs off off2 isClosed_trace')

variable {z : ℂ} {L R : Curve} {X : HalfPath} {t : ℝ≥0} {e p p' : ℝ}

theorem closed_fin (c : Curve) : IsClosed c.finiteTrace := (isClosed_trace' c).preimage OnePoint.continuous_coe

/-- A rational number, not zero, between two different numbers. -/
theorem exists_rat_ne {a b : ℝ} (h : a < b) : ∃ q : ℚ, a < q ∧ (q : ℝ) < b ∧ q ≠ 0 := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  by_cases h0 : q = 0
  · obtain ⟨r, h3, h4⟩ := exists_rat_btwn h2
    refine ⟨r, h1.trans h3, h4, fun h5 => ?_⟩
    rw [h0, h5] at h3; exact lt_irrefl _ h3
  · exact ⟨q, h1, h2, h0⟩

namespace Frame

theorem closed2 (L R : Curve) : IsClosed (L.finiteTrace ∪ R.finiteTrace) := (closed_fin L).union (closed_fin R)

/-- A half ball which misses the arms and touches the part which is not swallowed belongs to it. -/
theorem half_ball (G : Frame X t e z L R p p') {q : ℝ} (hc : (q : ℂ) ∈ closure (Ve X t e)) (h1 : (q : ℂ) ∉ L.finiteTrace) (h2 : (q : ℂ) ∉ R.finiteTrace) :
    ∃ r > 0, ball (q : ℂ) r ∩ H ⊆ Ve X t e := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 ((closed2 L R).isOpen_compl.mem_nhds (show (q : ℂ) ∈ (L.finiteTrace ∪ R.finiteTrace)ᶜ from fun h => h.elim h1 h2))
  refine ⟨r, hr, ?_⟩
  obtain ⟨v, hvb, hv⟩ := Metric.mem_closure_iff.1 hc r hr
  have hvm : v ∈ ball (q : ℂ) r ∩ H := ⟨by rw [mem_ball, dist_comm]; exact hv, (G.sub hvb).1⟩
  have hconv : Convex ℝ (ball (q : ℂ) r ∩ H) := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hsub : ball (q : ℂ) r ∩ H ⊆ off2 L R := fun w hw => ⟨hw.2, hb hw.1⟩
  obtain ⟨v₀, -, hV⟩ := G.comp
  rw [hV] at hvb ⊢
  rw [connectedComponentIn_eq hvb]
  exact hconv.isPreconnected.subset_connectedComponentIn hvm hsub

/-- **Between the edges some boundary value is in the half-plane.** -/
theorem exists_half (G : Frame X t e z L R p p') {α β : ℝ} (h : α < β) (hE : Ioo α β ⊆ Ioo (X.edge .left t) (X.edge .right t))
    (hn : ∀ y ∈ Ioo α β, Fi X t y ≠ -e) : ∃ y ∈ Ioo α β, Fe X t e y ∈ H := by
  by_contra hcon
  push Not at hcon
  have him : ∀ y ∈ Ioo α β, (Fe X t e y).im = 0 := fun y hy => le_antisymm (not_lt.1 (hcon y hy)) (G.im_nonneg (hn y hy))
  obtain ⟨u₁, hu₁⟩ := nonempty_Ioo.2 h
  obtain ⟨u₂, hu₂, hne⟩ := G.ne_const h hn (Fe X t e u₁)
  have hg : ContinuousOn (fun y : ℝ => (Fe X t e y).re) (Ioo α β) := fun y hy =>
    (Complex.continuous_re.continuousAt.comp (G.contAt (hn y hy)).1).continuousWithinAt
  have hre : (Fe X t e u₁).re ≠ (Fe X t e u₂).re := fun h' => hne (Complex.ext h'.symm ((him _ hu₂).trans (him _ hu₁).symm))
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℚ, (q : ℝ) ∈ uIcc (Fe X t e u₁).re (Fe X t e u₂).re ∧ q ≠ 0 := by
    rcases lt_or_gt_of_ne hre with h' | h'
    · obtain ⟨q, a, b, c⟩ := exists_rat_ne h'
      exact ⟨q, Icc_subset_uIcc ⟨a.le, b.le⟩, c⟩
    · obtain ⟨q, a, b, c⟩ := exists_rat_ne h'
      exact ⟨q, Icc_subset_uIcc' ⟨a.le, b.le⟩, c⟩
  obtain ⟨u, hu, hue⟩ := intermediate_value_uIcc (hg.mono (ordConnected_Ioo.uIcc_subset hu₁ hu₂)) hq
  have huI := ordConnected_Ioo.uIcc_subset hu₁ hu₂ hu
  have hq1 : Fe X t e u = ((q : ℝ) : ℂ) := Complex.ext (by simpa using hue) (by simpa using him u huI)
  set x := Fi X t u with hx
  have hxe : x ≠ -e := hn u huI
  have h1 : psi e x = ((q : ℝ) : ℂ) := by rw [← (Fe_val G.va (by simp) hxe).2, hq1]
  have hxi : x.im = 0 := by
    have h2 := congrArg Complex.im h1
    rw [psi_im hxe, Complex.ofReal_im, div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · exact (mul_eq_zero.1 h2).resolve_left (by simpa using G.ne)
    · exact absurd (normSq_eq_zero.1 h2) (sum_ne hxe)
  have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hxi)
  have hx0 : x.re ≠ 0 := fun h0 => by
    rw [hxr, h0, psi_val (fun h' => G.ne (by simpa using h'))] at h1
    simp at h1
    exact hq0 (by exact_mod_cast h1.symm)
  have hT := inner_touch G.va (hE huI) (hx.symm.trans hxr) hx0
  rw [← hxr] at hT
  have hqc : ((q : ℝ) : ℂ) ∈ closure (Ve X t e) := by rw [← hq1]; exact (G.bdry hxe).1
  obtain ⟨r, hr, hb⟩ := G.half_ball hqc (G.roughL q) (G.roughR q)
  have h3 : ∀ᶠ v in 𝓝 x, psi e v ∈ ball ((q : ℝ) : ℂ) r := (psi_cont hxe).eventually_mem (by rw [h1]; exact ball_mem_nhds _ hr)
  obtain ⟨v, hv, hvT, hvH⟩ := mem_closure_iff_nhds.1 (G.dense x hT) _ h3
  obtain ⟨v', hv', he⟩ := hb ⟨hv, psi_H G.ne hvH⟩
  have h4 := psi_inj G.ne (H_ne' hv'.1) (H_ne' hvH) he
  exact track_hull (X := X) hvT (h4 ▸ hv')

/-- The boundary value is the seed at no more than one point. -/
theorem seed_once (G : Frame X t e z L R p p') {x y : ℝ} (hx : fr X t e (realPt x) = pt z) (hy : fr X t e (realPt y) = pt z) : x = y :=
  one_access G.arcs G.comp G.ext hx hy

/-- The arm of the side `s`. -/
def armS (s : Side) (L R : Curve) : Curve := s.select L R

/-- **Between the edges** each interval contains an interval on which the chart runs along one arm. -/
theorem inner (G : Frame X t e z L R p p') {α β : ℝ} (h : α < β) (hE : Ioo α β ⊆ Ioo (X.edge .left t) (X.edge .right t)) :
    ∃ s α' β', α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧ ∀ y ∈ Ioo α' β', Fi X t y ≠ -e ∧ pt (Fe X t e y) ∈ half ∧ pt (Fe X t e y) ∈ (armS s L R).trace := by
  obtain ⟨a₁, b₁, h1, h2, h3, hn⟩ := G.fin_val h
  obtain ⟨y₀, hy₀, hH⟩ := G.exists_half h2 ((Ioo_subset_Ioo h1 h3).trans hE) hn
  have hO : ∀ᶠ y : ℝ in 𝓝 y₀, y ∈ Ioo a₁ b₁ ∧ Fe X t e y ∈ H :=
    (show ∀ᶠ y in 𝓝 y₀, y ∈ Ioo a₁ b₁ from isOpen_Ioo.mem_nhds hy₀).and ((G.contAt (hn y₀ hy₀)).1.eventually_mem (QuantumZipper.isOpen_H.mem_nhds hH))
  obtain ⟨a₂, b₂, hy₂, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
  obtain ⟨y₁, hy₁, hne⟩ := G.ne_const (hy₂.1.trans hy₂.2) (fun y hy => hn y (h4 hy).1) z
  have key : ∀ (s : Side) (A B : Curve), pt (Fe X t e y₁) ∉ B.trace → (∀ y, Fi X t (y:ℝ) ≠ -e → Fe X t e (y:ℝ) ∈ H → Fe X t e (y:ℝ) ∈ A.finiteTrace ∨ Fe X t e (y:ℝ) ∈ B.finiteTrace) →
      ∃ α' β', α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧ ∀ y ∈ Ioo α' β', Fi X t y ≠ -e ∧ pt (Fe X t e y) ∈ half ∧ pt (Fe X t e y) ∈ A.trace := fun s A B hB hor => by
    have h5 : ∀ᶠ y : ℝ in 𝓝 y₁, y ∈ Ioo a₂ b₂ ∧ Fe X t e y ∉ B.finiteTrace :=
      (show ∀ᶠ y in 𝓝 y₁, y ∈ Ioo a₂ b₂ from isOpen_Ioo.mem_nhds hy₁).and ((G.contAt (hn y₁ (h4 hy₁).1)).1.eventually_mem ((closed_fin B).isOpen_compl.mem_nhds hB))
    obtain ⟨a₃, b₃, hy₃, h6⟩ := mem_nhds_iff_exists_Ioo_subset.1 h5
    have h7 : Icc a₃ b₃ ⊆ Icc a₁ b₁ := by
      have e1 := closure_mono (h6 : Ioo a₃ b₃ ⊆ _)
      rw [closure_Ioo (hy₃.1.trans hy₃.2).ne] at e1
      refine e1.trans ?_
      rw [← closure_Ioo h2.ne]
      exact closure_mono fun y hy => (h4 hy.1).1
    have h8 := h7 ⟨le_rfl, (hy₃.1.trans hy₃.2).le⟩
    have h9 := h7 ⟨(hy₃.1.trans hy₃.2).le, le_rfl⟩
    refine ⟨a₃, b₃, h1.trans h8.1, hy₃.1.trans hy₃.2, h9.2.trans h3, fun y hy => ?_⟩
    obtain ⟨h10, h11⟩ := h6 hy
    have h12 := h4 h10
    exact ⟨hn y h12.1, ⟨_, h12.2, rfl⟩, (hor y (hn y h12.1) h12.2).resolve_right h11⟩
  have hz1 : pt (Fe X t e y₁) ∉ L.trace ∩ R.trace := by
    rw [G.arcs.meet]; exact fun h => hne (OnePoint.coe_injective h)
  by_cases hR : pt (Fe X t e y₁) ∈ R.trace
  · obtain ⟨a, b, h⟩ := key .right R L (fun h => hz1 ⟨h, hR⟩) fun y h1 h2 => (G.on_arm h1 h2).symm
    exact ⟨.right, a, b, h⟩
  · obtain ⟨a, b, h⟩ := key .left L R hR fun y h1 h2 => G.on_arm h1 h2
    exact ⟨.left, a, b, h⟩

end Frame

end IGBlueprint.Lib.N44_2Fin
