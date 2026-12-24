import IGBlueprint.Lib.N11_4TglTrf
import IGBlueprint.Lib.N7_3Fin

/-! # Node 11.4, `LaneAgree`: one chord in a lane

`reg_max`: a connected set off the cut which meets the region lies in it. `start`: a bank leaves the common set for the last time at the base of its strand.
`near_base`: beyond this there are points of the bank on the first piece of the strand. `reach`: a point of a bank in a window is joined, on the side of the
other lane and off the common set and the goal, to its strand. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgb IGBlueprint.Lib.N11_4Rdm2

local notation "I" => Icc (0 : ℝ) 1

variable {a b c : ChordData} {e₀ e₁ : End} {h₀ h₁ : ℝ} {K₀ : Set Sph} {K₁ : Side → Set Sph} {k m n : Side → ℝ → Sph}

/-- A chord alone in its lane. -/
structure One (c : ChordData) (e₀ e₁ : End) (K₀ : Set Sph) (K₁ : Side → Set Sph) (k : Side → ℝ → Sph) : Prop where
  C : LaneChord c e₀ e₁ K₀ K₁ k
  S : Strands K₀ K₁ (e₁.turn (pt 0)) k
  k0 : IsCompact K₀
  k1 : ∀ t, IsCompact (K₁ t)
  g1 : ∀ t, e₁.turn (pt 0) ∈ K₁ t

theorem one_a (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) : One a e₀ e₁ K₀ K₁ m := ⟨L.left, L.strands, L.compact₀, L.compact₁, L.goal₁⟩
theorem one_b (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) : One b e₀ e₁ K₀ K₁ n := ⟨L.right, L.strands', L.compact₀, L.compact₁, L.goal₁⟩

/-- The bank on the side `σ`. -/
def bk (c : ChordData) (σ : Side) (x : ℝ) : Sph := c.f (realPt (σ.sign * x))

namespace One
variable (H : One c e₀ e₁ K₀ K₁ k)
include H

theorem off : Disjoint c.region (cut K₀ K₁ k) := by
  obtain ⟨z, -, e⟩ := H.C.region
  rw [e]; exact disjoint_left.2 fun w hw h => (connectedComponentIn_subset _ _ hw).2 h

theorem op : IsOpen c.region := H.C.good.2.1.1.2.1.1

theorem conn : IsPreconnected c.region := by
  obtain ⟨z, -, e⟩ := H.C.region
  rw [e]; exact isPreconnected_connectedComponentIn

theorem side_cut (t : Side) : laneSide K₁ k t ⊆ cut K₀ K₁ k := fun _ hw => Or.inr (mem_iUnion.2 ⟨t, hw⟩)

theorem bk_mem (σ : Side) {x : ℝ} (hx : 0 ≤ x) : bk c σ x ∈ K₀ ∪ laneSide K₁ k (departSide e₀ σ) := by
  rcases hx.eq_or_lt with h | h
  · subst h
    have : bk c σ 0 = c.launch := by show c.f (realPt (σ.sign * 0)) = c.f (pt 0); rw [mul_zero, N11_4Rtw.zero_real]
    rw [this]; exact Or.inl H.C.launch
  · refine H.C.banks σ ⟨_, ⟨σ.sign * x, ?_, rfl⟩, rfl⟩
    show 0 < σ.sign * (σ.sign * x)
    cases σ <;> simp [Side.sign, h]

theorem line (x : ℝ) : c.f (realPt x) ∈ cut K₀ K₁ k := by
  have : ∃ σ : Side, ∃ y : ℝ, 0 ≤ y ∧ x = σ.sign * y := by
    rcases le_total 0 x with h | h
    · exact ⟨.right, x, h, by simp [Side.sign]⟩
    · exact ⟨.left, -x, by linarith, by simp [Side.sign]⟩
  obtain ⟨σ, y, hy, rfl⟩ := this
  rcases H.bk_mem σ hy with h | h
  · exact Or.inl h
  · exact H.side_cut _ h

theorem goal_mem : c.f pole ∈ cut K₀ K₁ k := by
  have : c.f pole = e₁.turn (pt 0) := H.C.goal
  rw [this]; exact H.side_cut .left (Or.inr (H.g1 _))

theorem cl_reg : closure c.region ⊆ c.f '' closure half := by
  refine closure_minimal (image_mono subset_closure) ?_
  exact (isClosed_closure.isCompact.image_of_continuousOn H.C.good.2.1.2).isClosed

theorem in_half {p : Sph} (hp : p ∈ closure half) : c.f p ∈ closure half := by
  have h1 : c.f p ∈ closure (c.f '' half) := (H.C.good.2.1.2 p hp).mono subset_closure |>.mem_closure_image hp
  exact closure_mono H.C.good.2.2 h1

/-- **The region is a component.** -/
theorem reg_max {D : Set Sph} (hD : IsPreconnected D) (hd : Disjoint D (cut K₀ K₁ k)) (hn : (D ∩ c.region).Nonempty) : D ⊆ c.region := by
  refine hD.subset_of_closure_inter_subset H.op hn ?_
  rintro w ⟨h1, h2⟩
  obtain ⟨p, hp, rfl⟩ := H.cl_reg h1
  rcases N14_1FinTrcFwd.half_cases hp with h | rfl | ⟨x, rfl⟩
  · exact ⟨p, h, rfl⟩
  · exact absurd H.goal_mem (disjoint_left.1 hd h2)
  · exact absurd (H.line x) (disjoint_left.1 hd h2)

theorem not_goal {p : Sph} (hp : p ∈ closure half) (hne : p ≠ pole) : c.f p ≠ e₁.turn (pt 0) := fun h => by
  have hg : c.f pole = e₁.turn (pt 0) := H.C.goal
  exact hne (chord_unique H.C.good (v := pole) (hg ▸ H.C.tight) pole_mem_closure_half hp (h.trans hg.symm))

theorem base_ne (t : Side) : k t 0 ∉ K₁ t := H.S.inner t 0 ⟨le_rfl, zero_lt_one⟩

theorem K_disj (t : Side) {w : Sph} (h : w ∈ K₁ t) : w ∉ K₀ := fun h' => H.base_ne t ((H.S.root t ⟨Or.inr h, h'⟩ : w = _) ▸ h)

theorem bk_cont (σ : Side) : Continuous (bk c σ) := by
  have h1 : Continuous fun x : ℝ => realPt (σ.sign * x) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
  exact H.C.good.2.1.2.comp_continuous h1 fun x => N14_1FinTrcFwd.real_closed _

theorem side_cl (t : Side) : IsClosed (laneSide K₁ k t) := (arc_closed H.S t).union (H.k1 t).isClosed

omit H in
/-- The last time in a closed set. -/
theorem last {β : ℝ → Sph} (hβ : Continuous β) {F : Set Sph} (hF : IsClosed F) {R r : ℝ} (hr : r ≤ R) (h0 : β r ∈ F) :
    ∃ x₁ ∈ Icc r R, β x₁ ∈ F ∧ ∀ x ∈ Ioc x₁ R, β x ∉ F := by
  obtain ⟨x₁, ⟨h1, h2⟩, h3⟩ := (isCompact_Icc.inter_right (hF.preimage hβ)).exists_isGreatest (⟨r, ⟨le_rfl, hr⟩, h0⟩ : (Icc r R ∩ β ⁻¹' F).Nonempty)
  exact ⟨x₁, h1, h2, fun x hx h => absurd (h3 ⟨⟨h1.1.trans hx.1.le, hx.2⟩, h⟩) hx.1.not_ge⟩

omit H in
/-- A limit from the right lies in the closed set. -/
theorem from_right {β : ℝ → Sph} (hβ : Continuous β) {F : Set Sph} (hF : IsClosed F) {x R : ℝ} (hx : x < R) (h : ∀ y ∈ Ioc x R, β y ∈ F) : β x ∈ F := by
  have h1 : Tendsto β (𝓝[>] x) (𝓝 (β x)) := hβ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hF.mem_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT hx] with y hy using h y hy

/-- **The last time on the common set.** -/
theorem start (σ : Side) {R : ℝ} (hR : 0 ≤ R) (h : bk c σ R ∉ K₀) :
    ∃ x₁, 0 ≤ x₁ ∧ x₁ < R ∧ bk c σ x₁ = k (departSide e₀ σ) 0 ∧ ∀ x ∈ Ioc x₁ R, bk c σ x ∈ laneSide K₁ k (departSide e₀ σ) ∧ bk c σ x ∉ K₀ := by
  have h0 : bk c σ 0 ∈ K₀ := by
    have : bk c σ 0 = c.launch := by show c.f (realPt (σ.sign * 0)) = c.f (pt 0); rw [mul_zero, N11_4Rtw.zero_real]
    rw [this]; exact H.C.launch
  obtain ⟨x₁, h1, h2, h3⟩ := last (H.bk_cont σ) H.k0.isClosed hR h0
  have h4 : x₁ < R := lt_of_le_of_ne h1.2 fun e => h (e ▸ h2)
  have h5 : ∀ x ∈ Ioc x₁ R, bk c σ x ∈ laneSide K₁ k (departSide e₀ σ) := fun x hx => (H.bk_mem σ (h1.1.trans hx.1.le)).resolve_left (h3 x hx)
  exact ⟨x₁, h1.1, h4, H.S.root _ ⟨from_right (H.bk_cont σ) (H.side_cl _) h4 h5, h2⟩, fun x hx => ⟨h5 x hx, h3 x hx⟩⟩

/-- Far out the chart is near the goal. -/
theorem far {U : Set Sph} (hU : U ∈ 𝓝 (e₁.turn (pt 0))) : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → c.f (pt z) ∈ U := by
  have hg : c.f pole = e₁.turn (pt 0) := H.C.goal
  have h1 := H.C.good.2.1.2 pole pole_mem_closure_half
  rw [ContinuousWithinAt, hg] at h1
  obtain ⟨W, hW, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1 hU)
  obtain ⟨W', w1, w2, w3⟩ := mem_nhds_iff.1 hW
  obtain ⟨R, hR⟩ := ((OnePoint.isOpen_def.1 w2).1 w3).isBounded.subset_ball 0
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun z hz hn => hs ⟨w1 ?_, N6_1.pt_mem_closure_half' hz⟩⟩
  by_contra h
  exact absurd (mem_ball_zero_iff.1 (hR h)) (not_lt.2 ((le_max_left _ _).trans hn))

theorem goal_off : e₁.turn (pt 0) ∉ K₀ := H.K_disj .left (H.g1 _)

/-- **Points of the bank on the first piece of the strand.** -/
theorem near_base (σ : Side) {u : ℝ} (hu : 0 < u) : ∃ x, 0 < x ∧ bk c σ x ∈ k (departSide e₀ σ) '' Ioc 0 u := by
  set t := departSide e₀ σ with ht
  obtain ⟨R, R0, hR⟩ := H.far (H.k0.isClosed.isOpen_compl.mem_nhds H.goal_off)
  have hb : bk c σ R ∉ K₀ := hR ((σ.sign * R : ℝ) : ℂ) (by simp) (by
    rw [Complex.norm_real]; cases σ <;> simp [Side.sign, abs_of_pos R0])
  obtain ⟨x₁, h1, h2, h3, h4⟩ := H.start σ R0.le hb
  have cF : IsClosed (K₁ t ∪ k t '' Icc u 1) := (H.k1 t).isClosed.union
    (isCompact_Icc.image_of_continuousOn ((H.S.cont t).mono (Icc_subset_Icc_left hu.le))).isClosed
  have nF : bk c σ x₁ ∈ (K₁ t ∪ k t '' Icc u 1)ᶜ := by
    rw [h3]; rintro (h | ⟨v, hv, e⟩)
    · exact H.base_ne t h
    · have := H.S.inj t ⟨hu.le.trans hv.1, hv.2⟩ ⟨le_rfl, zero_le_one⟩ e
      linarith [hv.1]
  have h5 : ∀ᶠ x in 𝓝[>] x₁, bk c σ x ∈ (K₁ t ∪ k t '' Icc u 1)ᶜ := nhdsWithin_le_nhds ((H.bk_cont σ).continuousAt (cF.isOpen_compl.mem_nhds nF))
  obtain ⟨x, h6, h7⟩ := (h5.and (Ioc_mem_nhdsGT h2)).exists
  obtain ⟨h8, h9⟩ := h4 x h7
  rcases h8 with ⟨v, hv, e⟩ | h
  · refine ⟨x, h1.trans_lt h7.1, v, ⟨lt_of_le_of_ne hv.1 fun k0 => h9 ?_, le_of_not_gt fun k0 => h6 (Or.inr ⟨v, ⟨k0.le, hv.2⟩, e⟩)⟩, e⟩
    rw [← e, ← k0]; exact H.S.base t
  · exact absurd (Or.inl h) h6

end One

/-- **The connection on the side of the other lane.** -/
theorem reach (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) (σ : Side) {R : ℝ} (hR : 0 ≤ R) (hw : bk a σ R ∈ e₀.near h₀ ∪ e₁.near h₁) (h0 : bk a σ R ∉ K₀) :
    ∃ T : Set Sph, IsPreconnected T ∧ T ⊆ laneSide K₁ n (departSide e₀ σ) ∧ T ⊆ closure half ∧ Disjoint T K₀ ∧ e₁.turn (pt 0) ∉ T ∧ bk a σ R ∈ T ∧
      ∃ u, 0 < u ∧ n (departSide e₀ σ) '' Ioc 0 u ⊆ T := by
  have A := one_a L
  have B := one_b L
  set t := departSide e₀ σ with ht
  have bh : ∀ x, bk a σ x ∈ closure half := fun x => A.in_half (N14_1FinTrcFwd.real_closed _)
  have bg : ∀ x, bk a σ x ≠ e₁.turn (pt 0) := fun x => A.not_goal (N14_1FinTrcFwd.real_closed _) (OnePoint.coe_ne_infty _)
  -- pieces of the other strand
  have pc : ∀ u ≤ 1, IsPreconnected (n t '' Ioc 0 u) := fun u hu => isPreconnected_Ioc.image _ ((B.S.cont t).mono fun x hx => ⟨hx.1.le, hx.2.trans hu⟩)
  have ps : ∀ u ≤ 1, n t '' Ioc 0 u ⊆ n t '' I := fun u hu => image_mono fun x hx => ⟨hx.1.le, hx.2.trans hu⟩
  have ph : ∀ u ≤ 1, n t '' Ioc 0 u ⊆ closure half := fun u hu => (ps u hu).trans (image_subset_iff.2 (B.S.half t))
  have pd : ∀ u ≤ 1, Disjoint (n t '' Ioc 0 u) K₀ := fun u hu => disjoint_left.2 (by
    rintro _ ⟨v, hv, rfl⟩ h
    have := B.S.inj t ⟨hv.1.le, hv.2.trans hu⟩ ⟨le_rfl, zero_le_one⟩ (B.S.root t ⟨Or.inl ⟨v, ⟨hv.1.le, hv.2.trans hu⟩, rfl⟩, h⟩)
    exact hv.1.ne' this)
  have pg : ∀ u ≤ 1, ∀ v ∈ Ioc 0 u, n t v = e₁.turn (pt 0) → v = 1 := fun u hu v hv e => by
    by_contra h
    exact B.S.inner t v ⟨hv.1.le, lt_of_le_of_ne (hv.2.trans hu) h⟩ (e ▸ L.goal₁ t)
  by_cases hm : bk a σ R ∈ m t '' I
  · obtain ⟨⟨u, hu, e⟩, -⟩ := (L.same t).subset ⟨hm, hw⟩
    have u0 : 0 < u := lt_of_le_of_ne hu.1 fun k0 => h0 (by rw [← e, ← k0]; exact B.S.base t)
    refine ⟨n t '' Ioc 0 u, pc u hu.2, (ps u hu.2).trans subset_union_left, ph u hu.2, pd u hu.2, ?_, ⟨u, ⟨u0, le_rfl⟩, e⟩, u, u0, subset_rfl⟩
    rintro ⟨v, hv, e'⟩
    have v1 := pg u hu.2 v hv e'
    have : v = u := le_antisymm hv.2 (v1 ▸ hu.2)
    exact bg R (e.symm.trans (this ▸ e'))
  · obtain ⟨x₁, h1, h2, h3, h4⟩ := A.start σ hR h0
    obtain ⟨x₃, h5, h6, h7⟩ := One.last (A.bk_cont σ) (arc_closed A.S t) h2.le (h3 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ : bk a σ x₁ ∈ m t '' I)
    have h8 : x₃ < R := lt_of_le_of_ne h5.2 fun e => hm (e ▸ h6)
    have h9 : ∀ x ∈ Ioc x₃ R, bk a σ x ∈ K₁ t := fun x hx => (h4 x ⟨h5.1.trans_lt hx.1, hx.2⟩).1.resolve_left (h7 x hx)
    have h10 : bk a σ x₃ ∈ K₁ t := One.from_right (A.bk_cont σ) (A.k1 t).isClosed h8 h9
    have h11 : bk a σ x₃ = n t 1 := by
      obtain ⟨v, hv, e⟩ := h6
      rcases hv.2.eq_or_lt with k | k
      · rw [← e, k]; exact L.top t
      · exact absurd (e ▸ h10) (A.S.inner t v ⟨hv.1, k⟩)
    have hP : bk a σ '' Icc x₃ R ⊆ K₁ t := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hx.1.eq_or_lt with k | k
      · exact k ▸ h10
      · exact h9 x ⟨k, hx.2⟩
    refine ⟨n t '' Ioc 0 1 ∪ bk a σ '' Icc x₃ R, ?_, union_subset ((ps 1 le_rfl).trans subset_union_left) (hP.trans subset_union_right),
      union_subset (ph 1 le_rfl) (by rintro _ ⟨x, -, rfl⟩; exact bh x), ?_, ?_, Or.inr ⟨R, ⟨h8.le, le_rfl⟩, rfl⟩, 1, one_pos, subset_union_left⟩
    · exact (pc 1 le_rfl).union (n t 1) ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩ ⟨x₃, ⟨le_rfl, h8.le⟩, h11⟩ (isPreconnected_Icc.image _ (A.bk_cont σ).continuousOn)
    · exact disjoint_union_left.2 ⟨pd 1 le_rfl, disjoint_left.2 fun w hw' => A.K_disj t (hP hw')⟩
    · rintro (⟨v, hv, e⟩ | ⟨x, -, e⟩)
      · exact bg x₃ (h11.trans (pg 1 le_rfl v hv e ▸ e))
      · exact bg x e

end IGBlueprint.Lib.N11_4Tgl
