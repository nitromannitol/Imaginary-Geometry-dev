import IGBlueprint.Lib.N11_4TgkOrd
import IGBlueprint.Lib.N11_4TgbSym
import IGBlueprint.Lib.S2_N11_4FreeModel

/-!
# Node 11.4: `laneOrder : LaneOrder`

`Bank`: what the chart sees on one side of its start: the set `K₀`, a strand `μ` from `K₀` to `K₁`, and `K₁`, which contains the goal. `Bank.order`: beyond a
point `μ u` inside the strand it sees exactly `μ (u, 1] ∪ K₁` (a value taken twice cuts off the points between, `twice`). So if one of the two points lies inside
a strand, their order is read from the strand, on which the points of the window are passed in the same order for both chords. If both lie on
`K₀ ∪ halfᶜ ∪ K₁ .left ∪ K₁ .right`, which is connected and off both regions, `Pair.same_order` applies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Tgk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tgb
open IGBlueprint.Lib.N11_4Aco (Good Goes)

/-- The value of the chart at distance `r` from the start on the side `s`. -/
def bv (a : ChordData) (s : Side) (r : ℝ) : Sph := a.f (realPt (s.sign * r))

/-- What the chart sees on one side of its start. -/
structure Bank (a : ChordData) (s : Side) (K₀ K₁ : Set Sph) (μ : ℝ → Sph) : Prop where
  good : a.good
  c₀ : IsClosed K₀
  c₁ : IsClosed K₁
  p₁ : IsPreconnected K₁
  goal : a.f pole ∈ K₁
  cont : ContinuousOn μ (Icc 0 1)
  inj : InjOn μ (Icc 0 1)
  top : μ 1 ∈ K₁
  root : (μ '' Icc 0 1 ∪ K₁) ∩ K₀ ⊆ {μ 0}
  inner : ∀ u ∈ Ico (0 : ℝ) 1, μ u ∉ K₁
  start : bv a s 0 ∈ K₀
  sees : ∀ r, 0 < r → bv a s r ∈ K₀ ∪ (μ '' Icc 0 1 ∪ K₁)
  off : Disjoint (μ '' Icc 0 1 ∪ K₁) a.region

namespace Bank
variable {a : ChordData} {s : Side} {K₀ K₁ : Set Sph} {μ : ℝ → Sph} (h : Bank a s K₀ K₁ μ)
include h

theorem bv_cont : Continuous (bv a s) :=
  h.good.2.1.2.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))) fun _ => N7_3Fin.realPt_mem _

theorem split {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) {q : Sph} (h1 : q ∈ K₀ ∪ μ '' Icc 0 v) (h2 : q ∈ μ '' Icc v 1 ∪ K₁) : q = μ v := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases h1 with h1 | ⟨w, hw, rfl⟩
  · rcases h2 with ⟨w, hw, rfl⟩ | h2
    · have hw' : w ∈ Icc (0 : ℝ) 1 := ⟨hv.1.trans hw.1, hw.2⟩
      have := h.inj hw' z (h.root ⟨Or.inl ⟨w, hw', rfl⟩, h1⟩)
      rw [show w = v by linarith [hw.1, hv.1]]
    · exact absurd (h.root ⟨Or.inr h2, h1⟩ ▸ h2) (h.inner 0 ⟨le_rfl, zero_lt_one⟩)
  · have hw' : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hv.2.le⟩
    rcases h2 with ⟨w', hw₂, e⟩ | h2
    · have := h.inj ⟨hv.1.trans hw₂.1, hw₂.2⟩ hw' e
      rw [show w = v by linarith [hw.2, hw₂.1]]
    · exact absurd h2 (h.inner w ⟨hw.1, hw.2.trans_lt hv.2⟩)

/-- Between a point before `μ v` and a point after it the bank passes `μ v`. -/
theorem pass {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (h1 : bv a s r ∈ K₀ ∪ μ '' Icc 0 v)
    (h2 : bv a s r' ∈ μ '' Icc v 1 ∪ K₁) : ∃ ρ ∈ uIcc r r', bv a s ρ = μ v := by
  have cl1 : IsClosed (K₀ ∪ μ '' Icc 0 v) := h.c₀.union (isCompact_Icc.image_of_continuousOn (h.cont.mono (Icc_subset_Icc_right hv.2.le))).isClosed
  have cl2 : IsClosed (μ '' Icc v 1 ∪ K₁) := (isCompact_Icc.image_of_continuousOn (h.cont.mono (Icc_subset_Icc_left hv.1))).isClosed.union h.c₁
  obtain ⟨_, ⟨ρ, hρ, rfl⟩, h3, h4⟩ := isPreconnected_closed_iff.1 (isPreconnected_uIcc.image _ h.bv_cont.continuousOn) _ _ cl1 cl2 (by
      rintro _ ⟨ρ, hρ, rfl⟩
      have h0 : 0 ≤ ρ := (le_min hr hr').trans hρ.1
      rcases h0.eq_or_lt with k | k
      · exact Or.inl (Or.inl (k ▸ h.start))
      · rcases h.sees ρ k with k | ⟨w, hw, e⟩ | k
        · exact Or.inl (Or.inl k)
        · rcases le_total w v with k | k
          · exact Or.inl (Or.inr ⟨w, ⟨hw.1, k⟩, e⟩)
          · exact Or.inr (Or.inl ⟨w, ⟨k, hw.2⟩, e⟩)
        · exact Or.inr (Or.inr k))
    ⟨_, mem_image_of_mem _ left_mem_uIcc, h1⟩ ⟨_, mem_image_of_mem _ right_mem_uIcc, h2⟩
  exact ⟨ρ, hρ, h.split hv h3 h4⟩

/-- `twice` on one side. -/
theorem twice_side {r₁ r₂ r₃ : ℝ} (h1 : r₁ < r₂) (h2 : r₂ < r₃) {p : Sph} (e1 : bv a s r₁ = p) (e3 : bv a s r₃ = p) {N : Set Sph} (Np : IsPreconnected N)
    (NU : Disjoint N a.region) (hN : bv a s r₂ ∈ N) (hg : a.f pole ∈ N) : p ∈ N := by
  cases s
  · exact twice h.good.2.1 h.good.2.2 (show (-1 : ℝ) * r₃ < -1 * r₂ by linarith) (show (-1 : ℝ) * r₂ < -1 * r₁ by linarith) e3 e1 Np NU hN hg
  · exact twice h.good.2.1 h.good.2.2 (show (1 : ℝ) * r₁ < 1 * r₂ by linarith) (show (1 : ℝ) * r₂ < 1 * r₃ by linarith) e1 e3 Np NU hN hg

/-- **Beyond `μ u` the bank sees exactly the rest of the strand and `K₁`.** -/
theorem order {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (e : bv a s r = μ u) (hne : bv a s r' ≠ μ u) :
    r < r' ↔ bv a s r' ∈ μ '' Ioc u 1 ∪ K₁ := by
  have uI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  constructor
  · intro hlt
    by_contra hcon
    -- a time before `u`
    obtain ⟨v, hv, h3⟩ : ∃ v ∈ Ico (0 : ℝ) u, bv a s r' ∈ K₀ ∪ μ '' Icc 0 v := by
      rcases h.sees r' (hr.trans_lt hlt) with k | ⟨w, hw, k⟩ | k
      · exact ⟨0, ⟨le_rfl, hu.1⟩, Or.inl k⟩
      · have h4 : w ≤ u := not_lt.1 fun h5 => hcon (Or.inl ⟨w, ⟨h5, hw.2⟩, k⟩)
        have h5 : w ≠ u := fun h5 => hne (h5 ▸ k.symm)
        exact ⟨w, ⟨hw.1, h4.lt_of_ne h5⟩, Or.inr ⟨w, ⟨hw.1, le_rfl⟩, k⟩⟩
      · exact absurd (Or.inr k) hcon
    have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
    have vu : μ v ≠ μ u := fun k => hv.2.ne (h.inj ⟨hv'.1, hv'.2.le⟩ uI k)
    have h4 : bv a s r ∈ μ '' Icc v 1 ∪ K₁ := Or.inl ⟨u, ⟨hv.2.le, hu.2.le⟩, e.symm⟩
    obtain ⟨r₁, h5, e1⟩ := h.pass hv' le_rfl hr (Or.inl h.start) h4
    obtain ⟨r₃, h6, e3⟩ := h.pass hv' hr' hr h3 h4
    rw [uIcc_of_le hr] at h5
    rw [uIcc_of_ge hlt.le] at h6
    have l1 : r₁ < r := h5.2.lt_of_ne fun k => vu (by rw [← e1, k, e])
    have l3 : r < r₃ := h6.1.lt_of_ne fun k => vu (by rw [← e3, ← k, e])
    have Np : IsPreconnected (μ '' Icc u 1 ∪ K₁) :=
      (isPreconnected_Icc.image _ (h.cont.mono (Icc_subset_Icc_left hu.1.le))).union (μ 1) ⟨1, ⟨hu.2.le, le_rfl⟩, rfl⟩ h.top h.p₁
    rcases h.twice_side l1 l3 e1 e3 Np (h.off.mono_left (union_subset_union_left _ (image_mono (Icc_subset_Icc_left hu.1.le))))
      (Or.inl ⟨u, ⟨le_rfl, hu.2.le⟩, e.symm⟩) (Or.inr h.goal) with ⟨w, hw, k⟩ | k
    · have := h.inj ⟨hu.1.le.trans hw.1, hw.2⟩ ⟨hv'.1, hv'.2.le⟩ k; linarith [hw.1, hv.2]
    · exact h.inner v hv' k
  · intro h3
    by_contra! hle
    have hlt : r' < r := hle.lt_of_ne fun k => hne (k ▸ e)
    obtain ⟨r₁, h5, e1⟩ := h.pass ⟨hu.1.le, hu.2⟩ le_rfl hr' (Or.inl h.start) (h3.imp_left fun k => image_mono Ioc_subset_Icc_self k)
    rw [uIcc_of_le hr'] at h5
    have l1 : r₁ < r' := h5.2.lt_of_ne fun k => hne (k ▸ e1)
    have sub : Ioc u 1 ⊆ Icc (0 : ℝ) 1 := fun w hw => ⟨hu.1.le.trans hw.1.le, hw.2⟩
    have Np : IsPreconnected (μ '' Ioc u 1 ∪ K₁) :=
      (isPreconnected_Ioc.image _ (h.cont.mono sub)).union (μ 1) ⟨1, ⟨hu.2, le_rfl⟩, rfl⟩ h.top h.p₁
    rcases h.twice_side l1 hlt e1 e Np (h.off.mono_left (union_subset_union_left _ (image_mono sub))) h3
      (Or.inr h.goal) with ⟨w, hw, k⟩ | k
    · have := h.inj ⟨hu.1.le.trans hw.1.le, hw.2⟩ uI k; linarith [hw.1]
    · exact h.inner u ⟨hu.1.le, hu.2⟩ k

end Bank

variable {a b : ChordData} {e₀ e₁ : End} {h₀ h₁ : ℝ} {K₀ : Set Sph} {K₁ : Side → Set Sph} {m n : Side → ℝ → Sph}

theorem depart_opp (e : End) (s : Side) : departSide e s.opp = (departSide e s).opp := by
  cases e <;> cases s <;> rfl

theorem depart_surj (e : End) (t : Side) : ∃ s, departSide e s = t := by
  cases e <;> cases t
  exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩, ⟨.right, rfl⟩, ⟨.left, rfl⟩]

theorem apart' {g : Sph} (S : Strands K₀ K₁ g m) (t : Side) {q : Sph} (h1 : q ∈ laneSide K₁ m t) (h2 : q ∈ laneSide K₁ m t.opp) : q = g := by
  cases t
  exacts [S.apart ⟨h1, h2⟩, S.apart ⟨h2, h1⟩]

theorem region_off (L : LaneChord a e₀ e₁ K₀ K₁ m) : a.region ⊆ half \ (K₀ ∪ ⋃ t, laneSide K₁ m t) := by
  obtain ⟨z, -, e⟩ := L.region
  rw [e]; exact connectedComponentIn_subset _ _

theorem to_bank (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) (s : Side) : Bank a s K₀ (K₁ (departSide e₀ s)) (m (departSide e₀ s)) where
  good := L.left.good
  c₀ := L.compact₀.isClosed
  c₁ := (L.compact₁ _).isClosed
  p₁ := L.conn₁ _
  goal := by rw [show a.f pole = e₁.turn (pt 0) from L.left.goal]; exact L.goal₁ _
  cont := L.strands.cont _
  inj := L.strands.inj _
  top := L.strands.top _
  root := L.strands.root _
  inner := L.strands.inner _
  start := by
    show a.f (realPt (s.sign * 0)) ∈ K₀
    rw [mul_zero, N7_3Fin.realPt_zero]; exact L.left.launch
  sees := fun r hr => L.left.banks s ⟨_, ⟨s.sign * r, by
    show 0 < s.sign * (s.sign * r)
    cases s <;> simpa [Side.sign] using hr, rfl⟩, rfl⟩
  off := disjoint_left.2 fun _ hq k => (region_off L.left k).2 (Or.inr (mem_iUnion.2 ⟨_, hq⟩))

/-- Every point of the line is over one of the sets. -/
theorem value_cases (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) (s : Side) {x : ℝ} (hx : 0 ≤ s.sign * x) :
    a.f (realPt x) ∈ K₀ ∪ laneSide K₁ m (departSide e₀ s) := by
  rcases hx.eq_or_lt with k | k
  · have : x = 0 := by cases s <;> simpa [Side.sign, eq_comm] using k
    rw [this, N7_3Fin.realPt_zero]; exact Or.inl L.left.launch
  · exact L.left.banks s ⟨_, ⟨x, k, rfl⟩, rfl⟩

theorem sign_opp (s : Side) (x : ℝ) : s.opp.sign * x = -(s.sign * x) := by cases s <;> simp [Side.opp, Side.sign]

/-- **The order on the line, seen from a point inside a strand.** -/
theorem strand_side (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) (s : Side) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {x x' : ℝ}
    (hx : a.f (realPt x) = m (departSide e₀ s) u) (hne : a.f (realPt x') ≠ a.f (realPt x)) :
    s.sign * x < s.sign * x' ↔ a.f (realPt x') ∈ m (departSide e₀ s) '' Ioc u 1 ∪ K₁ (departSide e₀ s) := by
  set t := departSide e₀ s with ht
  have uI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  have zI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0 : a.f (realPt x) ∉ K₀ := fun k => hu.1.ne' (L.strands.inj t uI zI (L.strands.root t ⟨Or.inl ⟨u, uI, rfl⟩, hx ▸ k⟩))
  have h1 : 0 < s.sign * x := by
    by_contra! hle
    have h2 := value_cases L s.opp (x := x) (by rw [sign_opp]; linarith)
    rw [depart_opp] at h2
    have h3 := apart' L.strands t (Or.inl ⟨u, uI, hx.symm⟩) (h2.resolve_left h0)
    exact L.strands.inner t u ⟨hu.1.le, hu.2⟩ (hx ▸ h3 ▸ L.goal₁ t)
  have cv : ∀ y : ℝ, bv a s (s.sign * y) = a.f (realPt y) := fun y => by
    show a.f (realPt (s.sign * (s.sign * y))) = _
    congr 2; cases s <;> simp [Side.sign]
  rcases le_or_gt 0 (s.sign * x') with h2 | h2
  · have := (to_bank L s).order hu h1.le h2 ((cv x).trans hx) (by rw [cv, ← hx]; exact hne)
    rwa [cv] at this
  · refine ⟨fun k => by linarith, fun k => ?_⟩
    have h3 := value_cases L s.opp (x := x') (by rw [sign_opp]; linarith)
    rw [depart_opp] at h3
    have k' : a.f (realPt x') ∈ laneSide K₁ m t := k.imp_left fun k => image_mono (show Ioc u 1 ⊆ Icc (0 : ℝ) 1 from fun w hw => ⟨hu.1.le.trans hw.1.le, hw.2⟩) k
    rcases h3 with h3 | h3
    · have h4 : a.f (realPt x') = m t 0 := L.strands.root t ⟨k', h3⟩
      rw [h4] at k
      rcases k with ⟨w, hw, k⟩ | k
      · have := L.strands.inj t ⟨hu.1.le.trans hw.1.le, hw.2⟩ zI k; linarith [hw.1, hu.1]
      · exact absurd k (L.strands.inner t 0 ⟨le_rfl, zero_lt_one⟩)
    · exact absurd (apart' L.strands t k' h3) (not_goal L.left.good L.left.goal L.left.tight x')

/-- The points of the window further on the strand are the same for both chords. -/
theorem after_of (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) (t : Side) {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (e : m t u = n t u')
    (hZ : m t u ∈ e₀.near h₀ ∪ e₁.near h₁) {q : Sph} (hq : q ∈ e₀.near h₀ ∪ e₁.near h₁) (h : q ∈ m t '' Ioc u 1 ∪ K₁ t) : q ∈ n t '' Ioc u' 1 ∪ K₁ t := by
  rcases h with ⟨v, hv, rfl⟩ | h
  · have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hv.1.le, hv.2⟩
    obtain ⟨⟨v', hv₂, e'⟩, -⟩ := (L.same t).subset ⟨⟨v, hv', rfl⟩, hq⟩
    exact Or.inl ⟨v', ⟨L.order t u hu v hv' u' hu' v' hv₂ hZ hq e e'.symm hv.1, hv₂.2⟩, e'⟩
  · exact Or.inr h

/-- **If one of the points lies inside a strand.** -/
theorem strand_case (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n) {t : Side} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {x x' y y' : ℝ} (hx : a.f (realPt x) = m t u)
    (hZ : a.f (realPt x) ∈ e₀.near h₀ ∪ e₁.near h₁) (hZ' : a.f (realPt x') ∈ e₀.near h₀ ∪ e₁.near h₁) (hne : a.f (realPt x') ≠ a.f (realPt x))
    (ey : b.f (realPt y) = a.f (realPt x)) (ey' : b.f (realPt y') = a.f (realPt x')) : ∃ s : Side, s.sign * x < s.sign * x' ↔ s.sign * y < s.sign * y' := by
  obtain ⟨s, rfl⟩ := depart_surj e₀ t
  have uI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  obtain ⟨⟨u', hu', e⟩, -⟩ := (L.same _).subset ⟨⟨u, uI, rfl⟩, hx ▸ hZ⟩
  have hu₂ : u' ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hu'.1.lt_of_ne fun k => ?_, hu'.2.lt_of_ne fun k => ?_⟩
    · rw [← k, ← L.base] at e
      exact hu.1.ne (L.strands.inj _ ⟨le_rfl, zero_le_one⟩ uI e)
    · rw [k, ← L.top] at e
      exact hu.2.ne' (L.strands.inj _ ⟨zero_le_one, le_rfl⟩ uI e)
  refine ⟨s, (strand_side L s hu hx hne).trans ?_⟩
  refine Iff.trans ?_ (strand_side L.symm s hu₂ (x := y) (x' := y') ((ey.trans hx).trans e.symm) (by rw [ey, ey']; exact hne)).symm
  rw [ey']
  exact ⟨after_of L _ uI hu' e.symm (hx ▸ hZ) hZ', after_of L.symm _ hu' uI e (e ▸ hx ▸ hZ) hZ'⟩

theorem turn_turn (e : End) : e.turn (e.turn (pt 0)) = pt 0 := by
  cases e
  exacts [rfl, N3_2.exchange_exchange _]

theorem turn_off (e : End) : e.turn (pt 0) ∉ half := by
  cases e
  exacts [N11_4Rtw.zero_off, fun k => N11_4Rtw.pole_off (N17_2Ends.exchange_pt_zero ▸ k)]

/-- **`LaneOrder`: boundary points seen in the window keep their order.** -/
theorem laneOrder : LaneOrder := by
  intro a b e₀ e₁ h₀ h₁ K₀ K₁ m n L agree O hO hOZ x x' y y' hx hx' nx nx' tx tx' hlt
  have P : Pair a b (e₀.near h₀ ∪ e₁.near h₁) (e₁.turn (pt 0)) :=
    ⟨L.left.good, L.right.good, (N11_4F.isOpen_near _ _).union (N11_4F.isOpen_near _ _), agree,
      Or.inr (Or.inl (turn_turn e₁)), L.left.goal, L.right.goal, L.left.tight, L.right.tight⟩
  have goes : ∀ v w : ℝ, a.f (realPt v) ∈ e₀.near h₀ ∪ e₁.near h₁ → (𝓝[O] (v : ℂ)).NeBot → Tendsto (localCoord (InverseOn b.f half ∘ a.f)) (𝓝[O] (v : ℂ)) (𝓝 (w : ℂ)) → Goes a b v w := by
    intro v w hv nv tv
    obtain ⟨ε, hε, ψ, -, h1⟩ := P.loc hv
    have h2 := (h1 v ⟨by linarith, by linarith⟩).1
    rwa [h2.seen (fun z hz => (hOZ hz).1) nv tv]
  have gy := goes x y hx nx tx
  have gy' := goes x' y' hx' nx' tx'
  have offA : ∀ v : ℝ, a.f (realPt v) ∉ a.region := fun v => line_off L.left.good.2.1 (z := v) (show (0 : ℝ) ≤ (v : ℂ).im by simp)
    fun k => absurd (show (0 : ℝ) < (v : ℂ).im from k) (by simp)
  by_cases hpp : a.f (realPt x') = a.f (realPt x)
  · exact P.same_order (C := {a.f (realPt x)}) isClosed_singleton isPreconnected_singleton (disjoint_singleton_left.2 (offA x))
      (disjoint_singleton_left.2 (P.good hx).2) hO hOZ hx hx' nx nx' rfl hpp gy gy' hlt
  have hyy : y ≠ y' := fun k => hpp (by rw [← gy.1, ← gy'.1, k])
  -- the strands
  have fin : ∀ (c : Bool) (s : Side), (if c then (s.sign * x < s.sign * x' ↔ s.sign * y < s.sign * y') else (s.sign * x' < s.sign * x ↔ s.sign * y' < s.sign * y)) →
      y < y' := by
    intro c s
    cases c <;> cases s <;> simp only [Side.sign, ↓reduceIte, Bool.false_eq_true] <;> intro h
    · have := h.1 (by linarith); linarith
    · exact (lt_or_gt_of_ne hyy).resolve_right fun k => absurd (h.2 (by linarith)) (by linarith)
    · exact (lt_or_gt_of_ne hyy).resolve_right fun k => absurd (h.2 (by linarith)) (by linarith)
    · have := h.1 (by linarith); linarith
  set C : Set Sph := K₀ ∪ halfᶜ ∪ (K₁ .left ∪ K₁ .right) with hC
  have cases : ∀ v : ℝ, a.f (realPt v) ∈ C ∨ ∃ t, ∃ u ∈ Ioo (0 : ℝ) 1, a.f (realPt v) = m t u := by
    intro v
    obtain ⟨s, hs⟩ : ∃ s : Side, 0 ≤ s.sign * v := by
      rcases le_total 0 v with k | k
      · exact ⟨.right, by simpa [Side.sign] using k⟩
      · exact ⟨.left, by simpa [Side.sign] using k⟩
    have inK : ∀ t, a.f (realPt v) ∈ K₁ t → a.f (realPt v) ∈ C := fun t k => Or.inr (by cases t; exacts [Or.inl k, Or.inr k])
    rcases value_cases L s hs with k | ⟨u, hu, k⟩ | k
    · exact Or.inl (Or.inl (Or.inl k))
    · rcases hu.1.eq_or_lt with h1 | h1
      · exact Or.inl (Or.inl (Or.inl (k ▸ h1 ▸ L.strands.base _)))
      rcases hu.2.eq_or_lt with h2 | h2
      · exact Or.inl (inK (departSide e₀ s) (k ▸ h2.symm ▸ L.strands.top _))
      · exact Or.inr ⟨_, u, ⟨h1, h2⟩, k.symm⟩
    · exact Or.inl (inK _ k)
  rcases cases x with cx | ⟨t, u, hu, e⟩
  swap
  · obtain ⟨s, h⟩ := strand_case L hu e hx hx' hpp gy.1 gy'.1
    exact fin true s h
  rcases cases x' with cx' | ⟨t, u, hu, e⟩
  swap
  · obtain ⟨s, h⟩ := strand_case L hu e hx' hx (fun k => hpp k.symm) gy'.1 gy.1
    exact fin false s h
  -- both on the connected set
  have hh : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have gh : e₁.turn (pt 0) ∈ K₀ ∪ halfᶜ := Or.inr (turn_off e₁)
  have Cc : IsClosed C := (L.compact₀.isClosed.union hh.isClosed_compl).union ((L.compact₁ _).isClosed.union (L.compact₁ _).isClosed)
  have Cp : IsPreconnected C := L.hang₀.union _ gh (Or.inl (L.goal₁ _)) ((L.conn₁ _).union _ (L.goal₁ _) (L.goal₁ _) (L.conn₁ _))
  have CX : ∀ {c : ChordData} {m' : Side → ℝ → Sph}, LaneChord c e₀ e₁ K₀ K₁ m' → Disjoint C c.region := fun M => disjoint_left.2 fun q hq k => by
    have h1 := region_off M k
    rcases hq with (hq | hq) | hq | hq
    · exact h1.2 (Or.inl hq)
    · exact hq h1.1
    · exact h1.2 (Or.inr (mem_iUnion.2 ⟨.left, Or.inr hq⟩))
    · exact h1.2 (Or.inr (mem_iUnion.2 ⟨.right, Or.inr hq⟩))
  exact P.same_order Cc Cp (CX L.left) (CX L.right) hO hOZ hx hx' nx nx' cx cx' gy gy' hlt

end IGBlueprint.Lib.N11_4Tgk
