import IGBlueprint.Lib.N11_4SqoGat
import IGBlueprint.Lib.N77_3FinFirstAcc

/-! # Node 11.4, `TrimGateStmt`, L4: a boundary arc is read in order

`f` is a chart of a domain, `β y` its value at the boundary point `y ≥ 0` of the side `s`. The values lie on a closed connected set `Z`, which holds `β 0`, and on a simple arc `F` from `Z` to `f pole`.
`clock`: then `β` reads the arc in its order, each point once: `σ u` is the last time at which `β` is on `Z` or on the arc up to `u`. No point of the arc has to be known as visible. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)
open IGBlueprint.Lib.N11_4Sqo (unlinked_pole side_cases)

/-- The boundary value at the place `y` of the side `s`. -/
def bv (f : SphereMap) (s : Side) (y : ℝ) : Sph := f (realPt (s.sign * y))

/-- The setting of `clock`. -/
structure Clk (f : SphereMap) (R : Region) (s : Side) (Z : Set Sph) (F : ℝ → Sph) (a : ℝ) : Prop where
  chart : Extended f half R
  sub : R ⊆ half
  lt : a < 1
  cont : ContinuousOn F (Icc a 1)
  inj : InjOn F (Icc a 1)
  closed : IsClosed Z
  conn : IsPreconnected Z
  offZ : Disjoint Z R
  offF : ∀ u ∈ Icc a 1, F u ∉ R
  mem : F a ∈ Z
  out : ∀ u ∈ Ioc a 1, F u ∉ Z
  zero : f (pt 0) ∈ Z
  goal : f pole = F 1
  bank : ∀ y, 0 ≤ y → bv f s y ∈ Z ∪ F '' Icc a 1

namespace Clk
variable {f : SphereMap} {R : Region} {s : Side} {Z : Set Sph} {F : ℝ → Sph} {a : ℝ} (H : Clk f R s Z F a)
include H

theorem bv_cont : Continuous (bv f s) := by
  have h : Continuous fun y : ℝ => realPt (s.sign * y) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt).comp (continuous_const.mul continuous_id)
  exact H.chart.2.comp_continuous h fun y => realPt_mem _

/-- `Z` with the arc up to `u`. -/
def up (_ : Clk f R s Z F a) (u : ℝ) : Set Sph := Z ∪ F '' Icc a u

theorem Icc_le {u v : ℝ} (hu : a ≤ u) (hv : v ≤ 1) : Icc u v ⊆ Icc a 1 := by have _ := H; exact Icc_subset_Icc hu hv

theorem arc_closed {u v : ℝ} (hu : a ≤ u) (hv : v ≤ 1) : IsClosed (F '' Icc u v) := (isCompact_Icc.image_of_continuousOn (H.cont.mono (H.Icc_le hu hv))).isClosed

theorem up_closed {u : ℝ} (hu : u ≤ 1) : IsClosed (H.up u) := H.closed.union (H.arc_closed le_rfl hu)

theorem up_conn {u : ℝ} (hu : u ∈ Icc a 1) : IsPreconnected (H.up u) :=
  H.conn.union (F a) H.mem ⟨a, ⟨le_rfl, hu.1⟩, rfl⟩ (isPreconnected_Icc.image F (H.cont.mono (H.Icc_le le_rfl hu.2)))

theorem not_up {u v : ℝ} (hu : a ≤ u) (huv : u < v) (hv : v ≤ 1) : F v ∉ H.up u := by
  rintro (h | ⟨w, hw, e⟩)
  · exact H.out v ⟨hu.trans_lt huv, hv⟩ h
  · have := H.inj ⟨hw.1, hw.2.trans (huv.le.trans hv)⟩ ⟨hu.trans huv.le, hv⟩ e
    linarith [hw.2]

/-- After a point of the arc nothing before it is read. -/
theorem order {y₁ y₂ u v : ℝ} (hy : 0 ≤ y₁) (h12 : y₁ ≤ y₂) (hu : a ≤ u) (huv : u < v) (hv : v ≤ 1) (e₁ : bv f s y₁ = F v) (e₂ : bv f s y₂ ∈ H.up u) : False := by
  have hn := H.not_up hu huv hv
  have h0 : bv f s 0 ∈ H.up u := by unfold bv; rw [mul_zero, realPt_zero]; exact Or.inl H.zero
  have k0 : 0 < y₁ := lt_of_le_of_ne hy fun k => hn (by rw [← e₁, ← k]; exact h0)
  have k1 : y₁ < y₂ := lt_of_le_of_ne h12 fun k => hn (by rw [← e₁, k]; exact e₂)
  have uI : u ∈ Icc a 1 := ⟨hu, huv.le.trans hv⟩
  have c1 := H.up_closed uI.2
  have c2 := H.up_conn uI
  have d1 : Disjoint (H.up u) R := disjoint_union_left.2 ⟨H.offZ, disjoint_left.2 (by rintro _ ⟨w, hw, rfl⟩; exact H.offF w (H.Icc_le le_rfl uI.2 hw))⟩
  have b1 : IsPreconnected (F '' Icc v 1) := isPreconnected_Icc.image F (H.cont.mono (H.Icc_le (hu.trans huv.le) le_rfl))
  have b2 : Disjoint (F '' Icc v 1) R := disjoint_left.2 (by rintro _ ⟨w, hw, rfl⟩; exact H.offF w (H.Icc_le (hu.trans huv.le) le_rfl hw))
  have d2 : Disjoint (H.up u) (F '' Icc v 1) := disjoint_right.2 (by rintro _ ⟨w, hw, rfl⟩; exact H.not_up hu (huv.trans_le hw.1) hw.2)
  have m1 : bv f s y₁ ∈ F '' Icc v 1 := e₁ ▸ ⟨v, ⟨le_rfl, hv⟩, rfl⟩
  have m2 : f pole ∈ F '' Icc v 1 := H.goal ▸ ⟨1, ⟨hv, le_rfl⟩, rfl⟩
  unfold bv at h0 m1 e₂
  rcases side_cases s 1 with e | e <;> rw [mul_one] at e <;> rw [e] at h0 m1 e₂
  · exact unlinked_pole H.chart c1 c2 d1 b1 b2 d2 (by linarith : 1 * (0 : ℝ) < 1 * y₁) (by linarith : 1 * y₁ < 1 * y₂) h0 m1 e₂ m2
  · exact unlinked_pole H.chart c1 c2 d1 b1 b2 d2 (by linarith : -1 * y₂ < -1 * y₁) (by linarith : -1 * y₁ < -1 * (0 : ℝ)) e₂ m1 h0 m2

theorem cases {y : ℝ} (hy : 0 ≤ y) (u : ℝ) (_ : a ≤ u) : bv f s y ∈ H.up u ∨ ∃ v ∈ Ioc u 1, bv f s y = F v := by
  rcases H.bank y hy with h | ⟨v, hv, e⟩
  · exact Or.inl (Or.inl h)
  · rcases le_or_gt v u with k | k
    · exact Or.inl (Or.inr ⟨v, ⟨hv.1, k⟩, e⟩)
    · exact Or.inr ⟨v, ⟨k, hv.2⟩, e.symm⟩

theorem no_const {y₁ y₂ : ℝ} (h : y₁ < y₂) (p : Sph) : ∃ y ∈ Ioo y₁ y₂, bv f s y ≠ p := by
  by_contra k
  push Not at k
  have S : N13_1Fin.Sem f := ⟨H.chart.2, H.chart.1.2.2.1.injOn, fun p hp => H.sub (H.chart.1.2.2.1.mapsTo hp), fun z hz =>
    (H.chart.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun h => N17_2Comp.pole_not_mem_half (h ▸ H.sub (H.chart.1.2.2.1.mapsTo ⟨z, hz, rfl⟩))).differentiableWithinAt⟩
  unfold bv at k
  rcases side_cases s 1 with e | e <;> rw [mul_one] at e <;> rw [e] at k
  · exact N77_3Fin.Sup.not_const S h p fun t ht => by rw [← one_mul t]; exact k t ht
  · exact N77_3Fin.Sup.not_const S (neg_lt_neg h) p fun t ht => by
      have := k (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rwa [neg_mul_neg, one_mul] at this

/-- The times at which `β` is on `Z` or on the arc up to `u`. -/
def tm (_ : Clk f R s Z F a) (u : ℝ) : Set ℝ := {y | 0 ≤ y ∧ bv f s y ∈ Z ∪ F '' Icc a u}

theorem tm_down {u y y' : ℝ} (hu : a ≤ u) (h : y ∈ H.tm u) (h0 : 0 ≤ y') (hy : y' ≤ y) : y' ∈ H.tm u := by
  rcases H.cases h0 u hu with k | ⟨v, hv, e⟩
  · exact ⟨h0, k⟩
  · exact (H.order h0 hy hu hv.1 hv.2 e h.2).elim

theorem tm_bdd {u : ℝ} (hu : u ∈ Ico a 1) : BddAbove (H.tm u) := by
  by_contra k
  have all : ∀ y, 0 ≤ y → bv f s y ∈ H.up u := fun y hy => by
    obtain ⟨y', h1, h2⟩ := not_bddAbove_iff.1 k y
    exact (H.tm_down hu.1 h1 hy h2.le).2
  have hc : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have h1 := N11_4Sqq.pole_cl hc
  have h2 : {p : Sph | ∃ r : ℝ, 0 < s.sign * r ∧ p = realPt r} ⊆ closure half := by rintro _ ⟨r, -, rfl⟩; exact realPt_mem r
  have h3 := ((H.chart.2 pole N17_2Chart.pole_mem).mono h2).mem_closure h1 (t := H.up u) (by
    rintro _ ⟨r, hr, rfl⟩
    have := all _ hr.le
    unfold bv at this
    rwa [show s.sign * (s.sign * r) = r by cases s <;> simp [Side.sign]] at this)
  rw [(H.up_closed hu.2.le).closure_eq, H.goal] at h3
  exact H.not_up hu.1 hu.2 le_rfl h3

/-- The last time. -/
def last (u : ℝ) : ℝ := sSup (H.tm u)

theorem last_mem {u : ℝ} (hu : u ∈ Ico a 1) : H.last u ∈ H.tm u := by
  have c : IsClosed (H.tm u) := isClosed_Ici.inter ((H.up_closed hu.2.le).preimage H.bv_cont)
  exact c.csSup_mem ⟨0, le_rfl, by unfold bv; rw [mul_zero, realPt_zero]; exact Or.inl H.zero⟩ (H.tm_bdd hu)

theorem le_last {u y : ℝ} (hu : u ∈ Ico a 1) (h : y ∈ H.tm u) : y ≤ H.last u := le_csSup (H.tm_bdd hu) h

theorem after {u y : ℝ} (hu : u ∈ Ico a 1) (h : H.last u < y) : ∃ v ∈ Ioc u 1, bv f s y = F v := by
  have h0 := (H.last_mem hu).1.trans h.le
  exact (H.cases h0 u hu.1).resolve_left fun k => absurd (H.le_last hu ⟨h0, k⟩) (not_le.2 h)

theorem last_eq {u : ℝ} (hu : u ∈ Ico a 1) : bv f s (H.last u) = F u := by
  have h1 : bv f s (H.last u) ∈ F '' Icc u 1 := by
    refine (H.arc_closed hu.1 le_rfl).mem_of_tendsto ((H.bv_cont.tendsto _).mono_left nhdsWithin_le_nhds : Tendsto (bv f s) (𝓝[>] H.last u) _) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨v, hv, e⟩ := H.after hu hy
    exact ⟨v, Ioc_subset_Icc_self hv, e.symm⟩
  obtain ⟨v, hv, e⟩ := h1
  rcases hv.1.eq_or_lt with k | k
  · subst k; exact e.symm
  · exact absurd (e ▸ (H.last_mem hu).2) (H.not_up hu.1 k hv.2)

theorem mono : StrictMonoOn H.last (Ico a 1) := fun u hu v hv huv => by
  have h1 : H.last u ≤ H.last v := H.le_last hv ⟨(H.last_mem hu).1, (H.last_mem hu).2.imp id fun h => image_mono (Icc_subset_Icc_right huv.le) h⟩
  refine lt_of_le_of_ne h1 fun k => ?_
  have := H.inj (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv) (by rw [← H.last_eq hu, ← H.last_eq hv, k])
  exact huv.ne this

theorem contL : ContinuousOn H.last (Ico a 1) := by
  intro u hu
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases hu.1.eq_or_lt with k | k
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact hx.trans_le (H.mono.monotoneOn hu hv (k ▸ hv.1))
    · have ha : a ∈ Ico a 1 := ⟨le_rfl, H.lt⟩
      have p0 : 0 < H.last u := (H.last_mem ha).1.trans_lt (H.mono ha hu k)
      obtain ⟨y, hy, ne⟩ := H.no_const (max_lt hx p0) (F u)
      have y0 : 0 ≤ y := (le_max_right _ _).trans hy.1.le
      obtain ⟨w, hw, hyw⟩ : ∃ w ∈ Ico a u, bv f s y ∈ H.up w := by
        rcases (H.tm_down hu.1 (H.last_mem hu) y0 hy.2.le).2 with h | ⟨w, hw, e⟩
        · exact ⟨a, ⟨le_rfl, k⟩, Or.inl h⟩
        · exact ⟨w, ⟨hw.1, lt_of_le_of_ne hw.2 fun h => ne (by rw [← e, h])⟩, Or.inr ⟨w, ⟨hw.1, le_rfl⟩, e⟩⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hw.2)] with v hv hwv
      have wm : w ∈ Ico a 1 := ⟨hw.1, hw.2.trans hu.2⟩
      exact ((le_max_left _ _).trans_lt hy.1).trans_le ((H.le_last wm ⟨y0, hyw⟩).trans (H.mono.monotoneOn wm hv (le_of_lt hwv)))
  · obtain ⟨w, hw, e⟩ := H.after hu hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hw.1)] with v hv hvw
    by_contra k
    have := (H.tm_down hv.1 (H.last_mem hv) ((H.last_mem hu).1.trans hx.le) (not_lt.1 k)).2
    rw [e] at this
    exact H.not_up hv.1 hvw hw.2 this

theorem unbdd (M : ℝ) : ∃ u ∈ Ico a 1, M < H.last u := by
  obtain ⟨y, hy, ne⟩ := H.no_const (lt_add_one (max M 0)) (F 1)
  have y0 : 0 ≤ y := (le_max_right _ _).trans hy.1.le
  have hM : M < y := (le_max_left _ _).trans_lt hy.1
  have ha : a ∈ Ico a 1 := ⟨le_rfl, H.lt⟩
  rcases H.bank y y0 with h | ⟨u, hu, e⟩
  · exact ⟨a, ha, hM.trans_le (H.le_last ha ⟨y0, Or.inl h⟩)⟩
  · have hu1 : u ∈ Ico a 1 := ⟨hu.1, lt_of_le_of_ne hu.2 fun h => ne (by rw [← e, h])⟩
    exact ⟨u, hu1, hM.trans_le (H.le_last hu1 ⟨y0, Or.inr ⟨u, ⟨hu.1, le_rfl⟩, e⟩⟩)⟩

/-- **The arc is read in order.** -/
theorem clock : ∃ σ : ℝ → ℝ, ContinuousOn σ (Ico a 1) ∧ StrictMonoOn σ (Ico a 1) ∧ 0 ≤ σ a ∧ (∀ u ∈ Ico a 1, bv f s (σ u) = F u) ∧
    (∀ y ∈ Icc 0 (σ a), bv f s y ∈ Z) ∧ (∀ u ∈ Ico a 1, ∀ y, σ u ≤ y → bv f s y ∈ F '' Icc u 1) ∧ ∀ M, ∃ u ∈ Ico a 1, M < σ u := by
  have ha : a ∈ Ico a 1 := ⟨le_rfl, H.lt⟩
  refine ⟨H.last, H.contL, H.mono, (H.last_mem ha).1, fun u hu => H.last_eq hu, fun y hy => ?_, fun u hu y hy => ?_, H.unbdd⟩
  · rcases (H.tm_down le_rfl (H.last_mem ha) hy.1 hy.2).2 with h | ⟨w, hw, e⟩
    · exact h
    · rw [← e, le_antisymm hw.2 hw.1]; exact H.mem
  · rcases hy.eq_or_lt with h | h
    · rw [← h, H.last_eq hu]; exact ⟨u, ⟨le_rfl, hu.2.le⟩, rfl⟩
    · obtain ⟨v, hv, e⟩ := H.after hu h
      exact ⟨v, Ioc_subset_Icc_self hv, e.symm⟩

end Clk

end IGBlueprint.Lib.N11_4Tgh
