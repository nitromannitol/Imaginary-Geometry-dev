import IGBlueprint.Lib.N48_4FinStp
import IGBlueprint.Lib.N43_3FinSym

/-!
# Node 48.4: the path and the order on a wall

`Str.meet`: two closed lenses have only contacts in common. `Run.covers`: the path visits each point of a wall. `Run.order`: a point `y'`
beyond the point `y` on the wall is visited before each visit of `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ}
  {l l' : Lens} {P : ℝ → ℝ}

/-- **Two closed lenses have only contacts in common.** -/
theorem Str.meet (H : Str a c) (h : l.incident a c) (h' : l'.incident a c) {z : Sph} (hz : z ∈ closure l.room) (hz' : z ∈ closure l'.room)
    (hn : z ∉ a.packedLine.trace ∩ c.packedLine.trace) : points l.dom = points l'.dom := by
  obtain ⟨s₀, s₁, t₀, t₁, C⟩ := H.cof h
  obtain ⟨s₀', s₁', t₀', t₁', C'⟩ := H.cof h'
  rw [C.closure_room H] at hz
  rw [C'.closure_room H] at hz'
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨v', hv', e⟩ := hz'
  have e : v' = v := OnePoint.coe_injective e
  subst e
  rw [packed_trace H.la, packed_trace H.lc] at hn
  obtain ⟨rfl, rfl, rfl, rfl⟩ := H.meet_cell C.cell C'.cell hv hv' fun h => hn ⟨⟨_, h.1, rfl⟩, _, h.2, rfl⟩
  have h2 : pt '' (pk '' points l.dom) = pt '' (pk '' points l'.dom) := by
    rw [← image_comp, ← image_comp]; exact C.room.trans C'.room.symm
  exact image_injective.2 pk_injective (image_injective.2 (fun x y he => OnePoint.coe_injective he) h2)

/-- The position takes every value. -/
theorem Pst.surj (W : Wal a c T f Z u w) (hP : Pst T φ S f Z u w P) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : ∃ s ∈ Icc (0:ℝ) 1, P s = y := by
  have h0 : P 0 = 1 := (hP.con 0 i0 1 W.one).1 (by rw [stp_zero, lineArc_one])
  have h1 : P 1 = 0 := (hP.con 1 i1 0 W.zero).1 (by rw [stp_one, lineArc_zero])
  exact intermediate_value_Icc' zero_le_one hP.cont (by rwa [h0, h1])

namespace Run

variable (H : Run a c T B φ S) (W : Wal a c T f Z u w)
include H W

/-- A point of a wall in a lens is visited, and only while the path is in the lens. -/
theorem wall_time (hl : l ∈ T) {y : ℝ} (hy : y ∈ Ioo (u l) (w l)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (e : stp S s = lineArc f y) :
    ∃ v ∈ Ioo (0:ℝ) 1, Real.sigmoid (φ l v) = s := by
  have hyI : y ∈ Icc (0:ℝ) 1 := ⟨(W.Zs (W.uZ l hl)).1.trans hy.1.le, hy.2.le.trans (W.Zs (W.wZ l hl)).2⟩
  have hyZ := W.free l hl y hy
  have inj : ∀ {y'}, y' ∈ Z → stp S s ≠ lineArc f y' := fun h e' =>
    hyZ (lineArc_injOn W.line hyI (W.Zs h) (e.symm.trans e') ▸ h)
  rcases Icc_cases hs with rfl | rfl | h
  · exact absurd (by rw [stp_zero, lineArc_one]) (inj W.one)
  · exact absurd (by rw [stp_one, lineArc_zero]) (inj W.zero)
  · rcases H.cov (lt s) with ⟨l', hl', v, hv, e'⟩ | hz
    · have h1 := H.stp_room hl' (Ioo_subset_Icc_self hv)
      rw [e', sig_lt h, e] at h1
      obtain ⟨y', hy'⟩ := exists_between hy.2
      obtain ⟨x, x', -, h2, -⟩ := W.par l hl y y' hy.1 hy'.1 hy'.2
      have h3 : pt (lineArc f y) ∈ closure l.room := h2 ▸ (H.inc l hl).1.2.2.2.1.mapsTo (real_mem x)
      have h4 := H.one l hl l' hl' (H.str.meet (H.inc l hl) (H.inc l' hl') h3 h1 fun h => hyZ ((W.kon y hyI).1 h))
      subst h4
      exact ⟨v, hv, by rw [e', sig_lt h]⟩
    · obtain ⟨y', hy', e'⟩ := W.hit _ hz
      exact absurd (by rw [stp_mid S h, e']) (inj hy')

/-- **The points of a wall in a lens, in order.** -/
theorem lens_order (hl : l ∈ T) {y y' : ℝ} (h1 : u l < y) (h2 : y < y') (h3 : y' < w l) :
    (∃ v ∈ Icc (0:ℝ) 1, stp S (Real.sigmoid (φ l v)) = lineArc f y) ∧ (∃ v ∈ Icc (0:ℝ) 1, stp S (Real.sigmoid (φ l v)) = lineArc f y') ∧
    ∀ v ∈ Icc (0:ℝ) 1, stp S (Real.sigmoid (φ l v)) = lineArc f y → ∃ v' ∈ Icc (0:ℝ) 1, v' < v ∧ stp S (Real.sigmoid (φ l v')) = lineArc f y' := by
  obtain ⟨x, x', hx, ex, ex'⟩ := W.par l hl y y' h1 h2 h3
  have x0 : x ≠ 0 := by rcases hx with h | h; exacts [h.1.ne', h.2.ne]
  have x0' : x' ≠ 0 := by rcases hx with h | h; exacts [(h.1.trans h.2).ne', (h.1.trans h.2).ne]
  have hC := H.ch l hl
  have hinj : Injective pt := OnePoint.coe_injective
  have at' : ∀ {x : ℝ} {y : ℝ}, x ≠ 0 → l.chart (realPt x) = pt (lineArc f y) → ∀ v ∈ Icc (0:ℝ) 1,
      stp S (Real.sigmoid (φ l v)) = lineArc f y ↔ (B l).run v = realPt (-x⁻¹) := by
    intro x y hx e v hv
    rw [← hinj.eq_iff, H.stp_lens hl hv, ← e, ← N43_3Fin.exchange_realPt hx]
    constructor
    · intro h
      rw [← (H.inc l hl).1.2.2.2.1.injOn (H.toBase.mem_cl hl hv) (real_mem x) h, N3_2.exchange_exchange]
    · intro h; rw [h, N3_2.exchange_exchange]
  have ex1 : ∀ x : ℝ, ∃ v ∈ Icc (0:ℝ) 1, (B l).run v = realPt x := fun x => hC.real x
  refine ⟨(ex1 _).imp fun v hv => ⟨hv.1, (at' x0 ex v hv.1).2 hv.2⟩, (ex1 _).imp fun v hv => ⟨hv.1, (at' x0' ex' v hv.1).2 hv.2⟩, fun v hv h => ?_⟩
  have h4 := (at' x0 ex v hv).1 h
  have h5 : realPt (-x'⁻¹) ∈ Past (B l) v := by
    refine hC.order v hv (-x⁻¹) (-x'⁻¹) ?_ ⟨v, ⟨hv.1, le_rfl⟩, h4⟩
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩
    · right
      have := inv_strictAnti₀ h h'
      have := inv_pos.2 (h.trans h')
      constructor <;> linarith
    · left
      have := (inv_lt_inv_of_neg h' (h.trans h')).2 h
      have := inv_lt_zero.2 (h.trans h')
      constructor <;> linarith
  obtain ⟨v', hv', e⟩ := h5
  have hv'I : v' ∈ Icc (0:ℝ) 1 := ⟨hv'.1, hv'.2.trans hv.2⟩
  refine ⟨v', hv'I, lt_of_le_of_ne hv'.2 fun h6 => ?_, (at' x0' ex' v' hv'I).2 e⟩
  rw [h6, h4] at e
  have : -x⁻¹ = -x'⁻¹ := Complex.ofReal_injective (OnePoint.coe_injective e)
  have := inv_injective (neg_injective this)
  rcases hx with h | h
  · exact h.2.ne this
  · exact h.1.ne this.symm

/-- The path visits each point of the wall. -/
theorem covers (hP : Pst T φ S f Z u w P) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : ∃ s ∈ Icc (0:ℝ) 1, stp S s = lineArc f y := by
  by_cases hyZ : y ∈ Z
  · obtain ⟨s, hs, e⟩ := hP.surj W hy
    exact ⟨s, hs, (hP.con s hs y hyZ).2 e⟩
  · obtain ⟨l, hl, h⟩ := W.gap y hy hyZ
    obtain ⟨y', hy'⟩ := exists_between h.2
    obtain ⟨⟨v, hv, e⟩, -⟩ := H.lens_order W hl h.1 hy'.1 hy'.2
    exact ⟨_, Ioo_subset_Icc_self (sig_mem _), e⟩

/-- **The order of the visits is opposite to the order on the wall.** -/
theorem order (hP : Pst T φ S f Z u w P) {y y' : ℝ} (hy : 0 ≤ y) (h : y < y') (hy' : y' ≤ 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (e : stp S s = lineArc f y) : ∃ s' ∈ Icc (0:ℝ) 1, s' < s ∧ stp S s' = lineArc f y' := by
  have hB := H.toBase
  have hyI : y ∈ Icc (0:ℝ) 1 := ⟨hy, h.le.trans hy'⟩
  have hyI' : y' ∈ Icc (0:ℝ) 1 := ⟨hy.trans h.le, hy'⟩
  have sI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
  -- the earlier point is visited early, unless the two points are in one lens
  have late : ∀ {q : ℝ}, q ∈ Icc (0:ℝ) 1 → P s ≤ P q → q ≤ s := fun hq h => (hP.anti.le_iff_ge hs hq).1 h
  -- the position of the visit of `y`
  have key : ∀ z ∈ Z, y < z → (∀ l ∈ T, y ∈ Ioo (u l) (w l) → w l ≤ z) → P s < z := by
    intro z hz hyz hg
    by_cases hyZ : y ∈ Z
    · rwa [(hP.con s hs y hyZ).1 e]
    · obtain ⟨l, hl, hyl⟩ := W.gap y hyI hyZ
      obtain ⟨v, hv, e1⟩ := H.wall_time W hl hyl hs e
      refine lt_of_lt_of_le ?_ (hg l hl hyl)
      rw [← hP.at0 l hl, ← e1]
      exact hP.anti (sI _) (sI _) (hB.sig_mono hl i0 (Ioo_subset_Icc_self hv) hv.1)
  by_cases hyZ' : y' ∈ Z
  · obtain ⟨s', hs', e'⟩ := hP.surj W hyI'
    refine ⟨s', hs', ?_, (hP.con s' hs' y' hyZ').2 e'⟩
    refine (hP.anti.lt_iff_gt hs hs').1 ?_
    rw [e']
    exact key y' hyZ' h fun l hl hyl => not_lt.1 fun h' => W.free l hl y' ⟨hyl.1.trans h, h'⟩ hyZ'
  · obtain ⟨l', hl', hyl'⟩ := W.gap y' hyI' hyZ'
    by_cases hin : y ∈ Ioo (u l') (w l')
    · obtain ⟨v, hv, rfl⟩ := H.wall_time W hl' hin hs e
      obtain ⟨v', hv', h1, h2⟩ := (H.lens_order W hl' hin.1 h hyl'.2).2.2 v (Ioo_subset_Icc_self hv) e
      exact ⟨_, sI _, hB.sig_mono hl' hv' (Ioo_subset_Icc_self hv) h1, h2⟩
    · obtain ⟨y'', hy''⟩ := exists_between hyl'.2
      obtain ⟨v, hv, e1⟩ := (H.lens_order W hl' hyl'.1 hy''.1 hy''.2).1
      have hvo : ∃ v ∈ Ioo (0:ℝ) 1, Real.sigmoid (φ l' v) = Real.sigmoid (φ l' v) ∧ stp S (Real.sigmoid (φ l' v)) = lineArc f y' := by
        obtain ⟨v', h1, h2⟩ := H.wall_time W hl' hyl' (sI _) e1
        exact ⟨v', h1, rfl, h2 ▸ e1⟩
      obtain ⟨v', hv', -, e2⟩ := hvo
      refine ⟨_, sI _, (hB.sig_mono hl' (Ioo_subset_Icc_self hv') i1 hv'.2).trans_le (late (sI _) ?_), e2⟩
      rw [hP.at1 l' hl']
      have hyu : y ≤ u l' := not_lt.1 fun h' => hin ⟨h', h.trans hyl'.2⟩
      rcases hyu.eq_or_lt with h' | h'
      · rw [(hP.con s hs y (h' ▸ W.uZ l' hl')).1 e, h']
      · exact (key _ (W.uZ l' hl') h' fun l hl hyl => not_lt.1 fun g => W.free l hl _ ⟨hyl.1.trans h', g⟩ (W.uZ l' hl')).le

end Run

end IGBlueprint.Lib.N48_4Fin
