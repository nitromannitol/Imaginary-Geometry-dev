import IGBlueprint.Lib.N48_4FinStp

/-!
# Node 48.4: one sheet for the whole path

The aim (`Pre.exists_run`, next file): a path which after the exponential map runs through the lenses in the order of the two walls does so in the logarithmic
plane, after one deck translation. The walls may touch themselves after the exponential map. The model `S₀` runs through the lenses along the
chords, and in the remaining times it is at the contact `pos` between the lenses which are visited before and after. It is continuous, since the
lenses near a contact are small (`small`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N48_1Fin (near_line near_time lt_between)
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {u w p q : Lens → ℝ} {s t : ℝ}

theorem Cof.dom_eq (H : Str a c) {s₀ s₁ t₀ t₁ : ℝ} (h : Cof a c l s₀ s₁ t₀ t₁) :
    points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
  have h1 : packed '' points l.dom = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := h.room
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, e⟩ := h1.subset ⟨z, hz, rfl⟩
    have : x = pk z := OnePoint.coe_injective e
    rw [mem_preimage, ← this]; exact hx
  · intro hz
    obtain ⟨x, hx, e⟩ := h1.superset ⟨pk z, hz, rfl⟩
    have : x = z := pk_injective (OnePoint.coe_injective e)
    exact this ▸ hx

/-- **The lenses near a contact are small.** -/
theorem small (H : Str a c) (hC : ∀ l ∈ T, Cof a c l (u l) (w l) (p l) (q l)) {y : ℝ} (hy : y ∈ Con a c) (hy0 : y ∈ Ioo (0:ℝ) 1) {N : Set ℂ}
    (hN : IsOpen N) (hyN : a.pos (lt y) ∈ N) : ∃ δ > 0, ∀ l ∈ T, y - δ < u l → w l < y + δ → closure (points l.dom) ⊆ N := by
  obtain ⟨-, x, hx, ex⟩ := hy
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((N48_1Fin.pk_open hN).mem_nhds ⟨_, hyN, rfl⟩)
  rw [← lineArc_mid hy0] at hrN
  have hca := (lineArc_continuousOn H.la).continuousAt (Icc_mem_nhds hy0.1 hy0.2)
  have hxi : x ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam hx (ex ▸ lineArc_mem hy0)
  have hcc := (lineArc_continuousOn H.lc).continuousAt (Icc_mem_nhds hxi.1 hxi.2)
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hcc r hr
  -- the inverse of the second line
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ x' ∈ Icc (0:ℝ) 1, dist (lineArc c.pos x') (lineArc c.pos x) < ρ → |x' - x| < η := by
    by_contra hn
    push Not at hn
    have hK : IsCompact (Icc (0:ℝ) 1 \ ball x η) := isCompact_Icc.diff isOpen_ball
    have hKc : IsClosed (lineArc c.pos '' (Icc (0:ℝ) 1 \ ball x η)) := (hK.image_of_continuousOn ((lineArc_continuousOn H.lc).mono sdiff_subset)).isClosed
    have hx' : lineArc c.pos x ∈ (lineArc c.pos '' (Icc (0:ℝ) 1 \ ball x η))ᶜ := by
      rintro ⟨x', hx', e⟩
      exact hx'.2 (lineArc_injOn H.lc hx'.1 hx e ▸ mem_ball_self hη)
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl _ hx'
    obtain ⟨x', h1, h2, h3⟩ := hn ρ hρ
    exact hb h2 ⟨x', ⟨h1, fun h => absurd (by rwa [mem_ball, Real.dist_eq] at h) (not_lt.2 h3)⟩, rfl⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hca (min r ρ) (lt_min hr hρ)
  refine ⟨δ, hδ, fun l hl h1 h2 => ?_⟩
  have h := hC l hl
  have hn : ∀ {s}, s ∈ Icc (u l) (w l) → dist (lineArc a.pos s) (lineArc a.pos y) < min r ρ := fun {s} hs => hδ' (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have h0 := hρ' (p l) h.cell.t0I (by rw [← h.cell.opening, ex]; exact (hn (left_mem_Icc.2 h.cell.slt.le)).trans_le (min_le_right _ _))
  have h1 := hρ' (q l) h.cell.t1I (by rw [← h.cell.closing, ex]; exact (hn (right_mem_Icc.2 h.cell.slt.le)).trans_le (min_le_right _ _))
  rw [abs_lt] at h0 h1
  have hloop : loop a.pos c.pos (u l) (w l) (p l) (q l) ⊆ closedBall (lineArc a.pos y) r := by
    rintro z (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ((hn hs).trans_le (min_le_left _ _)).le
    · rw [mem_closedBall, ← ex]
      exact (hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])).le
  have h3 : closure (jordanIn (loop a.pos c.pos (u l) (w l) (p l) (q l))) ⊆ pk '' N :=
    (closure_minimal (N48_1Fin.jordanIn_ball hr.le hloop) isClosed_closedBall).trans hrN
  intro z hz
  rw [h.dom_eq H] at hz
  exact pk_image_iff.1 (h3 (continuous_pk.closure_preimage_subset _ hz))

namespace Pre

variable (H : Pre a c T B φ S)
include H

theorem inside (hl : l ∈ T) : (∃ v ∈ Ioo (0:ℝ) 1, φ l v = s) ↔ φ l 0 < s ∧ s < φ l 1 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨H.mono l hl i0 (Ioo_subset_Icc_self hv) hv.1, H.mono l hl (Ioo_subset_Icc_self hv) i1 hv.2⟩
  · intro h
    exact intermediate_value_Ioo zero_le_one (H.cont l hl) h

theorem len (hl : l ∈ T) : φ l 0 < φ l 1 := H.mono l hl i0 i1 one_pos

theorem lp_zero (hC : ∀ l ∈ T, Cof a c l (u l) (w l) (p l) (q l)) (hl : l ∈ T) (hw : w l ∈ Ioo (0:ℝ) 1) : lp B l 0 = a.pos (lt (w l)) := by
  have h1 := H.toBase.lp_packed hl i0
  rw [(H.ch l hl).st, N33_1Fin.exchange_zero] at h1
  have h2 : packed (lp B l 0) = pt (lineArc a.pos (w l)) := h1.trans (hC l hl).ex
  rw [lineArc_mid hw] at h2
  exact pk_injective (OnePoint.coe_injective h2)

theorem lp_one (hC : ∀ l ∈ T, Cof a c l (u l) (w l) (p l) (q l)) (hl : l ∈ T) (hw : u l ∈ Ioo (0:ℝ) 1) : lp B l 1 = a.pos (lt (u l)) := by
  have h1 := H.toBase.lp_packed hl i1
  rw [(H.ch l hl).fn, N33_1Fin.exchange_pole] at h1
  have h2 : packed (lp B l 1) = pt (lineArc a.pos (u l)) := h1.trans (hC l hl).en
  rw [lineArc_mid hw] at h2
  exact pk_injective (OnePoint.coe_injective h2)

end Pre

/-- The place on the first line between the lenses before and after the time `s`. -/
def pos (T : Set Lens) (φ : Lens → ℝ → ℝ) (w : Lens → ℝ) (s : ℝ) : ℝ := sSup (insert 0 {x | ∃ l ∈ T, s ≤ φ l 0 ∧ x = w l})

/-- The time `s` is in no open lens. -/
def Out (T : Set Lens) (φ : Lens → ℝ → ℝ) (s : ℝ) : Prop := ∀ l ∈ T, s ≤ φ l 0 ∨ φ l 1 ≤ s

/-- The data on the first line. -/
structure Dat (a c : Passage) (T : Set Lens) (B : Lens → Curve) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) (u w p q : Lens → ℝ) : Prop where
  pre : Pre a c T B φ S
  cof : ∀ l ∈ T, Cof a c l (u l) (w l) (p l) (q l)
  wal : Wal a c T a.pos (Con a c) u w

namespace Dat

variable (H : Dat a c T B φ S u w p q)
include H

theorem tot (hl : l ∈ T) (hl' : l' ∈ T) (h : l ≠ l') : w l ≤ u l' ∨ w l' ≤ u l := by
  have W := H.wal
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  have a1 : u l' ≤ u l := not_lt.1 fun h' => W.free l hl _ ⟨h', h1⟩ (W.uZ l' hl')
  have a2 : u l ≤ u l' := not_lt.1 fun h' => W.free l' hl' _ ⟨h', h2⟩ (W.uZ l hl)
  have e := le_antisymm a2 a1
  have a3 : w l ≤ w l' := not_lt.1 fun h' => W.free l hl _ ⟨h2, h'⟩ (W.wZ l' hl')
  have a4 : w l' ≤ w l := not_lt.1 fun h' => W.free l' hl' _ ⟨h1, h'⟩ (W.wZ l hl)
  exact h (W.uni l hl l' hl' e (le_antisymm a3 a4))

/-- The lens which is visited later is nearer to the target. -/
theorem later (hl : l ∈ T) (hl' : l' ∈ T) (h : φ l 1 ≤ φ l' 0) : w l' ≤ u l := by
  have h1 := H.pre.len hl
  have h2 := H.pre.len hl'
  refine (H.tot hl hl' (by rintro rfl; linarith)).resolve_left fun h' => ?_
  have := H.pre.ord l hl l' hl' (H.cof l hl) (H.cof l' hl') h'
  linarith

theorem sooner (hl : l ∈ T) (hl' : l' ∈ T) (h : w l' ≤ u l) : φ l 1 ≤ φ l' 0 := H.pre.ord l' hl' l hl (H.cof l' hl') (H.cof l hl) h

theorem bdd : BddAbove (insert 0 {x | ∃ l ∈ T, s ≤ φ l 0 ∧ x = w l}) := by
  refine ⟨1, ?_⟩
  rintro x (rfl | ⟨l, hl, -, rfl⟩)
  · exact zero_le_one
  · exact (H.wal.Zs (H.wal.wZ l hl)).2

theorem pos_ge (hl : l ∈ T) (h : s ≤ φ l 0) : w l ≤ pos T φ w s := le_csSup H.bdd (.inr ⟨l, hl, h, rfl⟩)

theorem pos_le (hl : l ∈ T) (h : φ l 1 ≤ s) : pos T φ w s ≤ u l := by
  refine csSup_le ⟨0, .inl rfl⟩ ?_
  rintro x (rfl | ⟨l', hl', h', rfl⟩)
  · exact (H.wal.Zs (H.wal.uZ l hl)).1
  · exact H.later hl hl' (h.trans h')

theorem pos_mem : pos T φ w s ∈ Con a c := by
  have h1 := csSup_mem_closure (s := insert 0 {x | ∃ l ∈ T, s ≤ φ l 0 ∧ x = w l}) ⟨0, .inl rfl⟩ H.bdd
  refine closure_minimal ?_ (isClosed_con H.pre.str.la H.pre.str.lc) h1
  rintro x (rfl | ⟨l, hl, -, rfl⟩)
  · exact H.wal.zero
  · exact H.wal.wZ l hl

theorem pos_anti (h : s ≤ t) : pos T φ w t ≤ pos T φ w s := by
  refine csSup_le ⟨0, .inl rfl⟩ ?_
  rintro x (rfl | ⟨l, hl, h', rfl⟩)
  · exact le_csSup H.bdd (.inl rfl)
  · exact H.pos_ge hl (h.trans h')

theorem exists_later (h : Out T φ s) {t : ℝ} (hst : s < t) : ∃ l ∈ T, s ≤ φ l 0 ∧ φ l 0 < t := by
  obtain ⟨l, hl, r, hr, hr'⟩ := H.pre.dens s t hst
  have h1 := (H.pre.inside hl).1 hr'
  exact ⟨l, hl, (h l hl).resolve_right fun h2 => by linarith [hr.1, h1.2], h1.1.trans hr.2⟩

theorem exists_sooner (h : Out T φ s) {t : ℝ} (hst : t < s) : ∃ l ∈ T, φ l 1 ≤ s ∧ t < φ l 1 := by
  obtain ⟨l, hl, r, hr, hr'⟩ := H.pre.dens t s hst
  have h1 := (H.pre.inside hl).1 hr'
  exact ⟨l, hl, (h l hl).resolve_left fun h2 => by linarith [hr.2, h1.1], hr.1.trans h1.2⟩

theorem pos_ioo (h : Out T φ s) : pos T φ w s ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨l, hl, h1, -⟩ := H.exists_later h (lt_add_one s)
  obtain ⟨l', hl', h2, -⟩ := H.exists_sooner h (sub_one_lt s)
  have W := H.wal
  exact ⟨((W.Zs (W.uZ l hl)).1.trans_lt (W.uw l hl)).trans_le (H.pos_ge hl h1),
    (H.pos_le hl' h2).trans_lt ((W.uw l' hl').trans_le (W.Zs (W.wZ l' hl')).2)⟩

theorem out_zero (hl : l ∈ T) : Out T φ (φ l 0) := fun l' hl' => by
  rcases eq_or_ne l l' with rfl | h
  · exact .inl le_rfl
  · rcases H.tot hl hl' h with h1 | h1
    · exact .inr (H.sooner hl' hl h1)
    · exact .inl ((H.pre.len hl).le.trans (H.sooner hl hl' h1))

theorem out_one (hl : l ∈ T) : Out T φ (φ l 1) := fun l' hl' => by
  rcases eq_or_ne l l' with rfl | h
  · exact .inr le_rfl
  · rcases H.tot hl hl' h with h1 | h1
    · exact .inr ((H.sooner hl' hl h1).trans (H.pre.len hl).le)
    · exact .inl (H.sooner hl hl' h1)

theorem pos_zero (hl : l ∈ T) : pos T φ w (φ l 0) = w l := by
  refine le_antisymm (csSup_le ⟨0, .inl rfl⟩ ?_) (H.pos_ge hl le_rfl)
  rintro x (rfl | ⟨l', hl', h', rfl⟩)
  · exact (H.wal.Zs (H.wal.wZ l hl)).1
  · rcases eq_or_ne l l' with rfl | h
    · exact le_rfl
    · rcases H.tot hl hl' h with h1 | h1
      · have := H.sooner hl' hl h1
        have := H.pre.len hl'
        linarith
      · exact h1.trans (H.wal.uw l hl).le

/-- A lens between two places on the line. -/
theorem lens_between {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : ∃ l ∈ T, ∃ z ∈ Ioo x y, u l < z ∧ z < w l := by
  obtain ⟨z, hz, hzn⟩ := H.wal.thin x y hx hxy hy
  obtain ⟨l, hl, h⟩ := H.wal.gap z ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩ hzn
  exact ⟨l, hl, z, hz, h.1, h.2⟩

theorem pos_one (hl : l ∈ T) : pos T φ w (φ l 1) = u l := by
  refine le_antisymm (H.pos_le hl le_rfl) (not_lt.1 fun h => ?_)
  obtain ⟨l', hl', z, hz, h1, h2⟩ := H.lens_between (H.wal.Zs H.pos_mem).1 h (H.wal.Zs (H.wal.uZ l hl)).2
  have h3 : w l' ≤ u l := not_lt.1 fun h' => H.wal.free l' hl' (u l) ⟨h1.trans hz.2, h'⟩ (H.wal.uZ l hl)
  have := H.pos_ge hl' (H.sooner hl hl' h3)
  linarith [hz.1]

/-- **The model path near a time in no open lens.** -/
theorem near (hs : Out T φ s) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝 s, (∃ l ∈ T, (φ l 0 = s ∨ φ l 1 = s) ∧ ∃ v ∈ Icc (0:ℝ) 1, φ l v = t) ∨
    (∃ l ∈ T, (∃ v ∈ Ioo (0:ℝ) 1, φ l v = t) ∧ pos T φ w s - δ < u l ∧ w l < pos T φ w s + δ) ∨ Out T φ t ∧ |pos T φ w t - pos T φ w s| < δ := by
  set y := pos T φ w s with hy
  have hyi := H.pos_ioo hs
  have W := H.wal
  have hd : ∀ t, Out T φ t ∨ ∃ l ∈ T, ∃ v ∈ Ioo (0:ℝ) 1, φ l v = t := fun t => by
    by_contra hn
    push Not at hn
    obtain ⟨h1, h2⟩ := hn
    refine h1 fun l hl => ?_
    by_contra h3
    push Not at h3
    obtain ⟨v, hv, e⟩ := (H.pre.inside hl).2 h3
    exact h2 l hl v hv e
  -- a later lens
  obtain ⟨l₁, hl₁, z₁, hz₁, b1, b2⟩ := H.lens_between (le_max_left 0 (y - δ)) (max_lt hyi.1 (by linarith)) hyi.2.le
  have c1 : w l₁ ≤ y := not_lt.1 fun h' => W.free l₁ hl₁ y ⟨b1.trans hz₁.2, h'⟩ H.pos_mem
  have c2 : s ≤ φ l₁ 0 := (hs l₁ hl₁).resolve_right fun h => by linarith [H.pos_le hl₁ h, hz₁.2]
  have c3 : y - δ < w l₁ := ((le_max_right _ _).trans_lt hz₁.1).trans b2
  -- a sooner lens
  obtain ⟨l₂, hl₂, z₂, hz₂, b3, b4⟩ := H.lens_between hyi.1.le (lt_min hyi.2 (show y < y + δ by linarith)) (min_le_left _ _)
  have c4 : y ≤ u l₂ := not_lt.1 fun h' => W.free l₂ hl₂ y ⟨h', hz₂.1.trans b4⟩ H.pos_mem
  have c5 : φ l₂ 1 ≤ s := (hs l₂ hl₂).resolve_left fun h => by linarith [H.pos_ge hl₂ h, hz₂.1]
  have c6 : u l₂ < y + δ := b3.trans (hz₂.2.trans_le (min_le_right _ _))
  -- the times after `s`
  have hR : ∀ᶠ t in 𝓝 s, s < t → (∃ l ∈ T, (φ l 0 = s ∨ φ l 1 = s) ∧ ∃ v ∈ Icc (0:ℝ) 1, φ l v = t) ∨
      (∃ l ∈ T, (∃ v ∈ Ioo (0:ℝ) 1, φ l v = t) ∧ y - δ < u l ∧ w l < y + δ) ∨ Out T φ t ∧ |pos T φ w t - y| < δ := by
    rcases c2.eq_or_lt with e | h
    · filter_upwards [Iio_mem_nhds (show s < φ l₁ 1 by rw [e]; exact H.pre.len hl₁)] with t ht hst
      obtain ⟨v, hv, ev⟩ := (H.pre.inside hl₁).2 ⟨e ▸ hst, ht⟩
      exact .inl ⟨l₁, hl₁, .inl e.symm, v, Ioo_subset_Icc_self hv, ev⟩
    · filter_upwards [Iio_mem_nhds h] with t ht hst
      have ht : t < φ l₁ 0 := ht
      right
      rcases hd t with ho | ⟨l, hl, hv⟩
      · refine .inr ⟨ho, ?_⟩
        have h1 := H.pos_ge hl₁ ht.le
        have h2 := H.pos_anti hst.le
        rw [abs_lt]; constructor <;> linarith
      · refine .inl ⟨l, hl, hv, ?_⟩
        obtain ⟨h1, h2⟩ := (H.pre.inside hl).1 hv
        have h3 : s ≤ φ l 0 := (hs l hl).resolve_right fun h' => by linarith
        have h4 := H.pos_ge hl h3
        have h5 : φ l 1 ≤ φ l₁ 0 := (H.out_zero hl₁ l hl).resolve_left fun h' => by linarith
        have h6 := H.later hl hl₁ h5
        constructor <;> linarith
  have hL : ∀ᶠ t in 𝓝 s, t < s → (∃ l ∈ T, (φ l 0 = s ∨ φ l 1 = s) ∧ ∃ v ∈ Icc (0:ℝ) 1, φ l v = t) ∨
      (∃ l ∈ T, (∃ v ∈ Ioo (0:ℝ) 1, φ l v = t) ∧ y - δ < u l ∧ w l < y + δ) ∨ Out T φ t ∧ |pos T φ w t - y| < δ := by
    rcases c5.eq_or_lt with e | h
    · filter_upwards [Ioi_mem_nhds (show φ l₂ 0 < s by rw [← e]; exact H.pre.len hl₂)] with t ht hst
      obtain ⟨v, hv, ev⟩ := (H.pre.inside hl₂).2 ⟨ht, e ▸ hst⟩
      exact .inl ⟨l₂, hl₂, .inr e, v, Ioo_subset_Icc_self hv, ev⟩
    · filter_upwards [Ioi_mem_nhds h] with t ht hst
      have ht : φ l₂ 1 < t := ht
      right
      rcases hd t with ho | ⟨l, hl, hv⟩
      · refine .inr ⟨ho, ?_⟩
        have h1 := H.pos_le hl₂ ht.le
        have h2 := H.pos_anti hst.le
        rw [abs_lt]; constructor <;> linarith
      · refine .inl ⟨l, hl, hv, ?_⟩
        obtain ⟨h1, h2⟩ := (H.pre.inside hl).1 hv
        have h3 : φ l 1 ≤ s := (hs l hl).resolve_left fun h' => by linarith
        have h4 := H.pos_le hl h3
        have h5 : φ l₂ 1 ≤ φ l 0 := (H.out_one hl₂ l hl).resolve_right fun h' => by linarith
        have h6 := H.later hl₂ hl h5
        constructor <;> linarith
  filter_upwards [hR, hL] with t h1 h2
  rcases lt_trichotomy t s with h | rfl | h
  · exact h2 h
  · exact .inr (.inr ⟨hs, by rw [sub_self, abs_zero]; exact hδ⟩)
  · exact h1 h

end Dat

end IGBlueprint.Lib.N48_4Fin
