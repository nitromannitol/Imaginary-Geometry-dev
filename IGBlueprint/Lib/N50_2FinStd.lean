import IGBlueprint.Lib.N50_2FinStc

/-!
# Node 50.2: the image of the late part of a strip path is a band, first part

The banks: contacts, edges, order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N48_4Fin (stp sig_mem i0 i1)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

local notation "I" => unitInterval

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ} {Φ : SphereMap} {H : Wls a c T B φ S Z u w P} {V l l' : Lens} {s s' : Side} {r r' y y' : ℝ}

theorem side_ne (s : Side) : s ≠ s.opp := by cases s <;> exact fun h => by cases h

/-- A time in a lens which is not before the end of `V` is in a late lens. -/
theorem Wls.late_of (H : Wls a c T B φ S Z u w P) (hV : V ∈ T) (hl : l ∈ T) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (h1 : φ V 1 ≤ φ l v) : l ∈ lateT T φ V := by
  refine ⟨hl, ?_⟩
  by_contra h2
  push Not at h2
  have hB := H.run.toBase
  obtain ⟨v', hv', e⟩ := intermediate_value_Icc hv.1.le ((hB.cont l hl).mono (Icc_subset_Icc_right hv.2.le)) ⟨h2.le, h1⟩
  have h3 : v' ≠ 0 := fun h => by rw [h] at e; exact h2.ne e
  have hv1 : v' ∈ Ioo (0:ℝ) 1 := ⟨hv'.1.lt_of_ne' h3, hv'.2.trans_lt hv.2⟩
  have hm : max (φ l 0) (φ V 0) < φ V 1 := max_lt h2 (hB.mono V hV i0 i1 one_pos)
  obtain ⟨x, hx1, hx2⟩ := exists_between hm
  obtain ⟨p, hp, ep⟩ := intermediate_value_Ioo zero_le_one (hB.cont V hV) ⟨(le_max_right _ _).trans_lt hx1, hx2⟩
  obtain ⟨q, hq, eq⟩ := intermediate_value_Ioo hv1.1.le ((hB.cont l hl).mono (Icc_subset_Icc_right hv1.2.le)) ⟨(le_max_left _ _).trans_lt hx1, e ▸ hx2⟩
  have e2 := hB.disj l hl V hV ⟨x, ⟨q, ⟨hq.1, hq.2.trans hv1.2⟩, eq⟩, p, hp, ep⟩
  subst e2
  exact absurd h1 (not_le.2 (hB.mono l hl (Ioo_subset_Icc_self hv) i1 hv.2))

/-- A visit of the walls behind `V` is late. -/
theorem Wls.time_late (H : Wls a c T B φ S Z u w P) (hV : V ∈ T) (hr : r ∈ I) (hy : y ∈ Icc 0 (u s V)) (e : stp S r = lineArc (wl a c s).pos y) :
    Real.sigmoid (φ V 1) ≤ r := by
  have huZ := (H.wal s).uZ V hV
  have hsI := Wls.sI H (φ V 1)
  have e1 : stp S (Real.sigmoid (φ V 1)) = lineArc (wl a c s).pos (u s V) := ((H.pst s).con _ hsI _ huZ).2 ((H.pst s).at1 V hV)
  rcases hy.2.eq_or_lt with h | h
  · rw [h] at e; exact ((H.pst s).once huZ hsI hr e1 e).le
  · obtain ⟨r', hr', h1, e'⟩ := H.run.order (H.wal s) (H.pst s) hy.1 h (H.uI hV s).2 hr e
    rw [(H.pst s).once huZ hsI hr' e1 e']; exact h1.le

/-- The late path covers the walls behind `V`. -/
theorem Wls.cov_late (H : Wls a c T B φ S Z u w P) (hV : V ∈ T) (hy : y ∈ Icc 0 (u s V)) :
    ∃ r ∈ Icc (Real.sigmoid (φ V 1)) 1, stp S r = lineArc (wl a c s).pos y := by
  obtain ⟨r, hr, e⟩ := H.run.covers (H.wal s) (H.pst s) ⟨hy.1, hy.2.trans (H.uI hV s).2⟩
  exact ⟨r, ⟨H.time_late hV hr hy e, hr.2⟩, e⟩

/-- Two gaps with a common point are equal. -/
theorem Wls.same_gap (H : Wls a c T B φ S Z u w P) (hl : l ∈ T) (hl' : l' ∈ T) (h1 : u s l < w s l') (h2 : u s l' < w s l) : l = l' := by
  have W := H.wal s
  have a1 := fun h => W.free l' hl' (u s l) ⟨h, h1⟩ (W.uZ l hl)
  have a2 := fun h => W.free l hl (u s l') ⟨h, h2⟩ (W.uZ l' hl')
  have a3 := fun h => W.free l' hl' (w s l) ⟨h2, h⟩ (W.wZ l hl)
  have a4 := fun h => W.free l hl (w s l') ⟨h1, h⟩ (W.wZ l' hl')
  exact W.uni l hl l' hl' (le_antisymm (not_lt.1 a1) (not_lt.1 a2)) (le_antisymm (not_lt.1 a4) (not_lt.1 a3))

/-- **The band of the late part**: the curves. -/
structure Bbd (M : Pct Φ H V) (Z' : BankPair) (ψ : Side → ℝ → ℝ) (X' : Curve) (χ : ℝ → ℝ) : Prop where
  bank : ∀ s, Pm (Z' s) (gw Φ a c s) 0 (u s V) (ψ s)
  path : Pm X' (gs Φ S) (Real.sigmoid (φ V 1)) 1 χ

namespace Bbd
variable {M : Pct Φ H V} {Z' : BankPair} {ψ : Side → ℝ → ℝ} {X' : Curve} {χ : ℝ → ℝ} (N : Bbd M Z' ψ X' χ) {z : Sph}
include N

theorem con_iff (s : Side) : z ∈ Z'.contacts ↔ ∃ y ∈ Z s, y ≤ u s V ∧ z = gw Φ a c s y := by
  have hI := M.subI
  constructor
  · intro hz
    have hz' : ∀ s, z ∈ (Z' s).trace := fun s => by cases s; exacts [hz.1, hz.2]
    have h1 := hz' s
    have h2 := hz' s.opp
    rw [(N.bank _).trace] at h1 h2
    obtain ⟨y, hy, rfl⟩ := h1
    obtain ⟨x, hx, e⟩ := h2
    exact ⟨y, (H.con_iff (side_ne s) (hI s hy)).2 ⟨x, hI _ hx, (M.gw_eq hy hx).1 e.symm⟩, hy.2, rfl⟩
  · rintro ⟨y, hy, hyu, rfl⟩
    have hyI := (H.wal s).Zs hy
    have h1 : gw Φ a c s y ∈ (Z' s).trace := (N.bank s).on ⟨hyI.1, hyu⟩
    obtain ⟨x, hx, e⟩ := (H.con_iff (side_ne s) hyI).1 hy
    have h2 : gw Φ a c s y ∈ (Z' s.opp).trace := by
      have hxu := (H.ord' hyI hx (H.uI M.mem s) (H.uI M.mem s.opp) e (H.en_eq M.mem s s.opp)).1 hyu
      rw [(M.gw_eq ⟨hyI.1, hyu⟩ ⟨hx.1, hxu⟩).2 e]
      exact (N.bank _).on ⟨hx.1, hxu⟩
    cases s; exacts [⟨h1, h2⟩, ⟨h2, h1⟩]

theorem across (hl : l ∈ lateT T φ V) (s : Side) : (Z'.across (cham Φ l) s).openTrace = gw Φ a c s '' Ioo (u s l) (w s l) := by
  show ((Z' s).between (Φ l.entry) (Φ l.exit)).openTrace = _
  rw [M.en_w hl.1 s, M.ex_w hl.1 s]
  exact (N.bank s).bopen (M.gw_inj s) (M.late_u hl s).1 (M.late_u hl s).2 ((H.wal s).uw l hl.1)

theorem ends (hl : l ∈ lateT T φ V) : (cham Φ l).enter ∈ Z'.contacts ∧ (cham Φ l).leave ∈ Z'.contacts ∧
    ∀ s, (Z' s).precedes (cham Φ l).leave (cham Φ l).enter := by
  refine ⟨(N.con_iff .left).2 ⟨_, (H.wal _).wZ l hl.1, (M.late_u hl _).2.2, M.ex_w hl.1 _⟩,
    (N.con_iff .left).2 ⟨_, (H.wal _).uZ l hl.1, (M.late_u hl _).1.2, M.en_w hl.1 _⟩, fun s => ?_⟩
  show (Z' s).precedes (Φ l.entry) (Φ l.exit)
  rw [M.en_w hl.1 s, M.ex_w hl.1 s]
  exact ((N.bank s).prec (M.gw_inj s) (M.late_u hl s).1 (M.late_u hl s).2).2 ((H.wal s).uw l hl.1).le

theorem fit : cham Φ '' lateT T φ V ⊆ Z'.disks := by
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := N.ends hl
  refine ⟨h1, h2, h3, Φ ∘ l.chart, M.strip l hl, fun s => ?_⟩
  rw [N.across hl s]
  show Φ ∘ l.chart '' _ = _
  rw [image_comp, show l.chart '' s.physicalRay = IGBlueprint.bank l.chart s from rfl, H.bnk s l hl.1, image_image, image_image]
  rfl

theorem walk (s : Side) : (Z' s).Simple ∧ (Z' s).start = X'.finish ∧ (Z' s).finish = X'.start := by
  refine ⟨(N.bank s).simple (M.gw_inj s), ?_, ?_⟩
  · rw [(N.bank s).start, N.path.finish]; unfold gw gs; rw [lineArc_zero, N48_4Fin.stp_one]
  · rw [(N.bank s).finish, N.path.start, ← M.en_w M.mem s, M.en_s M.mem]

theorem order (x : Sph) (hx : x ∈ Z'.contacts) (y : Sph) (hy : y ∈ Z'.contacts) : (Z' .left).precedes x y ↔ (Z' .right).precedes x y := by
  obtain ⟨p, hp, hp', rfl⟩ := (N.con_iff .left).1 hx
  obtain ⟨q, hq, hq', rfl⟩ := (N.con_iff .left).1 hy
  obtain ⟨p₂, hp₂, hp₂', e⟩ := (N.con_iff .right).1 hx
  obtain ⟨q₂, hq₂, hq₂', e'⟩ := (N.con_iff .right).1 hy
  have hpI := (H.wal _).Zs hp
  have hqI := (H.wal _).Zs hq
  have hpI₂ := (H.wal _).Zs hp₂
  have hqI₂ := (H.wal _).Zs hq₂
  rw [(N.bank .left).prec (M.gw_inj _) ⟨hpI.1, hp'⟩ ⟨hqI.1, hq'⟩, e, e', (N.bank .right).prec (M.gw_inj _) ⟨hpI₂.1, hp₂'⟩ ⟨hqI₂.1, hq₂'⟩]
  exact H.ord' hpI hpI₂ hqI hqI₂ ((M.gw_eq ⟨hpI.1, hp'⟩ ⟨hpI₂.1, hp₂'⟩).1 e) ((M.gw_eq ⟨hqI.1, hq'⟩ ⟨hqI₂.1, hq₂'⟩).1 e')

theorem thin (d : Curve) (hd : d.Simple) : ¬ d.trace ⊆ Z'.contacts := by
  intro hs
  have key : ∀ x ∈ d.trace, ∃ y ∈ Z .left, y ≤ u .left V ∧ x = gw Φ a c .left y := fun x hx => (N.con_iff .left).1 (hs hx)
  obtain ⟨p, hp, hp', ep⟩ := key (d.run 0) ⟨0, i0, rfl⟩
  obtain ⟨q, hq, hq', eq⟩ := key (d.run 1) ⟨1, i1, rfl⟩
  have hpq : p ≠ q := fun h => zero_ne_one (hd i0 i1 (by rw [ep, eq, h]))
  -- a point between them which is no contact
  have main : ∀ p q : ℝ, p ∈ Z .left → q ∈ Z .left → p ≤ u .left V → q ≤ u .left V → p < q → gw Φ a c .left p ∈ d.trace → gw Φ a c .left q ∈ d.trace → False := by
    intro p q hp hq hp' hq' h h1 h2
    have hpI := (H.wal _).Zs hp
    have hqI := (H.wal _).Zs hq
    obtain ⟨m, hm, hmZ⟩ := (H.wal .left).thin p q hpI.1 h hqI.2
    have hmu : m ∈ Icc 0 (u .left V) := ⟨hpI.1.trans hm.1.le, hm.2.le.trans hq'⟩
    have cl : ∀ {x y : ℝ}, x ∈ Icc 0 (u .left V) → y ∈ Icc 0 (u .left V) → IsClosed (gw Φ a c .left '' Icc x y) := fun hx hy =>
      (isCompact_Icc.image_of_continuousOn ((M.gw_cont .left).mono (Icc_subset_Icc hx.1 hy.2))).isClosed
    have z0 : (0:ℝ) ∈ Icc 0 (u .left V) := ⟨le_rfl, (H.uI M.mem _).1⟩
    have z1 : u .left V ∈ Icc 0 (u .left V) := ⟨(H.uI M.mem _).1, le_rfl⟩
    have hcn : IsPreconnected d.trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run d).continuousOn
    obtain ⟨x, hx, ⟨y₁, hy₁, e₁⟩, y₂, hy₂, e₂⟩ := isPreconnected_closed_iff.1 hcn _ _ (cl z0 hmu) (cl hmu z1) (fun x hx => by
      obtain ⟨y, hy, hy', rfl⟩ := key x hx
      rcases le_total y m with h | h
      · exact .inl ⟨y, ⟨((H.wal _).Zs hy).1, h⟩, rfl⟩
      · exact .inr ⟨y, ⟨h, hy'⟩, rfl⟩) ⟨_, h1, p, ⟨hpI.1, hm.1.le⟩, rfl⟩ ⟨_, h2, q, ⟨hm.2.le, hq'⟩, rfl⟩
    have e3 := M.gw_inj .left ⟨hy₁.1, hy₁.2.trans hmu.2⟩ ⟨hmu.1.trans hy₂.1, hy₂.2⟩ (e₁.trans e₂.symm)
    have e4 : y₁ = m := le_antisymm hy₁.2 (e3 ▸ hy₂.1)
    obtain ⟨y, hy, hy', e⟩ := key x hx
    rw [← e₁, e4] at e
    exact hmZ (M.gw_inj .left hmu ⟨((H.wal _).Zs hy).1, hy'⟩ e ▸ hy)
  rcases hpq.lt_or_gt with h | h
  · exact main p q hp hq hp' hq' h (ep ▸ ⟨0, i0, rfl⟩) (eq ▸ ⟨1, i1, rfl⟩)
  · exact main q p hq hp hq' hp' h (eq ▸ ⟨1, i1, rfl⟩) (ep ▸ ⟨0, i0, rfl⟩)

theorem edge (s : Side) (z : Sph) (hz : z ∈ (Z' s).trace \ Z'.contacts) :
    ∃! C, C ∈ cham Φ '' lateT T φ V ∧ z ∈ (Z'.across C s).openTrace := by
  obtain ⟨hz1, hz2⟩ := hz
  rw [(N.bank s).trace] at hz1
  obtain ⟨y, hy, rfl⟩ := hz1
  have hyZ : y ∉ Z s := fun h => hz2 ((N.con_iff s).2 ⟨y, h, hy.2, rfl⟩)
  obtain ⟨l, hl, hly⟩ := (H.wal s).gap y (M.subI s hy) hyZ
  have hlt : l ∈ lateT T φ V := ⟨hl, (H.late_iff M.mem hl s).2 (not_lt.1 fun h =>
    (H.wal s).free l hl _ ⟨hly.1.trans_le hy.2, h⟩ ((H.wal s).uZ V M.mem))⟩
  refine ⟨_, ⟨⟨l, hlt, rfl⟩, by rw [N.across hlt s]; exact ⟨y, hly, rfl⟩⟩, ?_⟩
  rintro _ ⟨⟨l', hl', rfl⟩, h⟩
  rw [N.across hl' s] at h
  obtain ⟨y', hy', e⟩ := h
  have h1 := M.late_u hl' s
  have e1 := M.gw_inj s ⟨h1.1.1.trans hy'.1.le, hy'.2.le.trans h1.2.2⟩ hy e
  subst e1
  rw [H.same_gap (s := s) hl hl'.1 (hly.1.trans hy'.2) (hy'.1.trans hly.2)]

end Bbd

end IGBlueprint.Lib.N50_2Fin
