import IGBlueprint.Lib.N48_4FinTil

/-!
# Node 48.4: the strip path is determined by the walls and the chords

`Sat … Y`: the curve `Y` traverses a wall backwards, is at each contact once, is elsewhere in the time interval of a lens, and runs through
each lens along a given chord. `Sat.uniq`: at most one curve has these properties. The position `q t` on the wall is monotone and onto, and
`Y.run t = can (q t)` for one function `can` which does not depend on `Y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- **A curve through the lenses.** -/
structure Sat (a c : Passage) (T : Set Lens) (B : Lens → Curve) (f : ℝ → ℂ) (Z : Set ℝ) (u w : Lens → ℝ) (Y : Curve) : Prop where
  str : Str a c
  inc : ∀ l ∈ T, l.incident a c
  one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l'
  ch : ∀ l ∈ T, Chd (B l)
  wal : Wal a c T f Z u w
  tr : ∀ y ∈ Icc (0:ℝ) 1, pt (lineArc f y) ∈ Y.trace
  ord : ∀ y ∈ Icc (0:ℝ) 1, ∀ y' ∈ Icc (0:ℝ) 1, y ≤ y' → Y.firstTime {pt (lineArc f y')} ≤ Y.firstTime {pt (lineArc f y)}
  once : ∀ y ∈ Z, Y.visits (pt (lineArc f y)) = 1
  off : ∀ z ∈ Y.trace, z ∉ a.packedLine.trace ∩ c.packedLine.trace → ∃ l ∈ T, z ∈ closure l.room ∧ Y.times z ⊆ l.inInterval Y
  inw : ∀ l ∈ T, l.inward Y = (B l).map (l.chart ∘ exchange)

open Classical in
/-- The common function of all these curves. -/
def can (T : Set Lens) (B : Lens → Curve) (f : ℝ → ℂ) (Z : Set ℝ) (u w : Lens → ℝ) (y : ℝ) : Sph :=
  if y ∈ Z then pt (lineArc f y) else if h : ∃ l ∈ T, y ∈ Ioo (u l) (w l) then
    h.choose.chart (exchange ((B h.choose).run ((w h.choose - y) / (w h.choose - u h.choose)))) else pole

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ} {l l' : Lens} {Y : Curve}

/-- Two lenses with a common parameter are equal. -/
theorem Wal.eq_of_mem (W : Wal a c T f Z u w) (hl : l ∈ T) (hl' : l' ∈ T) {y : ℝ} (h : y ∈ Ioo (u l) (w l)) (h' : y ∈ Ioo (u l') (w l')) : l = l' := by
  have h1 : ∀ {l l' : Lens}, l ∈ T → l' ∈ T → y ∈ Ioo (u l) (w l) → y ∈ Ioo (u l') (w l') → u l ≤ u l' ∧ w l' ≤ w l := fun {l l'} hl hl' h h' =>
    ⟨not_lt.1 fun g => W.free l' hl' (u l) ⟨g, h.1.trans h'.2⟩ (W.uZ l hl), not_lt.1 fun g => W.free l' hl' (w l) ⟨h'.1.trans h.2, g⟩ (W.wZ l hl)⟩
  obtain ⟨g1, g2⟩ := h1 hl hl' h h'
  obtain ⟨g3, g4⟩ := h1 hl' hl h' h
  exact W.uni l hl l' hl' (le_antisymm g1 g3) (le_antisymm g4 g2)

/-- The lenses are ordered along the wall. -/
theorem Wal.sep (W : Wal a c T f Z u w) (hl : l ∈ T) (hl' : l' ∈ T) (hn : l ≠ l') : w l ≤ u l' ∨ w l' ≤ u l := by
  by_contra h
  push Not at h
  obtain ⟨y, h1, h2⟩ := exists_between (show max (u l) (u l') < min (w l) (w l') from
    max_lt (lt_min (W.uw l hl) h.2) (lt_min h.1 (W.uw l' hl')))
  exact hn (W.eq_of_mem hl hl' ⟨(le_max_left _ _).trans_lt h1, h2.trans_le (min_le_left _ _)⟩
    ⟨(le_max_right _ _).trans_lt h1, h2.trans_le (min_le_right _ _)⟩)

theorem can_wall {y : ℝ} (hy : y ∈ Z) : can T B f Z u w y = pt (lineArc f y) := by unfold can; rw [ite_eq_left hy]

theorem can_lens (W : Wal a c T f Z u w) (hl : l ∈ T) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    can T B f Z u w (w l - v * (w l - u l)) = l.chart (exchange ((B l).run v)) := by
  have hd : 0 < w l - u l := sub_pos.2 (W.uw l hl)
  have hm : w l - v * (w l - u l) ∈ Ioo (u l) (w l) := by constructor <;> nlinarith [hv.1, hv.2]
  have hex : ∃ l' ∈ T, w l - v * (w l - u l) ∈ Ioo (u l') (w l') := ⟨l, hl, hm⟩
  unfold can
  rw [ite_eq_right (W.free l hl _ hm), dite_eq_left hex, W.eq_of_mem hex.choose_spec.1 hl hex.choose_spec.2 hm]
  congr 3
  rw [sub_sub_cancel, mul_div_cancel_right₀ _ hd.ne']

namespace Sat

variable (H : Sat a c T B f Z u w Y)
include H

theorem mem_cl (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : exchange ((B l).run v) ∈ closure half :=
  exch_closure ((H.ch l hl).sub ⟨v, hv, rfl⟩)

/-- The time of a contact. -/
theorem time {y : ℝ} (hy : y ∈ Z) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (e : Y.run t = pt (lineArc f y)) : Y.firstTime {pt (lineArc f y)} = t := by
  obtain ⟨t₀, h0⟩ := encard_eq_one.1 (H.once y hy)
  have h1 : {t ∈ unitInterval | Y.run t ∈ ({pt (lineArc f y)} : Set Sph)} = {t₀} := h0
  have h2 : t = t₀ := by
    have : t ∈ Y.times (pt (lineArc f y)) := ⟨ht, e⟩
    rw [h0] at this; exact this
  unfold Curve.firstTime
  rw [h1, ← h2, csInf_pair]
  exact inf_eq_right.2 ht.2

theorem time_spec {y : ℝ} (hy : y ∈ Z) : Y.firstTime {pt (lineArc f y)} ∈ Icc (0:ℝ) 1 ∧ Y.run (Y.firstTime {pt (lineArc f y)}) = pt (lineArc f y) := by
  obtain ⟨t, ht, e⟩ := H.tr y (H.wal.Zs hy)
  rw [H.time hy ht e]; exact ⟨ht, e⟩

/-- The order of the contacts. -/
theorem time_lt {y y' : ℝ} (hy : y ∈ Z) (hy' : y' ∈ Z) (h : y < y') : Y.firstTime {pt (lineArc f y')} < Y.firstTime {pt (lineArc f y)} := by
  refine lt_of_le_of_ne (H.ord y (H.wal.Zs hy) y' (H.wal.Zs hy') h.le) fun e => h.ne ?_
  have h1 := (H.time_spec hy').2
  rw [e, (H.time_spec hy).2] at h1
  exact lineArc_injOn H.wal.line (H.wal.Zs hy) (H.wal.Zs hy') (OnePoint.coe_injective h1)

theorem interval (hl : l ∈ T) : l.inInterval Y = Icc (Y.firstTime {pt (lineArc f (w l))}) (Y.firstTime {pt (lineArc f (u l))}) := by
  unfold Lens.inInterval; rw [H.wal.ex l hl, H.wal.en l hl]

/-- **The clock of a lens.** -/
theorem clock (hl : l ∈ T) : ∃ θ : ℝ → ℝ, MonotoneOn θ (l.inInterval Y) ∧ MapsTo θ (l.inInterval Y) (Icc 0 1) ∧
    SurjOn θ (l.inInterval Y) (Icc 0 1) ∧ ∀ t ∈ l.inInterval Y, Y.run t = l.chart (exchange ((B l).run (θ t))) := by
  set A := Y.firstTime {l.exit} with hA
  set D := Y.firstTime {l.entry} with hD
  have hAD : A < D := by
    rw [hA, hD, H.wal.ex l hl, H.wal.en l hl]
    exact H.time_lt (H.wal.uZ l hl) (H.wal.wZ l hl) (H.wal.uw l hl)
  have hd : 0 < D - A := sub_pos.2 hAD
  have hF : ContinuousOn (fun s => Y.run (A + (D - A) * s)) (Icc 0 1) := ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hF
  have hsub : (B l).trace ⊆ exchange ⁻¹' closure half := fun x hx => exch_closure ((H.ch l hl).sub hx)
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (c := B l) (Φ := l.chart ∘ exchange)
    ((H.inc l hl).1.2.2.1.comp N17_2Rev.continuous_exchange.continuousOn hsub)
    (fun x hx y hy e => by
      have := (H.inc l hl).1.2.2.2.1.injOn (hsub hx) (hsub hy) e
      rw [← N3_2.exchange_exchange x, this, N3_2.exchange_exchange])
  rw [← H.inw l hl] at hσ
  have hinw : l.inward Y = Curve.ofFun fun s => Y.run (A + (D - A) * s) := rfl
  have hσs : ∀ r ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1, σ v = r := fun r hr =>
    intermediate_value_Icc zero_le_one hσ.cont.continuousOn (by rwa [hσ.zero, hσ.one])
  have hs : ∀ t ∈ Icc A D, (t - A) / (D - A) ∈ Icc (0:ℝ) 1 := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  have hex : ∀ t : ℝ, ∃ v : ℝ, t ∈ Icc A D → v ∈ Icc (0:ℝ) 1 ∧ σ v = ψ ((t - A) / (D - A)) := fun t => by
    by_cases ht : t ∈ Icc A D
    · obtain ⟨v, hv, e⟩ := hσs _ (hψ.maps (hs t ht))
      exact ⟨v, fun _ => ⟨hv, e⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose θ hθ using hex
  refine ⟨θ, fun t ht t' ht' h => ?_, fun t ht => (hθ t ht).1, fun v hv => ?_, fun t ht => ?_⟩
  · refine (hσ.mono.le_iff_le (hθ t ht).1 (hθ t' ht').1).1 ?_
    rw [(hθ t ht).2, (hθ t' ht').2]
    exact hψ.mono (hs t ht) (hs t' ht') (div_le_div_of_nonneg_right (by linarith) hd.le)
  · obtain ⟨s, hsI, e⟩ := hψ.surj (hσ.mem hv)
    have ht : A + (D - A) * s ∈ Icc A D := ⟨by nlinarith [hsI.1], by nlinarith [hsI.2]⟩
    refine ⟨_, ht, hσ.mono.injOn (hθ _ ht).1 hv ?_⟩
    rw [(hθ _ ht).2, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne', e]
  · obtain ⟨h1, h2⟩ := hθ t ht
    have h3 := hσ.run _ h1
    rw [h2, hinw, hψ.run _ (hs t ht), mul_div_cancel₀ _ hd.ne', add_sub_cancel] at h3
    exact h3

/-- A point of a lens at an inner time of the chord is no contact. -/
theorem no_con (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    l.chart (exchange ((B l).run v)) ∉ a.packedLine.trace ∩ c.packedLine.trace ↔ v ∈ Ioo (0:ℝ) 1 := by
  have hi := (H.inc l hl).1.2.2.2.1.injOn
  have hC := H.ch l hl
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩
    · rintro rfl
      refine h ?_
      rw [hC.st, N33_1Fin.exchange_zero, show l.chart pole = l.exit from rfl, H.wal.ex l hl]
      exact (H.wal.kon _ (H.wal.Zs (H.wal.wZ l hl))).2 (H.wal.wZ l hl)
    · rintro rfl
      refine h ?_
      rw [hC.fn, N33_1Fin.exchange_pole, show l.chart (pt 0) = l.entry from rfl, H.wal.en l hl]
      exact (H.wal.kon _ (H.wal.Zs (H.wal.uZ l hl))).2 (H.wal.uZ l hl)
  · intro hv' h
    have h0 : l.chart (exchange ((B l).run v)) ∈ closure l.room := (H.inc l hl).1.2.2.2.1.mapsTo (H.mem_cl hl hv)
    have hcon : ∃ y ∈ Z, l.chart (exchange ((B l).run v)) = pt (lineArc f y) := by
      obtain ⟨w', hw'⟩ : ∃ y ∈ Icc (0:ℝ) 1, l.chart (exchange ((B l).run v)) = pt (lineArc a.pos y) := packed_point H.str.la h.1
      by_cases hin : ∃ y ∈ Icc (0:ℝ) 1, lineArc a.pos w' = lineArc f y
      · obtain ⟨y, hy, e⟩ := hin
        have e' := hw'.2.trans (congrArg pt e)
        exact ⟨y, (H.wal.kon y hy).1 (e' ▸ h), e'⟩
      · exfalso
        rcases Icc_cases hw'.1 with rfl | rfl | hm
        · exact hin ⟨0, i0, by rw [lineArc_zero, lineArc_zero]⟩
        · exact hin ⟨1, i1, by rw [lineArc_one, lineArc_one]⟩
        · obtain ⟨t', ht', e'⟩ := packed_point H.str.lc h.2
          have e2 : lineArc a.pos w' = lineArc c.pos t' := OnePoint.coe_injective (hw'.2.symm.trans e')
          have ht'' : t' ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam ht' (e2 ▸ lineArc_mem hm)
          rw [lineArc_mid hm, lineArc_mid ht''] at e2
          obtain ⟨y, hy, e3⟩ := H.wal.hit (a.pos (lt w')) ⟨⟨_, rfl⟩, _, (pk_injective e2).symm⟩
          exact hin ⟨y, H.wal.Zs hy, by rw [lineArc_mid hm, e3]⟩
    obtain ⟨y, hy, e⟩ := hcon
    rw [e] at h0
    rcases H.wal.ends l hl y hy h0 with rfl | rfl
    · rw [← H.wal.en l hl] at e
      have := hi (H.mem_cl hl hv) (real_mem 0) (e.trans (by simp [Lens.entry, realPt]))
      refine hC.fn' v ⟨hv'.1.le, hv'.2⟩ ?_
      rw [← N3_2.exchange_exchange ((B l).run v), this]
      simpa [realPt] using N33_1Fin.exchange_zero
    · rw [← H.wal.ex l hl] at e
      have := hi (H.mem_cl hl hv) pole_mem e
      refine hC.st' v ⟨hv'.1, hv'.2.le⟩ ?_
      rw [← N3_2.exchange_exchange ((B l).run v), this, N33_1Fin.exchange_pole]

/-- **The position on the wall.** -/
theorem exists_place : ∃ q : ℝ → ℝ, AntitoneOn q (Icc 0 1) ∧ MapsTo q (Icc 0 1) (Icc 0 1) ∧ SurjOn q (Icc 0 1) (Icc 0 1) ∧
    ∀ t ∈ Icc (0:ℝ) 1, Y.run t = can T B f Z u w (q t) := by
  have W := H.wal
  have hθ : ∀ l : Lens, ∃ θ : ℝ → ℝ, l ∈ T → MonotoneOn θ (l.inInterval Y) ∧ MapsTo θ (l.inInterval Y) (Icc 0 1) ∧
    SurjOn θ (l.inInterval Y) (Icc 0 1) ∧ ∀ t ∈ l.inInterval Y, Y.run t = l.chart (exchange ((B l).run (θ t))) := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨θ, h⟩ := H.clock hl; exact ⟨θ, fun _ => h⟩
    · exact ⟨id, fun h => absurd h hl⟩
  choose θ hθ using hθ
  -- the two kinds of times
  let R : ℝ → ℝ → Prop := fun t y => (y ∈ Z ∧ Y.run t = pt (lineArc f y)) ∨
    ∃ l ∈ T, t ∈ l.inInterval Y ∧ θ l t ∈ Ioo (0:ℝ) 1 ∧ y = w l - θ l t * (w l - u l)
  have hex : ∀ t ∈ Icc (0:ℝ) 1, ∃ y, R t y := by
    intro t ht
    by_cases hc : Y.run t ∈ a.packedLine.trace ∩ c.packedLine.trace
    · obtain ⟨x, hx, e⟩ := packed_point H.str.la hc.1
      rcases Icc_cases hx with rfl | rfl | hm
      · exact ⟨0, .inl ⟨W.zero, by rw [e, lineArc_zero, lineArc_zero]⟩⟩
      · exact ⟨1, .inl ⟨W.one, by rw [e, lineArc_one, lineArc_one]⟩⟩
      · obtain ⟨t', ht', e'⟩ := packed_point H.str.lc hc.2
        have e2 : lineArc a.pos x = lineArc c.pos t' := OnePoint.coe_injective (e.symm.trans e')
        have ht'' : t' ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam ht' (e2 ▸ lineArc_mem hm)
        rw [lineArc_mid hm, lineArc_mid ht''] at e2
        obtain ⟨y, hy, e3⟩ := W.hit (a.pos (lt x)) ⟨⟨_, rfl⟩, _, (pk_injective e2).symm⟩
        exact ⟨y, .inl ⟨hy, by rw [e, lineArc_mid hm, e3]⟩⟩
    · obtain ⟨l, hl, -, h2⟩ := H.off _ ⟨t, ht, rfl⟩ hc
      have h3 := h2 ⟨ht, rfl⟩
      obtain ⟨-, g2, -, g4⟩ := hθ l hl
      rw [g4 t h3] at hc
      exact ⟨_, .inr ⟨l, hl, h3, (H.no_con hl (g2 h3)).1 hc, rfl⟩⟩
  have hT1 : ∀ {l : Lens}, l ∈ T → l.inInterval Y ⊆ Icc 0 1 := fun {l} hl => by
    rw [H.interval hl]
    exact Icc_subset_Icc (H.time_spec (W.wZ l hl)).1.1 (H.time_spec (W.uZ l hl)).1.2
  have hin : ∀ {l : Lens} {v : ℝ}, l ∈ T → v ∈ Ioo (0:ℝ) 1 → w l - v * (w l - u l) ∈ Ioo (u l) (w l) := fun {l v} hl hv => by
    have hd : 0 < w l - u l := sub_pos.2 (W.uw l hl)
    constructor <;> nlinarith [hv.1, hv.2]
  -- the order
  have anti : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1, ∀ y y', R t y → R t' y' → t ≤ t' → y' ≤ y := by
    rintro t ht t' ht' y y' (⟨hy, e⟩ | ⟨l, hl, hl1, hl2, rfl⟩) (⟨hy', e'⟩ | ⟨l', hl', hl1', hl2', rfl⟩) h
    · refine not_lt.1 fun hlt => ?_
      have := H.time_lt hy hy' hlt
      rw [H.time hy ht e, H.time hy' ht' e'] at this
      exact this.not_ge h
    · obtain ⟨m1, m2⟩ := hin hl' hl2'
      rw [H.interval hl'] at hl1'
      refine m2.le.trans (not_lt.1 fun hlt => ?_)
      have hyu : y ≤ u l' := not_lt.1 fun g => W.free l' hl' y ⟨g, hlt⟩ hy
      have h3 : Y.firstTime {pt (lineArc f (u l'))} ≤ t := by
        rw [← H.time hy ht e]; exact H.ord y (W.Zs hy) _ (W.Zs (W.uZ l' hl')) hyu
      have h4 : t' = Y.firstTime {pt (lineArc f (u l'))} := le_antisymm hl1'.2 (h3.trans h)
      have h5 := (H.time_spec (W.uZ l' hl')).2
      rw [← h4] at h5
      have h6 : t' ∈ l'.inInterval Y := by rw [H.interval hl']; exact hl1'
      have h7 := (H.no_con hl' (Ioo_subset_Icc_self hl2')).2 hl2'
      rw [← (hθ l' hl').2.2.2 t' h6, h5] at h7
      exact h7 ((W.kon _ (W.Zs (W.uZ l' hl'))).2 (W.uZ l' hl'))
    · obtain ⟨m1, m2⟩ := hin hl hl2
      rw [H.interval hl] at hl1
      refine le_trans (not_lt.1 fun hlt => ?_) m1.le
      have hyu : w l ≤ y' := not_lt.1 fun g => W.free l hl y' ⟨hlt, g⟩ hy'
      have h3 : t' ≤ Y.firstTime {pt (lineArc f (w l))} := by
        rw [← H.time hy' ht' e']; exact H.ord _ (W.Zs (W.wZ l hl)) y' (W.Zs hy') hyu
      have h4 : t = Y.firstTime {pt (lineArc f (w l))} := le_antisymm (h.trans h3) hl1.1
      have h5 := (H.time_spec (W.wZ l hl)).2
      rw [← h4] at h5
      have h6 : t ∈ l.inInterval Y := by rw [H.interval hl]; exact hl1
      have h7 := (H.no_con hl (Ioo_subset_Icc_self hl2)).2 hl2
      rw [← (hθ l hl).2.2.2 t h6, h5] at h7
      exact h7 ((W.kon _ (W.Zs (W.wZ l hl))).2 (W.wZ l hl))
    · by_cases hll : l = l'
      · subst hll
        have h1 := (hθ l hl).1 hl1 hl1' h
        have hd : 0 < w l - u l := sub_pos.2 (W.uw l hl)
        nlinarith
      · obtain ⟨m1, m2⟩ := hin hl hl2
        obtain ⟨m1', m2'⟩ := hin hl' hl2'
        rcases W.sep hl hl' hll with g | g
        · exfalso
          have h0 := H.ord _ (W.Zs (W.wZ l hl)) _ (W.Zs (W.uZ l' hl')) g
          have h1' := hl1'
          rw [H.interval hl] at hl1
          rw [H.interval hl'] at hl1'
          have h4 : t' = Y.firstTime {pt (lineArc f (u l'))} := le_antisymm hl1'.2 (h0.trans (hl1.1.trans h))
          have h5 := (H.time_spec (W.uZ l' hl')).2
          rw [← h4] at h5
          have h7 := (H.no_con hl' (Ioo_subset_Icc_self hl2')).2 hl2'
          rw [← (hθ l' hl').2.2.2 t' h1', h5] at h7
          exact h7 ((W.kon _ (W.Zs (W.uZ l' hl'))).2 (W.uZ l' hl'))
        · exact m2'.le.trans (g.trans m1.le)
  have hq : ∀ t : ℝ, ∃ y, t ∈ Icc (0:ℝ) 1 → R t y := fun t => by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨y, h⟩ := hex t ht; exact ⟨y, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose q hq using hq
  have huniq : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, R t y → q t = y := fun t ht y h =>
    le_antisymm (anti t ht t ht y _ h (hq t ht) le_rfl) (anti t ht t ht _ y (hq t ht) h le_rfl)
  refine ⟨q, fun t ht t' ht' h => anti t ht t' ht' _ _ (hq t ht) (hq t' ht') h, fun t ht => ?_, fun y hy => ?_, fun t ht => ?_⟩
  · rcases hq t ht with ⟨h, -⟩ | ⟨l, hl, -, h2, h3⟩
    · exact W.Zs h
    · rw [h3]
      obtain ⟨m1, m2⟩ := hin hl h2
      exact ⟨(W.Zs (W.uZ l hl)).1.trans m1.le, m2.le.trans (W.Zs (W.wZ l hl)).2⟩
  · by_cases hyZ : y ∈ Z
    · obtain ⟨t, ht, e⟩ := H.tr y hy
      exact ⟨t, ht, huniq t ht y (.inl ⟨hyZ, e⟩)⟩
    · obtain ⟨l, hl, h⟩ := W.gap y hy hyZ
      have hd : 0 < w l - u l := sub_pos.2 (W.uw l hl)
      have hv : (w l - y) / (w l - u l) ∈ Ioo (0:ℝ) 1 := ⟨div_pos (by linarith [h.2]) hd, (div_lt_one hd).2 (by linarith [h.1])⟩
      obtain ⟨t, ht, e⟩ := (hθ l hl).2.2.1 (Ioo_subset_Icc_self hv)
      refine ⟨t, hT1 hl ht, huniq t (hT1 hl ht) y (.inr ⟨l, hl, ht, e ▸ hv, ?_⟩)⟩
      rw [e, div_mul_cancel₀ _ hd.ne', sub_sub_cancel]
  · rcases hq t ht with ⟨h, e⟩ | ⟨l, hl, h1, h2, h3⟩
    · rw [can_wall h, e]
    · rw [h3, can_lens W hl h2, (hθ l hl).2.2.2 t h1]

end Sat

/-- **At most one curve runs through the lenses along the given chords.** -/
theorem Sat.uniq {X : Curve} (H : Sat a c T B f Z u w X) (H' : Sat a c T B f Z u w Y) : X = Y := by
  obtain ⟨q, h1, h2, h3, h4⟩ := H.exists_place
  obtain ⟨q', h1', h2', h3', h4'⟩ := H'.exists_place
  have hr : ∀ {q : ℝ → ℝ}, AntitoneOn q (Icc 0 1) → MapsTo q (Icc 0 1) (Icc 0 1) → SurjOn q (Icc 0 1) (Icc 0 1) →
      N62_7Fin.Clk fun t => 1 - q t := fun {q} h1 h2 h3 => ⟨fun x hx y hy h => sub_le_sub_left (h1 hx hy h) 1,
    fun x hx => ⟨by linarith [(h2 hx).2], by linarith [(h2 hx).1]⟩, fun y hy => by
      obtain ⟨x, hx, e⟩ := h3 (show 1 - y ∈ Icc (0:ℝ) 1 from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      exact ⟨x, hx, by show 1 - q x = y; rw [e, sub_sub_cancel]⟩⟩
  have K := hr h1 h2 h3
  have K' := hr h1' h2' h3'
  have hc : ContinuousOn (fun y => can T B f Z u w (1 - y)) (Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun S hS => ?_
    have hcl : IsClosed (Icc (0:ℝ) 1 ∩ X.run ⁻¹' S) := isClosed_Icc.inter (hS.preimage (N17_2Window.continuous_run X))
    refine ⟨(fun t => 1 - q t) '' (Icc (0:ℝ) 1 ∩ X.run ⁻¹' S),
      ((isCompact_Icc.of_isClosed_subset hcl inter_subset_left).image_of_continuousOn (K.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyI⟩
      obtain ⟨t, ht, e⟩ := K.surj hyI
      have e : 1 - q t = y := e
      refine ⟨⟨t, ⟨ht, ?_⟩, e⟩, hyI⟩
      show X.run t ∈ S
      rw [h4 t ht, show q t = 1 - y by linarith]; exact hy
    · rintro ⟨⟨t, ⟨ht, hS⟩, rfl⟩, hyI⟩
      refine ⟨?_, hyI⟩
      show can T B f Z u w (1 - (1 - q t)) ∈ S
      rw [sub_sub_cancel, ← h4 t ht]; exact hS
  have e1 := N62_7Fin.ofFun_reparam (f := X.run) hc K fun t ht => by
    show can T B f Z u w (1 - (1 - q t)) = _; rw [sub_sub_cancel, h4 t ht]
  have e2 := N62_7Fin.ofFun_reparam (f := Y.run) hc K' fun t ht => by
    show can T B f Z u w (1 - (1 - q' t)) = _; rw [sub_sub_cancel, h4' t ht]
  rw [← N62_7Fin.ofFun_run X, e1, ← e2, N62_7Fin.ofFun_run Y]

end IGBlueprint.Lib.N48_4Fin
