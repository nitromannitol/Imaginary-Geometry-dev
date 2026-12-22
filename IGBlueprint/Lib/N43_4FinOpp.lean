import IGBlueprint.Lib.N43_4FinMet

/-!
# Node 43.4: common points on the shore, and the two colours (deterministic)

`Scene`: the rays `R` of colour `s`, the rays `R'` of the other colour and the relays `L` of colour `s`.
`merge_shore`: arms of one colour with a common point on their wrong shore have joined before.
`no_landing`: an arm of the other colour does not end on the arm. `no_meeting`: they have no common interior point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint

/-- The relay from `q` is used. -/
def Good (w : Word) (s : Side) (q : ℚ) : Prop := (q : ℝ) ∈ s.opp.ray ∧ (q : ℝ) ∉ w.breaks

structure Scene (w : Word) (s : Side) (d : ℕ → ℂ) (R R' : ℕ → Curve) (L : ℚ → Curve) : Prop where
  fam : Fam d R
  fam' : Fam d R'
  relS : ∀ q, Good w s q → (L q).Simple
  relO : ∀ q, Good w s q → (L q).run 0 ∉ half ∧ (L q).run 1 ∉ half
  relH : ∀ q, Good w s q → Helped (L q) d R
  ends : ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (R i).run 1 = realPt x → (R j).run 1 = realPt x →
    ((R i).trace ∩ (R j).trace ∩ half).Nonempty
  ends' : ∀ i j, d i ≠ d j → ∀ x ∈ s.opp.ray, (R i).run 1 = realPt x → (R' j).run 1 = realPt x →
    ((R i).trace ∩ (R' j).trace ∩ half).Nonempty
  chord : ∀ q, Good w s q → ∀ i, ∀ x ∈ s.opp.ray, (R i).run 1 = realPt x → realPt x ∈ (L q).trace →
    ((R i).trace ∩ (L q).trace ∩ half).Nonempty
  chord' : ∀ q, Good w s q → ∀ i, ∀ x ∈ s.opp.ray, (R' i).run 1 = realPt x → realPt x ∈ (L q).trace →
    ((R' i).trace ∩ (L q).trace ∩ half).Nonempty
  opp : ∀ i j, d i ≠ d j → ∀ m ∈ half, m ∈ (R i).trace → m ∉ (R' j).trace

variable {s : Side} {a b c : Curve} {d : ℕ → ℂ} {R R' : ℕ → Curve} {L : ℚ → Curve} {w : Word}

theorem Scene.relS' (S : Scene w s d R R' L) (q : ℚ) (h1 : (q : ℝ) ∈ s.opp.ray) (h2 : (q : ℝ) ∉ w.breaks) : (L q).Simple :=
  S.relS q ⟨h1, h2⟩

/-- The end of an excursion is seen in the other clock. -/
theorem lands_of {l : Curve} {t₂ v t vx : ℝ} (h : Same b t₂ 1 l v 1) (hb : b.Simple) (hl : l.Simple) (h2 : 0 ≤ t₂)
    (ht : t ∈ Ioc t₂ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) (e : l.run vx = b.run t) (hvx : vx ∈ Icc (0 : ℝ) 1) (hL : Lands l vx) :
    Lands b t := by
  obtain ⟨φ, -, hm, h0, -, hB, hd⟩ := h.clock hb hl h2 (ht.1.le.trans ht.2) le_rfl hv hv1 le_rfl
  have htI : t ∈ Icc t₂ 1 := ⟨ht.1.le, ht.2⟩
  have h3 := hB.mapsTo htI
  have e1 : φ t = vx := hl (show φ t ∈ unitInterval from ⟨hv.trans h3.1, h3.2⟩) hvx ((hd t htI).trans e.symm)
  have h4 : v < vx := by rw [← h0, ← e1]; exact hm ⟨le_rfl, ht.1.le.trans ht.2⟩ htI ht.1
  obtain ⟨r, hr, h5⟩ := hL
  obtain ⟨t₃, ht₃, e3⟩ := hB.surjOn (show max r v ∈ Icc v 1 from ⟨le_max_right _ _, max_le (hr.2.le.trans hvx.2) hv1⟩)
  refine ⟨t₃, ⟨h2.trans ht₃.1, (hm.lt_iff_lt ht₃ htI).1 (by rw [e3, e1]; exact max_lt hr.2 h4)⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have huI : u ∈ Icc t₂ 1 := ⟨ht₃.1.trans hu.1.le, hu.2.le.trans ht.2⟩
  rw [← hd u huI]
  exact h5 ⟨φ u, ⟨(le_max_left r v).trans_lt (e3 ▸ hm ht₃ huI hu.1), e1 ▸ hm huI htI hu.2⟩, rfl⟩

/-- A common later point is later for both curves. -/
theorem time_lt {τ t' t t₂ : ℝ} (h : Joins a τ b t₂) (ha : a.Simple) (hb : b.Simple) (hτ : τ ∈ Icc (0 : ℝ) 1) (ht₂ : 0 ≤ t₂ ∧ t₂ < t')
    (ht' : t' ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (e : a.run t = b.run t') : τ < t := by
  obtain ⟨r, hr, h1, h2, -⟩ := (Same.symm h).sub hb ha ht₂.1 (ht₂.2.le.trans ht') le_rfl hτ.1 hτ.2 le_rfl (t := t') ⟨ht₂.2.le, ht'⟩
  have : r = t := ha (show r ∈ unitInterval from ⟨hτ.1.trans hr.1, hr.2⟩) ht (h1.1.symm.trans e.symm)
  exact this ▸ h2 ht₂.2

/-- The end of an arm is the end of an excursion. -/
theorem lands_end (hc : Arm s c) : Lands c 1 := by
  obtain ⟨x, hx, hxc⟩ := hc.finish
  have h1 : ∀ᶠ y in 𝓝 (realPt x), y ∉ s.opp.physicalRay := by
    have hO : IsOpen (pt '' {z : ℂ | 0 < s.sign * z.re}) := OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const (by fun_prop))
    filter_upwards [hO.mem_nhds ⟨(x : ℂ), by show 0 < s.sign * (x : ℂ).re; rw [Complex.ofReal_re]; exact hx, rfl⟩] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rintro ⟨r, hr, e⟩
    have e' : (r : ℂ) = z := OnePoint.coe_injective e
    have h2 : 0 < s.sign * z.re := hz
    rw [← e', Complex.ofReal_re] at h2
    exact shore_disj (s := s) ⟨r, h2, rfl⟩ ⟨r, hr, rfl⟩
  have h2 : ∀ᶠ t in 𝓝 (1 : ℝ), c.run t ∉ s.opp.physicalRay :=
    (cont c).continuousAt.eventually (show ∀ᶠ y in 𝓝 (c.run 1), _ from (show c.run 1 = realPt x from hxc.symm) ▸ h1)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨max 0 (1 - ε), ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h4 : 0 < t := (le_max_left _ _).trans_lt ht.1
  have h5 : 1 - ε < t := (le_max_right _ _).trans_lt ht.1
  exact (hc.inside ⟨t, ⟨h4, ht.2⟩, rfl⟩).resolve_right (h3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]))

/-- At a contact which is not the end of an excursion the arm comes along a relay. -/
theorem from_relay (ha : Armed w s d R L a) {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ s.opp.ray) (h : a.run t = realPt x)
    (hl : ¬ Lands a t) : ∃ δ > 0, ∀ q : ℚ, |(q : ℝ) - x| < δ → (q : ℝ) ∈ behind w s x → ∃ t₁ ∈ Ioo 0 t, ∃ v ∈ Ico (0 : ℝ) 1,
      a.run t₁ ∈ half ∧ Joins a t₁ (L q) v := by
  obtain ⟨δ, hδ, h1⟩ := ha.turn t ht x hx h t ht.1
  refine ⟨δ, hδ, fun q hq hq' => ?_⟩
  obtain ⟨t₁, ht₁, h2⟩ := (h1 q hq).2 hl hq'
  exact ⟨t₁, by rwa [sub_self] at ht₁, h2⟩

/-- A ray of colour `s` does not end at a contact which is not the end of an excursion. -/
theorem no_end (S : Scene w s d R R' L) (hb : Armed w s d R L b) {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ s.opp.ray)
    (h : b.run t = realPt x) (hl : ¬ Lands b t) (i : ℕ) : (R i).run 1 ≠ realPt x := by
  intro hi
  obtain ⟨δ, hδ, h1⟩ := from_relay hb ht hx h hl
  obtain ⟨q, hq, hq1, hq2, hq3⟩ := ahead_near hx hδ w.breaks _ (behind_cases w s x)
  obtain ⟨t₂, ht₂, v, hv, -, h5⟩ := h1 q hq hq1
  have hLs := S.relS q ⟨hq2, hq3⟩
  -- the contact on the relay
  obtain ⟨vx, hvx, h6, h7, -⟩ := Same.sub h5 hb.simple hLs ht₂.1.le (ht₂.2.trans ht.2).le le_rfl hv.1 hv.2.le le_rfl
    (t := t) ⟨ht₂.2.le, ht.2.le⟩
  have hvv : v < vx := h7 ht₂.2
  have hxL : (L q).run vx = realPt x := h6.1.symm.trans h
  have hvxI : vx ∈ Icc (0 : ℝ) 1 := ⟨hv.1.trans hvx.1, hvx.2⟩
  obtain ⟨m, ⟨⟨p, hp, hpm⟩, p', hp', hpm'⟩, hm⟩ := S.chord q ⟨hq2, hq3⟩ i x hx hi ⟨vx, hvxI, hxL⟩
  -- a ray which follows the relay at the common point
  have hLm : (L q).run p' ∈ half := hpm' ▸ hm
  have hp0 : 0 < p' := lt_of_le_of_ne hp'.1 fun e => (S.relO q ⟨hq2, hq3⟩).1 (e ▸ hLm)
  have hp1 : p' < 1 := lt_of_le_of_ne hp'.2 fun e => (S.relO q ⟨hq2, hq3⟩).2 (e ▸ hLm)
  obtain ⟨j, hj, v', hv', e, he, g1, g2, σ, hσ, g3⟩ :=
    help_in (S.relH q ⟨hq2, hq3⟩) hLs S.fam.simple ⟨hp0, hp1⟩ hLm (pt (d i))
  have g4 : Same (R i) p 1 (R j) σ 1 := S.fam.same i j (fun e => hj (by rw [e])) p hp σ ⟨hσ.1, hσ.2.le⟩
    (by rw [hpm, ← g3.1, hpm']) (by rw [hpm]; exact hm)
  have g5 : (R j).run 1 = realPt x := by
    rw [← hi]; exact (g4.finish (S.fam.simple i) (S.fam.simple j) hp.1 hp.2 le_rfl hσ.1 hσ.2.le le_rfl).symm
  have g6 : (L q).run e = realPt x :=
    (g3.finish hLs (S.fam.simple j) hp0.le he.1.le he.2 hσ.1 hσ.2.le le_rfl).trans g5
  have g7 : e = vx := hLs (show e ∈ unitInterval from ⟨hp0.le.trans he.1.le, he.2⟩) hvxI (g6.trans hxL.symm)
  subst g7
  refine hl (lands_of h5 hb.simple hLs ht₂.1.le ⟨ht₂.2, ht.2.le⟩ hv.1 hv.2.le (g6.trans h.symm) hvxI ⟨v', ⟨hv'.1.le, hv'.2.trans he.1⟩, ?_⟩)
  exact (image_mono Ioo_subset_Ico_self).trans g1

/-- **A common point on the wrong shore**: the arms have joined before. -/
theorem merge_shore (S : Scene w s d R R' L) (ha : Armed w s d R L a) (hb : Armed w s d R L b) (hab : a.start ≠ b.start)
    {t t' x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (hx : x ∈ s.opp.ray) (h : a.run t = realPt x)
    (h' : b.run t' = realPt x) : ∃ r ∈ Ico 0 t, ∃ v ∈ Ico 0 t', a.run r ∈ half ∧ Joins a r b v := by
  have hn : a.run t ∉ half := h ▸ real_not_half x
  have hn' : b.run t' ∉ half := h' ▸ real_not_half x
  by_cases hl : Lands a t
  · obtain ⟨i, -, t₁, ht₁, g1, q, hq, g2⟩ := help_land ha.help ha.simple S.fam.simple ht.2.le hn hl pole
    have e1 : (R i).run 1 = realPt x :=
      (g2.finish ha.simple (S.fam.simple i) ht₁.1.le ht₁.2.le ht.2.le hq.1 hq.2.le le_rfl).symm.trans h
    by_cases hl' : Lands b t'
    · obtain ⟨j, hj, t₂, ht₂, g1', q', hq', g2'⟩ := help_land hb.help hb.simple S.fam.simple ht'.2.le hn' hl' (pt (d i))
      have hij : d i ≠ d j := fun e => hj (by rw [e])
      have e2 : (R j).run 1 = realPt x :=
        (g2'.finish hb.simple (S.fam.simple j) ht₂.1.le ht₂.2.le ht'.2.le hq'.1 hq'.2.le le_rfl).symm.trans h'
      obtain ⟨m, ⟨⟨p, hp, hpm⟩, p', hp', hpm'⟩, hm⟩ := S.ends i j hij x hx e1 e2
      have hp1 : p < 1 := lt_of_le_of_ne hp.2 fun e => real_not_half x (by rw [← e1, ← e, hpm]; exact hm)
      have hp1' : p' < 1 := lt_of_le_of_ne hp'.2 fun e => real_not_half x (by rw [← e2, ← e, hpm']; exact hm)
      have g3 := S.fam.same i j hij p hp p' hp' (hpm.trans hpm'.symm) (hpm ▸ hm)
      obtain ⟨σ, hσ, σ', hσ', g4⟩ := meet_late (S.fam.simple i) (S.fam.simple j) ⟨hp.1, hp1⟩ ⟨hp'.1, hp1'⟩ hq hq' g3
      obtain ⟨r, hr, g5, -, g6⟩ := g2.symm.sub (S.fam.simple i) ha.simple hq.1 hq.2.le le_rfl ht₁.1.le ht₁.2.le ht.2.le
        ⟨hσ.1, hσ.2.le⟩
      obtain ⟨r', hr', g5', -, g6'⟩ := g2'.symm.sub (S.fam.simple j) hb.simple hq'.1 hq'.2.le le_rfl ht₂.1.le ht₂.2.le ht'.2.le
        ⟨hσ'.1, hσ'.2.le⟩
      have hrt := g6 hσ.2
      have hrt' := g6' hσ'.2
      have hh : a.run r ∈ half := g1 ⟨r, ⟨hr.1, hrt⟩, rfl⟩
      exact ⟨r, ⟨ht₁.1.le.trans hr.1, hrt⟩, r', ⟨ht₂.1.le.trans hr'.1, hrt'⟩, hh,
        merge S.fam ha hb S.relS' hab ⟨ht₁.1.le.trans hr.1, hrt.le.trans ht.2.le⟩ ⟨ht₂.1.le.trans hr'.1, hrt'.le.trans ht'.2.le⟩
          (g5.1.symm.trans (g4.trans g5'.1)) hh⟩
    · exact absurd e1 (no_end S hb ht' hx h' hl' i)
  · by_cases hl' : Lands b t'
    · obtain ⟨j, -, t₂, ht₂, g1', q', hq', g2'⟩ := help_land hb.help hb.simple S.fam.simple ht'.2.le hn' hl' pole
      have e2 : (R j).run 1 = realPt x :=
        (g2'.finish hb.simple (S.fam.simple j) ht₂.1.le ht₂.2.le ht'.2.le hq'.1 hq'.2.le le_rfl).symm.trans h'
      exact absurd e2 (no_end S ha ht hx h hl j)
    · obtain ⟨δ, hδ, h1⟩ := from_relay ha ht hx h hl
      obtain ⟨δ', hδ', h1'⟩ := from_relay hb ht' hx h' hl'
      obtain ⟨q, hq, hq1, hq2, hq3⟩ := ahead_near hx (lt_min hδ hδ') w.breaks _ (behind_cases w s x)
      obtain ⟨t₁, ht₁, v, hv, h3, h4⟩ := h1 q (hq.trans_le (min_le_left _ _)) hq1
      obtain ⟨t₂, ht₂, v', hv', h3', h4'⟩ := h1' q (hq.trans_le (min_le_right _ _)) hq1
      have hLs := S.relS q ⟨hq2, hq3⟩
      have i1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.le, (ht₁.2.trans ht.2).le⟩
      have i2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.le, (ht₂.2.trans ht'.2).le⟩
      rcases le_total v v' with hvv | hvv
      · obtain ⟨τ, hτ, h6⟩ := relayed ha.simple hLs i1 ⟨hv.1, hv.2.le⟩ ⟨hv'.1, hv'.2.le⟩ h4 h4' hvv
        exact ⟨τ, ⟨i1.1.trans hτ.1, time_lt h6 ha.simple hb.simple ⟨i1.1.trans hτ.1, hτ.2⟩ ⟨i2.1, ht₂.2⟩ ht'.2.le
          ⟨ht.1.le, ht.2.le⟩ (h.trans h'.symm)⟩, t₂, ⟨i2.1, ht₂.2⟩, h6.1 ▸ h3', h6⟩
      · obtain ⟨τ, hτ, h6⟩ := relayed hb.simple hLs i2 ⟨hv'.1, hv'.2.le⟩ ⟨hv.1, hv.2.le⟩ h4' h4 hvv
        exact ⟨t₁, ⟨i1.1, ht₁.2⟩, τ, ⟨i2.1.trans hτ.1, time_lt h6 hb.simple ha.simple ⟨i2.1.trans hτ.1, hτ.2⟩ ⟨i1.1, ht₁.2⟩ ht.2.le
          ⟨ht'.1.le, ht'.2.le⟩ (h'.trans h.symm)⟩, h3, Same.symm h6⟩

/-- **An arm of the other colour does not end on the arm.** -/
theorem no_landing (S : Scene w s d R R' L) (ha : Armed w s d R L a) (hc : Arm s.opp c) (hcH : Helped c d R') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : a.run t = c.run 1) : False := by
  obtain ⟨x, hx, hxc⟩ := hc.finish
  change realPt x = c.run 1 at hxc
  have h1 : t < 1 := ha.lt_one ht fun h2 => shore_disj h2 (by rw [h]; exact hc.finish)
  have hxa : a.run t = realPt x := h.trans hxc.symm
  have h0 : 0 < t := ha.pos ht (hxa ▸ real_not_half x)
  -- the last excursion of the other arm
  obtain ⟨j, -, t₂, ht₂, -, q', hq', g2⟩ := help_land hcH hc.simple S.fam'.simple le_rfl (hxc ▸ real_not_half x) (lands_end hc) pole
  have e2 : (R' j).run 1 = realPt x :=
    (g2.finish hc.simple (S.fam'.simple j) ht₂.1.le ht₂.2.le le_rfl hq'.1 hq'.2.le le_rfl).symm.trans hxc.symm
  by_cases hl : Lands a t
  · obtain ⟨i, hi, t₁, ht₁, -, q, hq, g3⟩ := help_land ha.help ha.simple S.fam.simple h1.le (hxa ▸ real_not_half x) hl (pt (d j))
    have e1 : (R i).run 1 = realPt x :=
      (g3.finish ha.simple (S.fam.simple i) ht₁.1.le ht₁.2.le h1.le hq.1 hq.2.le le_rfl).symm.trans hxa
    have hij : d i ≠ d j := fun e => hi (by rw [e])
    obtain ⟨m, ⟨h3, h4⟩, hm⟩ := S.ends' i j hij x hx e1 e2
    exact S.opp i j hij m hm h3 h4
  · obtain ⟨δ, hδ, h3⟩ := from_relay ha ⟨h0, h1⟩ hx hxa hl
    obtain ⟨q, hq, hq1, hq2, hq3⟩ := ahead_near hx hδ w.breaks _ (behind_cases w s x)
    obtain ⟨t₁, ht₁, v, hv, -, h5⟩ := h3 q hq hq1
    have hLs := S.relS q ⟨hq2, hq3⟩
    obtain ⟨vx, hvx, h6, -, -⟩ := Same.sub h5 ha.simple hLs ht₁.1.le (ht₁.2.trans h1).le le_rfl hv.1 hv.2.le le_rfl
      (t := t) ⟨ht₁.2.le, h1.le⟩
    obtain ⟨m, ⟨h7, p', hp', hpm'⟩, hm⟩ := S.chord' q ⟨hq2, hq3⟩ j x hx e2 ⟨vx, ⟨hv.1.trans hvx.1, hvx.2⟩, h6.1.symm.trans hxa⟩
    have hLm : (L q).run p' ∈ half := hpm' ▸ hm
    have hp0 : 0 < p' := lt_of_le_of_ne hp'.1 fun e => (S.relO q ⟨hq2, hq3⟩).1 (e ▸ hLm)
    have hp1 : p' < 1 := lt_of_le_of_ne hp'.2 fun e => (S.relO q ⟨hq2, hq3⟩).2 (e ▸ hLm)
    obtain ⟨i, hi, _, _, _, _, _, _, σ, hσ, g3⟩ := help_in (S.relH q ⟨hq2, hq3⟩) hLs S.fam.simple ⟨hp0, hp1⟩ hLm (pt (d j))
    exact S.opp i j (fun e => hi (by rw [e])) m hm ⟨σ, ⟨hσ.1, hσ.2.le⟩, g3.1.symm.trans hpm'⟩ h7

/-- **Arms of different colours have no common interior point**, except a common seed. -/
theorem no_meeting (S : Scene w s d R R' L) (ha : Arm s a) (haH : Helped a d R) (hc : Arm s.opp c) (hcH : Helped c d R')
    (hp : ∀ i, pt (d i) ≠ a.start → a.start ∉ (R' i).trace) (hp' : ∀ i, pt (d i) ≠ c.start → c.start ∉ (R i).trace) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : a.run t = c.run t') (hh : a.run t ∈ half) : t = 0 ∧ t' = 0 := by
  have hh' : c.run t' ∈ half := h ▸ hh
  have h1 : t < 1 := ha.lt_one ht fun h => shore_not_half h hh
  have h1' : t' < 1 := hc.lt_one ht' fun h => shore_not_half h hh'
  rcases eq_or_lt_of_le ht.1 with e | h0 <;> rcases eq_or_lt_of_le ht'.1 with e' | h0'
  · exact ⟨e.symm, e'.symm⟩
  · obtain ⟨i, hi, _, _, _, _, _, _, q, hq, h2⟩ := help_in hcH hc.simple S.fam'.simple ⟨h0', h1'⟩ hh' a.start
    exact absurd ⟨q, ⟨hq.1, hq.2.le⟩, h2.1.symm.trans (h.symm.trans (by rw [← e]; rfl))⟩ (hp i hi)
  · obtain ⟨i, hi, _, _, _, _, _, _, q, hq, h2⟩ := help_in haH ha.simple S.fam.simple ⟨h0, h1⟩ hh c.start
    exact absurd ⟨q, ⟨hq.1, hq.2.le⟩, h2.1.symm.trans (h.trans (by rw [← e']; rfl))⟩ (hp' i hi)
  · obtain ⟨i, -, _, _, _, _, _, _, q, hq, h2⟩ := help_in haH ha.simple S.fam.simple ⟨h0, h1⟩ hh pole
    obtain ⟨j, hj, _, _, _, _, _, _, q', hq', h2'⟩ := help_in hcH hc.simple S.fam'.simple ⟨h0', h1'⟩ hh' (pt (d i))
    exact absurd ⟨q', ⟨hq'.1, hq'.2.le⟩, h2'.1.symm.trans h.symm⟩
      (S.opp i j (fun e => hj (by rw [e])) _ hh ⟨q, ⟨hq.1, hq.2.le⟩, h2.1.symm⟩)

end IGBlueprint.Lib.N43_4Fin
