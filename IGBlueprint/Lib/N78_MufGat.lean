import IGBlueprint.Lib.N78_SexOpg
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N78_SexOpnTrf

/-!
# Node 78.1, `LawStep`: the entrance of a lens is the last repeat of the held path before some time

`Cont a x y`: the line `a` at the time `x` is on its translate, at the time `y`. `entry_contact`: the entrance of a lens between the line and its translate is a
contact `(x, y)`, or the start of the line, and up to some time `X > max x y` all contacts are before `max x y`.
`double_last`: the point of the last repeat before a rational time is visited exactly two times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N29_1 (Above ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl)
open IGBlueprint.Lib.N78_SexFin (Double)
open IGBlueprint.Lib.N78_SexOpn (Rep lastRep firstRep lastRep_eq exists_flip)
open IGBlueprint.Lib.N77_5RayMeas (rayη)

attribute [-instance] IGBlueprint.curveTopology

/-- A contact of the line with its translate. -/
def Cont (a : Passage) (x y : ℝ) : Prop := a.pos x = deck 1 (a.pos y)

theorem arc_eq_one {a : Passage} (ha : ProperLine a.pos) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : lineArc a.pos x = 1) : x = 1 :=
  N29_5Fin.lineArc_injOn ha hx ⟨zero_le_one, le_rfl⟩ (h.trans N29_5Fin.lineArc_one.symm)

theorem arc_eq_neg {a : Passage} (ha : ProperLine a.pos) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : lineArc a.pos x = -1) : x = 0 :=
  N29_5Fin.lineArc_injOn ha hx ⟨le_rfl, zero_le_one⟩ (h.trans N29_5Fin.lineArc_zero.symm)

/-- No contact inside the walls of a lens. -/
theorem no_contact {a c : Passage} (ha : a.line) (hc : c.line) (hac : Above a.pos c.pos) {l : Lens}
    (hl : l.incident a c) (e : Passage) (he : e = a ∨ e = c) {s t : ℝ} (S : Span l e s t)
    (ho : (e.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room)
    {x : ℝ} (hx : x ∈ Ioo s t) (hja : e.pos (lt x) ∈ range a.pos) (hjc : e.pos (lt x) ∈ range c.pos) : False := by
  have hel : e.line := by rcases he with rfl | rfl <;> assumption
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨S.s0.1.trans_lt hx.1, hx.2.trans_le S.t1.2⟩
  have hcl : pt (lineArc e.pos x) ∈ closure l.room := by
    refine ho ?_
    rw [(N77_5Second.between_span hel S).2]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [N77_5Second.arc_mid hxI] at hcl
  have h1 := N34_4.pinch_is_end l a c ha hc hl hac (e.pos (lt x)) (N77_5Second.mem_closure_packed.1 hcl) hja hjc
  rw [← N77_5Second.arc_mid hxI] at h1
  have hxc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxI
  rcases h1 with h1 | h1
  · rw [S.entry] at h1
    exact hx.1.ne' (N77_5Second.arc_inj hel hxc S.s0 h1)
  · rw [S.exit] at h1
    exact hx.2.ne (N77_5Second.arc_inj hel hxc S.t1 h1)

/-- **The entrance is a contact, and the next contacts are later.** -/
theorem entry_contact {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) {l : Lens} (hl : l.incident a (a.translate 1)) :
    l.entry = pt (-1) ∨ ∃ x y X : ℝ, max x y < X ∧ l.entry = packed (a.pos x) ∧ Cont a x y ∧
      ∀ x' y', Cont a x' y' → max x' y' < X → max x' y' ≤ max x y := by
  obtain ⟨T, hac, -⟩ := N77_5Second.triple_of h
  obtain ⟨s, t, S⟩ := N77_5Second.exists_span hl.1 T.ha hl.2.2.1
  obtain ⟨s', t', S'⟩ := N77_5Second.exists_span hl.1 T.hc hl.2.2.2.1
  have hpa := pl T.ha
  have hpc := pl T.hc
  have hent : lineArc a.pos s = lineArc (a.translate 1).pos s' := OnePoint.coe_injective (S.entry.symm.trans S'.entry)
  rcases N29_5Fin.Icc_cases S.s0 with rfl | rfl | hs
  · left; rw [S.entry, N29_5Fin.lineArc_zero]
  · exact absurd S.lt (not_lt.2 S.t1.2)
  have hs' : s' ∈ Ioo (0 : ℝ) 1 := by
    rcases N29_5Fin.Icc_cases S'.s0 with rfl | rfl | hs'
    · rw [N29_5Fin.lineArc_zero] at hent
      exact absurd (arc_eq_neg hpa S.s0 hent) hs.1.ne'
    · exact absurd S'.lt (not_lt.2 S'.t1.2)
    · exact hs'
  right
  have hco : Cont a (lt s) (lt s') := by
    rw [N29_5Fin.lineArc_mid hs, N29_5Fin.lineArc_mid hs'] at hent
    exact N29_5Fin.pk_injective hent
  obtain ⟨r, hr1, hr2⟩ : ∃ r, max s s' < r ∧ r < max t t' := exists_between
    (max_lt (S.lt.trans_le (le_max_left _ _)) (S'.lt.trans_le (le_max_right _ _)))
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans ((le_max_left _ _).trans_lt hr1), hr2.trans_le (max_le S.t1.2 S'.t1.2)⟩
  have hsr : lt s < lt r := N29_5Fin.lt_strictMono hs hr ((le_max_left _ _).trans_lt hr1)
  have hsr' : lt s' < lt r := N29_5Fin.lt_strictMono hs' hr ((le_max_right _ _).trans_lt hr1)
  have hbel : N29_5Fin.Below a.pos (deck 1 ∘ a.pos) := (N77_2Fin.cuts_of_ordered h).1.below
  refine ⟨lt s, lt s', lt r, max_lt hsr hsr', by rw [S.entry, N77_5Second.arc_mid hs], hco, fun x' y' hc hX => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := N29_5Fin.exists_lt x'
  obtain ⟨σ', hσ', rfl⟩ := N29_5Fin.exists_lt y'
  have m1 : a.pos (lt σ) ∈ range (a.translate 1).pos := ⟨lt σ', hc.symm⟩
  have m2 : (a.translate 1).pos (lt σ') ∈ range a.pos := ⟨lt σ, hc⟩
  by_contra! hgt
  -- the later contact is after the entrance on both lines
  have key : lt s < lt σ ∧ lt s' < lt σ' := by
    rcases lt_trichotomy (lt s) (lt σ) with h1 | h1 | h1
    · exact ⟨h1, contact_order hpa (proper_deck hpa 1) hbel (x := lt s) (y := lt σ) hco hc h1⟩
    · have h2 : lt s' = lt σ' := (proper_deck hpa 1).inj (hco.symm.trans ((congrArg a.pos h1).trans hc))
      rw [h1, h2] at hgt; exact absurd hgt (lt_irrefl _)
    · have h2 := contact_order hpa (proper_deck hpa 1) hbel (x := lt σ) (y := lt s) hc hco h1
      exact absurd hgt (not_lt.2 (max_le_max h1.le h2.le))
  have k1 : s < σ := by
    by_contra! h1; exact absurd key.1 (not_lt.2 (N29_5Fin.lt_strictMono.monotoneOn hσ hs h1))
  have k2 : s' < σ' := by
    by_contra! h1; exact absurd key.2 (not_lt.2 (N29_5Fin.lt_strictMono.monotoneOn hσ' hs' h1))
  have w1 : t ≤ σ := by
    by_contra! h1
    exact no_contact T.ha T.hc hac hl a (Or.inl rfl) S (by rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hl.1 _) ⟨k1, h1⟩ (mem_range_self _) m1
  have w2 : t' ≤ σ' := by
    by_contra! h1
    exact no_contact T.ha T.hc hac hl _ (Or.inr rfl) S' (by rw [hl.2.2.2.2.2]; exact N77_5Second.openTrace_closure hl.1 _) ⟨k2, h1⟩ m2 (mem_range_self _)
  have hrm : r < max σ σ' := hr2.trans_le (max_le_max w1 w2)
  rcases lt_max_iff.1 hrm with h1 | h1
  · exact absurd ((le_max_left _ _).trans_lt hX) (not_lt.2 (N29_5Fin.lt_strictMono hr hσ h1).le)
  · exact absurd ((le_max_right _ _).trans_lt hX) (not_lt.2 (N29_5Fin.lt_strictMono hr hσ' h1).le)

/-- The capacity path of a curve, on a given lift. -/
theorem ray_of_lift {a : Passage} {A : Curve} (hc : Cuts a.pos) (hA : a.lifts A) : ∃ (c : ℝ ≃o ℝ) (κ : ℝ → ℝ),
    Tendsto (rayη A) atTop (Bornology.cobounded ℂ) ∧ (coordinateRay A).path = A ∧ Kap (coordinateRay A) κ ∧ ⇑(rayη A) = (coordinateRay A).η ∧
    ∀ t, rayη A t = Complex.exp (a.pos (c t)) := by
  obtain ⟨e, c, hB, -, h2, h3⟩ := stub_of_lift hc hA
  obtain ⟨g, t, p, hb⟩ := hB.chosen h3
  have he : (coordinateRay A).η = e.η :=
    IGBlueprint.Lib.N24_5.eta_eq_of_path (e := coordinateRay A) g hB.gen t hB.top (p.trans h3.symm)
  obtain ⟨κ, hκ⟩ := exists_kap g t
  have hη : ⇑(rayη A) = (coordinateRay A).η := by have := N78_SexOpn.rayη_path g t; rwa [p] at this
  exact ⟨c, κ, hη ▸ t, p, hκ, hη, fun u => by rw [hη, he, h2]⟩

/-- **The point of the last repeat before a rational time is visited exactly two times.** The hypotheses hold almost surely. -/
theorem double_last {a : Passage} {A : Curve} (hc : Cuts a.pos) (hA : a.lifts A) (hA' : Lined (invertedReverse A))
    (h1 : ∀ s : ℚ, lastRep s (rayη A) ≠ 0 → ∀ w > (s : ℝ), rayη A w ≠ lastRep s (rayη A))
    (h2 : ∀ q t : ℚ, firstRep q t (rayη (invertedReverse A)) ≠ 0 →
      ∀ w > (t : ℝ), rayη (invertedReverse A) w ≠ firstRep q t (rayη (invertedReverse A)))
    {v S : ℝ} (hv : Rep (rayη A) v) (hvS : v < S) (hlast : ∀ w < S, Rep (rayη A) w → w ≤ v) : Double A (pt (rayη A v)) := by
  obtain ⟨c, κ, ht, hp, hκ, hη, hf⟩ := ray_of_lift hc hA
  obtain ⟨g', c', κ', -, hg', ht', hp', -, hκ', -, hf'⟩ := N78_SexOpn.ray_of_lined hA'
  have hη' : ⇑(rayη (invertedReverse A)) = (coordinateRay (invertedReverse A)).η := by
    have := N78_SexOpn.rayη_path hg' ht'; rwa [hp'] at this
  have hrun (t : ℝ) : A.run (κ t) = pt (rayη A t) := by have := hκ.run t; rwa [hp, ← hη] at this
  have hne (t : ℝ) : rayη A t ≠ 0 := by rw [hf]; exact Complex.exp_ne_zero _
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hvS
  have great : ∀ s : ℚ, v < (s : ℝ) → (s : ℝ) < S → IsGreatest (N78_SexOpn.win (Iio (s : ℝ)) (⇑(rayη A))) v := fun s k1 k2 =>
    ⟨⟨k1, hv⟩, fun w hw => hlast w (hw.1.trans k2) hw.2⟩
  have hs' : ∀ w ≥ (s : ℝ), rayη A w ≠ rayη A v := fun w hw => by
    obtain ⟨s₀, k1, k2⟩ := exists_rat_btwn hs1
    have e := lastRep_eq (great s₀ k1 (k2.trans hs2))
    have := h1 s₀ (by rw [e]; exact hne v) w (k2.trans_le hw)
    rwa [e] at this
  -- the last earlier visit
  have hfin : {r | r < v ∧ rayη A r = rayη A v}.Finite := by
    have hK := N78_SexOpg.finite_idx hc.line (a.pos (c v))
    refine Set.Finite.of_finite_image (f := fun r => Classical.epsilon fun n : ℤ => a.pos (c r) = deck n (a.pos (c v))) (hK.subset ?_) ?_
    · rintro _ ⟨r, hr, rfl⟩
      have := Classical.epsilon_spec (N29_5Fin.exp_eq_deck (by rw [← hf, ← hf]; exact hr.2 : Complex.exp (a.pos (c r)) = Complex.exp (a.pos (c v))))
      exact ⟨c r, this⟩
    · intro r hr r' hr' he
      have k1 := Classical.epsilon_spec (N29_5Fin.exp_eq_deck (by rw [← hf, ← hf]; exact hr.2 : Complex.exp (a.pos (c r)) = Complex.exp (a.pos (c v))))
      have k2 := Classical.epsilon_spec (N29_5Fin.exp_eq_deck (by rw [← hf, ← hf]; exact hr'.2 : Complex.exp (a.pos (c r')) = Complex.exp (a.pos (c v))))
      refine c.injective (hc.line.inj (k1.trans (Eq.trans ?_ k2.symm)))
      exact congrArg (fun n => deck n (a.pos (c v))) he
  obtain ⟨u, hu, hum⟩ := exists_max_image _ id hfin (show {r | r < v ∧ rayη A r = rayη A v}.Nonempty from hv)
  have hu' : IsGreatest {r | r < v ∧ rayη A r = rayη A v} u := ⟨hu, fun r hr => hum r hr⟩
  obtain ⟨φ, hφ, hon, hflip⟩ := exists_flip hκ hκ' hp hp'
  have hr (a b : ℝ) : rayη (invertedReverse A) (φ a) = rayη (invertedReverse A) (φ b) ↔ rayη A a = rayη A b := by
    rw [hη, hη']
    constructor
    · intro h
      have h3 : invert (pt ((coordinateRay A).η a)) = invert (pt ((coordinateRay A).η b)) := by rw [← hflip, ← hflip, h]
      exact OnePoint.coe_injective ((Function.LeftInverse.injective invert_invert) h3)
    · intro h
      exact OnePoint.coe_injective ((hflip a).trans ((congrArg (fun z => invert (pt z)) h).trans (hflip b).symm))
  have htwo : ∀ w, rayη A w = rayη A v → w = u ∨ w = v := fun w hw =>
    N78_SexOpg.visits_two_of hc hf ht hφ hon hr
      (fun a => by rw [hη', hf']; exact Complex.exp_ne_zero _) (great s hs1 hs2) hu' hs' h2 hw
  refine Or.inr ⟨_, hne v, rfl, κ u, κ v, hκ.mono hu.1, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxv⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hκ.run0
      rw [hp, hxv] at this
      exact hne v (OnePoint.coe_injective this)
    have hx1 : x ≠ 1 := by
      rintro rfl
      have := hκ.run1
      rw [hp, hxv] at this
      exact OnePoint.coe_ne_infty _ this
    obtain ⟨w, rfl⟩ := hκ.onto x ⟨lt_of_le_of_ne hx.1 hx0.symm, lt_of_le_of_ne hx.2 hx1⟩
    rw [hrun] at hxv
    rcases htwo w (OnePoint.coe_injective hxv) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨(hκ.mem u).1.le, (hκ.mem u).2.le⟩, by rw [hrun, hu.2]⟩
    · exact ⟨⟨(hκ.mem _).1.le, (hκ.mem _).2.le⟩, hrun _⟩

/-- **The entrances of the lenses are double points.** -/
theorem entry_double {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) (hA' : Lined (invertedReverse x.1))
    (h1 : ∀ s : ℚ, lastRep s (rayη x.1) ≠ 0 → ∀ w > (s : ℝ), rayη x.1 w ≠ lastRep s (rayη x.1))
    (h2 : ∀ q t : ℚ, firstRep q t (rayη (invertedReverse x.1)) ≠ 0 →
      ∀ w > (t : ℝ), rayη (invertedReverse x.1) w ≠ firstRep q t (rayη (invertedReverse x.1)))
    {l : Lens} (hl : l.incident a (a.translate 1)) : Double x.1 (expPacked l.entry) := by
  rcases entry_contact h hl with he | ⟨t, u, X, hX, he, hc, hlast⟩
  · rw [he, N42_4Fin.expPacked_neg]; exact Or.inl rfl
  have hC := (N77_2Fin.cuts_of_ordered h).1
  obtain ⟨c, κ, -, -, -, -, hf⟩ := ray_of_lift hC h.1
  have hexp : Complex.exp (a.pos t) = Complex.exp (a.pos u) := by rw [hc]; exact N77_5Tips.exp_deck 1 _
  have hne : t ≠ u := by
    rintro rfl
    exact N29_5Fin.deck_ne (m := 0) (n := 1) (by norm_num) (a.pos t) (by rw [← hc]; simp [deck])
  have e1 : ∀ w, rayη x.1 (c.symm w) = Complex.exp (a.pos w) := fun w => by rw [hf, c.apply_symm_apply]
  have hv : expPacked l.entry = pt (rayη x.1 (c.symm (max t u))) := by
    rw [he, N34_3.expPacked_packed_gap, e1]
    rcases max_choice t u with h | h <;> rw [h]
    rw [hexp]
  rw [hv]
  refine double_last hC h.1 hA' h1 h2 (S := c.symm X) ?_ (c.symm.lt_iff_lt.2 hX) fun w hw hr => ?_
  · rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨c.symm t, c.symm.lt_iff_lt.2 ?_, ?_⟩
      · rw [max_eq_right h.le]; exact h
      · rw [e1, e1, max_eq_right h.le, hexp]
    · refine ⟨c.symm u, c.symm.lt_iff_lt.2 ?_, ?_⟩
      · rw [max_eq_left h.le]; exact h
      · rw [e1, e1, max_eq_left h.le, hexp]
  · obtain ⟨r, hrw, hr⟩ := hr
    rw [hf, hf] at hr
    have hwX : c w < X := by rw [← c.symm.lt_iff_lt, c.symm_apply_apply]; exact hw
    have : c w ≤ max t u := by
      rcases hC.contact_at (c.lt_iff_lt.2 hrw) hr with ⟨y, hy, hcy⟩ | ⟨y, hy, hcy⟩
      · have := hlast (c w) y hcy (max_lt hwX (hy.trans hwX))
        exact (le_max_left _ _).trans this
      · have := hlast y (c w) hcy (max_lt (hy.trans hwX) hwX)
        exact (le_max_right _ _).trans this
    rw [← c.symm.le_iff_le, c.symm_apply_apply] at this
    exact this

end IGBlueprint.Lib.N78_Muf
