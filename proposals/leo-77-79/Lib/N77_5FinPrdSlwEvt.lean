import IGBlueprint.Lib.N77_5FinPrdSlwKep
import IGBlueprint.Lib.N77_5FinFstLenChd

/-!
# 77.5, `SecondLaw`: the event that both tips are in one lens

`Two Y l X s t a b`: both tips are interior points of the chord of `X` in the lens `l`, at the times `a < b`.
`two_sat`: this event, with single ends, is known from the head and the tail. `two_data`: so are the retained data.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch Cl exists_cl Rd exists_rd outS cuts_neg once Nice ord_lifts Chord)

/-- Both tips are in the lens `l`. -/
structure Two (Y : Curve) (l : Lens) (X : Curve) (s t a b : ℝ) : Prop where
  lt : a < b
  one : TipAt Y l X (retainedPair X s t).1.finish a
  two : TipAt Y l X (outS (retainedPair X s t)).start b

variable {Y : Curve} {ι : Type} {L : ι → Lens} {X X₀ X₁ : Curve} {s t : ℝ}

/-- The chords are simple. -/
theorem chord_of (hF : Fam Y L) (hX : Nice X Y) (i : ι) : Chord (ch Y (L i) X) := by
  have h := N77_5FinFst.Len.lift_of hF hX.ord
  obtain ⟨p, q, S⟩ := N77_5Second.exists_span (hF.inc i).1.1 h.ord.triple.hb (h.ord.crosses i).1
  obtain ⟨χ, H⟩ := N77_5FinFst.Len.exists_cht hF h S
  exact N77_5FinFst.Len.cht_chord hF h S H

/-- The rays over the lift of a path. -/
theorem rays (hX : Nice X Y) : (∃ c κ, Rd X (relativeLift (heldLift Y) X).pos c κ) ∧
    ∃ d δ, Rd (invertedReverse X) (ngl (relativeLift (heldLift Y) X).pos) d δ := by
  have ho := ord_lifts hX.ord
  have hc := core_of_ordered ho
  exact ⟨exists_rd (Lin.cuts_right hc) ho.2.1, exists_rd (a := ng (relativeLift (heldLift Y) X)) (cuts_neg hc) (ng_lifts ho.2.1)⟩

/-- Different tips have the right order on the line. -/
theorem tips_lt (hF : Fam Y L) (hX : Nice X Y) {i : ι} {a b r u : ℝ} (hab : a < b)
    (ha : TipAt Y (L i) X (pt (Complex.exp ((relativeLift (heldLift Y) X).pos r))) a)
    (hb : TipAt Y (L i) X (pt (Complex.exp ((relativeLift (heldLift Y) X).pos u))) b) : r < u := by
  have hc := core_of_ordered (ord_lifts hX.ord)
  obtain ⟨τ, C⟩ := exists_cl hc (hF.inc i).1
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  obtain ⟨e1, -⟩ := tip_time hc (hF.inc i).1 C a1 a2 a3
  obtain ⟨e2, -⟩ := tip_time hc (hF.inc i).1 C b1 b2 b3
  refine lt_of_le_of_ne (e1 ▸ e2 ▸ C.mono a a1 b b1 hab.le) fun e => ?_
  have h1 := C.lift a a1
  rw [e1, e, ← e2, ← C.lift b b1] at h1
  have h2 := (Lin.lift_ok hc (hF.inc i).1).inj (C.val a a1).2 (C.val b b1).2 h1
  have h3 : (ch Y (L i) X).run a = (ch Y (L i) X).run b := by
    have h4 := (C.val a a1).1
    rw [h2] at h4
    exact h4.symm.trans (C.val b b1).1
  exact hab.ne ((chord_of hF hX i).1 (Ioo_subset_Icc_self a1) (Ioo_subset_Icc_self b1) h3)

theorem TipAt.congr {l : Lens} {p : Sph} {a a₁ : ℝ} (h : TipAt Y l X p a) (h1 : a₁ ∈ Ioo (0 : ℝ) 1)
    (e : (ch Y l X₁).run a₁ = (ch Y l X).run a) : TipAt Y l X₁ p a₁ := ⟨h1, e ▸ h.2.1, e ▸ h.2.2⟩

/-- **The event is known from the head and the tail.** -/
theorem two_sat (hF : Fam Y L) (hX₀ : Nice X₀ Y) (hX₁ : Nice X₁ Y) (hX : Nice X Y) {i : ι} (h0 : ∀ j ≠ i, ch Y (L j) X = ch Y (L j) X₀)
    (h1 : ∀ j ≠ i, ch Y (L j) X = ch Y (L j) X₁) {a₀ b₀ a₁ b₁ a b : ℝ} (t0 : Two Y (L i) X₀ s t a₀ b₀) (t1 : Two Y (L i) X₁ s t a₁ b₁)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (e0 : (ch Y (L i) X).part 0 a = (ch Y (L i) X₀).part 0 a₀)
    (e1 : (ch Y (L i) X).part b 1 = (ch Y (L i) X₁).part b₁ 1) : singleEnds X s t ∧ Two Y (L i) X s t a b := by
  obtain ⟨⟨c, κ, R⟩, d, δ, N⟩ := rays hX
  obtain ⟨⟨c₀, κ₀, R₀⟩, -⟩ := rays hX₀
  obtain ⟨-, d₁, δ₁, N₁⟩ := rays hX₁
  have a1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have b1 : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  obtain ⟨p1, p2, p3⟩ := keep_head hF hX₀ hX h0 t0.one (Ioo_subset_Icc_self a1) e0 R₀ R
  obtain ⟨q1, q2, q3, q4⟩ := keep_tail hF hX₁ hX h1 t1.two (Ioo_subset_Icc_self b1) e1 N₁ N
  have r1 : (ch Y (L i) X).run a = (ch Y (L i) X₀).run a₀ := by
    have := congrArg Curve.finish e0
    rwa [N1_1J.part_finish, N1_1J.part_finish] at this
  have r2 : (ch Y (L i) X).run b = (ch Y (L i) X₁).run b₁ := by
    have := congrArg Curve.start e1
    rwa [N31_6.start_part, N31_6.start_part] at this
  have T1 : TipAt Y (L i) X (orderedPrefix X s).finish a := p1 ▸ t0.one.congr a1 r1
  have T2 : TipAt Y (L i) X (invertedReverse (orderedPrefix (invertedReverse X) t)).start b := q1 ▸ t1.two.congr b1 r2
  refine ⟨⟨p2, q2, ?_⟩, hab, T1, T2⟩
  have hc := core_of_ordered (ord_lifts hX.ord)
  rw [R.finish] at T1
  rw [out_start N] at T2
  have h3 := tips_lt hF hX hab T1 T2
  rw [R.cap, R.outer N fun x => once hc q4]
  exact R.kap.mono ((OrderIso.lt_symm_apply c).2 h3)

/-- **The retained data are known from the head and the tail.** -/
theorem two_data (hF : Fam Y L) (hX : Nice X Y) (hX₁ : Nice X₁ Y) {i : ι} (h1 : ∀ j ≠ i, ch Y (L j) X₁ = ch Y (L j) X)
    {a b a₁ b₁ : ℝ} (t0 : Two Y (L i) X s t a b) (ha : a₁ ∈ Icc (0 : ℝ) 1) (hb : b₁ ∈ Icc (0 : ℝ) 1)
    (e0 : (ch Y (L i) X₁).part 0 a₁ = (ch Y (L i) X).part 0 a) (e1 : (ch Y (L i) X₁).part b₁ 1 = (ch Y (L i) X).part b 1) :
    retainedPair X₁ s t = retainedPair X s t := by
  obtain ⟨⟨c, κ, R⟩, d, δ, N⟩ := rays hX
  obtain ⟨⟨c₁, κ₁, R₁⟩, d₁, δ₁, N₁⟩ := rays hX₁
  obtain ⟨p1, p2, p3⟩ := keep_head hF hX hX₁ h1 t0.one ha e0 R R₁
  obtain ⟨q1, q2, q3, q4⟩ := keep_tail hF hX hX₁ h1 t0.two hb e1 N N₁
  have hc := core_of_ordered (ord_lifts hX.ord)
  have hc₁ := core_of_ordered (ord_lifts hX₁.ord)
  have O := R.outer N (t := t) fun x => once hc (by rw [← q3]; exact q4)
  have O₁ := R₁.outer N₁ (t := t) fun x => once hc₁ q4
  show (orderedPrefix X₁ s, orderedPrefix (invertedReverse X₁) t, middleTurns X₁ ((coordinateRay X₁).capTime X₁ s) (outerTime X₁ t)) =
    (orderedPrefix X s, orderedPrefix (invertedReverse X) t, middleTurns X ((coordinateRay X).capTime X s) (outerTime X t))
  rw [p1, q1, R.cap, R₁.cap, O, O₁, R.turns hc.lg.cont, R₁.turns hc₁.lg.cont, c.apply_symm_apply, c₁.apply_symm_apply, p3, q3]

end IGBlueprint.Lib.N77_5FinPrd
