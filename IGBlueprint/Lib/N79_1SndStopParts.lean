import IGBlueprint.Lib.N79_1SndStopCont
import IGBlueprint.Lib.N29_5FinOrd
import IGBlueprint.Lib.N29_5Projection

/-!
# `StoppedMeetsThin` and `OrderedOfStopped` from four statements about landed lines

The four statements (`ThinStep`, `CopyStep`, `MarkStep`, `LineOff`) are copied word for word from the branch
`leo/77-79-pieces`, where they are proved. No statement about a stopped line landing is used.

* `StoppedMeetsThin`: between any two times the stopped line is in the open gap of the landed line, and the gap is off every
  translate of the landed line (`ThinStep`, `CopyStep`).
* `OrderedOfStopped`: every point of the completed line 2 is in the closure of the gap, and between any two times it is in the
  gap (`ThinStep`, `MarkStep`, `LineOff`).
-/

set_option autoImplicit false
noncomputable section

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79XCover IGBlueprint.Root79TailDeep
open IGBlueprint.Root79StoppedCont
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet vshift)
open IGBlueprint.Lib.N29_5Fin (Below below_of_up below_of_down mem_closure_upSet mem_closure_downSet)
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79StoppedParts

/-! ### The four statements, as on the branch -/

def held (second : Bool) (x : DirectedPair) : Curve := if second then x.1 else x.2

def onHeld (p : PairParameters) (I : AnnularCut) (second : Bool) : Measure (Fld I.window) :=
  (I.gaussian p).restrict {h | (held second (I.experiment p h)).finish ∈ I.receive (!second)}

def InAll (T : (p : PairParameters) → AnnularCut → Bool → Prop) : Prop :=
  ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
    ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ second : Bool, T p I second

def InGood (T : (p : PairParameters) → AnnularCut → Prop) : Prop :=
  ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
    ∀ I : AnnularCut, I.marked → I.separated → T p I

def ThinStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, ∀ L, I.lineBefore p h second L →
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, ∃ z ∈ I.gap (held second (I.experiment p h)) second, 0 < z.re ∧ L.run r = pt z

def CopyStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, let a := I.extendedLine (held second (I.experiment p h))
  a.lower (a.translate 1)

def MarkStep : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A : Curve), I.graphAt p h s A →
  (∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ A.openTrace) ∧
  (s = false → Disjoint (A.trace \ {A.start}) (pt '' ((fun y : ℝ => y*Complex.I) '' Icc (I.force-fullTurn) I.force))) ∧
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, A.run r ∉ I.base

/-- The statement of `line_off` on the branch (`N79_1RulStyGeo`). -/
def LineOff : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → ∀ (s : Bool) (Q : Set ℝ), Q.Countable →
  ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, A.Simple → I.follows p h s A → ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ Q, A.run t ≠ pt ((z : ℂ) * Complex.I)

/-! ### From the event "the held line lands" to the whole field -/

theorem transfer {p : PairParameters} {I : AnnularCut} (lI : I.linesGiven p) {P : Fld I.window → Prop}
    (h1 : ∀ᵐ h ∂onHeld p I true, P h) :
    ∀ᵐ h ∂I.gaussian p, ∀ G0 : Curve, I.graphAt p h false G0 → G0.finish ∈ I.receive false →
      held true (I.experiment p h) = G0 ∧ P h := by
  filter_upwards [ae_imp_of_ae_restrict h1, lI.1.2, lI.2.2.2.2.1] with h a b c G0 hG hr
  have e : (I.experiment p h).1 = G0 := by
    rcases b.1 with g | ⟨-, none⟩
    · exact c false _ _ g hG
    · exact absurd hG (none G0)
  have e' : held true (I.experiment p h) = G0 := e
  refine ⟨e', a ?_⟩
  show (held true (I.experiment p h)).finish ∈ I.receive (!true)
  rw [e']; exact hr

/-! ### Deck translates of a line -/

def tr (j : ℤ) (f : ℝ → ℂ) : ℝ → ℂ := fun t => deck j (f t)

theorem deck_re (j : ℤ) (w : ℂ) : (deck j w).re = w.re := by simp [deck]

theorem deck_im (j : ℤ) (w : ℂ) : (deck j w).im = w.im + fullTurn * j := by simp [deck]

theorem deck_deck (j k : ℤ) (w : ℂ) : deck j (deck k w) = deck (j + k) w := by
  unfold deck; push_cast; ring

theorem deck_inj (j : ℤ) : Function.Injective (deck j) := fun _ _ h => add_right_cancel h

theorem tr_zero (f : ℝ → ℂ) : tr 0 f = f := by
  funext t; simp [tr, deck]

theorem tr_add (j k : ℤ) (f : ℝ → ℂ) : tr j (tr k f) = tr (j + k) f := by
  funext t; exact deck_deck j k (f t)

theorem tr_eq (j : ℤ) (f : ℝ → ℂ) : tr j f = fun t => f t + ((fullTurn * j : ℝ) : ℂ) * Complex.I := by
  funext t; unfold tr deck; push_cast; ring

theorem proper_tr (j : ℤ) {f : ℝ → ℂ} (hf : ProperLine f) : ProperLine (tr j f) := by
  have e : Complex.re ∘ tr j f = Complex.re ∘ f := by
    funext t; exact deck_re j (f t)
  refine ⟨?_, fun a b h => hf.inj (deck_inj j h), e ▸ hf.lo, e ▸ hf.hi⟩
  rw [tr_eq]; exact hf.cont.add continuous_const

theorem below_tr (j : ℤ) {f g : ℝ → ℂ} (h : Below f g) : Below (tr j f) (tr j g) := by
  rw [tr_eq, tr_eq]
  unfold Below
  rw [IGBlueprint.Lib.N29_5.downSet_translate, IGBlueprint.Lib.N29_5.downSet_translate,
    IGBlueprint.Lib.N29_1.upSet_translate, IGBlueprint.Lib.N29_1.upSet_translate]
  exact ⟨image_mono h.1, image_mono h.2⟩

theorem lower_of (a b : Passage) (ha : ProperLine a.pos) (hb : ProperLine b.pos) (h : Below a.pos b.pos) : a.lower b := by
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (mem_closure_downSet hb).2 (h.down ha t)
  · rintro _ ⟨t, rfl⟩
    exact (mem_closure_upSet ha).2 (h.up hb t)

/-- A point between a line and its translate is off all translates, once the line is below its translate. -/
theorem off_all {F : ℝ → ℂ} (hF : ProperLine F) (h01 : Below F (tr 1 F)) {z : ℂ} (h0 : z ∈ upSet F)
    (h1 : z ∈ downSet (tr 1 F)) (j : ℤ) : z ∉ range (tr j F) := by
  have step : ∀ a : ℤ, Below (tr a F) (tr (a + 1) F) := fun a => by
    have := below_tr a h01
    rwa [tr_add] at this
  have mono : ∀ a b : ℤ, a ≤ b → Below (tr a F) (tr b F) := fun a b hab => by
    induction b, hab using Int.le_induction with
    | base => exact IGBlueprint.Lib.N29_5Fin.Below.refl _
    | succ n _ ih => exact ih.trans (step n)
  rintro ⟨t, rfl⟩
  by_cases hj : j ≤ 0
  · have := mono j 0 hj
    rw [tr_zero] at this
    exact this.down (proper_tr j hF) t h0
  · exact (mono 1 j (by omega)).up (proper_tr j hF) t h1

/-! ### The completed line -/

theorem pos_neg (I : AnnularCut) (A : Curve) {t : ℝ} (ht : t < 0) :
    (I.extendedLine A).pos t = value A.start + t := if_pos ht

theorem pos_mid (I : AnnularCut) (A : Curve) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (I.extendedLine A).pos t = value (A.run t) := by
  show (if t < 0 then value A.start + t else if t ≤ 1 then value (A.run t) else value A.finish + ((t - 1 : ℝ) : ℂ)) = _
  rw [if_neg (not_lt.2 h0), if_pos h1]

theorem pos_far (I : AnnularCut) (A : Curve) {t : ℝ} (h1 : 1 < t) :
    (I.extendedLine A).pos t = value A.finish + ((t - 1 : ℝ) : ℂ) := by
  show (if t < 0 then value A.start + t else if t ≤ 1 then value (A.run t) else value A.finish + ((t - 1 : ℝ) : ℂ)) = _
  rw [if_neg (by linarith), if_neg (not_le.2 h1)]

theorem in_closed {I : AnnularCut} (hM : 0 < I.modulus) {w : ℂ} (h : pt w ∈ I.strip ∪ I.base ∪ I.oneEdge) :
    w.re ∈ Icc 0 I.modulus := by
  rcases h with (⟨v, hv, ev⟩ | ⟨v, hv, ev⟩) | ⟨v, hv, ev⟩
  · have : v = w := OnePoint.coe_injective ev
    rw [this] at hv
    exact ⟨hv.1.le, hv.2.le⟩
  · have : v = w := OnePoint.coe_injective ev
    rw [this] at hv
    rw [show w.re = 0 from hv]
    exact ⟨le_rfl, hM.le⟩
  · have : v = w := OnePoint.coe_injective ev
    rw [this] at hv
    rw [show w.re = I.modulus from hv]
    exact ⟨hM.le, le_rfl⟩

/-- What a line which lands on the outer edge gives. -/
structure Landed (I : AnnularCut) (G : Curve) : Prop where
  fin : LineFinite G
  start : (value G.start).re = 0
  finish : (value G.finish).re = I.modulus
  mid : ∀ t ∈ unitInterval, (value (G.run t)).re ∈ Icc 0 I.modulus
  proper : ProperLine (I.extendedLine G).pos

theorem landed {I : AnnularCut} (hM : 0 < I.modulus) (G : Curve) (Gs : G.Simple) (s : Bool) (Gst : G.start = I.start s)
    (Gf : G.finish ∈ I.oneEdge) (Gtr : G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) : Landed I G := by
  have Gfin : LineFinite G := lineFinite_of Gtr
  have st : (value G.start).re = 0 := by
    rw [Gst]
    show ((((if s then I.force else I.driver) : ℝ) : ℂ) * Complex.I).re = 0
    simp
  have en : (value G.finish).re = I.modulus := by
    obtain ⟨z, hz, e⟩ := Gf
    rw [← e]; exact hz
  have mid : ∀ t ∈ unitInterval, (value (G.run t)).re ∈ Icc 0 I.modulus := fun t ht =>
    in_closed hM ((Gfin t ht) ▸ Gtr (mem_image_of_mem _ ht))
  refine ⟨Gfin, st, en, mid, ?_⟩
  set f : ℝ → ℂ := (I.extendedLine G).pos with hf
  have clamp : ∀ t : ℝ, max 0 (min t 1) ∈ unitInterval := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have e : f = fun t => value (G.run (max 0 (min t 1))) + ((min t 0 : ℝ) : ℂ) + ((max (t - 1) 0 : ℝ) : ℂ) := by
    funext t
    by_cases h0 : t < 0
    · rw [hf, pos_neg I G h0, min_eq_left (by linarith : t ≤ 1), max_eq_left h0.le, min_eq_left h0.le,
        max_eq_right (by linarith : t - 1 ≤ 0), Complex.ofReal_zero, add_zero]
      rfl
    rw [not_lt] at h0
    by_cases h1 : t ≤ 1
    · rw [hf, pos_mid I G h0 h1, min_eq_left h1, max_eq_right h0, min_eq_right h0,
        max_eq_right (by linarith : t - 1 ≤ 0), Complex.ofReal_zero, add_zero, add_zero]
    rw [not_le] at h1
    rw [hf, pos_far I G h1, min_eq_right h1.le, max_eq_right zero_le_one, min_eq_right h0,
      max_eq_left (by linarith : (0 : ℝ) ≤ t - 1), Complex.ofReal_zero, add_zero]
    rfl
  have lre : ∀ t : ℝ, t < 0 → (f t).re = t := by
    intro t ht
    rw [hf, pos_neg I G ht, Complex.add_re, st, Complex.ofReal_re, zero_add]
  have rre : ∀ t : ℝ, 1 < t → (f t).re = I.modulus + (t - 1) := by
    intro t ht
    rw [hf, pos_far I G ht, Complex.add_re, en, Complex.ofReal_re]
  have mre : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (f t).re ∈ Icc 0 I.modulus := by
    intro t h0 h1
    rw [hf, pos_mid I G h0 h1]; exact mid t ⟨h0, h1⟩
  have cont : Continuous f := by
    rw [e]
    have c1 : Continuous (fun t : ℝ => value (G.run (max 0 (min t 1)))) :=
      (value_continuousOn G Gfin).comp_continuous (by fun_prop) clamp
    exact (c1.add (Complex.continuous_ofReal.comp (by fun_prop))).add (Complex.continuous_ofReal.comp (by fun_prop))
  have side : ∀ t : ℝ, (t < 0 ∧ (f t).re < 0) ∨ (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ (f t).re ∧ (f t).re ≤ I.modulus) ∨
      (1 < t ∧ I.modulus < (f t).re) := by
    intro t
    by_cases h0 : t < 0
    · exact Or.inl ⟨h0, (lre t h0).symm ▸ h0⟩
    rw [not_lt] at h0
    by_cases h1 : t ≤ 1
    · exact Or.inr (Or.inl ⟨h0, h1, (mre t h0 h1).1, (mre t h0 h1).2⟩)
    rw [not_le] at h1
    refine Or.inr (Or.inr ⟨h1, ?_⟩)
    rw [rre t h1]; linarith
  have inj : Function.Injective f := by
    intro a b hab
    have re := congrArg Complex.re hab
    rcases side a with ⟨a0, ra⟩ | ⟨a0, a1, ra, ra'⟩ | ⟨a1, ra⟩ <;>
      rcases side b with ⟨b0, rb⟩ | ⟨b0, b1, rb, rb'⟩ | ⟨b1, rb⟩ <;>
      try (exfalso; linarith)
    · rwa [lre a a0, lre b b0] at re
    · rw [hf, pos_mid I G a0 a1, pos_mid I G b0 b1] at hab
      refine Gs ⟨a0, a1⟩ ⟨b0, b1⟩ ?_
      rw [Gfin a ⟨a0, a1⟩, Gfin b ⟨b0, b1⟩, hab]
    · rw [rre a a1, rre b b1] at re
      linarith
  refine ⟨cont, inj, ?_, ?_⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (lre t ht).symm
  · refine (tendsto_atTop_add_const_right atTop (I.modulus - 1) tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    show t + (I.modulus - 1) = (f t).re
    rw [rre t ht]; ring

/-! ### `StoppedMeetsThin` -/

theorem stoppedMeetsThin_of (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hT : ThinStep) (hC : CopyStep) :
    StoppedMeetsThin p := by
  intro I good
  have hm : I.marked := good.1
  have hs : I.separated := good.2.1
  have hM : 0 < I.modulus := hm.2.2.2.1
  have lI := hL I hm hs
  filter_upwards [transfer lI (hT p hp hL I hm hs good.2.2 true), transfer lI (hC p hp hL I hm hs good.2.2 true)]
    with h thin copy
  intro G0 B hG0 hrec hB j a b ha hab hb _
  obtain ⟨e, th⟩ := thin G0 hG0 hrec
  obtain ⟨-, cp⟩ := copy G0 hG0 hrec
  rw [e] at th cp
  have L := landed hM G0 hG0.1 false hG0.2.1 hG0.2.2.1 hG0.2.2.2.2.1
  obtain ⟨r, hr, z, hz, -, er⟩ := th B hB a b ha hab hb
  refine ⟨r, ⟨hr.1.le, hr.2.le⟩, fun hmem => ?_⟩
  set F : ℝ → ℂ := (I.extendedLine G0).pos with hF
  have b01 : Below F (tr 1 F) := ⟨cp.1, cp.2.1⟩
  have zz : z ∈ upSet F ∧ z ∈ downSet (tr 1 F) := hz
  rw [er, trace_liftShift G0 L.fin j] at hmem
  obtain ⟨s, hs', es⟩ := hmem
  refine off_all L.proper b01 zz.1 zz.2 j ⟨s, ?_⟩
  show deck j (F s) = z
  rw [hF, pos_mid I G0 hs'.1 hs'.2]
  exact OnePoint.coe_injective es

/-! ### Pieces of passages -/

theorem piece_trace (a : Passage) (ha : Continuous a.pos) (s t : ℝ) :
    (a.piece s t).trace = (fun x : ℝ => pt (a.pos (s + (t - s) * x))) '' unitInterval :=
  IGBlueprint.Lib.N5_2.trace_ofFun (OnePoint.continuous_coe.comp (ha.comp (by fun_prop))).continuousOn

/-- A passage which leaves the range of `b` in every time interval has no piece in common with `b`. -/
theorem no_piece (a b : Passage) (ha : Continuous a.pos) (hb : Continuous b.pos)
    (off : ∀ s u : ℝ, s < u → ∃ τ ∈ Icc s u, a.pos τ ∉ range b.pos) (s u t v : ℝ) (hsu : s ≠ u)
    (e : a.piece s u = b.piece t v) : False := by
  obtain ⟨τ, hτ, hn⟩ := off (min s u) (max s u) (min_lt_max.2 hsu)
  have key : ∃ x ∈ unitInterval, s + (u - s) * x = τ := by
    have d : u - s ≠ 0 := sub_ne_zero.2 hsu.symm
    refine ⟨(τ - s) / (u - s), ?_, by rw [mul_div_cancel₀ _ d]; ring⟩
    rcases hsu.lt_or_gt with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hτ
      have p : 0 < u - s := sub_pos.2 h
      exact ⟨div_nonneg (sub_nonneg.2 hτ.1) p.le, (div_le_one p).2 (by linarith [hτ.2])⟩
    · rw [min_eq_right h.le, max_eq_left h.le] at hτ
      have n : u - s < 0 := sub_neg.2 h
      refine ⟨div_nonneg_of_nonpos (by linarith [hτ.2]) n.le, ?_⟩
      rw [div_le_one_of_neg n]; linarith [hτ.1]
  obtain ⟨x, hx, ex⟩ := key
  have m : pt (a.pos τ) ∈ (a.piece s u).trace := by
    rw [piece_trace a ha]
    exact ⟨x, hx, by show pt (a.pos (s + (u - s) * x)) = pt (a.pos τ); rw [ex]⟩
  rw [e, piece_trace b hb] at m
  obtain ⟨y, -, ey⟩ := m
  exact hn ⟨_, OnePoint.coe_injective ey⟩

/-! ### `OrderedOfStopped` -/

theorem closed_sub {I : AnnularCut} (hM : 0 < I.modulus) : I.strip ∪ I.base ∪ I.oneEdge ⊆ closure I.strip := by
  have key : ∀ w : ℂ, w.re ∈ Icc 0 I.modulus → pt w ∈ closure I.strip := by
    intro w hw
    have h1 : w ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      show w ∈ closure (Complex.re ⁻¹' Ioo 0 I.modulus)
      rw [Complex.closure_preimage_re, closure_Ioo hM.ne]
      exact hw
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1)
  rintro q ((⟨v, hv, ev⟩ | ⟨v, hv, ev⟩) | ⟨v, hv, ev⟩)
  · rw [← ev]; exact key v ⟨hv.1.le, hv.2.le⟩
  · rw [← ev]; refine key v ?_
    rw [show v.re = 0 from hv]; exact ⟨le_rfl, hM.le⟩
  · rw [← ev]; refine key v ?_
    rw [show v.re = I.modulus from hv]; exact ⟨hM.le, le_rfl⟩

theorem not_mem_line {I : AnnularCut} {G0 : Curve} (hM : 0 < I.modulus) (L : Landed I G0) (j : ℤ) (w : ℂ)
    (h1 : w.re < 0 → w.im ≠ (value G0.start).im + fullTurn * j)
    (h2 : ∀ t ∈ unitInterval, w ≠ deck j (value (G0.run t)))
    (h3 : I.modulus < w.re → w.im ≠ (value G0.finish).im + fullTurn * j) :
    w ∉ range (tr j (I.extendedLine G0).pos) := by
  rintro ⟨t, rfl⟩
  by_cases t0 : t < 0
  · have e : tr j (I.extendedLine G0).pos t = deck j (value G0.start + t) := by
      show deck j _ = _
      rw [pos_neg I G0 t0]
    have re : (tr j (I.extendedLine G0).pos t).re < 0 := by
      rw [e, deck_re, Complex.add_re, L.start, Complex.ofReal_re, zero_add]; exact t0
    refine h1 re ?_
    rw [e, deck_im, Complex.add_im, Complex.ofReal_im, add_zero]
  rw [not_lt] at t0
  by_cases t1 : t ≤ 1
  · refine h2 t ⟨t0, t1⟩ ?_
    show deck j _ = _
    rw [pos_mid I G0 t0 t1]
  rw [not_le] at t1
  have e : tr j (I.extendedLine G0).pos t = deck j (value G0.finish + ((t - 1 : ℝ) : ℂ)) := by
    show deck j _ = _
    rw [pos_far I G0 t1]
  have re : I.modulus < (tr j (I.extendedLine G0).pos t).re := by
    rw [e, deck_re, Complex.add_re, L.finish, Complex.ofReal_re]; linarith
  refine h3 re ?_
  rw [e, deck_im, Complex.add_im, Complex.ofReal_im, add_zero]

/-- A connected set off both lines, with a point in the closure of the gap, is in the gap. -/
theorem in_gap {F G : ℝ → ℂ} (hF : ProperLine F) (hG : ProperLine G) {S : Set ℂ} (Sc : IsPreconnected S)
    (SF : ∀ w ∈ S, w ∉ range F) (SG : ∀ w ∈ S, w ∉ range G) {x : ℂ} (xS : x ∈ S)
    (xc : x ∈ closure (upSet F ∩ downSet G)) : S ⊆ upSet F ∩ downSet G := by
  obtain ⟨Fu, Fd, Fdis, Fcov, -⟩ := hF.sides'
  obtain ⟨Gu, Gd, Gdis, Gcov, -⟩ := hG.sides'
  have xU : x ∈ upSet F := by
    have h1 : x ∉ downSet F := (mem_closure_upSet hF).1 (closure_mono inter_subset_left xc)
    have h2 : x ∈ upSet F ∪ downSet F := by rw [Fcov]; exact SF x xS
    exact h2.resolve_right h1
  have xD : x ∈ downSet G := by
    have h1 : x ∉ upSet G := (mem_closure_downSet hG).1 (closure_mono inter_subset_right xc)
    have h2 : x ∈ upSet G ∪ downSet G := by rw [Gcov]; exact SG x xS
    exact h2.resolve_left h1
  refine subset_inter ?_ ?_
  · refine Sc.subset_left_of_subset_union Fu Fd Fdis (fun w hw => ?_) ⟨x, xS, xU⟩
    rw [Fcov]; exact SF w hw
  · refine Sc.subset_left_of_subset_union Gd Gu Gdis.symm (fun w hw => ?_) ⟨x, xS, xD⟩
    rw [union_comm, Gcov]; exact SG w hw

theorem orderedOfStopped_of (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hT : ThinStep) (hMk : MarkStep) (hO : LineOff) :
    OrderedOfStopped p := by
  intro I good
  have hm : I.marked := good.1
  have hs : I.separated := good.2.1
  have hM : 0 < I.modulus := hm.2.2.2.1
  have lI := hL I hm hs
  set Q : Set ℝ := range (fun je : ℤ × Bool => (deck je.1 (value (I.start je.2))).im) with hQ
  have Qc : Q.Countable := countable_range _
  filter_upwards [transfer lI (hT p hp hL I hm hs good.2.2 true), hMk p hp hL I hm hs, hO p I hp hm true Q Qc]
    with h thin mk off
  intro G0 B β hG0 hrec hB T hT' βs β0 βf βin cross dis
  obtain ⟨e, th⟩ := thin G0 hG0 hrec
  rw [e] at th
  have one : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have zero : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have L0 := landed hM G0 hG0.1 false hG0.2.1 hG0.2.2.1 hG0.2.2.2.2.1
  -- the stopped piece of line 2
  have TI : T ∈ unitInterval := ⟨hT'.1.le, hT'.2⟩
  have T0 : 0 < T := hT'.1
  set B1 := B.part 0 T with hB1
  have run1 : ∀ v ∈ unitInterval, B1.run v = B.run (T * v) := fun v hv =>
    IGBlueprint.Lib.N1_1.part_run B TI hv
  have Btr := hB.2.2.2.1
  have Bfin : LineFinite B := lineFinite_of (Btr.trans subset_union_left)
  have B1s : B1.Simple := IGBlueprint.Lib.N4_5B.simple_part hB.1 le_rfl T0 TI.2
  have B1f : B1.finish = B.run T := by
    show B1.run 1 = B.run T
    rw [run1 1 one, mul_one]
  have B1tr : B1.trace ⊆ I.strip ∪ I.base := by
    rintro _ ⟨v, hv, rfl⟩
    rw [run1 v hv]
    exact Btr (mem_image_of_mem _ (unitInterval.mul_mem TI hv))
  have noEdge : ∀ q ∈ I.strip ∪ I.base, q ∉ I.oneEdge := by
    rintro q hq ⟨y, hy, ey⟩
    rcases hq with ⟨v, hv, ev⟩ | ⟨v, hv, ev⟩
    · have : y = v := OnePoint.coe_injective (ey.trans ev.symm)
      rw [this] at hy
      exact hv.2.ne hy
    · have : y = v := OnePoint.coe_injective (ey.trans ev.symm)
      rw [this] at hy
      exact hM.ne (hv.symm.trans hy)
  have noBase : ∀ q ∈ I.strip, q ∉ I.base := by
    rintro q ⟨v, hv, ev⟩ ⟨y, hy, ey⟩
    have : y = v := OnePoint.coe_injective (ey.trans ev.symm)
    rw [this] at hy
    exact hv.1.ne' hy
  -- the joined line
  have hab : B1.finish = β.start := β0.symm
  set G := B1.join β with hG
  have Gs : G.Simple := IGBlueprint.Lib.N42_1JoinGeometry.simple_join B1s βs hab fun q hq => cross q hq.1 hq.2
  have Gtr : G.trace = B1.trace ∪ β.trace := IGBlueprint.Lib.N42_1JoinGeometry.trace_join hab
  have Gstart : G.start = I.start true := by
    rw [hG, IGBlueprint.Lib.N31_6.start_join hab]
    show B1.run 0 = I.start true
    rw [run1 0 zero, mul_zero]
    exact hB.2.1
  have Gfin : G.finish = β.finish := by rw [hG, IGBlueprint.Lib.N31_6.finish_join hab]
  have Gedge : G.finish ∈ I.oneEdge := Gfin ▸ βf
  have only : ∀ t ∈ unitInterval, G.run t ∈ I.oneEdge → t = 1 := by
    intro t ht he
    have mem : G.run t ∈ G.trace := mem_image_of_mem _ ht
    rw [Gtr] at mem
    rcases mem with h1 | h1
    · exact absurd he (noEdge _ (B1tr h1))
    obtain ⟨s, hs', es⟩ := h1
    rcases hs'.2.lt_or_eq with s1 | s1
    · exact absurd he (noEdge _ (Or.inl (es ▸ βin s ⟨hs'.1, s1⟩)))
    have : G.run t = G.run 1 := by
      rw [← es, s1]
      exact Gfin.symm
    exact Gs ht one this
  have Gfirst : G.firstTime I.oneEdge = 1 := by
    have e1 : insert (1 : ℝ) {t ∈ unitInterval | G.run t ∈ I.oneEdge} = {1} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
      rintro t (h1 | ⟨h1, h2⟩)
      · exact h1
      · exact only t h1 h2
    show sInf (insert (1 : ℝ) {t ∈ unitInterval | G.run t ∈ I.oneEdge}) = 1
    rw [e1, csInf_singleton]
  have Gsub : G.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge := by
    rw [Gtr]
    refine union_subset (B1tr.trans subset_union_left) ?_
    rintro _ ⟨s, hs', rfl⟩
    rcases hs'.2.lt_or_eq with s1 | s1
    · exact Or.inl (Or.inl (βin s ⟨hs'.1, s1⟩))
    · refine Or.inr ?_
      rw [s1]
      exact βf
  have LG := landed hM G Gs true Gstart Gedge Gsub
  -- the two translates of line 1 and the completed line 2
  set F : ℝ → ℂ := (I.extendedLine G0).pos with hF
  set H : ℝ → ℂ := (I.extendedLine G).pos with hH
  have F0 : ProperLine F := L0.proper
  have F1 : ProperLine (tr 1 F) := proper_tr 1 F0
  have HP : ProperLine H := LG.proper
  set Z : Set ℂ := upSet F ∩ downSet (tr 1 F) with hZ
  have βsub : β.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge := by
    refine subset_trans (fun q hq => ?_) Gsub
    rw [Gtr]; exact Or.inr hq
  have βfin : LineFinite β := lineFinite_of βsub
  have βre : ∀ u ∈ unitInterval, (value (β.run u)).re ∈ Icc 0 I.modulus := fun u hu =>
    in_closed hM ((βfin u hu) ▸ βsub (mem_image_of_mem _ hu))
  have βend : (value β.finish).re = I.modulus := by rw [← Gfin]; exact LG.finish
  -- the stopped piece is in the closure of the gap
  have bc : ContinuousOn (fun t => value (B.run t)) unitInterval := value_continuousOn B Bfin
  have thin' : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, value (B.run r) ∈ Z := by
    intro u v h0 huv h1
    obtain ⟨r, hr, z, hz, -, er⟩ := th B hB u v h0 huv h1
    refine ⟨r, hr, ?_⟩
    rw [er]; exact hz
  have clB : ∀ τ ∈ Icc 0 T, value (B.run τ) ∈ closure Z := by
    intro τ hτ
    have τI : τ ∈ unitInterval := ⟨hτ.1, hτ.2.trans TI.2⟩
    refine Metric.mem_closure_iff.2 fun ε ε0 => ?_
    obtain ⟨δ, δ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (bc τ τI) ε ε0
    have lo : max 0 (τ - δ / 2) < min T (τ + δ / 2) :=
      max_lt (lt_min T0 (by linarith [hτ.1])) (lt_min (by linarith [hτ.2]) (by linarith))
    obtain ⟨r, hr, rZ⟩ := thin' _ _ (le_max_left _ _) lo ((min_le_left _ _).trans TI.2)
    have r0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr.1
    have rT : r < T := lt_of_lt_of_le hr.2 (min_le_left _ _)
    have d : dist r τ < δ := by
      have a1 := lt_of_le_of_lt (le_max_right 0 (τ - δ / 2)) hr.1
      have a2 := lt_of_lt_of_le hr.2 (min_le_right T (τ + δ / 2))
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine ⟨_, rZ, ?_⟩
    rw [dist_comm]
    exact hδ ⟨r0.le, rT.le.trans TI.2⟩ d
  -- the arc is in the gap
  have βoff : ∀ u ∈ unitInterval, ∀ j : ℤ, value (β.run u) ∉ range (tr j F) := by
    intro u hu j
    refine not_mem_line hM L0 j _ (fun h => absurd (βre u hu).1 (not_le.2 h)) (fun t ht e1 => ?_)
      (fun h => absurd (βre u hu).2 (not_le.2 h))
    refine Set.disjoint_left.1 (dis j) (mem_image_of_mem _ hu) ?_
    rw [trace_liftShift G0 L0.fin j]
    exact ⟨t, ht, by show pt (deck j (value (G0.run t))) = β.run u; rw [← e1, ← βfin u hu]⟩
  set Sβ : Set ℂ := (fun u => value (β.run u)) '' unitInterval with hSβ
  have F1off : ∀ w : ℂ, w ∉ range (tr 1 F) → w ∉ range (tr 1 F) := fun _ h => h
  have off0 : ∀ w : ℂ, w ∉ range (tr 0 F) → w ∉ range F := fun w hw => by rwa [tr_zero] at hw
  have β0B : value (β.run 0) = value (B.run T) := by
    rw [show β.run 0 = β.start from rfl, β0, B1f]
  have Sβc : IsPreconnected Sβ := isPreconnected_Icc.image _ (value_continuousOn β βfin)
  have βZ : Sβ ⊆ Z := by
    refine in_gap F0 F1 Sβc ?_ ?_ (x := value (β.run 0)) ⟨0, zero, rfl⟩ (β0B ▸ clB T ⟨T0.le, le_rfl⟩)
    · rintro _ ⟨u, hu, rfl⟩; exact off0 _ (βoff u hu 0)
    · rintro _ ⟨u, hu, rfl⟩; exact βoff u hu 1
  -- the two rays are in the gap
  have force0 : ∀ j : ℤ, j = 0 ∨ j = 1 → I.force ≠ I.driver + fullTurn * j := by
    rintro j (rfl | rfl) e1
    · have := hs.1
      rw [e1] at this
      simp at this
    · have := hs.2
      rw [e1] at this
      simp at this
  have vstart0 : value G0.start = (I.driver : ℂ) * Complex.I := by rw [hG0.2.1]; rfl
  have vstart1 : value G.start = (I.force : ℂ) * Complex.I := by rw [Gstart]; rfl
  have left_off : ∀ t : ℝ, t ≤ 0 → ∀ j : ℤ, j = 0 ∨ j = 1 → value G.start + (t : ℂ) ∉ range (tr j F) := by
    intro t ht j hj
    have re : (value G.start + (t : ℂ)).re = t := by rw [vstart1]; simp
    have im : (value G.start + (t : ℂ)).im = I.force := by rw [vstart1]; simp
    refine not_mem_line hM L0 j _ (fun _ => ?_) (fun s hs' e1 => ?_) (fun h => ?_)
    · rw [im, vstart0]
      simpa using force0 j hj
    · have r1 := congrArg Complex.re e1
      have i1 := congrArg Complex.im e1
      rw [re, deck_re] at r1
      rw [im, deck_im] at i1
      have t0 : t = 0 := le_antisymm ht (r1 ▸ (L0.mid s hs').1)
      have v : value (G0.run s) = deck (-j) (value (I.start true)) := by
        refine Complex.ext ?_ ?_
        · rw [deck_re, ← r1, t0]
          show (0 : ℝ) = ((I.force : ℂ) * Complex.I).re
          simp
        · rw [deck_im]
          show _ = ((I.force : ℂ) * Complex.I).im + _
          simp
          linarith
      rcases hs'.1.lt_or_eq with s0 | s0
      · rcases hs'.2.lt_or_eq with s1 | s1
        · refine (mk false G0 hG0).1 (-j) true ⟨s, ⟨s0, s1⟩, ?_⟩
          rw [L0.fin s hs', v]
        · have : (value (G0.run s)).re = I.modulus := by rw [s1]; exact L0.finish
          rw [← r1, t0] at this
          exact absurd this hM.ne
      · have := congrArg Complex.im e1
        rw [im, ← s0, show G0.run 0 = G0.start from rfl, deck_im, vstart0] at this
        refine force0 j hj ?_
        simpa using this
    · rw [re] at h
      linarith
  have SL : (fun t : ℝ => value G.start + (t : ℂ)) '' Iic 0 ⊆ Z := by
    refine in_gap F0 F1 (isPreconnected_Iic.image _ (by fun_prop)) ?_ ?_ (x := value G.start) ⟨0, self_mem_Iic, by simp⟩ ?_
    · rintro _ ⟨t, ht, rfl⟩; exact off0 _ (left_off t ht 0 (Or.inl rfl))
    · rintro _ ⟨t, ht, rfl⟩; exact left_off t ht 1 (Or.inr rfl)
    · have : value G.start = value (B.run 0) := by
        rw [Gstart, show B.run 0 = B.start from rfl, hB.2.1]
      rw [this]
      exact clB 0 ⟨le_rfl, T0.le⟩
  have endβ : value β.finish ∈ Z := βZ ⟨1, one, rfl⟩
  have right_off : ∀ t : ℝ, 0 ≤ t → ∀ j : ℤ, value β.finish + (t : ℂ) ∉ range (tr j F) := by
    intro t ht j
    rcases ht.lt_or_eq with t0 | t0
    swap
    · rw [← t0, Complex.ofReal_zero, add_zero]
      exact βoff 1 one j
    have re : (value β.finish + (t : ℂ)).re = I.modulus + t := by rw [Complex.add_re, βend, Complex.ofReal_re]
    have im : (value β.finish + (t : ℂ)).im = (value β.finish).im := by
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
    refine not_mem_line hM L0 j _ (fun h => ?_) (fun s hs' e1 => ?_) (fun _ e1 => ?_)
    · rw [re] at h
      linarith
    · have r1 := congrArg Complex.re e1
      rw [re, deck_re] at r1
      linarith [(L0.mid s hs').2]
    · rw [im] at e1
      have v : value β.finish = deck j (value (G0.run 1)) := by
        refine Complex.ext ?_ ?_
        · rw [deck_re, βend]; exact L0.finish.symm
        · rw [deck_im]; exact e1
      refine Set.disjoint_left.1 (dis j) (mem_image_of_mem _ one) ?_
      rw [trace_liftShift G0 L0.fin j]
      exact ⟨1, one, by
        show pt (deck j (value (G0.run 1))) = β.run 1
        rw [← v]; exact (βfin 1 one).symm⟩
  have SR : (fun t : ℝ => value β.finish + (t : ℂ)) '' Ici 0 ⊆ Z := by
    refine in_gap F0 F1 (isPreconnected_Ici.image _ (by fun_prop)) ?_ ?_ (x := value β.finish) ⟨0, self_mem_Ici, by simp⟩
      (subset_closure endβ)
    · rintro _ ⟨t, ht, rfl⟩; exact off0 _ (right_off t ht 0)
    · rintro _ ⟨t, ht, rfl⟩; exact right_off t ht 1
  -- every time of the completed line
  have leftZ : ∀ t : ℝ, t < 0 → H t ∈ Z := fun t ht => by
    rw [hH, pos_neg I G ht]; exact SL ⟨t, ht.le, rfl⟩
  have rightZ : ∀ t : ℝ, 1 < t → H t ∈ Z := fun t ht => by
    rw [hH, pos_far I G ht, Gfin]; exact SR ⟨t - 1, (sub_pos.2 ht).le, rfl⟩
  have midH : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → H t ∈ Sβ ∨ ∃ τ ∈ Icc 0 T, H t = value (B.run τ) := by
    intro t h0 h1
    have tI : t ∈ unitInterval := ⟨h0, h1⟩
    have mem : G.run t ∈ G.trace := mem_image_of_mem _ tI
    rw [Gtr] at mem
    rw [hH, pos_mid I G h0 h1]
    rcases mem with ⟨v, hv, ev⟩ | ⟨u, hu, eu⟩
    · refine Or.inr ⟨T * v, ⟨mul_nonneg T0.le hv.1, mul_le_of_le_one_right T0.le hv.2⟩, ?_⟩
      rw [← ev, run1 v hv]
    · exact Or.inl ⟨u, hu, by show value (β.run u) = value (G.run t); rw [eu]⟩
  have closed : ∀ t : ℝ, H t ∈ closure Z := by
    intro t
    by_cases t0 : t < 0
    · exact subset_closure (leftZ t t0)
    by_cases t1 : 1 < t
    · exact subset_closure (rightZ t t1)
    rcases midH t (not_lt.1 t0) (not_lt.1 t1) with h1 | ⟨τ, hτ, e1⟩
    · exact subset_closure (βZ h1)
    · exact e1 ▸ clB τ hτ
  -- in every time interval the completed line is in the gap
  have inside : ∀ s u : ℝ, s < u → ∃ τ ∈ Icc s u, H τ ∈ Z := by
    intro s u hsu
    by_cases s0 : s < 0
    · exact ⟨s, ⟨le_rfl, hsu.le⟩, leftZ s s0⟩
    by_cases u1 : 1 < u
    · exact ⟨u, ⟨hsu.le, le_rfl⟩, rightZ u u1⟩
    rw [not_lt] at s0 u1
    by_cases hit : ∃ τ ∈ Icc s u, H τ ∈ Sβ
    · obtain ⟨τ, hτ, hS⟩ := hit
      exact ⟨τ, hτ, βZ hS⟩
    set b : unitInterval → ℂ := fun r => value (B.run r) with hb
    have bcont : Continuous b := bc.restrict
    have binj : Function.Injective b := by
      intro x y e1
      refine Subtype.ext (hB.1 x.2 y.2 ?_)
      rw [Bfin x x.2, Bfin y y.2]
      exact congrArg pt e1
    have emb := (bcont.isClosedEmbedding binj).isEmbedding
    have onB : ∀ τ ∈ Icc s u, ∃ x : unitInterval, (x : ℝ) ≤ T ∧ b x = H τ := by
      intro τ hτ
      rcases midH τ (s0.trans hτ.1) (hτ.2.trans u1) with h1 | ⟨x, hx, ex⟩
      · exact absurd ⟨τ, hτ, h1⟩ hit
      · exact ⟨⟨x, hx.1, hx.2.trans TI.2⟩, hx.2, ex.symm⟩
    set S : Set ℂ := H '' Icc s u with hS
    have Sr : S ⊆ range b := by
      rintro _ ⟨τ, hτ, rfl⟩
      obtain ⟨x, -, ex⟩ := onB τ hτ
      exact ⟨x, ex⟩
    have Kc : IsPreconnected (b ⁻¹' S) := by
      rw [← emb.isInducing.isPreconnected_image, image_preimage_eq_of_subset Sr]
      exact isPreconnected_Icc.image _ HP.cont.continuousOn
    have Kr : IsPreconnected ((fun x : unitInterval => (x : ℝ)) '' (b ⁻¹' S)) :=
      Kc.image _ continuous_subtype_val.continuousOn
    obtain ⟨x, xT, ex⟩ := onB s ⟨le_rfl, hsu.le⟩
    obtain ⟨y, yT, ey⟩ := onB u ⟨hsu.le, le_rfl⟩
    have xK : (x : ℝ) ∈ (fun x : unitInterval => (x : ℝ)) '' (b ⁻¹' S) :=
      ⟨x, by show b x ∈ S; rw [ex]; exact ⟨s, ⟨le_rfl, hsu.le⟩, rfl⟩, rfl⟩
    have yK : (y : ℝ) ∈ (fun x : unitInterval => (x : ℝ)) '' (b ⁻¹' S) :=
      ⟨y, by show b y ∈ S; rw [ey]; exact ⟨u, ⟨hsu.le, le_rfl⟩, rfl⟩, rfl⟩
    have ne : (x : ℝ) ≠ y := by
      intro e1
      have : H s = H u := by rw [← ex, ← ey, Subtype.ext e1]
      exact hsu.ne (HP.inj this)
    have sub : Icc (min (x : ℝ) y) (max (x : ℝ) y) ⊆ (fun x : unitInterval => (x : ℝ)) '' (b ⁻¹' S) := by
      rcases le_total (x : ℝ) y with h1 | h1
      · rw [min_eq_left h1, max_eq_right h1]; exact Kr.Icc_subset xK yK
      · rw [min_eq_right h1, max_eq_left h1]; exact Kr.Icc_subset yK xK
    obtain ⟨r, hr, rZ⟩ := thin' _ _ (le_min x.2.1 y.2.1) (min_lt_max.2 ne) (max_le x.2.2 y.2.2)
    obtain ⟨w, wS, ew⟩ := sub ⟨hr.1.le, hr.2.le⟩
    obtain ⟨τ, hτ, eτ⟩ := wS
    refine ⟨τ, hτ, ?_⟩
    have : value (B.run r) = H τ := by
      rw [eτ, ← ew]
    exact this ▸ rZ
  -- the order of the lines
  have HF : range H ⊆ closure (upSet F) := by
    rintro _ ⟨t, rfl⟩
    exact closure_mono inter_subset_left (closed t)
  have HF1 : range H ⊆ closure (downSet (tr 1 F)) := by
    rintro _ ⟨t, rfl⟩
    exact closure_mono inter_subset_right (closed t)
  have low : Below F H := below_of_up F0 HP HF
  have high : Below H (tr 1 F) := below_of_down HP F1 HF1
  have offH : ∀ j : ℤ, ∀ s u : ℝ, s < u →
      (∃ τ ∈ Icc s u, tr j H τ ∉ range (tr j F)) ∧ (∃ τ ∈ Icc s u, tr j H τ ∉ range (tr (j + 1) F)) := by
    intro j s u hsu
    obtain ⟨τ, hτ, zH⟩ := inside s u hsu
    refine ⟨⟨τ, hτ, ?_⟩, ⟨τ, hτ, ?_⟩⟩
    · rintro ⟨x, ex⟩
      have : F x = H τ := deck_inj j ex
      exact (IGBlueprint.Lib.N29_5Fin.range_notMem_sides F0 x).1 (this ▸ zH.1)
    · rintro ⟨x, ex⟩
      rw [← tr_add] at ex
      have : tr 1 F x = H τ := deck_inj j ex
      exact (IGBlueprint.Lib.N29_5Fin.range_notMem_sides F1 x).2 (this ▸ zH.2)
  -- the statement
  have G0cl : G0.trace ⊆ closure I.strip := hG0.2.2.2.2.1.trans (closed_sub hM)
  refine ⟨fun s => ?_, (mk false G0 hG0).2.1 rfl, fun j => ?_⟩
  · cases s
    · exact ⟨hG0.1, hG0.2.1, hG0.2.2.1, G0cl, hG0.2.2.2.1, (mk false G0 hG0).1⟩
    refine ⟨Gs, Gstart, Gedge, Gsub.trans (closed_sub hM), Gfirst, fun j e1 => ?_⟩
    rintro ⟨t, ht, et⟩
    change G.run t = pt (deck j (value (I.start e1))) at et
    have tI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    have re0 : (deck j (value (I.start e1))).re = 0 := by
      rw [deck_re]
      show ((((if e1 then I.force else I.driver) : ℝ) : ℂ) * Complex.I).re = 0
      simp
    have onBase : pt (deck j (value (I.start e1))) ∈ I.base := ⟨_, re0, rfl⟩
    have mem : G.run t ∈ G.trace := mem_image_of_mem _ tI
    rw [Gtr] at mem
    rcases mem with ⟨v, hv, ev⟩ | ⟨u, hu, eu⟩
    · rw [run1 v hv, et] at ev
      have τI : T * v ∈ unitInterval := unitInterval.mul_mem TI hv
      rcases τI.1.lt_or_eq with τ0 | τ0
      swap
      · have : G.run t = G.run 0 := by
          rw [et, ← ev, ← τ0, show B.run 0 = B.start from rfl, hB.2.1, ← Gstart]
          rfl
        exact ht.1.ne' (Gs tI zero this)
      have τT : T * v ≤ T := mul_le_of_le_one_right T0.le hv.2
      rcases τT.lt_or_eq with τ1 | τ1
      · refine off B hB.1 hB.2.2.2.2 (T * v) ⟨τ0, τ1.trans_le TI.2⟩ (deck j (value (I.start e1))).im
          ⟨(j, e1), rfl⟩ ?_
        rw [ev]
        refine congrArg pt (Complex.ext ?_ ?_)
        · rw [re0]; simp
        · simp
      · have : β.run 0 = pt (deck j (value (I.start e1))) := by
          rw [show β.run 0 = β.start from rfl, β0, B1f, ← τ1, ev]
        exact noBase _ (βin 0 ⟨le_rfl, zero_lt_one⟩) (this ▸ onBase)
    · rw [et] at eu
      rcases hu.2.lt_or_eq with u1 | u1
      · exact noBase _ (βin u ⟨hu.1, u1⟩) (eu ▸ onBase)
      · have : β.finish ∈ I.base := by
          rw [show β.finish = β.run 1 from rfl, ← u1, eu]; exact onBase
        obtain ⟨y, hy, ey⟩ := this
        obtain ⟨y', hy', ey'⟩ := βf
        have : y = y' := OnePoint.coe_injective (ey.trans ey'.symm)
        rw [this] at hy
        exact hM.ne (hy.symm.trans hy')
  · have Fj : ProperLine (tr j F) := proper_tr j F0
    have Hj : ProperLine (tr j H) := proper_tr j HP
    have Fk : ProperLine (tr (j + 1) F) := proper_tr (j + 1) F0
    have h2 : Below (tr j H) (tr (j + 1) F) := by
      have := below_tr j high
      rwa [tr_add] at this
    refine ⟨lower_of _ _ Fj Hj (below_tr j low), lower_of _ _ Hj Fk h2, ?_, ?_⟩
    · rintro ⟨s, -, u, -, t, -, v, -, -, htv, e1⟩
      exact no_piece ((I.extendedLine G).translate j) ((I.extendedLine G0).translate j) Hj.cont Fj.cont
        (fun a b hab' => (offH j a b hab').1) t v s u htv e1.symm
    · rintro ⟨s, -, u, -, t, -, v, -, hsu, -, e1⟩
      exact no_piece ((I.extendedLine G).translate j) ((I.extendedLine G0).translate (j + 1)) Hj.cont Fk.cont
        (fun a b hab' => (offH j a b hab').2) s u t v hsu.ne e1

/-! ### `StoppedContinues` from the four statements -/

theorem stoppedContinues_of_four (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hT : ThinStep) (hC : CopyStep) (hMk : MarkStep) (hO : LineOff) : StoppedContinues p :=
  stoppedContinues_of p hL (stoppedMeetsThin_of p hp hL hT hC) (orderedOfStopped_of p hp hL hT hMk hO)

end IGBlueprint.Root79StoppedParts

