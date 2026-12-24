import IGBlueprint.Lib.N14_1FinTrcRfiPth

/-!
# Completions of a record, part 3: the tests of the completed curve

`Ext G U R E`: `E` is a good exterior piece for the record `R` (in the picture of a window). `exists_times`: a curve in the tests passes
the boxes at times `S`, `T`. **`complete`**: a curve in the tests, with new exterior pieces, is again in the tests, has the same
record, and is a simple chord off the same boundary rays.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm oth)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### The half plane in the pictures -/

theorem half_log {p : Sph} : p ∈ half ↔ ∃ ζ : ℂ, 0 < ζ.im ∧ ζ.im < Real.pi ∧ p = logPoint ζ := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz : 0 < z.im := hz
    have h0 : z ≠ 0 := by rintro rfl; simp at hz
    refine ⟨Complex.log z, ?_, ?_, ?_⟩
    · rw [Complex.log_im]
      exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => by
        have := Complex.arg_eq_zero_iff.1 h.symm; linarith [this.2]
    · rw [Complex.log_im]
      exact lt_of_le_of_ne (Complex.arg_le_pi z) fun h => by
        have := (Complex.arg_eq_pi_iff.1 h).2; linarith
    · unfold logPoint; rw [Complex.exp_log h0]
  · rintro ⟨ζ, h0, h1, rfl⟩
    refine N17_2Chart.mem_half.2 ?_
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 h1)

theorem ofP_half {n : ℕ} {e : End} {p : Sph} (hp : p ∈ half) : ofP n e p ∈ half := by
  obtain ⟨ζ, h0, h1, rfl⟩ := half_log.1 hp
  rw [ofP_log]
  exact half_log.2 ⟨_, by rwa [back_im], by rwa [back_im], rfl⟩

theorem half_off (s : Side) {p : Sph} (hp : p ∈ half) : p ∉ s.physicalRay := by
  rintro ⟨x, -, rfl⟩
  have : (0 : ℝ) < ((x : ℝ) : ℂ).im := N17_2Chart.mem_half.1 hp
  simp at this

theorem ofP_zero (n : ℕ) (e : End) : ofP n e (pt 0) = pt 0 ∨ ofP n e (pt 0) = pole := by
  have h0 := toP_ends n
  cases e
  · left; conv_lhs => rw [← h0.1, ofP_toP]
  · right; conv_lhs => rw [← h0.2.2.2, ofP_toP]

theorem ends_off (s : Side) : pt 0 ∉ s.physicalRay ∧ pole ∉ s.physicalRay := by
  constructor
  · rintro ⟨x, hx, e⟩
    have h1 : ((x : ℝ) : ℂ) = 0 := OnePoint.coe_injective e
    have h2 : x = 0 := by exact_mod_cast h1
    subst h2
    have : 0 < s.sign * 0 := hx
    simp at this
  · rintro ⟨x, -, e⟩
    exact OnePoint.coe_ne_infty _ e

/-- The whole trace misses a boundary ray if the open trace does. -/
theorem trace_off {x : Curve} {s : Side} (hc : halfChord x) (h : Disjoint x.openTrace s.physicalRay) :
    Disjoint x.trace s.physicalRay := by
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ hp
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0] at hp; exact (ends_off s).1 (hc.1 ▸ hp)
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1] at hp; exact (ends_off s).2 (hc.2.1 ▸ hp)
  · exact disjoint_left.1 h ⟨t, ⟨h0, h1⟩, rfl⟩ hp

/-! ### Times -/

variable {n : ℕ} {G : End → EndBox} {U : End → Region} {x : Curve}

/-- A path which passes a box has its times. -/
theorem exists_cross {E : EndBox} {W : Region} (hE : E.valid) {F : ℝ → Sph} (hF : Continuous F) (h : Pass E W (seg F 0 1)) :
    ∃ S T, Cross E F S T := by
  have hz := hF.continuousOn (s := I)
  obtain ⟨T, hT, a1, a2, a3⟩ := seg_through hz I0 I1 (w_closed hE)
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have e1 : E.toW (seg F 0 1) = seg F 0 T := a3
  have hTw : F T ∈ E.w := by
    have h1 := h.inn.1
    have e2 : E.fromW (seg F 0 1) = seg F T 1 := by
      unfold EndBox.fromW
      rw [e1]
      have := seg_after hz I0 I1 hT
      simpa using this
    rwa [e2, (seg_ends hz hT I1).1] at h1
  obtain ⟨y, hy, b1, b2, b3⟩ := seg_through hz hT I0 (v_closed hE)
  have hσ : T + (0 - T) * y ∈ Icc 0 T := ⟨by nlinarith [hT.1, hy.2], by nlinarith [hT.1, hy.1]⟩
  have key : ∀ s ∈ I, T + (0 - T) * y < s → s ≤ T → F s ∉ E.v := fun s hs h2 h3 => by
    obtain ⟨u, hu, e, -⟩ := lin_mem (show s ∈ Icc 0 T from ⟨hs.1, h3⟩)
    have := b1 u hu (by
      by_contra h4
      have := not_lt.1 h4
      nlinarith [hT.1])
    rwa [← e] at this
  have hσI : T + (0 - T) * y ∈ I := ⟨hσ.1, hσ.2.trans hT.2⟩
  refine ⟨T + (0 - T) * y, T, hσ.1, hσ.2, hT.2, hTw, fun s hs => a1 s ⟨hs.1, hs.2.le.trans hT.2⟩ hs.2, ?_,
    fun s hs => key s ⟨hσ.1.trans hs.1.le, hs.2.trans hT.2⟩ hs.1 hs.2⟩
  have h1 := h.ext.1
  have e4 : (E.toW (seg F 0 1)).rev.through E.v = seg F T (T + (0 - T) * y) := by rw [e1, seg_rev hz I0 hT, b3]
  have e5 : E.toV (seg F 0 1) = seg F 0 (T + (0 - T) * y) := by
    unfold EndBox.toV EndBox.crossing
    rw [e4, seg_rev hz hT hσI, seg_rev hz hσI hT, e1, seg_rev hz I0 hT, seg_after hz hT I0 hy, seg_rev hz hσI I0]
  rwa [e5, (seg_ends hz I0 hσI).2] at h1

/-- The times of a curve in the tests. -/
structure Times (n : ℕ) (G : End → EndBox) (x : Curve) (S T : End → ℝ) : Prop where
  Spos : ∀ e, 0 < S e
  cr : ∀ e, Cross (G e) (pic n e x) (S e) (T e)
  ord : ∀ e, T e + S (oth e) ≤ 1

theorem exists_times' (hG : ∀ e, (G e).valid) (hA : ∀ e, ∀ p ∈ (G e).area, ¬ high n p) (hU : ∀ e, ∀ p ∈ U e, low n p)
    (hc : x.start = pt 0 ∧ x.finish = pole) (hx : ∀ e, Pass (G e) (U e) (cen n e x)) : ∃ S T, Times n G x S T := by
  have c := N17_2Window.continuous_run x
  have pc : ∀ e, Continuous (pic n e x) := fun e => by rw [pic_eq]; exact picF_cont c
  have e0 : ∀ e, cen n e x = seg (pic n e x) 0 1 := fun e => N14_1FinTrcInn.cen_eq n e x
  have h1 : ∀ e, ∃ S T, Cross (G e) (pic n e x) S T := fun e => exists_cross (hG e) (pc e) (e0 e ▸ hx e)
  choose S T hST using h1
  have p0 : ∀ e, pic n e x 0 = pt 0 := fun e => by
    have h0 := toP_ends n
    rw [pic_eq]
    cases e
    · show toP n .bottom (x.run 0) = _
      rw [show x.run 0 = pt 0 from hc.1]; exact h0.1
    · show toP n .top (x.run (1 - 0)) = _
      rw [sub_zero, show x.run 1 = pole from hc.2]; exact h0.2.2.2
  have hv : ∀ e, pt 0 ∉ (G e).v := fun e hp => by
    have h2 : pt 0 ∈ half := (hG e).2.2 (image_mono (fun _ hz => hz.1) hp)
    have : (0 : ℝ) < (0 : ℂ).im := N17_2Chart.mem_half.1 h2
    simp at this
  refine ⟨S, T, fun e => (hST e).S0.lt_of_ne fun h => hv e ?_, hST, fun e => ?_⟩
  · have := (hST e).v; rwa [← h, p0] at this
  · by_contra hlt
    have hlt := not_le.1 hlt
    have q := hST e
    have q' := hST (oth e)
    have m : (pic n (oth e) x) (1 - T e) ∈ ((G (oth e)).toV (cen n (oth e) x)).trace := by
      rw [e0, (q'.pieces (hG _) (pc _).continuousOn le_rfl q'.S0 q'.T1 le_rfl).2.2.1,
        seg_trace (pc _).continuousOn I0 ⟨q'.S0, q'.ST.trans q'.T1⟩, uIcc_of_le q'.S0]
      exact ⟨_, ⟨by linarith [q.T1], by linarith⟩, rfl⟩
    have h2 := hU _ _ ((hx (oth e)).out m)
    rw [pic_eq, picF_oth, ← pic_eq] at h2
    have h3 := flip_high (n := n) (e := oth e) h2
    rw [oth_oth, ofP_toP, toP_ofP, show 2 * (n : ℝ) - n = n by ring] at h3
    exact hA e _ (image_mono (fun _ hz => hz.1) q.w) h3

theorem exists_times (hG : ∀ e, (G e).valid) (hA : ∀ e, ∀ p ∈ (G e).area, ¬ high n p) (hU : ∀ e, ∀ p ∈ U e, low n p)
    (hc : halfChord x) (hx : ∀ e, Pass (G e) (U e) (cen n e x)) : ∃ S T, Times n G x S T :=
  exists_times' hG hA hU ⟨hc.1, hc.2.1⟩ hx

theorem Times.record (hG : ∀ e, (G e).valid) {S T : End → ℝ} (h : Times n G x S T) (e : End) :
    cen n e (reading n G x) = seg (pic n e x) (S e) (1 - S (oth e)) := by
  refine (N14_1FinTrcInn.reading_seg hG h.cr ?_ (h.ord .bottom)).2 e
  have := h.ord .top; simp only [oth] at this; linarith

/-! ### The completed curve -/

/-- `E` is an exterior piece for the record `R`, in the picture of a window. -/
structure Ext (G : EndBox) (U : Region) (R E : Curve) : Prop where
  simple : E.Simple
  start : E.start = pt 0
  fin : E.finish = R.start
  ext : Disjoint E.trace (G.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2})
  out : E.trace ⊆ U
  w : Disjoint E.trace G.w
  only : ∀ p ∈ E.trace, p ∈ R.trace → p = R.start
  half : E.trace ⊆ insert (pt 0) half

/-- `Ext` without the condition on the half plane. -/
structure Ext0 (G : EndBox) (U : Region) (R E : Curve) : Prop where
  simple : E.Simple
  start : E.start = pt 0
  fin : E.finish = R.start
  ext : Disjoint E.trace (G.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2})
  out : E.trace ⊆ U
  w : Disjoint E.trace G.w
  only : ∀ p ∈ E.trace, p ∈ R.trace → p = R.start

/-- What is known of the completed curve `y`. -/
structure Done (n : ℕ) (G : End → EndBox) (U : End → Region) (x : Curve) (E : End → Curve) (y : Curve) : Prop where
  simple : y.Simple
  chord : halfChord y
  same : reading n G y = reading n G x
  pass : ∀ e, Pass (G e) (U e) (cen n e y)
  pts : ∀ p ∈ y.trace, p ∈ (reading n G x).trace ∨ ∃ e, toP n e p ∈ (E e).trace
  sub : (reading n G x).trace ⊆ x.trace
  off : ∀ s : Side, Disjoint x.openTrace s.physicalRay → Disjoint y.openTrace s.physicalRay
  first : ∀ e, ∃ Z : Curve, (E e).finish = Z.start ∧ cen n e y = (E e).join Z

/-- The same for exterior pieces which may touch the boundary. -/
structure Done0 (n : ℕ) (G : End → EndBox) (U : End → Region) (x : Curve) (E : End → Curve) (y : Curve) : Prop where
  simple : y.Simple
  chord : halfChord y
  same : reading n G y = reading n G x
  pass : ∀ e, Pass (G e) (U e) (cen n e y)
  pts : ∀ p ∈ y.trace, p ∈ (reading n G x).trace ∨ ∃ e, toP n e p ∈ (E e).trace
  sub : (reading n G x).trace ⊆ x.trace
  off : ∀ s : Side, Disjoint x.openTrace s.physicalRay →
    (∀ e, ∀ p ∈ (E e).trace, ofP n e p ∉ s.physicalRay) → Disjoint y.openTrace s.physicalRay
  piece : ∀ e, (G e).toV (cen n e y) = E e
  first : ∀ e, ∃ Z : Curve, (E e).finish = Z.start ∧ cen n e y = (E e).join Z

/-- **A curve in the tests with new exterior pieces**, which may touch the boundary. -/
theorem complete0 (hG : ∀ e, (G e).valid) (hA : ∀ e, ∀ p ∈ (G e).area, ¬ high n p) (hU : ∀ e, ∀ p ∈ U e, low n p)
    (hc : halfChord x) (hs : x.Simple) (hx : ∀ e, Pass (G e) (U e) (cen n e x)) {E : End → Curve}
    (hE : ∀ e, Ext0 (G e) (U e) (cen n e (reading n G x)) (E e)) (ps : ∀ e, ∀ p ∈ (E e).trace, ofP n e p ∈ closure half) :
    Done0 n G U x E (comp n E (reading n G x)) := by
  obtain ⟨S, T, ht⟩ := exists_times hG hA hU hc hx
  have c := N17_2Window.continuous_run x
  have pc : ∀ e, Continuous (pic n e x) := fun e => by rw [pic_eq]; exact picF_cont c
  have oS : ∀ e, S e + S (oth e) ≤ 1 := fun e => by linarith [(ht.cr e).ST, ht.ord e]
  have mS : ∀ e, S e ∈ I := fun e => ⟨(ht.Spos e).le, by linarith [oS e, ht.Spos (oth e)]⟩
  have mS' : ∀ e, 1 - S (oth e) ∈ I := fun e => ⟨by linarith [(mS (oth e)).2], by linarith [ht.Spos (oth e)]⟩
  have rs : ∀ e, (cen n e (reading n G x)).start = pic n e x (S e) := fun e => by
    rw [ht.record hG e]; exact (seg_ends (pc e).continuousOn (mS e) (mS' e)).1
  have rt : ∀ e, (cen n e (reading n G x)).trace = pic n e x '' Icc (S e) (1 - S (oth e)) := fun e => by
    rw [ht.record hG e, seg_trace (pc e).continuousOn (mS e) (mS' e), uIcc_of_le (by linarith [oS e])]
  have pinj : ∀ e, ∀ s ∈ I, ∀ t ∈ I, pic n e x s = pic n e x t → s = t := fun e s hs' t ht' he => by
    rw [pic_eq] at he
    have h1 := congrArg (ofP n e) he
    unfold picF at h1
    rw [ofP_toP, ofP_toP] at h1
    have h2 := hs (N14_1FinTrc.tm_mem e hs') (N14_1FinTrc.tm_mem e ht') h1
    cases e
    · exact h2
    · simp only [tm] at h2; linarith
  have g : GluDat n G x S T E := by
    refine ⟨hG, hA, ht.Spos, ht.cr, ht.ord, hs, fun e => (hE e).simple, fun e => (hE e).fin.trans (rs e),
      fun e p hp => hU e p ((hE e).out hp), fun e => (hE e).w, fun e s hs' hp => ?_⟩
    have h1 := (hE e).only _ hp (by rw [rt]; exact ⟨s, ⟨hs'.1.le, hs'.2⟩, rfl⟩)
    rw [rs] at h1
    have := pinj e s ⟨(mS e).1.trans hs'.1.le, hs'.2.trans (mS' e).2⟩ _ (mS e) h1
    linarith [hs'.1]
  have hy := g.eq
  set F := gpath n x S E with hF
  have Fc : Continuous F := g.cont
  have rsub : (reading n G x).trace ⊆ x.trace := by
    rw [g.read_x, seg_trace c.continuousOn g.mem_b g.mem_t]
    rintro _ ⟨t, h1, rfl⟩
    exact ⟨t, (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset g.mem_b g.mem_t h1, rfl⟩
  have tr : (comp n E (reading n G x)).trace = F '' I := by
    rw [hy, seg_trace Fc.continuousOn I0 I1, uIcc_of_le zero_le_one]
  have b0 : S .bottom ≤ 1 - S .top := by have := oS .bottom; simp only [oth] at this; linarith
  have pts : ∀ p ∈ (comp n E (reading n G x)).trace, p ∈ (reading n G x).trace ∨ ∃ e, toP n e p ∈ (E e).trace := by
    intro p hp
    rw [tr] at hp
    obtain ⟨t, h1, rfl⟩ := hp
    rcases le_total t (S .bottom) with h2 | h2
    · refine Or.inr ⟨.bottom, ?_⟩
      show picF n .bottom F t ∈ _
      rw [g.pic_ext .bottom h2]; exact ⟨_, g.div_mem _ h1.1 h2, rfl⟩
    rcases le_total t (1 - S .top) with h3 | h3
    · refine Or.inl ?_
      rw [hF, g.path_m h2 h3, g.read_x, seg_trace c.continuousOn g.mem_b g.mem_t, uIcc_of_le b0]
      exact ⟨t, ⟨h2, h3⟩, rfl⟩
    · refine Or.inr ⟨.top, ?_⟩
      have : picF n .top F (1 - t) = toP n .top (F t) := by unfold picF; simp only [tm, sub_sub_cancel]
      rw [← this, g.pic_ext .top (by linarith)]
      exact ⟨_, g.div_mem _ (by linarith [h1.2]) (by linarith), rfl⟩
  have pull : ∀ e p, toP n e p ∈ (E e).trace → p = ofP n e (toP n e p) := fun e p _ => (ofP_toP n e p).symm
  have hFs : F 0 = pt 0 := by
    have h1 := g.pic_ext .bottom (mS .bottom).1
    rw [zero_div, show (E .bottom).run 0 = pt 0 from (hE _).start] at h1
    have h2 : toP n .bottom (F 0) = pt 0 := h1
    rw [← ofP_toP n .bottom (F 0), h2]
    conv_lhs => rw [← (toP_ends n).1, ofP_toP]
  have hFf : F 1 = pole := by
    have h1 := g.pic_ext .top (mS .top).1
    rw [zero_div, show (E .top).run 0 = pt 0 from (hE _).start] at h1
    have h2 : toP n .top (F 1) = pt 0 := by
      have : picF n .top F 0 = toP n .top (F 1) := by unfold picF; simp only [tm, sub_zero]
      rw [← this]; exact h1
    rw [← ofP_toP n .top (F 1), h2]
    conv_lhs => rw [← (toP_ends n).2.2.2, ofP_toP]
  have hch : halfChord (comp n E (reading n G x)) := by
    refine ⟨?_, ?_, fun p hp => ?_⟩
    · rw [hy, (seg_ends Fc.continuousOn I0 I1).1]; exact hFs
    · rw [hy, (seg_ends Fc.continuousOn I0 I1).2]; exact hFf
    · rcases pts p hp with h1 | ⟨e, h1⟩
      · exact hc.2.2 (rsub h1)
      · rw [pull e p h1]; exact ps e _ h1
  have cy : ∀ e, cen n e (comp n E (reading n G x)) = seg (picF n e F) 0 1 := fun e => by rw [hy, cen_seg Fc]
  have pF : ∀ e, ContinuousOn (picF n e F) I := fun e => (picF_cont Fc).continuousOn
  have eE : ∀ e, seg (picF n e F) 0 (S e) = E e := fun e => by
    conv_rhs => rw [seg_run (E e)]
    refine N5_2.ofFun_congr fun u hu => ?_
    rw [g.pic_ext e (by nlinarith [hu.2, ht.Spos e])]
    congr 1; have := (ht.Spos e).ne'; field_simp; ring
  refine ⟨?_, hch, ?_, fun e => ?_, pts, rsub, fun s h1 h1' => ?_, fun e => ?_, fun e => ?_⟩
  · rw [hy, seg_all]; exact simple_ofFun Fc.continuousOn g.inj
  · rw [hy, g.read_path, g.read_x]
  · have q := (ht.cr e)
    have mT : T e ∈ I := ⟨q.S0.trans q.ST, q.T1⟩
    have hP := hx e
    rw [N14_1FinTrcInn.cen_eq] at hP
    obtain ⟨-, x2, x3, x4, -⟩ := q.pieces (hG e) (pc e).continuousOn le_rfl q.S0 q.T1 le_rfl
    obtain ⟨-, y2, y3, y4, -⟩ := (g.cross e).pieces (hG e) (pF e) le_rfl q.S0 q.T1 le_rfl
    have o := ht.ord e
    have far : ∀ p ∈ (seg (picF n e F) (T e) 1).trace, p ∈ (seg (pic n e x) (T e) 1).trace ∨ high n p := by
      intro p hp
      rw [seg_trace (pF e) mT I1, uIcc_of_le q.T1] at hp
      obtain ⟨s, h1, rfl⟩ := hp
      rcases le_total s (1 - S (oth e)) with h2 | h2
      · left
        rw [g.pic_mid e (q.ST.trans h1.1) h2, seg_trace (pc e).continuousOn mT I1, uIcc_of_le q.T1]
        exact ⟨s, h1, rfl⟩
      · exact Or.inr (g.pic_far e h2 h1.2)
    have hin := hP.inn
    have hoff := hP.off
    rw [x4] at hin hoff
    rw [cy]
    refine hP.of_cross ?_ ?_ ?_ ?_ ?_
    · rw [y2, x2]
      exact N5_2.ofFun_congr fun u hu => g.pic_mid e (by nlinarith [hu.1, q.ST]) (by nlinarith [hu.2, q.ST])
    · rw [y3, eE]
      refine ⟨?_, (hE e).ext⟩
      rw [(hE e).fin, rs]; exact q.v
    · rw [y3, eE]; exact (hE e).out
    · rw [y4]
      refine ⟨?_, disjoint_left.2 fun p hp hp' => ?_⟩
      · rw [(seg_ends (pF e) mT I1).1]; exact (g.cross e).w
      · rcases far p hp with h1 | h1
        · exact disjoint_left.1 hin.2 h1 hp'
        · exact hA e p (image_mono (fun _ hz => hz.1) hp') h1
    · rw [y4]
      refine disjoint_left.2 fun p hp hp' => ?_
      rcases far p hp with h1 | h1
      · exact disjoint_left.1 hoff h1 hp'
      · exact hA e p (image_mono (fun _ hz => hz.1) hp') h1
  · have h2 := trace_off hc h1
    refine disjoint_left.2 fun p hp hp' => ?_
    rcases pts p (image_mono Ioo_subset_Icc_self hp) with h3 | ⟨e, h3⟩
    · exact disjoint_left.1 h2 (rsub h3) hp'
    · rw [pull e p h3] at hp'; exact h1' e _ h3 hp'
  · rw [cy, ((g.cross e).pieces (hG e) (pF e) le_rfl (ht.Spos e).le (ht.cr e).T1 le_rfl).2.2.1, eE]
  · refine ⟨seg (picF n e F) (S e) 1, ?_, ?_⟩
    · rw [(seg_ends (pF e) (mS e) I1).1, ← eE e, (seg_ends (pF e) I0 (mS e)).2]
    · rw [cy]
      conv_rhs => rw [← eE e]
      exact (seg_join (pF e) I0 I1 (mS e) (by ring)).symm

/-- **A curve in the tests with new exterior pieces.** -/
theorem complete (hG : ∀ e, (G e).valid) (hA : ∀ e, ∀ p ∈ (G e).area, ¬ high n p) (hU : ∀ e, ∀ p ∈ U e, low n p)
    (hc : halfChord x) (hs : x.Simple) (hx : ∀ e, Pass (G e) (U e) (cen n e x)) {E : End → Curve}
    (hE : ∀ e, Ext (G e) (U e) (cen n e (reading n G x)) (E e)) : Done n G U x E (comp n E (reading n G x)) := by
  have ps : ∀ e, ∀ p ∈ (E e).trace, ofP n e p ∈ closure half := fun e p hp => by
    rcases (hE e).half hp with rfl | h1
    · have h2 : pt 0 ∈ closure half := hc.1 ▸ hc.2.2 ⟨0, I0, rfl⟩
      have h3 : pole ∈ closure half := hc.2.1 ▸ hc.2.2 ⟨1, I1, rfl⟩
      rcases ofP_zero n e with h | h <;> rw [h] <;> assumption
    · exact subset_closure (ofP_half h1)
  have d := complete0 hG hA hU hc hs hx (fun e => ⟨(hE e).simple, (hE e).start, (hE e).fin, (hE e).ext, (hE e).out, (hE e).w,
    (hE e).only⟩) ps
  refine ⟨d.simple, d.chord, d.same, d.pass, d.pts, d.sub, fun s h1 => d.off s h1 fun e p hp hp' => ?_, d.first⟩
  rcases (hE e).half hp with rfl | h4
  · rcases ofP_zero n e with h | h <;> rw [h] at hp'
    · exact (ends_off s).1 hp'
    · exact (ends_off s).2 hp'
  · exact half_off s (ofP_half h4) hp'

end IGBlueprint.Lib.N14_1FinTrc
