import IGBlueprint.Lib.S2_N11_4Models
import IGBlueprint.Lib.N11_3FinMea
import IGBlueprint.Lib.N11_3FinArr
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N42_1FinOrder
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N11_1FinFinA

/-! # Node 11.4: the arc test of the labels

`checkArc e L K`: the part up to the first hit of `20L` lies in `K`, and no return at the levels `4L`, `7L`, `16L`.
It is measurable, a label with this test and thin tubes near the center is local (`OrderedMatch` on the levels
`40L`), it has the margins, and its central part starts in `K`. -/

set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_1FinFin

local notation "I" => unitInterval

/-- The arc test of every label. -/
def checkArc (e : End) (L : ℝ) (K : Set Curve) : Set Curve :=
  {x | x.through (e.near (-(20 * L)))ᶜ ∈ K ∧
    ∀ h ∈ ({4, 7, 16} : Set ℝ), ∀ s : Side, noReturn (s.sign * (h * L)) (L / 10) (x.map e.turn)}

/-! ### The levels -/

theorem high_low {h h' : ℝ} (hh : h' ≤ h) {p : Sph} (h1 : high h p) : ¬ low h' p := by
  rintro (h2 | ⟨h2, h3⟩)
  · rcases h1 with h1 | ⟨h1, -⟩
    · rw [h1] at h2
      exact OnePoint.infty_ne_coe _ h2
    · exact h1 h2
  · rcases h1 with h1 | ⟨-, h1⟩
    · exact h2 h1
    · linarith

theorem not_low_high {h h' : ℝ} (hh : h' < h) {p : Sph} (h1 : ¬ low h p) : high h' p := by
  by_cases hp : p = pole
  · exact Or.inl hp
  refine Or.inr ⟨fun h0 => h1 (Or.inl h0), ?_⟩
  by_contra h2
  exact h1 (Or.inr ⟨hp, lt_of_le_of_lt (not_lt.1 h2) hh⟩)

theorem near_mono (e : End) {a b : ℝ} (h : a ≤ b) : e.near b ⊆ e.near a := by
  rintro z (h0 | ⟨h0, h1⟩)
  · exact Or.inl h0
  · exact Or.inr ⟨h0, h1.trans_le (neg_le_neg h)⟩

/-- The band of the box lies within every level beyond it, at both ends. -/
theorem band_near (e : End) {r M : ℝ} (hr : r < M) {p : Sph} (hp : p ∈ band 0 r) :
    p ∈ e.near (-M) := by
  obtain ⟨h1, h2⟩ := hp
  rw [zero_add] at h1
  rw [zero_sub] at h2
  have h0 : p ≠ pt 0 := fun h => h2 (Or.inl h)
  have hpl : p ≠ pole := fun h => h1 (Or.inl h)
  have up : level p ≤ r := not_lt.1 fun h => h1 (Or.inr ⟨h0, h⟩)
  have dn : -r ≤ level p := not_lt.1 fun h => h2 (Or.inr ⟨hpl, h⟩)
  show low (- -M) (e.turn p)
  rw [neg_neg]
  cases e
  · rw [turn_bottom]
    exact Or.inr ⟨hpl, up.trans_lt hr⟩
  · rw [turn_top]
    obtain ⟨z, rfl⟩ : ∃ z, p = pt z := by
      induction p using OnePoint.rec with
      | infty => exact absurd rfl hpl
      | coe z => exact ⟨z, rfl⟩
    have z0 : z ≠ 0 := fun h => h0 (by rw [h])
    rw [exch_pt z0]
    refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
    have e1 : level (pt (-z⁻¹)) = -level (pt z) := by
      show Real.log ‖-z⁻¹‖ = -Real.log ‖z‖
      rw [norm_neg, norm_inv, Real.log_inv]
    rw [e1]
    linarith

/-! ### No return, read on any clock -/

theorem noReturn_iff {G : ℝ → Sph} (hG : ContinuousOn G I) {a d : ℝ} (hd : 0 ≤ d) :
    noReturn a d (Curve.ofFun G) ↔
      ∀ u ∈ I, ∀ v ∈ I, u ≤ v → high (a + d) (G u) → ¬ low (a - d) (G v) := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := clock_exists hG
  constructor
  · intro h u hu v hv huv hh hl
    rcases (h1 hu hv huv).eq_or_lt with heq | hlt
    · have : G u = G v := by rw [← h6 u hu, ← h6 v hv, heq]
      exact high_low (by linarith) hh (this ▸ hl)
    · exact h (φ u) (φ v) (h3 hu).1 hlt (h3 hv).2 (by rwa [h6 u hu]) (by rwa [h6 v hv])
  · intro h s t hs hst ht hh hl
    obtain ⟨u, hu, rfl⟩ := h5 s ⟨hs, hst.le.trans ht⟩
    obtain ⟨v, hv, rfl⟩ := h5 t ⟨hs.trans hst.le, ht⟩
    have huv : u ≤ v := le_of_lt (not_le.1 fun c => absurd (h1 hv hu c) (not_le.2 hst))
    exact h u hu v hv huv (h6 u hu ▸ hh) (h6 v hv ▸ hl)

/-! ### The cuts of a path in the box -/

variable {E : EndBox} {F G : ℝ → Sph} {T σ : ℝ}

/-- `T` is the first time in `w`, `σ` the last time in `v` before it, on the clock of `F`. -/
structure Times (E : EndBox) (F : ℝ → Sph) (T σ : ℝ) : Prop where
  T_mem : T ∈ I
  σ0 : 0 ≤ σ
  σT : σ ≤ T
  atT : F T ∈ E.w
  atσ : F σ ∈ E.v
  w_off : ∀ s ∈ I, s < T → F s ∉ E.w
  v_off : ∀ s ∈ I, σ < s → s ≤ T → F s ∉ E.v

theorem Times.σ_mem (h : Times E F T σ) : σ ∈ I := ⟨h.σ0, h.σT.trans h.T_mem.2⟩

theorem cuts (hE : E.valid) (hF : ContinuousOn F I) (h : Times E F T σ) :
    E.toW (seg F 0 1) = seg F 0 T ∧ E.crossing (seg F 0 1) = seg F σ T ∧
      E.toV (seg F 0 1) = seg F 0 σ ∧ E.fromW (seg F 0 1) = seg F T 1 ∧
      E.fromV (seg F 0 1) = seg F σ 1 := by
  have hT := h.T_mem
  have hσ := h.σ_mem
  have h1 : E.toW (seg F 0 1) = seg F 0 T := by
    have := seg_through_eq hF I0 I1 (w_closed hE) (x := T) hT
      (fun y hy hyT => by simpa using h.w_off y hy hyT) (by simpa using h.atT)
    simpa [EndBox.toW] using this
  have hT0 : 0 < T := by
    rcases hT.1.eq_or_lt with h0 | h0
    · have e : σ = T := le_antisymm h.σT (h0 ▸ h.σ0)
      exact absurd h.atT (disjoint_left.1 (vw_disjoint hE) (e ▸ h.atσ))
    · exact h0
  set x := (T - σ) / T with hx
  have hxI : x ∈ I := ⟨div_nonneg (sub_nonneg.2 h.σT) hT0.le, (div_le_one hT0).2 (by linarith [h.σ0])⟩
  have ex : T + (0 - T) * x = σ := by
    rw [hx]
    field_simp
    ring
  have h2 : (seg F T 0).through E.v = seg F T σ := by
    have := seg_through_eq hF hT I0 (v_closed hE) (x := x) hxI (fun y hy hyx => by
      have m := mid_mem hT I0 hy
      refine h.v_off _ m ?_ (by nlinarith [hy.1])
      rw [← ex]
      nlinarith) (by rw [ex]; exact h.atσ)
    rwa [ex] at this
  have h3 : E.crossing (seg F 0 1) = seg F σ T := by
    unfold EndBox.crossing
    rw [h1, seg_rev hF I0 hT, h2, seg_rev hF hT hσ]
  have h4 : E.toV (seg F 0 1) = seg F 0 σ := by
    unfold EndBox.toV
    rw [h3, h1, seg_rev hF I0 hT, seg_rev hF hσ hT]
    have e := seg_after hF hT I0 hxI
    rw [ex] at e
    rw [e, seg_rev hF hσ I0]
  have h5 : ∀ y ∈ I, (seg F 0 1).after (seg F 0 y) = seg F y 1 := fun y hy => by
    have := seg_after hF I0 I1 hy
    simpa using this
  refine ⟨h1, h3, h4, ?_, ?_⟩
  · unfold EndBox.fromW
    rw [h1, h5 T hT]
  · unfold EndBox.fromV
    rw [h4, h5 σ hσ]

/-- A path whose crossing goes across the box has these times. -/
theorem times_of_across (hE : E.valid) (hF : ContinuousOn F I)
    (h : E.across (E.crossing (seg F 0 1))) : ∃ T σ, Times E F T σ := by
  obtain ⟨T, hT, a1, -, a3⟩ := seg_through hF I0 I1 (w_closed hE)
  simp only [sub_zero, one_mul, zero_add] at a1 a3
  have h1 : E.toW (seg F 0 1) = seg F 0 T := a3
  obtain ⟨x, hx, b1, -, b3⟩ := seg_through hF hT I0 (v_closed hE)
  have hσ : T + (0 - T) * x ∈ Icc 0 T := ⟨by nlinarith [hT.1, hx.2], by nlinarith [hT.1, hx.1]⟩
  have hσI : T + (0 - T) * x ∈ I := ⟨hσ.1, hσ.2.trans hT.2⟩
  have h3 : E.crossing (seg F 0 1) = seg F (T + (0 - T) * x) T := by
    unfold EndBox.crossing
    rw [h1, seg_rev hF I0 hT, b3, seg_rev hF hT hσI]
  rw [h3] at h
  obtain ⟨-, hs, hf, -⟩ := h
  rw [(seg_ends hF hσI hT).1] at hs
  rw [(seg_ends hF hσI hT).2] at hf
  refine ⟨T, _, hT, hσ.1, hσ.2, hf, hs, a1, fun s hs' h2 h4 => ?_⟩
  have hT0 : 0 < T := by
    rcases hT.1.eq_or_lt with h0 | h0
    · rw [← h0] at h2 h4
      linarith
    · exact h0
  have e : s = T + (0 - T) * ((T - s) / T) := by
    field_simp
    ring
  have := b1 ((T - s) / T) ⟨div_nonneg (sub_nonneg.2 h4) hT0.le, (div_le_one hT0).2 (by linarith [hs'.1])⟩
    (by rw [div_lt_iff₀ hT0]; nlinarith)
  rwa [← e] at this

/-! ### Locality -/

theorem follows_trace {T : Tube} {c : Curve} (h : T.follows c) {p : Sph} (hp : p ∈ c.trace) :
    ∃ i < T.n, p ∈ T.patch i := by
  obtain ⟨a, ⟨a0, a1, amono⟩, hsub⟩ := h
  obtain ⟨t, ht, rfl⟩ := hp
  have key : ∀ n ≤ T.n, ∀ s ∈ Icc (0 : ℝ) (a n), 0 < n → ∃ i < n, s ∈ Icc (a i) (a (i + 1)) := by
    intro n
    induction n with
    | zero => exact fun _ s _ h => absurd h (lt_irrefl 0)
    | succ n ih =>
      intro hn s hs _
      by_cases hsn : s ≤ a n ∧ 0 < n
      · obtain ⟨i, hi, h⟩ := ih (by omega) s ⟨hs.1, hsn.1⟩ hsn.2
        exact ⟨i, by omega, h⟩
      refine ⟨n, by omega, ?_, hs.2⟩
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, a0]
        exact hs.1
      · exact le_of_lt (not_le.1 fun h => hsn ⟨h, h0⟩)
  have hn : 0 < T.n := by
    rcases Nat.eq_zero_or_pos T.n with h0 | h0
    · rw [h0] at a1
      linarith
    · exact h0
  obtain ⟨i, hi, h⟩ := key T.n le_rfl t (by rw [a1]; exact ht) hn
  have mono : ∀ j k, j ≤ k → k ≤ T.n → a j ≤ a k := by
    intro j k hjk
    induction hjk with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun hk => (ih (by omega)).trans (amono _ (by omega))
  have m : ∀ j ≤ T.n, a j ∈ I := fun j hj =>
    ⟨a0 ▸ mono 0 j (Nat.zero_le _) hj, a1 ▸ mono j T.n hj le_rfl⟩
  refine ⟨i, hi, hsub i hi ?_⟩
  show c.run t ∈ (seg c.run (a i) (a (i + 1))).trace
  rw [seg_trace (N11_3Fin.run_cont c) (m i hi.le) (m (i + 1) hi)]
  exact ⟨t, Icc_subset_uIcc h, rfl⟩

/-- **The uses of a label pass to every path which agrees with `F` within the levels `40L`.** -/
theorem uses_transfer {A : ArcLabel} {e : End} {L : ℝ} {K : Set Curve} (hL : 0 < L)
    (hc : A.checkArc = checkArc e L K) (hB : A.B.valid) (ha : A.B.area ⊆ band 0 (L / 2)) {tube : Tube}
    (hn : ∀ k < tube.n, tube.patch k ∩ closure half ⊆ e.near (-L))
    (hF : ContinuousOn F I) (hG : ContinuousOn G I) (hFh : MapsTo F I (closure half))
    (hm : ∀ y ∈ I, F y ∈ e.near (-40 * L) ∨ G y ∈ e.near (-40 * L) → F y = G y)
    (h1 : A.B.passes (seg F 0 1)) (h2 : A.B.fromV (seg F 0 1) ∈ A.checkArc)
    (h3 : tube.follows (A.B.toV (seg F 0 1)).rev) :
    A.B.passes (seg G 0 1) ∧ A.B.fromV (seg G 0 1) ∈ A.checkArc ∧
      tube.follows (A.B.toV (seg G 0 1)).rev := by
  set Z := e.near (-40 * L) with hZ
  have m40 : (-40 : ℝ) * L = -(40 * L) := by ring
  have inZ : ∀ y ∈ I, F y ∈ Z → G y = F y := fun y hy h => (hm y hy (Or.inl h)).symm
  have areaZ : A.B.area ⊆ Z := fun p hp => by
    rw [hZ, m40]
    exact band_near e (by linarith) (ha hp)
  have nearZ : e.near (-L) ⊆ Z := near_mono e (by linarith)
  have hE := hB
  obtain ⟨hext, hacr, hcen, hdisj⟩ := h1
  obtain ⟨T, σ, ht⟩ := times_of_across hE hF hacr
  have hT := ht.T_mem
  have hσ := ht.σ_mem
  obtain ⟨c1, c2, c3, c4, c5⟩ := cuts hE hF ht
  rw [c3] at hext h3
  rw [c2] at hacr
  rw [c4] at hcen hdisj
  rw [c5] at h2
  -- before `σ` the path follows the tube
  have early : ∀ y ∈ Icc (0 : ℝ) σ, G y = F y := by
    intro y hy
    have yI : y ∈ I := ⟨hy.1, hy.2.trans hσ.2⟩
    have mem : F y ∈ (seg F 0 σ).rev.trace := by
      rw [seg_rev hF I0 hσ, seg_trace hF hσ I0]
      exact ⟨y, Icc_subset_uIcc' hy, rfl⟩
    obtain ⟨i, hi, hp⟩ := follows_trace h3 mem
    exact inZ y yI (nearZ (hn i hi ⟨hp, hFh yI⟩))
  -- the crossing is in the box
  have mid : ∀ y ∈ Icc σ T, G y = F y := by
    intro y hy
    have yI : y ∈ I := ⟨ht.σ0.trans hy.1, hy.2.trans hT.2⟩
    have mem : F y ∈ (seg F σ T).trace := by
      rw [seg_trace hF hσ hT]
      exact ⟨y, Icc_subset_uIcc hy, rfl⟩
    obtain ⟨z, hz, e1⟩ := hacr.2.2.2.1 mem
    exact inZ y yI (areaZ ⟨z, hz.1.1, e1⟩)
  have upto : ∀ y ∈ Icc (0 : ℝ) T, G y = F y := fun y hy => by
    rcases le_total y σ with h | h
    · exact early y ⟨hy.1, h⟩
    · exact mid y ⟨h, hy.2⟩
  have tG : Times A.B G T σ := by
    refine ⟨hT, ht.σ0, ht.σT, ?_, ?_, fun s hs hsT => ?_, fun s hs h1 h2 => ?_⟩
    · rw [upto T ⟨hT.1, le_rfl⟩]
      exact ht.atT
    · rw [upto σ ⟨ht.σ0, ht.σT⟩]
      exact ht.atσ
    · rw [upto s ⟨hs.1, hsT.le⟩]
      exact ht.w_off s hs hsT
    · rw [upto s ⟨hs.1, h2⟩]
      exact ht.v_off s hs h1 h2
  obtain ⟨-, d2, d3, d4, d5⟩ := cuts hE hG tG
  have eqV : seg G 0 σ = seg F 0 σ := by
    refine N15_6P.ofFun_congr fun x hx => ?_
    have m := mid_mem I0 hσ hx
    refine early _ ⟨by nlinarith [ht.σ0, hx.1], by nlinarith [ht.σ0, hx.2]⟩
  have eqC : seg G σ T = seg F σ T := by
    refine N15_6P.ofFun_congr fun x hx => ?_
    exact mid _ ⟨by nlinarith [ht.σT, hx.1], by nlinarith [ht.σT, hx.2]⟩
  -- the central part misses the parts of the box it missed before
  have miss : ∀ S : Set Sph, S ⊆ A.B.area → Disjoint (seg F T 1).trace S →
      Disjoint (seg G T 1).trace S := by
    intro S hS h
    rw [seg_trace hF hT I1] at h
    rw [seg_trace hG hT I1]
    rw [disjoint_left] at h ⊢
    rintro _ ⟨y, hy, rfl⟩ hyS
    have yI : y ∈ I := by
      rw [uIcc_of_le hT.2] at hy
      exact ⟨hT.1.trans hy.1, hy.2⟩
    have e1 : F y = G y := hm y yI (Or.inr (areaZ (hS hyS)))
    exact h ⟨y, hy, e1⟩ hyS
  have sub : ∀ Q : Set ℂ, A.B.F '' {z ∈ EndBox.frame | Q z} ⊆ A.B.area := fun Q =>
    image_mono fun _ h => h.1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [d3, eqV]
    exact hext
  · rw [d2, eqC]
    exact hacr
  · rw [d4]
    refine ⟨?_, miss _ (sub _) hcen.2⟩
    have := hcen.1
    rw [(seg_ends hF hT I1).1] at this
    rw [(seg_ends hG hT I1).1, upto T ⟨hT.1, le_rfl⟩]
    exact this
  · rw [d4]
    exact miss _ (sub _) hdisj
  · rw [d5, hc]
    rw [hc] at h2
    obtain ⟨k1, k2⟩ := h2
    constructor
    · -- the initial part
      have hA : IsClosed (e.near (-(20 * L)))ᶜ := (N10_9Fin.isOpen_near e _).isClosed_compl
      obtain ⟨x, hx, b1, b2, b3⟩ := seg_through hF hσ I1 hA
      have inside : ∀ y ∈ I, y < x → F (σ + (1 - σ) * y) ∈ e.near (-(20 * L)) := fun y hy h =>
        not_not.1 (b1 y hy h)
      have closer : ∀ p ∈ closure (e.near (-(20 * L))), p ∈ Z := by
        intro p hp
        have open' : IsOpen {q : Sph | high (20 * L) (e.turn q)} :=
          (N14_1.isOpen_high _).preimage (turn_cont e)
        have dis : Disjoint (e.near (-(20 * L))) {q : Sph | high (20 * L) (e.turn q)} := by
          refine disjoint_left.2 fun q h1 h2 => ?_
          have h1' : low (- -(20 * L)) (e.turn q) := h1
          rw [neg_neg] at h1'
          exact high_low le_rfl h2 h1'
        have nh : ¬ high (20 * L) (e.turn p) := fun h =>
          disjoint_left.1 (dis.closure_left open') hp h
        rw [hZ, m40]
        show low (- -(40 * L)) (e.turn p)
        rw [neg_neg]
        by_contra h
        exact nh (not_low_high (by linarith) h)
      have pre : ∀ y ∈ Icc (0 : ℝ) x, G (σ + (1 - σ) * y) = F (σ + (1 - σ) * y) := by
        intro y hy
        have yI : y ∈ I := ⟨hy.1, hy.2.trans hx.2⟩
        have m := mid_mem hσ I1 yI
        refine inZ _ m ?_
        rcases hy.2.eq_or_lt with h | h
        swap
        · exact hZ ▸ near_mono e (by linarith : -40 * L ≤ -(20 * L)) (inside y yI h)
        rcases hy.1.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, add_zero]
          exact areaZ (image_mono (fun _ h => h.1) ht.atσ)
        refine closer _ ?_
        have cont : ContinuousOn (fun y => F (σ + (1 - σ) * y)) I := seg_cont hF hσ I1
        have sub' : Ico 0 y ⊆ I := fun z hz => ⟨hz.1, hz.2.le.trans yI.2⟩
        have hcl : y ∈ closure (Ico 0 y) := by
          rw [closure_Ico h0.ne]
          exact ⟨h0.le, le_rfl⟩
        refine ((cont y yI).mono sub').mem_closure hcl fun z hz => ?_
        exact inside z (sub' hz) (hz.2.trans_le h.le)
      have same : seg G σ (σ + (1 - σ) * x) = seg F σ (σ + (1 - σ) * x) := by
        refine N15_6P.ofFun_congr fun u hu => ?_
        have := pre (x * u) ⟨mul_nonneg hx.1 hu.1, mul_le_of_le_one_right hx.1 hu.2⟩
        have e1 : σ + (σ + (1 - σ) * x - σ) * u = σ + (1 - σ) * (x * u) := by ring
        rw [e1]
        exact this
      have goal : (seg G σ 1).through (e.near (-(20 * L)))ᶜ =
          (seg F σ 1).through (e.near (-(20 * L)))ᶜ := by
        rcases hx.2.lt_or_eq with hx1 | hx1
        · rw [b3, ← same]
          refine seg_through_eq hG hσ I1 hA hx (fun y hy h => ?_) ?_
          · rw [pre y ⟨hy.1, h.le⟩]
            exact b1 y hy h
          · rw [pre x ⟨hx.1, le_rfl⟩]
            exact b2 hx1
        · congr 1
          refine N15_6P.ofFun_congr fun u hu => ?_
          exact pre u ⟨hu.1, hx1 ▸ hu.2⟩
      rw [goal]
      exact k1
    · -- no return
      intro h hh s
      have d0 : (0 : ℝ) ≤ L / 10 := by linarith
      have bound : |s.sign * (h * L)| ≤ 16 * L := by
        have h16 : 0 ≤ h ∧ h ≤ 16 := by
          simp only [mem_insert_iff, mem_singleton_iff] at hh
          rcases hh with rfl | rfl | rfl <;> norm_num
        have s1 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
        rw [abs_mul, s1, one_mul, abs_of_nonneg (mul_nonneg h16.1 hL.le)]
        exact mul_le_mul_of_nonneg_right h16.2 hL.le
      obtain ⟨lo, hi⟩ := abs_le.1 bound
      set a := s.sign * (h * L) with haa
      have mp : ∀ H : ℝ → Sph, ContinuousOn H I →
          (seg H σ 1).map e.turn = Curve.ofFun fun u => e.turn (H (σ + (1 - σ) * u)) := fun H hH =>
        map_path (seg_cont hH hσ I1) (turn_cont e).continuousOn
      have cont : ∀ H : ℝ → Sph, ContinuousOn H I →
          ContinuousOn (fun u => e.turn (H (σ + (1 - σ) * u))) I := fun H hH =>
        (turn_cont e).comp_continuousOn (seg_cont hH hσ I1)
      have old := k2 h hh s
      rw [← haa, mp F hF, noReturn_iff (cont F hF) d0] at old
      rw [mp G hG, noReturn_iff (cont G hG) d0]
      intro u hu v hv huv hhi hlo
      have mu := mid_mem hσ I1 hu
      have mv := mid_mem hσ I1 hv
      have Zdef : ∀ q, q ∈ Z ↔ low (40 * L) (e.turn q) := fun q => by
        rw [hZ, m40]
        show low (- -(40 * L)) (e.turn q) ↔ _
        rw [neg_neg]
      have low40 : ∀ q : Sph, low (a - L / 10) q → low (40 * L) q := by
        rintro q (h0 | ⟨h0, h1⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨h0, by linarith⟩
      have ev : F (σ + (1 - σ) * v) = G (σ + (1 - σ) * v) :=
        hm _ mv (Or.inr ((Zdef _).2 (low40 _ hlo)))
      have hiF : high (a + L / 10) (e.turn (F (σ + (1 - σ) * u))) := by
        by_cases hz : G (σ + (1 - σ) * u) ∈ Z
        · rw [hm _ mu (Or.inr hz)]
          exact hhi
        · have nz : F (σ + (1 - σ) * u) ∉ Z := fun c => hz (by rw [← hm _ mu (Or.inl c)]; exact c)
          exact not_low_high (by linarith) fun c => nz ((Zdef _).2 c)
      exact old u hu v hv huv hiF (ev ▸ hlo)
  · rw [d3, eqV]
    exact h3

/-! ### Measurability -/

theorem meas_meets {U : Set Sph} (hU : IsOpen U) : MeasurableSet {c : Curve | ¬ Disjoint c.trace U} := by
  have : {c : Curve | ¬ Disjoint c.trace U} = {c : Curve | c.trace ⊆ Uᶜ}ᶜ := by
    ext c
    simp [subset_compl_iff_disjoint_right]
  rw [this]
  exact (N11_1Rep.meas_sub hU.isClosed_compl).compl

theorem meas_noReturn {a d : ℝ} (hd : 0 ≤ d) : MeasurableSet {c : Curve | noReturn a d c} := by
  have part : ∀ x y : ℝ, Measurable fun c : Curve => c.part x y := fun x y =>
    N17_2Step.measurable_part measurable_const measurable_const
  have e : {c : Curve | noReturn a d c} = ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ I,
      ((fun c : Curve => c.part 0 q) ⁻¹' {c | ¬ Disjoint c.trace {p | high (a + d) p}} ∩
        (fun c : Curve => c.part q 1) ⁻¹' {c | ¬ Disjoint c.trace {p | low (a - d) p}})ᶜ := by
    ext c
    have tr : ∀ x ∈ I, ∀ y ∈ I, (c.part x y).trace = c.run '' uIcc x y := fun x hx y hy =>
      seg_trace (N11_3Fin.run_cont c) hx hy
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff, mem_preimage, not_and, not_not]
    constructor
    · intro h q hq h1
      rw [tr 0 I0 q hq, uIcc_of_le hq.1, not_disjoint_iff] at h1
      obtain ⟨_, ⟨u, hu, rfl⟩, hh⟩ := h1
      rw [tr q hq 1 I1, uIcc_of_le hq.2, disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ hl
      rcases (hu.2.trans hv.1).eq_or_lt with huv | huv
      · exact high_low (by linarith) hh (huv ▸ hl)
      · exact h u v hu.1 huv hv.2 hh hl
    · intro h u v hu huv hv hh hl
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn huv
      have hq : (q : ℝ) ∈ I := ⟨hu.trans q1.le, q2.le.trans hv⟩
      have h1 : ¬ Disjoint (c.part 0 q).trace {p | high (a + d) p} := by
        rw [tr 0 I0 q hq, uIcc_of_le hq.1, not_disjoint_iff]
        exact ⟨_, ⟨u, ⟨hu, q1.le⟩, rfl⟩, hh⟩
      have h2 := h q hq h1
      rw [tr q hq 1 I1, uIcc_of_le hq.2] at h2
      exact disjoint_left.1 h2 ⟨v, ⟨q2.le, hv⟩, rfl⟩ hl
  rw [e]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    ((part _ _ (meas_meets (N14_1.isOpen_high _))).inter
      (part _ _ (meas_meets (N14_1.isOpen_low _)))).compl

theorem check_measurable (e : End) {L : ℝ} (hL : 0 < L) {K : Set Curve} (hK : MeasurableSet K) :
    MeasurableSet (checkArc e L K) := by
  have h1 : MeasurableSet {x : Curve | x.through (e.near (-(20 * L)))ᶜ ∈ K} :=
    N37_3.measurable_through (N10_9Fin.isOpen_near e _).isClosed_compl hK
  have h2 : MeasurableSet {x : Curve | ∀ h ∈ ({4, 7, 16} : Set ℝ), ∀ s : Side,
      noReturn (s.sign * (h * L)) (L / 10) (x.map e.turn)} := by
    have : {x : Curve | ∀ h ∈ ({4, 7, 16} : Set ℝ), ∀ s : Side,
        noReturn (s.sign * (h * L)) (L / 10) (x.map e.turn)} =
        ⋂ h ∈ ({4, 7, 16} : Set ℝ), ⋂ s : Side, (fun x : Curve => x.map e.turn) ⁻¹'
          {c | noReturn (s.sign * (h * L)) (L / 10) c} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [this]
    have hs : Countable Side := by
      refine Function.Injective.countable (f := fun s : Side => decide (s = .left)) fun a b h => ?_
      cases a <;> cases b <;> simp_all
    refine MeasurableSet.biInter (((finite_singleton (16 : ℝ)).insert 7).insert 4).countable fun h _ =>
      MeasurableSet.iInter fun s => ?_
    exact (N26_3Fin.measurable_mapCurve (turn_cont e)) (meas_noReturn (by linarith))
  exact h1.inter h2

theorem meas_across {E : EndBox} (hE : E.valid) : MeasurableSet {c : Curve | E.across c} := by
  have img : ∀ Q : Set ℂ, IsClosed Q → IsClosed (E.F '' (EndBox.frame ∩ Q)) := fun Q hQ =>
    ((frame_compact.inter_right hQ).image_of_continuousOn (hE.1.mono fun _ h => h.1)).isClosed
  set Q1 : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 2}
  set Q2 : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 2 ∧ 1 ≤ |z.im|}
  have q1 : IsClosed Q1 := isClosed_Icc.preimage Complex.continuous_re
  have q2 : IsClosed Q2 := q1.inter (isClosed_le continuous_const
    (continuous_abs.comp Complex.continuous_im))
  have box : ∀ c : Curve, c.trace ⊆ E.F '' {z ∈ EndBox.strip | z.re ∈ Icc (0 : ℝ) 2} ↔
      c.trace ⊆ E.F '' (EndBox.frame ∩ Q1) ∧ Disjoint c.trace (E.F '' (EndBox.frame ∩ Q2)) := by
    intro c
    constructor
    · intro h
      refine ⟨h.trans (image_mono fun z hz => ⟨hz.1.1, hz.2⟩), disjoint_left.2 fun p hp h2 => ?_⟩
      obtain ⟨z, hz, e1⟩ := h hp
      obtain ⟨w, hw, e2⟩ := h2
      have := hE.2.1 hw.1 hz.1.1 (e2.trans e1.symm)
      rw [this] at hw
      exact absurd hw.2.2 (not_le.2 hz.1.2)
    · rintro ⟨h1, h2⟩ p hp
      obtain ⟨z, hz, rfl⟩ := h1 hp
      refine ⟨z, ⟨⟨hz.1, not_le.1 fun c => ?_⟩, hz.2⟩, rfl⟩
      exact disjoint_left.1 h2 hp ⟨z, ⟨hz.1, hz.2, c⟩, rfl⟩
  have opentr : MeasurableSet {c : Curve | Disjoint c.openTrace (E.v ∪ E.w)} := by
    have cl : IsClosed (E.v ∪ E.w) := (v_closed hE).union (w_closed hE)
    set x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hx
    have xpos : ∀ n, 0 < x n := fun n => by rw [hx]; positivity
    have xhalf : ∀ n, x n ≤ 1 / 2 := fun n =>
      one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
    have mem : ∀ n, x n ∈ I ∧ 1 - x n ∈ I := fun n => by
      have := xpos n
      have := xhalf n
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have tr : ∀ (c : Curve) n, (c.part (x n) (1 - x n)).trace = c.run '' Icc (x n) (1 - x n) :=
      fun c n => by
        rw [← uIcc_of_le (by linarith [xhalf n] : x n ≤ 1 - x n)]
        exact seg_trace (N11_3Fin.run_cont c) (mem n).1 (mem n).2
    have : {c : Curve | Disjoint c.openTrace (E.v ∪ E.w)} =
        ⋂ n : ℕ, (fun c : Curve => c.part (x n) (1 - x n)) ⁻¹' {c | c.trace ⊆ (E.v ∪ E.w)ᶜ} := by
      ext c
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, tr, subset_compl_iff_disjoint_right]
      constructor
      · intro h n
        refine h.mono_left (image_mono fun t ht => ?_)
        exact ⟨(xpos n).trans_le ht.1, ht.2.trans_lt (by linarith [xpos n])⟩
      · intro h
        refine disjoint_left.2 ?_
        rintro _ ⟨t, ht, rfl⟩ hp
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
        have hle : x n ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have := hle.trans_lt hn
        refine disjoint_left.1 (h n) ⟨t, ⟨?_, ?_⟩, rfl⟩ hp
        · exact this.le.trans (min_le_left _ _)
        · have := this.le.trans (min_le_right _ _)
          linarith
    rw [this]
    exact MeasurableSet.iInter fun n => by
      have open' : MeasurableSet {c : Curve | c.trace ⊆ (E.v ∪ E.w)ᶜ} := by
        have h := meas_miss cl
        have e1 : {c : Curve | c.trace ⊆ (E.v ∪ E.w)ᶜ} = {c : Curve | Disjoint c.trace (E.v ∪ E.w)} := by
          ext c
          exact subset_compl_iff_disjoint_right
        rw [e1]
        exact h
      exact (N17_2Step.measurable_part measurable_const measurable_const) open'
  have : {c : Curve | E.across c} = {c : Curve | c.Simple} ∩ ({c | c.start ∈ E.v} ∩
      ({c | c.finish ∈ E.w} ∩ (({c | c.trace ⊆ E.F '' (EndBox.frame ∩ Q1)} ∩
        {c | Disjoint c.trace (E.F '' (EndBox.frame ∩ Q2))}) ∩
        {c | Disjoint c.openTrace (E.v ∪ E.w)}))) := by
    ext c
    simp only [EndBox.across, mem_inter_iff, mem_ofPred_eq, box]
  rw [this]
  exact N4_5I.measurableSet_simple.inter ((meas_start (v_closed hE)).inter
    ((meas_finish (w_closed hE)).inter (((N11_1Rep.meas_sub (img _ q1)).inter
      (meas_miss (img _ q2))).inter opentr)))

theorem fromV_join {E : EndBox} (hE : E.valid) (z : Curve) :
    E.fromV z = (E.crossing z).join (E.fromW z) := by
  obtain ⟨T, σ, c, -, -⟩ := exists_cut hE z
  have hz := N11_3Fin.run_cont z
  have hT := c.T_mem
  have hσ : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans hT.2⟩
  have h1 : E.fromV z = seg z.run σ 1 := by
    unfold EndBox.fromV
    rw [c.toV]
    have := seg_after hz I0 I1 hσ
    simp only [sub_zero, one_mul, zero_add] at this
    rwa [← seg_run z] at this
  rw [h1, c.cross, c.fromW]
  obtain ⟨x, hx, ex⟩ : ∃ x ∈ I, T = σ + (1 - σ) * x := by
    rcases hσ.2.eq_or_lt with h | h
    · refine ⟨0, I0, ?_⟩
      rw [mul_zero, add_zero]
      exact le_antisymm (h ▸ hT.2) c.σ_mem.2
    · refine ⟨(T - σ) / (1 - σ), ⟨div_nonneg (sub_nonneg.2 c.σ_mem.2) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hT.2])⟩, ?_⟩
      rw [mul_div_cancel₀ _ (by linarith : (1 - σ) ≠ 0)]
      ring
  exact (seg_join hz hσ I1 hx ex).symm

theorem meas_uses {A : ArcLabel} {e : End} {L : ℝ} {K : Set Curve} (hL : 0 < L) (hK : MeasurableSet K)
    (hc : A.checkArc = checkArc e L K) (hB : A.B.valid) (extra : Bool)
    (hT : (if extra then A.longer else A.broad).valid) : MeasurableSet {c | A.uses e extra c} := by
  set T := if extra then A.longer else A.broad with hTd
  have out : Measurable fun c : Curve => e.outward c := by
    cases e
    · exact measurable_id
    · exact meas_rev
  have h1 : MeasurableSet {a : Curve | A.B.passes a} := by
    have c1 : IsClosed (A.B.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2}) :=
      ((frame_compact.inter_right ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))).image_of_continuousOn
          (hB.1.mono fun _ h => h.1)).isClosed
    exact ((meas_toV hB) (meas_exterior hB)).inter (((meas_crossing hB) (meas_across hB)).inter
      (((meas_fromW hB) ((meas_start (w_closed hB)).inter (meas_miss c1))).inter
        ((meas_fromW hB) (meas_miss (v_closed hB)))))
  have fromV : Measurable A.B.fromV := by
    rw [show A.B.fromV = fun z => (A.B.crossing z).join (A.B.fromW z) from funext (fromV_join hB)]
    exact CurveMeas.measurable_join.comp ((meas_crossing hB).prodMk (meas_fromW hB))
  have h2 : MeasurableSet {a : Curve | A.B.fromV a ∈ A.checkArc} := by
    rw [hc]
    exact fromV (check_measurable e hL hK)
  have h3 : MeasurableSet {a : Curve | T.follows (A.B.toV a).rev} :=
    (meas_rev.comp (meas_toV hB)) (meas_follows hT)
  exact out (h1.inter (h2.inter h3))

/-! ### The three clauses -/

theorem check_local {A : ArcLabel} {e : End} {L : ℝ} {K : Set Curve} (hL : 0 < L) (hK : MeasurableSet K)
    (hc : A.checkArc = checkArc e L K) (hB : A.B.valid) (ha : A.B.area ⊆ band 0 (L / 2)) (extra : Bool)
    (hT : (if extra then A.longer else A.broad).valid)
    (hn : ∀ k < (if extra then A.longer else A.broad).n,
      (if extra then A.longer else A.broad).patch k ∩ closure half ⊆ e.near (-L)) :
    A.localTest e L extra := by
  refine ⟨meas_uses hL hK hc hB extra hT, fun c d hcc hdc _ _ ⟨u, hu⟩ => ?_⟩
  set p : RawCurve := d.rep.comp ⟨u, u.continuous⟩ with hp
  have hd : Curve.ofRaw p = d :=
    (N6_3.ofRaw_comp_mono (p := p) (q := d.rep) (ψ := u) u.continuous u.monotone u.map_bot u.map_top
      fun _ => rfl).trans (CurveMeas.ofRaw_rep d)
  set G : ℝ → Sph := fun y => p (projIcc 0 1 zero_le_one y) with hG
  have hGc : Continuous G := p.continuous.comp continuous_projIcc
  have hdG : d = Curve.ofFun G := by
    have ex : ∃ q : RawCurve, ∀ t : I, q t = G t := ⟨p, fun t => by
      rw [hG]
      simp only [projIcc_val]⟩
    refine hd.symm.trans (congrArg Curve.ofRaw ?_)
    ext t
    rw [Classical.epsilon_spec ex t, hG]
    simp only [projIcc_val]
  have match' : ∀ y ∈ I, c.run y ∈ e.near (-40 * L) ∨ G y ∈ e.near (-40 * L) → c.run y = G y := by
    intro y hy
    have e1 : c.run y = c.rep ⟨y, hy⟩ := CurveMeas.run_rep c hy
    have e2 : G y = d.rep (u ⟨y, hy⟩) := by
      show p (projIcc 0 1 zero_le_one y) = _
      rw [projIcc_of_mem _ hy]
      rfl
    rw [e1, e2]
    exact hu ⟨y, hy⟩
  have dtrace : ∀ y ∈ I, G y ∈ closure half := by
    intro y hy
    refine hdc.2.2 ?_
    have : d.trace = G '' I := by
      rw [hdG]
      exact N5_2.trace_ofFun hGc.continuousOn
    rw [this]
    exact ⟨y, hy, rfl⟩
  have ctrace : ∀ y ∈ I, c.run y ∈ closure half := fun y hy => hcc.2.2 ⟨y, hy, rfl⟩
  obtain ⟨F', G', hF', hG', oc, od, hF'h, hG'h, hm⟩ : ∃ F' G' : ℝ → Sph, ContinuousOn F' I ∧
      ContinuousOn G' I ∧ e.outward c = seg F' 0 1 ∧ e.outward d = seg G' 0 1 ∧
      MapsTo F' I (closure half) ∧ MapsTo G' I (closure half) ∧
      ∀ y ∈ I, F' y ∈ e.near (-40 * L) ∨ G' y ∈ e.near (-40 * L) → F' y = G' y := by
    have dseg : d = seg G 0 1 := by rw [seg_all]; exact hdG
    cases e
    · exact ⟨c.run, G, N11_3Fin.run_cont c, hGc.continuousOn, seg_run c, dseg, ctrace, dtrace, match'⟩
    · have flip : ∀ H : ℝ → Sph, ContinuousOn H I →
          (seg H 0 1).rev = seg (fun x => H (1 + (0 - 1) * x)) 0 1 := fun H hH => by
        rw [seg_rev hH I0 I1, seg_seg]
        congr 1 <;> ring
      have m : ∀ x ∈ I, 1 + (0 - 1) * x ∈ I := fun x hx => mid_mem I1 I0 hx
      refine ⟨fun x => c.run (1 + (0 - 1) * x), fun x => G (1 + (0 - 1) * x),
        seg_cont (N11_3Fin.run_cont c) I1 I0, seg_cont hGc.continuousOn I1 I0, ?_, ?_,
        fun x hx => ctrace _ (m x hx), fun x hx => dtrace _ (m x hx), fun y hy => match' _ (m y hy)⟩
      · show c.rev = _
        conv_lhs => rw [seg_run c]
        exact flip _ (N11_3Fin.run_cont c)
      · show d.rev = _
        conv_lhs => rw [dseg]
        exact flip _ hGc.continuousOn
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [oc, od]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact uses_transfer hL hc hB ha hn hF' hG' hF'h hm h1 h2 h3
  · rintro ⟨h1, h2, h3⟩
    exact uses_transfer hL hc hB ha hn hG' hF' hG'h
      (fun y hy h => (hm y hy h.symm).symm) h1 h2 h3

theorem check_margins {A : ArcLabel} {e : End} {L n : ℝ} {K : Set Curve} (hL : 0 < L) (hn : 5 ≤ n)
    (hc : A.checkArc = checkArc e L K) (hB : A.B.valid) (ha : A.B.area ⊆ band 0 (L / 2)) (extra : Bool)
    (hT : Through (if extra then A.longer else A.broad) e L n)
    (hnear : ∀ k < (if extra then A.longer else A.broad).n,
      (if extra then A.longer else A.broad).patch k ∩ closure half ⊆ e.near (-L)) :
    A.margins e L n extra := by
  intro c hcc _ hu a y
  obtain ⟨h1, h2, h3⟩ := hu
  have hF : ∃ F : ℝ → Sph, ContinuousOn F I ∧ a = seg F 0 1 ∧ MapsTo F I (closure half) := by
    have ctrace : ∀ y ∈ I, c.run y ∈ closure half := fun y hy => hcc.2.2 ⟨y, hy, rfl⟩
    cases e
    · exact ⟨c.run, N11_3Fin.run_cont c, seg_run c, ctrace⟩
    · refine ⟨fun x => c.run (1 + (0 - 1) * x), seg_cont (N11_3Fin.run_cont c) I1 I0, ?_,
        fun x hx => ctrace _ (mid_mem I1 I0 hx)⟩
      show c.rev = _
      conv_lhs => rw [seg_run c]
      rw [seg_rev (N11_3Fin.run_cont c) I0 I1, seg_seg]
      congr 1 <;> ring
  obtain ⟨F, hFc, hFa, hFh⟩ := hF
  change A.B.passes a at h1
  change A.B.fromV a ∈ A.checkArc at h2
  change Tube.follows _ (A.B.toV a).rev at h3
  have hac := h1.2.1
  rw [hFa] at hac
  obtain ⟨T, σ, ht⟩ := times_of_across hB hFc hac
  have hσ := ht.σ_mem
  obtain ⟨-, -, c3, -, c5⟩ := cuts hB hFc ht
  have ey : y = seg F 0 σ := by
    show A.B.toV a = _
    rw [hFa, c3]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ (A.B.toV a).rev.trace := by
      change p ∈ y.trace at hp
      show p ∈ y.rev.trace
      rw [ey] at hp ⊢
      rw [seg_rev hFc I0 hσ, seg_trace hFc hσ I0, uIcc_comm]
      rwa [seg_trace hFc I0 hσ] at hp
    obtain ⟨i, hi, hpi⟩ := follows_trace h3 hp'
    refine hnear i hi ⟨hpi, ?_⟩
    change p ∈ y.trace at hp
    rw [ey, seg_trace hFc I0 hσ, uIcc_of_le hσ.1] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact hFh ⟨hs.1, hs.2.trans hσ.2⟩
  · rw [hFa, c5] at h2 ⊢
    rw [hc] at h2
    have old := h2.2 4 (by simp) .left
    have cont : ContinuousOn (fun u => e.turn (F (σ + (1 - σ) * u))) I :=
      (turn_cont e).comp_continuousOn (seg_cont hFc hσ I1)
    rw [show (seg F σ 1).map e.turn = Curve.ofFun fun u => e.turn (F (σ + (1 - σ) * u)) from
      map_path (seg_cont hFc hσ I1) (turn_cont e).continuousOn,
      noReturn_iff cont (by linarith : (0 : ℝ) ≤ L / 10)] at old
    have start : high (Side.left.sign * (4 * L) + L / 10) (e.turn (F σ)) := by
      have hb : F σ ∈ e.near (-L) := by
        refine band_near e (by linarith) (ha ?_)
        exact image_mono (fun _ h => h.1) ht.atσ
      have hb2 : F σ ∈ band 0 (L / 2) := ha (image_mono (fun _ h => h.1) ht.atσ)
      have e1 : Side.left.sign = -1 := rfl
      rw [e1]
      obtain ⟨u1, u2⟩ := hb2
      rw [zero_add] at u1
      rw [zero_sub] at u2
      have h0 : F σ ≠ pt 0 := fun h => u2 (Or.inl h)
      have hpl : F σ ≠ pole := fun h => u1 (Or.inl h)
      have up : level (F σ) ≤ L / 2 := not_lt.1 fun h => u1 (Or.inr ⟨h0, h⟩)
      have dn : -(L / 2) ≤ level (F σ) := not_lt.1 fun h => u2 (Or.inr ⟨hpl, h⟩)
      cases e
      · rw [turn_bottom]
        exact Or.inr ⟨h0, by show _ < level (F σ); linarith⟩
      · rw [turn_top]
        obtain ⟨z, hz⟩ : ∃ z, F σ = pt z := by
          induction hF : F σ using OnePoint.rec with
          | infty => exact absurd hF hpl
          | coe z => exact ⟨z, rfl⟩
        have z0 : z ≠ 0 := fun h => h0 (by rw [hz, h])
        rw [hz, exch_pt z0]
        refine Or.inr ⟨fun h => ?_, ?_⟩
        · exact z0 (by simpa using OnePoint.coe_injective h)
        · have e2 : level (pt (-z⁻¹)) = -level (pt z) := by
            show Real.log ‖-z⁻¹‖ = -Real.log ‖z‖
            rw [norm_neg, norm_inv, Real.log_inv]
          rw [e2, ← hz]
          linarith
    rw [disjoint_left, seg_trace hFc hσ I1, uIcc_of_le hσ.2]
    rintro _ ⟨s, hs, rfl⟩ hfar
    have hfar' : low (-(n * L)) (e.turn (F s)) := hfar
    obtain ⟨v, hv, ev⟩ : ∃ v ∈ I, s = σ + (1 - σ) * v := by
      rcases hσ.2.eq_or_lt with h | h
      · refine ⟨0, I0, ?_⟩
        rw [mul_zero, add_zero]
        exact le_antisymm (h ▸ hs.2) hs.1
      · refine ⟨(s - σ) / (1 - σ), ⟨div_nonneg (sub_nonneg.2 hs.1) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hs.2])⟩, ?_⟩
        rw [mul_div_cancel₀ _ (by linarith : (1 - σ) ≠ 0)]
        ring
    refine old 0 I0 v hv hv.1 (by rwa [mul_zero, add_zero]) ?_
    rw [← ev]
    have e1 : Side.left.sign = -1 := rfl
    rw [e1]
    have le : -(n * L) ≤ -1 * (4 * L) - L / 10 := by nlinarith
    rcases hfar' with h0 | ⟨h0, h4⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h4.trans_le le⟩
  · have := hT.ends.2.2.2 _ h3
    exact this

theorem check_startIn {A : ArcLabel} {e : End} {L : ℝ} {K : Set Curve} (hL : 0 < L)
    (hc : A.checkArc = checkArc e L K) (hB : A.B.valid) (c : Curve)
    (hu : Uses A e c) : startIn K e (20 * L) (15 * L) (centralPart A e c) := by
  obtain ⟨hcc, -, h1, h2, -⟩ := hu
  set a := e.outward c with had
  set x := centralPart A e c with hx
  change A.B.passes a at h1
  change x ∈ A.checkArc at h2
  rw [hc] at h2
  obtain ⟨k1, k2⟩ := h2
  have hxc := N11_3Fin.run_cont x
  have fin : e.turn x.finish = pole := by
    have af : x.finish = a.finish := by
      obtain ⟨T, σ, c', -, -⟩ := exists_cut hB a
      have hz := N11_3Fin.run_cont a
      have hσ : σ ∈ I := ⟨c'.σ_mem.1, c'.σ_mem.2.trans c'.T_mem.2⟩
      have : x = seg a.run σ 1 := by
        show A.B.fromV a = _
        unfold EndBox.fromV
        rw [c'.toV]
        have := seg_after hz I0 I1 hσ
        simp only [sub_zero, one_mul, zero_add] at this
        rwa [← seg_run a] at this
      rw [this, (seg_ends hz hσ I1).2]
      rfl
    rw [af, had]
    cases e
    · rw [turn_bottom]
      exact hcc.2.1
    · rw [turn_top]
      have e1 : c.rev.finish = c.start := by
        conv_lhs => rw [seg_run c]
        rw [seg_rev (N11_3Fin.run_cont c) I0 I1, (seg_ends (N11_3Fin.run_cont c) I1 I0).2]
        rfl
      show exchange c.rev.finish = pole
      rw [e1, hcc.1]
      show dilation (-1) (invert (pt 0)) = pole
      have : invert (pt 0) = pole := if_pos rfl
      rw [this]
      rfl
  have hC : IsClosed (e.near (-(20 * L)))ᶜ := (N10_9Fin.isOpen_near e _).isClosed_compl
  obtain ⟨τ, hτ, -, b2, b3⟩ := seg_through hxc I0 I1 hC
  simp only [sub_zero, one_mul, zero_add] at b2 b3
  have nl : ∀ r, ¬ low r pole := by
    rintro r (h | ⟨h, -⟩)
    · exact OnePoint.infty_ne_coe _ h
    · exact h rfl
  have at1 : x.run τ ∉ e.near (-(20 * L)) := by
    rcases hτ.2.lt_or_eq with h | h
    · exact b2 h
    · rw [h]
      intro m
      have m' : low (- -(20 * L)) (e.turn x.finish) := m
      rw [fin] at m'
      exact nl _ m'
  refine ⟨τ, hτ, ?_, at1, fun u hu far => ?_⟩
  · have e1 : x.part 0 τ = x.through (e.near (-(20 * L)))ᶜ := by
      conv_rhs => rw [seg_run x]
      rw [b3]
      rfl
    rw [e1]
    exact k1
  · have old := k2 16 (by simp) .right
    have cont : ContinuousOn (fun u => e.turn (x.run u)) I := (turn_cont e).comp_continuousOn hxc
    rw [show x.map e.turn = Curve.ofFun fun u => e.turn (x.run u) by
        conv_lhs => rw [show x = Curve.ofFun x.run from (N42_1Fin.ofFun_run x).symm]
        rw [map_path hxc (turn_cont e).continuousOn]
        rfl,
      noReturn_iff cont (by linarith : (0 : ℝ) ≤ L / 10)] at old
    have e1 : Side.right.sign = 1 := rfl
    rw [e1, one_mul] at old
    have uI : u ∈ I := ⟨hτ.1.trans hu.1, hu.2⟩
    have far' : low (- -(15 * L)) (e.turn (x.run u)) := far
    rw [neg_neg] at far'
    have at1' : ¬ low (20 * L) (e.turn (x.run τ)) := fun h => at1 (by
      show low (- -(20 * L)) _
      rwa [neg_neg])
    refine old τ hτ u uI hu.1 (not_low_high (by linarith) at1') ?_
    rcases far' with h0 | ⟨h0, h4⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h0, by linarith⟩

end IGBlueprint.Lib.N11_4
