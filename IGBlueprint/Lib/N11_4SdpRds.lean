import IGBlueprint.Lib.N11_4SdpEnd

/-!
# Node 11.4, `CompareStep`: the readings of the reversed chord, and the room

As `N11_4RdpRds`, for a `Spot` of level `n`, with the shores of the flanks as a hypothesis. `rear_room`: the room after a rear segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal

namespace IGBlueprint.Lib.N11_4Sdp.Rr

open IGBlueprint.R11w.Rrd IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4Rfl (other_not_near bar_sub near_bey band_bey end_near)
open IGBlueprint.Lib.N11_3Fin (I0 I1)
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)

local notation "I" => unitInterval

open IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.Lib.N11_4Wlk (Fit)

variable {J : Junction} {r : Side → ℝ} {n r₀ ε : ℝ} {K₁ U₀ S : Set Sph} {x : DepChord} {U : Set Sph}
  {a : ChordData} {b ℓ : Side → ℝ} {u : Curve} {st : Stage} {t : ℝ≥0}

/-- A flank of the alternative domain, from the end into the block. -/
structure Side2 (J : Junction) (n : ℝ) (K₁ : Set Sph) (x : DepChord) (t : Side) (Hi Lo : Set Sph) (G : ℝ → Sph) (c₁ c₂ : ℝ) : Prop where
  cont : ContinuousOn G I
  inj : InjOn G I
  half : ∀ u ∈ I, G u ∈ closure half
  start : G 0 = J.e.turn (pt 0)
  fin : G 1 ∈ K₁
  cut : ∀ u ∈ I, G u ∈ rcut J K₁ (x.key J)
  own : ∀ u ∈ I, G u ∈ shoreOf J (x.key J) t
  cover : shoreOf J (x.key J) t ⊆ G '' I ∪ K₁
  bars : bar J (x.key J) t ⊆ G '' I ∪ K₁
  shore : Shore J.e J.L n ∅ G Hi Lo c₁ c₂

namespace Set1

variable (X : Set1 J r n r₀ ε K₁ U₀ S x U a b ℓ u st t)
include X

/-- The values on the line of the chord. -/
theorem val (s : Side) {y : ℝ} (hy : 0 < y) :
    (a.reverse.after st t).f (realPt (s.sign * y)) ∈ u.trace ∨
      ((a.reverse.after st t).f (realPt (s.sign * y)) ∈ shoreOf J (x.key J) (departSide J.e s.opp) ∧
        (a.reverse.after st t).w.cum s y = r s.opp) ∨
      ((a.reverse.after st t).f (realPt (s.sign * y)) ∈ N11_4Wlk.off6 J K₁ ∧
        (a.reverse.after st t).f (realPt (s.sign * y)) ∈ rcut J K₁ (x.key J)) := by
  rcases aft_val X.rgood X.use X.slit s hy with h | ⟨z, hz, h1, h2, h3⟩
  · rw [X.image] at h; exact Or.inl h
  right
  have hz' := inv_pos.2 hz
  have e : (a.reverse.after st t).f (realPt (s.sign * y)) = a.f (realPt (s.opp.sign * z⁻¹)) := by
    show a.reverse.f (st.zipChart t _) = _
    rw [h1, X.rev_line s hz]
  rw [e]
  by_cases h : z⁻¹ < ℓ s.opp
  · left
    refine ⟨(X.chart.shore s.opp _ ?_ ?_).1, ?_⟩
    · show 0 < s.opp.sign * (s.opp.sign * z⁻¹)
      rwa [sgn2]
    · rwa [abs_sgn _ hz'.le]
    · obtain ⟨M, -, w1, -, w3⟩ := X.word s
      rw [w1 y hy.le, ite_eq_left (w3 y z hy ?_ h2 h3)]
      exact inv_le_of_inv_le₀ hz (h.trans (X.chart.short s.opp).2).le
  · right
    exact ⟨X.chart.rest _ (N2_9.realPt_mem_closure_half _) (N11_4FrC.line_off _) (not_seg (not_lt.1 h)), X.line_cut _ _⟩

/-- The rear segment begins in the block. -/
theorem start_block : ∃ p ∈ u.trace, p ∈ K₁ := by
  have h0 : st.η 0 = 0 := X.use.good.1.1.1
  have h1 : (st.segment t).start = pt 0 := by
    have hc : ContinuousOn (fun v : ℝ => pt (st.η ((t : ℝ) * v).toNNReal)) I :=
      (OnePoint.continuous_coe.comp ((N2_5.continuous_eta_of_generated X.use.good.1).comp (by fun_prop))).continuousOn
    obtain ⟨φ, -, -, -, k, -, -, k'⟩ := N11_1FinFin.clock_exists hc
    have := k' 0 I0
    rw [k] at this
    refine (this : (st.segment t).start = _).trans ?_
    show pt (st.η ((t : ℝ) * 0).toNNReal) = _
    rw [mul_zero, Real.toNNReal_zero, h0]
  refine ⟨a.f pole, ?_, ?_⟩
  · rw [← X.image, cut_trace X.rgood X.slit]
    refine ⟨pt 0, h1 ▸ ⟨0, I0, rfl⟩, ?_⟩
    show a.f (exchange (pt 0)) = _
    rw [N17_2Ends.exchange_pt_zero]
  · have h2 : a.f pole = (J.box .free).F.box.F ⟨r₀, 0⟩ := (X.chart.goal : a.goal = _).trans X.dom.launch
    rw [h2]
    have hr := X.dom.range
    exact X.dom.block ⟨_, ⟨⟨le_rfl, by linarith [hr.2]⟩, by norm_num⟩, rfl⟩

/-- The rear segment is away from the end. -/
theorem rear_near {p : Sph} (hp : p ∈ u.trace) : p ∉ J.e.near (5 * J.L) := by
  have hL := X.site.fit.pos
  obtain ⟨z, hz, e⟩ := (rear_facts X.site.fit X.rear).2.2.2 hp
  have h1 : p ∈ (J.box .free).F.box.area := ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩, e⟩
  have h2 : (J.box .free).F.box.area ⊆ band 0 (J.L / 2) := X.site.area
  exact fun k => near_bey k (band_bey (by linarith) (h2 h1))

/-- Two points of the two shores are the end. -/
theorem shores (T : Side) {p : Sph} (hp : p ∈ closure half) (hw : p ∈ Win J) (h1 : p ∈ shoreOf J (x.key J) T)
    (h2 : p ∈ shoreOf J (x.key J) T.opp) : p = J.e.turn (pt 0) := by
  have key : ∀ T : Side, J.e.wallValue (J.p.wall T.opp) ≠ 0 → p ∈ shoreOf J (x.key J) T → p ∈ shoreOf J (x.key J) T.opp →
      p = J.e.turn (pt 0) := fun T h k1 k2 => by
    rw [show shoreOf J (x.key J) T.opp = bar J (x.key J) T.opp from ite_eq_right h] at k2
    exact X.fits.apart T p hp hw k1 (bar_sub J x _ k2)
  by_cases h : J.e.wallValue (J.p.wall T.opp) = 0
  · have h3 : J.e.wallValue (J.p.wall T.opp.opp) ≠ 0 := by
      obtain ⟨s, hs⟩ := X.site.active
      cases s <;> cases T <;> first | exact hs | exact absurd h hs
    exact key T.opp h3 h2 (by cases T <;> exact h1)
  · exact key T h h1 h2

end Set1

/-- What comes before the flank. -/
def before (J : Junction) (K₁ : Set Sph) (u : Curve) (G' : ℝ → Sph) (c : ℝ) : Set Sph :=
  K₁ ∪ u.trace ∪ (halfᶜ ∩ (J.e.near (-(6 * J.L)))ᶜ) ∪ G' '' Icc c 1

/-- What comes before the flank, for the levels. -/
def farQ (J : Junction) (K₁ : Set Sph) (u : Curve) : Set Sph := K₁ ∪ u.trace ∪ (J.e.near (-(6 * J.L)))ᶜ

/-- The first time at which a flank leaves the level `-5L`. -/
theorem Side2.leave {T : Side} {Hi Lo : Set Sph} {G : ℝ → Sph} {c₁ c₂ : ℝ} (H : Side2 J n K₁ x T Hi Lo G c₁ c₂) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ v ∈ I, G v ∉ J.e.near (-(6 * J.L)) → c ≤ v := by
  have h1 := (H.cont 0 I0).eventually ((N10_9Fin.isOpen_near J.e (-(6 * J.L))).mem_nhds (H.start ▸ end_near J.e _))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun v hv h => ?_⟩
  by_contra k
  have k1 : v < ε := (not_le.1 k).trans_le (min_le_left _ _)
  exact h (hb ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]; exact k1, hv⟩)

namespace Set1

variable (X : Set1 J r n r₀ ε K₁ U₀ S x U a b ℓ u st t)
include X

section
variable {s : Side} {Hi Lo Hi' Lo' : Set Sph} {G G' : ℝ → Sph} {c₁ c₂ c₁' c₂' c : ℝ}
  (H : Side2 J n K₁ x (departSide J.e s.opp) Hi Lo G c₁ c₂) (H' : Side2 J n K₁ x (departSide J.e s.opp).opp Hi' Lo' G' c₁' c₂')
  (hc0 : 0 < c) (hc1 : c ≤ 1) (hc : ∀ v ∈ I, G' v ∉ J.e.near (-(6 * J.L)) → c ≤ v)

include H in
theorem val_far {y : ℝ} (hy : 0 < y) : (a.reverse.after st t).f (realPt (s.sign * y)) ∈ G '' I ∪ farQ J K₁ u := by
  rcases X.val s hy with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr (Or.inl (Or.inr h))
  · exact (H.cover h).imp_right fun k => Or.inl (Or.inl k)
  · exact Or.inr (h.elim (fun k => Or.inl (Or.inl k)) Or.inr)

include H H' hc in
theorem val_bank {y : ℝ} (hy : 0 < y) : (a.reverse.after st t).f (realPt (s.sign * y)) ∈ G '' I ∪ before J K₁ u G' c := by
  rcases X.val s hy with h | ⟨h, -⟩ | ⟨h, h'⟩
  · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  · exact (H.cover h).imp_right fun k => Or.inl (Or.inl (Or.inl k))
  rcases h with h | h
  · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
  rcases N11_4Rch.mem_rcut.1 h' with (k | k) | ⟨T, k⟩
  · exact Or.inr (Or.inl (Or.inr ⟨k, h⟩))
  · exact Or.inr (Or.inl (Or.inl (Or.inl k)))
  · by_cases hT : T = departSide J.e s.opp
    · exact (H.bars (hT ▸ k)).imp_right fun k => Or.inl (Or.inl (Or.inl k))
    · have hT' : T = (departSide J.e s.opp).opp := by
        revert hT; generalize departSide J.e s.opp = V; cases T <;> cases V <;> simp [Side.opp]
      rcases H'.bars (hT' ▸ k) with ⟨v, hv, e⟩ | k'
      · exact Or.inr (Or.inr ⟨v, ⟨hc v hv (e ▸ h), hv.2⟩, e⟩)
      · exact Or.inr (Or.inl (Or.inl (Or.inl k')))

include H H' hc0 in
/-- The near part of the flank is not in what comes before. -/
theorem near_off {v : ℝ} (hv : v ∈ Icc 0 c₁) : G v ∉ before J K₁ u G' c := by
  have hL := X.site.fit.pos
  have hnl : 8 * J.L ≤ n * J.L := mul_le_mul_of_nonneg_right X.site.low hL.le
  have hvI : v ∈ I := ⟨hv.1, hv.2.trans H.shore.lt.le⟩
  have hn := H.shore.near v hv
  have h8 : G v ∈ J.e.near (n * J.L) := N11_4Rot.near_sub J.e (by linarith) hn
  rintro (((h | h) | h) | ⟨w, hw, e⟩)
  · exact block_far X.site X.dom h h8
  · exact X.rear_near h (N11_4Rot.near_sub J.e (by linarith) h8)
  · exact h.2 (N11_4Rot.near_sub J.e (by linarith) h8)
  · have hwI : w ∈ I := ⟨hc0.le.trans hw.1, hw.2⟩
    have h1 := X.shores _ (H.half v hvI) (N11_4Rot.near_sub J.e (by linarith) h8) (H.own v hvI) (e ▸ H'.own w hwI)
    have h2 := H'.inj hwI I0 (e.trans (h1.trans H'.start.symm))
    linarith [hw.1]

include H H' hc0 hc1 hc in
/-- **One bank.** -/
theorem bankP : BankP J.e (a.reverse.after st t) (before J K₁ u G' c) s G := by
  have hsub : (a.reverse.after st t).region ⊆ U := by rw [aft_region]; exact X.rreg ▸ left_sub X.slit
  have off : ∀ p ∈ rcut J K₁ (x.key J), p ∉ (a.reverse.after st t).region := fun p hp h => X.sub_cut (hsub h) hp
  have hK : K₁ ⊆ rcut J K₁ (x.key J) := fun p hp => N11_4Rch.mem_rcut.2 (Or.inl (Or.inr hp))
  have hcI : Icc c 1 ⊆ I := Icc_subset_Icc_left hc0.le
  have hpole : J.e.turn pole ∉ half := fun h => N17_2Comp.pole_not_mem_half ((turn_mem_half J.e _).1 h)
  have hKc : IsPreconnected K₁ := X.dom.conn.isPreconnected
  have hrun := isPreconnected_Icc.image _ (N11_3Fin.run_cont u)
  have hdis := left_disj X.rgood X.slit
  rw [X.image, ← aft_region] at hdis
  refine ⟨X.good, X.goal_eq, H.cont, H.inj, H.half, H.start, Or.inl (Or.inl (Or.inl H.fin)), Or.inl (Or.inl (Or.inl (pole_block X.dom))),
    fun v hv => off _ (H.cut v hv), ?_, ?_, ?_, ?_, fun y hy => X.val_bank H H' hc hy⟩
  · rintro q (((h | h) | h) | h)
    · exact ⟨K₁, fun p hp => Or.inl (Or.inl (Or.inl hp)), hKc, h, _, pole_block X.dom, hpole⟩
    · obtain ⟨p, hp, hpK⟩ := X.start_block
      exact ⟨K₁ ∪ u.trace, fun p hp => Or.inl (Or.inl hp), hKc.union p hpK hp hrun, Or.inr h, _, Or.inl (pole_block X.dom), hpole⟩
    · exact ⟨{q}, singleton_subset_iff.2 (Or.inl (Or.inr h)), isPreconnected_singleton, rfl, q, rfl, h.1⟩
    · refine ⟨K₁ ∪ G' '' Icc c 1, union_subset (fun p hp => Or.inl (Or.inl (Or.inl hp))) subset_union_right,
        hKc.union (G' 1) H'.fin ⟨1, ⟨hc1, le_rfl⟩, rfl⟩ (isPreconnected_Icc.image _ (H'.cont.mono hcI)), Or.inr h, _,
        Or.inl (pole_block X.dom), hpole⟩
  · exact ((X.dom.closed.union ((isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont u)).isClosed)).union (N17_2Far.isOpen_half.isClosed_compl.inter
      (N10_9Fin.isOpen_near _ _).isClosed_compl)).union (isCompact_Icc.image_of_continuousOn (H'.cont.mono hcI)).isClosed
  · refine disjoint_left.2 ?_
    rintro p (((h | h) | h) | ⟨v, hv, rfl⟩) k
    · exact off p (hK h) k
    · exact disjoint_left.1 hdis k h
    · exact off p (N11_4Rch.mem_rcut.2 (Or.inl (Or.inl h.1))) k
    · exact off _ (H'.cut v (hcI hv)) k
  · rw [X.tip_eq]
    exact Or.inl (Or.inl (Or.inr ⟨1, I1, rfl⟩))

/-- The levels at which the chord has its marks behind it. -/
theorem mark {y : ℝ} (hy : 0 < y) (hn : (a.reverse.after st t).f (realPt (s.sign * y)) ∈ J.e.near ((n + 5 / 8) * J.L))
    (hP : (a.reverse.after st t).f (realPt (s.sign * y)) ∉ before J K₁ u G' c) : (a.reverse.after st t).w.cum s y = r s.opp := by
  have hL := X.site.fit.pos
  have hnl : 8 * J.L ≤ n * J.L := mul_le_mul_of_nonneg_right X.site.low hL.le
  rcases X.val s hy with h | ⟨-, h⟩ | ⟨h | h, -⟩
  · exact (hP (Or.inl (Or.inl (Or.inr h)))).elim
  · exact h
  · exact (hP (Or.inl (Or.inl (Or.inl h)))).elim
  · exact (h (N11_4Rot.near_sub J.e (by linarith) hn)).elim

end

/-- **The readings.** -/
theorem reads {Hi Lo : Side → Set Sph} (hsd : ∀ t, ∃ G c₁ c₂, Side2 J n K₁ x t (Hi t) (Lo t) G c₁ c₂) :
    ∃ y z : Side → ℝ, Reads J.e J.L n (fun s => Hi (departSide J.e s.opp))
      (fun s => Lo (departSide J.e s.opp) ∪ K₁ ∪ (J.e.near (5 * J.L))ᶜ) (a.reverse.after st t) (r ∘ Side.opp) y z := by
  have hL := X.site.fit.pos
  have hnl : 8 * J.L ≤ n * J.L := mul_le_mul_of_nonneg_right X.site.low hL.le
  choose G c₁ c₂ H using hsd
  choose c c0 cl hc using fun T => (H T).leave
  set τ : Side → Side := fun s => departSide J.e s.opp with hτ
  refine reads_of_shoresP hL (P := fun s => before J K₁ u (G (τ s).opp) (c (τ s).opp)) (Q := fun _ => farQ J K₁ u)
    (G := fun s => G (τ s)) (c₁ := fun s => c₁ (τ s)) (c₂ := fun s => c₂ (τ s))
    (fun s => X.bankP (H _) (H _) (c0 _) (cl _) (hc _)) (fun s => Shore.mono_low (H (τ s)).shore fun p hp => Or.inl (Or.inl hp))
    (fun s v hv => X.near_off (H _) (H _) (c0 _) hv) (fun s p hp => ?_) (fun s => ?_) (fun s y hy => X.val_far (H _) hy)
    fun s y hy h1 h2 => X.mark hy h1 h2
  · have h5 : p ∈ K₁ ∨ p ∉ J.e.near (5 * J.L) := by
      rcases hp with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (X.rear_near h)
      · exact Or.inr fun k => h (N11_4Rot.near_sub J.e (by linarith) k)
    refine ⟨h5.elim (fun h => Or.inl (Or.inr h)) Or.inr, fun k => ?_⟩
    rcases h5 with h | h
    · exact block_far X.site X.dom h (N11_4Rot.near_sub J.e (by linarith) k)
    · exact h (N11_4Rot.near_sub J.e (by linarith) k)
  · rw [X.tip_eq]
    exact Or.inl (Or.inr ⟨1, I1, rfl⟩)

end Set1

/-- **Room after a rear segment**, for the chords `x` in `X` whose flanks are bad and have shores with fixed closed sets. -/
theorem rear_room {J : Junction} {n : ℝ} (hL : 64 ≤ J.L) (hs : Spot J n) {Hi Lo : Side → Set Sph} (hHi : ∀ t, IsClosed (Hi t))
    (hLo : ∀ t, IsClosed (Lo t)) (hHn : ∀ t, Hi t ⊆ J.e.near (n * J.L)) (hHL : ∀ t : Side, Disjoint (Hi t) (Lo t.opp))
    {r₀ : ℝ} {K₁ U₀ S : Set Sph} (D : FreeDomain J r₀ K₁ U₀ S) {X : DepChord → Prop} (hbad : ∀ x, X x → ∀ t, ∀ p ∈ bar J (x.key J) t, N11_4Rot.Bad J .redraw p)
    (hsd : ∀ x, X x → ∀ t, ∃ G c₁ c₂, Side2 J n K₁ x t (Hi t) (Lo t) G c₁ c₂) (r : Side → ℝ) (ε : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, X x → KeyFits J K₁ x → ∀ (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
      N11_4Wlk.RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ → ∀ u, (J.box .redraw).F.rear u → beyondU (J.box .redraw).F.outer a.reverse (r ∘ Side.opp) δ u := by
  have hL0 := hs.fit.pos
  have hnl : 8 * J.L ≤ n * J.L := mul_le_mul_of_nonneg_right hs.low hL0.le
  obtain ⟨c₀, ℓ₀, ε', ε₀, a1, a2, a3, a4, a5, a6, a7, htrack⟩ := track_of_cuts hs D
  have t1 := hs.two
  obtain ⟨η, K, hη, hK, hlane⟩ := lane_of_track a1 a2 a3 a4 a5 a6 a7
  have hlo : ∀ s : Side, IsClosed (Lo (departSide J.e s.opp) ∪ K₁ ∪ (J.e.near (5 * J.L))ᶜ) := fun s =>
    ((hLo _).union D.closed).union (N10_9Fin.isOpen_near _ _).isClosed_compl
  have hdis : ∀ s : Side, Disjoint (Hi (departSide J.e s.opp)) (Lo (departSide J.e s.opp.opp) ∪ K₁ ∪ (J.e.near (5 * J.L))ᶜ) := by
    intro s
    refine disjoint_left.2 ?_
    rintro p hp ((h | h) | h)
    · rw [side_opp] at h
      exact disjoint_left.1 (hHL _) hp h
    · exact block_far hs D h (hHn _ hp)
    · exact h (N11_4Rot.near_sub J.e (by linarith) (hHn _ hp))
  obtain ⟨δ, hδ, hroom⟩ := chart_room (e := J.e) (L := J.L) (n := n) hL (S := (J.box .redraw).X.broad) hs.last hs.stay (fun s => hHi _) hlo hdis hη hK
  refine ⟨δ, hδ, fun x hx hfit U a b ℓ hU ha u hu st t hst hsl him => ?_⟩
  have X : Set1 J r n r₀ ε K₁ U₀ S x U a b ℓ u st t := ⟨hs, D, hbad x hx, hfit, hU, ha, hu, hst, hsl, him⟩
  obtain ⟨lam, u₀, al, hT⟩ := htrack _ _ _ X.cutd
  obtain ⟨y, z, hR⟩ := X.reads (hsd x hx)
  obtain ⟨γ, al', hl⟩ := hlane _ _ lam u₀ al hT
  have hout : (J.box .redraw).F.outer = (J.box .redraw).X.broad := hs.fit.box.outer
  rw [hout]
  refine hroom _ (r ∘ Side.opp) γ al' y z X.good hl hR (hs.reach ?_) ?_
  · have e : (J.box .redraw).X.broad.n - 2 + 1 = (J.box .redraw).X.broad.n - 1 := by omega
    refine hl.patch _ (by omega) 1 ⟨?_, ?_⟩ _ (hl.up 1 ⟨one_pos, le_rfl⟩).le ?_
    · have := hl.mono ((J.box .redraw).X.broad.n - 2) (by omega)
      rwa [e, hl.last] at this
    · rw [e, hl.last]
    · rw [sub_self, norm_zero]; positivity
  · rw [X.goal_eq]
    exact end_near _ _

end IGBlueprint.Lib.N11_4Sdp.Rr
