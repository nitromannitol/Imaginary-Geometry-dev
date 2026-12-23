import IGBlueprint.Lib.N11_4GeoFamily
import IGBlueprint.Lib.N11_4FixedChart
import IGBlueprint.Lib.S2_N11_4Repaired
import IGBlueprint.Lib.N10_9CpFin
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N11_4Route
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N46_1LoopZero

/-!
# Node 11.4: the data of one label

One cell and one small compact piece of its arcs give the box, the two tubes, the compact family of
arcs, the compact family of crossings and the fixed chart of a label.  Everything of the label is near
every chord which has its arc in the piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4La
open IGBlueprint IGBlueprint.Lib
open N11_4Md N11_4Ar N11_4Ce N11_4Fam
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

variable {e : End} {L r n1 n2 r' : ℝ} {μ : Curve}

def broad (C : Cell e L r n1 n2 μ) : Tube := tubeOf e C.H μ C.p C.ρ L n1 C.M

def longer (C : Cell e L r n1 n2 μ) : Tube := tubeOf e C.H μ C.p C.ρ L n2 C.K

/-- A small compact piece of the arcs of a cell. -/
def piece (C : Cell e L r n1 n2 μ) (Λ : Set Curve) (c : Curve) (r' : ℝ) : Set Curve :=
  arcs e C.H L (Λ ∩ closedBall μ (C.η / 2)) ∩ closedBall c r'

/-- The part of the box which holds the crossings. -/
def thin : Set ℂ := {z ∈ EndBox.frame | z.re ∈ Icc (0 : ℝ) 2 ∧ |z.im| ≤ 1 / 2}

/-- The arcs of the members of `P` from `v` to `w` inside the thin part of the box. -/
def crossings (B : EndBox) (P : Set Curve) : Set Curve :=
  N11_4As.parts P ∩ ({y | y.start ∈ B.v} ∩ {y | y.finish ∈ B.w} ∩ {y | y.trace ⊆ B.F '' thin})

theorem isCompact_thin : IsCompact thin := by
  refine N11_4Md.frame_compact.inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_Icc.preimage Complex.continuous_re
  · exact isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const

theorem piece_compact (C : Cell e L r n1 n2 μ) {Λ : Set Curve} (hΛ : IsCompact Λ) (c : Curve) :
    IsCompact (piece C Λ c r') :=
  (isCompact_arcsOf e C.H L (hΛ.inter_right isClosed_closedBall)).inter_right isClosed_closedBall

theorem crossings_compact {B : EndBox} (hB : Continuous B.F) {P : Set Curve} (hP : IsCompact P) :
    IsCompact (crossings B P) := by
  have h := N11_4As.isCompact_arcs hP (V := B.v) (W := B.w) (R := B.F '' thin)
    (isCompact_line B hB 0).isClosed (isCompact_line B hB 2).isClosed
    (isCompact_thin.image hB).isClosed (g := id) continuous_id
  have e1 : (fun x : Curve => x.map id) = id := by
    funext x
    exact N1_1.map_id x
  rwa [e1, image_id] at h

/-- The members of the family over which a label is made. -/
def Sound (e : End) (L : ℝ) (Λ : Set Curve) : Prop :=
  ∀ m ∈ Λ, ∃ c, m = model e c ∧ c.Simple ∧ Good e L m

theorem piece_arc (C : Cell e L r n1 n2 μ) {Λ : Set Curve} (hΛ : Sound e L Λ) {c x : Curve}
    (hx : x ∈ piece C Λ c r') :
    x.Simple ∧
    (Disjoint x.trace (closure (e.near (5 * L))) ∧
      ∀ u ∈ I, ∀ v ∈ I, u ≤ v → x.run u ∉ e.near (-(8 * L)) → x.run v ∉ e.near (-(6 * L))) ∧
    ((∃ u ∈ I, x.run u ∈ (box e C.H).line 4 ∧
        ∀ v ∈ Icc 0 u, x.run v ∈ (box e C.H).F '' {z ∈ EndBox.frame | |z.im| < 1}) ∧
      ∀ u ∈ I, ∀ v ∈ I, u ≤ v → x.run u ∈ (box e C.H).line (9 / 4) →
        x.run v ∉ (box e C.H).F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}) ∧
    ∀ k, 1 ≤ k →
      (k + 1 < (broad C).n → Disjoint (closure ((broad C).patch k)) x.trace) ∧
      (k + 1 < (longer C).n → Disjoint (closure ((longer C).patch k)) x.trace) := by
  have hmem : ∀ m ∈ Λ ∩ closedBall μ (C.η / 2), ∃ c, m = model e c ∧ Member e L C.η μ c := by
    intro m hm
    obtain ⟨c', hmc, hc', hg⟩ := hΛ m hm.1
    refine ⟨c', hmc, member_of_good (hmc ▸ hg) hc' ?_⟩
    rw [← hmc]
    exact (mem_closedBall.1 hm.2).trans_lt (half_lt_self C.η0)
  exact (C.arc _ hmem x hx.1).2

/-! ### The box -/

theorem box_valid' (C : Cell e L r n1 n2 μ) : (box e C.H).valid := by
  obtain ⟨σ, h⟩ := C.chart
  exact box_valid h e

theorem upper (C : Cell e L r n1 n2 μ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 10) :
    0 < (C.H z).im := by
  obtain ⟨σ, h⟩ := C.chart
  exact h.im z hz

theorem box_level (C : Cell e L r n1 n2 μ) (hL : 0 < L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 10) :
    (box e C.H).F z ≠ pt 0 ∧ (box e C.H).F z ≠ pole ∧ |level ((box e C.H).F z)| < L / 2 := by
  obtain ⟨h1, h2⟩ := C.lev z hz
  have h3 : pt (C.H z) ≠ pole := OnePoint.coe_ne_infty _
  rw [box_F]
  cases e
  · exact ⟨h2, h3, h1⟩
  have hw : C.H z ≠ 0 := fun h => h2 (by rw [h])
  refine ⟨fun h => h3 ?_, fun h => h2 ?_, ?_⟩
  · exact (N10_8Fin.exch_eq_zero).1 h
  · exact (N10_8Fin.exch_eq_pole).1 h
  · change |level (exchange (pt (C.H z)))| < L / 2
    rw [N10_8Fin.level_exch h2 h3, abs_neg]
    exact h1

theorem area_band (C : Cell e L r n1 n2 μ) (hL : 0 < L) : (box e C.H).area ⊆ band 0 (L / 2) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2, h3⟩ := box_level C hL (frame_ball hz)
  obtain ⟨h4, h5⟩ := abs_lt.1 h3
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h2 h
    · linarith
  · rintro (h | ⟨-, h⟩)
    · exact h1 h
    · linarith

theorem patch0_closure (C : Cell e L r n1 n2 μ) :
    closure ((box e C.H).F '' boxPatch) ⊆ (box e C.H).F '' {z ∈ EndBox.frame | |z.im| ≤ 2} := by
  have hc : IsCompact {z ∈ EndBox.frame | |z.im| ≤ 2} :=
    N11_4Md.frame_compact.inter_right
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  refine closure_minimal (image_mono fun z hz => ?_)
    (hc.image (box_cont e C.H)).isClosed
  have h := boxPatch_frame hz
  exact ⟨h, hz.2.le⟩

theorem fixed_chart (C : Cell e L r n1 n2 μ) :
    ∃ f : ChordData, f.good ∧ f.w = Word.bare ∧ f.launch = (box e C.H).F ⟨3, 0⟩ ∧
      f.goal = (box e C.H).F ⟨-1, 0⟩ ∧
      f.region = (box e C.H).F '' {z : ℂ | z.re ∈ Ioo (-1) 3 ∧ |z.im| < 2} := by
  refine N11_4FC.exists_fixed C.H e (r := 3) (by norm_num) fun z hz => upper C ?_
  have hsub : closure (N11_4FC.rect 3) ⊆ {z : ℂ | z.re ∈ Icc (-1) 3 ∧ |z.im| ≤ 2} := by
    refine closure_minimal (fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩) ?_
    exact (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hsub hz
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have : |z.re| ≤ 3 := abs_le.2 ⟨by linarith, h2⟩
  linarith

/-! ### The tubes -/

/-- What the two tubes of a cell have. -/
theorem tube_of_cell (C : Cell e L r n1 n2 μ) (hL : 0 < L) {n : ℝ} (hn : 1 ≤ n) {M : ℕ}
    (hM : M ≤ C.K) :
    let T := tubeOf e C.H μ C.p C.ρ L n M
    T.valid ∧ T.n = M + 2 ∧ T.patch 0 = (box e C.H).F '' boxPatch ∧
      T.patch (T.n - 1) = e.near (n * L) ∧ Disjoint (T.patch 0) (e.near (n * L)) ∧
      (∀ k < T.n, T.patch k ⊆ e.near (-L)) ∧
      (∀ k, 1 ≤ k → Disjoint (T.patch k) ((box e C.H).F '' rearSet)) ∧
      (∀ c, T.follows c → Disjoint c.trace (box e C.H).w) ∧
      ∀ c, T.follows c → c.start ∈ (box e C.H).v → (box e C.H).exterior c.rev :=
  tube_facts e hL C.lev hn fun i hi => C.disc i (hi.trans_le hM)

/-- The squares of the box lie in the first patch and miss the later ones. -/
theorem route_tube (C : Cell e L r n1 n2 μ) (hL : 0 < L) {n : ℝ} (hn : 1 ≤ n) {M : ℕ}
    (hM : M ≤ C.K) :
    let T := tubeOf e C.H μ C.p C.ρ L n M
    (∀ ρ < (1 / 2 : ℝ), (box e C.H).F '' N11_4Ro.square ρ ⊆ T.patch 0) ∧
      ∀ i, 1 ≤ i → i < T.n → ∀ ρ < (1 / 2 : ℝ),
        Disjoint (T.patch i) ((box e C.H).F '' N11_4Ro.square ρ) := by
  intro T
  obtain ⟨-, -, h0, -, -, -, h1, -⟩ := tube_of_cell C hL hn hM
  refine ⟨fun ρ hρ => ?_, fun i hi _ ρ hρ => (h1 i hi).mono_right (image_mono ?_)⟩
  · rw [h0]
    refine image_mono fun z hz => ?_
    obtain ⟨⟨a, b⟩, c⟩ := hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro z ⟨⟨a, b⟩, c⟩
    have d := abs_le.1 c
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, a⟩
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem patch_mid (C : Cell e L r n1 n2 μ) {n : ℝ} {M k : ℕ} (hk : k ≠ 0) (hkM : k ≤ M) :
    (tubeOf e C.H μ C.p C.ρ L n M).patch k ⊆
      N11_4D.disc (e.turn (μ.run (C.p (k - 1)))) C.ρ := by
  unfold tubeOf
  rw [N11_4Tu.patch_disc hk hkM]
  exact sdiff_subset

/-! ### The crossing belongs to the label -/

/-- The first passage through `w` of the arc of a passing chord, if it goes across the box, is one of
the crossings of the label. -/
theorem cross_mem (C : Cell e L r n1 n2 μ) {P : Set Curve} {d : Curve} (hd : d.Simple)
    (hp : N11_4P.Passing (box e C.H) d) {α β : ℝ} (hα : α ∈ I) (hβ : β ∈ I) (hαβ : α < β)
    (hP : d.part α β ∈ P)
    (ha : (box e C.H).across ((d.part α β).through (box e C.H).w)) :
    (d.part α β).through (box e C.H).w ∈ crossings (box e C.H) P := by
  have hwc : IsClosed (box e C.H).w := (isCompact_line _ (box_cont e C.H) 2).isClosed
  set y := d.part α β with hy
  have hsegy : y = N11_3Fin.seg y.run 0 1 := N11_3Fin.seg_run y
  obtain ⟨t, ht, -, -, hthr⟩ := N11_3Fin.seg_through (N11_3Fin.run_cont y) N11_3Fin.I0 N11_3Fin.I1
    hwc
  have e1 : (0 : ℝ) + (1 - 0) * t = t := by ring
  rw [e1, ← hsegy] at hthr
  have hthr' : y.through (box e C.H).w = y.part 0 t := hthr
  rw [hthr'] at ha ⊢
  have hthin : (y.part 0 t).trace ⊆ (box e C.H).F '' {z ∈ EndBox.frame |
      z.re ∈ Icc (0 : ℝ) 2 ∧ |z.im| ≤ 1 / 2} :=
    N11_4Th.thin_of_across (box_valid' C) hd hp hα hβ hαβ ht ha
  refine ⟨⟨y, hP, 0, N11_3Fin.I0, t, ht, ht.1, rfl⟩, ⟨?_, ha.2.2.1⟩, hthin⟩
  exact ha.2.1

theorem crossings_good {B : EndBox} {P : Set Curve} (hP : ∀ x ∈ P, x.Simple)
    (hB : InjOn B.F EndBox.frame) {c : Curve} (hc : c ∈ crossings B P) :
    N11_4R.Crosses B c ∧ c.finish ∈ B.F '' {z : ℂ | z.re = 2 ∧ |z.im| ≤ 1 / 2} := by
  obtain ⟨⟨m, hm, a, ha, b, hb, hab, rfl⟩, ⟨h1, h2⟩, h3⟩ := hc
  have hdis : Disjoint B.v B.w := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩ ⟨w, ⟨hw, h2'⟩, hwz⟩
    have := hB hw hz hwz
    rw [this, h0] at h2'
    norm_num at h2'
  have hab' : a < b := by
    refine hab.lt_of_ne fun h => ?_
    have hG : ContinuousOn m.run I := N11_3Fin.run_cont m
    have hends := N11_3Fin.seg_ends hG ha hb
    have hsame : (m.part a b).start = (m.part a b).finish := by
      change (N11_3Fin.seg m.run a b).start = (N11_3Fin.seg m.run a b).finish
      rw [hends.1, hends.2, h]
    exact disjoint_left.1 hdis h1 (hsame ▸ h2)
  have hs : (m.part a b).Simple := by
    have hsm := hP m hm
    have hmem : ∀ x ∈ I, a + (b - a) * x ∈ I := fun x hx =>
      ⟨add_nonneg ha.1 (mul_nonneg (sub_nonneg.2 hab) hx.1), by
        have := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hab)
        linarith [hb.2]⟩
    have hG : ContinuousOn (fun x => m.run (a + (b - a) * x)) I :=
      (N11_3Fin.run_cont m).comp (by fun_prop) hmem
    have hi : InjOn (fun x => m.run (a + (b - a) * x)) I := fun x hx z hz h => by
      have h' := hsm (hmem x hx) (hmem z hz) h
      exact mul_left_cancel₀ (sub_ne_zero.2 hab'.ne') (add_left_cancel h')
    obtain ⟨θ, θm, -, θI, -, -, -, θr⟩ := run_ofFun_inj hG hi
    change (Curve.ofFun fun x => m.run (a + (b - a) * x)).Simple
    intro x hx z hz h
    rw [θr x hx, θr z hz] at h
    exact θm.injOn hx hz (hi (θI hx) (θI hz) h)
  refine ⟨⟨hs, h1, h2, h3.trans (image_mono fun z hz => ?_)⟩, ?_⟩
  · have him : |z.im| < 1 := lt_of_le_of_lt hz.2.2 (by norm_num)
    exact ⟨⟨hz.1, him⟩, hz.2.1⟩
  · obtain ⟨w, hw, hwz⟩ := h2
    obtain ⟨z, hz, hzz⟩ := h3 (show (m.part a b).finish ∈ (m.part a b).trace from
      ⟨1, N11_3Fin.I1, rfl⟩)
    have hzw : z = w := hB hz.1 hw.1 (hzz.trans hwz.symm)
    exact ⟨z, ⟨hzw ▸ hw.2, hz.2.2⟩, hzz⟩

/-! ### Closeness -/

theorem level_close {w z : Sph} (hw0 : w ≠ pt 0) (hw1 : w ≠ pole) (hz0 : z ≠ pt 0)
    (hz1 : z ≠ pole) (h : ‖value z - value w‖ < 1 / 2 * ‖value w‖) : |level z - level w| ≤ 1 := by
  have pos : ∀ p : Sph, p ≠ pt 0 → p ≠ pole → 0 < ‖value p‖ := by
    intro p h0 h1
    refine norm_pos_iff.2 fun hv => h0 ?_
    rw [← N17_2Chart.pt_value h1, hv]
  have a := pos w hw0 hw1
  have b := pos z hz0 hz1
  have h1 : ‖value z‖ ≤ ‖value w‖ + ‖value z - value w‖ := by
    have := norm_add_le (value w) (value z - value w)
    rwa [add_sub_cancel] at this
  have h2 : ‖value w‖ ≤ ‖value z‖ + ‖value z - value w‖ := by
    have := norm_sub_le (value z) (value z - value w)
    rwa [sub_sub_cancel] at this
  have h3 : ‖value z‖ / ‖value w‖ ≤ 2 := (div_le_iff₀ a).2 (by linarith)
  have h4 : ‖value w‖ / ‖value z‖ ≤ 2 := (div_le_iff₀ b).2 (by linarith)
  have h5 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h6 := Real.log_le_log (div_pos b a) h3
  have h7 := Real.log_le_log (div_pos a b) h4
  rw [Real.log_div b.ne' a.ne'] at h6
  rw [Real.log_div a.ne' b.ne'] at h7
  change |Real.log ‖value z‖ - Real.log ‖value w‖| ≤ 1
  rw [abs_le]
  constructor <;> linarith

/-- The smallness of a cell: below the radius `δ` points at bounded level are relatively close. -/
structure Scale (ρ L δ r r' : ℝ) : Prop where
  L1 : 1 ≤ L
  δ0 : 0 < δ
  rel : ∀ z z' : Sph, z ≠ pt 0 → z ≠ pole → |level z| ≤ 25 * L → sdist z z' < δ →
    z' ≠ pt 0 ∧ z' ≠ pole ∧ ‖value z' - value z‖ < min ρ (1 / 2) * ‖value z‖
  r4 : r ≤ δ / 4
  r'4 : r' ≤ δ / 4

/-- `S` stays in the levels `|·| < 30L`, each of its points within the relative distance `ρ` of `c`. -/
def Near (ρ L : ℝ) (S : Set Sph) (c : Curve) : Prop :=
  ∀ z ∈ S, z ≠ pt 0 ∧ z ≠ pole ∧ |level z| < 30 * L ∧
    ∃ z' ∈ c.trace, z' ≠ pt 0 ∧ z' ≠ pole ∧ ‖value z' - value z‖ < ρ * ‖value z‖

theorem near_of {ρ δ r r' : ℝ} (hs : Scale ρ L δ r r') {S : Set Sph} {c : Curve}
    (h : ∀ z ∈ S, z ≠ pt 0 ∧ z ≠ pole ∧ |level z| ≤ 25 * L ∧ ∃ z' ∈ c.trace, sdist z z' < δ) :
    Near ρ L S c := by
  intro z hz
  obtain ⟨h0, h1, h2, z', hz', hd⟩ := h z hz
  obtain ⟨h3, h4, h5⟩ := hs.rel z z' h0 h1 h2 hd
  have hL := hs.L1
  refine ⟨h0, h1, by linarith, z', hz', h3, h4, h5.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)

theorem level_turn {p : Sph} (h0 : e.turn p ≠ pt 0) (h1 : e.turn p ≠ pole) :
    p ≠ pt 0 ∧ p ≠ pole ∧ |level p| = |level (e.turn p)| := by
  obtain ⟨h2, h3⟩ := mem_of_turn (e := e) ⟨h0, h1⟩
  refine ⟨h2, h3, ?_⟩
  cases e
  · rfl
  · change |level p| = |level (exchange p)|
    rw [N10_8Fin.level_exch h2 h3, abs_neg]

/-- The points of an arc of a piece are away from the two points and at bounded level. -/
theorem piece_level (C : Cell e L r n1 n2 μ) (hL : 0 < L) {Λ : Set Curve} (hΛ : Sound e L Λ)
    {c x : Curve} (hx : x ∈ piece C Λ c r') {q : Sph} (hq : q ∈ x.trace) :
    q ≠ pt 0 ∧ q ≠ pole ∧ |level q| ≤ 25 * L := by
  have hstaged := (piece_arc C hΛ hx).2.1.1
  obtain ⟨w, hw, rfl⟩ := hx.1
  have htr : (w.map e.turn).trace = e.turn '' w.trace := N30_2Trace.trace_map w (turn_cont e)
  change q ∈ (w.map e.turn).trace at hq
  have hq' := hq
  rw [htr] at hq'
  obtain ⟨p, hp, rfl⟩ := hq'
  have h1 : ¬ high (20 * L) p := hw.2.2 hp
  have h2 : ¬ low (-(5 * L)) p := by
    intro h
    refine disjoint_left.1 hstaged hq (subset_closure ?_)
    rw [mem_near, turn_turn]
    exact h
  have h3 : high (-(6 * L)) p := high_of_not_low (by linarith) h2
  have h4 : low (21 * L) p := low_of_not_high (by linarith) h1
  obtain ⟨h5, h6⟩ := ne_of_high_low h3 h4
  have h7 : |level p| ≤ 25 * L := by
    have h8 : -(6 * L) < level p := by
      rcases h3 with h | ⟨-, h⟩
      · exact absurd h h6
      · exact h
    have h9 : level p < 21 * L := by
      rcases h4 with h | ⟨-, h⟩
      · exact absurd h h5
      · exact h
    rw [abs_le]
    constructor <;> linarith
  have h10 : e.turn (e.turn p) = p := turn_turn e p
  obtain ⟨h11, h12, h13⟩ := level_turn (e := e) (p := e.turn p) (by rwa [h10]) (by rwa [h10])
  rw [h10] at h13
  exact ⟨h11, h12, h13 ▸ h7⟩

variable {ρ δ : ℝ} {Λ : Set Curve} {c₀ y c : Curve}

/-- The arcs of a piece are near every chord which contains one of them. -/
theorem near_arcs (C : Cell e L r n1 n2 μ) (hs : Scale ρ L δ r r') (hΛ : Sound e L Λ)
    (hy : y ∈ piece C Λ c₀ r') (hyc : y.trace ⊆ c.trace) {x : Curve} (hx : x ∈ piece C Λ c₀ r')
    {S : Set Sph} (hS : S ⊆ x.trace) : Near ρ L S c := by
  have hL : 0 < L := by have := hs.L1; linarith
  refine near_of hs fun z hz => ?_
  obtain ⟨h0, h1, h2⟩ := piece_level C hL hΛ hx (hS hz)
  have hxy : dist x y < δ := by
    have h3 : dist x c₀ ≤ r' := mem_closedBall.1 hx.2
    have h4 : dist y c₀ ≤ r' := mem_closedBall.1 hy.2
    have h5 := dist_triangle_right x y c₀
    have h6 := hs.r'4
    have h7 := hs.δ0
    linarith
  obtain ⟨z', hz', hd⟩ := N11_4Th.near_of_dist hxy z (hS hz)
  exact ⟨h0, h1, h2, z', hyc hz', hd⟩

/-- The box is near every chord which contains an arc of the piece. -/
theorem near_box (C : Cell e L r n1 n2 μ) (hs : Scale ρ L δ r r') (hy : y ∈ piece C Λ c₀ r')
    (hv : y.start ∈ (box e C.H).v) (hyc : y.trace ⊆ c.trace) {S : Set Sph}
    (hS : S ⊆ (box e C.H).F '' closedBall (0 : ℂ) 10) : Near ρ L S c := by
  have hL : 0 < L := by have := hs.L1; linarith
  have close : ∀ w ∈ closedBall (0 : ℂ) 10, sdist (e.turn C.q) ((box e C.H).F w) < r := by
    intro w hw
    rw [box_F, sdist_turn]
    exact C.near w hw
  refine near_of hs fun z hz => ?_
  obtain ⟨w, hw, rfl⟩ := hS hz
  obtain ⟨h0, h1, h2⟩ := box_level C hL hw
  refine ⟨h0, h1, by linarith, y.start, hyc ⟨0, N11_3Fin.I0, rfl⟩, ?_⟩
  obtain ⟨v, ⟨hv1, -⟩, hv2⟩ := hv
  have h3 := close w hw
  have h4 := close v (frame_ball hv1)
  rw [hv2] at h4
  have h5 : sdist ((box e C.H).F w) y.start ≤
      sdist ((box e C.H).F w) (e.turn C.q) + sdist (e.turn C.q) y.start :=
    CurveBorel.sdist_triangle _ _ _
  have h6 : sdist ((box e C.H).F w) (e.turn C.q) = sdist (e.turn C.q) ((box e C.H).F w) :=
    CurveBorel.sdist_comm _ _
  have h7 := hs.r4
  have h8 := hs.δ0
  linarith

/-- A patch of a tube which `c` follows, other than the first and the last, is near `c`. -/
theorem near_patch (C : Cell e L r n1 n2 μ) (hs : Scale ρ L δ r r') {n : ℝ} {M k : ℕ}
    (hM : M ≤ C.K) (hk : k ≠ 0) (hkM : k ≤ M)
    (hf : (tubeOf e C.H μ C.p C.ρ L n M).follows c) :
    Near ρ L ((tubeOf e C.H μ C.p C.ρ L n M).patch k) c := by
  have hL : 0 < L := by have := hs.L1; linarith
  set T := tubeOf e C.H μ C.p C.ρ L n M with hT
  have hsub := patch_mid C (n := n) hk hkM
  set w := e.turn (μ.run (C.p (k - 1))) with hw
  have hiK : k - 1 < C.K := by omega
  have hwd : w ∈ N11_4D.disc w C.ρ := by
    change sdist w w < C.ρ
    rw [CurveBorel.sdist_self]
    exact C.ρ0
  have hwn := (C.disc (k - 1) hiK hwd).1
  rw [mem_near, neg_neg, hw, turn_turn] at hwn
  have hwh := C.centre (k - 1) (by omega)
  obtain ⟨h0, h1⟩ := ne_of_high_low hwh hwn
  have hwl : |level (μ.run (C.p (k - 1)))| ≤ 21 * L := by
    have h2 : -(21 * L) < level (μ.run (C.p (k - 1))) := by
      rcases hwh with h | ⟨-, h⟩
      · exact absurd h h1
      · exact h
    have h3 : level (μ.run (C.p (k - 1))) < L := by
      rcases hwn with h | ⟨-, h⟩
      · exact absurd h h0
      · exact h
    rw [abs_le]
    constructor <;> linarith
  have h10 : e.turn w = μ.run (C.p (k - 1)) := turn_turn e _
  obtain ⟨hw0, hw1, hwe⟩ := level_turn (e := e) (p := w) (by rwa [h10]) (by rwa [h10])
  rw [h10] at hwe
  have hρδ : C.ρ < δ := by
    have := C.ρr
    have := hs.r4
    have := hs.δ0
    linarith
  obtain ⟨a, -, ha⟩ := hf
  have hkn : k < T.n := by
    change k < M + 2
    omega
  obtain ⟨s, hsk, hsc⟩ : ∃ s, s ∈ T.patch k ∧ s ∈ c.trace := by
    have h : (c.part (a k) (a (k + 1))).start ∈ (c.part (a k) (a (k + 1))).trace :=
      ⟨0, N11_3Fin.I0, rfl⟩
    exact ⟨_, ha k hkn h, N46_1.part_trace_subset _ _ _ h⟩
  refine near_of hs fun z hz => ?_
  have hzd : sdist w z < C.ρ := hsub hz
  obtain ⟨hz0, hz1, hzv⟩ := hs.rel w z hw0 hw1 (by rw [hwe]; linarith) (hzd.trans hρδ)
  refine ⟨hz0, hz1, ?_, s, hsc, ?_⟩
  · have hrel : ‖value z - value w‖ < 1 / 2 * ‖value w‖ :=
      hzv.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have h := level_close hw0 hw1 hz0 hz1 hrel
    have h' : |level w| ≤ 21 * L := hwe ▸ hwl
    have h2 := abs_sub_abs_le_abs_sub (level z) (level w)
    have := hs.L1
    linarith
  · have hsd : sdist w s < C.ρ := hsub hsk
    have h5 : sdist z s ≤ sdist z w + sdist w s := CurveBorel.sdist_triangle _ _ _
    have h6 : sdist z w = sdist w z := CurveBorel.sdist_comm _ _
    have := C.ρr
    have := hs.r4
    have := hs.δ0
    linarith

/-! ### What follows the last visit to `v` -/

theorem fromV_part {E : EndBox} (hE : E.valid) (z : Curve) : ∃ σ ∈ I, E.fromV z = z.part σ 1 := by
  obtain ⟨T, σ, hc, -⟩ := N11_3Fin.exists_cut hE z
  have hσ : σ ∈ I := ⟨hc.σ_mem.1, hc.σ_mem.2.trans hc.T_mem.2⟩
  refine ⟨σ, hσ, ?_⟩
  have h := N11_3Fin.seg_after (F := z.run) (N11_3Fin.run_cont z) N11_3Fin.I0 N11_3Fin.I1 hσ
  have e1 : (0 : ℝ) + (1 - 0) * σ = σ := by ring
  rw [e1, ← N11_3Fin.seg_run] at h
  change z.after (E.toV z) = _
  rw [hc.toV]
  exact h

/-! ### The crossing of a chord which uses the label -/

theorem start_of_map (c : Curve) {f : Sph → Sph} (hf : Continuous f) : (c.map f).start = f c.start :=
  N53_2Fin.start_map_on hf.continuousOn

theorem piece_start (C : Cell e L r n1 n2 μ) {Λ : Set Curve} {c x : Curve}
    (hx : x ∈ piece C Λ c r') : x.start ∈ (box e C.H).v := by
  obtain ⟨y, ⟨⟨-, ⟨h0, -⟩, -⟩, rfl⟩⟩ := hx.1
  rw [start_of_map y (turn_cont e)]
  exact h0

theorem trace_outward (e : End) (c : Curve) : (e.outward c).trace = c.trace := by
  cases e
  · rfl
  · exact N10_7Fin.rev_trace c

/-- Every arc of a piece is an arc of a chord which crosses the box once. -/
theorem piece_repr (C : Cell e L r n1 n2 μ) {Λ : Set Curve} (hΛ : Sound e L Λ) {c x : Curve}
    (hx : x ∈ piece C Λ c r') :
    ∃ (d : Curve) (α β : ℝ), d.Simple ∧ α ∈ I ∧ β ∈ I ∧ α < β ∧ x = d.part α β ∧
      N11_4P.Passing (box e C.H) d := by
  have hmem : ∀ m ∈ Λ ∩ closedBall μ (C.η / 2), ∃ c, m = model e c ∧ Member e L C.η μ c := by
    intro m hm
    obtain ⟨c', hmc, hc', hg⟩ := hΛ m hm.1
    refine ⟨c', hmc, member_of_good (hmc ▸ hg) hc' ?_⟩
    rw [← hmc]
    exact (mem_closedBall.1 hm.2).trans_lt (half_lt_self C.η0)
  obtain ⟨⟨c1, α, β, hm, -, hα, hαβ, hβ, hx'⟩, -⟩ := C.arc _ hmem x hx.1
  set d := e.outward c1 with hd
  have hds : d.Simple := simple_outward e hm.simple
  have ends : (model e c1).run 0 = e.turn (d.run 0) ∧ (model e c1).run 1 = e.turn (d.run 1) := by
    have h := N11_3Fin.ends_ofFun (F := fun x => e.turn (d.run x))
      ((turn_cont e).comp_continuousOn (N11_3Fin.run_cont d))
    have hmd : model e c1 = Curve.ofFun (fun x => e.turn (d.run x)) := rfl
    have h0 : (model e c1).run 0 = (model e c1).start := rfl
    have h1 : (model e c1).run 1 = (model e c1).finish := rfl
    rw [h0, h1, hmd]
    exact h
  have hfit : Fit e L C.η μ d 0 1 := by
    refine ⟨hds, le_rfl, zero_lt_one, le_rfl, ?_, ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
    · rw [middle_whole]
      exact hm.near
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rw [← ends.1]
      exact hm.first
    · obtain rfl : t = 1 := le_antisymm ht.2 ht.1
      rw [← ends.2]
      exact hm.last
  exact ⟨d, α, β, hds, ⟨hα.le, (hαβ.trans hβ).le⟩, ⟨(hα.trans hαβ).le, hβ.le⟩, hαβ, hx',
    (C.fit d 0 1 hfit).1⟩

/-- The first passage through `w` of what follows the last `v` is the crossing. -/
theorem through_fromV_box {E : EndBox} (hE : E.valid) (z : Curve) :
    (E.fromV z).through E.w = E.crossing z := by
  have hz := N11_3Fin.run_cont z
  obtain ⟨T, σ, c, hTw, -⟩ := N11_3Fin.exists_cut hE z
  have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hf : E.fromV z = N11_3Fin.seg z.run σ 1 := by
    unfold EndBox.fromV
    rw [c.toV]
    have h := N11_3Fin.seg_after (F := z.run) hz N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run z, show (0 : ℝ) + (1 - 0) * σ = σ by ring] at h
    exact h
  obtain ⟨x, hx, h1, h2, h3⟩ :=
    N11_3Fin.seg_through hz hσ N11_3Fin.I1 (N11_3Fin.w_closed hE)
  rw [hf, h3, c.cross]
  congr 1
  have mul : σ + (1 - σ) * x ≤ T := by
    by_contra k
    rw [not_le] at k
    have T1 : T < 1 := k.trans_le (N11_3Fin.mid_mem hσ N11_3Fin.I1 hx).2
    have σ1 : 0 < 1 - σ := by linarith [c.σ_mem.2]
    set y := (T - σ) / (1 - σ) with hy
    have e : σ + (1 - σ) * y = T := by rw [hy, mul_div_cancel₀ _ σ1.ne']; ring
    have yI : y ∈ unitInterval :=
      ⟨div_nonneg (by linarith [c.σ_mem.2]) σ1.le, (div_le_one σ1).2 (by linarith)⟩
    have yx : y < x := by
      rw [hy, div_lt_iff₀ σ1]
      nlinarith
    exact h1 y yI yx (e ▸ hTw T1)
  refine le_antisymm mul (not_lt.1 fun k => ?_)
  have x1 : x < 1 := by
    refine lt_of_le_of_ne hx.2 fun h => ?_
    rw [h, mul_one, add_sub_cancel] at k
    exact absurd c.T_mem.2 (not_le.2 k)
  exact c.w_off _ (N11_3Fin.mid_mem hσ N11_3Fin.I1 hx) k (h2 x1)

/-- A chord which passes the box and whose first arc to the set `A` lies in the piece has its
crossing among the crossings of the piece. -/
theorem crossing_mem (C : Cell e L r n1 n2 μ) {Λ : Set Curve} (hΛ : Sound e L Λ) {c d : Curve}
    (hp : (box e C.H).passes d) {A : Set Sph}
    (hy : ((box e C.H).fromV d).through A ∈ piece C Λ c r') :
    (box e C.H).crossing d ∈ crossings (box e C.H) (piece C Λ c r') ∧
      (((box e C.H).fromV d).through A).trace ⊆ d.trace := by
  set B := box e C.H with hB
  set x := B.fromV d with hx
  set y := x.through A with hydef
  have hBv : B.valid := box_valid' C
  have hsub : y.trace ⊆ d.trace := by
    obtain ⟨σ, -, hσ⟩ := fromV_part hBv d
    refine (N46_1.part_trace_subset x 0 _).trans ?_
    rw [hx, hσ]
    exact N46_1.part_trace_subset d σ 1
  refine ⟨?_, hsub⟩
  have hwc : IsClosed B.w := (isCompact_line _ (box_cont e C.H) 2).isClosed
  obtain ⟨q, hq, hqw⟩ := N11_4Th.meets_w (box_inj e C.H) (box_openEmbedding e C.H)
    (piece_start C hy) (piece_arc C hΛ hy).2.2.1.1
  have h1 : y.through B.w = x.through B.w :=
    N11_4Th.through_of_meets hwc (N15_3G1Cut.firstTime_mem x A) ⟨q, hq, hqw⟩
  have h2 : y.through B.w = B.crossing d := h1.trans (through_fromV_box hBv d)
  obtain ⟨t, ht, -, -, hthr⟩ := N11_3Fin.seg_through (N11_3Fin.run_cont y) N11_3Fin.I0 N11_3Fin.I1
    hwc
  have e1 : (0 : ℝ) + (1 - 0) * t = t := by ring
  rw [e1, ← N11_3Fin.seg_run y] at hthr
  have h3 : B.crossing d = y.part 0 t := h2.symm.trans hthr
  have hac : B.across (y.part 0 t) := h3 ▸ hp.2.1
  obtain ⟨d1, α, β, hd1, hα, hβ, hαβ, hy1, hP1⟩ := piece_repr C hΛ hy
  have hthin : (y.part 0 t).trace ⊆ B.F '' thin := by
    have h := N11_4Th.thin_of_across hBv hd1 hP1 hα hβ hαβ ht (hy1 ▸ hac)
    rw [← hy1] at h
    exact h
  rw [h3]
  exact ⟨⟨y, hy, 0, N11_3Fin.I0, t, ht, ht.1, rfl⟩, ⟨hac.2.1, hac.2.2.1⟩, hthin⟩

end IGBlueprint.Lib.N11_4La
