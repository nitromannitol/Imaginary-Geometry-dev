import IGBlueprint.Lib.N11_4GeoCell
import IGBlueprint.Lib.N11_4GeoThin
import IGBlueprint.Lib.N11_4GeoWitness
import IGBlueprint.Lib.N11_4GeoRel
import IGBlueprint.Lib.N10_8FinSym
import IGBlueprint.Lib.N15_1Screen

/-!
# Node 11.4: the model chords of a family and their finitely many cells

The models of the chords of one compact family which satisfy the gates form a compact set.  Every member
has a box and two tubes at a point of the middle window, and finitely many of these cells are enough.
The arcs in one cell are cut into finitely many small compact pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Fam
open IGBlueprint IGBlueprint.Lib
open N11_4Md N11_4Ar N11_4Ce
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The models of the members of `K` which keep the gates `g` and start and end far enough. -/
def Fam (e : End) (L : ℝ) {ι : Type} (g : ι → ℝ) (K : Set Curve) : Set Curve :=
  model e '' K ∩ ({m | ¬ high (-(40 * L)) m.start} ∩ {m | ¬ low (40 * L) m.finish} ∩
    ⋂ i, {m | noReturn (g i) (L / 10) m})

theorem fam_compact {K : Set Curve} (hK : compactCurves K) (e : End) (L : ℝ) {ι : Type}
    (g : ι → ℝ) : IsCompact (Fam e L g K) :=
  isCompact_models hK e g _ _ _

theorem low_of_not_high {p : Sph} {h h' : ℝ} (hh : h < h') (hp : ¬ high h p) : low h' p := by
  by_cases h0 : p = pt 0
  · exact Or.inl h0
  refine Or.inr ⟨fun hq => hp (Or.inl hq), ?_⟩
  exact (not_lt.1 fun hl => hp (Or.inr ⟨h0, hl⟩)).trans_lt hh

theorem high_of_not_low {p : Sph} {h h' : ℝ} (hh : h' < h) (hp : ¬ low h p) : high h' p := by
  by_cases h0 : p = pole
  · exact Or.inl h0
  have h1 : p ≠ pt 0 := fun hq => hp (Or.inl hq)
  refine Or.inr ⟨h1, hh.trans_le ?_⟩
  exact not_lt.1 fun hl => hp (Or.inr ⟨h0, hl⟩)

/-- What a member of the family is. -/
structure Good (e : End) (L : ℝ) (m : Curve) : Prop where
  simple : m.Simple
  first : low (-(30 * L)) (m.run 0)
  last : high (30 * L) (m.run 1)
  ret : noReturn 0 (L / 10) m
  deep : noReturn (-(20 * L)) (L / 10) m
  ret4 : noReturn (-(4 * L)) (L / 10) m
  ret7 : noReturn (7 * L) (L / 10) m

theorem good_of_fam {e : End} {L : ℝ} (hL : 0 < L) {ι : Type} {g : ι → ℝ} {K : Set Curve}
    (hs : ∀ c ∈ K, c.Simple) (h0 : ∃ i, g i = 0) (h20 : ∃ i, g i = -(20 * L))
    (h4 : ∃ i, g i = -(4 * L)) (h7 : ∃ i, g i = 7 * L) {m : Curve} (hm : m ∈ Fam e L g K) :
    Good e L m ∧ ∃ c ∈ K, m = model e c := by
  obtain ⟨⟨c, hc, rfl⟩, ⟨h1, h2⟩, h3⟩ := hm
  have h3' : ∀ i, noReturn (g i) (L / 10) (model e c) := fun i => mem_iInter.1 h3 i
  have gate : ∀ x : ℝ, (∃ i, g i = x) → noReturn x (L / 10) (model e c) := by
    rintro x ⟨i, rfl⟩
    exact h3' i
  have hsimple : (model e c).Simple := by
    have h : model e c = (e.outward c).map e.turn := rfl
    have hd := simple_outward e (hs c hc)
    have hG : ContinuousOn (fun x => e.turn ((e.outward c).run x)) I :=
      (turn_cont e).comp_continuousOn (N11_3Fin.run_cont _)
    have hi : InjOn (fun x => e.turn ((e.outward c).run x)) I := fun x hx y hy hxy =>
      hd hx hy (turn_inj e hxy)
    obtain ⟨θ, θm, -, θI, -, -, -, θr⟩ := run_ofFun_inj hG hi
    have h' : model e c = Curve.ofFun (fun x => e.turn ((e.outward c).run x)) := h
    rw [h']
    intro x hx y hy hxy
    rw [θr x hx, θr y hy] at hxy
    exact θm.injOn hx hy (hi (θI hx) (θI hy) hxy)
  have hstart : (model e c).run 0 = (model e c).start := rfl
  have hfinish : (model e c).run 1 = (model e c).finish := rfl
  refine ⟨⟨hsimple, ?_, ?_, gate 0 h0, gate _ h20, gate _ h4, gate _ h7⟩, c, hc, rfl⟩
  · rw [hstart]; exact low_of_not_high (by linarith) h1
  · rw [hfinish]; exact high_of_not_low (by linarith) h2

theorem member_of_good {e : End} {L η : ℝ} {μ c : Curve} (hm : Good e L (model e c))
    (hc : c.Simple) (hd : dist (model e c) μ < η) : Member e L η μ c :=
  ⟨hc, hd, hm.first, hm.last, hm.ret4, hm.ret7⟩

/-- The window in which the boxes are placed. -/
def window (L : ℝ) : Set Sph := {q | high (-(L / 4)) q ∧ low (-(3 * L / 20)) q}

/-- The anchor of a member: a point of its trace in the window and off the real line. -/
def Anchored (L : ℝ) (m : Curve) : Prop := ∃ q ∈ m.trace, q ∈ window L ∧ q ∈ half

theorem ne_of_high_low {p : Sph} {h h' : ℝ} (hh : high h p) (hl : low h' p) :
    p ≠ pt 0 ∧ p ≠ pole := by
  have key : pt 0 ≠ pole := OnePoint.coe_ne_infty (0 : ℂ)
  constructor
  · rintro rfl
    rcases hh with h1 | ⟨h1, -⟩
    · exact key h1
    · exact h1 rfl
  · rintro rfl
    rcases hl with h1 | ⟨h1, -⟩
    · exact key h1.symm
    · exact h1 rfl

theorem level_of_good {e : End} {L : ℝ} (hL : 0 < L) {m : Curve} (hm : Good e L m) :
    ∃ s ∈ Ioo (0 : ℝ) 1, m.run s ∈ window L := by
  obtain ⟨s, hs, h1, h2⟩ := N11_4Wi.level_point m (h := -(L / 4)) (h' := -(3 * L / 20))
    (by linarith) (low_mono (by linarith) hm.first)
    (by
      rcases hm.last with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by linarith⟩)
  exact ⟨s, hs, h1, h2⟩

/-- The run of a model is the turned run of the chord, on a clock. -/
theorem model_run {e : End} {c : Curve} (hc : c.Simple) :
    ∃ θ : ℝ → ℝ, MapsTo θ I I ∧ SurjOn θ I I ∧
      ∀ x ∈ I, (model e c).run x = e.turn (c.run (flip e (θ x))) := by
  have hG : ContinuousOn (fun x => e.turn (c.run (flip e x))) I :=
    (turn_cont e).comp_continuousOn (run_flip_cont e c)
  obtain ⟨θ, -, -, θI, -, -, θs, θr⟩ := run_ofFun_inj hG (simple_model hc)
  exact ⟨θ, θI, θs, fun x hx => by rw [model_eq]; exact θr x hx⟩

/-- A chord in the open half-plane: its models are anchored. -/
theorem anchored_open {e : End} {L : ℝ} (hL : 0 < L) {c : Curve} (hc : c.Simple)
    (hh : c.trace ⊆ half) (hm : Good e L (model e c)) : Anchored L (model e c) := by
  obtain ⟨s, hs, hw⟩ := level_of_good hL hm
  have hsI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
  obtain ⟨θ, θI, -, θr⟩ := model_run (e := e) hc
  refine ⟨_, ⟨s, hsI, rfl⟩, hw, ?_⟩
  have ht : flip e (θ s) ∈ I := flip_maps e (θI hsI)
  obtain ⟨z, hz, hzq⟩ := hh (show c.run (flip e (θ s)) ∈ c.trace from ⟨_, ht, rfl⟩)
  change (model e c).run s ∈ half
  rw [θr s hsI, ← hzq]
  exact turn_half e hz

theorem mem_of_turn {e : End} {p : Sph} (h : e.turn p ≠ pt 0 ∧ e.turn p ≠ pole) :
    p ≠ pt 0 ∧ p ≠ pole := by
  cases e
  · exact h
  constructor
  · rintro rfl
    exact h.2 N17_2Ends.exchange_pt_zero
  · rintro rfl
    exact h.1 N17_2Ends.exchange_pole

/-- A chord of the closed half-plane with no interval on the line: its models are anchored. -/
theorem anchored_closed {e : End} {L : ℝ} (hL : 0 < L) {c : Curve} (hc : c.Simple)
    (hcl : c.trace ⊆ closure half) {s : Side} (hopp : Disjoint c.trace s.opp.physicalRay)
    (hni : noRealInterval c s) (hm : Good e L (model e c)) : Anchored L (model e c) := by
  obtain ⟨s₀, hs, hw⟩ := level_of_good hL hm
  have hsI : s₀ ∈ I := ⟨hs.1.le, hs.2.le⟩
  obtain ⟨θ, θI, θs, θr⟩ := model_run (e := e) hc
  set t₀ := flip e (θ s₀) with ht₀
  have ht₀I : t₀ ∈ I := flip_maps e (θI hsI)
  have hwo : IsOpen (window L) := (N14_1.isOpen_high _).inter (N14_1.isOpen_low _)
  have hcont : ContinuousOn (fun t => e.turn (c.run t)) I :=
    (turn_cont e).comp_continuousOn (N11_3Fin.run_cont c)
  have hmem : e.turn (c.run t₀) ∈ window L := by
    rw [θr s₀ hsI] at hw
    exact hw
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont t₀ ht₀I).preimage_mem_nhdsWithin (hwo.mem_nhds hmem))
  set p := max 0 (t₀ - ε / 2) with hp
  set q := min 1 (t₀ + ε / 2) with hq
  have hpq : p < q := by
    refine max_lt (lt_min one_pos ?_) (lt_min ?_ ?_)
    · linarith [ht₀I.1]
    · linarith [ht₀I.2]
    · linarith
  have hin : ∀ x ∈ Icc p q, e.turn (c.run x) ∈ window L := by
    intro x hx
    have h0 : 0 ≤ x := (le_max_left _ _).trans hx.1
    have h1 : x ≤ 1 := hx.2.trans (min_le_left _ _)
    have h2 : t₀ - ε / 2 ≤ x := (le_max_right _ _).trans hx.1
    have h3 : x ≤ t₀ + ε / 2 := hx.2.trans (min_le_right _ _)
    refine hball ⟨?_, h0, h1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨x, hx, hxh⟩ := exists_inner hc hcl hopp hni (le_max_left _ _) hpq (min_le_left _ _)
    fun x hx => mem_of_turn (ne_of_high_low (hin x hx).1 (hin x hx).2)
  have hxI : x ∈ I := ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
  obtain ⟨y, hy, hyx⟩ := θs (flip_maps e hxI)
  have hrun : (model e c).run y = e.turn (c.run x) := by
    rw [θr y hy, hyx, N11_4Ar.flip_flip]
  refine ⟨_, ⟨y, hy, rfl⟩, ?_, ?_⟩
  · change (model e c).run y ∈ window L
    rw [hrun]
    exact hin x hx
  · obtain ⟨z, hz, hzq⟩ := hxh
    change (model e c).run y ∈ half
    rw [hrun, ← hzq]
    exact turn_half e hz

/-- The box and the two tubes of a model chord. -/
structure Cell (e : End) (L r n1 n2 : ℝ) (m : Curve) where
  H : ℂ ≃ₜ ℂ
  p : ℕ → ℝ
  ρ : ℝ
  M : ℕ
  K : ℕ
  η : ℝ
  q : Sph
  window : q ∈ window L
  lev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0
  near : ∀ z ∈ closedBall (0 : ℂ) 10, sdist q (pt (H z)) < r
  onq : q ∈ m.trace
  chart : ∃ σ : ℝ → ℝ, Charted m H σ
  ρ0 : 0 < ρ
  ρr : ρ ≤ r
  MK : M ≤ K
  centre : ∀ i ≤ K, high (-(21 * L)) (m.run (p i))
  disc : ∀ i < K, N11_4D.disc (e.turn (m.run (p i))) ρ ⊆
    e.near (-L) ∩ ((box e H).F '' rearSet)ᶜ
  fol : ∀ c, (tubeOf e H m p ρ L n2 K).follows c → (tubeOf e H m p ρ L n1 M).follows c
  ord : Ordered L n1 m p ρ M K
  pI : ∀ i ≤ K, p i ∈ I
  η0 : 0 < η
  fit : ∀ (d : Curve) (a b : ℝ), Fit e L η m d a b →
    N11_4P.Passing (box e H) d ∧
    (tubeOf e H m p ρ L n1 M).follows ((box e H).toV d).rev ∧
    (tubeOf e H m p ρ L n2 K).follows ((box e H).toV d).rev ∧
    ∃ α ∈ I, a < α ∧ α < b ∧ (box e H).toV d = N11_3Fin.seg d.run 0 α ∧
      d.run α ∈ (box e H).v ∧ high (-(39 / 10 * L)) (e.turn (d.run α))
  arc : ∀ Λ : Set Curve, (∀ m' ∈ Λ, ∃ c, m' = model e c ∧ Member e L η m c) → ∀ x ∈ arcs e H L Λ,
    (∃ c α β, Member e L η m c ∧ model e c ∈ Λ ∧ 0 < α ∧ α < β ∧ β < 1 ∧
      x = (e.outward c).part α β) ∧
    x.Simple ∧
    (Disjoint x.trace (closure (e.near (5 * L))) ∧
      ∀ u ∈ I, ∀ v ∈ I, u ≤ v → x.run u ∉ e.near (-(8 * L)) → x.run v ∉ e.near (-(6 * L))) ∧
    ((∃ u ∈ I, x.run u ∈ (box e H).line 4 ∧
        ∀ v ∈ Icc 0 u, x.run v ∈ (box e H).F '' {z ∈ EndBox.frame | |z.im| < 1}) ∧
      ∀ u ∈ I, ∀ v ∈ I, u ≤ v → x.run u ∈ (box e H).line (9 / 4) →
        x.run v ∉ (box e H).F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}) ∧
    ∀ k, 1 ≤ k →
      (k + 1 < (tubeOf e H m p ρ L n1 M).n →
        Disjoint (closure ((tubeOf e H m p ρ L n1 M).patch k)) x.trace) ∧
      (k + 1 < (tubeOf e H m p ρ L n2 K).n →
        Disjoint (closure ((tubeOf e H m p ρ L n2 K).patch k)) x.trace)

theorem exists_cell {e : End} {L r n1 n2 : ℝ} (hL : 0 < L) (hr : 0 < r) (h1 : 1 ≤ n1)
    (h12 : n1 + 2 ≤ n2) (h2 : n2 ≤ 19) {m : Curve} (hm : Good e L m) (ha : Anchored L m) :
    Nonempty (Cell e L r n1 n2 m) := by
  obtain ⟨q, ⟨s, hsI, hrun⟩, hw, hqh⟩ := ha
  obtain ⟨z₀, hz₀, hq⟩ := hqh
  have hs : s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hsI.1.lt_of_ne fun h => ?_, hsI.2.lt_of_ne fun h => ?_⟩
    · have h0 : low (-(30 * L)) q := by rw [← hrun, ← h]; exact hm.first
      have h3 := ne_of_high_low hw.1 hw.2
      rcases h0 with h0 | ⟨-, h0⟩
      · exact h3.1 h0
      · rcases hw.1 with h4 | ⟨-, h4⟩
        · exact h3.2 h4
        · linarith
    · have h0 : high (30 * L) q := by rw [← hrun, h]; exact hm.last
      have h3 := ne_of_high_low hw.1 hw.2
      rcases h0 with h0 | ⟨-, h0⟩
      · exact h3.2 h0
      · rcases hw.2 with h4 | ⟨-, h4⟩
        · exact h3.1 h4
        · linarith
  set V : Set Sph := N11_4D.disc q r ∩ ({p | high (-(2 * L / 5)) p} ∩ {p | low (-(L / 10)) p})
    with hVdef
  have hVo : IsOpen V := by
    refine IsOpen.inter ?_ ((N14_1.isOpen_high _).inter (N14_1.isOpen_low _))
    exact isOpen_lt (N15_1.continuous_sdist q) continuous_const
  have hqV : pt z₀ ∈ V := by
    rw [hq]
    refine ⟨?_, ?_, low_mono (by linarith) hw.2⟩
    · change sdist q q < r
      rw [CurveBorel.sdist_self]
      exact hr
    · rcases hw.1 with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by linarith⟩
  obtain ⟨H, σ, -, hC, hV⟩ := exists_box hm.simple hs hz₀ (hrun.trans hq.symm) hVo hqV
  have hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0 ∧
      level (pt (H z)) < -(L / 10) := by
    intro z hz
    obtain ⟨-, h3, h4⟩ := hV z hz
    have h5 := ne_of_high_low h3 h4
    rcases h3 with h3 | ⟨-, h3⟩
    · exact absurd h3 h5.2
    rcases h4 with h4 | ⟨-, h4⟩
    · exact absurd h4 h5.1
    refine ⟨?_, h5.1, h4⟩
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨p, ρ, M, K, hρ, hρr, hMK, hp, hph, hdisc, hfol, hord, η, hη, H1, H2⟩ :=
    cell hm.simple hC e hL (fun z hz => ⟨(hlev z hz).1, (hlev z hz).2.1⟩)
      (fun z hz => (hlev z hz).2.2) hm.first hm.ret hm.deep h1 h12 h2 hr
  exact ⟨{ H := H, p := p, ρ := ρ, M := M, K := K, η := η, q := q, window := hw
           lev := fun z hz => ⟨(hlev z hz).1, (hlev z hz).2.1⟩, near := fun z hz => (hV z hz).1
           onq := ⟨s, hsI, hrun⟩, chart := ⟨σ, hC⟩, ρ0 := hρ, ρr := hρr, MK := hMK, centre := hph, disc := hdisc
           fol := hfol, ord := hord
           pI := fun i hi => ⟨(hp i hi).1, (hp i hi).2.trans (hC.maps (by constructor <;> norm_num)).2.le⟩
           η0 := hη, fit := H1, arc := H2 }⟩

/-- Finitely many cells and finitely many small compact pieces of their arcs. -/
theorem exists_pieces {e : End} {L r n1 n2 r' : ℝ} (hL : 0 < L) (hr : 0 < r) (hr' : 0 < r')
    (h1 : 1 ≤ n1) (h12 : n1 + 2 ≤ n2) (h2 : n2 ≤ 19) {Λ : Set Curve} (hΛ : IsCompact Λ)
    (hg : ∀ m ∈ Λ, Good e L m ∧ Anchored L m) :
    ∃ (T : Finset Curve) (C : ∀ μ : T, Cell e L r n1 n2 μ.1) (S : T → Finset Curve),
      (∀ μ : T, μ.1 ∈ Λ) ∧
      (∀ m ∈ Λ, ∃ μ : T, dist m μ.1 ≤ (C μ).η / 2) ∧
      ∀ μ : T,
        (∀ c ∈ S μ, c ∈ arcs e (C μ).H L (Λ ∩ closedBall μ.1 ((C μ).η / 2))) ∧
        ∀ y ∈ arcs e (C μ).H L (Λ ∩ closedBall μ.1 ((C μ).η / 2)), ∃ c ∈ S μ, dist y c ≤ r' := by
  classical
  have hcell : ∀ m ∈ Λ, Nonempty (Cell e L r n1 n2 m) := fun m hm =>
    exists_cell hL hr h1 h12 h2 (hg m hm).1 (hg m hm).2
  set D : ∀ m ∈ Λ, Cell e L r n1 n2 m := fun m hm => Classical.choice (hcell m hm) with hD
  set η : Curve → ℝ := fun m => if hm : m ∈ Λ then (D m hm).η else 1 with hη
  have hη0 : ∀ m, 0 < η m := by
    intro m
    simp only [hη]
    split_ifs with hm
    · exact (D m hm).η0
    · exact one_pos
  obtain ⟨T, hT, hcov⟩ := hΛ.elim_nhds_subcover (fun m => ball m (η m / 2))
    fun m _ => ball_mem_nhds _ (half_pos (hη0 m))
  have hηD : ∀ μ : T, η μ.1 = (D μ.1 (hT _ μ.2)).η := fun μ => by
    simp only [hη, dite_eq_left (hT _ μ.2)]
  have hK : ∀ μ : T, IsCompact (arcs e (D μ.1 (hT _ μ.2)).H L
      (Λ ∩ closedBall μ.1 ((D μ.1 (hT _ μ.2)).η / 2))) := fun μ =>
    isCompact_arcsOf e _ L (hΛ.inter_right isClosed_closedBall)
  have hnet : ∀ μ : T, ∃ s : Finset Curve, (∀ c ∈ s, c ∈ arcs e (D μ.1 (hT _ μ.2)).H L
        (Λ ∩ closedBall μ.1 ((D μ.1 (hT _ μ.2)).η / 2))) ∧
      arcs e (D μ.1 (hT _ μ.2)).H L (Λ ∩ closedBall μ.1 ((D μ.1 (hT _ μ.2)).η / 2)) ⊆
        ⋃ c ∈ s, ball c r' := fun μ =>
    (hK μ).elim_nhds_subcover (fun c => ball c r') fun c _ => ball_mem_nhds _ hr'
  choose S hS hScov using hnet
  refine ⟨T, fun μ => D μ.1 (hT _ μ.2), S, fun μ => hT _ μ.2, fun m hm => ?_, fun μ => ⟨hS μ, ?_⟩⟩
  · obtain ⟨μ, hμ, hmμ⟩ := mem_iUnion₂.1 (hcov hm)
    refine ⟨⟨μ, hμ⟩, ?_⟩
    have h := (mem_ball.1 hmμ).le
    rwa [hηD ⟨μ, hμ⟩] at h
  · intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hScov μ hy)
    exact ⟨c, hc, (mem_ball.1 hyc).le⟩

/-! ### "No return" of an arc of a turned chord -/

theorem ret_arc {e : End} {d : Curve} {a δ α β : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) (h : noReturn a δ (d.map e.turn)) : noReturn a δ ((d.part α β).map e.turn) := by
  have hG : ContinuousOn (fun x => e.turn (d.run x)) I :=
    (turn_cont e).comp_continuousOn (N11_3Fin.run_cont d)
  have hmem : ∀ x ∈ I, α + (β - α) * x ∈ I := fun x hx =>
    ⟨add_nonneg hα (mul_nonneg (sub_nonneg.2 hαβ) hx.1), by
      have := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hαβ)
      linarith⟩
  have hc : ContinuousOn (fun x => d.run (α + (β - α) * x)) I :=
    (N11_3Fin.run_cont d).comp (by fun_prop) hmem
  have h1 : (d.part α β).map e.turn =
      Curve.ofFun (fun x => e.turn (d.run (α + (β - α) * x))) :=
    N11_1FinFin.map_path hc (turn_cont e).continuousOn
  have h2 : d.map e.turn = Curve.ofFun (fun x => e.turn (d.run x)) := rfl
  rw [h2, noReturn_ofFun hG hδ] at h
  rw [h1]
  refine (noReturn_ofFun (G := fun x => e.turn (d.run (α + (β - α) * x)))
    ((turn_cont e).comp_continuousOn hc) hδ).2 fun x hx y hy hxy => ?_
  refine h _ (hmem x hx) _ (hmem y hy) ?_
  have := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hαβ)
  linarith

/-! ### The arc of a good configuration is a member -/

theorem high_mono {h h' : ℝ} (hh : h ≤ h') {p : Sph} (hp : high h' p) : high h p :=
  hp.imp_right fun ⟨x, y⟩ => ⟨x, hh.trans_lt y⟩

theorem mem_fam {e : End} {L margin : ℝ} (hL : 0 < L) (hm : 0 < margin) {ι : Type} {g : ι → ℝ}
    (hsym : ∀ i, ∃ j, g j = -e.sign * g i) {K : Set Curve} {c : Curve} (hc : c.Simple) {u t : ℝ}
    (hu : 0 ≤ u) (hut : u < t) (ht : t ≤ 1) (hK : c.part u t ∈ K)
    (hbefore : ∀ s ∈ Icc 0 u, low (-(40 * L) - margin) (c.run s))
    (hafter : ∀ s ∈ Icc t 1, high (40 * L + margin) (c.run s))
    (hret : ∀ i, noReturn (g i) (L / 10) c) :
    model e (c.part u t) ∈ Fam e L g K ∧ ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      model e (c.part u t) = middle e (e.outward c) a b ∧ Outside e L a b (e.outward c) := by
  obtain ⟨a, b, ha, hab, hb, heq, hlo, hhi⟩ := model_part (e := e) hc hu hut ht
  have hlow : ∀ x ∈ Icc 0 a, low (-(40 * L)) (e.turn ((e.outward c).run x)) := by
    intro x hx
    obtain ⟨s, hs, hrun, hbot, htop⟩ := hlo x hx
    rw [hrun]
    cases e
    · exact low_mono (by linarith) (hbefore s ⟨hs.1, hbot rfl⟩)
    · exact N10_8Fin.low_exch.2 (high_mono (by linarith) (hafter s ⟨htop rfl, hs.2⟩))
  have hhigh : ∀ x ∈ Icc b 1, high (40 * L) (e.turn ((e.outward c).run x)) := by
    intro x hx
    obtain ⟨s, hs, hrun, hbot, htop⟩ := hhi x hx
    rw [hrun]
    cases e
    · exact high_mono (by linarith) (hafter s ⟨hbot rfl, hs.2⟩)
    · exact N10_8Fin.high_exch.2 (low_mono (by linarith) (hbefore s ⟨hs.1, htop rfl⟩))
  have haI : a ∈ I := ⟨ha, (hab.le.trans hb)⟩
  have hbI : b ∈ I := ⟨ha.trans hab.le, hb⟩
  have hG : ContinuousOn (fun x => e.turn ((e.outward c).run x)) I :=
    (turn_cont e).comp_continuousOn (N11_3Fin.run_cont _)
  have hends := N11_3Fin.seg_ends hG haI hbI
  have heq' : model e (c.part u t) =
      N11_3Fin.seg (fun x => e.turn ((e.outward c).run x)) a b := heq
  refine ⟨⟨mem_image_of_mem _ hK, ⟨?_, ?_⟩, mem_iInter.2 fun i => ?_⟩, a, b, ha, hab, hb,
    heq, fun x hx => low_mono (by linarith) (hlow x hx),
    fun x hx => high_mono (by linarith) (hhigh x hx)⟩
  · change ¬ high (-(40 * L)) (model e (c.part u t)).start
    rw [heq', hends.1]
    intro h
    refine not_low_high (a := -(40 * L)) (d := 0) le_rfl (by rwa [add_zero]) ?_
    rw [sub_zero]
    exact hlow a ⟨ha, le_rfl⟩
  · change ¬ low (40 * L) (model e (c.part u t)).finish
    rw [heq', hends.2]
    intro h
    refine not_low_high (a := 40 * L) (d := 0) le_rfl ?_ (by rwa [sub_zero])
    rw [add_zero]
    exact hhigh b ⟨le_rfl, hb⟩
  · obtain ⟨j, hj⟩ := hsym i
    exact noReturn_model (by linarith)
      (noReturn_part (by linarith) (hj ▸ hret j) hu hut.le ht)

/-! ### The arc of a fitted chord -/

/-- A chord whose turned path between `a` and `b` is within half the cell radius of `μ`: it passes the
box, follows both tubes and its arc from `v` to the level `20L` is one of the arcs of the cell. -/
theorem arc_of_fit {e : End} {L r n1 n2 : ℝ} (hL : 0 < L) {μ : Curve} (C : Cell e L r n1 n2 μ)
    {Λ : Set Curve} {d : Curve} {a b : ℝ} (hd : d.Simple) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hm : middle e d a b ∈ Λ) (hdist : dist (middle e d a b) μ ≤ C.η / 2)
    (hout : Outside e L a b d) :
    N11_4P.Passing (box e C.H) d ∧
    (tubeOf e C.H μ C.p C.ρ L n1 C.M).follows ((box e C.H).toV d).rev ∧
    (tubeOf e C.H μ C.p C.ρ L n2 C.K).follows ((box e C.H).toV d).rev ∧
    ∃ α ∈ I, ∃ β ∈ I, α < β ∧ (box e C.H).toV d = d.part 0 α ∧
      (box e C.H).fromV d = d.part α 1 ∧
      (d.part α 1).through (e.near (-(20 * L)))ᶜ = d.part α β ∧
      d.run α ∈ (box e C.H).v ∧ high (-(39 / 10 * L)) (e.turn (d.run α)) ∧
      d.part α β ∈ arcs e C.H L (Λ ∩ closedBall μ (C.η / 2)) := by
  have hfit : Fit e L C.η μ d a b :=
    ⟨hd, ha, hab, hb, hdist.trans_lt (half_lt_self C.η0), hout⟩
  obtain ⟨hp, hf1, hf2, α, hα, haα, hαb, htoV, hv, hhigh⟩ := C.fit d a b hfit
  have hα1 : α < 1 := hαb.trans_le hb
  have hlowα : low (20 * L) (e.turn (d.run α)) := by
    have hv' := hv
    obtain ⟨z, hz, hzq⟩ := hv'
    have h := box_low (H := C.H) hL C.lev (e := e) hz.1
    rw [hzq, mem_near, neg_neg] at h
    exact low_mono (by linarith) h
  have hend : ¬ low (20 * L) (e.turn (d.run 1)) := by
    have h : high (25 * L + 5 * L) (e.turn (d.run 1)) := by
      have h30 := hout.2 1 ⟨hb, le_rfl⟩
      have h' : 25 * L + 5 * L = 30 * L := by ring
      rwa [h']
    have := not_low_high (by linarith : (0 : ℝ) ≤ 5 * L) h
    have h' : 25 * L - 5 * L = 20 * L := by ring
    rwa [h'] at this
  obtain ⟨β, hβ, hαβ, hthrough, hlow, hstop⟩ := N11_4Me.through_near d e hα hα1 hlowα hend
  have hβb : β ≤ b := by
    by_contra h
    have hbα : b ∈ Ico α β := ⟨hαb.le, not_le.1 h⟩
    have h30 := hout.2 b ⟨le_rfl, hb⟩
    have h' : 25 * L + 5 * L = 30 * L := by ring
    have := not_low_high (a := 25 * L) (by linarith : (0 : ℝ) ≤ 5 * L) (by rwa [h'])
    have h'' : 25 * L - 5 * L = 20 * L := by ring
    exact this (h'' ▸ hlow b hbα)
  have hfromV : (box e C.H).fromV d = d.part α 1 := by
    have h := N11_3Fin.seg_after (F := d.run) (N11_3Fin.run_cont d) N11_3Fin.I0 N11_3Fin.I1 hα
    have e1 : (0 : ℝ) + (1 - 0) * α = α := by ring
    rw [e1, ← N11_3Fin.seg_run] at h
    change d.after ((box e C.H).toV d) = _
    rw [htoV]
    exact h
  refine ⟨hp, hf1, hf2, α, hα, β, hβ, hαβ, htoV, hfromV, hthrough, hv, hhigh, ?_⟩
  exact mem_arcs (Λ := Λ ∩ closedBall μ (C.η / 2)) hd ha hb ⟨hm, mem_closedBall.2 hdist⟩ haα.le hαβ hβb hv hlow hstop

end IGBlueprint.Lib.N11_4Fam
