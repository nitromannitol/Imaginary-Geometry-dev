import IGBlueprint.Lib.N11_4GeoHeld

/-!
# Node 11.4: one label from one cell

The clauses of `LabelOK` for the label of one cell and one compact piece of its arcs.  From the section
`OneCell` of the draft `N11_4SchemeRoot` of the other group, and `cell_ok`, which puts them together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA
open IGBlueprint.Lib.N11_4La
open IGBlueprint.Lib.N11_4Fam (Cell)
open IGBlueprint.Lib.N11_4Md (box boxPatch box_cont box_inj box_openEmbedding turn_cont turn_turn tubeOf)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

variable {e : End} {L r n1 n2 r' ρ δ : ℝ} {μ c0 : Curve} {Λ : Set Curve}

/-- The label of a cell and one compact piece of its arcs. -/
def cellLabel (L : ℝ) (C : Cell e L r n1 n2 μ) (P : Set Curve) : ArcLabel :=
  ⟨box e C.H, checkArc e L P, broad C, longer C⟩

theorem cell_box (C : Cell e L r n1 n2 μ) (hL : 0 < L) (h1 : 1 ≤ n1)
    (hΛc : IsCompact Λ) (hΛ : Sound e L Λ) (c0 : Curve) :
    ∃ G : BoxData, G.box = box e C.H ∧ G.endAt = e ∧ G.outer = broad C ∧
      G.K = crossings (box e C.H) (piece C Λ c0 r') ∧ (∀ N, C.K + 2 ≤ N → Lib.N11_4R.boxValid G N (L / 2)) ∧ Inner G ∧
      G.fixed.launch ∈ G.box.F '' {z ∈ EndBox.frame | 2 < z.re} := by
  obtain ⟨f, hfg, hfw, hfl, hfgo, hfr⟩ := fixed_chart C
  have hBv := box_valid' C
  obtain ⟨tv, tn, t0, -, -, -, -, tw, tex⟩ := tube_of_cell C hL h1 C.MK
  have hP : ∀ x ∈ piece C Λ c0 r', x.Simple := fun x hx => (piece_arc C hΛ hx).1
  have h3 : (⟨3, 0⟩ : ℂ) ∈ EndBox.frame := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  let F0 : BoxData := ⟨box e C.H, e, broad C, ⟨1, fun _ => ∅⟩,
    crossings (box e C.H) (piece C Λ c0 r'), f⟩
  have hbv : ∀ N, C.K + 2 ≤ N → Lib.N11_4R.boxValid F0 N (L / 2) := by
    intro N hN
    refine ⟨hBv, area_band C hL, tv, ?_, ⟨Nat.zero_lt_one, fun _ _ => isOpen_empty⟩, ?_,
      Lib.N10_9Fin.compact_curves (crossings_compact (box_cont e C.H) (piece_compact C hΛc c0)),
      fun x hx => (crossings_good hP hBv.2.1 hx).1, hfg, hfw, ?_, tw, tex, ?_⟩
    · show (broad C).n ≤ N
      rw [show (broad C).n = C.M + 2 from tn]
      exact (Nat.add_le_add_right C.MK 2).trans hN
    · show 1 ≤ N
      omega
    · show f.launch ∈ (box e C.H).F '' EndBox.frame
      exact ⟨_, h3, hfl.symm⟩
    · intro c hc
      obtain ⟨a, ⟨a0, a1, -⟩, h⟩ := hc
      have h0 := h 0 Nat.zero_lt_one
      change a 1 = 1 at a1
      rw [zero_add, a0, a1, StrongMarkov.part_zero_one'] at h0
      exact (empty_disjoint _).mono_left h0
  have hopen : IsOpen (F0.box.F '' tipPatch (1 / 4)) := by
    refine (box_openEmbedding e C.H).isOpenMap _ ?_
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hfin : ∀ c ∈ F0.K, c.finish ∈ F0.box.F '' tipPatch (1 / 4) := by
    intro c hc
    refine image_mono (fun z hz => ?_) (crossings_good hP hBv.2.1 hc).2
    refine ⟨?_, hz.2.trans_lt (by norm_num)⟩
    rw [hz.1]
    exact ⟨by norm_num, by norm_num⟩
  have hfix : ∃ s ∈ Ioo (5 / 2 : ℝ) 4, F0.fixed.launch = F0.box.F ⟨s, 0⟩ ∧
      F0.fixed.goal = F0.box.F ⟨-1, 0⟩ ∧
      F0.fixed.region = F0.box.F '' {z : ℂ | z.re ∈ Ioo (-1) s ∧ |z.im| < 2} :=
    ⟨3, ⟨by norm_num, by norm_num⟩, hfl, hfgo, hfr⟩
  have hstart : closure (F0.outer.patch 0) ⊆ F0.box.F '' {z ∈ EndBox.frame | |z.im| ≤ 2} := by
    show closure ((broad C).patch 0) ⊆ _
    rw [show (broad C).patch 0 = (box e C.H).F '' boxPatch from t0]
    exact patch0_closure C
  have tip := fun N hN => inner_tip (hbv N hN) (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1) hopen
    hfin hfix hstart
  have g2 := (tip _ le_rfl).2
  refine ⟨_, ?_, ?_, ?_, ?_, fun N hN => (tip N hN).1, g2, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · show f.launch ∈ (box e C.H).F '' {z ∈ EndBox.frame | 2 < z.re}
    exact ⟨⟨3, 0⟩, ⟨h3, by norm_num⟩, hfl.symm⟩

/-- A chord which uses the label has an arc of the piece inside it. -/
theorem used_arc (C : Cell e L r n1 n2 μ) (hΛ : Sound e L Λ) {c : Curve}
    {extra : Bool} (hu : (cellLabel L C (piece C Λ c0 r')).uses e extra c) :
    ∃ y ∈ piece C Λ c0 r', y.start ∈ (box e C.H).v ∧ y.trace ⊆ c.trace ∧
      ((box e C.H).toV (e.outward c)).rev.trace ⊆ c.trace := by
  obtain ⟨hp, hchk, -⟩ := hu
  have hy : ((box e C.H).fromV (e.outward c)).through (e.near (-(20 * L)))ᶜ ∈
      piece C Λ c0 r' := hchk.1
  have h1 := (crossing_mem C hΛ hp hy).2
  rw [trace_outward] at h1
  refine ⟨_, hy, piece_start C hy, h1, ?_⟩
  obtain ⟨T, σ, hc, -⟩ := Lib.N11_3Fin.exists_cut (box_valid' C) (e.outward c)
  rw [Lib.N10_7Fin.rev_trace, hc.toV, ← trace_outward e c]
  exact Lib.N46_1.part_trace_subset (e.outward c) 0 σ

theorem near_trans {S : Set Sph} {c c' : Curve} (h : Near ρ L S c') (hc : c'.trace ⊆ c.trace) :
    NearTo ρ (30 * L) S c := by
  intro z hz
  obtain ⟨h1, h2, h3, z', hz', h4⟩ := h z hz
  exact ⟨h1, h2, h3, z', hc hz', h4⟩

/-- The patches of a tube of the cell, but the last, stay near a chord whose arc it follows. -/
theorem near_tube (C : Cell e L r n1 n2 μ) (hs : Scale ρ L δ r r') (hL : 0 < L)
    {n : ℝ} (hn : 1 ≤ n) {M : ℕ} (hM : M ≤ C.K) {y c z : Curve} (hy : y ∈ piece C Λ c0 r')
    (hv : y.start ∈ (box e C.H).v) (hyc : y.trace ⊆ c.trace) (hz : z.trace ⊆ c.trace)
    (hf : (tubeOf e C.H μ C.p C.ρ L n M).follows z) :
    ∀ k, k + 1 < (tubeOf e C.H μ C.p C.ρ L n M).n →
      NearTo ρ (30 * L) ((tubeOf e C.H μ C.p C.ρ L n M).patch k) c := by
  obtain ⟨-, tn, t0, -⟩ := tube_of_cell C hL hn hM
  intro k hk
  rw [show (tubeOf e C.H μ C.p C.ρ L n M).n = M + 2 from tn] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine near_trans (c' := c) (near_box C hs hy hv hyc ?_) Subset.rfl
    rw [show (tubeOf e C.H μ C.p C.ρ L n M).patch 0 = (box e C.H).F '' boxPatch from t0]
    exact image_mono fun w hw => Lib.N11_4Md.frame_ball (Lib.N11_4Md.boxPatch_frame hw)
  · exact near_trans (near_patch C hs hM hk0.ne' (by omega) hf) hz

theorem cell_tight (C : Cell e L r n1 n2 μ) (hs : Scale ρ L δ r r') (hL : 0 < L)
    (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (hΛ : Sound e L Λ) {F : BoxData}
    (hF : F.K = crossings (box e C.H) (piece C Λ c0 r')) :
    TightOne ρ L e (cellLabel L C (piece C Λ c0 r')) F (piece C Λ c0 r') {broad C} ∧
      TightLong ρ L e (cellLabel L C (piece C Λ c0 r')) := by
  constructor
  · intro c hc
    have hu : (cellLabel L C (piece C Λ c0 r')).uses e false c := hc.2.2
    obtain ⟨y, hy, hv, hyc, hz⟩ := used_arc C hΛ hu
    refine ⟨fun x hx => near_trans (near_arcs C hs hΛ hy hyc hx Subset.rfl) Subset.rfl,
      fun x hx => ?_, ?_, fun T hT => ?_⟩
    · rw [hF] at hx
      obtain ⟨⟨m, hm, a, -, b, -, -, rfl⟩, -⟩ := hx
      exact near_trans (near_arcs C hs hΛ hy hyc hm (Lib.N46_1.part_trace_subset m a b))
        Subset.rfl
    · exact near_trans (near_box C hs hy hv hyc
        (image_mono fun w hw => Lib.N11_4Md.frame_ball hw)) Subset.rfl
    · obtain rfl := mem_singleton_iff.1 hT
      have hfol : (broad C).follows ((box e C.H).toV (e.outward c)).rev := hu.2.2
      exact near_tube C hs hL h1 C.MK hy hv hyc hz hfol
  · intro c hc h2u
    obtain ⟨y, hy, hv, hyc, hz⟩ := used_arc C hΛ h2u
    have hfol : (longer C).follows ((box e C.H).toV (e.outward c)).rev := h2u.2.2
    exact near_tube C hs hL h2 le_rfl hy hv hyc hz hfol

theorem cell_through (C : Cell e L r n1 n2 μ) (hL : 0 < L) {n : ℝ} (hn : 1 ≤ n)
    {M : ℕ} (hM : M ≤ C.K) : Through (tubeOf e C.H μ C.p C.ρ L n M) e L n := by
  obtain ⟨tv, -, -, tlast, tdisj, tnear, -⟩ := tube_of_cell C hL hn hM
  exact Lib.N11_4.through_of tv hL tlast tdisj fun i hi =>
    inter_subset_left.trans ((tnear i hi).trans (Lib.N11_4Md.near_mono (by linarith)))

theorem patchAt_zero (e : End) (T : Tube) (k : ℕ) : patchAt e 0 T k = T.patch k := by
  unfold patchAt
  rw [mul_zero, Real.exp_zero]
  exact (image_congr fun p _ => dil_one p).trans (image_id' _)

theorem cell_arcs (C : Cell e L r n1 n2 μ) (hΛ : Sound e L Λ) {x : Curve}
    (hx : x ∈ piece C Λ c0 r') :
    x.Simple ∧ OffTube e 0 (broad C) 1 x ∧ OffTube e 0 (longer C) 1 x ∧ Staged e L x ∧
      Straight (box e C.H) x := by
  obtain ⟨h1, h2, h3, h4⟩ := piece_arc C hΛ hx
  refine ⟨h1, fun k hk hk' => ?_, fun k hk hk' => ?_, h2, h3⟩
  · rw [patchAt_zero]
    exact (h4 k hk).1 hk'
  · rw [patchAt_zero]
    exact (h4 k hk).2 hk'

/-- An arc of a piece is part of one of the chords of the family. -/
theorem cell_under (C : Cell e L r n1 n2 μ) {K : Set Curve} {ι : Type} {g : ι → ℝ}
    {x : Curve} (hx : x ∈ piece C (Lib.N11_4Fam.Fam e L g K) c0 r') :
    ∃ c ∈ K, x.trace ⊆ c.trace := by
  obtain ⟨y, ⟨⟨m, hm, a, -, b, -, -, rfl⟩, -⟩, rfl⟩ := hx.1
  obtain ⟨c, hc, rfl⟩ := hm.1.1
  refine ⟨c, hc, ?_⟩
  rw [Lib.N30_2Trace.trace_map _ (turn_cont e)]
  rintro _ ⟨w, hw, rfl⟩
  have h := Lib.N46_1.part_trace_subset (Lib.N11_4Ar.model e c) a b hw
  have hm : (Lib.N11_4Ar.model e c).trace = e.turn '' (e.outward c).trace :=
    Lib.N30_2Trace.trace_map _ (turn_cont e)
  rw [hm] at h
  obtain ⟨v, hv, rfl⟩ := h
  rw [turn_turn, ← trace_outward e c]
  exact hv

/-- The routes of a box can be laid for any chord which uses the label. -/
theorem cell_ready (C : Cell e L r n1 n2 μ) (hL : 0 < L) (h1 : 1 ≤ n1)
    (h2 : 1 ≤ n2) (hΛ : Sound e L Λ) {F : BoxData}
    (hF : F.K = crossings (box e C.H) (piece C Λ c0 r')) {long : Bool} {a : Curve}
    (ha : halfChord a) (has : a.Simple)
    (hu : (cellLabel L C (piece C Λ c0 r')).uses e long a) :
    Ready e (box e C.H) (if long then longer C else broad C) a F.K (recorded F) := by
  have htube : (if long then longer C else broad C).valid ∧
      (∀ s < (1 / 2 : ℝ), (box e C.H).F '' square s ⊆
        (if long then longer C else broad C).patch 0) ∧
      ∀ i, 1 ≤ i → i < (if long then longer C else broad C).n → ∀ s < (1 / 2 : ℝ),
        Disjoint ((if long then longer C else broad C).patch i)
          ((box e C.H).F '' square s) := by
    cases long
    · exact ⟨(tube_of_cell C hL h1 C.MK).1, (route_tube C hL h1 C.MK).1,
        (route_tube C hL h1 C.MK).2⟩
    · exact ⟨(tube_of_cell C hL h2 le_rfl).1, (route_tube C hL h2 le_rfl).1,
        (route_tube C hL h2 le_rfl).2⟩
  obtain ⟨hp, hchk, hfol⟩ := hu
  have hy : ((box e C.H).fromV (e.outward a)).through (e.near (-(20 * L)))ᶜ ∈
      piece C Λ c0 r' := hchk.1
  refine ⟨box_openEmbedding e C.H, (box_valid' C).2.2, htube.1, htube.2.1, htube.2.2, ha, has,
    hp, hfol, ?_, fun x hx => ?_, isClosed_closure⟩
  · rw [hF]
    exact (crossing_mem C hΛ hp hy).1
  · have hx' := hx
    rw [hF] at hx'
    exact ⟨hx'.2.1.1, hx'.2.2, (subset_iUnion₂ (s := fun x (_ : x ∈ F.K) => x.trace) x hx).trans
      subset_closure⟩

/-- All clauses of the label of a cell with a model which has all the gates. -/
theorem cell_ok {m : ℝ} {K : Set Curve} (C : Cell e L r n1 n2 μ) (hs : Scale ρ L δ r r')
    (hL : 40 ≤ L) (hn : Levels n1 n2 m) (hret : ∀ i, noReturn (gates i * L) (L / 10) μ)
    (hΛc : IsCompact (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K))
    (hΛ : Sound e L (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K)) (c0 : Curve) :
    ∃ G, LabelOK e L ρ n1 n2 m K (C.K + 2)
      (cellLabel L C (piece C (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K) c0 r')) G
      (piece C (Lib.N11_4Fam.Fam e L (fun i => gates i * L) K) c0 r') := by
  have hL0 : 0 < L := by linarith
  have h1 : 1 ≤ n1 := by rcases hn with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have h2 : 1 ≤ n2 := by rcases hn with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> norm_num
  obtain ⟨G, gbox, gend, gout, gK, gv, gi, gl⟩ := cell_box (r' := r') C hL0 h1 hΛc hΛ c0
  obtain ⟨tv, -, -, tl, -, tn, -⟩ := tube_of_cell C hL0 h1 C.MK
  obtain ⟨tv', -, -, tl', -, tn', -⟩ := tube_of_cell C hL0 h2 le_rfl
  obtain ⟨k1, k2, k3⟩ := cell_held C hs hL hn hret
  refine ⟨G, ⟨rfl, ⟨box_valid' C, area_band C hL0, tv, tv'⟩, ?_, fun N hN =>
    ⟨gbox, gend, gout, gv N hN, gl, fun c _ _ hu => ?_⟩, gi,
    ⟨cell_through C hL0 h1 C.MK, cell_through C hL0 h2 le_rfl⟩, C.fol, ⟨tl, tl'⟩,
    Lib.N10_9Fin.compact_curves (piece_compact C hΛc c0), fun x hx => cell_under C hx,
    fun x hx => cell_arcs C hΛ hx, cell_tight C hs hL0 h1 h2 hΛ gK, cell_lane C, k1, ⟨k2, k3⟩,
    fun x a ha has hu => cell_ready C hL0 h1 h2 hΛ gK ha has hu⟩⟩
  · intro T hT i hi
    rcases hT with rfl | hT
    · exact inter_subset_left.trans (tn i hi)
    · obtain rfl := mem_singleton_iff.1 hT
      exact inter_subset_left.trans (tn' i hi)
  · rw [gbox, gK]
    obtain ⟨hpass, hchk, -⟩ := hu
    exact (crossing_mem C hΛ hpass hchk.1).1

end IGBlueprint.Lib.N11_4Geo
