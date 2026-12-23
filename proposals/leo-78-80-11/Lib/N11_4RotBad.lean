import IGBlueprint.Lib.N11_4RomDef
import IGBlueprint.Lib.S2_N11_4FrWNear
import IGBlueprint.Lib.N12_2FinRec
import IGBlueprint.Lib.S2_N11_4Front
import IGBlueprint.Lib.S2_N11_4ArrivalDesign

/-!
# Node 11.4, `TrackStep`: where the flanks and the late path lie

`Bad J κ p`, in the coordinates of the box: `p` is off the half-plane, or beyond `14 L` on the far side, or, if it is in a patch of the
broad tube before the last, in the part `zone` of the box which every route avoids.
`flank_bad`: all points of the flanks are bad. `path_bad`: all points of the path so far, but those of its crossing of the box, are bad.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rot

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW IGBlueprint.R11w.Rom
open IGBlueprint.Lib.N11_3Fin (seg seg_run I0 I1)
open IGBlueprint.Lib.N11_4F (arrShift)

local notation "I'" => unitInterval

/-- The dilation towards the end by `s`. -/
def dl (e : End) (s : ℝ) : Sph → Sph := dilation (Real.exp (e.sign * s))

theorem dl_dl (e : End) (a b : ℝ) (p : Sph) : dl e a (dl e b p) = dl e (a + b) p := by
  have h : ∀ a b : ℝ, dilation a (dilation b p) = dilation (a * b) p := by
    intro a b
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some ((a : ℂ) * ((b : ℂ) * z)) = OnePoint.some (((a * b : ℝ) : ℂ) * z)
      rw [ofReal_mul, mul_assoc]
  unfold dl
  rw [h, ← Real.exp_add]
  congr 2
  ring

theorem dl_zero (e : End) (p : Sph) : dl e 0 p = p := by
  unfold dl
  rw [mul_zero, Real.exp_zero]
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show OnePoint.some (((1 : ℝ) : ℂ) * z) = _
    rw [ofReal_one, one_mul]

theorem dl_near (e : End) (s d : ℝ) (p : Sph) : dl e s p ∈ e.near d ↔ p ∈ e.near (d - s) := by
  have h := N11_4F.near_dil e (-s) d p
  rw [show -(e.sign * -s) = e.sign * s by ring] at h
  exact h

theorem dl_neg (e : End) (h : ℝ) (p : Sph) : dilation (Real.exp (-(e.sign * h))) p = dl e (-h) p := by
  unfold dl
  rw [show -(e.sign * h) = e.sign * -h by ring]

theorem dl_cont (e : End) (s : ℝ) : Continuous (dl e s) := N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem dl_moved {e : End} {t : ℝ} {c : Curve} {q : Sph} (hq : q ∈ c.trace) : dl e t q ∈ (movedTo e t c).trace := by
  show _ ∈ (c.map (dl e t)).trace
  rw [N6_3Fin.map_trace_of (dl_cont e t)]
  exact mem_image_of_mem _ hq

theorem near_sub (e : End) {d d' : ℝ} (h : d' ≤ d) : e.near d ⊆ e.near d' := N11_4Fre.near_sub e h

variable {J : Junction} {κ : Shape} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

/-- The points which cannot come near a route. -/
def Bad (J : Junction) (κ : Shape) (p : Sph) : Prop :=
  p ∉ half ∨ p ∉ J.e.near (-(14 * J.L)) ∨ ∀ k, k + 1 < (J.box κ).X.broad.n → p ∈ (J.box κ).X.broad.patch k →
    p ∈ zone (J.box κ).F.box

/-- What the clauses say about the box, its tube and its central arcs. -/
theorem site_box (h : R11w.Rom.Site J κ) : LabelBox (J.box κ).X J.e J.N J.H (J.box κ).F ∧ Inner (J.box κ).F ∧
    (∀ c ∈ (J.box κ).K, OffTube J.e 0 (J.box κ).X.broad 1 c) ∧
    (∀ i, i < (J.box κ).X.broad.n → (J.box κ).X.broad.patch i ∩ closure half ⊆ J.e.near (-(4 * J.L))) := by
  have hm := h.ok.models
  cases κ with
  | redraw => exact ⟨hm.midBox J.i, hm.midInner J.i, fun c hc => ((h.ok.central.midCompact J.i).2 c hc).2.2.1,
      (hm.midThrough J.i).1.banks⟩
  | walk s => exact ⟨hm.edgeBox J.h s h.allows, hm.edgeInner J.h s h.allows,
      fun c hc => ((h.ok.central.edgeCompact J.h s h.allows).2 c hc).2.2.1, (hm.edgeThrough J.h s h.allows).banks⟩
  | free => exact (h.shape rfl).elim

theorem outward_trace (e : End) (c : Curve) : (e.outward c).trace = c.trace := by
  unfold End.outward
  split_ifs
  · rfl
  · exact N14_1.trace_rev_eq c

/-- A point of a chord is on its part in the tube, or on its central arc, or far away. -/
theorem flank_split {X : ArcLabel} {e : End} {n m : ℝ} (hE : X.B.valid) {K : Set Curve} {T : Tube} {c : Curve} (hc : halfChord c)
    (hT : T.follows (X.B.toV (e.outward c)).rev) (hK : startIn K e n m (centralPart X e c)) {q : Sph} (hq : q ∈ c.trace) :
    q ∉ e.near (-m) ∨ (∃ y ∈ K, q ∈ y.trace) ∨ ∃ c', T.follows c' ∧ c'.trace ⊆ closure half ∧ q ∈ c'.trace := by
  set z := e.outward c with hz'
  have hz := N11_3Fin.run_cont z
  have hzt : z.trace = c.trace := outward_trace e c
  obtain ⟨T', σ, k, hTw, -⟩ := N11_3Fin.exists_cut hE z
  have hσ : σ ∈ I' := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have hf : X.B.fromV z = seg z.run σ 1 := by
    unfold EndBox.fromV
    rw [k.toV]
    have h := N11_3Fin.seg_after (F := z.run) hz I0 I1 hσ
    rw [← seg_run z, show (0 : ℝ) + (1 - 0) * σ = σ by ring] at h
    exact h
  obtain ⟨u, hu, rfl⟩ : q ∈ z.trace := hzt ▸ hq
  rcases le_total u σ with h | h
  · refine Or.inr (Or.inr ⟨_, hT, ?_, ?_⟩)
    · rw [N14_1.trace_rev_eq, k.toV, N11_3Fin.seg_trace hz I0 hσ]
      rintro _ ⟨v, hv, rfl⟩
      exact hc.2.2 (hzt ▸ mem_image_of_mem z.run (ordConnected_Icc.uIcc_subset I0 hσ hv))
    · rw [N14_1.trace_rev_eq, k.toV, N11_3Fin.seg_trace hz I0 hσ, uIcc_of_le hσ.1]
      exact mem_image_of_mem _ ⟨hu.1, h⟩
  · obtain ⟨t, ht, h1, -, h3⟩ := hK
    have hmem : z.run u ∈ (X.B.fromV z).trace := by
      rw [hf, N11_3Fin.seg_trace hz hσ I1, uIcc_of_le hσ.2]
      exact mem_image_of_mem _ ⟨h, hu.2⟩
    obtain ⟨v, hv, e1⟩ := hmem
    change (centralPart X e c).run v = z.run u at e1
    rw [← e1]
    rcases le_total v t with h4 | h4
    · refine Or.inr (Or.inl ⟨_, h1, ?_⟩)
      rw [N15_1.trace_part _ le_rfl ht.1 ht.2]
      exact mem_image_of_mem _ ⟨hv.1, h4⟩
    · exact Or.inl (h3 v ⟨h4, hv.2⟩)

theorem off_level (hs : R11w.Rom.Site J κ) (P : Piece) (hP : P = J.midPiece ∨ ∃ s, P = J.edgePiece s) :
    |P.off - (J.box κ).off| ≤ J.L := by
  have hL := hs.ok.pos
  have ha : (0:ℝ) ≤ J.a ∧ (J.a : ℝ) ≤ 1 := ⟨by positivity, by exact_mod_cast hs.ok.small.1⟩
  have hM : (0:ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) ∧ ((max J.a J.b : ℕ) : ℝ) ≤ 1 :=
    ⟨by positivity, by exact_mod_cast max_le hs.ok.small.1 hs.ok.small.2.1⟩
  have key : ∀ u v : ℝ, 0 ≤ u ∧ u ≤ 1 → 0 ≤ v ∧ v ≤ 1 → |u * J.L - v * J.L| ≤ J.L := fun u v hu hv => by
    rw [← sub_mul, abs_mul, abs_of_pos hL]
    exact mul_le_of_le_one_left hL.le (abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)
  rcases hP with rfl | ⟨s, rfl⟩ <;> cases κ
  exacts [key _ _ ha ha, key _ _ ha hM, key _ _ ha ha, key _ _ hM ha, key _ _ hM hM, key _ _ hM ha]

/-- **The flanks.** -/
theorem flank_bad (hs : R11w.Rom.Site J κ) (ok : x.OK J κ r N₀ B₀) (hlong : LongFlanks J κ x) (t : Side) {p : Sph}
    (hp : p ∈ arrShift J κ x '' (x.c t).trace) : Bad J κ p := by
  have hL := hs.ok.pos
  obtain ⟨w, hw, rfl⟩ := hp
  have hfl := ok.flanks t
  set h := x.height J κ with hh
  have ep : arrShift J κ x w = dl J.e (-h) w := dl_neg J.e h w
  rw [ep]
  by_cases hfar : dl J.e (-h) w ∈ J.e.near (-(14 * J.L))
  swap
  · exact Or.inr (Or.inl hfar)
  -- a flank with a label
  have lab : ∀ P : Piece, (P = J.midPiece ∨ ∃ s, P = J.edgePiece s) → ∀ T : Tube,
      Uses P.X J.e (zoomEnd J.e (x.D + P.off) (x.c t)) → P.X.B.valid →
      T.follows (P.X.B.toV (J.e.outward (zoomEnd J.e (x.D + P.off) (x.c t)))).rev →
      startIn P.K J.e (20 * J.L) (15 * J.L) (centralPart P.X J.e (zoomEnd J.e (x.D + P.off) (x.c t))) →
      (∀ c, T.follows c → c.trace ⊆ closure half → ∀ k, k + 1 < (J.box κ).X.broad.n →
        Disjoint (movedTo J.e P.off c).trace (closure (patchAt J.e (J.box κ).off (J.box κ).X.broad k))) →
      (∀ y ∈ P.K, ∀ q ∈ y.trace, ∀ k, k + 1 < (J.box κ).X.broad.n → dl J.e (P.off - (J.box κ).off) q ∉ (J.box κ).X.broad.patch k) →
      Bad J κ (dl J.e (-h) w) := by
    intro P hP T hu hE hT hK h1 h2
    set q := dl J.e (-(x.D + P.off)) w with hq
    have eq : dl J.e (-h) w = dl J.e (P.off - (J.box κ).off) q := by
      rw [hq, dl_dl]
      congr 1
      rw [hh]; unfold ArrChord.height; ring
    have hqm : q ∈ (zoomEnd J.e (x.D + P.off) (x.c t)).trace := by
      show q ∈ ((x.c t).map _).trace
      rw [N6_3Fin.map_trace_of (N17_2Rev.continuous_dilation (Real.exp_pos _))]
      exact ⟨w, hw, dl_neg J.e _ w⟩
    rw [eq] at hfar ⊢
    refine Or.inr (Or.inr fun k hk hpk => ?_)
    exfalso
    rcases flank_split hE hu.1 hT hK hqm with h3 | ⟨y, hy, h3⟩ | ⟨c', h3, h4, h5⟩
    · refine h3 (near_sub J.e ?_ ((dl_near _ _ _ _).1 hfar))
      have := abs_le.1 (off_level hs P hP)
      linarith [this.1]
    · exact h2 y hy q h3 k hk hpk
    · refine disjoint_left.1 (h1 c' h3 h4 k hk) (dl_moved h5) (subset_closure ⟨_, hpk, ?_⟩)
      show dl J.e (J.box κ).off _ = _
      rw [dl_dl]
      congr 1; ring
  have hval := hs.ok.valid
  -- a flank on the wall
  have wall : (x.c t).trace ∩ J.e.near (h - 20 * J.L) ⊆ closure t.physicalRay → Bad J κ (dl J.e (-h) w) := by
    intro h1
    refine Or.inl fun h2 => ?_
    have h3 : w ∈ J.e.near (h - 20 * J.L) := near_sub J.e (by linarith) ((dl_near _ _ _ _).1 hfar)
    have h4 : w ∈ half := (dilationHomeo_mem_half (Real.exp_pos _) w).1 h2
    have h5 : closure t.physicalRay ⊆ halfᶜ := by
      refine closure_minimal ?_ N17_2Far.isOpen_half.isClosed_compl
      rintro _ ⟨y, -, rfl⟩ ⟨z, hz, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hz)
    exact h5 (h1 ⟨hw, h3⟩) h4
  have move : ∀ (S : Tube) (m d : ℝ) (y : Curve) (q : Sph) (k : ℕ), Disjoint (closure (patchAt J.e m S k)) y.trace → q ∈ y.trace →
      m + d = 0 → dl J.e d q ∉ S.patch k := fun S m d y q k h1 h2 h3 h4 => by
    refine disjoint_left.1 h1 (subset_closure ⟨_, h4, ?_⟩) h2
    show dl J.e m _ = _
    rw [dl_dl, h3, dl_zero]
  cases κ with
  | redraw =>
    by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · refine wall ?_
      have e : J.flank .redraw t = none := by simp [Junction.flank, ht]
      rw [e] at hfl
      exact hfl
    · have e : J.flank .redraw t = some (J.edgePiece t) := by simp [Junction.flank, ht]
      rw [e] at hfl
      refine lab (J.edgePiece t) (Or.inr ⟨t, rfl⟩) (J.A.edge J.h t).broad hfl.1
        (hs.ok.models.edgeBox J.h t ht |>.box ▸ (hs.ok.models.edgeBox J.h t ht).valid.1) hfl.1.2.2.2.2 hfl.2
        (hs.guard.redraw J.i J.h J.j J.a J.b hs.ok.fits t ht).off ?_
      intro y hy q hq k hk
      obtain ⟨x₀, hx₀, -⟩ : ∃ x₀ ∈ J.midK J.i, True := by
        obtain ⟨c, hc⟩ := hs.mid
        obtain ⟨t₀, -, h1, -⟩ := hs.ok.central.midArc J.i c hc
        exact ⟨_, h1, trivial⟩
      have h1 := (hs.ok.central.mixed J.i J.h J.j J.a J.b hs.ok.fits t ht x₀ hx₀ y hy).2.2.1 k (Nat.zero_le _) hk
      refine move _ _ _ y q k h1 hq ?_
      show (J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L + (((max J.a J.b : ℕ) : ℝ) * J.L - J.a * J.L) = 0
      ring
  | walk s =>
    have hs0 : J.e.wallValue (J.p.wall s) ≠ 0 := hs.allows
    by_cases ht : t = s
    · refine wall ?_
      have e : J.flank (.walk s) t = none := by simp [Junction.flank, ht]
      rw [e] at hfl
      exact hfl
    · have e : J.flank (.walk s) t = some J.midPiece := by simp [Junction.flank, ht]
      rw [e] at hfl
      refine lab J.midPiece (Or.inl rfl) (J.A.mid J.i).longer hfl.1
        ((hs.ok.models.midBox J.i).box ▸ (hs.ok.models.midBox J.i).valid.1) (hlong s t rfl ht).2.2 hfl.2
        (hs.guard.side J.i J.h J.j J.a J.b hs.ok.fits s hs0).off ?_
      intro y hy q hq k hk
      obtain ⟨x₀, hx₀, -⟩ : ∃ x₀ ∈ J.edgeK J.h s, True := by
        obtain ⟨c, hc⟩ := hs.edge s hs0
        obtain ⟨t₀, -, h1, -⟩ := hs.ok.central.edgeArc J.h s hs0 c hc
        exact ⟨_, h1, trivial⟩
      have h1 := (hs.ok.central.mixed J.i J.h J.j J.a J.b hs.ok.fits s hs0 y hy x₀ hx₀).2.1 k (Nat.zero_le _) hk
      have h2 := move _ 0 0 _ _ k h1 (dl_moved hq) (add_zero _)
      rwa [dl_zero] at h2
  | free => exact (hs.shape rfl).elim

/-- **The path after its crossing.** -/
theorem path_bad (hs : R11w.Rom.Site J κ) (ok : x.OK J κ r N₀ B₀) {p : Sph} (hp : p ∈ (x.back J κ).trace)
    (hk : p ∉ ((x.back J κ).through (J.box κ).F.box.w).trace) : Bad J κ p := by
  have hL := hs.ok.pos
  obtain ⟨hlab, hin, hoff, -⟩ := site_box hs
  have hE := hlab.valid.1
  have hfrom : p ∈ ((J.box κ).F.box.fromW (x.back J κ)).trace := by
    have h1 := N11_3Fin.toW_join hE (x.back J κ)
    obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE (x.back J κ)
    have hz := N11_3Fin.run_cont (x.back J κ)
    obtain ⟨u, hu, rfl⟩ := hp
    rcases le_total u T with h | h
    · refine (hk ?_).elim
      show _ ∈ ((J.box κ).F.box.toW (x.back J κ)).trace
      rw [k.toW, N11_3Fin.seg_trace hz I0 k.T_mem, uIcc_of_le k.T_mem.1]
      exact mem_image_of_mem _ ⟨hu.1, h⟩
    · rw [k.fromW, N11_3Fin.seg_trace hz k.T_mem I1, uIcc_of_le k.T_mem.2]
      exact mem_image_of_mem _ ⟨h, hu.2⟩
  obtain ⟨t, ht, h1, -, h3⟩ := ok.central
  obtain ⟨u, hu, rfl⟩ := hp
  rcases le_total t u with h | h
  · exact Or.inr (Or.inl fun h4 => h3 u ⟨h, hu.2⟩ (near_sub J.e (by linarith) h4))
  refine Or.inr (Or.inr fun k hk' hpk => ?_)
  have hmem : (x.back J κ).run u ∈ ((x.back J κ).part 0 t).trace := by
    rw [N15_1.trace_part _ le_rfl ht.1 ht.2]
    exact mem_image_of_mem _ ⟨hu.1, h⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h4 : (x.back J κ).run u ∈ closure ((J.box κ).F.outer.patch 0) := by
      rw [hlab.outer]; exact subset_closure hpk
    obtain ⟨z, hz, e⟩ := hin.start h4
    refine ⟨z, ⟨hz.1, ?_, hz.2⟩, e⟩
    by_contra hcon
    exact disjoint_left.1 ok.center hfrom ⟨z, ⟨hz.1, by linarith [not_le.1 hcon], hz.2⟩, e⟩
  · refine (disjoint_left.1 (hoff _ h1 k hk0 hk') (subset_closure ⟨_, hpk, ?_⟩) hmem).elim
    exact dl_zero J.e _

end IGBlueprint.Lib.N11_4Rot
