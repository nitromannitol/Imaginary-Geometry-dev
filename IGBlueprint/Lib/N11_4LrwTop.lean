import IGBlueprint.Lib.N11_4LrwFam
import IGBlueprint.Lib.N11_4LrwTri
import IGBlueprint.Lib.N11_4LrcDefs

/-!
# Node 11.4, the room clause for the labels: the scheme, in the last words

`roomScheme : N11_4Lrc.RoomScheme`: the labels exist, with `AdmUsedK` and one choice of models whose junctions have `LabelRoom`, in the words of `46e1f9c6`, at
`.redraw` and at `.free`.  The construction is that of `N11_4GekTop`; the labels which are kept have the clauses `Faces` and `Snug` too.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Gek
open IGBlueprint.Lib.N11_4Fix IGBlueprint.R11w.Rom

/-- The clauses of a label which is kept. -/
def Nice (e : End) (L n : ℝ) (free : Prop) (X : ArcLabel) (F : BoxData) (K : Set Curve) : Prop :=
  Stay e L n X.broad ∧ Faces e L X K free ∧ Snug X F K

theorem Faces.imp {e : End} {L : ℝ} {X : ArcLabel} {K : Set Curve} {f f' : Prop} (h : Faces e L X K f) (hf : f' → f) : Faces e L X K f' :=
  let ⟨τ, hτ, hs⟩ := h
  ⟨τ, hτ, fun s => ⟨(hs s).1, fun h => (hs s).2 (hf h)⟩⟩

/-- `N11_4Gek.GeomKept`, with the clauses `Faces` and `Snug`. -/
def GeomShort : Prop :=
  ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gatesK i * L) →
      ∀ ρ : ℝ, 0 < ρ → ∃ (d : N11_4Geo.Data) (δ : ℝ), 0 < δ ∧ Geom d p e L δ ∧ d.Tight ρ p e L ∧ d.Held p e L ∧
        (∀ i h j a b, d.Realized p e L T i h j a b →
          Routed e δ (a * L) ((max a b : ℕ) * L) (d.mid i) (d.midF i) (d.edge h) (d.edgeF h)
            (fun s => e.wallValue (p.wall s) ≠ 0)) ∧
        (∀ V, Good T V → ∃ i, (d.mid i).uses e true V.1) ∧
        (∀ V, Good T V → ∃ h, ∀ s, e.wallValue (p.wall s) ≠ 0 → (d.edge h s).uses e false (shieldArc V s)) ∧
        (∀ i, Nice e L 8 True (d.mid i) (d.midF i) (d.midK i)) ∧
        ∀ h s, e.wallValue (p.wall s) ≠ 0 → Nice e L 12 False (d.edge h s) (d.edgeF h s) (d.edgeK h s)

/-- The families of one end, such that every chord with the new gates uses a label with the clauses. -/
theorem exists_famsN (p : Profile) :
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gates i * L) →
      ∀ ρ : ℝ, 0 < ρ → ∃ A : Fams p e L ρ T, ∀ k c, halfChord c → c.Simple →
        subarcIn (famOf p e T k) (40 * L) T.margin c → (∀ i, noReturn (gatesK i * L) (L / 10) c) →
        ∃ j, Nice e L (lvl k) (k = none) (A.lab k j) (A.G k j) (A.P k j) ∧ (A.lab k j).uses e false c ∧ (A.lab k j).uses e true c := by
  filter_upwards [exists_fams familyStep p, familyShort] with L hA hF e T hT ρ hρ
  obtain ⟨A⟩ := hA e T hT ρ hρ
  have fam : ∀ k : Kind p e, FamOK (famOf p e T k) := by
    rintro (_ | s)
    · exact ⟨hT.2.2.2.1.1, fun c hc => ⟨(hT.2.2.2.1.2 c hc).1, (hT.2.2.2.1.2 c hc).2.trans
        inter_subset_left⟩, Or.inl hT.2.2.2.2.1⟩
    · obtain ⟨hK, hw⟩ := hT.2.2.2.2.2.1 s.1
      refine ⟨hK.1, fun c hc => ⟨(hK.2 c hc).1, (hK.2 c hc).2.trans inter_subset_left⟩,
        Or.inr ⟨s.1, fun c hc => ?_⟩⟩
      have hd : e.displacement (p.wall s.1) ≠ 0 := by
        have := s.2
        cases e <;> simpa [End.wallValue, End.displacement] using this
      have w := hw c hc
      unfold WallShape at w
      rwa [ite_eq_right hd] at w
  have lev : ∀ k : Kind p e, Levels (lvl k) 16 (top k) := by
    rintro (_ | s)
    exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl⟩]
  have hfree : ∀ k : Kind p e, k = none → ∀ c ∈ famOf p e T k, c.trace ⊆ half := by
    rintro _ rfl
    exact hT.2.2.2.2.1
  choose J fin lab G P N0 ok got using fun k : Kind p e =>
    hF e (famOf p e T k) (fam k) _ _ _ (lev k) ρ hρ T.margin hT.1
  obtain ⟨N, hN⟩ : ∃ N, ∀ k, N0 k ≤ N := by
    obtain ⟨N, hN⟩ := (Set.finite_range N0).bddAbove
    exact ⟨N, fun k => hN ⟨k, rfl⟩⟩
  refine ⟨⟨fun k => A.J k ⊕ J k, fun k => ?_, fun k => Sum.elim (A.lab k) (lab k), fun k => Sum.elim (A.G k) (G k),
    fun k => Sum.elim (A.P k) (P k), max A.N N, ?_, ?_⟩, ?_⟩
  · have := A.fin k
    have := fin k
    infer_instance
  · rintro k (j | j)
    · exact { A.ok k j with box := fun M hM => (A.ok k j).box M ((le_max_left _ _).trans hM) }
    · exact { (ok k j).1 with box := fun M hM => (ok k j).1.box M ((hN k).trans ((le_max_right _ _).trans hM)) }
  · intro k c h1 h2 h3 h4
    obtain ⟨j, hj⟩ := A.got k c h1 h2 h3 h4
    exact ⟨Sum.inl j, hj⟩
  · intro k c h1 h2 h3 h4
    obtain ⟨j, hj⟩ := got k c h1 h2 h3 h4
    exact ⟨Sum.inr j, ⟨(ok k j).2.1, (ok k j).2.2.1.imp (hfree k), (ok k j).2.2.2⟩, hj⟩

/-! ### The labels which are kept -/

section
variable {p : Profile} {e : End} {L ρ : ℝ} {T : BandTests} (A : Fams p e L ρ T)

theorem got_midN (hT : T.valid p e 40 L (fun i => gatesK i * L))
    (got : ∀ k c, halfChord c → c.Simple → subarcIn (famOf p e T k) (40 * L) T.margin c →
      (∀ i, noReturn (gatesK i * L) (L / 10) c) →
      ∃ j, Nice e L (lvl k) (k = none) (A.lab k j) (A.G k j) (A.P k j) ∧ (A.lab k j).uses e false c ∧ (A.lab k j).uses e true c)
    (V : Visible) (hV : Good T V) :
    ∃ i, Nice e L 8 True (A.data.mid i) (A.data.midF i) (A.data.midK i) ∧ (A.data.mid i).uses e true V.1 := by
  obtain ⟨-, m1, -, -, -, hret⟩ := hT.2.2.2.2.2.2.2.2 V (fun c hc => (hV.1 c hc).1) hV.2
  have hc := hV.1 V.1 (Or.inl rfl)
  obtain ⟨j, hq, -, hj⟩ := got none V.1 hc.1 hc.2 m1 (fun i => hret i _ (Or.inl rfl))
  let u : A.U none := ⟨j, V.1, hc.1, hc.2, hj⟩
  exact ⟨A.em u, (congrArg (fun u : A.U none => Nice e L 8 True (A.lab none u.1) (A.G none u.1) (A.P none u.1) ∧ (A.lab none u.1).uses e true V.1)
    (A.em.symm_apply_apply u)).mpr ⟨⟨hq.1, hq.2.1.imp fun _ => rfl, hq.2.2⟩, hj⟩⟩

theorem got_edgeN (hT : T.valid p e 40 L (fun i => gatesK i * L))
    (got : ∀ k c, halfChord c → c.Simple → subarcIn (famOf p e T k) (40 * L) T.margin c →
      (∀ i, noReturn (gatesK i * L) (L / 10) c) →
      ∃ j, Nice e L (lvl k) (k = none) (A.lab k j) (A.G k j) (A.P k j) ∧ (A.lab k j).uses e false c ∧ (A.lab k j).uses e true c)
    (V : Visible) (hV : Good T V) :
    ∃ h, ∀ s, e.wallValue (p.wall s) ≠ 0 →
      Nice e L 12 False (A.data.edge h s) (A.data.edgeF h s) (A.data.edgeK h s) ∧ (A.data.edge h s).uses e false (shieldArc V s) := by
  obtain ⟨-, -, -, el, er, hret⟩ := hT.2.2.2.2.2.2.2.2 V (fun c hc => (hV.1 c hc).1) hV.2
  have pick : ∀ a : Active p e, ∃ u : A.U (some a), Nice e L 12 False (A.lab (some a) u.1) (A.G (some a) u.1) (A.P (some a) u.1) ∧
      (A.lab (some a) u.1).uses e false (shieldArc V a.1) := by
    rintro ⟨s, hs⟩
    cases s
    · have hc := hV.1 V.2.1.1 (Or.inr (Or.inl rfl))
      obtain ⟨j, hq, hj, -⟩ := got (some ⟨.left, hs⟩) V.2.1.1 hc.1 hc.2 el
        (fun i => hret i _ (Or.inr (Or.inl rfl)))
      exact ⟨⟨j, V.2.1.1, hc.1, hc.2, hj⟩, ⟨hq.1, hq.2.1.imp False.elim, hq.2.2⟩, hj⟩
    · have hc := hV.1 V.2.1.2 (Or.inr (Or.inr (Or.inl rfl)))
      obtain ⟨j, hq, hj, -⟩ := got (some ⟨.right, hs⟩) V.2.1.2 hc.1 hc.2 er
        (fun i => hret i _ (Or.inr (Or.inr (Or.inl rfl))))
      exact ⟨⟨j, V.2.1.2, hc.1, hc.2, hj⟩, ⟨hq.1, hq.2.1.imp False.elim, hq.2.2⟩, hj⟩
  choose f hf using pick
  let w : A.W := f
  refine ⟨A.ew w, fun s hs => ?_⟩
  rw [A.edge_eq (A.ew w) s hs, A.edgeF_eq (A.ew w) s hs, A.edgeK_eq (A.ew w) s hs]
  exact (congrArg (fun w : A.W => Nice e L 12 False (A.lab (some ⟨s, hs⟩) (w ⟨s, hs⟩).1) (A.G (some ⟨s, hs⟩) (w ⟨s, hs⟩).1)
      (A.P (some ⟨s, hs⟩) (w ⟨s, hs⟩).1) ∧
    (A.lab (some ⟨s, hs⟩) (w ⟨s, hs⟩).1).uses e false (shieldArc V s)) (A.ew.symm_apply_apply w)).mpr (hf ⟨s, hs⟩)

end

theorem geomShort : GeomShort := by
  intro p _ _
  filter_upwards [exists_famsN p, eventually_ge_atTop (1 : ℝ)] with L hfam hL1
  intro e T hTK ρg hρg
  have hT := valid_old hTK
  have hμ : 0 < T.margin := hT.1
  set ρ : ℝ := min ρg (min T.margin 1 / 16) with hρdef
  have hρ0 : 0 < ρ := lt_min hρg (div_pos (lt_min hμ one_pos) (by norm_num))
  have hρ1 : ρ ≤ 1 / 16 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hρ2 : ρ ≤ T.margin / 16 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  obtain ⟨A, got⟩ := hfam e T hT ρ hρ0
  obtain ⟨δ1, hδ1, R1⟩ := A.triples routesStep hT hL1 hρ0 hρ1 hρ2
  obtain ⟨δ2, hδ2, R2⟩ := A.single routesStep
  have hgeom : Geom A.data p e L (min δ1 δ2) := A.geom hT fun k u x hx => by
    obtain ⟨r, hr⟩ := R2 k u x hx
    exact ⟨r, route_mono (min_le_right _ _) hr⟩
  -- the labels with the clauses
  let M : Type := {i : Fin A.data.m // Nice e L 8 True (A.data.mid i) (A.data.midF i) (A.data.midK i)}
  let W : Type := {h : Fin A.data.w // ∀ s, e.wallValue (p.wall s) ≠ 0 → Nice e L 12 False (A.data.edge h s) (A.data.edgeF h s) (A.data.edgeK h s)}
  let em : M ≃ Fin (Nat.card M) := Finite.equivFin _
  let ew : W ≃ Fin (Nat.card W) := Finite.equivFin _
  let f : Fin (Nat.card M) → Fin A.data.m := fun i => (em.symm i).1
  let g : Fin (Nat.card W) → Fin A.data.w := fun h => (ew.symm h).1
  refine ⟨sub A.data f g, min δ1 δ2, lt_min hδ1 hδ2, geom_sub f g hgeom, tight_sub f g (A.tight.mono (min_le_left _ _)),
    held_sub f g A.held_all, fun i h j a b hf => routed_mono (min_le_left _ _) (R1 (f i) (g h) (f j) a b hf),
    fun V hV => ?_, fun V hV => ?_, fun i => (em.symm i).2, fun h => (ew.symm h).2⟩
  · obtain ⟨i, hq, hi⟩ := got_midN A hTK got V hV
    exact ⟨em ⟨i, hq⟩, (congrArg (fun u : M => (A.data.mid u.1).uses e true V.1) (em.symm_apply_apply ⟨i, hq⟩)).mpr hi⟩
  · obtain ⟨h, hh⟩ := got_edgeN A hTK got V hV
    let u : W := ⟨h, fun s hs => (hh s hs).1⟩
    refine ⟨ew u, fun s hs => ?_⟩
    exact (congrArg (fun u : W => (A.data.edge u.1 s).uses e false (shieldArc V s)) (ew.symm_apply_apply u)).mpr
      (hh s hs).2

/-! ### The models with room -/

/-- **The labels of the data have models with room.** (`N11_4Geo.modelled_of`, with `labelRoom_of`.) -/
theorem roomed_of {d : N11_4Geo.Data} {p : Profile} {e : End} {L δ ρ : ℝ} {T : BandTests}
    (hT : T.valid p e 40 L (fun i => gates i * L)) (hL1 : 1 ≤ L) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hρ2 : ρ ≤ T.margin / 32)
    (hg : Geom d p e L δ)
    (hap : let A := d.labels (d.Realized p e L T)
        Separated A p e L ∧
        (∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
          let t := ((max a b : ℕ) : ℝ) * L
          Clear e (a * L) t (a * L + 7 * L) (A.mid i).broad (A.edge h s).broad ∧
          Clear e (a * L) t (t + 11 * L) (A.mid i).longer (A.edge h s).broad ∧
          ∀ s', s' ≠ s → e.wallValue (p.wall s') ≠ 0 →
            Clear e t t (t + 11 * L) (A.edge h s).broad (A.edge h s').broad) ∧
        ∃ σ : ℝ, 0 < σ ∧
          (∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
            ∀ x ∈ d.midK i, ∀ y ∈ d.edgeK h s,
            let m := (a : ℝ) * L - ((max a b : ℕ) : ℝ) * L
            separation (inBand (20 * L) (movedTo e m x)) (inBand (20 * L) y) σ ∧
            OffTube e 0 (A.edge h s).broad 0 (movedTo e m x) ∧
            OffTube e m (A.mid i).broad 0 y ∧ OffTube e m (A.mid i).longer 0 y ∧
            Disjoint (movedTo e m x).trace (boxAt e 0 (A.edge h s).B) ∧
            Disjoint y.trace (boxAt e m (A.mid i).B)) ∧
          ∀ i h j a b, A.fits i h j a b → ∀ s s', s ≠ s' →
            e.wallValue (p.wall s) ≠ 0 → e.wallValue (p.wall s') ≠ 0 →
            ∀ y ∈ d.edgeK h s, ∀ y' ∈ d.edgeK h s',
            separation (inBand (20 * L) y) (inBand (20 * L) y') σ ∧
            OffTube e 0 (A.edge h s').broad 0 y ∧ Disjoint y.trace (boxAt e 0 (A.edge h s').B))
    (hδ : 0 < δ) (hrouted : ∀ i h j a b, d.Realized p e L T i h j a b →
      Routed e δ (a * L) ((max a b : ℕ) * L) (d.mid i) (d.midF i) (d.edge h) (d.edgeF h)
        (fun s => e.wallValue (p.wall s) ≠ 0))
    (ht : d.Tight ρ p e L) (hm : ∀ i, Nice e L 8 True (d.mid i) (d.midF i) (d.midK i))
    (he : ∀ h s, e.wallValue (p.wall s) ≠ 0 → Nice e L 12 False (d.edge h s) (d.edgeF h s) (d.edgeK h s)) :
    N11_4Lrc.Roomed (d.labels (d.Realized p e L T)) p e L := by
  have hL : 0 < L := by linarith
  obtain ⟨hsep, hclear, σ, hσ, hmixed, hshields⟩ := hap
  refine ⟨d.N, d.H, δ, σ, d.midF, d.edgeF, d.midK, d.edgeK,
    ⟨hδ, hg.midBox, hg.edgeBox, hg.midInner, hg.edgeInner, hsep, hg.midThrough, hg.narrower,
      hg.edgeThrough, hclear, fun i h j a b hf => hrouted i h j a b hf⟩,
    ⟨hσ, fun i c hc => ?_, fun j s hs c hc => ?_, hg.midCompact, hg.edgeCompact, hmixed,
      hshields⟩, fun i h j a b hJ hc => labelRoom_of hT hL1 hρ0 hρ1 hρ2 hg ht hJ.fits (hm i).2.1 (hm i).2.2 (fun s hs => (he h s hs).2) σ hJ hc⟩
  · exact check_startIn hL (hg.midCheck i) (hg.midBasic i).1 c hc
  · exact check_startIn hL (hg.edgeCheck j s hs) (hg.edgeBasic j s hs).1 c hc

/-- **The labels exist, with the room clause in its last words.** -/
theorem roomScheme : N11_4Lrc.RoomScheme := by
  intro k _ p hp hw
  refine ⟨24 + 4, gatesK, gatesK_cover, ?_⟩
  filter_upwards [geomShort p hp hw, apart_of_tight p hp hw, eventually_ge_atTop (1 : ℝ)]
    with L hgeom hap hL1
  have hL : 0 < L := by linarith
  intro T hT
  have hT' := fun e => valid_old (hT e)
  have one : ∀ e, ∃ A : Labels, (A.valid p e L ∧ Modelled A p e L) ∧ Guarded A p e L ∧
      N11_4Protected.ShieldsUsed A p e ∧ Kept A p e L ∧ N11_4Lrc.Roomed A p e L ∧ A.covers p e L (T e) := by
    intro e
    have hTe := valid_old (hT e)
    have hswap := hTe.2.2.2.2.2.2.2.1
    have hμ : 0 < (T e).margin := hTe.1
    obtain ⟨ρ1, hρ1, h1⟩ := hap e (T e) hTe
    set ρ : ℝ := min ρ1 (min (T e).margin 1 / 32) with hρ
    have hρ0 : 0 < ρ := lt_min hρ1 (div_pos (lt_min hμ one_pos) (by norm_num))
    have r1 : ρ ≤ 1 / 32 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have r2 : ρ ≤ (T e).margin / 32 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    obtain ⟨d, δ, hδ, hg, ht, hh, hrouted, catchMid, catchEdge, k1, k2⟩ := hgeom e (T e) (hT e) ρ hρ0
    exact ⟨d.labels (d.Realized p e L (T e)),
      ⟨valid_of hg hL hswap, modelled_of hg hL hδ hrouted (h1 d δ hδ hg (ht.mono (min_le_left _ _)))⟩,
      guarded_of_held hTe hL1 hρ0 (by linarith) (by linarith) hg ht hh, fun i h j a b hf => realized_uses hf, ⟨fun i => (k1 i).1, fun h s hs => (k2 h s hs).1⟩,
      roomed_of (hT' e) hL1 hρ0 r1 r2 hg (h1 d δ hδ hg (ht.mono (min_le_left _ _))) hδ hrouted ht k1 k2,
      covers_of hL hswap catchMid catchEdge⟩
  choose A hA using one
  exact ⟨A, ⟨⟨⟨⟨⟨fun e => (hA e).1.1, fun e => (hA e).1.2⟩, fun e => (hA e).2.1⟩,
    fun e => (hA e).2.2.1⟩, fun e => (hA e).2.2.2.1⟩, fun e => (hA e).2.2.2.2.1⟩, fun e => (hA e).2.2.2.2.2⟩

end IGBlueprint.Lib.N11_4Lrw
