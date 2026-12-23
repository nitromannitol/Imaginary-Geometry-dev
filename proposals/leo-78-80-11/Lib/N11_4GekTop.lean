import IGBlueprint.Lib.N11_4GekFam
import IGBlueprint.Lib.N11_4GeoFin

/-!
# Node 11.4: the labels exist, with the clause `Kept`

`schemeKept : R11w.Jn.SchemeFor AdmUsedK`, where `AdmUsedK` is `AdmUsed` and `Kept` at both ends (`N11_4RomDef`).

The labels of each family are those of `familyStep` together with those of `familyKept`; every chord which passes the test with the
gates `gatesK` uses one of the second kind.  So the data `Fams` of `N11_4GeoAsm` are used as they are, and in the end only the
labels with the clause `Stay` are kept (`Data.sub`): each clause on the data passes to fewer labels.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4Gek
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo
open IGBlueprint.Lib.N11_4Fix IGBlueprint.R11w.Rom

/-! ### Fewer labels -/

/-- The data with a choice of the middles and of the shields. -/
def sub (d : N11_4Geo.Data) {m w : ℕ} (f : Fin m → Fin d.m) (g : Fin w → Fin d.w) : N11_4Geo.Data where
  m := m
  w := w
  N := d.N
  H := d.H
  mid := fun i => d.mid (f i)
  edge := fun h => d.edge (g h)
  midF := fun i => d.midF (f i)
  edgeF := fun h => d.edgeF (g h)
  midK := fun i => d.midK (f i)
  edgeK := fun h => d.edgeK (g h)

section
variable {d : N11_4Geo.Data} {m w : ℕ} (f : Fin m → Fin d.m) (g : Fin w → Fin d.w) {p : Profile} {e : End} {L : ℝ}

theorem geom_sub {δ : ℝ} (h : Geom d p e L δ) : Geom (sub d f g) p e L δ where
  midCheck := fun i => h.midCheck (f i)
  edgeCheck := fun j => h.edgeCheck (g j)
  midBasic := fun i => h.midBasic (f i)
  edgeBasic := fun j => h.edgeBasic (g j)
  midNear := fun i => h.midNear (f i)
  edgeNear := fun j => h.edgeNear (g j)
  midBox := fun i => h.midBox (f i)
  edgeBox := fun j => h.edgeBox (g j)
  midInner := fun i => h.midInner (f i)
  edgeInner := fun j => h.edgeInner (g j)
  midThrough := fun i => h.midThrough (f i)
  narrower := fun i => h.narrower (f i)
  edgeThrough := fun j => h.edgeThrough (g j)
  midEnd := fun i => h.midEnd (f i)
  edgeEnd := fun j => h.edgeEnd (g j)
  midCompact := fun i => h.midCompact (f i)
  edgeCompact := fun j => h.edgeCompact (g j)
  midRoute := fun i => h.midRoute (f i)
  edgeRoute := fun j => h.edgeRoute (g j)

theorem tight_sub {ρ : ℝ} (h : d.Tight ρ p e L) : (sub d f g).Tight ρ p e L :=
  ⟨fun i => h.mid (f i), fun i => h.long (f i), fun j => h.edge (g j)⟩

theorem held_sub (h : d.Held p e L) : (sub d f g).Held p e L :=
  ⟨fun i => h.lane (f i), fun i => h.mid (f i), fun i => h.long (f i), fun j => h.edge (g j)⟩

end

/-! ### The families of one end -/

/-- `GeomLabels` for the test with the gates `gatesK`, with the clause `Stay`. -/
def GeomKept : Prop :=
  ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gatesK i * L) →
      ∀ ρ : ℝ, 0 < ρ → ∃ (d : N11_4Geo.Data) (δ : ℝ), 0 < δ ∧ Geom d p e L δ ∧ d.Tight ρ p e L ∧ d.Held p e L ∧
        (∀ i h j a b, d.Realized p e L T i h j a b →
          Routed e δ (a * L) ((max a b : ℕ) * L) (d.mid i) (d.midF i) (d.edge h) (d.edgeF h)
            (fun s => e.wallValue (p.wall s) ≠ 0)) ∧
        (∀ V, Good T V → ∃ i, (d.mid i).uses e true V.1) ∧
        (∀ V, Good T V → ∃ h, ∀ s, e.wallValue (p.wall s) ≠ 0 → (d.edge h s).uses e false (shieldArc V s)) ∧
        (∀ i, Stay e L 8 (d.mid i).broad) ∧
        ∀ h s, e.wallValue (p.wall s) ≠ 0 → Stay e L 12 (d.edge h s).broad

/-- The families of one end, such that every chord with the new gates uses a label with `Stay`. -/
theorem exists_famsK (p : Profile) :
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gates i * L) →
      ∀ ρ : ℝ, 0 < ρ → ∃ A : Fams p e L ρ T, ∀ k c, halfChord c → c.Simple →
        subarcIn (famOf p e T k) (40 * L) T.margin c → (∀ i, noReturn (gatesK i * L) (L / 10) c) →
        ∃ j, Stay e L (lvl k) (A.lab k j).broad ∧ (A.lab k j).uses e false c ∧ (A.lab k j).uses e true c := by
  filter_upwards [exists_fams familyStep p, familyKept] with L hA hF e T hT ρ hρ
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
    exact ⟨Sum.inr j, (ok k j).2, hj⟩

/-! ### The labels which are kept -/

section
variable {p : Profile} {e : End} {L ρ : ℝ} {T : BandTests} (A : Fams p e L ρ T)

theorem got_midK (hT : T.valid p e 40 L (fun i => gatesK i * L))
    (got : ∀ k c, halfChord c → c.Simple → subarcIn (famOf p e T k) (40 * L) T.margin c →
      (∀ i, noReturn (gatesK i * L) (L / 10) c) →
      ∃ j, Stay e L (lvl k) (A.lab k j).broad ∧ (A.lab k j).uses e false c ∧ (A.lab k j).uses e true c)
    (V : Visible) (hV : Good T V) :
    ∃ i, Stay e L 8 (A.data.mid i).broad ∧ (A.data.mid i).uses e true V.1 := by
  obtain ⟨-, m1, -, -, -, hret⟩ := hT.2.2.2.2.2.2.2.2 V (fun c hc => (hV.1 c hc).1) hV.2
  have hc := hV.1 V.1 (Or.inl rfl)
  obtain ⟨j, hq, -, hj⟩ := got none V.1 hc.1 hc.2 m1 (fun i => hret i _ (Or.inl rfl))
  let u : A.U none := ⟨j, V.1, hc.1, hc.2, hj⟩
  exact ⟨A.em u, (congrArg (fun u : A.U none => Stay e L 8 (A.lab none u.1).broad ∧ (A.lab none u.1).uses e true V.1)
    (A.em.symm_apply_apply u)).mpr ⟨hq, hj⟩⟩

theorem got_edgeK (hT : T.valid p e 40 L (fun i => gatesK i * L))
    (got : ∀ k c, halfChord c → c.Simple → subarcIn (famOf p e T k) (40 * L) T.margin c →
      (∀ i, noReturn (gatesK i * L) (L / 10) c) →
      ∃ j, Stay e L (lvl k) (A.lab k j).broad ∧ (A.lab k j).uses e false c ∧ (A.lab k j).uses e true c)
    (V : Visible) (hV : Good T V) :
    ∃ h, ∀ s, e.wallValue (p.wall s) ≠ 0 →
      Stay e L 12 (A.data.edge h s).broad ∧ (A.data.edge h s).uses e false (shieldArc V s) := by
  obtain ⟨-, -, -, el, er, hret⟩ := hT.2.2.2.2.2.2.2.2 V (fun c hc => (hV.1 c hc).1) hV.2
  have pick : ∀ a : Active p e, ∃ u : A.U (some a), Stay e L 12 (A.lab (some a) u.1).broad ∧
      (A.lab (some a) u.1).uses e false (shieldArc V a.1) := by
    rintro ⟨s, hs⟩
    cases s
    · have hc := hV.1 V.2.1.1 (Or.inr (Or.inl rfl))
      obtain ⟨j, hq, hj, -⟩ := got (some ⟨.left, hs⟩) V.2.1.1 hc.1 hc.2 el
        (fun i => hret i _ (Or.inr (Or.inl rfl)))
      exact ⟨⟨j, V.2.1.1, hc.1, hc.2, hj⟩, hq, hj⟩
    · have hc := hV.1 V.2.1.2 (Or.inr (Or.inr (Or.inl rfl)))
      obtain ⟨j, hq, hj, -⟩ := got (some ⟨.right, hs⟩) V.2.1.2 hc.1 hc.2 er
        (fun i => hret i _ (Or.inr (Or.inr (Or.inl rfl))))
      exact ⟨⟨j, V.2.1.2, hc.1, hc.2, hj⟩, hq, hj⟩
  choose f hf using pick
  let w : A.W := f
  refine ⟨A.ew w, fun s hs => ?_⟩
  rw [A.edge_eq (A.ew w) s hs]
  exact (congrArg (fun w : A.W => Stay e L 12 (A.lab (some ⟨s, hs⟩) (w ⟨s, hs⟩).1).broad ∧
    (A.lab (some ⟨s, hs⟩) (w ⟨s, hs⟩).1).uses e false (shieldArc V s)) (A.ew.symm_apply_apply w)).mpr (hf ⟨s, hs⟩)

end

theorem geomKept : GeomKept := by
  intro p _ _
  filter_upwards [exists_famsK p, eventually_ge_atTop (1 : ℝ)] with L hfam hL1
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
  -- the labels with the clause
  let M : Type := {i : Fin A.data.m // Stay e L 8 (A.data.mid i).broad}
  let W : Type := {h : Fin A.data.w // ∀ s, e.wallValue (p.wall s) ≠ 0 → Stay e L 12 (A.data.edge h s).broad}
  let em : M ≃ Fin (Nat.card M) := Finite.equivFin _
  let ew : W ≃ Fin (Nat.card W) := Finite.equivFin _
  let f : Fin (Nat.card M) → Fin A.data.m := fun i => (em.symm i).1
  let g : Fin (Nat.card W) → Fin A.data.w := fun h => (ew.symm h).1
  refine ⟨sub A.data f g, min δ1 δ2, lt_min hδ1 hδ2, geom_sub f g hgeom, tight_sub f g (A.tight.mono (min_le_left _ _)),
    held_sub f g A.held_all, fun i h j a b hf => routed_mono (min_le_left _ _) (R1 (f i) (g h) (f j) a b hf),
    fun V hV => ?_, fun V hV => ?_, fun i => (em.symm i).2, fun h => (ew.symm h).2⟩
  · obtain ⟨i, hq, hi⟩ := got_midK A hTK got V hV
    exact ⟨em ⟨i, hq⟩, (congrArg (fun u : M => (A.data.mid u.1).uses e true V.1) (em.symm_apply_apply ⟨i, hq⟩)).mpr hi⟩
  · obtain ⟨h, hh⟩ := got_edgeK A hTK got V hV
    let u : W := ⟨h, fun s hs => (hh s hs).1⟩
    refine ⟨ew u, fun s hs => ?_⟩
    exact (congrArg (fun u : W => (A.data.edge u.1 s).uses e false (shieldArc V s)) (ew.symm_apply_apply u)).mpr
      (hh s hs).2

/-! ### The assembly -/

/-- `AdmUsed`, and no broad tube doubles back in its last band. -/
def AdmUsedK (p : Profile) (L : ℝ) (A : Scheme) : Prop := AdmUsed p L A ∧ ∀ e, Kept (A e) p e L

theorem AdmUsedK.used {p : Profile} {L : ℝ} {A : Scheme} (h : AdmUsedK p L A) : AdmUsed p L A := h.1

/-- The condition of the room lemma. -/
theorem AdmUsedK.kept {p : Profile} {L : ℝ} {A : Scheme} (h : AdmUsedK p L A) : AdmKept p L A := ⟨h.1.1, h.2⟩

/-- **The labels exist, with the clause `Kept`.** -/
theorem schemeKept : R11w.Jn.SchemeFor AdmUsedK := by
  intro k _ p hp hw
  refine ⟨24 + 4, gatesK, gatesK_cover, ?_⟩
  filter_upwards [geomKept p hp hw, apart_of_tight p hp hw, eventually_ge_atTop (1 : ℝ)]
    with L hgeom hap hL1
  have hL : 0 < L := by linarith
  intro T hT
  have one : ∀ e, ∃ A : Labels, (A.valid p e L ∧ Modelled A p e L) ∧ Guarded A p e L ∧
      N11_4Protected.ShieldsUsed A p e ∧ Kept A p e L ∧ A.covers p e L (T e) := by
    intro e
    have hTe := valid_old (hT e)
    have hswap := hTe.2.2.2.2.2.2.2.1
    have hμ : 0 < (T e).margin := hTe.1
    obtain ⟨ρ1, hρ1, h1⟩ := hap e (T e) hTe
    set ρ : ℝ := min ρ1 (min (T e).margin 1 / 16) with hρ
    have hρ0 : 0 < ρ := lt_min hρ1 (div_pos (lt_min hμ one_pos) (by norm_num))
    have r1 : ρ ≤ 1 / 16 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have r2 : ρ ≤ (T e).margin / 16 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    obtain ⟨d, δ, hδ, hg, ht, hh, hrouted, catchMid, catchEdge, k1, k2⟩ := hgeom e (T e) (hT e) ρ hρ0
    exact ⟨d.labels (d.Realized p e L (T e)),
      ⟨valid_of hg hL hswap, modelled_of hg hL hδ hrouted (h1 d δ hδ hg (ht.mono (min_le_left _ _)))⟩,
      guarded_of_held hTe hL1 hρ0 r1 r2 hg ht hh, fun i h j a b hf => realized_uses hf, ⟨k1, k2⟩,
      covers_of hL hswap catchMid catchEdge⟩
  choose A hA using one
  exact ⟨A, ⟨⟨⟨⟨fun e => (hA e).1.1, fun e => (hA e).1.2⟩, fun e => (hA e).2.1⟩,
    fun e => (hA e).2.2.1⟩, fun e => (hA e).2.2.2.1⟩, fun e => (hA e).2.2.2.2⟩

end IGBlueprint.Lib.N11_4Gek
