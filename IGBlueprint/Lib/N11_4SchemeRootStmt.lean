import IGBlueprint.S11Factor
import IGBlueprint.Lib.N11_4Models
import IGBlueprint.Lib.N11_4Check
import IGBlueprint.Lib.N11_4ApartGeom
import IGBlueprint.Lib.N11_4Repaired

/-! THIS FILE RESTS ON A CHANGE OF `BoxData.valid`: the crossings in `F.K` satisfy `Lib.N11_4R.Crosses` (no
`Disjoint c.openTrace (v ∪ w)`), see Lib/N11_4Repaired; with the frozen clause `SchemeStmt` is false. The change is
now in `Lib.N11_4.LabelBox` (files N11_4Models, N11_4Check, N11_4LabelBox of branch team/c6), used as they are.
The same clause is in `BoxData.valid` from commit 42e52884 (branch leo/box-valid, not on main).

11.4, `SchemeStmt` of RootCheck from named pieces. Uses Q = Lib.N11_4Models of team/c6 42d590d5 (`startIn K e n m` with 20L, 15L).

`fits i h j a b` is DEFINED as "some good configuration realizes the triple", so `covers` and the swap
symmetry are proved here. Pieces (all `sorry`); paper test (k<=2, (2,8/3], (8/3,4):
no piece mentions k; walk arcs may touch their wall above 4 — every clause allows it):
 `geom_labels`      finitely many models = limits of the parts up to 20L of good chords (compactness of
                    `T.middle`, `T.edge`); box at the first point of level -L/5, thin tubes, `midK` = a small
                    closed ball of the models. Heavy; uses 10.9 and a local chart of a simple arc.
                    Also: `Routed` for every realized triple (11.2, room). Each tube is built round one
                    model arc; single routes, tails beyond the last patches chosen in the order of the three
                    arcs.
 `check_measurable`, `check_local`, `check_margins`, `check_startIn`
                    the test of `checkArc`; Lib/N11_3FinMea, `meas_follows`, order matching.
 `apart_of_tight`   S3, clear, mixed, shields: triangle inequality from the margin of the test.
 The routes cannot be a statement about all data with `Geom` and `Data.Tight`: a patch may have several
 components, so a tube may have a second disjoint corridor whose end is cut off by the middle route. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Root11_4Scheme
open IGBlueprint IGBlueprint.Lib.N11_4

def Admissible (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  (∀ e, (A e).valid p e L) ∧ ∀ e, Modelled (A e) p e L

def SchemeStmt : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme, Admissible p L A ∧
          (∀ e i h j a b, (A e).fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
            ∃ c, Uses ((A e).edge h s) e c) ∧
          ∀ e, (A e).covers p e L (T e)

/-! ### The gates -/

def gates : Fin 16 → ℝ := ![0,4,7,8,11,12,15,16,0,-4,-7,-8,-11,-12,-15,-16]

theorem gates_cover : coversGates gates := by
  refine ⟨fun i => ?_, fun s h hh => ?_⟩
  · fin_cases i <;> norm_num [gates]
  · have key : (∃ i, gates i = h) ∧ ∃ i, gates i = -h := by
      simp only [mem_insert_iff, mem_singleton_iff] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, rfl⟩, ⟨0, neg_zero.symm⟩⟩
      · exact ⟨⟨1, rfl⟩, ⟨9, rfl⟩⟩
      · exact ⟨⟨2, rfl⟩, ⟨10, rfl⟩⟩
      · exact ⟨⟨3, rfl⟩, ⟨11, rfl⟩⟩
      · exact ⟨⟨4, rfl⟩, ⟨12, rfl⟩⟩
      · exact ⟨⟨5, rfl⟩, ⟨13, rfl⟩⟩
      · exact ⟨⟨6, rfl⟩, ⟨14, rfl⟩⟩
      · exact ⟨⟨7, rfl⟩, ⟨15, rfl⟩⟩
    cases s
    · obtain ⟨i, hi⟩ := key.2
      exact ⟨i, by simp [hi, Side.sign]⟩
    · obtain ⟨i, hi⟩ := key.1
      exact ⟨i, by simp [hi, Side.sign]⟩

/-! ### Good configurations, the canonical arc test, the data of one end -/

/-- A visible configuration of simple chords which passes the band tests. -/
def Good (T : BandTests) (V : Visible) : Prop :=
  (∀ c ∈ ({V.1, V.2.1.1, V.2.1.2, V.2.2} : Set Curve), halfChord c ∧ c.Simple) ∧
    V.localView 0 T.view ∈ T.accept

def shieldArc (V : Visible) (s : Side) : Curve := s.select V.2.1.1 V.2.1.2

structure Data where
  m : ℕ
  w : ℕ
  N : ℕ
  H : ℝ
  mid : Fin m → ArcLabel
  edge : Fin w → Side → ArcLabel
  midF : Fin m → BoxData
  edgeF : Fin w → Side → BoxData
  midK : Fin m → Set Curve
  edgeK : Fin w → Side → Set Curve

def Data.labels (d : Data) (F : Fin d.m → Fin d.w → Fin d.m → ℕ → ℕ → Prop) : Labels :=
  ⟨d.m, d.w, d.mid, d.edge, F⟩

/-- The triples which some good configuration realizes. -/
def Data.Realized (d : Data) (p : Profile) (e : End) (L : ℝ) (T : BandTests)
    (i : Fin d.m) (h : Fin d.w) (j : Fin d.m) (a b : ℕ) : Prop :=
  a ≤ 1 ∧ b ≤ 1 ∧ min a b = 0 ∧ ∃ (D : ℝ) (u : Curve) (w : Walks) (v : Curve),
    w.proper ∧ central u (shields w) ∧ central v (shields w) ∧ w.uninterrupted p e (D - 40 * L) ∧
    Labels.good T e (D + a * L) (u, shields w, v) ∧ Labels.good T e (D + b * L) (u, shields w, v) ∧
    (d.mid i).fits e (D + a * L) true u ∧ (d.mid j).fits e (D + b * L) true v ∧
    ∀ s, e.wallValue (p.wall s) ≠ 0 →
      (d.edge h s).fits e (max (D + a * L) (D + b * L)) false (walkArc w s false)

/-- Every clause of the geometry which speaks of one label. -/
structure Geom (d : Data) (p : Profile) (e : End) (L δ : ℝ) : Prop where
  midCheck : ∀ i, (d.mid i).checkArc = checkArc e L (d.midK i)
  edgeCheck : ∀ j s, e.wallValue (p.wall s) ≠ 0 → (d.edge j s).checkArc = checkArc e L (d.edgeK j s)
  midBasic : ∀ i, (d.mid i).B.valid ∧ (d.mid i).B.area ⊆ band 0 (L / 2) ∧
    (d.mid i).broad.valid ∧ (d.mid i).longer.valid
  edgeBasic : ∀ j s, e.wallValue (p.wall s) ≠ 0 → (d.edge j s).B.valid ∧
    (d.edge j s).B.area ⊆ band 0 (L / 2) ∧ (d.edge j s).broad.valid
  midNear : ∀ i, ∀ T ∈ ({(d.mid i).broad, (d.mid i).longer} : Set Tube), ∀ k < T.n,
    T.patch k ∩ closure half ⊆ e.near (-L)
  edgeNear : ∀ j s, e.wallValue (p.wall s) ≠ 0 → ∀ k < (d.edge j s).broad.n,
    (d.edge j s).broad.patch k ∩ closure half ⊆ e.near (-L)
  midBox : ∀ i, LabelBox (d.mid i) e d.N d.H (d.midF i)
  edgeBox : ∀ j s, e.wallValue (p.wall s) ≠ 0 → LabelBox (d.edge j s) e d.N d.H (d.edgeF j s)
  midInner : ∀ i, Inner (d.midF i)
  edgeInner : ∀ j s, e.wallValue (p.wall s) ≠ 0 → Inner (d.edgeF j s)
  midThrough : ∀ i, Through (d.mid i).broad e L 8 ∧ Through (d.mid i).longer e L 16
  narrower : ∀ i c, (d.mid i).longer.follows c → (d.mid i).broad.follows c
  edgeThrough : ∀ j s, e.wallValue (p.wall s) ≠ 0 → Through (d.edge j s).broad e L 12
  midEnd : ∀ i, (d.mid i).broad.patch ((d.mid i).broad.n - 1) = e.near (8 * L) ∧
    (d.mid i).longer.patch ((d.mid i).longer.n - 1) = e.near (16 * L)
  edgeEnd : ∀ j s, e.wallValue (p.wall s) ≠ 0 →
    (d.edge j s).broad.patch ((d.edge j s).broad.n - 1) = e.near (12 * L)
  midCompact : ∀ i, compactCurves (d.midK i) ∧ ∀ c ∈ d.midK i, c.Simple ∧ c.trace ⊆ half ∧
    OffTube e 0 (d.mid i).broad 1 c ∧ OffTube e 0 (d.mid i).longer 1 c ∧ Staged e L c ∧
      Straight (d.mid i).B c
  edgeCompact : ∀ j s, e.wallValue (p.wall s) ≠ 0 → compactCurves (d.edgeK j s) ∧
    ∀ c ∈ d.edgeK j s, c.Simple ∧ WallShape p e s c ∧ OffTube e 0 (d.edge j s).broad 1 c ∧
      Staged e L c ∧ Straight (d.edge j s).B c
  midRoute : ∀ i, ∀ x ∈ (d.midF i).K, ∃ r, Route (d.mid i).longer e (d.mid i).B δ x r
  edgeRoute : ∀ j s, e.wallValue (p.wall s) ≠ 0 → ∀ x ∈ (d.edgeF j s).K,
    ∃ r, Route (d.edge j s).broad e (d.edge j s).B δ x r

/-- `S` stays in the levels `|·| < Λ`, each of its points within the relative distance `ρ` of `c`. -/
def NearTo (ρ Λ : ℝ) (S : Set Sph) (c : Curve) : Prop :=
  ∀ z ∈ S, z ≠ pt 0 ∧ z ≠ pole ∧ |level z| < Λ ∧
    ∃ z' ∈ c.trace, z' ≠ pt 0 ∧ z' ≠ pole ∧ ‖value z' - value z‖ < ρ * ‖value z‖

/-- Everything of the label stays near every curve which uses it (in the label's frame). -/
def TightOne (ρ L : ℝ) (e : End) (A : ArcLabel) (F : BoxData) (K : Set Curve) (ts : Set Tube) : Prop :=
  ∀ c, Uses A e c → (∀ x ∈ K, NearTo ρ (30 * L) x.trace c) ∧ (∀ x ∈ F.K, NearTo ρ (30 * L) x.trace c) ∧
    NearTo ρ (30 * L) A.B.area c ∧ ∀ T ∈ ts, ∀ k, k + 1 < T.n → NearTo ρ (30 * L) (T.patch k) c

structure Data.Tight (d : Data) (ρ : ℝ) (p : Profile) (e : End) (L : ℝ) : Prop where
  mid : ∀ i, TightOne ρ L e (d.mid i) (d.midF i) (d.midK i) {(d.mid i).broad, (d.mid i).longer}
  edge : ∀ j s, e.wallValue (p.wall s) ≠ 0 →
    TightOne ρ L e (d.edge j s) (d.edgeF j s) (d.edgeK j s) {(d.edge j s).broad}

/-- An edge label of a realized triple is used by a chord: the walk itself, zoomed. -/
theorem realized_uses {d : Data} {p : Profile} {e : End} {L : ℝ} {T : BandTests} {i h j a b}
    (hr : d.Realized p e L T i h j a b) :
    ∀ s, e.wallValue (p.wall s) ≠ 0 → ∃ c, Uses (d.edge h s) e c := by
  obtain ⟨-, -, -, D, u, w, v, hw, -, -, -, -, -, -, -, f3⟩ := hr
  intro s hs
  obtain ⟨hsimple, hhalf⟩ := hw.2 s false
  exact ⟨_, Lib.N6_5.halfChord_map_dilation hhalf (Real.exp_pos _),
    Lib.N6_5.simple_map_dilation hsimple (Real.exp_pos _), f3 s hs⟩

/-! ### The pieces -/

theorem geom_labels (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gates i * L) →
      ∀ ρ : ℝ, 0 < ρ → ∃ (d : Data) (δ : ℝ), 0 < δ ∧ Geom d p e L δ ∧ d.Tight ρ p e L ∧
        (∀ i h j a b, d.Realized p e L T i h j a b →
          Routed e δ (a * L) ((max a b : ℕ) * L) (d.mid i) (d.midF i) (d.edge h) (d.edgeF h)
            (fun s => e.wallValue (p.wall s) ≠ 0)) ∧
        (∀ V, Good T V → ∃ i, (d.mid i).uses e true V.1) ∧
        ∀ V, Good T V → ∃ h, ∀ s, e.wallValue (p.wall s) ≠ 0 →
          (d.edge h s).uses e false (shieldArc V s) := by
  sorry

/-! ### The labels keep apart -/

section Apart
open IGBlueprint.Lib.N11_4Apart

/-- Everything of a used label hugs the curve which uses it. -/
theorem held {ρ L g : ℝ} {e : End} {X : ArcLabel} {F : BoxData} {K : Set Curve} {ts : Set Tube}
    {c : Curve} (ht : TightOne ρ L e X F K ts) (hu : Uses X e (moveHeight g c)) :
    (∀ x ∈ K, Hugs ρ (30 * L) g g c x.trace) ∧ Hugs ρ (30 * L) g g c X.B.area ∧
      ∀ T ∈ ts, ∀ k, k + 1 < T.n → Hugs ρ (30 * L) g g c (closure (T.patch k)) := by
  obtain ⟨h1, -, h3, h4⟩ := ht _ hu
  exact ⟨fun x hx => hugs_of_near (h1 x hx), hugs_of_near h3,
    fun T hT k hk => (hugs_of_near (h4 T hT k hk)).closure⟩

theorem closure_patchAt (e : End) (o : ℝ) (T : Tube) (k : ℕ) :
    closure (patchAt e o T k) = dilation (Real.exp (e.sign * o)) '' closure (T.patch k) :=
  dil_closure _ _

theorem trace_movedTo (e : End) (o : ℝ) (x : Curve) :
    (movedTo e o x).trace = dilation (Real.exp (e.sign * o)) '' x.trace :=
  Lib.N30_2Trace.trace_map x (dil_cont _)

/-- The last patch of a tube moved by `o` misses a box moved by `o'`. -/
theorem last_box {e : End} {L n o o' : ℝ} {T : Tube} {k : ℕ} {B : EndBox}
    (hT : T.patch k = e.near (n * L)) (hB : B.area ⊆ band 0 (L / 2)) (hL : 0 < L)
    (hn : 8 ≤ n) (ho : o' - o ≤ L) :
    Disjoint (closure (patchAt e o T k)) (boxAt e o' B) := by
  have e1 : boxAt e o' B = dilation (Real.exp (e.sign * o)) ''
      (dilation (Real.exp (e.sign * (o' - o))) '' B.area) := by
    rw [dil_exp_image, ← mul_add, add_sub_cancel]; rfl
  rw [closure_patchAt, e1, disjoint_image_iff (dil_inj _)]
  refine disjoint_closure_near hT.subset fun z hz => ?_
  obtain ⟨w, hw, h0, hl⟩ := box_levels hB z hz
  have : 8 * L ≤ n * L := mul_le_mul_of_nonneg_right hn hL.le
  exact ⟨w, hw, h0, by linarith⟩

/-- Two used labels whose curves are far are apart. -/
theorem apart_pair {ρ L h μ D o o' n n' : ℝ} {e : End} {c c' : Curve} {X Y : ArcLabel}
    (K : Setting ρ (30 * L) h (40 * L) μ c c') (hL : 0 < L)
    (r : |e.sign * (D + o) - h| + 30 * L + 1 ≤ 40 * L)
    (r' : |e.sign * (D + o') - h| + 30 * L + 1 ≤ 40 * L)
    (ho : o' - o ≤ L) (ho' : o - o' ≤ L)
    (hA : Hugs ρ (30 * L) (e.sign * (D + o)) (e.sign * (D + o)) c X.B.area)
    (hA' : Hugs ρ (30 * L) (e.sign * (D + o')) (e.sign * (D + o')) c' Y.B.area)
    (hT : ∀ k, k + 1 < X.broad.n →
      Hugs ρ (30 * L) (e.sign * (D + o)) (e.sign * (D + o)) c (closure (X.broad.patch k)))
    (hT' : ∀ k, k + 1 < Y.broad.n →
      Hugs ρ (30 * L) (e.sign * (D + o')) (e.sign * (D + o')) c' (closure (Y.broad.patch k)))
    (hb : X.B.area ⊆ band 0 (L / 2)) (hb' : Y.B.area ⊆ band 0 (L / 2))
    (hn : 8 ≤ n) (hn' : 8 ≤ n') (hz : X.broad.patch (X.broad.n - 1) = e.near (n * L))
    (hz' : Y.broad.patch (Y.broad.n - 1) = e.near (n' * L)) : Apart e o o' X Y := by
  have fr : ∀ v : ℝ, e.sign * D + e.sign * v = e.sign * (D + v) := fun v => (mul_add _ _ _).symm
  have box : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c (boxAt e o X.B) :=
    hA.frame _ _ (fr o)
  have box' : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o')) c' (boxAt e o' Y.B) :=
    hA'.frame _ _ (fr o')
  refine ⟨K.disjoint box box' r r', ?_, ?_⟩
  · rw [tubeAt, (finite_Iio _).closure_biUnion, disjoint_iUnion₂_left]
    intro k hk
    by_cases h1 : k + 1 < X.broad.n
    · have q : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c (closure (patchAt e o X.broad k)) := by
        rw [closure_patchAt]; exact (hT k h1).frame _ _ (fr o)
      exact K.disjoint q box' r r'
    · have : k = X.broad.n - 1 := by
        have : k < X.broad.n := hk
        omega
      subst this
      exact last_box hz hb' hL hn ho
  · rw [tubeAt, (finite_Iio _).closure_biUnion, disjoint_iUnion₂_right]
    intro k hk
    by_cases h1 : k + 1 < Y.broad.n
    · have q : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o')) c' (closure (patchAt e o' Y.broad k)) := by
        rw [closure_patchAt]; exact (hT' k h1).frame _ _ (fr o')
      exact K.disjoint box q r r'
    · have : k = Y.broad.n - 1 := by
        have : k < Y.broad.n := hk
        omega
      subst this
      exact (last_box hz' hb hL hn' ho').symm

theorem clear_pair {ρ L h μ D o o' m : ℝ} {e : End} {c c' : Curve} {S T : Tube}
    (K : Setting ρ (30 * L) h (40 * L) μ c c')
    (r : |e.sign * (D + o) - h| + 30 * L + 1 ≤ 40 * L)
    (r' : |e.sign * (D + o') - h| + 30 * L + 1 ≤ 40 * L)
    (hT : ∀ k, k + 1 < S.n →
      Hugs ρ (30 * L) (e.sign * (D + o)) (e.sign * (D + o)) c (closure (S.patch k)))
    (hT' : ∀ k, k + 1 < T.n →
      Hugs ρ (30 * L) (e.sign * (D + o')) (e.sign * (D + o')) c' (closure (T.patch k))) :
    Clear e o o' m S T := by
  intro k l hk hl
  have fr : ∀ v : ℝ, e.sign * D + e.sign * v = e.sign * (D + v) := fun v => (mul_add _ _ _).symm
  have q : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c (closure (patchAt e o S k)) := by
    rw [closure_patchAt]; exact (hT k hk).frame _ _ (fr o)
  have q' : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o')) c' (closure (patchAt e o' T l)) := by
    rw [closure_patchAt]; exact (hT' l hl).frame _ _ (fr o')
  exact (K.disjoint q q' r r').mono_left sdiff_subset

end Apart

open IGBlueprint.Lib.N11_4Apart in
theorem apart_of_tight (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gates i * L) →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (d : Data) (δ : ℝ), 0 < δ → Geom d p e L δ → d.Tight ρ p e L →
        let A := d.labels (d.Realized p e L T)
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
            OffTube e 0 (A.edge h s').broad 0 y ∧ Disjoint y.trace (boxAt e 0 (A.edge h s').B) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
  intro e T hT
  have hL : 0 < L := by linarith
  have hμ : 0 < T.margin := hT.1
  set ρ : ℝ := min T.margin 1 / 16 with hρ
  have hρ0 : 0 < ρ := div_pos (lt_min hμ one_pos) (by norm_num)
  have hρ1 : ρ ≤ 1 / 16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hρ2 : ρ ≤ T.margin / 16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  refine ⟨ρ, hρ0, ?_⟩
  intro d δ _ hg ht A
  have level : ∀ D o k : ℝ, 0 ≤ o → o ≤ L → 0 ≤ k → k ≤ L →
      |e.sign * (D + o) - e.sign * (D + k)| + 30 * L + 1 ≤ 40 * L := by
    intro D o k h1 h2 h3 h4
    have s1 : |e.sign| = 1 := by cases e <;> norm_num [End.sign]
    have : |e.sign * (D + o) - e.sign * (D + k)| ≤ L := by
      rw [← mul_sub, abs_mul, s1, one_mul, add_sub_add_left_eq_sub, abs_le]
      constructor <;> linarith
    linarith
  -- what a realized triple gives
  have config : ∀ i h j a b, A.fits i h j a b →
      ∃ (D : ℝ) (u v : Curve) (c : Side → Curve),
        0 ≤ (a : ℝ) * L ∧ (a : ℝ) * L ≤ ((max a b : ℕ) : ℝ) * L ∧
        0 ≤ (b : ℝ) * L ∧ (b : ℝ) * L ≤ ((max a b : ℕ) : ℝ) * L ∧
        ((max a b : ℕ) : ℝ) * L ≤ L ∧
        Uses (d.mid i) e (moveHeight (e.sign * (D + a * L)) u) ∧
        Uses (d.mid j) e (moveHeight (e.sign * (D + b * L)) v) ∧
        (∀ s, e.wallValue (p.wall s) ≠ 0 →
          Uses (d.edge h s) e (moveHeight (e.sign * (D + (max a b : ℕ) * L)) (c s))) ∧
        (∀ s, Setting ρ (30 * L) (e.sign * (D + a * L)) (40 * L) T.margin u (c s)) ∧
        (∀ s, Setting ρ (30 * L) (e.sign * (D + b * L)) (40 * L) T.margin v (c s)) ∧
        ∀ s s', s ≠ s' → Setting ρ (30 * L) (e.sign * (D + a * L)) (40 * L) T.margin (c s) (c s') := by
    intro i h j a b hf
    obtain ⟨ha, hb, -, D, u, w, v, hw', hu, hv, -, g1, g2, f1, f2, f3⟩ := hf
    have cast1 : ∀ n : ℕ, n ≤ 1 → 0 ≤ (n : ℝ) * L ∧ (n : ℝ) * L ≤ L := by
      intro n hn
      have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hL.le, mul_le_of_le_one_left hL.le this⟩
    have mono : ∀ n m : ℕ, n ≤ m → (n : ℝ) * L ≤ (m : ℝ) * L := fun n m h =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hL.le
    have hmax : max (D + (a : ℝ) * L) (D + (b : ℝ) * L) = D + ((max a b : ℕ) : ℝ) * L := by
      rw [max_add_add_left, Nat.cast_max, max_mul_of_nonneg _ _ hL.le]
    obtain ⟨⟨s1, s2, s3, s4, -⟩, -⟩ := hw'
    have hc : ∀ s, halfChord (walkArc w s false) ∧ (walkArc w s false).Simple := by
      intro s
      cases s
      · exact ⟨s1, s3⟩
      · exact ⟨s2, s4⟩
    have moved : ∀ (g : ℝ) (c : Curve), halfChord c → c.Simple →
        halfChord (moveHeight g c) ∧ (moveHeight g c).Simple :=
      fun g c h1 h2 => ⟨Lib.N6_5.halfChord_map_dilation h1 (Real.exp_pos _),
        Lib.N6_5.simple_map_dilation h2 (Real.exp_pos _)⟩
    have mid : ∀ (i : Fin d.m) (x : ℝ) (u : Curve), halfChord u → u.Simple →
        (d.mid i).fits e x true u → Uses (d.mid i) e (moveHeight (e.sign * x) u) := by
      intro i x u h1 h2 h3
      obtain ⟨m1, m2⟩ := moved (e.sign * x) u h1 h2
      exact ⟨m1, m2, h3.1, h3.2.1, hg.narrower i _ h3.2.2⟩
    have G1 := far_of_good hT hu.1.1 hv.1.1 s1 s2 g1
    have G2 := far_of_good hT hu.1.1 hv.1.1 s1 s2 g2
    have set : ∀ (h : ℝ) (c c' : Curve), halfChord c → halfChord c' →
        Far T.margin h (40 * L) c c' → Setting ρ (30 * L) h (40 * L) T.margin c c' :=
      fun h c c' h1 h2 h3 => ⟨hρ0.le, hρ1, hρ2, hμ, h3, h1.2.2, h2.2.2⟩
    refine ⟨D, u, v, fun s => walkArc w s false, (cast1 a ha).1, mono _ _ (le_max_left _ _),
      (cast1 b hb).1, mono _ _ (le_max_right _ _), (cast1 _ (max_le ha hb)).2,
      mid i _ u hu.1.1 hu.1.2.1 f1, mid j _ v hv.1.1 hv.1.2.1 f2, fun s hs => ?_,
      fun s => ?_, fun s => ?_, fun s s' hss => ?_⟩
    · have f := f3 s hs
      rw [hmax] at f
      obtain ⟨m1, m2⟩ := moved (e.sign * (D + (max a b : ℕ) * L)) _ (hc s).1 (hc s).2
      exact ⟨m1, m2, f⟩
    · refine set _ _ _ hu.1.1 (hc s).1 ?_
      cases s
      · exact G1.1
      · exact G1.2.1
    · refine set _ _ _ hv.1.1 (hc s).1 ?_
      cases s
      · exact G2.2.2.1
      · exact G2.2.2.2.1
    · refine set _ _ _ (hc s).1 (hc s').1 ?_
      cases s <;> cases s'
      · exact absurd rfl hss
      · exact G1.2.2.2.2
      · exact G1.2.2.2.2.symm
      · exact absurd rfl hss
  have midT : ∀ i, (d.mid i).broad ∈ ({(d.mid i).broad, (d.mid i).longer} : Set Tube) ∧
      (d.mid i).longer ∈ ({(d.mid i).broad, (d.mid i).longer} : Set Tube) :=
    fun i => ⟨Or.inl rfl, Or.inr rfl⟩
  refine ⟨?_, ?_, ρ / 2, by positivity, ?_, ?_⟩
  · -- the boxes and the tubes
    intro i h j a b hf s hs
    obtain ⟨D, u, v, c, a0, at', b0, bt, t1, Ui, Uj, Uc, Suc, Svc, Scc⟩ := config i h j a b hf
    have aL := at'.trans t1
    have bL := bt.trans t1
    have t0 := a0.trans at'
    obtain ⟨-, Ai, Ti⟩ := held (ht.mid i) Ui
    obtain ⟨-, Aj, Tj⟩ := held (ht.mid j) Uj
    have E := fun s hs => held (ht.edge h s hs) (Uc s hs)
    obtain ⟨-, Ae, Te⟩ := E s hs
    have be := (hg.edgeBasic h s hs).2.1
    refine ⟨?_, ?_, fun s' hs' hw'' => ?_⟩
    · exact apart_pair (Suc s) hL (level D _ _ a0 aL a0 aL) (level D _ _ t0 t1 a0 aL)
        (by linarith) (by linarith) Ai Ae (Ti _ (midT i).1) (Te _ rfl)
        (hg.midBasic i).2.1 be (le_refl 8) (by norm_num : (8 : ℝ) ≤ 12) (hg.midEnd i).1
        (hg.edgeEnd h s hs)
    · exact apart_pair (Svc s) hL (level D _ _ b0 bL b0 bL) (level D _ _ t0 t1 b0 bL)
        (by linarith) (by linarith) Aj Ae (Tj _ (midT j).1) (Te _ rfl)
        (hg.midBasic j).2.1 be (le_refl 8) (by norm_num : (8 : ℝ) ≤ 12) (hg.midEnd j).1
        (hg.edgeEnd h s hs)
    · obtain ⟨-, Ae', Te'⟩ := E s' hw''
      exact apart_pair (Scc s s' (Ne.symm hs')) hL (level D _ _ t0 t1 a0 aL)
        (level D _ _ t0 t1 a0 aL) (by linarith) (by linarith) Ae Ae' (Te _ rfl) (Te' _ rfl)
        be (hg.edgeBasic h s' hw'').2.1 (by norm_num : (8 : ℝ) ≤ 12) (by norm_num : (8 : ℝ) ≤ 12)
        (hg.edgeEnd h s hs) (hg.edgeEnd h s' hw'')
  · -- the clear patches
    intro i h j a b hf s hs
    obtain ⟨D, u, v, c, a0, at', -, -, t1, Ui, -, Uc, Suc, -, Scc⟩ := config i h j a b hf
    have aL := at'.trans t1
    have t0 := a0.trans at'
    obtain ⟨-, -, Ti⟩ := held (ht.mid i) Ui
    have E := fun s hs => held (ht.edge h s hs) (Uc s hs)
    obtain ⟨-, -, Te⟩ := E s hs
    refine ⟨?_, ?_, fun s' hs' hw'' => ?_⟩
    · exact clear_pair (Suc s) (level D _ _ a0 aL a0 aL) (level D _ _ t0 t1 a0 aL)
        (Ti _ (midT i).1) (Te _ rfl)
    · exact clear_pair (Suc s) (level D _ _ a0 aL a0 aL) (level D _ _ t0 t1 a0 aL)
        (Ti _ (midT i).2) (Te _ rfl)
    · obtain ⟨-, -, Te'⟩ := E s' hw''
      exact clear_pair (Scc s s' (Ne.symm hs')) (level D _ _ t0 t1 a0 aL)
        (level D _ _ t0 t1 a0 aL) (Te _ rfl) (Te' _ rfl)
  · -- a middle and a shield
    intro i h j a b hf s hs x hx y hy m
    obtain ⟨D, u, v, c, a0, at', -, -, t1, Ui, -, Uc, Suc, -, -⟩ := config i h j a b hf
    have aL := at'.trans t1
    have t0 := a0.trans at'
    obtain ⟨Ki, Ai, Ti⟩ := held (ht.mid i) Ui
    obtain ⟨Ke, Ae, Te⟩ := held (ht.edge h s hs) (Uc s hs)
    set t : ℝ := ((max a b : ℕ) : ℝ) * L with htm
    have K := Suc s
    have r := level D _ _ a0 aL a0 aL
    have r' := level D _ _ t0 t1 a0 aL
    have fr : e.sign * (D + t) + e.sign * m = e.sign * (D + a * L) := by
      show e.sign * (D + t) + e.sign * ((a : ℝ) * L - t) = _
      ring
    have f0 : e.sign * (D + t) + e.sign * 0 = e.sign * (D + t) := by ring
    have X : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + a * L)) u (movedTo e m x).trace := by
      rw [trace_movedTo]; exact (Ki x hx).frame _ _ fr
    have Y := Ke y hy
    have B0 : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + t)) (c s)
        (boxAt e 0 (d.edge h s).B) := Ae.frame _ _ f0
    have Bm : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + a * L)) u
        (boxAt e m (d.mid i).B) := Ai.frame _ _ fr
    have mT : ∀ T ∈ ({(d.mid i).broad, (d.mid i).longer} : Set Tube),
        OffTube e m T 0 y := by
      intro T hT' k _ hk
      have q : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + a * L)) u
          (closure (patchAt e m T k)) := by
        rw [closure_patchAt]; exact (Ti T hT' k hk).frame _ _ fr
      exact K.disjoint q Y r r'
    refine ⟨K.separation X Y r r', fun k _ hk => ?_, mT _ (midT i).1, mT _ (midT i).2,
      K.disjoint X B0 r r', (K.disjoint Bm Y r r').symm⟩
    have q : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + t)) (c s)
        (closure (patchAt e 0 (d.edge h s).broad k)) := by
      rw [closure_patchAt]; exact (Te _ rfl k hk).frame _ _ f0
    exact (K.disjoint X q r r').symm
  · -- the two shields
    intro i h j a b hf s s' hss hs hs' y hy y' hy'
    obtain ⟨D, u, v, c, a0, at', -, -, t1, -, -, Uc, -, -, Scc⟩ := config i h j a b hf
    have aL := at'.trans t1
    have t0 := a0.trans at'
    obtain ⟨Ke, -, -⟩ := held (ht.edge h s hs) (Uc s hs)
    obtain ⟨Ke', Ae', Te'⟩ := held (ht.edge h s' hs') (Uc s' hs')
    set t : ℝ := ((max a b : ℕ) : ℝ) * L with htm
    have K := Scc s s' hss
    have r := level D _ _ t0 t1 a0 aL
    have f0 : e.sign * (D + t) + e.sign * 0 = e.sign * (D + t) := by ring
    have B0 : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + t)) (c s')
        (boxAt e 0 (d.edge h s').B) := Ae'.frame _ _ f0
    refine ⟨K.separation (Ke y hy) (Ke' y' hy') r r, fun k _ hk => ?_, K.disjoint (Ke y hy) B0 r r⟩
    have q : Hugs ρ (30 * L) (e.sign * (D + t)) (e.sign * (D + t)) (c s')
        (closure (patchAt e 0 (d.edge h s').broad k)) := by
      rw [closure_patchAt]; exact (Te' _ rfl k hk).frame _ _ f0
    exact (K.disjoint (Ke y hy) q r r).symm

/-! ### The assembly -/

theorem Data.Tight.mono {d : Data} {ρ ρ' : ℝ} {p : Profile} {e : End} {L : ℝ}
    (h : d.Tight ρ p e L) (hρ : ρ ≤ ρ') : d.Tight ρ' p e L := by
  have near : ∀ {S c}, NearTo ρ (30 * L) S c → NearTo ρ' (30 * L) S c := by
    intro S c hS z hz
    obtain ⟨h1, h2, h3, z', hz', h4, h5, h6⟩ := hS z hz
    exact ⟨h1, h2, h3, z', hz', h4, h5, h6.trans_le (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))⟩
  have one : ∀ {A F K ts}, TightOne ρ L e A F K ts → TightOne ρ' L e A F K ts := by
    intro A F K ts ht c hc
    obtain ⟨h1, h2, h3, h4⟩ := ht c hc
    exact ⟨fun x hx => near (h1 x hx), fun x hx => near (h2 x hx), near h3,
      fun T hT k hk => near (h4 T hT k hk)⟩
  exact ⟨fun i => one (h.mid i), fun j s hs => one (h.edge j s hs)⟩

theorem height_zero (c : Curve) : moveHeight 0 c = c := by
  have e : dilation (Real.exp (-0)) = id := funext fun q => by
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((Real.exp (-0) : ℝ) : ℂ) * z) = pt z; simp
  unfold moveHeight
  rw [e]
  exact IGBlueprint.Lib.N42_1Fin.ofFun_run c

theorem view_zoom (h b : ℝ) (V : Visible) :
    (Visible.map (moveHeight h) V).localView 0 b = V.localView h b := by
  simp only [Visible.localView, Visible.map, height_zero]

theorem uninterrupted_mono {w : Walks} {p : Profile} {e : End} {R R' : ℝ} (h : R ≤ R')
    (hw : w.uninterrupted p e R) : w.uninterrupted p e R' := by
  have sub : e.near R' ⊆ e.near R := by
    intro z hz
    rcases hz with h0 | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h1.trans_le (neg_le_neg h)⟩
  have same : ∀ {c d}, SameEndVisits (e.near R) c d → SameEndVisits (e.near R') c d := by
    rintro c d ⟨x, h1, h2, h3, h4⟩
    exact ⟨x, h1, h2, h3.mono_right sub, h4.mono_right sub⟩
  intro s a b u Z
  obtain ⟨h1, h2, h3, h4⟩ := hw s
  refine ⟨fun hu => same (h1 hu), fun hu => ?_, fun hu => same (h3 hu), fun hu => ?_⟩
  · obtain ⟨h5, x, h6, h7, h8⟩ := h2 hu
    exact ⟨fun z hz => h5 ⟨hz.1, sub hz.2⟩, x, h6, h7, h8.mono_right sub⟩
  · obtain ⟨x, h6, h7, h8⟩ := h4 hu
    exact ⟨x, h6, h7, h8.mono_right sub⟩

theorem swap_good {T : BandTests} (hT : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) {e : End} {x : ℝ}
    {u v : Curve} {s : Shields} (h : Labels.good T e x (u, s, v)) : Labels.good T e x (v, s, u) :=
  (hT _).1 h

theorem realized_swap {d : Data} {p : Profile} {e : End} {L : ℝ} {T : BandTests}
    (hT : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) {i h j a b} (hr : d.Realized p e L T i h j a b) :
    d.Realized p e L T j h i b a := by
  obtain ⟨ha, hb, hab, D, u, w, v, hw, hu, hv, hun, g1, g2, f1, f2, f3⟩ := hr
  refine ⟨hb, ha, min_comm a b ▸ hab, D, v, w, u, hw, hv, hu, hun, swap_good hT g2, swap_good hT g1,
    f2, f1, fun s hs => ?_⟩
  rw [max_comm]
  exact f3 s hs

set_option maxHeartbeats 800000 in
theorem scheme : SchemeStmt := by
  intro k _ p hp hw
  refine ⟨16, gates, gates_cover, ?_⟩
  filter_upwards [geom_labels p hp hw, apart_of_tight p hp hw,
    eventually_gt_atTop (0 : ℝ)] with L hgeom hap hL
  intro T hT
  have one : ∀ e, ∃ A : Labels, A.valid p e L ∧ Modelled A p e L ∧
      (∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
        ∃ c, Uses (A.edge h s) e c) ∧ A.covers p e L (T e) := by
    intro e
    have hTe := hT e
    have hswap := hTe.2.2.2.2.2.2.2.1
    obtain ⟨ρ1, hρ1, h1⟩ := hap e (T e) hTe
    obtain ⟨d, δ, hδ, hg, ht, hrouted, catchMid, catchEdge⟩ := hgeom e (T e) hTe _ hρ1
    obtain ⟨hsep, hclear, σ, hσ, hmixed, hshields⟩ := h1 d δ hδ hg ht
    set F := d.Realized p e L (T e) with hF
    have meas : ∀ i, MeasurableSet (d.midK i) := fun i => (hg.midCompact i).1.1
    have emeas : ∀ j s, e.wallValue (p.wall s) ≠ 0 → MeasurableSet (d.edgeK j s) :=
      fun j s hs => (hg.edgeCompact j s hs).1.1
    have midValid : ∀ i, (d.mid i).valid e L 8 true := by
      intro i
      obtain ⟨hB, ha, hbr, hlo⟩ := hg.midBasic i
      have n1 := hg.midNear i (d.mid i).broad (Or.inl rfl)
      have n2 := hg.midNear i (d.mid i).longer (Or.inr rfl)
      refine ⟨hB, ha, hg.midCheck i ▸ check_measurable e hL (meas i), hbr,
        check_local hL (meas i) (hg.midCheck i) hB ha false hbr n1,
        check_margins hL (by norm_num) (hg.midCheck i) hB ha false (hg.midThrough i).1 n1,
        fun _ => ⟨hlo, check_local hL (meas i) (hg.midCheck i) hB ha true hlo n2,
          check_margins hL (by norm_num) (hg.midCheck i) hB ha true (hg.midThrough i).2 n2, ?_⟩⟩
      intro c hc
      exact ⟨hc.1, hc.2.1, hg.narrower i _ hc.2.2⟩
    have edgeValid : ∀ j s, e.wallValue (p.wall s) ≠ 0 → (d.edge j s).valid e L 12 false := by
      intro j s hs
      obtain ⟨hB, ha, hbr⟩ := hg.edgeBasic j s hs
      exact ⟨hB, ha, hg.edgeCheck j s hs ▸ check_measurable e hL (emeas j s hs), hbr,
        check_local hL (emeas j s hs) (hg.edgeCheck j s hs) hB ha false hbr (hg.edgeNear j s hs),
        check_margins hL (by norm_num) (hg.edgeCheck j s hs) hB ha false (hg.edgeThrough j s hs)
          (hg.edgeNear j s hs), fun h => absurd h Bool.false_ne_true⟩
    refine ⟨d.labels F, ⟨midValid, edgeValid, fun i j h a b =>
      ⟨realized_swap hswap, realized_swap hswap⟩⟩, ?_,
      fun i h j a b hf => realized_uses hf, ?_⟩
    · refine ⟨d.N, d.H, δ, σ, d.midF, d.edgeF, d.midK, d.edgeK,
        ⟨hδ, hg.midBox, hg.edgeBox, hg.midInner, hg.edgeInner, hsep, hg.midThrough, hg.narrower,
          hg.edgeThrough, hclear, fun i h j a b hf => hrouted i h j a b hf⟩,
        ⟨hσ, fun i c hc => ?_, fun j s hs c hc => ?_, hg.midCompact, hg.edgeCompact, hmixed,
          hshields⟩⟩
      · exact check_startIn hL (hg.midCheck i) (hg.midBasic i).1 c hc
      · exact check_startIn hL (hg.edgeCheck j s hs) (hg.edgeBasic j s hs).1 c hc
    · intro D a b ha hb hab x y u w v hw' hu hv hun gx gy
      have zoom : ∀ (t : ℝ) (u v : Curve), central u (shields w) → central v (shields w) →
          Labels.good (T e) e t (u, shields w, v) →
          Good (T e) (Visible.map (moveHeight (e.sign * t)) (u, shields w, v)) := by
        intro t u v hu hv hgood
        refine ⟨fun c hc => ?_, by rw [view_zoom]; exact hgood⟩
        have move : ∀ c : Curve, halfChord c → c.Simple →
            halfChord (moveHeight (e.sign * t) c) ∧ (moveHeight (e.sign * t) c).Simple :=
          fun c h1 h2 => ⟨Lib.N6_5.halfChord_map_dilation h1 (Real.exp_pos _),
            Lib.N6_5.simple_map_dilation h2 (Real.exp_pos _)⟩
        obtain ⟨⟨s1, s2, s3, s4, -⟩, -⟩ := hw'
        rcases hc with rfl | rfl | rfl | rfl
        · exact move _ hu.1.1 hu.1.2.1
        · exact move _ s1 s3
        · exact move _ s2 s4
        · exact move _ hv.1.1 hv.1.2.1
      have zx := zoom x u v hu hv gx
      have zy := zoom y v u hv hu (swap_good hswap gy)
      have m1 := catchMid _ zx
      have m2 := catchMid _ zy
      refine ⟨m1, m2, fun i j fi fj => ?_⟩
      have gmax : Labels.good (T e) e (max x y) (u, shields w, v) := by
        rcases max_choice x y with h | h <;> rw [h] <;> assumption
      obtain ⟨h, hh⟩ := catchEdge _ (zoom (max x y) u v hu hv gmax)
      have walk : ∀ s, e.wallValue (p.wall s) ≠ 0 →
          (d.edge h s).fits e (max x y) false (walkArc w s false) := by
        intro s hs
        have := hh s hs
        cases s <;> exact this
      refine ⟨h, ⟨ha, hb, hab, D, u, w, v, hw', hu, hv, hun, gx, gy, fi, fj, walk⟩,
        uninterrupted_mono ?_ hun, walk⟩
      have h0 : (0 : ℝ) ≤ a * L := mul_nonneg (Nat.cast_nonneg _) hL.le
      have : D ≤ max (D + a * L) (D + b * L) := (by linarith : D ≤ D + a * L).trans (le_max_left _ _)
      linarith
  choose A hA using one
  exact ⟨A, ⟨fun e => (hA e).1, fun e => (hA e).2.1⟩, fun e => (hA e).2.2.1,
    fun e => (hA e).2.2.2⟩

end IGBlueprint.Root11_4Scheme

end

#print axioms IGBlueprint.Root11_4Scheme.apart_of_tight
#print axioms IGBlueprint.Root11_4Scheme.scheme
