import IGBlueprint.Lib.N11_4GeoApart
import IGBlueprint.Lib.S2_N11_4Check
import IGBlueprint.Lib.S2_N11_4Repaired
import IGBlueprint.S11FactorData

/-!
# Node 11.4: the existence of the labels, statement with the held tubes

The definitions are those of the drafts of the other group (`N11_4SchemeRoot`), over the modules `S2_`,
with their names.  New: the gates `±9, ±13, ±14`, and `Held`, which gives the clause `Guarded` of
`N11_4AdmFix` (proved in `N11_4GeoGuard`).

* `Geom`: the clauses of one label; `Data.Tight`: everything of a label is near every chord which uses it;
* `Data.Held`: the broad tubes are held for `n + 7/4` levels, their discs stay below the free ends of the
  neighbours, and the tubes which bound a neighbour climb at the gates `8, 9` and `13, 14`;
* `GeomLabels`: the statement of the draft (`geom_labels`) with `Held`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

/-! ### The gates -/

def gates : Fin 24 → ℝ :=
  ![0,4,7,8,9,11,12,13,14,15,16,20,0,-4,-7,-8,-9,-11,-12,-13,-14,-15,-16,-20]

theorem gates_neg (i : Fin 24) : ∃ j, gates j = -gates i := by
  refine ⟨![0,13,14,15,16,17,18,19,20,21,22,23,12,1,2,3,4,5,6,7,8,9,10,11] i, ?_⟩
  fin_cases i <;> simp [gates]

theorem gates_cover : coversGates gates := by
  refine ⟨fun i => ?_, fun s h hh => ?_⟩
  · fin_cases i <;> norm_num [gates]
  · have key : ∃ i, gates i = h := by
      simp only [mem_insert_iff, mem_singleton_iff] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩]
    obtain ⟨i, hi⟩ := key
    cases s
    · obtain ⟨j, hj⟩ := gates_neg i
      exact ⟨j, by simp [hj, hi, Side.sign]⟩
    · exact ⟨i, by simp [hi, Side.sign]⟩

theorem gates_sym (e : End) (L : ℝ) : ∀ i, ∃ j, gates j * L = -e.sign * (gates i * L) := by
  intro i
  cases e
  · exact ⟨i, by simp [End.sign]⟩
  · obtain ⟨j, hj⟩ := gates_neg i
    exact ⟨j, by simp [End.sign, hj]⟩

theorem gates_val {h : ℝ} (hh : h ∈ ({0, 4, 7, 8, 11, 12, 15, 16} : Set ℝ)) (s : Side) :
    ∃ i, gates i = s.sign * h :=
  gates_cover.2 s h hh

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

/-- Everything of the label stays near every curve which uses it (in the label's frame). -/
def TightOne (ρ L : ℝ) (e : End) (A : ArcLabel) (F : BoxData) (K : Set Curve) (ts : Set Tube) : Prop :=
  ∀ c, Uses A e c → (∀ x ∈ K, NearTo ρ (30 * L) x.trace c) ∧ (∀ x ∈ F.K, NearTo ρ (30 * L) x.trace c) ∧
    NearTo ρ (30 * L) A.B.area c ∧ ∀ T ∈ ts, ∀ k, k + 1 < T.n → NearTo ρ (30 * L) (T.patch k) c

/-- The longer tube stays near every curve which passes its own test. -/
def TightLong (ρ L : ℝ) (e : End) (A : ArcLabel) : Prop :=
  ∀ c, Uses A e c → A.uses e true c → ∀ k, k + 1 < A.longer.n → NearTo ρ (30 * L) (A.longer.patch k) c

structure Data.Tight (d : Data) (ρ : ℝ) (p : Profile) (e : End) (L : ℝ) : Prop where
  mid : ∀ i, TightOne ρ L e (d.mid i) (d.midF i) (d.midK i) {(d.mid i).broad}
  long : ∀ i, TightLong ρ L e (d.mid i)
  edge : ∀ j s, e.wallValue (p.wall s) ≠ 0 →
    TightOne ρ L e (d.edge j s) (d.edgeF j s) (d.edgeK j s) {(d.edge j s).broad}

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
  exact ⟨fun i => one (h.mid i), fun i c hc h2 k hk => near (h.long i c hc h2 k hk),
    fun j s hs => one (h.edge j s hs)⟩

/-- An edge label of a realized triple is used by a chord: the walk itself, zoomed. -/
theorem realized_uses {d : Data} {p : Profile} {e : End} {L : ℝ} {T : BandTests} {i h j a b}
    (hr : d.Realized p e L T i h j a b) :
    ∀ s, e.wallValue (p.wall s) ≠ 0 → ∃ c, Uses (d.edge h s) e c := by
  obtain ⟨-, -, -, D, u, w, v, hw, -, -, -, -, -, -, -, f3⟩ := hr
  intro s hs
  obtain ⟨hsimple, hhalf⟩ := hw.2 s false
  exact ⟨_, Lib.N6_5.halfChord_map_dilation hhalf (Real.exp_pos _),
    Lib.N6_5.simple_map_dilation hsimple (Real.exp_pos _), f3 s hs⟩

/-! ### The held tubes -/

/-- A curve in `T` which has been beyond `(g + 1/4) L` stays beyond `(g - 1/4) L`: read on the patches. -/
def Climbs (e : End) (L : ℝ) (T : Tube) (g : ℝ) : Prop :=
  ∀ k l, k ≤ l → l < T.n → ¬ Disjoint (T.patch k) (e.near ((g + 1 / 4) * L)) →
    T.patch l ⊆ e.near ((g - 1 / 4) * L)

/-- The last patch but one of `T` is beyond `(n + 7/4) L`; all patches but the last are below `m L`. -/
structure HeldTo (e : End) (L : ℝ) (T : Tube) (n m : ℝ) : Prop where
  two : 2 ≤ T.n
  reach : T.patch (T.n - 2) ⊆ e.near ((n + 7 / 4) * L)
  below : ∀ k, k + 1 < T.n → Disjoint (closure (T.patch k)) (e.near (m * L))

/-- What the clause `Guarded` needs of the tubes. -/
structure Data.Held (d : Data) (p : Profile) (e : End) (L : ℝ) : Prop where
  lane : ∀ i, (d.mid i).broad.n ≤ (d.mid i).longer.n ∧
    ∀ k, k + 1 < (d.mid i).broad.n → (d.mid i).longer.patch k ⊆ (d.mid i).broad.patch k
  mid : ∀ i, HeldTo e L (d.mid i).broad 8 12
  long : ∀ i, Climbs e L (d.mid i).longer 13 ∧ Climbs e L (d.mid i).longer 14
  edge : ∀ j s, e.wallValue (p.wall s) ≠ 0 → HeldTo e L (d.edge j s).broad 12 15 ∧
    Climbs e L (d.edge j s).broad 8 ∧ Climbs e L (d.edge j s).broad 9

/-! ### The statement -/

/-- The labels of one end, for one compact band test. -/
def GeomLabels : Prop :=
  ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ (e : End) (T : BandTests), T.valid p e 40 L (fun i => gates i * L) →
      ∀ ρ : ℝ, 0 < ρ → ∃ (d : Data) (δ : ℝ), 0 < δ ∧ Geom d p e L δ ∧ d.Tight ρ p e L ∧ d.Held p e L ∧
        (∀ i h j a b, d.Realized p e L T i h j a b →
          Routed e δ (a * L) ((max a b : ℕ) * L) (d.mid i) (d.midF i) (d.edge h) (d.edgeF h)
            (fun s => e.wallValue (p.wall s) ≠ 0)) ∧
        (∀ V, Good T V → ∃ i, (d.mid i).uses e true V.1) ∧
        ∀ V, Good T V → ∃ h, ∀ s, e.wallValue (p.wall s) ≠ 0 →
          (d.edge h s).uses e false (shieldArc V s)

end IGBlueprint.Lib.N11_4Geo
