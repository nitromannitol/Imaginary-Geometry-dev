import IGBlueprint.Lib.S2_N11_4LabelBox
import IGBlueprint.Lib.N10_8FinSym
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 11.4: what the schemes of the factor statements satisfy (IG.tex 5612-5707, "Labels")

`Models A p e L N H δ mid edge`: the labels of `A` at the end `e`, with a `BoxData` for each, satisfy
S1 to S3 and, beyond `Labels.valid`:

* `Through`: EVERY curve following the tube, not only a chord using the label, goes through `nL` and
  then stays beyond `(n-1)L`, and the tube stays on the exterior side of the banks at `-4L`;
* the longer middle tube implies the broad one;
* `Clear`: below the level where the first of them opens out, the closed patches of a middle tube and
  of a shield tube, and of the two shield tubes, are apart;
* `Routed`: whatever crossings are recorded, the middle and the two shields of a declared triple have
  buffered simple routes to the end, apart from one another and from the other crossings;
* `Central`: the central arcs of the chords which use a label, out to `20L` towards the center, lie in
  a compact family of simple arcs off the tube of the label; the families of a declared triple are
  apart from one another and from one another's tubes. These are the inputs of the paper's paragraph
  on the common Lebesgue number. The uniform rectangles of 11.1 and 11.3 are NOT clauses here: they have to be
  built from these clauses, inside the factor statements, and that is not proved.

Offsets are measured towards the exterior: a middle at `aL`, the shields at `max a b · L`.
Not here, because the frozen definitions have it: boxes within `L/2` (`ArcLabel.valid`), the chords
that use a label (`ArcLabel.margins`), the single-stage description from `d - 40L` (`Labels.shieldOK`).
Nothing depends on `k`.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

/-- Through `nL`, no return below `(n-1)L`, never back past the banks at `-4L`. -/
structure Through (T : Tube) (e : End) (L n : ℝ) : Prop where
  ends : T.ends e (n * L) ((n - 1) * L)
  banks : ∀ i, i < T.n → T.patch i ∩ closure half ⊆ e.near (-(4 * L))

/-- A patch of a tube, moved by the offset `t` towards the end `e`. -/
def patchAt (e : End) (t : ℝ) (T : Tube) (k : ℕ) : Set Sph :=
  dilation (Real.exp (e.sign * t)) '' T.patch k

/-- A curve, moved likewise. -/
def movedTo (e : End) (t : ℝ) (c : Curve) : Curve := c.map (dilation (Real.exp (e.sign * t)))

/-- All patches but the last: those of `S`, away from the levels beyond `m`, miss those of `T`. -/
def Clear (e : End) (s t m : ℝ) (S T : Tube) : Prop :=
  ∀ k l, k + 1 < S.n → l + 1 < T.n →
    Disjoint (closure (patchAt e s S k) \ e.near m) (closure (patchAt e t T l))

/-- A reference completion of the crossing `x` in the tube `T`, in the coordinates of the label:
from the point of `x` on `v` to the end, leaving on the exterior side of the box, off the walls,
with the `δ`-ball of its `i`-th part in the `i`-th patch. -/
structure Route (T : Tube) (e : End) (B : EndBox) (δ : ℝ) (x r : Curve) : Prop where
  start : r.start = x.start
  finish : r.finish = e.turn (pt 0)
  simple : r.Simple
  inside : r.openTrace ⊆ half
  off : r.trace ∩ x.trace ⊆ {x.start}
  out : B.exterior r.rev
  room : ∃ a, T.division a ∧ ∀ i, i < T.n → ∀ z ∈ (r.part (a i) (a (i + 1))).trace,
    sBall z δ ∩ closure half ⊆ T.patch i

/-- Two curves to the end `e` that meet nowhere else. -/
def meetAtEnd (e : End) (c d : Curve) : Prop := c.trace ∩ d.trace ⊆ {e.turn (pt 0)}

/-- Routes for the middle `X` at offset `s` and the active shields `Y` at offset `t`. -/
def Routed (e : End) (δ s t : ℝ) (X : ArcLabel) (FX : BoxData) (Y : Side → ArcLabel)
    (FY : Side → BoxData) (active : Side → Prop) : Prop :=
  ∀ x ∈ FX.K, ∀ y : Side → Curve, (∀ i, active i → y i ∈ (FY i).K) →
    ∃ (r : Curve) (q : Side → Curve),
      Route X.longer e X.B δ x r ∧
      (∀ i, active i → Route (Y i).broad e (Y i).B δ (y i) (q i)) ∧
      (∀ i, active i →
        meetAtEnd e (movedTo e s r) (movedTo e t (q i)) ∧
        Disjoint (movedTo e s r).trace (movedTo e t (y i)).trace ∧
        Disjoint (movedTo e t (q i)).trace (movedTo e s x).trace) ∧
      ∀ i j, i ≠ j → active i → active j →
        meetAtEnd e (movedTo e t (q i)) (movedTo e t (q j)) ∧
        Disjoint (movedTo e t (q i)).trace (movedTo e t (y j)).trace

/-- The central part of a chord which uses `A`: from its hit of `v` to the other end. -/
def centralPart (A : ArcLabel) (e : End) (c : Curve) : Curve := A.B.fromV (e.outward c)

/-- An initial part of `c` lies in `K`: one which ends beyond the levels within `n` of the center,
towards the other end, and after which `c` does not come back within `m`.  (Cutting after the last
visit of the levels within `n` would be too much to ask: before it `c` may zigzag at will far away,
where the tests of a label do not look.) -/
def startIn (K : Set Curve) (e : End) (n m : ℝ) (c : Curve) : Prop :=
  ∃ t ∈ unitInterval, c.part 0 t ∈ K ∧ c.run t ∉ e.near (-n) ∧
    ∀ u ∈ Icc t 1, c.run u ∉ e.near (-m)

/-- The curve `c` misses the closed patches of `T` moved by `s`, except the first `k₀` and the last. -/
def OffTube (e : End) (s : ℝ) (T : Tube) (k₀ : ℕ) (c : Curve) : Prop :=
  ∀ k, k₀ ≤ k → k + 1 < T.n → Disjoint (closure (patchAt e s T k)) c.trace

/-- The chord `c` can use the label `A`. -/
def Uses (A : ArcLabel) (e : End) (c : Curve) : Prop :=
  halfChord c ∧ c.Simple ∧ A.uses e false c

/-- A central arc stays in its window, in levels measured towards the end `e`: it does not reach
`5L`, and after it has been beyond `8L` on the far side it does not come back within `6L`.  This is
the return condition of the band tests at the levels `±4L` and `±7L`, with room. -/
def Staged (e : End) (L : ℝ) (c : Curve) : Prop :=
  Disjoint c.trace (closure (e.near (5 * L))) ∧
    ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, u ≤ v →
      c.run u ∉ e.near (-(8 * L)) → c.run v ∉ e.near (-(6 * L))

/-- A central arc leaves its own box straight on: it runs to the line `re = 4` inside
`|im| < 1`, and once it has reached the line `re = 9/4` past `w` it does not come back to the part
`re ≤ 2`, `|im| ≤ 2` of the box, where the crossings and the exterior arcs are. -/
def Straight (B : EndBox) (c : Curve) : Prop :=
  (∃ u ∈ unitInterval, c.run u ∈ B.line 4 ∧
    ∀ v ∈ Icc 0 u, c.run v ∈ B.F '' {z ∈ EndBox.frame | |z.im| < 1}) ∧
  ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, u ≤ v → c.run u ∈ B.line (9 / 4) →
    c.run v ∉ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}

/-- The part of the box round the ends of the front crossings. -/
def tipPatch (η : ℝ) : Set ℂ := {z : ℂ | z.re ∈ Ioo (1 : ℝ) (9 / 2) ∧ |z.im| < 1 - η}

/-- The data of a box which are free to choose, chosen inside the box: the fixed domain is the
image of a rectangle with the launch point `r` on its far side and the goal just beyond `v`; the
corridor tube is one patch, the whole part of the box round the ends of the crossings, so that every
front crossing leaves room at its tip; the outer tube begins in the box. -/
structure Inner (F : BoxData) : Prop where
  fixed : ∃ r ∈ Ioo (5 / 2 : ℝ) 4,
    F.fixed.launch = F.box.F ⟨r, 0⟩ ∧ F.fixed.goal = F.box.F ⟨-1, 0⟩ ∧
    F.fixed.region = F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r ∧ |z.im| < 2}
  corridor : ∃ η ∈ Ioo (0 : ℝ) 1, F.small.n = 1 ∧ F.small.patch 0 = F.box.F '' tipPatch η ∧
    ∀ c ∈ F.K, c.finish ∈ F.small.patch 0
  start : closure (F.outer.patch 0) ⊆ F.box.F '' {z ∈ EndBox.frame | |z.im| ≤ 2}

/-- The clause asks nothing new of the other data: a box whose crossings end in the open tip patch
has it with that patch as its corridor tube. -/
theorem inner_tip {F : BoxData} {N : ℕ} {H η : ℝ} (hv : N11_4R.boxValid F N H) (hη : η ∈ Ioo (0 : ℝ) 1)
    (ho : IsOpen (F.box.F '' tipPatch η)) (hK : ∀ c ∈ F.K, c.finish ∈ F.box.F '' tipPatch η)
    (hfix : ∃ r ∈ Ioo (5 / 2 : ℝ) 4,
      F.fixed.launch = F.box.F ⟨r, 0⟩ ∧ F.fixed.goal = F.box.F ⟨-1, 0⟩ ∧
      F.fixed.region = F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r ∧ |z.im| < 2})
    (hstart : closure (F.outer.patch 0) ⊆ F.box.F '' {z ∈ EndBox.frame | |z.im| ≤ 2}) :
    let G : BoxData := { F with small := ⟨1, fun _ => F.box.F '' tipPatch η⟩ }
    N11_4R.boxValid G N H ∧ Inner G := by
  intro G
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9, h10, h11, h12, h13, -⟩ := hv
  have hsub : tipPatch η ⊆ EndBox.frame := by
    intro z hz
    refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_⟩
    linarith [hz.2, hη.1]
  have hsv : G.small.valid := ⟨Nat.zero_lt_one, fun _ _ => ho⟩
  have hsn : G.small.n ≤ N := by
    show 1 ≤ N
    exact le_trans h3.1 h4
  have hfol : ∀ c, G.small.follows c → Disjoint c.trace F.box.v := by
    intro c hc
    obtain ⟨a, ⟨ha0, ha1, -⟩, h⟩ := hc
    have h0 := h 0 Nat.zero_lt_one
    change a 1 = 1 at ha1
    rw [zero_add, ha0, ha1, StrongMarkov.part_zero_one'] at h0
    refine Disjoint.mono_left h0 ?_
    rw [Set.disjoint_left]
    rintro x ⟨z, hz, rfl⟩ ⟨w, ⟨hwf, hw0⟩, hwz⟩
    have e := h1.2.1 hwf (hsub hz) hwz
    rw [e] at hw0
    have := hz.1.1
    linarith
  exact ⟨⟨h1, h2, h3, h4, hsv, hsn, h7, h8, h9, h10, h11, h12, h13, hfol⟩,
    ⟨hfix, ⟨η, hη, rfl, rfl, hK⟩, hstart⟩⟩

/-- The central arcs: compactness and separation. Everything is asked of ALL members of the compact
families, so that the margins are uniform. -/
structure Central (A : Labels) (p : Profile) (e : End) (L σ : ℝ)
    (midK : Fin A.m → Set Curve) (edgeK : Fin A.w → Side → Set Curve) : Prop where
  pos : 0 < σ
  midArc : ∀ i c, Uses (A.mid i) e c → startIn (midK i) e (20 * L) (15 * L) (centralPart (A.mid i) e c)
  edgeArc : ∀ j s, e.wallValue (p.wall s) ≠ 0 → ∀ c, Uses (A.edge j s) e c →
    startIn (edgeK j s) e (20 * L) (15 * L) (centralPart (A.edge j s) e c)
  midCompact : ∀ i, compactCurves (midK i) ∧ ∀ c ∈ midK i, c.Simple ∧ c.trace ⊆ half ∧
    OffTube e 0 (A.mid i).broad 1 c ∧ OffTube e 0 (A.mid i).longer 1 c ∧ Staged e L c ∧ Straight (A.mid i).B c
  edgeCompact : ∀ j s, e.wallValue (p.wall s) ≠ 0 → compactCurves (edgeK j s) ∧
    ∀ c ∈ edgeK j s, c.Simple ∧ WallShape p e s c ∧ OffTube e 0 (A.edge j s).broad 1 c ∧
      Staged e L c ∧ Straight (A.edge j s).B c
  -- in the frame of the shields: the middle is moved by `a * L - max a b * L`
  mixed : ∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
    ∀ x ∈ midK i, ∀ y ∈ edgeK h s,
    let m := (a : ℝ) * L - ((max a b : ℕ) : ℝ) * L
    separation (inBand (20 * L) (movedTo e m x)) (inBand (20 * L) y) σ ∧
    OffTube e 0 (A.edge h s).broad 0 (movedTo e m x) ∧
    OffTube e m (A.mid i).broad 0 y ∧ OffTube e m (A.mid i).longer 0 y ∧
    Disjoint (movedTo e m x).trace (boxAt e 0 (A.edge h s).B) ∧
    Disjoint y.trace (boxAt e m (A.mid i).B)
  shields : ∀ i h j a b, A.fits i h j a b → ∀ s s', s ≠ s' →
    e.wallValue (p.wall s) ≠ 0 → e.wallValue (p.wall s') ≠ 0 →
    ∀ y ∈ edgeK h s, ∀ y' ∈ edgeK h s',
    separation (inBand (20 * L) y) (inBand (20 * L) y') σ ∧ OffTube e 0 (A.edge h s').broad 0 y ∧
    Disjoint y.trace (boxAt e 0 (A.edge h s').B)

/-- What the labels of one end give the factor statements, besides `Central`. -/
structure Models (A : Labels) (p : Profile) (e : End) (L : ℝ) (N : ℕ) (H δ : ℝ)
    (mid : Fin A.m → BoxData) (edge : Fin A.w → Side → BoxData) : Prop where
  pos : 0 < δ
  midBox : ∀ i, LabelBox (A.mid i) e N H (mid i)
  edgeBox : ∀ j s, e.wallValue (p.wall s) ≠ 0 → LabelBox (A.edge j s) e N H (edge j s)
  midInner : ∀ i, Inner (mid i)
  edgeInner : ∀ j s, e.wallValue (p.wall s) ≠ 0 → Inner (edge j s)
  apart : Separated A p e L
  midThrough : ∀ i, Through (A.mid i).broad e L 8 ∧ Through (A.mid i).longer e L 16
  narrower : ∀ i c, (A.mid i).longer.follows c → (A.mid i).broad.follows c
  edgeThrough : ∀ j s, e.wallValue (p.wall s) ≠ 0 → Through (A.edge j s).broad e L 12
  -- the triples `(j,h,i,b,a)` are declared too (`Labels.valid`), so the first middle is enough
  clear : ∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
    let t := ((max a b : ℕ) : ℝ) * L
    Clear e (a * L) t (a * L + 7 * L) (A.mid i).broad (A.edge h s).broad ∧
    Clear e (a * L) t (t + 11 * L) (A.mid i).longer (A.edge h s).broad ∧
    ∀ s', s' ≠ s → e.wallValue (p.wall s') ≠ 0 →
      Clear e t t (t + 11 * L) (A.edge h s).broad (A.edge h s').broad
  routed : ∀ i h j a b, A.fits i h j a b →
    Routed e δ (a * L) ((max a b : ℕ) * L) (A.mid i) (mid i) (A.edge h) (edge h)
      (fun s => e.wallValue (p.wall s) ≠ 0)

/-- The labels of one end have such models. -/
def Modelled (A : Labels) (p : Profile) (e : End) (L : ℝ) : Prop :=
  ∃ (N : ℕ) (H δ σ : ℝ) (mid : Fin A.m → BoxData) (edge : Fin A.w → Side → BoxData)
    (midK : Fin A.m → Set Curve) (edgeK : Fin A.w → Side → Set Curve),
    Models A p e L N H δ mid edge ∧ Central A p e L σ midK edgeK

theorem Modelled.boxed {A : Labels} {p : Profile} {e : End} {L : ℝ} (h : Modelled A p e L) :
    ∃ N H, Boxed A p e L N H := by
  obtain ⟨N, H, δ, _, mid, edge, _, _, m, _⟩ := h
  exact ⟨N, H, fun i => ⟨_, m.midBox i⟩, fun j s hs => ⟨_, m.edgeBox j s hs⟩, m.apart⟩

/-! ### The clause `Through` can be supplied -/

/-- A tube whose last patch is all that lies beyond `nL`, and whose first patch lies before it, goes
through `nL` in the sense of `Through`. -/
theorem near_top {d : ℝ} {z : Sph} : z ∈ End.top.near d ↔ high d z := by
  change low (-d) (exchange z) ↔ high d z
  rw [N10_8Fin.low_exch, neg_neg]

theorem through_of {T : Tube} {e : End} {L n : ℝ} (hT : T.valid) (hL : 0 < L)
    (hlast : T.patch (T.n - 1) = e.near (n * L)) (hfirst : Disjoint (T.patch 0) (e.near (n * L)))
    (hbanks : ∀ i, i < T.n → T.patch i ∩ closure half ⊆ e.near (-(4 * L))) :
    Through T e L n := by
  have mono : e.near (n * L) ⊆ e.near ((n - 1) * L) := by
    have h : (n - 1) * L ≤ n * L := by nlinarith
    intro z hz
    rcases hz with h0 | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h0, h1.trans_le (neg_le_neg h)⟩
  refine ⟨⟨hT, hlast ▸ Subset.rfl, fun z hz => mono (hlast ▸ hz.1), ?_⟩, hbanks⟩
  rintro c ⟨a, ⟨a0, a1, amono⟩, hc⟩
  have hn : 0 < T.n := hT.1
  have nonneg : ∀ i, i ≤ T.n → 0 ≤ a i := by
    intro i
    induction i with
    | zero => exact fun _ => a0.ge
    | succ i ih => exact fun h => (ih (by omega)).trans (amono i (by omega))
  have le_one : ∀ j i, i + j = T.n → a i ≤ 1 := by
    intro j
    induction j with
    | zero => intro i h; rw [Nat.add_zero] at h; rw [h, a1]
    | succ j ih => exact fun i h => (amono i (by omega)).trans (ih (i+1) (by omega))
  have part_mem : ∀ i, i < T.n → ∀ x ∈ Icc (a i) (a (i+1)), c.run x ∈ T.patch i := by
    intro i hi x hx
    apply hc i hi
    rw [N15_1.trace_part c (nonneg i hi.le) (amono i hi) (le_one (T.n - (i+1)) (i+1) (by omega))]
    exact ⟨x, hx, rfl⟩
  have h0 : c.run 0 ∉ e.near (n * L) := by
    have h := part_mem 0 hn 0 ⟨a0.le, nonneg 1 hn⟩
    exact fun k => hfirst.le_bot ⟨h, k⟩
  have h1 : c.run 1 ∈ e.near (n * L) := by
    have last : T.n - 1 + 1 = T.n := Nat.sub_add_cancel hn
    have h := part_mem (T.n - 1) (Nat.sub_lt hn one_pos) 1
      ⟨le_one 1 (T.n - 1) last, by rw [last, a1]⟩
    rwa [hlast] at h
  have hz := N11_3Fin.run_cont c
  set A : Set ℝ := unitInterval ∩ c.run ⁻¹' (e.near (n * L))ᶜ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hz.preimage_isClosed_of_isClosed isClosed_Icc (N10_9Fin.isOpen_near e _).isClosed_compl)
    inter_subset_left
  have hAne : A.Nonempty := ⟨0, N11_3Fin.I0, h0⟩
  set t := sSup A with ht
  have tA : t ∈ A := hAc.sSup_mem hAne
  have t1 : t < 1 := lt_of_le_of_ne tA.1.2 fun h => tA.2 (h ▸ h1)
  have after : ∀ s ∈ Ioc t 1, c.run s ∈ e.near (n * L) := by
    intro s hs
    by_contra k
    exact absurd (le_csSup hAc.bddAbove ⟨⟨tA.1.1.trans hs.1.le, hs.2⟩, k⟩) (not_le.2 hs.1)
  -- the points strictly before the level form an open set
  have at_t : c.run t ∈ atLevel (e.sign * (n * L)) := by
    by_contra k
    obtain ⟨O, hO, hmem, hdis⟩ : ∃ O : Set Sph, IsOpen O ∧ c.run t ∈ O ∧ Disjoint O (e.near (n * L)) := by
      have excl : ∀ (h : ℝ) (q : Sph), high h q → low h q → False := by
        rintro h q (rfl | ⟨q0, hq⟩) (e0 | ⟨qp, hq'⟩)
        · exact OnePoint.infty_ne_coe 0 e0
        · exact qp rfl
        · exact q0 e0
        · exact lt_asymm hq hq'
      cases e
      · have bot : ∀ q, q ∈ End.bottom.near (n * L) ↔ low (-(n * L)) q := fun q => Iff.rfl
        have sg : End.bottom.sign * (n * L) = -(n * L) := by simp [End.sign]
        refine ⟨{q | high (-(n * L)) q}, N14_1.isOpen_high _, ?_,
          Set.disjoint_left.2 fun q hq k => excl _ q hq ((bot q).1 k)⟩
        by_contra hh
        rw [sg] at k
        exact k ⟨hh, fun hl => tA.2 ((bot _).2 hl)⟩
      · have top : ∀ q, q ∈ End.top.near (n * L) ↔ high (n * L) q := fun q => near_top
        have sg : End.top.sign * (n * L) = n * L := by simp [End.sign]
        refine ⟨{q | low (n * L) q}, N14_1.isOpen_low _, ?_,
          Set.disjoint_left.2 fun q hq k => excl _ q ((top q).1 k) hq⟩
        by_contra hl
        rw [sg] at k
        exact k ⟨fun hh => tA.2 ((top _).2 hh), hl⟩
    have near_t : c.run ⁻¹' O ∈ 𝓝[unitInterval] t := (hz t tA.1) (hO.mem_nhds hmem)
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 near_t
    set s := min (t + ε / 2) 1 with hs
    have ts : t < s := lt_min (by linarith) t1
    have sO : c.run s ∈ O := by
      refine hε ⟨?_, tA.1.1.trans ts.le, min_le_right _ _⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ts)]
      have : s ≤ t + ε / 2 := min_le_left _ _
      linarith
    exact hdis.le_bot ⟨sO, after s ⟨ts, min_le_right _ _⟩⟩
  refine ⟨t, tA.1, at_t, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.1.eq_or_lt with rfl | hlt
  swap
  · exact mono (after s ⟨hlt, hs.2⟩)
  have lt : (n - 1) * L < n * L := by nlinarith
  have nh := at_t.1
  have nl := at_t.2
  have q0 : c.run t ≠ pt 0 := fun h => nl (Or.inl h)
  have qp : c.run t ≠ pole := fun h => nh (Or.inl h)
  have hlev : level (c.run t) = e.sign * (n * L) :=
    le_antisymm (not_lt.1 fun h => nh (Or.inr ⟨q0, h⟩)) (not_lt.1 fun h => nl (Or.inr ⟨qp, h⟩))
  cases e
  · change low (-((n - 1) * L)) (c.run t)
    refine Or.inr ⟨qp, ?_⟩
    rw [hlev]; simp only [End.sign]; linarith
  · rw [near_top]
    refine Or.inr ⟨q0, ?_⟩
    rw [hlev]; simp only [End.sign]; linarith

end IGBlueprint.Lib.N11_4
