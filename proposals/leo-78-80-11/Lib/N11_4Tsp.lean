import IGBlueprint.Lib.N11_4TspDep
import IGBlueprint.Lib.N11_4TspStb
import IGBlueprint.Lib.N11_4RdzOkp
import IGBlueprint.Lib.N11_4RgdTop
import IGBlueprint.Lib.N11_4PokGeo
import IGBlueprint.Lib.N11_4PokChord
import IGBlueprint.Lib.N11_4JnsFree

/-!
# Node 11.4: `path_simple` for every middle chord which we build

For each place which builds `MidChord.OK`: the path `P` of the chord is simple. Each theorem gives the old conclusion and `P.Simple` together, so it is what the place
has to prove once `path_simple : x.P.Simple` is a field.

* `mid_okS`: the domain after a departure of the redrawn chord. Its hypotheses do not give this (`Departed` knows only the trace, the crossing and the end of `u`), so one
  hypothesis is added: the path is a stub. All callers have it: `redraw_okS` for almost every departure, `state_stub` for the states of `N11_4Rdm2Okp`.
* `past_okS`, `chord_atS`: the protected chord.
* `scl_okS`, `blank_chordS`: another scale and other junctions; the path is the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Tsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Rgd
open IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl IGBlueprint.R11w.Crl
open IGBlueprint.Lib.StrongMarkov (segWord)

/-! ### The redrawn chord -/

/-- **`mid_ok` with a simple path**; `hst` is the clause to add. -/
theorem mid_okS {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁) (hbot : J₀.e = .bottom) (htop : J₁.e = .top)
    {S : Shields} (hS : usable S) {a b : ℝ} (hgood : (between a b S).good) {D₀ D₁ : ℝ}
    (h0 : 100 * J₀.L + |J₀.H| + |J₁.H| + 1 ≤ D₀) (h1 : 100 * J₀.L + |J₀.H| + |J₁.H| + 1 ≤ D₁)
    (fl₀ : ∀ t, J₀.flankOK (J₀.flank .redraw t) t D₀ (h₀ J₀ D₀) (t.select S.1 S.2))
    (fl₁ : ∀ t, J₁.flankOK (J₁.flank .redraw t) t D₁ (h₁ J₁ D₁) (t.select S.1 S.2))
    (hq : ∃ q ∈ (between a b S).region, dilation (Real.exp (-h₁ J₁ D₁)) q ∈ (box₁ J₁).box.area)
    {u : Curve} {d : ChordData} (hdep : Departed J₀ (between a b S) D₀ u d) (hst : Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) u)) :
    (⟨D₀, D₁, d, fun t => t.select S.1 S.2, zoomEnd J₀.e (-(h₀ J₀ D₀)) u⟩ : MidChord).OK J₀ J₁ .redraw
      (fun s => s.select a b) (fun s => s.select a b) (fun s _ => s.select a b) 1 (|a| + |b|) ∧
    (⟨D₀, D₁, d, fun t => t.select S.1 S.2, zoomEnd J₀.e (-(h₀ J₀ D₀)) u⟩ : MidChord).P.Simple :=
  ⟨mid_ok hE hbot htop hS hgood h0 h1 fl₀ fl₁ hq hdep, hst.simple⟩

/-- `RedrawnMiddle` with a simple path: for `N11_4RdmRoot` and `N11_4RdlStep`. -/
theorem redraw_okS {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (one : p.one = none) {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁)
    (hbot : J₀.e = .bottom) (htop : J₁.e = .top) {S : Shields} (hS : usable S) {D₀ D₁ : ℝ}
    (h0 : 100 * J₀.L + |J₀.H| + |J₁.H| + 1 ≤ D₀) (h1 : 100 * J₀.L + |J₀.H| + |J₁.H| + 1 ≤ D₁)
    (fl₀ : ∀ t, J₀.flankOK (J₀.flank .redraw t) t D₀ (h₀ J₀ D₀) (t.select S.1 S.2))
    (fl₁ : ∀ t, J₁.flankOK (J₁.flank .redraw t) t D₁ (h₁ J₁ D₁) (t.select S.1 S.2))
    (hq : ∃ q ∈ (redrawData k p S).region, dilation (Real.exp (-h₁ J₁ D₁)) q ∈ (box₁ J₁).box.area) :
    ∀ᵐ u ∂fr k J₀ (redrawData k p S) D₀,
      (xm k J₀ (redrawData k p S) (fun t => t.select S.1 S.2) D₀ D₁ u).OK J₀ J₁ .redraw
        (fun s => s.select (p.redrawWeight k .left) (p.redrawWeight k .right)) (fun s => s.select (p.redrawWeight k .left) (p.redrawWeight k .right))
        (fun s _ => s.select (p.redrawWeight k .left) (p.redrawWeight k .right)) 1 (|p.redrawWeight k .left| + |p.redrawWeight k .right|) ∧
      (xm k J₀ (redrawData k p S) (fun t => t.select S.1 S.2) D₀ D₁ u).P.Simple := by
  filter_upwards [redraw_departed hk hp one hS hE.ok₀ D₀, redraw_stub hk hp one hS hE.ok₀ D₀] with u hu hst
  exact mid_okS hE hbot htop hS (redraw_good hk hp hS).1 h0 h1 fl₀ fl₁ hq hu hst

section
variable {k : ℝ} {p : Profile} {L D D₀ D₁ : ℝ} {A : Scheme} {C : Copy A} {J₀ J₁ : Junction} {b : Rec × Curve → Curve}

/-- **The path of a state is a stub**: for `N11_4Rdm2Okp`, `N11_4RdzOkp` and `N11_4RgdTop`. -/
theorem state_stub (hk : ordinary k) (hp : p.valid) (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) (H : Core k p C L D b)
    {z : Rec × Curve} (hz : z ∈ vv p k J₀ D₀ b C L D) : Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) z.2) := by
  obtain ⟨h1, -, h3⟩ := hz
  have hS : usable (shields (wk z.1)) := (recs_back hL hA hD h1.1).1.1.1.1
  obtain ⟨g1, -, g3, -⟩ := redraw_good hk hp hS
  obtain ⟨y, hy⟩ := h1.2
  have hy' := (H.back _ h1 y).1 hy
  subst hy'
  exact stub_of_back (sg_pos _) g1 (btw_of_usable hS).emb.inj g3 h3 hy

/-- `OkAtA` for the states, with a simple path. -/
theorem state_okS (hk : ordinary k) (hp : p.valid) (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) (H : Core k p C L D b)
    {z : Rec × Curve} (hz : z ∈ vv p k J₀ D₀ b C L D) (h : OkAtA k p J₀ J₁ D₀ D₁ (wk z.1) (xx p k J₀ D₀ b z) z.2) :
    OkAtA k p J₀ J₁ D₀ D₁ (wk z.1) (xx p k J₀ D₀ b z) z.2 ∧ (mcd J₀ D₀ D₁ (wk z.1) z.2 (xx p k J₀ D₀ b z)).P.Simple :=
  ⟨h, (state_stub hk hp hL hA hD H hz).simple⟩

end

/-! ### The protected chord -/

/-- **`past_ok` with a simple path**, from the same hypotheses. -/
theorem past_okS {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) {L : ℝ} (hL0 : 0 < L) {J₀ J₁ : Junction}
    (hE : MidChord.Ends J₀ J₁) (hbot : J₀.e = .bottom) (htop : J₁.e = .top) (hJp : J₀.p = p) (hJL : J₀.L = L)
    {D₀ D₁ : ℝ} (h0 : 100 * L + |J₀.H| + |J₁.H| + 1 ≤ D₀) (h1 : 100 * L + |J₀.H| + |J₁.H| + 1 ≤ D₁)
    (c0 : p.clearEnds (D₀ - 40 * L)) (c1 : p.clearEnds (D₁ - 40 * L)) {u P : Curve} (hfu : (box₀ J₀).front u)
    (hPu : P = zoomEnd J₀.e (-(h₀ J₀ D₀)) u) (hP : Stub P) :
    (⟨D₀, D₁, ⟨segWord (p.protectedWord k) P, StrongMarkov.segChart P⟩, rayC, P⟩ : MidChord).OK J₀ J₁ .free
      (fun s => (p.protectedWord k).cum s 0) (fun s => (p.protectedWord k).total s)
      (wallReading (p.protectedWord k)) (sizeN (p.protectedWord k)) (sizeB (p.protectedWord k)) ∧
    (⟨D₀, D₁, ⟨segWord (p.protectedWord k) P, StrongMarkov.segChart P⟩, rayC, P⟩ : MidChord).P.Simple :=
  ⟨N11_4Pok.past_ok hp hk hL0 hE hbot htop hJp hJL h0 h1 c0 c1 hfu hPu hP, hP.simple⟩

/-- **The clause `middle` of `ChordAt` with a simple path**, for the protected chord: for `N11_4PokChord` and `S2_N11_4ProtectedPieces`, whatever the constants. -/
theorem chord_atS {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} (ok₀ : J₀.OK) {c : Side → Curve} {D₀ D₁ : ℝ}
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} (h : ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀) :
    ∀ᵐ u ∂fr k J₀ (base k p) D₀, (xm k J₀ (base k p) c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ ∧ (xm k J₀ (base k p) c D₀ D₁ u).P.Simple := by
  filter_upwards [h.middle, xm_simple hp hk ok₀ c D₀ D₁] with u hu hs
  exact ⟨hu.1, hs⟩

/-! ### The same path -/

theorem scl_okS {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {a : ℝ} (ha : 0 < a) {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N : ℕ} {B : ℝ}
    (h : x.OK J₀ J₁ κ r₀ r₁ ρ N B) (hs : x.P.Simple) : (scl a x).OK J₀ J₁ κ r₀ r₁ ρ N B ∧ (scl a x).P.Simple := ⟨scl_ok ha h, hs⟩

theorem blank_chordS {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord}
    (h : x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀) (hs : x.P.Simple) :
    x.OK (N11_4Jns.blank J₀) (N11_4Jns.blank J₁) .redraw r₀ r₁ ρ N₀ B₀ ∧ x.P.Simple := ⟨N11_4Jns.blank_chord h, hs⟩

end IGBlueprint.Lib.N11_4Tsp

end
