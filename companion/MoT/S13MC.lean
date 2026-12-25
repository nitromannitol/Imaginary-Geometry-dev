import MoT.S13MA
import MoT.S13MB
import MoT.S13MO

/-!
# 13.M, part C: the readings of the pieces of one chord in every bead

`q` is a chain with one chord in each bead, `d` the list of the pieces on the side `σ`. On both walls the reading `At γ d τ` is increasing and continuous,
and it is defined wherever the two walls are apart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (Good shore)

variable {γ : ℝ} {q : RawChain (Dec hWin 1)} {d : CutData} {σ τ : Side} {m m' : ℕ}

theorem fin_one (c : _root_.Fin 1 → Curve) : (fun _ : _root_.Fin 1 => c 0) = c := funext fun j => by rw [Subsingleton.elim j 0]

/-- All chords are simple, from `0` to `∞`. -/
def Chords (q : RawChain (Dec hWin 1)) : Prop := ∀ i l h c, q i = some (l, h, c) → Good (c 0)

/-- `d` lists the pieces on the side `σ`. -/
abbrev Lists (γ : ℝ) (q : RawChain (Dec hWin 1)) (σ : Side) (d : CutData) : Prop := d.Of γ half (walls (sideOf σ)) q

theorem Lists.entry (hd : Lists γ q σ d) (hm : (d.out m).isSome) :
    ∃ l h c, q (d.idx m) = some (l, h, c) ∧ PieceIn (c 0) σ (d.piece m) ∧ fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, h1, h2, h3⟩ := hd.1 _ _ _ hg
  refine ⟨l, h, c, h1, ?_, by simp [fieldAt, hg, h3]⟩
  show IsPiece half (walls (sideOf σ) fun _ : _root_.Fin 1 => c 0) _
  rw [fin_one]; exact h2

/-- The entry `m` comes before `m'`: an earlier bead, or an earlier piece of the same chord on both walls. -/
def Bef (q : RawChain (Dec hWin 1)) (d : CutData) (m m' : ℕ) : Prop :=
  lab q (d.idx m) < lab q (d.idx m') ∨ (d.idx m = d.idx m' ∧ ∀ τ, (d.piece m).b τ ≤ (d.piece m').a τ)

theorem Lists.lab_of_bef (hd : Lists γ q σ d) (hm : (d.out m).isSome) (hm' : (d.out m').isSome) (h : Bef q d m m') :
    lab d.out m < lab d.out m' := by
  refine (hd.2.2.2 m m' hm hm').2 (h.imp id fun h => ⟨h.1, lt_of_lt_of_le ?_ (h.2 .left)⟩)
  obtain ⟨l, h, c, -, hp, -⟩ := hd.entry hm
  exact (piece_times hp .left).2.1

theorem Lists.tri (hd : Lists γ q σ d) (hl : Labelled q) (hG : Chords q) (hm : (d.out m).isSome) (hm' : (d.out m').isSome) :
    m = m' ∨ Bef q d m m' ∨ Bef q d m' m := by
  obtain ⟨l, h, c, e, hp, -⟩ := hd.entry hm
  obtain ⟨l', h', c', e', hp', -⟩ := hd.entry hm'
  rcases lt_trichotomy (lab q (d.idx m)) (lab q (d.idx m')) with h1 | h1 | h1
  · exact .inr (.inl (.inl h1))
  · have hi := hl _ _ (by rw [e]; rfl) (by rw [e']; rfl) h1
    by_cases hU : (d.piece m).U = (d.piece m').U
    · exact .inl (hd.2.1 m m' hm hm' hi hU)
    · rw [← hi, e] at e'
      obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ h = h' ∧ c = c' := by simpa using e'
      rcases piece_apart (hG _ _ _ _ e) hp hp' hU with h2 | h2
      · exact .inr (.inl (.inr ⟨hi, h2⟩))
      · exact .inr (.inr (.inr ⟨hi.symm, h2⟩))
  · exact .inr (.inr (.inl h1))

theorem time_mem {p : Piece} {W : Curve} (hp : PieceIn W σ p) (τ : Side) {x : ℝ} (hx : 0 < x) : p.u τ x ∈ Ioo (p.a τ) (p.b τ) :=
  (hp.2 τ).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ hx

theorem Bef.before (hd : Lists γ q σ d) (hm : (d.out m).isSome) (hm' : (d.out m').isSome) (h : Bef q d m m') {x x' : ℝ} (hx : 0 < x)
    (hx' : 0 < x') : Before q (d.idx m) ((d.piece m).u τ x) (d.idx m') ((d.piece m').u τ x') := by
  obtain ⟨-, -, c, -, hp, -⟩ := hd.entry hm
  obtain ⟨-, -, c', -, hp', -⟩ := hd.entry hm'
  exact h.imp id fun h => ⟨h.1, (time_mem hp τ hx).2.trans_le ((h.2 τ).trans (time_mem hp' τ hx').1.le)⟩

theorem before_asymm {i i' : ℕ} {t t' : ℝ} (h : Before q i t i' t') (h' : Before q i' t' i t) : False := by
  obtain ⟨-, h1, h2⟩ := before_same h h'
  exact lt_asymm h1 h2

/-- **The reading on each wall is increasing.** -/
theorem Lists.inc (hd : Lists γ q σ d) (hl : Labelled q) (hG : Chords q) (hF : Full γ d.out τ) (hf : FinPos γ d.out τ) :
    Inc q (At γ d τ) where
  mem := by
    rintro _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩
    obtain ⟨l, h, c, e, hp, -⟩ := hd.entry hm
    obtain ⟨a0, -, a2⟩ := piece_times hp τ
    have := time_mem hp τ hx
    exact ⟨by rw [e]; rfl, a0.trans_lt this.1, this.2.trans_le a2⟩
  lt := by
    rintro _ _ _ _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩ ⟨m', x', hm', hx', rfl, rfl, rfl⟩ hb
    obtain ⟨l, h, c, e, hp, -⟩ := hd.entry hm
    rcases hd.tri hl hG hm hm' with rfl | h1 | h1
    · rcases hb with hb | ⟨-, hb⟩
      · exact (lt_irrefl _ hb).elim
      · exact pos_lt_same hF hf hm hx (((hp.2 τ).2.2.2.2.2.1.lt_iff_lt hx hx').1 hb)
    · exact pos_lt_of_lab hF hf hm hm' hx hx' (hd.lab_of_bef hm hm' h1)
    · exact (before_asymm hb (h1.before hd hm' hm hx' hx)).elim
  uniq := by
    rintro i t _ _ ⟨m, x, hm, hx, h1, h2, rfl⟩ ⟨m', x', hm', hx', h1', h2', rfl⟩
    obtain ⟨l, h, c, e, hp, -⟩ := hd.entry hm
    have irr : ¬ Before q i t i t := fun h => h.elim (lt_irrefl _) fun h => lt_irrefl _ h.2
    rcases hd.tri hl hG hm hm' with rfl | h3 | h3
    · rw [(hp.2 τ).2.2.2.2.2.1.injOn hx hx' (h2.trans h2'.symm)]
    · have := h3.before (τ := τ) hd hm hm' hx hx'
      rw [h1, h2, h1', h2'] at this; exact (irr this).elim
    · have := h3.before (τ := τ) hd hm' hm hx' hx
      rw [h1, h2, h1', h2'] at this; exact (irr this).elim

theorem Lists.cont (hd : Lists γ q σ d) (hl : Labelled q) (hG : Chords q) (hF : Full γ d.out τ) (hf : FinPos γ d.out τ) :
    Cont (At γ d τ) where
  right := by
    rintro _ _ _ w ⟨m, x, hm, hx, rfl, rfl, rfl⟩ hw
    obtain ⟨l, h, c, e, hp, -⟩ := hd.entry hm
    obtain ⟨x', hx', h1⟩ := pos_right hf hm hx hw
    have hx0 := hx.trans hx'
    refine ⟨(d.piece m).u τ x', ⟨(hp.2 τ).2.2.2.2.2.1 hx hx0 hx', (time_mem hp τ hx0).2.trans_le (piece_times hp τ).2.2⟩, fun u v' hu hv => ?_⟩
    exact ((hd.inc hl hG hF hf).lt _ _ _ _ _ _ hv ⟨m, x', hm, hx0, rfl, rfl, rfl⟩ (.inr ⟨rfl, hu.2⟩)).trans h1
  left := by
    rintro _ _ _ w ⟨m, x, hm, hx, rfl, rfl, rfl⟩ hw
    obtain ⟨l, h, c, e, hp, -⟩ := hd.entry hm
    obtain ⟨x', hx0, hx', h1⟩ := pos_left hF hm hx hw
    refine ⟨(d.piece m).u τ x', ⟨(piece_times hp τ).1.trans_lt (time_mem hp τ hx0).1, (hp.2 τ).2.2.2.2.2.1 hx0 hx hx'⟩, fun u v' hu hv => ?_⟩
    exact h1.trans ((hd.inc hl hG hF hf).lt _ _ _ _ _ _ ⟨m, x', hm, hx0, rfl, rfl, rfl⟩ hv (.inr ⟨rfl, hu.1⟩))

theorem Lists.of_piece (hd : Lists γ q σ d) (hG : Chords q) {i : ℕ} {l : ℝ} {h : HField} {c : _root_.Fin 1 → Curve} (e : q i = some (l, h, c))
    {p : Piece} (hp : PieceIn (c 0) σ p) {t : ℝ} (ht : t ∈ Ioo (p.a τ) (p.b τ)) :
    ∃ m x, (d.out m).isSome ∧ 0 < x ∧ d.idx m = i ∧ (d.piece m).u τ x = t := by
  obtain ⟨m, hm, hi, hU⟩ := hd.2.2.1 i l h c e p (by rw [← fin_one c]; exact hp)
  obtain ⟨l', h', c', e', hp', -⟩ := hd.entry hm
  rw [hi, e] at e'
  obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ h = h' ∧ c = c' := by simpa using e'
  have hc := hG _ _ _ _ e
  obtain ⟨-, -, -, -, -, ea, eb⟩ :=
    determined (goodWalls_chord (c := fun _ => c 0) hc.1 (S13C1.outwards hc) _) hp hp' hU.symm S13C1.pole_notMem_half
  rw [ea, eb, ← (hp'.2 τ).2.2.2.2.2.2.1] at ht
  obtain ⟨x, hx, hxt⟩ := ht
  exact ⟨m, x, hm, hx, hi, hxt⟩

/-- The reading along the chord is defined where the chord is not on the ray `σ`. -/
theorem Lists.at_chord (hd : Lists γ q σ d) (hG : Chords q) {i : ℕ} {l : ℝ} {h : HField} {c : _root_.Fin 1 → Curve}
    (e : q i = some (l, h, c)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hn : (c 0).run t ∉ shore σ) :
    ∃ m x, (d.out m).isSome ∧ 0 < x ∧ d.idx m = i ∧ (d.piece m).u σ.opp x = t := by
  obtain ⟨p, hp, hp'⟩ := chord_cover (hG _ _ _ _ e) ht hn
  exact hd.of_piece hG e hp hp'

/-- The reading along the ray `σ` is defined where the ray is not on the chord. -/
theorem Lists.at_ray (hd : Lists γ q σ d) (hG : Chords q) {i : ℕ} {l : ℝ} {h : HField} {c : _root_.Fin 1 → Curve}
    (e : q i = some (l, h, c)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hn : (rayCurve σ).run t ∉ (c 0).trace) :
    ∃ m x, (d.out m).isSome ∧ 0 < x ∧ d.idx m = i ∧ (d.piece m).u σ x = t := by
  obtain ⟨p, hp, hp'⟩ := ray_cover (hG _ _ _ _ e) ht hn
  exact hd.of_piece hG e hp hp'

end MoT.S13M
