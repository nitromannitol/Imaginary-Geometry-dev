import MoT.S13GC
import MoT.S13GD
import MoT.S13GE
import MoT.S13C0

/-!
# 13.G, part F: the list of the pieces on one side of a chord, and its lengths on the times

`Side1 γ h W s d`: `d` lists the pieces on the side `s` of the chord `W` in the field `h`, and the chain of its fields is tame. `M d τ` is the length on the bank
`τ`, as a measure on the times of the wall of this bank. `pos_eq`: the position on the bank is the measure up to the time. `piece_len`: the length on the bank
of any piece in any chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal

namespace MoT.S13G

open S05M5

variable {γ : ℝ} {h : HField} {W : Curve} {s : Side} {d : CutData} {p : Piece}

/-- The list of the pieces on one side of a simple chord, with banks which can be read. -/
structure Side1 (γ : ℝ) (h : HField) (W : Curve) (s : Side) (d : CutData) : Prop where
  good : Good W
  list : d.Of γ half (walls (sideOf s)) (RawChain.single (h, fun _ : Fin 1 => W))
  tame : Tame γ d.out

/-- The length of the bank `τ` of all pieces, as a measure on the times. -/
def M (γ : ℝ) (d : CutData) (τ : Side) : Measure ℝ := T (fun i : Occ d.out => bankLen γ (ob d.out i) τ) fun i => (d.piece i).u τ

/-- The times of all pieces on the wall `τ`. -/
def Tm (d : CutData) (τ : Side) : Set ℝ := Times (fun i : Occ d.out => (d.piece i).a τ) fun i => (d.piece i).b τ

namespace Side1

variable (H : Side1 γ h W s d)
include H

theorem info (i : Occ d.out) : d.idx i = 0 ∧ Pc W s (d.piece i) ∧ ob d.out i = chg γ hWin (localCoord (d.piece i).F) h := by
  obtain ⟨l, k, c, h1, h2, h3⟩ := H.list.1 i _ _ (eq_some d.out i)
  obtain ⟨h4, h5⟩ := single_eq h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
  exact ⟨h4, h2, h3⟩

theorem cover (hp : Pc W s p) : ∃ i : Occ d.out, (d.piece i).U = p.U := by
  obtain ⟨m, h1, -, h2⟩ := H.list.2.2.1 0 0 h _ rfl p hp
  exact ⟨⟨m, h1⟩, h2⟩

theorem inj {i j : Occ d.out} (e : (d.piece i).U = (d.piece j).U) : i = j :=
  Subtype.ext (H.list.2.1 i j i.2 j.2 ((H.info i).1.trans (H.info j).1.symm) e)

theorem lab_iff (i j : Occ d.out) (τ : Side) : lab d.out i < lab d.out j ↔ (d.piece i).a τ < (d.piece j).a τ := by
  rw [H.list.2.2.2 i j i.2 j.2, (H.info i).1, (H.info j).1, S13G.order H.good (H.info i).2.1 (H.info j).2.1 τ .left]
  simp

theorem lenOK (i : Occ d.out) : LenOK γ (ob d.out i) := H.tame.len i _ _ (eq_some _ i)

theorem banks (τ : Side) : Banks (fun i : Occ d.out => bankLen γ (ob d.out i) τ) (fun i => (d.piece i).u τ) (fun i => (d.piece i).a τ)
    fun i => (d.piece i).b τ where
  time i := times (H.info i).2.1 τ
  cont i := ((H.info i).2.1.2 τ).2.2.2.2.1
  mono i := ((H.info i).2.1.2 τ).2.2.2.2.2.1
  onto i := ((H.info i).2.1.2 τ).2.2.2.2.2.2.1
  disj i j hij := disjoint_left.2 fun _ h1 h2 => hij (H.inj (overlap H.good (H.info i).2.1 (H.info j).2.1 τ h1 h2))
  diffuse i := (H.lenOK i).diffuse τ
  off _ := bankLen_off _ τ

theorem pos_eq (i : Occ d.out) (τ : Side) {x : ℝ} (hx : 0 < x) : bankPos γ d.out τ i x = M γ d τ (Iio ((d.piece i).u τ x)) := by
  rw [M, (H.banks τ).upto i hx, bankPos, fieldAt_occ]
  congr 1
  have h1 := pre_occ (fun g => bankTotal γ g τ) d.out i
  rw [← prefixLen_eq] at h1
  refine h1.trans (tsum_congr fun j => ?_)
  by_cases hj : lab d.out j < lab d.out i
  · rw [ite_eq_left hj, ite_eq_left ((H.lab_iff j i τ).1 hj)]; rfl
  · rw [ite_eq_right hj, ite_eq_right fun h' => hj ((H.lab_iff j i τ).2 h')]

theorem pos_fin (i : Occ d.out) (τ : Side) {x : ℝ} (hx : 0 < x) : M γ d τ (Iio ((d.piece i).u τ x)) < ⊤ := by
  rw [← H.pos_eq i τ hx]
  refine ENNReal.add_lt_top.2 ⟨H.tame.pre i τ i.2, ?_⟩
  rw [fieldAt_occ]; exact (H.lenOK i).fin τ x

theorem M_total (τ : Side) : M γ d τ univ = ⊤ := by
  rw [M, (H.banks τ).total, ← H.tame.inf τ, inf_eq]; rfl

theorem mem_times {t : ℝ} (τ : Side) (ht : t ∈ Tm d τ) : ∃ (i : Occ d.out) (x : ℝ), 0 < x ∧ (d.piece i).u τ x = t := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  obtain ⟨x, hx, e⟩ := (H.banks τ).onto i |>.symm ▸ hi
  exact ⟨i, x, hx, e⟩

/-- Two charts of one piece. -/
theorem same (hp : Pc W s p) : ∃ (i : Occ d.out) (α : ℝ), 0 < α ∧ (∀ z ∈ IGBlueprint.H, p.F (pt z) = (d.piece i).F (pt (α * z))) ∧
    (∀ τ, ∀ x > 0, p.u τ x = (d.piece i).u τ (α * x)) ∧ p.a = (d.piece i).a ∧ p.b = (d.piece i).b := by
  obtain ⟨i, hi⟩ := H.cover hp
  obtain ⟨α, h1, h2, -, h3, h4, h5⟩ := determined (goodWalls_chord (c := fun _ => W) H.good.1 (outwards H.good) _) hp (H.info i).2.1 hi.symm pole_notMem_half
  exact ⟨i, α, h1, h2, h3, h4, h5⟩

theorem times_iff (τ : Side) {t : ℝ} : t ∈ Tm d τ ↔ ∃ p, Pc W s p ∧ t ∈ Ioo (p.a τ) (p.b τ) := by
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact ⟨_, (H.info i).2.1, hi⟩
  · rintro ⟨p, hp, ht⟩
    obtain ⟨i, α, -, -, -, ha, hb⟩ := H.same hp
    exact mem_iUnion.2 ⟨i, show t ∈ Ioo ((d.piece i).a τ) ((d.piece i).b τ) by rw [← ha, ← hb]; exact ht⟩

theorem times_chord {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Tm d s.opp ↔ W.run t ∉ shore s := by
  rw [H.times_iff, chord_iff H.good ht]

theorem times_ray {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Tm d s ↔ (rayCurve s).run t ∉ W.trace := by
  rw [H.times_iff, ray_iff H.good ht]

/-- The length on a bank of any piece, in any chart. -/
theorem piece_len (hp : Pc W s p) (τ : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bankLen γ (chg γ hWin (localCoord p.F) h) τ B = M γ d τ (p.u τ '' B) ∧ MeasurableSet (p.u τ '' B) := by
  obtain ⟨i, α, hα, h1, h2, -, -⟩ := H.same hp
  obtain ⟨k1, k2⟩ := mul_set hα hB hm
  have e1 : p.u τ '' B = (d.piece i).u τ '' ((fun x => α * x) '' B) := by
    rw [image_image]; exact image_congr fun x hx => h2 τ x (hB hx)
  have e2 : chg γ hWin (localCoord p.F) h = S13R1.dl γ α (ob d.out i) := by
    rw [(H.info i).2.2, S13R1.dl, chg_comp γ (half_chart (H.info i).2.1).1 (conf_mul_half hα)]
    refine S13C0.chg_congr h fun z hz => ?_
    show localCoord p.F z = localCoord (d.piece i).F (α * z)
    exact congrArg value (h1 z hz)
  rw [e1, e2, (H.lenOK i).dil α hα τ B hB hm]
  refine ⟨((H.banks τ).image i k1 k2).symm, k2.image_of_continuousOn_injOn (((H.banks τ).cont i).mono k1) (((H.banks τ).mono i).injOn.mono k1)⟩

end Side1

end MoT.S13G
