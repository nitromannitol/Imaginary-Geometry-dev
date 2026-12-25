import MoT.S13VG
import MoT.S13VH
import MoT.S12E2

/-!
# 13.V, part I: two good chains with the same sides are the same chain (deterministic part of 13.V2)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ : ℝ} {R : Measure ℂ → HField} {r r' : RawChain (Dec hWin 1)}

/-- The dichotomy of the lengths of a bead: the chord and both rays are infinite, or all are finite. -/
def TotalOK (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop := ∀ i, (r i).isSome →
  (seamLen γ d i = ⊤ ∧ ∀ s, bankTotal γ (fld r i) s = ⊤) ∨ (seamLen γ d i < ⊤ ∧ ∀ s, bankTotal γ (fld r i) s < ⊤)

/-- What almost every cut chain has. -/
structure Fit (γ : ℝ) (R : Measure ℂ → HField) (r : RawChain (Dec hWin 1)) : Prop where
  chords : Chords r
  rem : ∀ i, (r i).isSome → LocRemHomeo H (crv r i).finiteTrace
  bead : ∀ i, (r i).isSome → BeadOK γ R (fld r i)
  cut : ∃ d, IsCut γ r d
  all : AllMatch γ r
  total : ∀ d, IsCut γ r d → TotalOK γ r d

/-- The same beads in the same order. -/
theorem beads_eq (E : Occ r ≃ Occ r') (h1 : ∀ i : Occ r, DBead.mk γ (fld r i.1, fun _ : Fin 1 => crv r i.1) = DBead.mk γ (fld r' (E i).1, fun _ => crv r' (E i).1))
    (h2 : ∀ i j, lab r i.1 < lab r j.1 ↔ lab r' (E i).1 < lab r' (E j).1) : beads γ r = beads γ r' := by
  have hs : ∀ (u : RawChain (Dec hWin 1)) (m : ℕ), (u.map (DBead.mk γ) m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hv : ∀ (u : RawChain (Dec hWin 1)) (m : ℕ) (hm : (u.map (DBead.mk γ) m).isSome),
      (u.map (DBead.mk γ) m).get hm = (lab u m, DBead.mk γ (fld u m, fun _ => crv u m)) := fun u m hm => by
    obtain ⟨l, e⟩ := bead_eq ((hs u m).1 hm)
    have e2 : u.map (DBead.mk γ) m = some (l, DBead.mk γ (fld u m, fun _ => crv u m)) := by
      show (u m).map _ = _; rw [e]; rfl
    have e3 : lab u m = l := by unfold lab; rw [e]; rfl
    rw [e3]; exact Option.get_of_eq_some _ e2
  refine Quotient.sound ⟨(Equiv.subtypeEquivRight (hs r)).trans (E.trans (Equiv.subtypeEquivRight (hs r')).symm), fun m => ?_, fun m m' => ?_⟩
  · rw [hv, hv]; exact h1 ⟨m.1, (hs _ _).1 m.2⟩
  · rw [hv, hv, hv, hv]; exact h2 ⟨m.1, (hs _ _).1 m.2⟩ ⟨m'.1, (hs _ _).1 m'.2⟩

/-- The side of a good chain is the chain of any list. -/
theorem side_eq (hg : Chords r) (hall : AllMatch γ r) {d : Side → CutData} (hd : IsCut γ r d) (s : Side) : sector γ (sideOf s) r = plainBeads γ (d s).out := by
  refine (sector_chain (labelled (seamed' hg hall hd)) (sideOf s) fun j l h c e => ?_).2 _ (hd s)
  have hc := (hg j (by rw [e]; rfl)).1
  have e' : crv r j = c 0 := congrFun (crv_eq e) 0
  rw [e'] at hc
  exact goodWalls_chord hc.1 (S13C1.outwards hc) _

/-- **Two good chains with the same sides are the same chain** (`18-cyclic.tex` 222 to 240): the beads correspond, because they are the components of one
open set of lengths, and in each bead 12.E2 applies. -/
theorem determine (hγ : γ ∈ Ioo 0 2) (hr : Fit γ R r) (hr' : Fit γ R r') (h : Sk13.sides γ r = Sk13.sides γ r') : beads γ r = beads γ r' := by
  obtain ⟨d, hd⟩ := hr.cut
  obtain ⟨d', hd'⟩ := hr'.cut
  have hs : ∀ s, plainBeads γ (d s).out = plainBeads γ (d' s).out := fun s => by
    rw [← side_eq hr.chords hr.all hd, ← side_eq hr'.chords hr'.all hd']
    cases s
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  choose α hα φ hφ using fun s => exists_twin (hs s)
  let d1 : Side → CutData := fun s => redo γ (d s) (α s)
  have hd1 : IsCut γ r d1 := fun s => redo_of (hd s) (hα s)
  obtain ⟨E, hE, hidx⟩ := beads_match (seamed' hr.chords hr.all hd1) (seamed' hr'.chords hr'.all hd') (φ := φ) hφ
  refine beads_eq E (fun i => ?_) hE
  have hx := weldable hr.chords hr.all hd1 i.2 (hr.bead _ i.2) (hr.total d1 hd1 _ i.2)
  have hy := weldable hr'.chords hr'.all hd' (E i).2 (hr'.bead _ (E i).2) (hr'.total d' hd' _ (E i).2)
  have hxy : (weldOf γ r d1 i.1).sides γ = (weldOf γ r' d' (E i).1).sides γ := by
    rw [(weld_chain hx).2.1 (fun s => sub (d1 s) i.1) fun s => sub_of (hd1 s) i.2,
      (weld_chain hy).2.1 (fun s => sub (d' s) (E i).1) fun s => sub_of (hd' s) (E i).2]
    exact Prod.ext (sub_twin (hφ .left) fun m => hidx .left m i) (sub_twin (hφ .right) fun m => hidx .right m i)
  obtain ⟨a, ⟨ha, e⟩, -⟩ := S12E2.rigid hγ R _ _ hx hy (hr.rem _ i.2) hxy
  have := Weld.dilate_bead γ ha (weldOf γ r d1 i.1)
  rw [← e] at this
  exact this.symm

end MoT.S13V
