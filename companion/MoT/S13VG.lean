import MoT.S13VF

/-!
# 13.V, part G: every bead of a matched cut is `Weldable`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ : ℝ} {R : Measure ℂ → HField} {r : RawChain (Dec hWin 1)} {d : Side → CutData} {s : Side} {i : ℕ}

/-- The chords of the chain are good. -/
def Chords (r : RawChain (Dec hWin 1)) : Prop := ∀ i, (r i).isSome → Good (crv r i) ∧ volume (crv r i).realTrace = 0

/-- The field of a listed piece is the field of its bead in its chart. -/
theorem field_piece {e : CutData} (h : e.Of γ half (walls (sideOf s)) r) {m : ℕ} (hm : (e.out m).isSome) :
    fieldAt e.out m = chg γ hWin (localCoord (e.piece m).F) (fld r (e.idx m)) := by
  obtain ⟨l', e1⟩ := some_eq hm
  obtain ⟨l, h, c, e2, -, e3⟩ := h.1 m l' _ e1
  rw [e3]; congr 1
  simp [fld, fieldAt, forget, RawChain.map, e2]

/-- Every piece of a bead is, with its own chart, in the list of some cut; the list of the other side is kept. -/
theorem rechart (hg : Chords r) (h : IsCut γ r d) (hi : (r i).isSome) {p : Piece} (hp : PieceOn (crv r i) s p) :
    ∃ d', IsCut γ r d' ∧ d s.opp = d' s.opp ∧ ∃ m, ((d' s).out m).isSome ∧ (d' s).idx m = i ∧
      (∀ t : ℝ, ((d' s).piece m).F (realPt t) = p.F (realPt t)) ∧ fieldAt (d' s).out m = chg γ hWin (localCoord p.F) (fld r i) := by
  have hL := listed hg (h s)
  obtain ⟨m, hm, rfl, hU⟩ := hL.all i hi p hp
  have hc := (hg _ hi).1
  have hq := (hL.piece m hm).2
  obtain ⟨α, hα, h1, h2, -⟩ := determined (goodWalls_chord (c := fun _ => crv r ((d s).idx m)) hc.1 (S13C1.outwards hc) _) hp hq hU.symm
    S13C1.pole_notMem_half
  have hs : s.opp ≠ s := by cases s <;> simp [Side.opp]
  refine ⟨Function.update d s (redo γ (d s) fun _ => α), fun t => ?_, by rw [Function.update_of_ne hs], m, ?_⟩
  · by_cases ht : t = s
    · subst ht; rw [Function.update_self]; exact redo_of (h t) fun _ => hα
    · rw [Function.update_of_ne ht]; exact h t
  rw [Function.update_self]
  refine ⟨by rwa [redo_isSome], rfl, fun t => ?_, ?_⟩
  · show ((d s).piece m).F (dilation α (realPt t)) = _
    rw [dil_real, h2]
  · rw [redo_field _ _ hm, field_piece (h s) hm]
    have hq' : PieceOf ⟨0, crv r ((d s).idx m), 0, 0⟩ s ((d s).piece m) := hq
    rw [← field_dil hα hq']
    exact chg_congr _ fun z hz => congrArg value (h1 z hz).symm

theorem outer_set (F : SphereMap) (s : Side) (B : Set ℝ) : {v : ℝ | (v : ℂ) ∈ bankImage F s B} = outerImage F s B := by
  ext v
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, e⟩; exact ⟨x, hx, e⟩
  · rintro ⟨x, hx, e⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, e⟩

/-- All cuts of the chain match. -/
def AllMatch (γ : ℝ) (r : RawChain (Dec hWin 1)) : Prop := ∀ d, IsCut γ r d → Matches γ r d

theorem seamed' (hg : Chords r) (hall : AllMatch γ r) (h : IsCut γ r d) : Seamed γ r d :=
  seamed hg h (Sk13.Matches.seamOK (hall d h))

/-- **Every bead of a matched cut is a configuration of 12.2.** -/
theorem weldable (hg : Chords r) (hall : AllMatch γ r) (h : IsCut γ r d) (hi : (r i).isSome) (hB : BeadOK γ R (fld r i))
    (hT : (seamLen γ d i = ⊤ ∧ ∀ s, bankTotal γ (fld r i) s = ⊤) ∨ (seamLen γ d i < ⊤ ∧ ∀ s, bankTotal γ (fld r i) s < ⊤)) :
    Weldable γ R (weldOf γ r d i) := by
  have hS := seamed' hg hall h
  have hc := (hg i hi).1
  have hA := arc hS hi
  obtain ⟨l, el⟩ := bead_eq hi
  have huniv : (weldOf γ r d i).seam univ = seamLen γ d i := by
    rw [← lenOf_univ hS hi, ← seam_apply hS hi, preimage_univ]
  -- lengths of the banks of any piece
  have hin : ∀ (s : Side) (p : Piece), PieceOn (crv r i) s p → ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bankLen γ (chg γ hWin (localCoord p.F) (fld r i)) s.opp B = (weldOf γ r d i).seam (bankImage p.F s.opp B) := by
    intro s p hp B hB1 hB2
    obtain ⟨d', h', e, m, hm, rfl, hF, hf⟩ := rechart hg h hi hp
    have hS' := seamed' hg hall h'
    rw [← hf, bank_inner hS' s hm hB1 hB2, bankImage, seam_apply hS hi, lenOf_congr hS hS' hi s.opp e]
    congr 1
    have hq := ((hS'.list s).piece m hm).2
    rw [raySet, image_image, image_image, image_image]
    exact image_congr fun x hx => by rw [← (runs_in hq).2.2.2.2.2.2 x (hB1 hx), hF]
  exact
    { simple := hc.1
      chord := hc.2
      order := S13C1.outwards hc
      pieces := fun U hU => by
        obtain ⟨s, ⟨p, hp, e⟩, -⟩ := S13C1.comp_side hc hU
        exact ⟨s, p, hp, e⟩
      area := hB.area.chart
      recover := hB.recover
      null := ((hall d h).lost i l _ _ el).2
      seam_on := by
        rw [show (pt ⁻¹' (weldOf γ r d i).c.openTrace)ᶜ = pt ⁻¹' ((crv r i).openTrace)ᶜ from rfl, seam_apply hS hi]
        exact lenOf_null hS hi (meas_run hc.1 measurableSet_Ioo Subset.rfl).compl .left fun t ht h1 _ => h1 ⟨t, ht, rfl⟩
      seam_atom := fun z => by
        have : ({z} : Set ℂ) = pt ⁻¹' {pt z} := by ext w; exact ⟨fun e => congrArg pt e, fun e => OnePoint.coe_injective e⟩
        rw [this, seam_apply hS hi]; exact hA.atom _
      seam_pos := fun t u h0 h1 h2 => by rw [seam_apply hS hi]; exact hA.pos t u h0 h1 h2
      seam_fin := fun u hu => by rw [seam_apply hS hi]; exact hA.fin u hu
      ray_zero := by
        have := hB.length.limit.1
        rwa [compl_compl] at this
      ray_diffuse := hB.length.diffuse
      ray_fin := fun s a => by
        have := hB.fin s a
        rwa [bankLen_ray _ s (fun x hx => hx.1) measurableSet_Ioc] at this
      total := by
        rw [huniv]
        simp only [bankTotal_ray] at hT
        exact hT
      contact_ray := ((hall d h).contact i l _ _ el).2
      contact_seam := by
        have : {z : ℂ | z.im = 0} = pt ⁻¹' range realPt := by
          ext z; constructor
          · intro hz; exact ⟨z.re, congrArg pt (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (show z.im = 0 from hz).symm))⟩
          · rintro ⟨x, e⟩; show z.im = 0; rw [← OnePoint.coe_injective e]; exact Complex.ofReal_im x
        rw [this, seam_apply hS hi]; exact lenOf_real hS hi
      outer := fun s p hp B hB1 hB2 => by
        obtain ⟨d', h', -, m, hm, e1, hF, hf⟩ := rechart hg h hi hp
        obtain ⟨l', e2⟩ := some_eq hm
        show bankLen γ (chg γ hWin (localCoord p.F) (fld r i)) s B = qLen γ (fld r i) _
        rw [← hf, (hall d' h').outer s m l' _ e2 l _ _ (e1.symm ▸ el) B hB1 hB2, outer_set]
        have e3 : outerImage ((d' s).piece m).F s B = outerImage p.F s B := by
          ext v; exact exists_congr fun x => and_congr_right fun _ => by rw [hF]
        rw [e3]; exact congrArg (fun j => qLen γ (fld r j) (outerImage p.F s B)) e1
      inner := fun s p hp => hin s p hp }

end MoT.S13V
