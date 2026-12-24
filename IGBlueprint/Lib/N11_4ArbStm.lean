import IGBlueprint.Lib.N11_4ArvPcs
import IGBlueprint.Lib.N11_4RdnCore

/-!
# Node 11.4: the arrival comparison for chords whose path lies in the closed half plane

`ArrivalLocalStmtH`, `ArrivalStmtH`, `ArrivalAtH` are the words of `ArrivalLocalStmt`, `ArrivalStmt` (`N11_4Frames`) and `N11_4Arv.ArrivalAt` with one more
hypothesis on the chord, `x.P.trace ⊆ closure half` ("path_half"), which `ArrChord.OK` does not say. Where an arrival chord is built from a
stroke (`arr_ok_of_stroke`) the hypothesis holds: `path_half_of_stop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arb

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Arv

/-- `ArrivalLocalStmtH` at the shape `κ`. -/
def ArrivalAtH (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), Measurable alt ∧
        ∀ x : ArrChord, x.OK J κ r N₀ B₀ → x.P.trace ⊆ closure half →
          ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J κ) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              (J.box κ).X.longer.room A.alt.d r δ) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J κ) i) withRails

/-- **`ArrivalLocalStmt` for the chords with `x.P.trace ⊆ closure half`.** -/
def ArrivalLocalStmtH : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), Measurable alt ∧
        ∀ x : ArrChord, x.OK J κ r N₀ B₀ → x.P.trace ⊆ closure half →
          ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J κ) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              (J.box κ).X.longer.room A.alt.d r δ) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J κ) i) withRails

/-- **`ArrivalStmt` for the chords with `x.P.trace ⊆ closure half`.** -/
def ArrivalStmtH : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∀ x : ArrChord, x.OK J κ r N₀ B₀ → x.P.trace ⊆ closure half →
        ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧ A.before.d = x.zoomed J κ ∧
          (κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            (J.box κ).X.longer.room A.alt.d r δ)

theorem localH_of_at (h : ∀ κ, ArrivalAtH κ) : ArrivalLocalStmtH := fun J hJ κ hκ => h κ J hJ hκ

theorem localH_of_local (h : ArrivalLocalStmt) : ArrivalLocalStmtH := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, hm, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  exact ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, hm, fun x ok _ => hx x ok⟩

theorem atH_of_at {κ : Shape} (h : ArrivalAt κ) : ArrivalAtH κ := by
  intro J hJ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, hm, hx⟩ := h J hJ hκ hU r hr N₀ B₀
  exact ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, hm, fun x ok _ => hx x ok⟩

/-- As `arrival_of_local`. -/
theorem arrivalH_of_localH (h : ArrivalLocalStmtH) : ArrivalStmtH := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, -, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, fun x ok hp => ?_⟩
  obtain ⟨A, h1, h2, -, h3, -⟩ := hx x ok hp
  exact ⟨A, h1, h2, h3⟩

theorem trace_fromV {E : EndBox} (hE : E.valid) (z : Curve) : (E.fromV z).trace ⊆ z.trace := by
  have hz := N11_3Fin.run_cont z
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hE z
  have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hf : E.fromV z = N11_3Fin.seg z.run σ 1 := by
    unfold EndBox.fromV
    rw [c.toV]
    have h := N11_3Fin.seg_after (F := z.run) hz N11_3Fin.I0 N11_3Fin.I1 hσ
    rw [← N11_3Fin.seg_run z, show (0 : ℝ) + (1 - 0) * σ = σ by ring] at h
    exact h
  rw [hf, N11_3Fin.seg_trace hz hσ N11_3Fin.I1, uIcc_of_le hσ.2]
  exact image_mono (Icc_subset_Icc hσ.1 le_rfl)

/-- **The clause where a chord is built**: the hypotheses `hw` and `hstop` of `arr_ok_of_stroke` (with `P = strokePath φ c`) give it. -/
theorem path_half_of_stop {e : End} {d : ℝ} {X : ArcLabel} {w P : Curve} (hB : X.B.valid) (hw : Uses X e w)
    (hstop : zoomEnd e d P.rev = centralPart X e w) : P.trace ⊆ closure half := by
  have h1 : (centralPart X e w).trace ⊆ closure half := by
    have h2 : (centralPart X e w).trace ⊆ (e.outward w).trace := trace_fromV hB _
    rw [N11_4Rdn.trace_outward] at h2
    exact h2.trans hw.1.2.2
  intro p hp
  have h3 : dilationHomeo (Real.exp_pos (-(e.sign * d))).ne' p ∈ (zoomEnd e d P.rev).trace := by
    show _ ∈ (P.rev.map (dilationHomeo (Real.exp_pos (-(e.sign * d))).ne')).trace
    rw [N6_3Fin.map_trace_of (dilationHomeo (Real.exp_pos (-(e.sign * d))).ne').continuous, N14_1.trace_rev_eq]
    exact mem_image_of_mem _ hp
  rw [hstop] at h3
  have h4 := h1 h3
  have h5 : dilationHomeo (Real.exp_pos (-(e.sign * d))).ne' ⁻¹' half = half := by
    ext q; exact dilationHomeo_mem_half (Real.exp_pos _) q
  have h6 : p ∈ dilationHomeo (Real.exp_pos (-(e.sign * d))).ne' ⁻¹' closure half := h4
  rwa [Homeomorph.preimage_closure, h5] at h6

/-- The same with the box of a junction, as `arr_ok_of_stroke` has it. -/
theorem path_half_of_stroke {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {w P : Curve} (hw : Uses (J.box κ).X J.e w) {d : ℝ}
    (hstop : zoomEnd J.e d P.rev = centralPart (J.box κ).X J.e w) : P.trace ⊆ closure half := by
  have h : LabelBox (J.box κ).X J.e J.N J.H (J.box κ).F := by
    cases κ with
    | walk s => exact hJ.models.edgeBox _ s hκ
    | redraw => exact hJ.models.midBox _
    | free => exact hJ.models.midBox _
  exact path_half_of_stop (h.box ▸ h.valid.1) hw hstop

end Lib.N11_4Arb
end IGBlueprint
