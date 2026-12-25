import MoT.S13VE
import MoT.S12E1E
import MoT.S12E1F

/-!
# 13.V, part F: other charts of the pieces; every bead of a matched cut is a configuration of 12.2

`redo γ e α`: the list `e` with the chart of the piece `m` multiplied by `α m`. `weldOf γ r d i`: the bead `i` with its length on the two rays and on the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d d' : Side → CutData} {s : Side} {i : ℕ}

/-! ## Other charts -/

/-- The list `e` with other charts of the pieces. -/
def redo (γ : ℝ) (e : CutData) (α : ℕ → ℝ) : CutData where
  idx := e.idx
  piece m := dil (α m) (e.piece m)
  out m := (e.out m).map fun p => (p.1, chg γ hWin (mulChart (α m)) p.2)

theorem redo_isSome (e : CutData) (α : ℕ → ℝ) (m : ℕ) : ((redo γ e α).out m).isSome = (e.out m).isSome := by simp [redo]

theorem redo_lab (e : CutData) (α : ℕ → ℝ) (m : ℕ) : lab (redo γ e α).out m = lab e.out m := by
  unfold lab redo; simp only [Option.map_map]; rfl

theorem redo_field (e : CutData) (α : ℕ → ℝ) {m : ℕ} (hm : (e.out m).isSome) :
    fieldAt (redo γ e α).out m = chg γ hWin (mulChart (α m)) (fieldAt e.out m) := by
  obtain ⟨l, h⟩ := some_eq hm
  exact fieldAt_eq (l := l) (by simp only [redo]; rw [h]; rfl)

theorem one_curve (c : Fin 1 → Curve) : (fun _ : Fin 1 => c 0) = c := funext fun j => by rw [Subsingleton.elim j 0]

/-- It is a list of the same pieces. -/
theorem redo_of {e : CutData} (h : e.Of γ half (walls (sideOf s)) r) {α : ℕ → ℝ} (hα : ∀ m, 0 < α m) :
    (redo γ e α).Of γ half (walls (sideOf s)) r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun m l' g hg => ?_, fun m m' hm hm' => ?_, fun i l h c e1 p hp => ?_, fun m m' hm hm' => ?_⟩
  · simp only [redo, Option.map_eq_some_iff] at hg
    obtain ⟨⟨l0, g0⟩, e0, e1⟩ := hg
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    obtain ⟨l, h, c, e2, hp, rfl⟩ := h1 m l0 g0 e0
    have hp' : PieceOf ⟨0, c 0, 0, 0⟩ s (e.piece m) := by
      show IsPiece half (walls (sideOf s) fun _ : Fin 1 => c 0) _; rw [one_curve]; exact hp
    refine ⟨l, h, c, e2, ?_, (field_dil (hα m) hp' h).symm⟩
    have := piece_dil (hα m) hp'
    change IsPiece half (walls (sideOf s) fun _ : Fin 1 => c 0) _ at this
    rwa [one_curve] at this
  · rw [redo_isSome] at hm hm'; exact h2 m m' hm hm'
  · obtain ⟨m, hm, h5⟩ := h3 i l h c e1 p hp
    exact ⟨m, by rwa [redo_isSome], h5⟩
  · rw [redo_isSome] at hm hm'; rw [redo_lab, redo_lab]; exact h4 m m' hm hm'

/-- The length on the chord does not depend on the list of one side, so on none. -/
theorem lenOf_congr (hS : Seamed γ r d) (hS' : Seamed γ r d') (hi : (r i).isSome) (t : Side) (h : d t = d' t) : lenOf γ r d i = lenOf γ r d' i := by
  unfold lenOf
  rw [time_side hS hi t, time_side hS' hi t, h]

/-! ## The configuration of a bead -/

/-- The field of the bead `i`. -/
def fld (r : RawChain (Dec hWin 1)) (i : ℕ) : HField := fieldAt (forget r) i

theorem bead_eq (hi : (r i).isSome) : ∃ l, r i = some (l, fld r i, fun _ => crv r i) := by
  obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
  refine ⟨l, ?_⟩
  rw [crv_eq e, e]; simp [fld, fieldAt, forget, RawChain.map, e]

/-- The bead `i` as a configuration of 12.2. -/
def weldOf (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) (i : ℕ) : Weld :=
  ⟨fld r i, crv r i, qLen γ (fld r i), (lenOf γ r d i).comap pt⟩

/-- What is used of a bead, besides the matching. -/
structure BeadOK (γ : ℝ) (R : Measure ℂ → HField) (h : HField) : Prop where
  area : AreaReadings γ h
  length : LengthReadings γ h
  fin : ∀ s x, bankLen γ h s (Ioc 0 x) < ⊤
  recover : ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h

theorem raySet_eq (s : Side) (B : Set ℝ) : raySet s B = (fun x => s.sign * x) ⁻¹' B := by
  have h : ∀ x : ℝ, s.sign * (s.sign * x) = x := fun x => by cases s <;> simp [Side.sign]
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; show s.sign * (s.sign * y) ∈ B; rwa [h]
  · intro hx; exact ⟨_, hx, h x⟩

theorem bankLen_ray (h : HField) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) : bankLen γ h s B = qLen γ h (raySet s B) := by
  unfold bankLen
  rw [Measure.restrict_apply hm, inter_eq_left.2 hB, Measure.map_apply (measurable_const_mul _) hm, raySet_eq]

theorem bankTotal_ray (h : HField) (s : Side) : bankTotal γ h s = qLen γ h (raySet s (Ioi 0)) := by
  rw [← bankLen_ray h s Subset.rfl measurableSet_Ioi, bankTotal, bankLen_restrict, Measure.restrict_apply_univ, Measure.restrict_apply_self]

section

variable (hS : Seamed γ r d) (hi : (r i).isSome)
include hS hi

theorem lenOf_pole : lenOf γ r d i {pole} = 0 := (arc hS hi).atom pole

theorem seam_apply (A : Set Sph) : (weldOf γ r d i).seam (pt ⁻¹' A) = lenOf γ r d i A := by
  show (lenOf γ r d i).comap pt _ = _
  rw [emb_pt.comap_apply, image_preimage_eq_inter_range]
  refine le_antisymm (measure_mono inter_subset_left) ((measure_mono (t := A ∩ range pt ∪ {pole}) fun z hz => ?_).trans
    ((measure_union_le _ _).trans (by rw [lenOf_pole hS hi, add_zero])))
  by_cases hp : z = pole
  · exact Or.inr hp
  · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    exact Or.inl ⟨hz, w, rfl⟩

theorem lenOf_univ : lenOf γ r d i univ = seamLen γ d i := by
  rw [seamLen_eq hS, lenOf, Measure.map_apply (cont_run _).measurable MeasurableSet.univ, preimage_univ]

/-- Mass of the chord off a set of times. -/
theorem lenOf_null {A : Set Sph} (hA : MeasurableSet A) (s : Side) (h : ∀ t ∈ Ioo (0 : ℝ) 1, (crv r i).run t ∈ A → t ∉ Off s (crv r i)) :
    lenOf γ r d i A = 0 := by
  rw [lenOf, Measure.map_apply (cont_run _).measurable hA, time_side hS hi s]
  refine measure_mono_null (t := (Ioo 0 1)ᶜ ∪ (Off s (crv r i))ᶜ) (fun t ht => ?_)
    (measure_union_null (beadTime_out (hS.list s) i) (beadTime_contacts (hS.list s) hi))
  by_cases h' : t ∈ Ioo (0 : ℝ) 1
  exacts [Or.inr (h t h' ht), Or.inl h']

theorem lenOf_real : lenOf γ r d i (range realPt) = 0 := by
  have hm : ∀ s : Side, MeasurableSet (shore s) := fun s => isClosed_closure.measurableSet
  have h : ∀ s : Side, lenOf γ r d i (shore s) = 0 := fun s => lenOf_null hS hi (hm s) s fun t _ h h' => h'.2 h
  refine measure_mono_null ?_ (measure_union_null (h .left) (h .right))
  rintro _ ⟨x, rfl⟩
  have key : ∀ s : Side, 0 ≤ s.sign * x → realPt x ∈ shore s := fun s h => by
    rcases h.eq_or_lt with h | h
    · have : x = 0 := (mul_eq_zero.1 h.symm).resolve_left (Lib.N4_5G.sign_ne s)
      rw [this]; exact Lib.N14_1.zero_mem_closure_ray s
    · exact subset_closure ⟨x, h, rfl⟩
  rcases le_total 0 x with h | h
  · exact Or.inr (key .right (by simpa [Side.sign] using h))
  · exact Or.inl (key .left (by simpa [Side.sign] using h))

end

/-- The bank of a piece on the chord is the restriction of the length on the chord. -/
theorem bank_inner (hS : Seamed γ r d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hBm : MeasurableSet B) :
    bankLen γ (fieldAt (d s).out m) s.opp B =
      lenOf γ r d ((d s).idx m) ((crv r ((d s).idx m)).run '' (((d s).piece m).u s.opp '' B)) := by
  obtain ⟨hi, hp⟩ := (hS.list s).piece m hm
  obtain ⟨h0, h1, h2⟩ := times hp s.opp
  have hu := runs_in hp
  have hA : MeasurableSet (((d s).piece m).u s.opp '' B) := hBm.image_of_continuousOn_injOn (hu.2.2.2.1.mono hB) (hu.2.2.2.2.1.injOn.mono hB)
  have hsub : ((d s).piece m).u s.opp '' B ⊆ Ioo (((d s).piece m).a s.opp) (((d s).piece m).b s.opp) := by
    rintro _ ⟨x, hx, rfl⟩; exact u_mem hp (hB hx)
  rw [lenOf_image hS hi hA (hsub.trans (Ioo_subset_Ioo h0 h2)) s, beadTime_apply (hS.list s) hA, tsum_eq_single m fun j hj => ?_]
  · rw [ite_eq_left ⟨hm, rfl⟩, bankTime_apply hp hA]
    congr 1; ext x; constructor
    · exact fun hx => ⟨hB hx, x, hx, rfl⟩
    · rintro ⟨hx, y, hy, e⟩; exact hu.2.2.2.2.1.injOn (hB hy) hx e ▸ hy
  · by_cases h : ((d s).out j).isSome ∧ (d s).idx j = (d s).idx m
    · rw [ite_eq_left h]
      have hq := ((hS.list s).piece j h.1).2
      refine bankTime_compl hq hA (disjoint_left.2 fun t ht ht' => hj ?_)
      rw [h.2] at hq
      exact (hS.list s).inj j m h.1 hm h.2 (overlap ((hS.list s).good _ hi).1 hq hp ht' (hsub ht))
    · rw [ite_eq_right h]

end MoT.S13V
