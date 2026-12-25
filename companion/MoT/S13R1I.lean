import MoT.S13R1G
import MoT.S13R1H

/-!
# 13.R2, part I: a cut which matches in one presentation matches in the other (deterministic)

`matches_back`: if the list `d`, read in `r'` (`moveCut`), matches, and `r` is regular, then `d` matches in `r`. The output fields are the same, the common
wall of the two sides has one clock in each bead, and length and area of a bead follow the dilations (`len_all`, `area_all`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk13 MoT.S16RB
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

variable {γ : ℝ} {r r' : RawChain (Dec hWin 1)}

/-- The list of both sides in the other presentation. -/
def moveSides (K : Lk γ r r') (d : Side → CutData) (s : Side) : CutData := moveCut K (sideOf s) (d s)

theorem isCut_move (K : Lk γ r r') {d : Side → CutData} (hd : IsCut γ r d) : IsCut γ r' (moveSides K d) := fun s => moveCut_of K (hd s)

theorem real_image {a : ℝ} (ha : 0 < a) (T : Region) : realPt ⁻¹' T = (fun x => a * x) '' (realPt ⁻¹' (mul (a : ℂ)⁻¹ '' T)) := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  ext x
  constructor
  · intro hx
    refine ⟨a⁻¹ * x, ⟨realPt x, hx, ?_⟩, mul_inv_cancel_left₀ ha.ne' x⟩
    rw [← Complex.ofReal_inv]; exact mul_real _ _
  · rintro ⟨y, ⟨z, hz, e⟩, rfl⟩
    show realPt (a * y) ∈ T
    rw [← mul_real, ← e, mul_inv_right h0]; exact hz

theorem pt_image {a : ℝ} (ha : 0 < a) (T : Region) : pt ⁻¹' T = (fun x => (a : ℂ) * x) '' (pt ⁻¹' (mul (a : ℂ)⁻¹ '' T)) := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  ext x
  constructor
  · exact fun hx => ⟨(a : ℂ)⁻¹ * x, ⟨pt x, hx, mul_pt _ _⟩, mul_inv_cancel_left₀ h0 x⟩
  · rintro ⟨y, ⟨z, hz, e⟩, rfl⟩
    show pt ((a : ℂ) * y) ∈ T
    rw [← mul_pt, ← e, mul_inv_right h0]; exact hz

theorem outer_image {a : ℝ} (ha : 0 < a) (F : SphereMap) (s : Side) (B : Set ℝ) :
    outerImage F s B = (fun x => a * x) '' outerImage (mul (a : ℂ)⁻¹ ∘ F) s B := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  ext v
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨a⁻¹ * v, ⟨x, hx, ?_⟩, mul_inv_cancel_left₀ ha.ne' v⟩
    show mul (a : ℂ)⁻¹ (F _) = _
    rw [e, ← Complex.ofReal_inv]; exact mul_real _ _
  · rintro ⟨w, ⟨x, hx, e⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    show F (realPt (s.sign * x)) = realPt (a * w)
    rw [← mul_real a w, ← e]
    exact (mul_inv_right h0 _).symm

theorem coord_image {a : ℝ} (ha : 0 < a) (F : SphereMap) (B : Set ℂ) :
    localCoord F '' B = (fun x => (a : ℂ) * x) '' (localCoord (mul (a : ℂ)⁻¹ ∘ F) '' B) := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  rw [image_image]
  refine image_congr fun z _ => ?_
  rw [localCoord_mul, mul_inv_cancel_left₀ h0]

theorem forget_some {i : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (e : r i = some (l, h, c)) : forget r i = some (l, h) := by
  simp [forget, RawChain.map, e]

/-- **The transfer of `Matches`.** -/
theorem matches_back (K : Lk γ r r') (hr : RegChain γ (forget r)) {d : Side → CutData} (hd : IsCut γ r d) (M : Matches γ r' (moveSides K d)) :
    Matches γ r d := by
  have hocc := fun {s : Side} {m : ℕ} => occ_of (m := m) (hd s)
  have hat : ∀ {i l h c} (e : r i = some (l, h, c)) (hi : (r i).isSome), ∃ l', r' (K.e ⟨i, hi⟩).1 =
      some (l', dl γ (K.a ⟨i, hi⟩) h, fun j => (c j).map (mul (K.a ⟨i, hi⟩ : ℂ)⁻¹)) := fun e hi => K.obj ⟨_, hi⟩ _ _ e
  have htr : ∀ (a : ℝ), 0 < a → ∀ c : Curve, (c.map (mul (a : ℂ)⁻¹)).trace = mul (a : ℂ)⁻¹ '' c.trace := fun a ha c => (tm_moved ha c).trace
  refine ⟨⟨M.seam.1, M.seam.2.1, fun m m' x y hm hm' hx hy => ?_⟩, fun s m l' g hg l h c hi B hB hm => ?_, fun i l h c hi => ?_,
    fun s m l' g hg l h c hi B hB hm => ?_, fun i l h c hi => ?_, M.diffuse⟩
  · refine Iff.trans ?_ (M.seam.2.2 m m' x y hm hm' hx hy)
    have h1 := hocc (s := .left) hm
    have h2 := hocc (s := .right) hm'
    show _ ↔ (moveCut K (sideOf .left) (d .left)).idx m = (moveCut K (sideOf .right) (d .right)).idx m' ∧
      ((moveCut K (sideOf .left) (d .left)).piece m).u .right x = ((moveCut K (sideOf .right) (d .right)).piece m').u .left y
    rw [moveCut_idx K h1, moveCut_idx K h2, moveCut_piece K h1, moveCut_piece K h2]
    have w : ∀ c : Fin 1 → Curve, walls (sideOf .left) c .right = c 0 ∧ walls (sideOf .right) c .left = c 0 := fun c => ⟨rfl, rfl⟩
    show _ ↔ _ ∧ tm _ (walls (sideOf .left) _ .right) _ = tm _ (walls (sideOf .right) _ .left) _
    rw [(w _).1, (w _).2]
    constructor
    · rintro ⟨e1, e2⟩
      refine ⟨by simp only [e1], ?_⟩
      simp only [e1, e2]
    · rintro ⟨e1, e2⟩
      have e3 : (d .left).idx m = (d .right).idx m' := congrArg Subtype.val (K.e.injective (Subtype.ext e1))
      refine ⟨e3, ?_⟩
      simp only [e3] at e2
      exact (tm _ _).injective e2
  · have ho : (r ((d s).idx m)).isSome := by rw [hi]; rfl
    obtain ⟨l'', e⟩ := hat hi ho
    have h1 := M.outer s m l' g hg l'' _ _ (by show r' ((moveCut K _ (d s)).idx m) = _; rw [moveCut_idx K ho]; exact e) B hB hm
    rw [show (moveSides K d s).piece m = _ from moveCut_piece K ho] at h1
    rw [h1, len_all (hr.length _ _ _ (forget_some hi)).1 (K.pos _), outer_image (K.pos ⟨_, ho⟩) ((d s).piece m).F s B]
    rfl
  · have ho : (r i).isSome := by rw [hi]; rfl
    obtain ⟨l'', e⟩ := hat hi ho
    have h1 := (M.contact _ _ _ _ e).2
    have hL := (hr.length _ _ _ (forget_some hi)).1
    refine ⟨hL.limit, ?_⟩
    rw [len_all hL (K.pos _)] at h1
    show qLen γ h (realPt ⁻¹' (c 0).trace) = 0
    rw [real_image (K.pos ⟨i, ho⟩), ← htr _ (K.pos _)]
    exact h1
  · have ho : (r ((d s).idx m)).isSome := by rw [hi]; rfl
    obtain ⟨l'', e⟩ := hat hi ho
    have h1 := M.area s m l' g hg l'' _ _ (by show r' ((moveCut K _ (d s)).idx m) = _; rw [moveCut_idx K ho]; exact e) B hB hm
    rw [show (moveSides K d s).piece m = _ from moveCut_piece K ho] at h1
    rw [h1, area_all (hr.area _ _ _ (forget_some hi)).1 (K.pos _), coord_image (K.pos ⟨_, ho⟩) ((d s).piece m).F B]
    rfl
  · have ho : (r i).isSome := by rw [hi]; rfl
    obtain ⟨l'', e⟩ := hat hi ho
    have h1 := (M.lost _ _ _ _ e).2
    have hL := (hr.area _ _ _ (forget_some hi)).1
    refine ⟨hL.limit, ?_⟩
    rw [area_all hL (K.pos _)] at h1
    show qArea γ h (pt ⁻¹' (c 0).trace) = 0
    rw [pt_image (K.pos ⟨i, ho⟩), ← htr _ (K.pos _)]
    exact h1

/-- **13.R2 for one sample.** -/
theorem cut_congr (h : beads γ r = beads γ r') (hr : RegChain γ (forget r)) (H : (∃ d, IsCut γ r' d) ∧ ∀ d, IsCut γ r' d → Matches γ r' d) :
    (∃ d, IsCut γ r d) ∧ ∀ d, IsCut γ r d → Matches γ r d := by
  obtain ⟨K⟩ := exists_lk h
  obtain ⟨K'⟩ := exists_lk h.symm
  obtain ⟨⟨d', hd'⟩, H⟩ := H
  exact ⟨⟨_, isCut_move K' hd'⟩, fun d hd => matches_back K hr hd (H _ (isCut_move K hd))⟩

end MoT.S13R1
