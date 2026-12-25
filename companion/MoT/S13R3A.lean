import MoT.Sk13Def
import MoT.SrfGroup

/-!
# 13.R3, entries: two labelled chains with the same ordered chain of beads

A bijection of the entries, dilations of the fields, the same order; sums over the entries are permuted.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.Anc MoT.Sk13

/-- The entries which are present. -/
abbrev Ent {X : Type} (r : RawChain X) : Type := {n // (r n).isSome}

/-- **The same ordered chain of beads**: a bijection of the entries which keeps the order and changes the fields by dilations. -/
theorem entries {γ : ℝ} {r r' : RawChain HField} (h : plainBeads γ r = plainBeads γ r') :
    ∃ e : Ent r ≃ Ent r', (∀ m : Ent r, ∃ a : ℝ, 0 < a ∧ fieldAt r m = chg γ hWin (mulChart a) (fieldAt r' (e m))) ∧
      ∀ m m' : Ent r, lab r m < lab r m' ↔ lab r' (e m) < lab r' (e m') := by
  have hs : ∀ (u : RawChain HField) (m : ℕ), (u m).isSome ↔ (u.map (Bead.of γ) m).isSome := fun u m => by
    simp [RawChain.map]
  have hv : ∀ (u : RawChain HField) (m : ℕ) (hm : (u.map (Bead.of γ) m).isSome),
      ((u.map (Bead.of γ) m).get hm) = (lab u m, Bead.of γ (fieldAt u m)) := fun u m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs u m).2 hm)
    simp [RawChain.map, hg, lab, fieldAt]
  obtain ⟨e, h1, h2⟩ : SameChain (r.map (Bead.of γ)) (r'.map (Bead.of γ)) := Quotient.exact h
  refine ⟨(Equiv.subtypeEquivRight (hs r)).trans (e.trans (Equiv.subtypeEquivRight (hs r')).symm), fun m => ?_, fun m m' => ?_⟩
  · have h3 := h1 ⟨m.1, (hs r m.1).1 m.2⟩
    rw [hv r, hv r'] at h3
    obtain ⟨a, ha, h4⟩ := (DBead.mk_eq_iff γ _ _).1 h3.symm
    exact ⟨a, ha, congrArg Prod.fst h4⟩
  · have h3 := h2 ⟨m.1, (hs r m.1).1 m.2⟩ ⟨m'.1, (hs r m'.1).1 m'.2⟩
    rw [hv r, hv r', hv r, hv r'] at h3
    exact h3

/-- Sums over the entries. -/
theorem tsum_ent {X : Type} (r : RawChain X) (p : ℕ → Prop) (f : ℕ → ℝ≥0∞) :
    (∑' j, if (r j).isSome ∧ p j then f j else 0) = ∑' j : Ent r, if p j then f j else 0 := by
  rw [show (∑' j : Ent r, if p j then f j else 0) = _ from tsum_subtype {n | (r n).isSome} fun j => if p j then f j else 0]
  refine tsum_congr fun j => ?_
  by_cases h : (r j).isSome <;> simp [indicator, h]

variable {γ : ℝ}

/-- The area lives on the half-plane, for every field. -/
theorem area_univ (h : HField) : qArea γ h univ = qArea γ h H := by
  have hz : qArea γ h Hᶜ = 0 := by
    unfold qArea
    split_ifs with he
    · exact he.choose_spec.1
    · rfl
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  calc qArea γ h univ ≤ qArea γ h H + qArea γ h Hᶜ := by
        rw [← union_compl_self H]; exact measure_union_le _ _
    _ = qArea γ h H := by rw [hz, add_zero]

/-- The area of a bead does not depend on the chart. -/
theorem area_dil {h : HField} (hh : AreaReadings γ h) {a : ℝ} (ha : 0 < a) :
    qArea γ (chg γ hWin (mulChart a) h) univ = qArea γ h univ := by
  have hi : mulChart a '' H = H := by
    refine (conf_mul_half ha).maps.image_subset.antisymm fun z hz => ⟨((a⁻¹ : ℝ) : ℂ) * z, (conf_mul_half (inv_pos.2 ha)).maps hz, ?_⟩
    show (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_mul]
  rw [area_univ, area_univ h, hh.chart hWin _ (conf_mul_half ha) H subset_rfl hWin.isOpen.measurableSet, hi]

/-- The length of a bank does not depend on the chart. -/
theorem bank_dil {h : HField} (hh : LengthReadings γ h) {a : ℝ} (ha : 0 < a) (s : Side) :
    bankTotal γ (chg γ hWin (mulChart a) h) s = bankTotal γ h s := by
  have h0 : s.ray ⊆ {0}ᶜ := fun x hx => by
    rintro rfl
    simp [Side.ray] at hx
  have hi : (fun x : ℝ => a * x) '' s.ray = s.ray := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show 0 < s.sign * (a * y)
      rw [mul_left_comm]; exact mul_pos ha hy
    · intro hx
      refine ⟨a⁻¹ * x, ?_, by field_simp⟩
      show 0 < s.sign * (a⁻¹ * x)
      rw [mul_left_comm]; exact mul_pos (inv_pos.2 ha) hx
  have hm : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const_mul _)
  rw [bankTotal_eq, bankTotal_eq]
  refine (hh.chart _ (conf_mul_half ha) {0}ᶜ isOpen_compl_singleton (fun x => a * x) (fun x hx => ⟨mul_ne_zero ha.ne' hx, ?_⟩) _ h0 hm).trans
    (by rw [hi])
  rw [Complex.ofReal_mul]
  exact ((continuous_const.mul continuous_id).tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds

/-- The two chains have the same areas and lengths, entry by entry. -/
theorem same_data {r r' : RawChain HField} (h : plainBeads γ r = plainBeads γ r') (hr : RegChain γ r') :
    ∃ e : Ent r ≃ Ent r', (∀ m m' : Ent r, lab r m < lab r m' ↔ lab r' (e m) < lab r' (e m')) ∧
      (∀ m : Ent r, qArea γ (fieldAt r m) univ = qArea γ (fieldAt r' (e m)) univ) ∧
      ∀ (m : Ent r) (s : Side), bankTotal γ (fieldAt r m) s = bankTotal γ (fieldAt r' (e m)) s := by
  obtain ⟨e, h1, h2⟩ := entries h
  have hf : ∀ j : Ent r', ∃ l, r' j = some (l, fieldAt r' j) := fun j => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 j.2
    exact ⟨l, by simp [fieldAt, hg]⟩
  refine ⟨e, h2, fun m => ?_, fun m s => ?_⟩ <;> obtain ⟨a, ha, h3⟩ := h1 m <;> obtain ⟨l, hl⟩ := hf (e m) <;> rw [h3]
  · exact area_dil (hr.area _ _ _ hl).1 ha
  · exact bank_dil (hr.length _ _ _ hl).1 ha s

/-- Sums over the earlier entries. -/
theorem prefix_eq {r r' : RawChain HField} (e : Ent r ≃ Ent r') (h : ∀ m m' : Ent r, lab r m < lab r m' ↔ lab r' (e m) < lab r' (e m'))
    (F : HField → ℝ≥0∞) (hF : ∀ m : Ent r, F (fieldAt r m) = F (fieldAt r' (e m))) (i : Ent r) :
    (∑' j, if (r j).isSome ∧ lab r j < lab r i then F (fieldAt r j) else 0) =
      ∑' j, if (r' j).isSome ∧ lab r' j < lab r' (e i) then F (fieldAt r' j) else 0 := by
  rw [tsum_ent r (fun j => lab r j < lab r i) fun j => F (fieldAt r j), tsum_ent r' (fun j => lab r' j < lab r' (e i)) fun j => F (fieldAt r' j),
    ← e.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [hF j]
  exact if_congr (h j i) rfl rfl

/-- Sums over all entries. -/
theorem total_eq {r r' : RawChain HField} (e : Ent r ≃ Ent r') (F : HField → ℝ≥0∞)
    (hF : ∀ m : Ent r, F (fieldAt r m) = F (fieldAt r' (e m))) :
    (∑' j, if (r j).isSome then F (fieldAt r j) else 0) = ∑' j, if (r' j).isSome then F (fieldAt r' j) else 0 := by
  have h1 := tsum_ent r (fun _ => True) fun j => F (fieldAt r j)
  have h2 := tsum_ent r' (fun _ => True) fun j => F (fieldAt r' j)
  simp only [and_true, ite_true] at h1 h2
  rw [h1, h2, ← e.tsum_eq]
  exact tsum_congr hF

end MoT.S13R3
