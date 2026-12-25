import MoT.S13P1A

/-!
# 13.P1, part E: the two banks together

`RayReg.congr`: what is known of one bank depends only on the chain of surfaces. `Base.good`: such a chain has a normal form (13.R1). `regular`:
the areas and both banks give a regular chain with infinite banks, and a thin chain for a thin weight.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk13
open scoped NNReal ENNReal Real Classical

namespace MoT.S13P1

open MoT.S13R3 (Ent entries prefix_eq total_eq)

variable {γ w : ℝ} {s : Side} {r r' : RawChain HField} {h : HField}

theorem field_some {i : ℕ} {l : ℝ} (e : r i = some (l, h)) : fieldAt r i = h := by simp [fieldAt, e]

theorem some_field {i : ℕ} (hi : (r i).isSome) : r i = some (lab r i, fieldAt r i) := by
  obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
  simp [fieldAt, lab, e]

theorem ray_dil (s : Side) {a : ℝ} (ha : 0 < a) : (fun x => a * x) '' s.ray = s.ray := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    show 0 < s.sign * (a * y)
    rw [mul_left_comm]; exact mul_pos ha hy
  · intro hx
    refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha.ne' x⟩
    show 0 < s.sign * (a⁻¹ * x)
    rw [mul_left_comm]; exact mul_pos (inv_pos.2 ha) hx

/-- **One bank depends on the chain of surfaces only.** -/
theorem RayReg.congr (H : RayReg γ w s r') (e : plainBeads γ r' = plainBeads γ r) : RayReg γ w s r := by
  obtain ⟨g, g1, g2⟩ := entries e.symm
  have h1 : ∀ m : Ent r, ∃ a : ℝ, 0 < a ∧ fieldAt r m = chg γ hWin (mulChart a) (fieldAt r' (g m)) ∧ EdgeReads γ s.ray (fieldAt r' (g m)) := fun m => by
    obtain ⟨a, ha, h2⟩ := g1 m
    exact ⟨a, ha, h2, (H.reads _ _ _ (some_field (g m).2)).1⟩
  have hF : ∀ m : Ent r, qLenOn γ s.ray (fieldAt r m) s.ray = qLenOn γ s.ray (fieldAt r' (g m)) s.ray := fun m => by
    obtain ⟨a, ha, h2, h3⟩ := h1 m
    rw [h2, (h3.dil ha).2 _ Subset.rfl (S13O.isOpen_ray s).measurableSet, ray_dil s ha]
  refine ⟨fun i l h hi => ?_, fun i hi => ?_, ?_, fun hw i hi => ?_⟩
  · have hs : (r i).isSome := by rw [hi]; rfl
    obtain ⟨a, ha, h2, h3⟩ := h1 ⟨i, hs⟩
    rw [field_some hi] at h2
    rw [h2]
    refine ⟨(h3.dil ha).1, fun x => ?_⟩
    have hm : MeasurableSet ((fun y => s.sign * y) '' Ioc 0 x) := by rw [S13O.image_sign]; exact measurable_const_mul _ measurableSet_Ioc
    rw [(h3.dil ha).2 _ (S13O.image_subset s fun x hx => hx.1) hm]
    refine (measure_mono ?_).trans_lt ((H.reads _ _ _ (some_field (g ⟨i, hs⟩).2)).2 (a * x))
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨a * y, ⟨mul_pos ha hy.1, mul_le_mul_of_nonneg_left hy.2 ha.le⟩, mul_left_comm _ _ _⟩
  · rw [prefix_eq g g2 (fun h => qLenOn γ s.ray h s.ray) hF ⟨i, hi⟩]
    exact H.before _ (g ⟨i, hi⟩).2
  · rw [total_eq g (fun h => qLenOn γ s.ray h s.ray) hF]; exact H.total
  · rw [hF ⟨i, hi⟩]; exact H.thin hw _ (g ⟨i, hi⟩).2

/-- Areas alone give the normal form of 13.R1. -/
theorem Base.good (hr : Base γ w r) : S13R1.IsGood γ r := by
  have hs : ∀ i, (r i).isSome → S13R1.sz (S13R1.ar γ) r i = qArea γ (fieldAt r i) univ ∧ 0 < S13R1.sz (S13R1.ar γ) r i := fun i hi => by
    obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
    have h1 := hr.area _ _ _ e
    have e1 : S13R1.sz (S13R1.ar γ) r i = S13R1.ar γ h := by unfold S13R1.sz; rw [e]; rfl
    rw [e1, field_some e, S13R1.ar_eq h1.1 h1.2]
    exact ⟨rfl, S13R1.area_pos h1.1⟩
  refine ⟨hr.labels, fun i hi => (hs i hi).2, fun i hi => ?_⟩
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (hr.prefix_area i hi)
  by_cases hj : (r j).isSome
  · simp only [hj, true_and, (hs j hj).1, le_refl]
  · rw [S13R1.sz_none hj]; simp

/-- **Areas and both banks together.** -/
theorem regular (hB : Base γ w r) (hR : ∀ s, RayReg γ w s r) : RegChain γ r ∧ InfBanks γ r ∧ (w < γ ^ 2 / 2 → ThinChain γ r) := by
  have ht : ∀ s i, (r i).isSome → bankTotal γ (fieldAt r i) s = qLenOn γ s.ray (fieldAt r i) s.ray := fun s i hi =>
    bankTotal_ray ((hR .left).reads _ _ _ (some_field hi)).1 ((hR .right).reads _ _ _ (some_field hi)).1 s
  have hpre : ∀ i s, (r i).isSome → (∑' j, if (r j).isSome ∧ lab r j < lab r i then bankTotal γ (fieldAt r j) s else 0) < ⊤ := fun i s hi => by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) ((hR s).before i hi)
    by_cases hj : (r j).isSome
    · rw [ht s j hj]
    · simp [hj]
  have htot : ∀ s, (∑' j, if (r j).isSome then bankTotal γ (fieldAt r j) s else 0) = ⊤ := fun s => by
    rw [← (hR s).total]
    refine tsum_congr fun j => ?_
    by_cases hj : (r j).isSome
    · rw [ht s j hj]
    · simp [hj]
  refine ⟨⟨hB.labels, hB.area, fun i l h hi => ?_, hB.prefix_area, hpre⟩, htot, fun hw => ?_⟩
  · have hl := (hR .left).reads _ _ _ hi
    have hr := (hR .right).reads _ _ _ hi
    refine ⟨lengthReadings_of_rays hl.1 hr.1, fun s x => ?_⟩
    rw [bank_ray hl.1 hr.1 s (fun x hx => hx.1) measurableSet_Ioc]
    exact ((hR s).reads _ _ _ hi).2 x
  · refine ⟨(hB.thin hw).1, hB.labels, fun i hi => ⟨?_, (hB.thin hw).2 i hi⟩, fun i s hi => ?_, hB.prefix_area, hpre, htot⟩
    · exact S13R1.area_pos (hB.area _ _ _ (some_field hi)).1
    · rw [ht s i hi]
      refine ⟨((hR s).reads _ _ _ (some_field hi)).1.diffuse.2 _ Subset.rfl (S13O.isOpen_ray s) ⟨s.sign * 1, ?_⟩, (hR s).thin hw i hi⟩
      show 0 < s.sign * (s.sign * 1)
      rw [S13O.sign_mul_self]; exact one_pos

end MoT.S13P1
