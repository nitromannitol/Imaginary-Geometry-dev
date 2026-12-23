import IGBlueprint.Lib.N69_1FinDefs

/-!
# Node 69.1: a path with pieces replaced in countably many gaps

`F` is a path; in each gap `C ∈ S`, a time interval `[l C, e C]`, it is replaced by the path `γ C (a C)`, which has the same ends and stays on the
trace of this piece. `om a` is the new path. It is continuous, and injective up to a time at which it is a path without returns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {ι α : Type*}

/-- A path, its gaps, and the paths which may replace it in a gap. -/
structure Spl (F : ℝ → Sph) (S : Set ι) (l e : ι → ℝ) (P : Set α) (γ : ι → α → ℝ → Sph) : Prop where
  path : Continuous F
  lo : ∀ C ∈ S, 0 ≤ l C
  lt : ∀ C ∈ S, l C < e C
  hi : ∀ C ∈ S, e C ≤ 1
  disj : ∀ C ∈ S, ∀ D ∈ S, C ≠ D → e C ≤ l D ∨ e D ≤ l C
  cont : ∀ C ∈ S, ∀ p ∈ P, ContinuousOn (γ C p) I
  zero : ∀ C ∈ S, ∀ p ∈ P, γ C p 0 = F (l C)
  one : ∀ C ∈ S, ∀ p ∈ P, γ C p 1 = F (e C)
  sub : ∀ C ∈ S, ∀ p ∈ P, γ C p '' I ⊆ F '' Icc (l C) (e C)

/-- The path with the pieces of the assignment `a`. -/
def om (F : ℝ → Sph) (S : Set ι) (l e : ι → ℝ) (γ : ι → α → ℝ → Sph) (a : ι → α) (t : ℝ) : Sph :=
  if h : ∃ C ∈ S, t ∈ Ioo (l C) (e C) then γ h.choose (a h.choose) ((t - l h.choose) / (e h.choose - l h.choose)) else F t

/-- The times in no gap. -/
def Fr (S : Set ι) (l e : ι → ℝ) : Set ℝ := {t | ∀ C ∈ S, t ∉ Ioo (l C) (e C)}

variable {F : ℝ → Sph} {S : Set ι} {l e : ι → ℝ} {P : Set α} {γ : ι → α → ℝ → Sph} {a b : ι → α} {C D : ι} {t s : ℝ}

theorem om_free (ht : t ∈ Fr S l e) : om F S l e γ a t = F t := by
  unfold om; rw [dite_eq_right]; rintro ⟨C, hC, h⟩; exact ht C hC h

namespace Spl

variable (H : Spl F S l e P γ)
include H

theorem uniq (hC : C ∈ S) (hD : D ∈ S) (h1 : t ∈ Ioo (l C) (e C)) (h2 : t ∈ Ioo (l D) (e D)) : C = D := by
  by_contra h
  rcases H.disj C hC D hD h with h | h
  · linarith [h1.2, h2.1]
  · linarith [h1.1, h2.2]

theorem om_in (hC : C ∈ S) (ht : t ∈ Ioo (l C) (e C)) : om F S l e γ a t = γ C (a C) ((t - l C) / (e C - l C)) := by
  have h : ∃ C ∈ S, t ∈ Ioo (l C) (e C) := ⟨C, hC, ht⟩
  unfold om; rw [dite_eq_left h, H.uniq h.choose_spec.1 hC h.choose_spec.2 ht]

theorem free_l (hC : C ∈ S) : l C ∈ Fr S l e := fun D hD h => by
  by_cases hE : C = D
  · subst hE; exact lt_irrefl _ h.1
  rcases H.disj C hC D hD hE with h' | h'
  · linarith [h.1, H.lt C hC]
  · linarith [h.2]

theorem free_e (hC : C ∈ S) : e C ∈ Fr S l e := fun D hD h => by
  by_cases hE : C = D
  · subst hE; exact lt_irrefl _ h.2
  rcases H.disj C hC D hD hE with h' | h'
  · linarith [h.1]
  · linarith [h.2, H.lt C hC]

/-- Also at the ends. -/
theorem om_cl (ha : ∀ C ∈ S, a C ∈ P) (hC : C ∈ S) (ht : t ∈ Icc (l C) (e C)) :
    om F S l e γ a t = γ C (a C) ((t - l C) / (e C - l C)) := by
  have hd : 0 < e C - l C := by linarith [H.lt C hC]
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, om_free (H.free_l hC), sub_self, zero_div, H.zero C hC _ (ha C hC)]
  rcases ht.2.eq_or_lt with h' | h'
  · rw [h', om_free (H.free_e hC), div_self hd.ne', H.one C hC _ (ha C hC)]
  · exact H.om_in hC ⟨h, h'⟩

theorem scale (hC : C ∈ S) (ht : t ∈ Icc (l C) (e C)) : (t - l C) / (e C - l C) ∈ I := by
  have hd : 0 < e C - l C := by linarith [H.lt C hC]
  exact ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩

/-- The new path stays on the old one, gap by gap. -/
theorem om_mem (ha : ∀ C ∈ S, a C ∈ P) (hC : C ∈ S) (ht : t ∈ Icc (l C) (e C)) : om F S l e γ a t ∈ F '' Icc (l C) (e C) := by
  rw [H.om_cl ha hC ht]; exact H.sub C hC _ (ha C hC) ⟨_, H.scale hC ht, rfl⟩

theorem om_cont_gap (ha : ∀ C ∈ S, a C ∈ P) (hC : C ∈ S) : ContinuousOn (om F S l e γ a) (Icc (l C) (e C)) :=
  ((H.cont C hC _ (ha C hC)).comp (f := fun t => (t - l C) / (e C - l C)) (by fun_prop) fun _ ht => H.scale hC ht).congr
    fun _ ht => H.om_cl ha hC ht

omit H in
/-- A gap that meets an interval between two free times is inside. -/
theorem inside (hC : C ∈ S) (hs : s ∈ Fr S l e) {r : ℝ} (hr : r ∈ Fr S l e) (ht : t ∈ Ioo (l C) (e C)) (h1 : s ≤ t) (h2 : t ≤ r) :
    s ≤ l C ∧ e C ≤ r := by
  constructor
  · by_contra h; exact hs C hC ⟨not_le.1 h, h1.trans_lt ht.2⟩
  · by_contra h; exact hr C hC ⟨ht.1.trans_le h2, not_le.1 h⟩

/-- Between two free times the new path stays on the old piece. -/
theorem om_between (ha : ∀ C ∈ S, a C ∈ P) (hs : s ∈ Fr S l e) {r : ℝ} (hr : r ∈ Fr S l e) (h : t ∈ Icc s r) :
    om F S l e γ a t ∈ F '' Icc s r := by
  by_cases hf : t ∈ Fr S l e
  · rw [om_free hf]; exact ⟨t, h, rfl⟩
  · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
    obtain ⟨C, hC, ht⟩ := hf
    obtain ⟨h1, h2⟩ := inside hC hs hr ht h.1 h.2
    exact image_mono (Icc_subset_Icc h1 h2) (H.om_mem ha hC ⟨ht.1.le, ht.2.le⟩)

theorem cont_right (ha : ∀ C ∈ S, a C ∈ P) (hs : s ∈ Fr S l e) : ContinuousWithinAt (om F S l e γ a) (Ici s) s := by
  by_cases h : ∃ C ∈ S, l C = s
  · obtain ⟨C, hC, rfl⟩ := h
    have h1 := H.om_cont_gap ha hC (l C) ⟨le_rfl, (H.lt C hC).le⟩
    exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (H.lt C hC))
  · intro U hU
    rw [om_free hs] at hU
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (H.path.continuousAt.preimage_mem_nhds hU)
    have hb' : ∀ r, s ≤ r → r < s + δ → Icc s r ⊆ F ⁻¹' U := fun r h1 h2 x hx =>
      hb (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
    obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r, s < r ∧ r < s + δ ∧ r ∈ Fr S l e := by
      by_cases hf : s + δ / 2 ∈ Fr S l e
      · exact ⟨_, by linarith, by linarith, hf⟩
      · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
        obtain ⟨C, hC, ht⟩ := hf
        refine ⟨l C, lt_of_le_of_ne (not_lt.1 fun h' => hs C hC ⟨h', by linarith [ht.2]⟩) fun h' => h ⟨C, hC, h'.symm⟩,
          by linarith [ht.1], H.free_l hC⟩
    refine mem_map.2 (mem_of_superset (Icc_mem_nhdsGE hr1) fun t ht => ?_)
    obtain ⟨x, hx, he⟩ := H.om_between ha hs hr3 ht
    show om F S l e γ a t ∈ U
    rw [← he]; exact hb' r hr1.le hr2 hx

theorem cont_left (ha : ∀ C ∈ S, a C ∈ P) (hs : s ∈ Fr S l e) : ContinuousWithinAt (om F S l e γ a) (Iic s) s := by
  by_cases h : ∃ C ∈ S, e C = s
  · obtain ⟨C, hC, rfl⟩ := h
    have h1 := H.om_cont_gap ha hC (e C) ⟨(H.lt C hC).le, le_rfl⟩
    exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (H.lt C hC))
  · intro U hU
    rw [om_free hs] at hU
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (H.path.continuousAt.preimage_mem_nhds hU)
    have hb' : ∀ r, s - δ < r → r ≤ s → Icc r s ⊆ F ⁻¹' U := fun r h1 h2 x hx =>
      hb (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1])
    obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r, r < s ∧ s - δ < r ∧ r ∈ Fr S l e := by
      by_cases hf : s - δ / 2 ∈ Fr S l e
      · exact ⟨_, by linarith, by linarith, hf⟩
      · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
        obtain ⟨C, hC, ht⟩ := hf
        refine ⟨e C, lt_of_le_of_ne (not_lt.1 fun h' => hs C hC ⟨by linarith [ht.1], h'⟩) fun h' => h ⟨C, hC, h'⟩,
          by linarith [ht.2], H.free_e hC⟩
    refine mem_map.2 (mem_of_superset (Icc_mem_nhdsLE hr1) fun t ht => ?_)
    obtain ⟨x, hx, he⟩ := H.om_between ha hr3 hs ht
    show om F S l e γ a t ∈ U
    rw [← he]; exact hb' r hr2 hr1.le hx

/-- **The new path is continuous.** -/
theorem om_cont (ha : ∀ C ∈ S, a C ∈ P) : Continuous (om F S l e γ a) := continuous_iff_continuousAt.2 fun s => by
  by_cases hf : s ∈ Fr S l e
  · exact continuousAt_iff_continuous_left_right.2 ⟨H.cont_left ha hf, H.cont_right ha hf⟩
  · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
    obtain ⟨C, hC, ht⟩ := hf
    exact (H.om_cont_gap ha hC).continuousAt (Icc_mem_nhds ht.1 ht.2)

/-- **The new path does not return** before `T`, if the free times before `T` are times without return, the replacing paths are simple and two closed gaps
have only free ends in common. -/
theorem om_inj (ha : ∀ C ∈ S, a C ∈ P) {T : ℝ} (hT : T ≤ 1) (hT0 : T ∈ Fr S l e)
    (once : ∀ s ∈ Icc 0 T, s ∈ Fr S l e → ∀ r ∈ I, F r = F s → r = s)
    (simple : ∀ C ∈ S, ∀ p ∈ P, InjOn (γ C p) I)
    (sep : ∀ C ∈ S, ∀ D ∈ S, C ≠ D → e C ≤ T → e D ≤ T → ∀ r ∈ Icc (l C) (e C), F r ∈ F '' Icc (l D) (e D) → F r = F (l C) ∨ F r = F (e C)) :
    InjOn (om F S l e γ a) (Icc 0 T) := by
  have hin : ∀ C ∈ S, ∀ t ∈ Ioo (l C) (e C), om F S l e γ a t ≠ F (l C) ∧ om F S l e γ a t ≠ F (e C) := fun C hC t ht => by
    have hd : 0 < e C - l C := by linarith [H.lt C hC]
    have hs := H.scale hC ⟨ht.1.le, ht.2.le⟩
    rw [H.om_in hC ht, ← H.zero C hC _ (ha C hC), ← H.one C hC _ (ha C hC)]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := simple C hC _ (ha C hC) hs ⟨le_rfl, zero_le_one⟩ h
      exact (div_pos (by linarith [ht.1]) hd).ne' this
    · have := simple C hC _ (ha C hC) hs ⟨zero_le_one, le_rfl⟩ h
      exact ((div_lt_one hd).2 (by linarith [ht.2])).ne this
  have hgap : ∀ t ∈ Icc 0 T, t ∉ Fr S l e → ∃ C ∈ S, t ∈ Ioo (l C) (e C) ∧ e C ≤ T := fun t ht hf => by
    unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
    obtain ⟨C, hC, h⟩ := hf
    exact ⟨C, hC, h, not_lt.1 fun h' => hT0 C hC ⟨h.1.trans_le ht.2, h'⟩⟩
  have mix : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, t ∈ Fr S l e → r ∉ Fr S l e → om F S l e γ a t ≠ om F S l e γ a r := fun t ht r hr h1 h2 h => by
    obtain ⟨C, hC, h3, h4⟩ := hgap r hr h2
    obtain ⟨x, hx, he⟩ := H.om_mem ha hC ⟨h3.1.le, h3.2.le⟩
    rw [om_free h1, ← he] at h
    have hxt := once t ht h1 x ⟨(H.lo C hC).trans hx.1, hx.2.trans (h4.trans hT)⟩ h.symm
    subst hxt
    rcases hx.1.eq_or_lt with h5 | h5
    · exact (hin C hC r h3).1 (by rw [h5, he])
    rcases hx.2.eq_or_lt with h6 | h6
    · exact (hin C hC r h3).2 (by rw [← h6, he])
    · exact h1 C hC ⟨h5, h6⟩
  intro t ht r hr h
  by_cases h1 : t ∈ Fr S l e <;> by_cases h2 : r ∈ Fr S l e
  · rw [om_free h1, om_free h2] at h
    exact once r hr h2 t ⟨ht.1, ht.2.trans hT⟩ h
  · exact absurd h (mix t ht r hr h1 h2)
  · exact absurd h.symm (mix r hr t ht h2 h1)
  · obtain ⟨C, hC, h3, h4⟩ := hgap t ht h1
    obtain ⟨D, hD, h5, h6⟩ := hgap r hr h2
    by_cases hE : C = D
    · subst hE
      rw [H.om_in hC h3, H.om_in hC h5] at h
      have := simple C hC _ (ha C hC) (H.scale hC ⟨h3.1.le, h3.2.le⟩) (H.scale hC ⟨h5.1.le, h5.2.le⟩) h
      have hd : e C - l C ≠ 0 := by linarith [H.lt C hC]
      field_simp at this
      linarith
    · obtain ⟨x, hx, he⟩ := H.om_mem ha hC ⟨h3.1.le, h3.2.le⟩
      have h7 := H.om_mem ha hD ⟨h5.1.le, h5.2.le⟩
      rcases sep C hC D hD hE h4 h6 x hx (by rw [he, h]; exact h7) with h8 | h8
      · exact absurd (he.symm.trans h8) (hin C hC t h3).1
      · exact absurd (he.symm.trans h8) (hin C hC t h3).2

/-- The path depends only on the replacements before. -/
theorem om_eq (h : ∀ C ∈ S, l C < s → ∀ v ∈ I, γ C (a C) v = γ C (b C) v) (ht : t ≤ s) :
    om F S l e γ a t = om F S l e γ b t := by
  by_cases hf : t ∈ Fr S l e
  · rw [om_free hf, om_free hf]
  · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
    obtain ⟨C, hC, h1⟩ := hf
    rw [H.om_in hC h1, H.om_in hC h1, h C hC (h1.1.trans_le ht) _ (H.scale hC ⟨h1.1.le, h1.2.le⟩)]

theorem om_eq' (hs : s ∈ Fr S l e) (h : ∀ C ∈ S, s ≤ l C → a C = b C) (ht : s ≤ t) : om F S l e γ a t = om F S l e γ b t := by
  by_cases hf : t ∈ Fr S l e
  · rw [om_free hf, om_free hf]
  · unfold Fr at hf; simp only [mem_ofPred_eq, not_forall, not_not] at hf
    obtain ⟨C, hC, h1⟩ := hf
    rw [H.om_in hC h1, H.om_in hC h1, h C hC (not_lt.1 fun h' => hs C hC ⟨h', ht.trans_lt h1.2⟩)]

end Spl

end IGBlueprint.Lib.N69_1Fin
