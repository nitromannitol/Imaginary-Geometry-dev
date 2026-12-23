import IGBlueprint.Lib.N69_1FinPen
import IGBlueprint.Lib.N47_4FinDefs

/-!
# Gap by gap: tests reached along a function

`RchF D G c a l`: the function `G` on `[a, c]` meets the tests of `l` one after the other at increasing times. `reached_arc`: then its curve reaches them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N69_1Fin (hitsF arcF arcF_cont arcF_part hits_mono)
open IGBlueprint.HitBook (reached)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {D : HitBook} {G G' : ℝ → Sph} {a b c τ : ℝ}

/-- The tests are met one after the other at increasing times. -/
def RchF (D : HitBook) (G : ℝ → Sph) (c : ℝ) : ℝ → List (ℝ × HitName) → Prop
  | _, [] => True
  | a, i::l => ∃ τ, a < τ ∧ IsLeast (hitsF D G a c i.2) τ ∧ RchF D G c τ l

theorem reached_arc (l : List (ℝ × HitName)) : ∀ {a : ℝ}, a ≤ c → ContinuousOn G (Icc a c) → RchF D G c a l → reached D (arcF G a c) l := by
  induction l with
  | nil => intro a _ _ _; trivial
  | cons i l ih =>
    intro a hac hG ⟨τ, haτ, hl, hr'⟩
    obtain ⟨θ, i⟩ := i
    obtain ⟨κ, hκ⟩ := exists_clocked (arcF_cont hac hG)
    have hr : ∀ u ∈ I, (arcF G a c).run (κ u) = G (a + (c - a) * u) := hκ.run
    set E := pt '' D.tests i with eE
    have hd : 0 < c - a := by linarith [hl.1.1.2]
    obtain ⟨u, hu, hu', huw⟩ : ∃ u ∈ I, a + (c - a) * u = τ ∧ ∀ w ∈ I, τ ≤ a + (c - a) * w → u ≤ w := by
      refine ⟨(τ - a) / (c - a), ⟨div_nonneg (by linarith [hl.1.1.1]) hd.le, (div_le_one hd).2 (by linarith [hl.1.1.2])⟩, ?_, fun w _ h2 => ?_⟩
      · field_simp; ring
      · rw [div_le_iff₀ hd]; linarith
    have hE : (arcF G a c).run (κ u) ∈ E := by rw [hr u hu, hu']; exact hl.1.2
    have hκu := hκ.maps hu
    obtain ⟨f1, f2, f3, -⟩ := N47_4Fin.run_firstTime_mem (N47_4Fin.isClosed_test D i) hκu hE
    have hf : (arcF G a c).firstTime E = κ u := by
      refine le_antisymm f3 ?_
      obtain ⟨w, hw, e⟩ := hκ.surj f2
      rw [← e] at f1 ⊢
      rw [hr w hw] at f1
      exact hκ.mono hu hw (huw w hw (hl.2 ⟨N47_2Fin.aff_mem hac hw, f1⟩))
    have hpos : 0 < κ u := by
      refine hκu.1.lt_of_ne fun e => ?_
      -- at the time zero the curve is not yet at the test
      have h1 : (arcF G a c).run (κ u) = G a := by
        rw [← e]
        have := hr 0 ⟨le_rfl, zero_le_one⟩
        rw [hκ.zero, mul_zero, add_zero] at this; exact this
      refine absurd (hl.2 ⟨⟨le_rfl, hac⟩, ?_⟩) (not_le.2 haτ)
      show G a ∈ E
      rw [← h1]; exact hE
    show 0 < (arcF G a c).firstTime E ∧ (arcF G a c).run ((arcF G a c).firstTime E) ∈ E ∧ reached D ((arcF G a c).part ((arcF G a c).firstTime E) 1) l
    refine ⟨hf ▸ hpos, f1, ?_⟩
    have h2 := arcF_part hκ hu.1 hu.2 le_rfl
    rw [hκ.one, hu', mul_one, add_sub_cancel] at h2
    rw [hf, h2]
    exact ih hl.1.1.2 (hG.mono (Icc_subset_Icc_left hl.1.1.1)) hr'

/-- The tests are met at given times. -/
theorem rch_of_times (l : List (ℝ × HitName)) : ∀ (S : ℕ → ℝ), (∀ j ≤ l.length, S j ≤ c) → (∀ j < l.length, S j < S (j + 1)) →
    (∀ (j : ℕ) (hj : j < l.length), G (S (j + 1)) ∈ pt '' D.tests l[j].2 ∧ ∀ t ∈ Ico (S j) (S (j + 1)), G t ∉ pt '' D.tests l[j].2) → RchF D G c (S 0) l := by
  induction l with
  | nil => exact fun _ _ _ _ => trivial
  | cons a l ih =>
    intro S h1 h2 h3
    have hS1 : S 0 < S 1 := h2 0 (by simp)
    obtain ⟨hhit, hmiss⟩ := h3 0 (by simp)
    refine ⟨S 1, hS1, ⟨⟨⟨hS1.le, h1 1 (by simp)⟩, hhit⟩, fun t ht => not_lt.1 fun h => hmiss t ⟨ht.1.1, h⟩ ht.2⟩, ?_⟩
    exact ih (fun j => S (j + 1)) (fun j hj => h1 (j + 1) (Nat.succ_le_succ hj)) (fun j hj => h2 (j + 1) (Nat.succ_lt_succ hj))
      fun j hj => h3 (j + 1) (Nat.succ_lt_succ hj)

theorem rch_le (hbc : b ≤ c) (l : List (ℝ × HitName)) : ∀ {a : ℝ}, RchF D G b a l → RchF D G c a l := by
  induction l with
  | nil => exact fun _ => trivial
  | cons i l ih => exact fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, hits_mono hbc h2, ih h3⟩

/-- An earlier start, when the first test is not met before. -/
theorem rch_from {l : List (ℝ × HitName)} (hab : a ≤ b) (h : RchF D G c b l) (h0 : ∀ i r, l = i::r → ∀ t ∈ Ico a b, G t ∉ pt '' D.tests i.2) : RchF D G c a l := by
  cases l with
  | nil => trivial
  | cons i l =>
    obtain ⟨τ, h1, h2, h3⟩ := h
    exact ⟨τ, hab.trans_lt h1, ⟨⟨⟨hab.trans h2.1.1.1, h2.1.1.2⟩, h2.1.2⟩, fun t ht => not_lt.1 fun h4 => by
      rcases lt_or_ge t b with h5 | h5
      · exact h0 i l rfl t ⟨ht.1.1, h5⟩ ht.2
      · exact absurd (h2.2 ⟨⟨h5, ht.1.2⟩, ht.2⟩) (not_le.2 h4)⟩, h3⟩

/-- The same tests after an affine change of the time. -/
theorem rch_aff {lo hi : ℝ} (hlt : lo < hi) (h : ∀ s ∈ I, G' (lo + (hi - lo) * s) = G s) (l : List (ℝ × HitName)) :
    ∀ {a : ℝ}, 0 ≤ a → RchF D G 1 a l → RchF D G' hi (lo + (hi - lo) * a) l := by
  have hd : 0 < hi - lo := by linarith
  induction l with
  | nil => exact fun _ _ => trivial
  | cons i l ih =>
    rintro a ha ⟨τ, h1, h2, h3⟩
    have hτ : τ ∈ I := ⟨ha.trans h2.1.1.1, h2.1.1.2⟩
    refine ⟨lo + (hi - lo) * τ, by nlinarith, ⟨⟨⟨by nlinarith, by nlinarith [hτ.2]⟩, by rw [h τ hτ]; exact h2.1.2⟩, fun t ht => ?_⟩, ih hτ.1 h3⟩
    set s := (t - lo) / (hi - lo) with hs
    have e : lo + (hi - lo) * s = t := by rw [hs]; field_simp; ring
    have hsa : a ≤ s := by have := ht.1.1; rw [← e] at this; nlinarith
    have hs1 : s ≤ 1 := by have := ht.1.2; rw [← e] at this; nlinarith
    have h4 : τ ≤ s := h2.2 ⟨⟨hsa, hs1⟩, by rw [← h s ⟨ha.trans hsa, hs1⟩, e]; exact ht.2⟩
    rw [← e]; nlinarith

end IGBlueprint.Lib.N69_4Use
