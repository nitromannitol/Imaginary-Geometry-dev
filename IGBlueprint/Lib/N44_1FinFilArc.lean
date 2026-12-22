import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N43_4FinCrv
import IGBlueprint.Lib.N43_4FinMrg
import IGBlueprint.Lib.N18_1FinSid
import IGBlueprint.Lib.N33_1FinDetClock

/-!
# Node 44.1, FillStep: the prolonged arms in the disc

`pro c` is the curve `c` in the disc coordinate, prolonged from its end to the circle of radius two; `ext c` is its range. Two
prolonged arms of the same colour go on together after a common point (`tree`), two of different colours have only a common seed in
common (`cross`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N43_4Fin (Same cont shore_not_half shore_disj)
open IGBlueprint.Lib.N5_3Fin

/-- The prolonged curve in the disc. -/
def pro (c : Curve) (t : ℝ) : ℂ := if t ≤ 1 then cayley (c.run t) else t * cayley c.finish

theorem pro_low (c : Curve) {t : ℝ} (ht : t ≤ 1) : pro c t = cayley (c.run t) := ite_eq_left ht

theorem pro_high (c : Curve) {t : ℝ} (ht : 1 ≤ t) : pro c t = t * cayley c.finish := by
  rcases ht.eq_or_lt with h | h
  · subst h; rw [pro_low c le_rfl]; simp [Curve.finish]
  · exact ite_eq_right (not_le.2 h)

theorem ext_eq (c : Curve) : ext c = pro c '' Icc 0 2 := by
  rw [← Icc_union_Icc_eq_Icc zero_le_one one_le_two, image_union]
  unfold ext Curve.trace
  congr 1
  · rw [image_image]; exact image_congr fun t ht => (pro_low c ht.2).symm
  · exact image_congr fun t ht => (pro_high c ht.1).symm

theorem cayley_inj : InjOn cayley (closure half) := injOn_toRound

theorem physical_sub (s : Side) : s.physicalRay ⊆ closure half := by
  rintro _ ⟨x, -, rfl⟩; exact frontier_subset_closure (N17_2Far.pt_real_mem x)

theorem norm_shore {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : ‖cayley p‖ = 1 := by
  obtain ⟨x, -, rfl⟩ := h; exact norm_real_round x

/-- The shore of the colour `s` in the disc. -/
theorem im_shore {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : 0 < -s.sign * (cayley p).im := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [N18_1Fin.im_real]
  have hx' : 0 < s.sign * x := hx
  have : -s.sign * (-(2 * x) / (x ^ 2 + 1)) = 2 * (s.sign * x) / (x ^ 2 + 1) := by ring
  rw [this]; positivity

theorem norm_half {p : Sph} (h : p ∈ half) : ‖cayley p‖ < 1 := mem_ball_zero_iff.1 (toRound_mem_ball h)

variable {z : SeedList} {a : Side → ℕ → Curve}

/-- The prolonged arm of colour `s` from the seed `i`. -/
abbrev arc' (a : Side → ℕ → Curve) (s : Side) (i : ℕ) : ℝ → ℂ := pro (a s i)

/-- The cut at the seed `i`. -/
def cutX (a : Side → ℕ → Curve) (i : ℕ) : Set ℂ := ext (a .left i) ∪ ext (a .right i)

def seed (z : SeedList) (i : ℕ) : ℂ := cayley (pt (z i))

namespace Legs

variable (L : Legs z a)
include L

theorem mem_H (i : ℕ) : z i ∈ H := L.seeds.1.1 ⟨i, rfl⟩

theorem seed_half (i : ℕ) : pt (z i) ∈ half := ⟨_, L.mem_H i, rfl⟩

theorem seed_norm (i : ℕ) : ‖seed z i‖ < 1 := norm_half (L.seed_half i)

theorem open_mem (s : Side) (i : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : (a s i).run t ∈ half ∪ s.opp.physicalRay := by
  rcases ht.1.eq_or_lt with h | h
  · left; rw [← h, show (a s i).run 0 = pt (z i) from L.start s i]; exact L.seed_half i
  · exact L.inside s i ⟨t, ⟨h, ht.2⟩, rfl⟩

theorem run_mem (s : Side) (i : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (a s i).run t ∈ half ∪ s.opp.physicalRay ∪ s.physicalRay := by
  rcases ht.2.eq_or_lt with h | h
  · right; rw [h]; exact L.finish s i
  · left; exact L.open_mem s i ⟨ht.1, h⟩

theorem run_cl (s : Side) (i : ℕ) (t : ℝ) : (a s i).run t ∈ closure half := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, (a s i).run t ∈ closure half := fun t ht => by
    rcases L.run_mem s i ht with (h | h) | h
    · exact subset_closure h
    · exact physical_sub _ h
    · exact physical_sub _ h
  rcases le_total t 0 with h | h
  · rw [N33_1FinDet.run_low _ h]; exact key 0 ⟨le_rfl, zero_le_one⟩
  rcases le_total t 1 with h' | h'
  · exact key t ⟨h, h'⟩
  · rw [N33_1FinDet.run_high _ h']; exact key 1 ⟨zero_le_one, le_rfl⟩

theorem trace_cl (s : Side) (i : ℕ) : (a s i).trace ⊆ closure half := by
  rintro _ ⟨t, -, rfl⟩; exact L.run_cl s i t

theorem continuous_pro (s : Side) (i : ℕ) : Continuous (pro (a s i)) := by
  have h1 : Continuous fun t => cayley ((a s i).run t) := continuousOn_toRound.comp_continuous (cont _) (L.run_cl s i)
  have h2 : Continuous fun t : ℝ => (t : ℂ) * cayley (a s i).finish := Complex.continuous_ofReal.mul continuous_const
  exact Continuous.if_le h1 h2 continuous_id continuous_const fun t ht => by
    subst ht; simp [Curve.finish]

theorem pro_zero (s : Side) (i : ℕ) : pro (a s i) 0 = seed z i := by
  rw [pro_low _ zero_le_one, show (a s i).run 0 = pt (z i) from L.start s i]; rfl

theorem norm_low (s : Side) (i : ℕ) {t : ℝ} (ht : t ≤ 1) : ‖pro (a s i) t‖ ≤ 1 := by
  rw [pro_low _ ht]; exact norm_toRound (L.run_cl s i t)

theorem norm_high (s : Side) (i : ℕ) {t : ℝ} (ht : 1 ≤ t) : ‖pro (a s i) t‖ = t := by
  rw [pro_high _ ht, norm_mul, norm_shore (L.finish s i), Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_one]

theorem im_high (s : Side) (i : ℕ) {t : ℝ} (ht : 1 ≤ t) : 0 < -s.sign * (pro (a s i) t).im := by
  rw [pro_high _ ht, Complex.im_ofReal_mul]
  have := im_shore (L.finish s i)
  have h2 : -s.sign * (t * (cayley (a s i).finish).im) = t * (-s.sign * (cayley (a s i).finish).im) := by ring
  rw [h2]; positivity

/-- A point of the prolonged arm on or outside the circle, before the end, is on the other shore. -/
theorem norm_lt (s : Side) (i : ℕ) {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) :
    ‖pro (a s i) t‖ < 1 ∨ 0 < s.sign * (pro (a s i) t).im := by
  rw [pro_low _ ht.le]
  rcases L.open_mem s i ⟨h0, ht⟩ with h | h
  · exact Or.inl (norm_half h)
  · right
    have := im_shore h
    rwa [show -s.opp.sign = s.sign by cases s <;> simp [Side.opp, Side.sign]] at this

theorem inj_pro (s : Side) (i : ℕ) : InjOn (pro (a s i)) (Icc 0 2) := by
  have key : ∀ t ∈ Icc (0 : ℝ) 2, ∀ u ∈ Icc (0 : ℝ) 2, t ≤ u → pro (a s i) t = pro (a s i) u → t = u := by
    intro t ht u hu htu h
    rcases le_total u 1 with h1 | h1
    · rw [pro_low _ h1, pro_low _ (htu.trans h1)] at h
      exact L.simple s i ⟨ht.1, htu.trans h1⟩ ⟨hu.1, h1⟩ (cayley_inj (L.run_cl s i t) (L.run_cl s i u) h)
    · rcases le_or_gt 1 t with h2 | h2
      · have := congrArg norm h
        rwa [L.norm_high s i h1, L.norm_high s i h2] at this
      · exfalso
        have h3 := congrArg norm h
        rw [L.norm_high s i h1] at h3
        have h4 := L.im_high s i h1
        rw [← h] at h4
        rcases L.norm_lt s i ht.1 h2 with h5 | h5
        · linarith
        · linarith
  intro t ht u hu h
  rcases le_total t u with h1 | h1
  · exact key t ht u hu h1 h
  · exact (key u hu t ht h1 h.symm).symm

/-- **Two arms of the same colour** go on together after a common point. -/
theorem tree' (s : Side) (i j : ℕ) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (hu : u ∈ Icc (0 : ℝ) 2) (h : pro (a s i) t = pro (a s j) u) :
    pro (a s i) '' Icc t 2 = pro (a s j) '' Icc u 2 := by
  have fin : ∀ {t u : ℝ} (p q : ℕ), 1 ≤ t → 1 ≤ u → pro (a s p) t = pro (a s q) u →
      t = u ∧ cayley (a s p).finish = cayley (a s q).finish := by
    intro t u p q h1 h2 h
    have h3 := congrArg norm h
    rw [L.norm_high s p h1, L.norm_high s q h2] at h3
    subst h3
    refine ⟨rfl, ?_⟩
    rw [pro_high _ h1, pro_high _ h1] at h
    exact mul_left_cancel₀ (by exact_mod_cast (by linarith : t ≠ 0)) h
  -- mixed times
  have mixed : ∀ {t u : ℝ} (p q : ℕ), t ∈ Ico (0 : ℝ) 1 → 1 ≤ u → pro (a s p) t ≠ pro (a s q) u := by
    intro t u p q h1 h2 h
    have h3 := congrArg norm h
    rw [L.norm_high s q h2] at h3
    have h4 := L.im_high s q h2
    rw [← h] at h4
    rcases L.norm_lt s p h1.1 h1.2 with h5 | h5 <;> linarith
  rcases le_or_gt 1 t with h1 | h1
  · have h2 : 1 ≤ u := by
      by_contra h2
      exact mixed j i ⟨hu.1, not_le.1 h2⟩ h1 h.symm
    obtain ⟨rfl, h4⟩ := fin i j h1 h2 h
    refine image_congr fun r hr => ?_
    rw [pro_high _ (h1.trans hr.1), pro_high _ (h1.trans hr.1), h4]
  · have h2 : u < 1 := by
      by_contra h2
      exact mixed i j ⟨ht.1, h1⟩ (not_lt.1 h2) h
    rw [pro_low _ h1.le, pro_low _ h2.le] at h
    have h3 := cayley_inj (L.run_cl s i t) (L.run_cl s j u) h
    have hS : Same (a s i) t 1 (a s j) u 1 := by
      obtain ⟨m1, m2⟩ := L.tree s i j t ⟨ht.1, h1.le⟩ u ⟨hu.1, h2.le⟩ h3
      have of : ∀ {r v : ℝ}, 0 ≤ r → r ≤ 1 → 0 ≤ v → v ≤ 1 → (a s i).part r 1 = (a s j).part v 1 → Same (a s i) r 1 (a s j) v 1 := by
        intro r v r0 r1 v0 v1 e
        refine ⟨?_, ?_⟩
        · have := congrArg Curve.start e
          rwa [N1_1J.part_start, N1_1J.part_start] at this
        · have := congrArg Curve.trace e
          rwa [N15_1.trace_part _ r0 r1 le_rfl, N15_1.trace_part _ v0 v1 le_rfl] at this
      rcases L.open_mem s i ⟨ht.1, h1⟩ with h4 | h4
      · exact of ht.1 h1.le hu.1 h2.le (m1 h4)
      · obtain ⟨r, hr, v, hv, -, e⟩ := m2 h4
        obtain ⟨t', ht', hs, -, -⟩ := (of hr.1 (hr.2.le.trans h1.le) hv.1 (hv.2.le.trans h2.le) e).sub (L.simple s i) (L.simple s j)
          hr.1 (hr.2.le.trans h1.le) le_rfl hv.1 (hv.2.le.trans h2.le) le_rfl (t := t) ⟨hr.2.le, h1.le⟩
        have : t' = u := L.simple s j ⟨hv.1.trans ht'.1, ht'.2⟩ ⟨hu.1, h2.le⟩ (hs.1.symm.trans h3)
        exact this ▸ hs
    have hf : (a s i).finish = (a s j).finish :=
      hS.finish (L.simple s i) (L.simple s j) ht.1 h1.le le_rfl hu.1 h2.le le_rfl
    rw [← Icc_union_Icc_eq_Icc h1.le one_le_two, ← Icc_union_Icc_eq_Icc h2.le one_le_two, image_union, image_union]
    congr 1
    · have e : ∀ (c : Curve) (r : ℝ), pro c '' Icc r 1 = cayley '' (c.run '' Icc r 1) := fun c r => by
        rw [image_image]; exact image_congr fun x hx => pro_low c hx.2
      rw [e, e, hS.2]
    · refine image_congr fun r hr => ?_
      rw [pro_high _ hr.1, pro_high _ hr.1, hf]

/-- **Two arms of different colours** have only a common seed in common. -/
theorem cross' (s : Side) (i j : ℕ) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (hu : u ∈ Icc (0 : ℝ) 2)
    (h : pro (a s i) t = pro (a s.opp j) u) : i = j ∧ t = 0 ∧ u = 0 := by
  have hop : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  have h1 : t ≤ 1 := by
    by_contra h1
    have h1 := not_le.1 h1
    have h2 := congrArg norm h
    rw [L.norm_high s i h1.le] at h2
    have h3 := L.im_high s i h1.le
    rcases le_or_gt u 1 with h4 | h4
    · linarith [L.norm_low s.opp j h4]
    · have h5 := L.im_high s.opp j h4.le
      rw [← h, hop] at h5
      linarith
  have h2 : u ≤ 1 := by
    by_contra h2
    have h2 := not_le.1 h2
    have h3 := congrArg norm h
    rw [L.norm_high s.opp j h2.le] at h3
    linarith [L.norm_low s i h1]
  rw [pro_low _ h1, pro_low _ h2] at h
  have h3 := cayley_inj (L.run_cl s i t) (L.run_cl s.opp j u) h
  have h4 : (a s i).run t ∈ (a s i).trace ∩ (a s.opp j).trace := ⟨⟨t, ⟨ht.1, h1⟩, rfl⟩, h3 ▸ ⟨u, ⟨hu.1, h2⟩, rfl⟩⟩
  rw [L.cross s i j] at h4
  split_ifs at h4 with hij
  · subst hij
    refine ⟨rfl, L.simple s i ⟨ht.1, h1⟩ ⟨le_rfl, zero_le_one⟩ ?_, L.simple s.opp i ⟨hu.1, h2⟩ ⟨le_rfl, zero_le_one⟩ ?_⟩
    · rw [show (a s i).run 0 = pt (z i) from L.start s i]; exact h4
    · rw [← h3, show (a s.opp i).run 0 = pt (z i) from L.start s.opp i]; exact h4
  · exact h4.elim

end Legs

end IGBlueprint.Lib.N44_1Fin
