import IGBlueprint.Lib.N11_1FinFinA

/-!
# Node 37.4: the ends of paths

`bk F s`: the path `F` from the time `1` back to the time `s`. The curve of `F` determines the set of these curves (`bk_iff`). `bk_match`: if
two paths have the same curve and an end of one of them is an end of the curve `c`, then all short ends of the other are ends of `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinFin (upTo upTo_clock upTo_cont upTo_one clock_exists prefix_iff)

local notation "I" => unitInterval

variable {F G : ℝ → Sph} {c : Curve} {r s t u : ℝ}

/-- The path from the time `1` back to `s`. -/
def bk (F : ℝ → Sph) (s : ℝ) : Curve := Curve.ofFun fun x => F (1 + (s - 1) * x)

/-- The path backwards. -/
def bw (F : ℝ → Sph) (x : ℝ) : Sph := F (1 - x)

theorem bw_cont (hF : ContinuousOn F I) : ContinuousOn (bw F) I :=
  hF.comp (by fun_prop) fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem bk_eq (F : ℝ → Sph) (s : ℝ) : bk F s = upTo (bw F) (1 - s) := by
  unfold bk upTo bw; congr 1; funext x; congr 1; ring

theorem part_eq (c : Curve) (s : ℝ) : c.part 1 s = bk c.run s := rfl

/-- The curve of a path determines the curve of the path backwards. -/
theorem bw_run (hF : ContinuousOn F I) : Curve.ofFun (bw F) = Curve.ofFun (bw (Curve.ofFun F).run) := by
  obtain ⟨φ, h1, h2, h3, h4, h4', -, h6⟩ := clock_exists hF
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, 1 - x ∈ I := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [← upTo_one, ← upTo_one]
  refine upTo_clock (φ := fun x => 1 - φ (1 - x)) zero_le_one (by simp [h4']) (by simp [h4]) (fun x hx y hy h => ?_) ?_
    (bw_cont (N5_2Fin.continuousOn_run _)) fun x hx => ?_
  · have := h1 (hm y hy) (hm x hx) (by linarith)
    simp only; linarith
  · exact continuousOn_const.sub (h2.comp (by fun_prop) hm)
  · show F (1 - x) = (Curve.ofFun F).run (1 - (1 - φ (1 - x)))
    rw [sub_sub_cancel, h6 _ (hm x hx)]

/-- The ends of a path of the curve `c` are the curves `c.part 1 t`. -/
theorem bk_iff (hF : ContinuousOn F I) {d : Curve} : (∃ s ∈ I, d = bk F s) ↔ d.Prefix (Curve.ofFun (bw F)) := by
  rw [prefix_iff (bw_cont hF)]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, bk_eq F s⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by rw [bk_eq, sub_sub_cancel]⟩

/-- A path whose end is a constant curve is constant there. -/
theorem const_of_bk (hF : ContinuousOn F I) (hs : s ∈ I) {z : Sph} (h : bk F s = Curve.const z) : ∀ x ∈ Icc s 1, F x = F 1 := by
  have h1 : ContinuousOn (fun x => F (1 + (s - 1) * x)) I := hF.comp (by fun_prop) fun x hx => by
    constructor <;> nlinarith [hs.1, hs.2, hx.1, hx.2]
  have h2 : (bk F s).trace ⊆ {z} := by
    rw [h]; unfold Curve.const; rw [N5_2.trace_ofFun continuousOn_const]; rintro _ ⟨_, _, rfl⟩; rfl
  have h3 : ∀ x ∈ Icc s 1, F x = z := fun x hx => by
    refine h2 ?_
    unfold bk; rw [N5_2.trace_ofFun h1]
    rcases hs.2.eq_or_lt with h4 | h4
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have : x = 1 := le_antisymm hx.2 (h4 ▸ hx.1)
      simp [this]
    · refine ⟨(1 - x) / (1 - s), ⟨div_nonneg (by linarith [hx.2]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hx.1])⟩, ?_⟩
      show F (1 + (s - 1) * ((1 - x) / (1 - s))) = F x
      congr 1
      have h5 : 1 - s ≠ 0 := by linarith
      field_simp; ring
  exact fun x hx => (h3 x hx).trans (h3 1 ⟨hs.2, le_rfl⟩).symm

theorem bk_one (F : ℝ → Sph) : bk F 1 = Curve.const (F 1) := by unfold bk Curve.const; simp

/-- **An end of a path is an end of its curve.** -/
theorem bk_part (hF : ContinuousOn F I) (hs : s ∈ I) (hn : ¬ ∀ x ∈ Icc s 1, F x = F 1) :
    ∃ t ∈ Ico (0 : ℝ) 1, bk F s = (Curve.ofFun F).part 1 t := by
  have h1 := (bk_iff hF).1 ⟨s, hs, rfl⟩
  rw [bw_run hF] at h1
  obtain ⟨t, ht, h2⟩ := (bk_iff (N5_2Fin.continuousOn_run _)).2 h1
  refine ⟨t, ⟨ht.1, ht.2.lt_of_ne ?_⟩, h2⟩
  rintro rfl
  rw [bk_one] at h2
  exact hn (const_of_bk hF hs h2)

/-- Ends of ends. -/
theorem bk_scale (F : ℝ → Sph) (s r : ℝ) : upTo (fun x => F (1 + (s - 1) * x)) r = bk F (1 + (s - 1) * r) := by
  unfold upTo bk; congr 1; funext x; congr 1; ring

/-- **Two paths with the same curve.** -/
theorem bk_match (hF : ContinuousOn F I) (hG : ContinuousOn G I) (he : Curve.ofFun F = Curve.ofFun G) (hr : r ∈ I)
    (hn : ¬ ∀ x ∈ Icc r 1, F x = F 1) (hc : ∃ t ∈ Ico (0 : ℝ) 1, bk F r = c.part 1 t) (hG' : ∀ s ∈ Ico (0 : ℝ) 1, ¬ ∀ x ∈ Icc s 1, G x = G 1) :
    ∃ u ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ico u 1, ∃ t ∈ Ico (0 : ℝ) 1, bk G s = c.part 1 t := by
  have h1 := (bk_iff hF).1 ⟨r, hr, rfl⟩
  rw [bw_run hF, he, ← bw_run hG] at h1
  obtain ⟨u, hu, h2⟩ := (bk_iff hG).2 h1
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [bk_one] at h2; exact hn (const_of_bk hF hr h2)
  obtain ⟨t, ht, h3⟩ := hc
  refine ⟨u, ⟨hu.1, hu.2.lt_of_ne hu1⟩, fun s hs => ?_⟩
  have hsI : s ∈ I := ⟨hu.1.trans hs.1, hs.2.le⟩
  have hu' : (0 : ℝ) < 1 - u := by linarith [hs.1, hs.2]
  -- the shorter end of `G` is a prefix of the longer one
  have h4 : (bk G s).Prefix (bk G u) := by
    refine (prefix_iff (F := fun x => G (1 + (u - 1) * x)) (hG.comp (by fun_prop) fun x hx => ?_)).2
      ⟨(1 - s) / (1 - u), ⟨div_nonneg (by linarith [hs.2]) hu'.le, (div_le_one hu').2 (by linarith [hs.1])⟩, ?_⟩
    · constructor <;> nlinarith [hu.1, hu.2, hx.1, hx.2]
    · rw [bk_scale]; congr 1
      have := hu'.ne'
      field_simp; ring
  rw [← h2, h3, part_eq] at h4
  obtain ⟨w, hw, h5⟩ := (prefix_iff (F := fun x => c.run (1 + (t - 1) * x)) ((N5_2Fin.continuousOn_run c).comp (by fun_prop) fun x hx => by
    constructor <;> nlinarith [ht.1, ht.2, hx.1, hx.2])).1 h4
  rw [bk_scale] at h5
  refine ⟨1 + (t - 1) * w, ⟨by nlinarith [ht.1, ht.2, hw.1, hw.2], ?_⟩, h5⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero, add_zero, bk_one] at h5
    exact hG' s ⟨hsI.1, hs.2⟩ (const_of_bk hG hsI h5)
  have : 0 < w := hw.1.lt_of_ne' hw0
  nlinarith [ht.2]

end IGBlueprint.Lib.N37_4Fin
