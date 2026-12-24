import IGBlueprint.Lib.PrintedP4OSSplit
import IGBlueprint.Lib.PrintedP4OSTouch
import IGBlueprint.Lib.N30_1FinRuleContact

/-!
# Pieces of rays do not cross

Two simple arcs read from two paths which obey the pair rule do not cross each other away from finitely many points,
and a path which is locally an arc is cut into finitely many simple arcs on every compact time interval.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedRays

open Set Filter Topology Metric
open IGBlueprint IGBlueprint.PrintedIV.OneSidedCore IGBlueprint.PrintedIV.OneSidedTouch
  IGBlueprint.Lib.N30_1Fin IGBlueprint.Lib.N28_2Fin

/-- A stretch whose inner stretches do not cross a set does not cross it. -/
lemma nonCross_of_inner {σ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn σ (Icc a b)) {B : Set ℂ}
    (h : ∀ c d, a < c → c < d → d < b → NonCross B (σ '' Icc c d)) : NonCross B (σ '' Icc a b) := by
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc)
    (ε / 2) (half_pos hε)
  set e := min (δ / 2) ((b - a) / 3) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have he1 : e < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he2 : e ≤ (b - a) / 3 := min_le_right _ _
  have hsub : Icc (a + e) (b - e) ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨C, h1, h2, h3, h4⟩ := h (a + e) (b - e) (by linarith) (by linarith) (by linarith) (ε / 2) (half_pos hε)
  refine ⟨C, h1, h2, h3.trans ?_, ?_⟩
  · exact (thickening_subset_of_subset _ (image_mono hsub)).trans (thickening_mono (by linarith) _)
  · rintro _ ⟨s, hs, rfl⟩
    set s' := max (a + e) (min s (b - e)) with hs'
    have m : s' ∈ Icc (a + e) (b - e) := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have h1' : s' ≤ s + e := max_le (by linarith [hs.1]) ((min_le_left _ _).trans (by linarith))
    have h2' : s - e ≤ s' := le_trans (le_min (by linarith) (by linarith [hs.2])) (le_max_right _ _)
    have d1 : dist (σ s) (σ s') < ε / 2 := huc s hs s' (hsub m) (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    obtain ⟨c, hcC, d2⟩ := mem_thickening_iff.1 (h4 (mem_image_of_mem σ m))
    exact mem_thickening_iff.2 ⟨c, hcC, (dist_triangle _ (σ s') _).trans_lt (by linarith)⟩

/-- **Two arcs read from paths which obey the pair rule do not cross.** -/
theorem apart_of_arcs {w v x y : ℝ → ℂ} {g h : ℝ → ℝ} (A : ArcOf w x g) (B : ArcOf v y h) (hp : PairRule x y) :
    Apart w v := by
  obtain ⟨Bad, hBad, hflat⟩ := A.contact_flat B hp
  refine ⟨Bad ∪ w '' frontier (interior (w ⁻¹' (v '' Icc 0 1))),
    hBad.union ((A.overlap_finite B hp).image w), fun a b ha hab hb hZ => ?_⟩
  set W := w ⁻¹' (v '' Icc 0 1) with hW
  have hcl : IsClosed (v '' Icc (0 : ℝ) 1) := (isCompact_Icc.image B.cont).isClosed
  have hfr : ∀ s ∈ Ioo a b, s ∉ frontier (interior W) := fun s hs hf =>
    hZ s hs (Or.inr (mem_image_of_mem w hf))
  by_cases hin : (Ioo a b ∩ interior W).Nonempty
  · right
    have hsub : Ioo a b ⊆ interior W := by
      refine isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior
        (isClosed_closure (s := interior W)).isOpen_compl
        (Set.disjoint_left.2 fun s hs hs' => hs' (subset_closure hs)) (fun s hs => ?_) hin
      by_cases h1 : s ∈ closure (interior W)
      · left
        by_contra h2
        exact hfr s hs (by rw [isOpen_interior.frontier_eq]; exact ⟨h1, h2⟩)
      · exact Or.inr h1
    have h2 : Icc a b ⊆ W := by
      rw [← closure_Ioo hab.ne]
      exact closure_minimal (hsub.trans interior_subset) (hcl.preimage A.cont)
    exact image_subset_iff.2 h2
  · left
    refine nonCross_of_inner hab A.cont.continuousOn fun c d hac hcd hdb => ?_
    refine nonCross_of_sides B.cont.continuousOn B.inj (a0 := a) (b0 := b) hac hcd hdb A.cont.continuousOn
      (fun c' d' h1 h2 h3 => ?_) (fun t ht htv => ?_)
    · by_contra hcon
      push Not at hcon
      refine hin ?_
      obtain ⟨m, hm⟩ := nonempty_Ioo.2 h2
      refine ⟨m, ⟨h1.trans hm.1, hm.2.trans h3⟩, ?_⟩
      exact interior_maximal (s := W) (fun t ht => hcon t ht) isOpen_Ioo hm
    · have htab : t ∈ Ioo a b := ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt htab.1, htab.2.trans_le hb⟩
      obtain ⟨F, N, h0, hN, h0N, hline, hns⟩ := hflat t ht01 htv fun hc => hZ t htab (Or.inl hc)
      exact ⟨F, N, h0, hN, h0N, hline, hns.1, hns.2⟩

/-- The arc read from the times `a` to `b` of a path. -/
def seg (x : ℝ → ℂ) (a b : ℝ) (r : ℝ) : ℂ := x (a + (b - a) * max 0 (min r 1))

lemma seg_of_mem {x : ℝ → ℂ} {a b r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : seg x a b r = x (a + (b - a) * r) := by
  rw [seg, min_eq_left hr.2, max_eq_right hr.1]

lemma seg_time {a b r : ℝ} (hab : a ≤ b) (hr : r ∈ Icc (0 : ℝ) 1) : a + (b - a) * r ∈ Icc a b :=
  ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩

lemma seg_image {x : ℝ → ℂ} {a b : ℝ} (hab : a < b) : seg x a b '' Icc 0 1 = x '' Icc a b := by
  apply Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    rw [seg_of_mem hr]
    exact mem_image_of_mem x (seg_time hab.le hr)
  · rintro _ ⟨t, ht, rfl⟩
    have h0 : 0 < b - a := sub_pos.2 hab
    have hr : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) h0.le, (div_le_one h0).2 (by linarith [ht.2])⟩
    refine ⟨_, hr, ?_⟩
    rw [seg_of_mem hr, mul_div_cancel₀ _ h0.ne', add_sub_cancel]

lemma arcOf_seg {x : ℝ → ℂ} (hx : Continuous x) {a b : ℝ} (hab : a < b) (hi : InjOn x (Icc a b)) :
    ArcOf (seg x a b) x (fun r => a + (b - a) * r) where
  cont := hx.comp (continuous_const.add (continuous_const.mul
    (continuous_const.max (continuous_id.min continuous_const))))
  inj := fun r hr s hs he => by
    rw [seg_of_mem hr, seg_of_mem hs] at he
    have h1 := hi (seg_time hab.le hr) (seg_time hab.le hs) he
    exact mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel h1)
  low := fun t ht => by
    show x _ = x _
    rw [min_eq_left (ht.le.trans zero_le_one), max_eq_left ht.le, min_eq_left (zero_le_one' ℝ), max_self]
  high := fun t ht => by
    show x _ = x _
    rw [min_eq_right ht.le, min_self]
  clock := (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  mono := fun r _ s _ h => by
    have := mul_lt_mul_of_pos_left h (sub_pos.2 hab)
    show a + (b - a) * r < a + (b - a) * s
    linarith
  read := fun r hr => seg_of_mem (Ioo_subset_Icc_self hr)

/-- A path which is locally an arc is, on a compact time interval, finitely many simple arcs. -/
lemma exists_simple_cut {x : ℝ → ℂ} (h : ∀ s, LocArc x s) {a b : ℝ} (hab : a < b) :
    ∃ (n : ℕ) (u : Fin n → ℝ × ℝ), (∀ i, (u i).1 < (u i).2 ∧ a ≤ (u i).1 ∧ (u i).2 ≤ b ∧
      InjOn x (Icc (u i).1 (u i).2)) ∧ Icc a b ⊆ ⋃ i, Icc (u i).1 (u i).2 := by
  choose d hd hc hi using h
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := Icc a b) (c := fun s => Ioo (s - d s) (s + d s))
    isCompact_Icc (fun _ => isOpen_Ioo)
    (fun t _ => mem_iUnion.2 ⟨t, by constructor <;> linarith [hd t]⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos (sub_pos.2 hab) hδ) hn
  set e := (b - a) / n with he
  have he0 : 0 < e := div_pos (sub_pos.2 hab) hn0
  have heδ : e < δ := by
    rw [he, div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith
  have hne : (n : ℝ) * e = b - a := by rw [he]; field_simp
  have hle : ∀ i : Fin n, a + (i : ℝ) * e + e ≤ b := fun i => by
    have h1 : ((i : ℝ) + 1) ≤ n := by exact_mod_cast i.2
    nlinarith
  refine ⟨n, fun i => (a + i * e, a + i * e + e), fun i => ?_, fun t ht => ?_⟩
  · have h0 : 0 ≤ (i : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he0.le
    refine ⟨by dsimp only; linarith, by dsimp only; linarith, hle i, ?_⟩
    obtain ⟨s, hs⟩ := hball (a + i * e) ⟨by linarith, le_trans (by linarith) (hle i)⟩
    refine (hi s).mono fun r hr => Ioo_subset_Icc_self (hs ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · have hn1 : 0 < n := by exact_mod_cast hn0
    set m := min ⌊(t - a) / e⌋₊ (n - 1) with hm
    have hmn : m < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
    refine mem_iUnion.2 ⟨⟨m, hmn⟩, ?_, ?_⟩
    · have h1 : (m : ℝ) ≤ (t - a) / e := le_trans (Nat.cast_le.2 (min_le_left _ _))
        (Nat.floor_le (div_nonneg (by linarith [ht.1]) he0.le))
      rw [le_div_iff₀ he0] at h1
      dsimp only; linarith
    · dsimp only
      rcases le_total ⌊(t - a) / e⌋₊ (n - 1) with h1 | h1
      · have h2 := Nat.lt_floor_add_one ((t - a) / e)
        rw [div_lt_iff₀ he0] at h2
        rw [hm, min_eq_left h1]; linarith
      · have h2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn1]; simp
        rw [hm, min_eq_right h1, h2]; nlinarith [ht.2]

end IGBlueprint.PrintedIV.OneSidedRays
