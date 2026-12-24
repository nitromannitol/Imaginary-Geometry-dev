import IGBlueprint.Lib.N78_2Facts

/-!
# Node 78.1, pockets: an arc of the strip, continued along the right edge

`Ends m F h₀ h u v`: `v` is the arc `u`, which ends at the height `h₀` of the right edge, continued on this edge to the height `h`. `exists_ends`: it exists.
`strip_of`: two such lines which start at one height and end at one height have nothing between them outside the open strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mpq

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Piece.N77_4 (Cross extPath extPath_mid extPath_left extPath_right uc mem_range_extPath)
open IGBlueprint.Piece.N78_LastChamber (Path)

variable {m F h₀ h h₁ : ℝ} {u v b c : ℝ → ℂ}

/-- The arc `u`, continued on the right edge from the height `h₀` to `h`. -/
structure Ends (m F h₀ h : ℝ) (u v : ℝ → ℂ) : Prop where
  cross : Cross m F v
  image : v '' Icc 0 1 = u '' Icc 0 1 ∪ {w : ℂ | w.re = m ∧ w.im ∈ uIcc h₀ h}
  last : v 1 = (m : ℂ) + (h : ℂ) * Complex.I
  time : ∃ ρ ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, v (ρ * t) = u t

theorem edge_eq {w : ℂ} {y : ℝ} (h1 : w.re = m) (h2 : w.im = y) : w = (m : ℂ) + (y : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [h1, h2]

theorem exists_ends (P : Path m F h₀ u) (hm : 0 < m) (h : ℝ) : ∃ v, Ends m F h₀ h u v := by
  have u1 : u 1 = (m : ℂ) + (h₀ : ℂ) * Complex.I := edge_eq P.one P.top
  rcases eq_or_ne h₀ h with rfl | hne
  · refine ⟨u, P.toCross, ?_, u1, 1, ⟨one_pos, le_rfl⟩, fun t _ => by rw [one_mul]⟩
    refine (union_eq_self_of_subset_right ?_).symm
    rintro w ⟨h1, h2⟩
    rw [uIcc_self, mem_singleton_iff] at h2
    exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [u1, edge_eq h1 h2]⟩
  set v : ℝ → ℂ := fun t => if t ≤ 1 / 2 then u (2 * t) else (m : ℂ) + ((h₀ + (2 * t - 1) * (h - h₀) : ℝ) : ℂ) * Complex.I with hv
  have vl : ∀ t ≤ (1/2 : ℝ), v t = u (2 * t) := fun t ht => by simp only [hv]; exact ite_eq_left ht
  have vr : ∀ t, 1/2 ≤ t → v t = (m : ℂ) + ((h₀ + (2 * t - 1) * (h - h₀) : ℝ) : ℂ) * Complex.I := fun t ht => by
    rcases ht.eq_or_lt with rfl | h1
    · rw [vl _ le_rfl, show (2:ℝ) * (1/2) = 1 by norm_num, u1]; norm_num
    · simp only [hv]; exact ite_eq_right (not_le.2 h1)
  have rr : ∀ t, 1/2 ≤ t → (v t).re = m ∧ (v t).im = h₀ + (2 * t - 1) * (h - h₀) := fun t ht => by
    rw [vr t ht]; constructor <;> simp
  have hU : Icc (0:ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hdiff : h - h₀ ≠ 0 := sub_ne_zero.2 hne.symm
  refine ⟨v, ⟨?_, ?_, ?_, ?_, (rr 1 (by norm_num)).1⟩, ?_, ?_, 1/2, ⟨by norm_num, by norm_num⟩, fun t ht => ?_⟩
  · rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (P.cont.comp (continuousOn_const.mul continuousOn_id) fun t ht => ⟨?_, ?_⟩).congr fun t ht => vl t ht.2
      · show 0 ≤ 2 * t; linarith [ht.1]
      · show 2 * t ≤ 1; linarith [ht.2]
    · refine (Continuous.continuousOn ?_).congr fun t ht => vr t ht.1
      fun_prop
  · have low : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ 1/2 → 1/2 ≤ t → v s = v t → s = t := by
      intro s hs t ht h1 h2 e
      have e1 : (u (2 * s)).re = m := by rw [← vl s h1, e]; exact (rr t h2).1
      have e2 : 2 * s = 1 := P.far _ ⟨by linarith [hs.1], by linarith⟩ e1
      have e3 := (rr s (by linarith)).2
      rw [e, (rr t h2).2] at e3
      have e4 : (2 * t - 1) * (h - h₀) = 0 := by
        have : 2 * s - 1 = 0 := by linarith
        rw [this] at e3; linarith
      have := (mul_eq_zero.1 e4).resolve_right hdiff
      linarith
    intro s hs t ht e
    rcases le_total s (1/2) with h1 | h1 <;> rcases le_total t (1/2) with h2 | h2
    · rw [vl s h1, vl t h2] at e
      have := P.inj ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ e
      linarith
    · exact low s hs t ht h1 h2 e
    · exact (low t ht s hs h2 h1 e.symm).symm
    · have e1 := (rr s h1).2
      rw [e, (rr t h2).2] at e1
      have := mul_right_cancel₀ hdiff (by linarith : (2 * t - 1) * (h - h₀) = (2 * s - 1) * (h - h₀))
      linarith
  · rw [vl 0 (by norm_num), mul_zero, P.zero]
  · intro t ht
    rcases le_total t (1/2) with h1 | h1
    · rw [vl t h1]; exact P.re _ ⟨by linarith [ht.1], by linarith⟩
    · rw [(rr t h1).1]; exact ⟨hm.le, le_rfl⟩
  · ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases le_total t (1/2) with h1 | h1
      · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (vl t h1).symm⟩
      · refine Or.inr ⟨(rr t h1).1, ?_⟩
        rw [(rr t h1).2, mem_uIcc]
        have a0 : 0 ≤ 2 * t - 1 := by linarith
        have a1 : 2 * t - 1 ≤ 1 := by linarith [ht.2]
        rcases le_total h₀ h with h2 | h2
        · left; constructor <;> nlinarith
        · right; constructor <;> nlinarith
    · rintro (⟨t, ht, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [vl _ (by linarith [ht.2])]; congr 1; ring⟩
      · set r := (w.im - h₀) / (h - h₀) with hr
        have e : r * (h - h₀) = w.im - h₀ := div_mul_cancel₀ _ hdiff
        have r01 : 0 ≤ r ∧ r ≤ 1 := by
          rcases mem_uIcc.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · have : 0 < h - h₀ := lt_of_le_of_ne (by linarith) hdiff.symm
            exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
          · have : h - h₀ < 0 := lt_of_le_of_ne (by linarith) hdiff
            exact ⟨div_nonneg_of_nonpos (by linarith) this.le, (div_le_one_of_neg this).2 (by linarith)⟩
        refine ⟨(1 + r) / 2, ⟨by linarith [r01.1], by linarith [r01.2]⟩, ?_⟩
        rw [vr _ (by linarith [r01.1]), edge_eq h1 (show w.im = h₀ + (2 * ((1 + r) / 2) - 1) * (h - h₀) by linear_combination -e)]
  · rw [vr 1 (by norm_num)]; congr 3; ring
  · rw [vl _ (by linarith [ht.2])]; congr 1; ring

/-- On the vertical lines left of the strip such a line has one height, `F`, and right of it one height, `h`. -/
theorem outer_left (C : Cross m F v) {w : ℂ} (hw : w.re < 0) : w ∈ range (extPath v) ↔ w.im = F := by
  constructor
  · intro r
    rcases mem_range_extPath.1 r with ⟨s, hs, e⟩ | ⟨t, ht, e⟩ | ⟨s, hs, e⟩
    · rw [← e, C.zero]; simp
    · rw [← e] at hw; exact absurd hw (not_lt.2 (C.re t ht).1)
    · rw [← e, Complex.add_re, Complex.ofReal_re] at hw
      linarith [(C.re 1 (right_mem_Icc.2 zero_le_one)).1]
  · intro e
    refine mem_range_extPath.2 (Or.inl ⟨w.re, hw.le, ?_⟩)
    rw [C.zero]; apply Complex.ext <;> simp [e]

theorem outer_right (C : Cross m F v) (l : (v 1).im = h) (hm : 0 < m) {w : ℂ} (hw : m < w.re) : w ∈ range (extPath v) ↔ w.im = h := by
  constructor
  · intro r
    rcases mem_range_extPath.1 r with ⟨s, hs, e⟩ | ⟨t, ht, e⟩ | ⟨s, hs, e⟩
    · rw [← e, C.zero] at hw; simp at hw; linarith
    · rw [← e] at hw; exact absurd hw (not_lt.2 (C.re t ht).2)
    · rw [← e, ← l]; simp
  · intro e
    refine mem_range_extPath.2 (Or.inr (Or.inr ⟨w.re - m, by show 0 ≤ w.re - m; linarith, ?_⟩))
    apply Complex.ext <;> simp [C.one, l, e]

/-- **What lies between the two lines is in the open strip.** -/
theorem strip_of (hm : 0 < m) (Cb : Cross m F b) (Cc : Cross m F c) (lb : (b 1).im = h) (lc : (c 1).im = h) :
    upSet (extPath b) ∩ downSet (extPath c) ⊆ {w : ℂ | w.re ∈ Ioo 0 m} := by
  have Lb := Cb.properLine hm
  have Lc := Cc.properLine hm
  -- no gap on a vertical line where both have the one height `y`
  have col : ∀ (w : ℂ) (y : ℝ), (∀ w' : ℂ, w'.re = w.re → (w' ∈ range (extPath b) ↔ w'.im = y) ∧ (w' ∈ range (extPath c) ↔ w'.im = y)) →
      w ∉ upSet (extPath b) ∩ downSet (extPath c) := by
    rintro w y H ⟨h1, h2⟩
    rcases lt_trichotomy w.im y with e | e | e
    · refine disjoint_left.1 Lb.sides.2.2.1 h1 (Lb.mem_downSet_of_ray fun t ht r => ?_)
      have := (H _ (by simp)).1.1 r
      simp at this; linarith
    · have : w ∈ upSet (extPath b) ∪ downSet (extPath b) := Or.inl h1
      rw [Lb.sides.2.2.2.1] at this
      exact this ((H w rfl).1.2 e)
    · refine disjoint_left.1 Lc.sides.2.2.1 (Lc.mem_upSet_of_ray fun t ht r => ?_) h2
      have := (H _ (by simp)).2.1 r
      simp at this; linarith
  have cl : ∀ w ∈ upSet (extPath b) ∩ downSet (extPath c), w.re ∈ Icc 0 m := by
    intro w hw
    constructor
    · by_contra hn
      exact col w F (fun w' e => ⟨outer_left Cb (by rw [e]; exact not_le.1 hn), outer_left Cc (by rw [e]; exact not_le.1 hn)⟩) hw
    · by_contra hn
      exact col w h (fun w' e => ⟨outer_right Cb lb hm (by rw [e]; exact not_le.1 hn), outer_right Cc lc hm (by rw [e]; exact not_le.1 hn)⟩) hw
  have o : IsOpen (upSet (extPath b) ∩ downSet (extPath c)) := Lb.sides.1.inter Lc.sides.2.1
  intro w hw
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 o w hw
  have mem : ∀ δ : ℝ, |δ| < r → w + (δ : ℂ) ∈ ball w r := fun δ hδ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real]; exact hδ
  have h1 := (cl _ (hr (mem (-(r/2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)))).1
  have h2 := (cl _ (hr (mem (r/2) (by rw [abs_of_pos (by linarith)]; linarith)))).2
  simp only [Complex.add_re, Complex.ofReal_re] at h1 h2
  exact ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N78_Mpq
