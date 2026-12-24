import IGBlueprint.Lib.N77_4Band
import IGBlueprint.Lib.N77_4DeformGap

/-! Node 77.4, the countable cover: between two disjoint crossings there is a third one which meets
neither edge between its ends, although the two may touch the edges. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N77_4Band renaming Wall → BWall, Lt → BLt, between → bBetween, lineOf → bLineOf

namespace IGBlueprint.Lib.N77_4

open IGBlueprint

variable {m h : ℝ} {u v w : ℝ → ℂ} {z : ℂ}

/-! ### Sides of a crossing left and right of the strip -/

theorem sub_upSet {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℂ} (hS : IsPreconnected S)
    (hd : Disjoint S (range f)) (hz : z ∈ S) (hu : z ∈ upSet f) : S ⊆ upSet f := by
  obtain ⟨oU, oD, dj, cov, -⟩ := hf.sides
  refine hS.subset_left_of_subset_union oU oD dj (fun x hx => ?_) ⟨z, hz, hu⟩
  rw [cov]
  exact disjoint_left.1 hd hx

theorem sub_downSet {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℂ} (hS : IsPreconnected S)
    (hd : Disjoint S (range f)) (hz : z ∈ S) (hu : z ∈ downSet f) : S ⊆ downSet f := by
  obtain ⟨oU, oD, dj, cov, -⟩ := hf.sides
  refine hS.subset_left_of_subset_union oD oU dj.symm (fun x hx => ?_) ⟨z, hz, hu⟩
  rw [union_comm, cov]
  exact disjoint_left.1 hd hx

theorem Cross.im_of_re_neg (H : Cross m h u) (hz : z ∈ range (extPath u)) (hn : z.re < 0) :
    z.im = h := by
  rcases mem_range_extPath.1 hz with ⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [H.zero]
    simp
  · exact absurd hn (not_lt.2 (H.re t ht).1)
  · rw [add_re, H.one, ofReal_re] at hn
    have := (H.re 0 ⟨le_rfl, zero_le_one⟩)
    linarith [this.1, this.2]

theorem Cross.im_of_lt_re (H : Cross m h u) (hm : 0 < m) (hz : z ∈ range (extPath u))
    (hn : m < z.re) : z.im = (u 1).im := by
  rcases mem_range_extPath.1 hz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, -, rfl⟩
  · rw [add_re, H.zero, ofReal_re] at hn
    simp at hn
    linarith
  · exact absurd hn (not_lt.2 (H.re t ht).2)
  · simp

theorem Cross.left_mem (H : Cross m h u) (hz : z.re ≤ 0) (hi : z.im = h) :
    z ∈ range (extPath u) := by
  refine mem_range_extPath.2 (Or.inl ⟨z.re, hz, ?_⟩)
  rw [H.zero]
  apply Complex.ext <;> simp [hi]

theorem Cross.right_mem (H : Cross m h u) (hz : m ≤ z.re) (hi : z.im = (u 1).im) :
    z ∈ range (extPath u) := by
  refine mem_range_extPath.2 (Or.inr (Or.inr ⟨z.re - m, by linarith, ?_⟩))
  apply Complex.ext <;> simp [hi, H.one]

theorem Cross.side_left (H : Cross m h u) (hm : 0 < m) (hz : z.re ≤ 0)
    (hn : z ∉ range (extPath u)) :
    (h < z.im → z ∈ upSet (extPath u)) ∧ (z.im < h → z ∈ downSet (extPath u)) := by
  have hf := H.properLine hm
  set S := (fun s : ℝ => z - (s : ℂ)) '' Icc 0 1 with hS
  have Sc : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
  have zS : z ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have wS : z - 1 ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have wre : (z - 1).re < 0 := by
    simp only [sub_re, one_re]
    linarith
  have wim : (z - 1).im = z.im := by simp
  have dj : z.im ≠ h → Disjoint S (range (extPath u)) := by
    intro ne
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ hc
    rcases eq_or_lt_of_le hs.1 with e | l
    · refine hn ?_
      simpa only [← e, ofReal_zero, sub_zero] using hc
    · have := H.im_of_re_neg hc (by simp only [sub_re, ofReal_re]; linarith)
      exact ne (by simpa using this)
  constructor
  · intro l
    have w : z - 1 ∈ upSet (extPath u) := by
      refine hf.mem_upSet_of_ray fun t ht hc => ?_
      have := H.im_of_re_neg hc (by simpa using wre)
      simp at this
      linarith
    exact sub_upSet hf Sc (dj l.ne') wS w zS
  · intro l
    have w : z - 1 ∈ downSet (extPath u) := by
      refine hf.mem_downSet_of_ray fun t ht hc => ?_
      have := H.im_of_re_neg hc (by simpa using wre)
      simp at this
      linarith
    exact sub_downSet hf Sc (dj l.ne) wS w zS

theorem Cross.side_right (H : Cross m h u) (hm : 0 < m) (hz : m ≤ z.re)
    (hn : z ∉ range (extPath u)) :
    ((u 1).im < z.im → z ∈ upSet (extPath u)) ∧ (z.im < (u 1).im → z ∈ downSet (extPath u)) := by
  have hf := H.properLine hm
  set S := (fun s : ℝ => z + (s : ℂ)) '' Icc 0 1 with hS
  have Sc : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
  have zS : z ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have wS : z + 1 ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have wre : m < (z + 1).re := by
    simp only [add_re, one_re]
    linarith
  have wim : (z + 1).im = z.im := by simp
  have dj : z.im ≠ (u 1).im → Disjoint S (range (extPath u)) := by
    intro ne
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ hc
    rcases eq_or_lt_of_le hs.1 with e | l
    · refine hn ?_
      simpa only [← e, ofReal_zero, add_zero] using hc
    · have := H.im_of_lt_re hm hc (by simp only [add_re, ofReal_re]; linarith)
      exact ne (by simpa using this)
  constructor
  · intro l
    have w : z + 1 ∈ upSet (extPath u) := by
      refine hf.mem_upSet_of_ray fun t ht hc => ?_
      have := H.im_of_lt_re hm hc (by simpa using wre)
      simp at this
      linarith
    exact sub_upSet hf Sc (dj l.ne') wS w zS
  · intro l
    have w : z + 1 ∈ downSet (extPath u) := by
      refine hf.mem_downSet_of_ray fun t ht hc => ?_
      have := H.im_of_lt_re hm hc (by simpa using wre)
      simp at this
      linarith
    exact sub_downSet hf Sc (dj l.ne) wS w zS

/-! ### Trimming a crossing at its extreme contacts with the edges -/

/-- The part of `v` from the time `T0` to the time `T1`. -/
def cut (v : ℝ → ℂ) (T0 T1 s : ℝ) : ℂ := v (T0 + s * (T1 - T0))

theorem cut_image {v : ℝ → ℂ} {T0 T1 : ℝ} (hl : T0 < T1) : cut v T0 T1 '' Icc 0 1 = v '' Icc T0 T1 := by
  have e : (fun s : ℝ => T0 + s * (T1 - T0)) '' Icc 0 1 = Icc T0 T1 := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have h1 : 0 ≤ s * (T1 - T0) := mul_nonneg hs.1 (by linarith)
      have h2 : s * (T1 - T0) ≤ T1 - T0 := mul_le_of_le_one_left (by linarith) hs.2
      exact ⟨le_add_of_nonneg_right h1, by linarith⟩
    · intro t ht
      refine ⟨(t - T0) / (T1 - T0), ⟨div_nonneg (by linarith [ht.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩
      have : T1 - T0 ≠ 0 := by linarith
      show T0 + (t - T0) / (T1 - T0) * (T1 - T0) = t
      rw [div_mul_cancel₀ _ this]
      ring
  rw [← e, image_image]
  rfl

theorem Cross.trim (H : Cross m h v) (hm : 0 < m) (σ : ℝ) :
    ∃ T0 T1 : ℝ, 0 ≤ T0 ∧ T0 < T1 ∧ T1 ≤ 1 ∧ (v T0).re = 0 ∧ (v T1).re = m ∧
      (∀ s ∈ Icc T0 T1, (v s).re = 0 → σ * (v T0).im ≤ σ * (v s).im) ∧
      (∀ s ∈ Icc T0 T1, (v s).re = m → σ * (v T1).im ≤ σ * (v s).im) ∧
      σ * (v T0).im ≤ σ * h ∧ σ * (v T1).im ≤ σ * (v 1).im := by
  have rc : ContinuousOn (fun s => (v s).re) (Icc 0 1) := continuous_re.comp_continuousOn H.cont
  have ic : ContinuousOn (fun s => σ * (v s).im) (Icc 0 1) :=
    continuousOn_const.mul (continuous_im.comp_continuousOn H.cont)
  have comp : ∀ a c : ℝ, 0 ≤ a → IsCompact (Icc a 1 ∩ (fun s => (v s).re) ⁻¹' {c}) := by
    intro a c ha
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (rc.mono (Icc_subset_Icc_left ha)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have v0 : (v 0).re = 0 := by
    rw [H.zero]
    simp
  obtain ⟨T0, ⟨T0I, T0r⟩, T0m⟩ := (comp 0 0 le_rfl).exists_isMinOn
    ⟨0, ⟨le_rfl, zero_le_one⟩, v0⟩ (ic.mono inter_subset_left)
  obtain ⟨T1, ⟨T1I, T1r⟩, T1m⟩ := (comp T0 m T0I.1).exists_isMinOn
    ⟨1, ⟨T0I.2, le_rfl⟩, H.one⟩ (ic.mono (inter_subset_left.trans (Icc_subset_Icc_left T0I.1)))
  have r0 : (v T0).re = 0 := T0r
  have r1 : (v T1).re = m := T1r
  have lt : T0 < T1 := by
    refine lt_of_le_of_ne T1I.1 fun e => ?_
    rw [← e, r0] at r1
    exact hm.ne r1
  refine ⟨T0, T1, T0I.1, lt, T1I.2, r0, r1, ?_, ?_, ?_, ?_⟩
  · intro s hs e
    exact T0m ⟨⟨T0I.1.trans hs.1, hs.2.trans T1I.2⟩, e⟩
  · intro s hs e
    exact T1m ⟨⟨hs.1, hs.2.trans T1I.2⟩, e⟩
  · have := T0m (show (0:ℝ) ∈ Icc (0:ℝ) 1 ∩ _ from ⟨⟨le_rfl, zero_le_one⟩, v0⟩)
    have e : (v 0).im = h := by
      rw [H.zero]
      simp
    rw [← e]
    exact this
  · exact T1m ⟨⟨T0I.2, le_rfl⟩, H.one⟩

theorem Cross.part (H : Cross m h v) {T0 T1 : ℝ} (h0 : 0 ≤ T0) (hl : T0 < T1) (h1 : T1 ≤ 1)
    (r0 : (v T0).re = 0) (r1 : (v T1).re = m) : Cross m (v T0).im (cut v T0 T1) := by
  have maps : MapsTo (fun s => T0 + s * (T1 - T0)) (Icc 0 1) (Icc 0 1) := by
    intro s hs
    have a : 0 ≤ s * (T1 - T0) := mul_nonneg hs.1 (by linarith)
    have b : s * (T1 - T0) ≤ T1 - T0 := mul_le_of_le_one_left (by linarith) hs.2
    exact ⟨by linarith, by linarith⟩
  refine ⟨H.cont.comp (by fun_prop) maps, ?_, ?_, fun s hs => H.re _ (maps hs), ?_⟩
  · intro a ha b hb e
    have := H.inj (maps ha) (maps hb) e
    exact mul_right_cancel₀ (by linarith : T1 - T0 ≠ 0) (add_left_cancel this)
  · show v (T0 + 0 * (T1 - T0)) = _
    rw [zero_mul, add_zero]
    apply Complex.ext <;> simp [r0]
  · show (v (T0 + 1 * (T1 - T0))).re = m
    rw [one_mul, add_sub_cancel]
    exact r1

/-- The trimmed line carries the whole crossing on itself or on one side. -/
theorem trim_range (H : Cross m h v) (hm : 0 < m) {T0 T1 : ℝ} (h0 : 0 ≤ T0) (hl : T0 < T1)
    (h1 : T1 ≤ 1) (r0 : (v T0).re = 0) (r1 : (v T1).re = m) {S : Set ℂ}
    (hS : ∀ A : Set ℂ, IsPreconnected A → Disjoint A (range (extPath (cut v T0 T1))) →
      ∀ x ∈ A, x ∈ S → A ⊆ S)
    (pl : T0 ≠ 0 → extPath v (-1) ∈ S) (pr : T1 ≠ 1 → extPath v 2 ∈ S) :
    range (extPath v) ⊆ range (extPath (cut v T0 T1)) ∪ S := by
  have W := H.part h0 hl h1 r0 r1
  have hf := H.properLine hm
  have d : 0 < T1 - T0 := by linarith
  have w0 : cut v T0 T1 0 = v T0 := by simp [cut]
  have w1 : cut v T0 T1 1 = v T1 := by simp [cut]
  have on : ∀ t ∈ Icc T0 T1, v t ∈ range (extPath (cut v T0 T1)) := fun t ht => by
    refine image_subset_range_extPath _ ?_
    rw [cut_image hl]
    exact ⟨t, ht, rfl⟩
  have tI : ∀ t ∈ Icc T0 T1, t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨h0.trans ht.1, ht.2.trans h1⟩
  rintro _ ⟨t, rfl⟩
  rcases lt_or_ge t T0 with l | l
  · by_cases z0 : T0 = 0
    · have t0 : t ≤ 0 := by linarith
      refine Or.inl (mem_range_extPath.2 (Or.inl ⟨t, t0, ?_⟩))
      rw [extPath_left v t0, w0, z0]
    refine Or.inr ?_
    have dj : Disjoint (extPath v '' Iio T0) (range (extPath (cut v T0 T1))) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb⟩
      have key : ∃ c, T0 ≤ c ∧ extPath v c = extPath (cut v T0 T1) b := by
        rcases le_or_gt b 0 with b0 | b0
        · rcases eq_or_lt_of_le b0 with e | l'
          · refine ⟨T0, le_rfl, ?_⟩
            rw [e, extPath_mid _ ⟨le_rfl, zero_le_one⟩, w0, extPath_mid v (tI T0 ⟨le_rfl, hl.le⟩)]
          · exfalso
            have bre : (extPath (cut v T0 T1) b).re < 0 := by
              rw [W.re_left b0]
              exact l'
            have bim := W.im_of_re_neg ⟨b, rfl⟩ bre
            have are : (extPath v a).re < 0 := by rw [← hb]; exact bre
            have aim := H.im_of_re_neg ⟨a, rfl⟩ are
            rw [hb, aim] at bim
            refine z0 (H.inj (tI T0 ⟨le_rfl, hl.le⟩) ⟨le_rfl, zero_le_one⟩ ?_)
            rw [H.zero]
            apply Complex.ext <;> simp [r0, ← bim]
        rcases le_or_gt b 1 with b1 | b1
        · have c : T0 + b * (T1 - T0) ∈ Icc T0 T1 := by
            have p : 0 ≤ b * (T1 - T0) := mul_nonneg b0.le d.le
            have q : b * (T1 - T0) ≤ T1 - T0 := mul_le_of_le_one_left d.le b1
            exact ⟨by linarith, by linarith⟩
          refine ⟨_, c.1, ?_⟩
          rw [extPath_mid v (tI _ c), extPath_mid _ ⟨b0.le, b1⟩]
          rfl
        · refine ⟨T1 + (b - 1), by linarith, ?_⟩
          have bre : m < (extPath (cut v T0 T1) b).re := by
            rw [W.re_right b1.le]
            linarith
          have are : m < (extPath v a).re := by rw [← hb]; exact bre
          have a1 : 1 < a := by
            by_contra c
            have : (extPath v a).re ≤ m := by
              rcases le_or_gt a 0 with a0 | a0
              · rw [H.re_left a0]; linarith
              · rw [extPath_mid v ⟨a0.le, not_lt.1 c⟩]; exact (H.re a ⟨a0.le, not_lt.1 c⟩).2
            linarith
          have : T0 ≤ 1 := hl.le.trans h1
          have : a < T0 := ha
          linarith
      obtain ⟨c, hc, e⟩ := key
      rw [hb] at e
      have := hf.inj e
      exact absurd (mem_Iio.1 ha) (not_lt.2 (this ▸ hc))
    have mem : extPath v (-1) ∈ extPath v '' Iio T0 :=
      ⟨-1, show (-1:ℝ) < T0 by linarith, rfl⟩
    exact hS _ (isPreconnected_Iio.image _ hf.cont.continuousOn) dj _ mem (pl z0) ⟨t, l, rfl⟩
  rcases le_or_gt t T1 with l1 | l1
  · rw [extPath_mid v (tI t ⟨l, l1⟩)]
    exact Or.inl (on t ⟨l, l1⟩)
  by_cases z1 : T1 = 1
  · have t1 : 1 ≤ t := by linarith
    refine Or.inl (mem_range_extPath.2 (Or.inr (Or.inr ⟨t - 1, by linarith, ?_⟩)))
    rw [extPath_right v t1, w1, z1]
  refine Or.inr ?_
  have T11 : T1 < 1 := lt_of_le_of_ne h1 z1
  have dj : Disjoint (extPath v '' Ioi T1) (range (extPath (cut v T0 T1))) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb⟩
    have ha' : T1 < a := ha
    have key : ∃ c, c ≤ T1 ∧ extPath v c = extPath (cut v T0 T1) b := by
      rcases le_or_gt 1 b with b1 | b1
      · rcases eq_or_lt_of_le b1 with e | l'
        · refine ⟨T1, le_rfl, ?_⟩
          rw [← e, extPath_mid _ ⟨zero_le_one, le_rfl⟩, w1, extPath_mid v (tI T1 ⟨hl.le, le_rfl⟩)]
        · exfalso
          have bre : m < (extPath (cut v T0 T1) b).re := by
            rw [W.re_right b1]
            linarith
          have bim := W.im_of_lt_re hm ⟨b, rfl⟩ bre
          have are : m < (extPath v a).re := by rw [← hb]; exact bre
          have aim := H.im_of_lt_re hm ⟨a, rfl⟩ are
          rw [hb, aim, w1] at bim
          refine z1 (H.inj (tI T1 ⟨hl.le, le_rfl⟩) ⟨zero_le_one, le_rfl⟩ ?_)
          apply Complex.ext
          · rw [r1, H.one]
          · exact bim.symm
      rcases le_or_gt 0 b with b0 | b0
      · have c : T0 + b * (T1 - T0) ∈ Icc T0 T1 := by
          have p : 0 ≤ b * (T1 - T0) := mul_nonneg b0 d.le
          have q : b * (T1 - T0) ≤ T1 - T0 := mul_le_of_le_one_left d.le b1.le
          exact ⟨by linarith, by linarith⟩
        refine ⟨_, c.2, ?_⟩
        rw [extPath_mid v (tI _ c), extPath_mid _ ⟨b0, b1.le⟩]
        rfl
      · exfalso
        have bre : (extPath (cut v T0 T1) b).re < 0 := by
          rw [W.re_left b0.le]
          exact b0
        have are : (extPath v a).re < 0 := by rw [← hb]; exact bre
        have a0 : a < 0 := by
          by_contra c
          have : 0 ≤ (extPath v a).re := by
            rcases le_or_gt 1 a with a1 | a1
            · rw [H.re_right a1]; linarith
            · rw [extPath_mid v ⟨not_lt.1 c, a1.le⟩]; exact (H.re a ⟨not_lt.1 c, a1.le⟩).1
          linarith
        linarith
    obtain ⟨c, hc, e⟩ := key
    rw [hb] at e
    have := hf.inj e
    exact absurd ha' (not_lt.2 (this ▸ hc))
  have mem : extPath v 2 ∈ extPath v '' Ioi T1 := ⟨2, show T1 < (2:ℝ) by linarith, rfl⟩
  exact hS _ (isPreconnected_Ioi.image _ hf.cont.continuousOn) dj _ mem (pr z1) ⟨t, l1, rfl⟩

/-! ### The squeeze -/

/-- Moves the two margins of width `1` around `[0, m]` into the margins of width `η` inside. -/
def squeeze (m η x : ℝ) : ℝ := min (max x (η * (x + 1) / (η + 1))) (m - η * (m + 1 - x) / (η + 1))

theorem squeeze_spec {m η : ℝ} (hη : 0 < η) (hm : 2 * η ≤ m) :
    StrictMono (squeeze m η) ∧ Continuous (squeeze m η) ∧ squeeze m η (-1) = 0 ∧
      squeeze m η (m + 1) = m ∧
      (∀ x, x < η → max x (squeeze m η x) ≤ η ∧ x ≤ squeeze m η x) ∧
      (∀ x, η ≤ x → x ≤ m - η → squeeze m η x = x) ∧
      (∀ x, m - η < x → m - η ≤ squeeze m η x ∧ squeeze m η x ≤ x) := by
  have p : (0:ℝ) < η + 1 := by linarith
  set L : ℝ → ℝ := fun x => η * (x + 1) / (η + 1) with hL
  set R : ℝ → ℝ := fun x => m - η * (m + 1 - x) / (η + 1) with hR
  have Lm : StrictMono L := fun a b hab =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hη) p
  have Rm : StrictMono R := fun a b hab =>
    sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hη) p) m
  have Lx : ∀ x, L x - x = (η - x) / (η + 1) := fun x => by
    simp only [hL]
    field_simp
    ring
  have Rx : ∀ x, R x - x = (m - x - η) / (η + 1) := fun x => by
    simp only [hR]
    field_simp
    ring
  have RL : ∀ x, R x - L x = (m - 2 * η) / (η + 1) := fun x => by
    simp only [hL, hR]
    field_simp
    ring
  have Le : ∀ x, L x ≤ R x := fun x => by
    have : 0 ≤ (m - 2 * η) / (η + 1) := div_nonneg (by linarith) p.le
    linarith [RL x]
  have low : ∀ x, x < η → squeeze m η x = L x ∧ x < L x ∧ L x < η := by
    intro x hx
    have a : x < L x := by
      have : 0 < (η - x) / (η + 1) := div_pos (by linarith) p
      linarith [Lx x]
    have b : L x < η := by
      have e : L η = η := by
        simp only [hL]
        field_simp
      exact (Lm hx).trans_eq e
    refine ⟨?_, a, b⟩
    show min (max x (L x)) (R x) = L x
    rw [max_eq_right a.le, min_eq_left (Le x)]
  have mid : ∀ x, η ≤ x → x ≤ m - η → squeeze m η x = x := by
    intro x h1 h2
    have a : L x ≤ x := by
      have : (η - x) / (η + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) p.le
      linarith [Lx x]
    have b : x ≤ R x := by
      have : 0 ≤ (m - x - η) / (η + 1) := div_nonneg (by linarith) p.le
      linarith [Rx x]
    show min (max x (L x)) (R x) = x
    rw [max_eq_left a, min_eq_left b]
  have high : ∀ x, m - η < x → squeeze m η x = R x ∧ m - η < R x ∧ R x < x := by
    intro x hx
    have a : R x < x := by
      have : (m - x - η) / (η + 1) < 0 := div_neg_of_neg_of_pos (by linarith) p
      linarith [Rx x]
    have b : m - η < R x := by
      have e : R (m - η) = m - η := by
        simp only [hR]
        field_simp
        ring
      exact e.symm.trans_lt (Rm hx)
    have c : L x ≤ x := by
      have : (η - x) / (η + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) p.le
      linarith [Lx x]
    refine ⟨?_, b, a⟩
    show min (max x (L x)) (R x) = R x
    rw [max_eq_left c, min_eq_right a.le]
  refine ⟨?_, ?_, ?_, ?_, ?_, mid, ?_⟩
  · exact fun x y l => min_lt_min (max_lt_max l (Lm l)) (Rm l)
  · show Continuous fun x => min (max x (η * (x + 1) / (η + 1))) (m - η * (m + 1 - x) / (η + 1))
    fun_prop
  · rw [(low (-1) (by linarith)).1]
    simp [hL]
  · rw [(high (m + 1) (by linarith)).1]
    simp [hR]
  · intro x hx
    obtain ⟨e, a, b⟩ := low x hx
    rw [e]
    exact ⟨max_le hx.le b.le, a.le⟩
  · intro x hx
    obtain ⟨e, a, b⟩ := high x hx
    rw [e]
    exact ⟨a.le, b.le⟩

/-! ### The arc bBetween -/

theorem dist_re (a b y : ℝ) : dist ((a : ℂ) + y * I) ((b : ℂ) + y * I) = |a - b| := by
  rw [dist_add_right, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem closed_line {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨hU, hD, -, hcov, -⟩ := hf.sides
  rw [← isOpen_compl_iff, ← hcov]
  exact hU.union hD

theorem proper_one {f : ℝ → ℂ} (hf : ProperLine f) : ProperLine (fun t => f t + 1) := by
  refine ⟨hf.cont.add continuous_const, fun a b e => hf.inj (add_right_cancel e), ?_, ?_⟩
  · have := tendsto_atBot_add_const_right atBot (1:ℝ) hf.lo
    exact this.congr fun t => by simp
  · have := tendsto_atTop_add_const_right atTop (1:ℝ) hf.hi
    exact this.congr fun t => by simp

theorem Cross.wall (H : Cross m h u) (hm : 0 < m) :
    BWall (m + 2) h (u 1).im (fun t => extPath u t + 1) := by
  have mem : ∀ z : ℂ, z ∈ range (fun t => extPath u t + 1) ↔ z - 1 ∈ range (extPath u) := by
    intro z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp⟩
    · rintro ⟨t, e⟩
      exact ⟨t, by simp [e]⟩
  refine ⟨proper_one (H.properLine hm), fun z hz => ?_, fun z hz => ?_⟩
  · have r : (z - 1).re < 0 := by
      simp only [sub_re, one_re]
      linarith
    rw [mem]
    constructor
    · intro c
      simpa using H.im_of_re_neg c r
    · intro c
      exact H.left_mem r.le (by simpa using c)
  · have r : m < (z - 1).re := by
      simp only [sub_re, one_re]
      linarith
    rw [mem]
    constructor
    · intro c
      simpa using H.im_of_lt_re hm c r
    · intro c
      exact H.right_mem r.le (by simpa using c)

/-- Between two disjoint crossings, which may touch the edges, there is a crossing which meets the
edges only at its ends. -/
theorem squeeze_between {m a0 c0 : ℝ} {u v : ℝ → ℂ} (hm : 0 < m) (U : Cross m a0 u)
    (V : Cross m c0 v) (l0 : a0 < c0) (l1 : (u 1).im < (v 1).im)
    (dj : Disjoint (range (extPath u)) (range (extPath v))) :
    ∃ y0 ∈ Ioo a0 c0, ∃ w : ℝ → ℂ, Cross m y0 w ∧ (∀ t ∈ Ioo (0:ℝ) 1, (w t).re ∈ Ioo 0 m) ∧
      (w 1).im ∈ Ioo (u 1).im (v 1).im ∧
      Disjoint (range (extPath u)) (range (extPath w)) ∧
      Disjoint (range (extPath w)) (range (extPath v)) := by
  have fu := U.properLine hm
  have fv := V.properLine hm
  have uv : ∀ x, x ∈ range (extPath u) → x ∉ range (extPath v) := fun x hx => disjoint_left.1 dj hx
  -- the two edges' points of the two crossings
  have ptv0 : extPath v (-1) = -1 + (c0 : ℂ) * I := by
    rw [extPath_left v (by norm_num), V.zero]
    push_cast
    ring
  have ptu0 : extPath u (-1) = -1 + (a0 : ℂ) * I := by
    rw [extPath_left u (by norm_num), U.zero]
    push_cast
    ring
  have re2 : ∀ {h : ℝ} {x : ℝ → ℂ}, Cross m h x → m ≤ (extPath x 2).re ∧
      (extPath x 2).im = (x 1).im := by
    intro h x X
    rw [extPath_right x one_le_two]
    refine ⟨?_, by simp⟩
    rw [add_re, X.one, ofReal_re]
    linarith
  -- trimming
  obtain ⟨S0, S1, S0n, Sl, S1n, sr0, sr1, sm0, sm1, se0, se1⟩ := U.trim hm (-1)
  obtain ⟨T0, T1, T0n, Tl, T1n, tr0, tr1, tm0, tm1, te0, te1⟩ := V.trim hm 1
  set α0 := (u S0).im with hα0
  set α1 := (u S1).im with hα1
  set γ0 := (v T0).im with hγ0
  set γ1 := (v T1).im with hγ1
  have a0α : a0 ≤ α0 := by linarith
  have a1α : (u 1).im ≤ α1 := by linarith
  have γc0 : γ0 ≤ c0 := by linarith
  have γc1 : γ1 ≤ (v 1).im := by linarith
  set u' := cut u S0 S1 with hu'
  set v' := cut v T0 T1 with hv'
  have U' : Cross m α0 u' := U.part S0n Sl S1n sr0 sr1
  have V' : Cross m γ0 v' := V.part T0n Tl T1n tr0 tr1
  have u'1 : u' 1 = u S1 := by simp [hu', cut]
  have v'1 : v' 1 = v T1 := by simp [hv', cut]
  have S0I : S0 ∈ Icc (0:ℝ) 1 := ⟨S0n, Sl.le.trans S1n⟩
  have S1I : S1 ∈ Icc (0:ℝ) 1 := ⟨S0n.trans Sl.le, S1n⟩
  have T0I : T0 ∈ Icc (0:ℝ) 1 := ⟨T0n, Tl.le.trans T1n⟩
  have T1I : T1 ∈ Icc (0:ℝ) 1 := ⟨T0n.trans Tl.le, T1n⟩
  have onu : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ range (extPath u) := fun t ht =>
    ⟨t, extPath_mid u ht⟩
  have onv : ∀ t ∈ Icc (0:ℝ) 1, v t ∈ range (extPath v) := fun t ht =>
    ⟨t, extPath_mid v ht⟩
  -- the order of the contacts
  have udown : range (extPath u) ⊆ downSet (extPath v) := by
    have p : extPath u (-1) ∈ downSet (extPath v) := by
      refine (V.side_left hm (by rw [ptu0]; simp) (uv _ ⟨-1, rfl⟩)).2 ?_
      rw [ptu0]
      simpa using l0
    exact sub_downSet fv (isPreconnected_range fu.cont) dj ⟨-1, rfl⟩ p
  have vup : range (extPath v) ⊆ upSet (extPath u) := by
    have p : extPath v (-1) ∈ upSet (extPath u) := by
      refine (U.side_left hm (by rw [ptv0]; simp) (fun c => uv _ c ⟨-1, rfl⟩)).1 ?_
      rw [ptv0]
      simpa using l0
    exact sub_upSet fu (isPreconnected_range fv.cont) dj.symm ⟨-1, rfl⟩ p
  obtain ⟨-, -, dju, -⟩ := fu.sides
  obtain ⟨-, -, djv, -⟩ := fv.sides
  have α0c : α0 < c0 := by
    have mem := onu S0 S0I
    rcases lt_trichotomy α0 c0 with l | e | l
    · exact l
    · exact absurd (V.left_mem sr0.le e) (uv _ mem)
    · have := (V.side_left hm sr0.le (uv _ mem)).1 l
      exact (djv.le_bot ⟨this, udown mem⟩).elim
  have α1c : α1 < (v 1).im := by
    have mem := onu S1 S1I
    rcases lt_trichotomy α1 (v 1).im with l | e | l
    · exact l
    · exact absurd (V.right_mem sr1.ge e) (uv _ mem)
    · have := (V.side_right hm sr1.ge (uv _ mem)).1 l
      exact (djv.le_bot ⟨this, udown mem⟩).elim
  have aγ0 : a0 < γ0 := by
    have mem := onv T0 T0I
    rcases lt_trichotomy a0 γ0 with l | e | l
    · exact l
    · exact absurd mem (uv _ (U.left_mem tr0.le e.symm))
    · have := (U.side_left hm tr0.le (fun c => uv _ c mem)).2 l
      exact (dju.le_bot ⟨vup mem, this⟩).elim
  have aγ1 : (u 1).im < γ1 := by
    have mem := onv T1 T1I
    rcases lt_trichotomy (u 1).im γ1 with l | e | l
    · exact l
    · exact absurd mem (uv _ (U.right_mem tr1.ge e.symm))
    · have := (U.side_right hm tr1.ge (fun c => uv _ c mem)).2 l
      exact (dju.le_bot ⟨vup mem, this⟩).elim
  -- the trimmed lines
  have fu' := U'.properLine hm
  have fv' := V'.properLine hm
  have imu : u '' Icc S0 S1 ⊆ range (extPath u) := by
    rintro _ ⟨t, ht, rfl⟩
    exact onu t ⟨S0n.trans ht.1, ht.2.trans S1n⟩
  have imv : v '' Icc T0 T1 ⊆ range (extPath v) := by
    rintro _ ⟨t, ht, rfl⟩
    exact onv t ⟨T0n.trans ht.1, ht.2.trans T1n⟩
  -- the trimmed `u` against the whole `v`
  have u'v : Disjoint (range (extPath u')) (range (extPath v)) := by
    refine disjoint_left.2 fun x hx hv => ?_
    rcases mem_range_extPath.1 hx with ⟨s, hs, e⟩ | c | ⟨s, hs, e⟩
    · rcases eq_or_lt_of_le hs with s0 | s0
      · rw [s0, ofReal_zero, add_zero] at e
        have : u' 0 = u S0 := by simp [hu', cut]
        rw [this] at e
        exact uv _ (e ▸ onu S0 S0I) hv
      · have xr : x.re < 0 := by rw [← e, U'.zero]; simpa using s0
        have xi : x.im = α0 := by rw [← e, U'.zero]; simp
        have := V.im_of_re_neg hv xr
        exact α0c.ne (xi.symm.trans this)
    · rw [hu', cut_image Sl] at c
      exact uv _ (imu c) hv
    · rcases eq_or_lt_of_le hs with s0 | s0
      · rw [← s0, ofReal_zero, add_zero, u'1] at e
        exact uv _ (e ▸ onu S1 S1I) hv
      · have xr : m < x.re := by
          rw [← e, add_re, U'.one, ofReal_re]
          linarith
        have xi : x.im = α1 := by rw [← e, u'1]; simp [hα1]
        have := V.im_of_lt_re hm hv xr
        exact α1c.ne (xi.symm.trans this)
  have vu' : range (extPath v) ⊆ upSet (extPath u') := by
    have p : extPath v (-1) ∈ upSet (extPath u') := by
      refine (U'.side_left hm (by rw [ptv0]; simp) (fun c => ?_)).1 ?_
      · exact disjoint_left.1 u'v c ⟨-1, rfl⟩
      · rw [ptv0]
        simpa using α0c
    exact sub_upSet fu' (isPreconnected_range fv.cont) u'v.symm ⟨-1, rfl⟩ p
  obtain ⟨-, -, dju', -⟩ := fu'.sides
  have αγ0 : α0 < γ0 := by
    have mem := onv T0 T0I
    have off : v T0 ∉ range (extPath u') := fun c => disjoint_left.1 u'v c mem
    rcases lt_trichotomy α0 γ0 with l | e | l
    · exact l
    · exact absurd (U'.left_mem tr0.le e.symm) off
    · have := (U'.side_left hm tr0.le off).2 l
      exact (dju'.le_bot ⟨vu' mem, this⟩).elim
  have αγ1 : α1 < γ1 := by
    have mem := onv T1 T1I
    have off : v T1 ∉ range (extPath u') := fun c => disjoint_left.1 u'v c mem
    rcases lt_trichotomy α1 γ1 with l | e | l
    · exact l
    · refine absurd (U'.right_mem tr1.ge ?_) off
      rw [u'1]
      exact e.symm
    · have := (U'.side_right hm tr1.ge off).2 (by rw [u'1]; exact l)
      exact (dju'.le_bot ⟨vu' mem, this⟩).elim
  have u'v' : Disjoint (range (extPath u')) (range (extPath v')) := by
    refine disjoint_left.2 fun x hx hv => ?_
    rcases mem_range_extPath.1 hv with ⟨s, hs, e⟩ | c | ⟨s, hs, e⟩
    · rcases eq_or_lt_of_le hs with s0 | s0
      · rw [s0, ofReal_zero, add_zero] at e
        have : v' 0 = v T0 := by simp [hv', cut]
        rw [this] at e
        exact disjoint_left.1 u'v hx (e ▸ onv T0 T0I)
      · have xr : x.re < 0 := by rw [← e, V'.zero]; simpa using s0
        have xi : x.im = γ0 := by rw [← e, V'.zero]; simp
        have := U'.im_of_re_neg hx xr
        exact αγ0.ne (this.symm.trans xi)
    · rw [hv', cut_image Tl] at c
      exact disjoint_left.1 u'v hx (imv c)
    · rcases eq_or_lt_of_le hs with s0 | s0
      · rw [← s0, ofReal_zero, add_zero, v'1] at e
        exact disjoint_left.1 u'v hx (e ▸ onv T1 T1I)
      · have xr : m < x.re := by
          rw [← e, add_re, V'.one, ofReal_re]
          linarith
        have xi : x.im = γ1 := by rw [← e, v'1]; simp [hγ1]
        have := U'.im_of_lt_re hm hx xr
        rw [u'1] at this
        exact αγ1.ne (this.symm.trans xi)
  -- the arc in the wider strip
  have lt : BLt (m + 2) α0 α1 γ0 γ1 (fun t => extPath u' t + 1) (fun t => extPath v' t + 1) := by
    have wu := U'.wall hm
    have wv := V'.wall hm
    rw [u'1] at wu
    rw [v'1] at wv
    refine ⟨wu, wv, αγ0, αγ1, disjoint_left.2 ?_⟩
    rintro _ ⟨a, rfl⟩ ⟨b, e⟩
    exact disjoint_left.1 u'v' ⟨a, rfl⟩ ⟨b, add_right_cancel e⟩
  set y0 := (α0 + γ0) / 2 with hy0
  set y1 := (α1 + γ1) / 2 with hy1
  have y0I : y0 ∈ Ioo α0 γ0 := ⟨by rw [hy0]; linarith, by rw [hy0]; linarith⟩
  have y1I : y1 ∈ Ioo α1 γ1 := ⟨by rw [hy1]; linarith, by rw [hy1]; linarith⟩
  have m2 : 0 < m + 2 := by linarith
  obtain ⟨s, L, lt1, lt2⟩ := bBetween m2 lt y0I y1I
  set p : ℝ → ℂ := fun t => bLineOf s t - 1 with hp
  have pc : Continuous p := L.proper.cont.sub continuous_const
  have pinj : Function.Injective p := fun a b e => L.proper.inj (sub_left_inj.1 e)
  have ps : ∀ t ∈ unitInterval, p t = IGBlueprint.value (s.run t) - 1 := by
    intro t ht
    have : bLineOf s t = IGBlueprint.value (s.run t) := by
      rw [bLineOf, if_neg (not_lt.2 ht.1), if_pos ht.2]
    simp only [hp, this]
  have p0 : p 0 = -1 + (y0 : ℂ) * I := by
    rw [ps 0 ⟨le_rfl, zero_le_one⟩, show s.run 0 = s.start from rfl, L.cross.start]
    show (y0 : ℂ) * I - 1 = _
    ring
  have p1 : p 1 = ((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * I := by
    rw [ps 1 ⟨zero_le_one, le_rfl⟩, show s.run 1 = s.finish from rfl, L.cross.finish]
    show ((m + 2 : ℝ) : ℂ) + (y1 : ℂ) * I - 1 = _
    push_cast
    ring
  have popen : ∀ t ∈ Ioo (0:ℝ) 1, (p t).re ∈ Ioo (-1) (m + 1) := by
    intro t ht
    obtain ⟨x, hx, e⟩ := L.cross.inside ⟨t, ht, rfl⟩
    have : p t = x - 1 := by
      rw [ps t (Ioo_subset_Icc_self ht), ← e]
      rfl
    rw [this]
    simp only [sub_re, one_re]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have pre : ∀ t ∈ Icc (0:ℝ) 1, (p t).re ∈ Icc (-1) (m + 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with e | l
    · rw [← e, p0]
      refine ⟨by simp, ?_⟩
      simp
      linarith
    rcases eq_or_lt_of_le ht.2 with e | l'
    · rw [e, p1]
      refine ⟨?_, by simp⟩
      simp
      linarith
    exact Ioo_subset_Icc_self (popen t ⟨l, l'⟩)
  have pup : ∀ t, p t ∈ upSet (extPath u') ∧ p t ∈ downSet (extPath v') := by
    have shift : ∀ (f : ℝ → ℂ), ProperLine f → ∀ z : ℂ,
        (z + 1 ∈ upSet (fun t => f t + 1) → z ∈ upSet f) ∧
        (z + 1 ∈ downSet (fun t => f t + 1) → z ∈ downSet f) := by
      intro f hf z
      have key : ∀ a b : ℂ, a + 1 ∈ connectedComponentIn (range fun t => f t + 1)ᶜ (b + 1) →
          a ∈ connectedComponentIn (range f)ᶜ b := by
        intro a b hab
        set C := connectedComponentIn (range fun t => f t + 1)ᶜ (b + 1) with hC
        have bC : b + 1 ∈ (range fun t => f t + 1)ᶜ :=
          connectedComponentIn_nonempty_iff.1 ⟨_, hab⟩
        have img : IsPreconnected ((fun z => z - 1) '' C) :=
          isPreconnected_connectedComponentIn.image _ (by fun_prop)
        refine img.subset_connectedComponentIn (x := b)
          ⟨b + 1, mem_connectedComponentIn bC, by ring⟩ ?_ ⟨a + 1, hab, by ring⟩
        rintro _ ⟨c, hc, rfl⟩ ⟨t, e⟩
        refine connectedComponentIn_subset _ _ hc ⟨t, ?_⟩
        show f t + 1 = c
        rw [e]
        ring
      obtain ⟨oU, oD, dj0, cov, pU, pD, ⟨Y, hY⟩, ⟨Y', hY'⟩, -⟩ := hf.sides'
      obtain ⟨oU1, oD1, dj1, cov1, -⟩ := (proper_one hf).sides
      have off : z + 1 ∈ (range fun t => f t + 1)ᶜ → z ∈ (range f)ᶜ := by
        rintro hz ⟨t, e⟩
        exact hz ⟨t, by simp [e]⟩
      have img : ∀ (A : Set ℂ), IsPreconnected A → Disjoint A (range f) →
          IsPreconnected ((fun x => x + 1) '' A) ∧
            Disjoint ((fun x => x + 1) '' A) (range fun t => f t + 1) := by
        intro A hA hd
        refine ⟨hA.image _ (by fun_prop), disjoint_left.2 ?_⟩
        rintro _ ⟨a, ha, rfl⟩ ⟨t, e⟩
        exact disjoint_left.1 hd ha ⟨t, add_right_cancel e⟩
      have dU : Disjoint (upSet f) (range f) := disjoint_left.2 fun x hx c =>
        (show x ∈ (range f)ᶜ from cov ▸ Or.inl hx) c
      have dD : Disjoint (downSet f) (range f) := disjoint_left.2 fun x hx c =>
        (show x ∈ (range f)ᶜ from cov ▸ Or.inr hx) c
      -- far points tell which side the shifted side is
      have far : ∀ (g : ℝ → ℂ), ProperLine g → Disjoint (upSet g) (downSet g) ∧
          upSet g ∪ downSet g = (range g)ᶜ := fun g hg => ⟨hg.sides.2.2.1, hg.sides.2.2.2.1⟩
      have upmap : (fun x => x + 1) '' upSet f ⊆ upSet (fun t => f t + 1) := by
        obtain ⟨c, d⟩ := img _ pU dU
        obtain ⟨H, hH⟩ := hf.exists_im_bound (-1) 0
        set h := max (max Y H) 0 + 1 with hh
        have h1 : Y ≤ h := by
          have := le_max_left Y H
          have := le_max_left (max Y H) 0
          linarith
        have h2 : H < h := by
          have := le_max_right Y H
          have := le_max_left (max Y H) 0
          linarith
        have mem : (h : ℂ) * I + 1 ∈ upSet (fun t => f t + 1) := by
          refine (proper_one hf).mem_upSet_of_ray fun t ht => ?_
          rintro ⟨r, e⟩
          have e1 := congrArg Complex.re e
          have e2 := congrArg Complex.im e
          simp at e1 e2
          have := hH r ⟨by linarith, by linarith⟩
          have := le_abs_self (f r).im
          linarith
        exact sub_upSet (proper_one hf) c d ⟨_, hY h h1, rfl⟩ mem
      have downmap : (fun x => x + 1) '' downSet f ⊆ downSet (fun t => f t + 1) := by
        obtain ⟨c, d⟩ := img _ pD dD
        obtain ⟨H, hH⟩ := hf.exists_im_bound (-1) 0
        set h := min (min Y' (-H)) 0 - 1 with hh
        have h1 : h ≤ Y' := by
          have := min_le_left Y' (-H)
          have := min_le_left (min Y' (-H)) 0
          linarith
        have h2 : h < -H := by
          have := min_le_right Y' (-H)
          have := min_le_left (min Y' (-H)) 0
          linarith
        have mem : (h : ℂ) * I + 1 ∈ downSet (fun t => f t + 1) := by
          refine (proper_one hf).mem_downSet_of_ray fun t ht => ?_
          rintro ⟨r, e⟩
          have e1 := congrArg Complex.re e
          have e2 := congrArg Complex.im e
          simp at e1 e2
          have := hH r ⟨by linarith, by linarith⟩
          have := neg_abs_le (f r).im
          linarith
        exact sub_downSet (proper_one hf) c d ⟨_, hY' h h1, rfl⟩ mem
      constructor
      · intro hz
        have nr : z ∈ (range f)ᶜ := off (cov1 ▸ Or.inl hz)
        rw [← cov] at nr
        rcases nr with u | d
        · exact u
        · exact (dj1.le_bot ⟨hz, downmap ⟨z, d, rfl⟩⟩).elim
      · intro hz
        have nr : z ∈ (range f)ᶜ := off (cov1 ▸ Or.inr hz)
        rw [← cov] at nr
        rcases nr with u | d
        · exact (dj1.le_bot ⟨upmap ⟨z, u, rfl⟩, hz⟩).elim
        · exact d
    intro t
    have e : p t + 1 = bLineOf s t := by simp [hp]
    refine ⟨(shift _ fu' _).1 ?_, (shift _ fv' _).2 ?_⟩
    · rw [e]
      exact lt1.range_hi m2 ⟨t, rfl⟩
    · rw [e]
      exact lt2.range_lo m2 ⟨t, rfl⟩
  have pu : ∀ t, p t ∉ range (extPath u') := fun t c => by
    have := (pup t).1
    obtain ⟨-, -, -, cov, -⟩ := fu'.sides
    exact (show p t ∈ (range (extPath u'))ᶜ from cov ▸ Or.inl this) c
  have pv : ∀ t, p t ∉ range (extPath v') := fun t c => by
    have := (pup t).2
    obtain ⟨-, -, -, cov, -⟩ := fv'.sides
    exact (show p t ∈ (range (extPath v'))ᶜ from cov ▸ Or.inr this) c
  set F := range (extPath u') ∪ range (extPath v') with hF
  have Fc : IsClosed F := (closed_line fu').union (closed_line fv')
  -- the edges bBetween the two heights are free
  have free0 : ∀ y ∈ Ioo α0 γ0, ((0:ℝ) : ℂ) + (y : ℂ) * I ∉ F := by
    rintro y hy (c | c)
    · rcases mem_range_extPath.1 c with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | ⟨a, ha, e⟩
      · have := congrArg Complex.im e
        rw [U'.zero] at this
        simp at this
        linarith [hy.1]
      · have r : (u (S0 + a * (S1 - S0))).re = 0 := by
          have := congrArg Complex.re e
          simpa [hu', cut] using this
        have i : (u (S0 + a * (S1 - S0))).im = y := by
          have := congrArg Complex.im e
          simpa [hu', cut] using this
        have mem : S0 + a * (S1 - S0) ∈ Icc S0 S1 := by
          have q1 : 0 ≤ a * (S1 - S0) := mul_nonneg ha.1 (by linarith)
          have q2 : a * (S1 - S0) ≤ S1 - S0 := mul_le_of_le_one_left (by linarith) ha.2
          exact ⟨by linarith, by linarith⟩
        have := sm0 _ mem r
        linarith [hy.1]
      · have := congrArg Complex.re e
        rw [add_re, U'.one, ofReal_re] at this
        simp at this
        linarith
    · rcases mem_range_extPath.1 c with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | ⟨a, ha, e⟩
      · have := congrArg Complex.im e
        rw [V'.zero] at this
        simp at this
        linarith [hy.2]
      · have r : (v (T0 + a * (T1 - T0))).re = 0 := by
          have := congrArg Complex.re e
          simpa [hv', cut] using this
        have i : (v (T0 + a * (T1 - T0))).im = y := by
          have := congrArg Complex.im e
          simpa [hv', cut] using this
        have mem : T0 + a * (T1 - T0) ∈ Icc T0 T1 := by
          have q1 : 0 ≤ a * (T1 - T0) := mul_nonneg ha.1 (by linarith)
          have q2 : a * (T1 - T0) ≤ T1 - T0 := mul_le_of_le_one_left (by linarith) ha.2
          exact ⟨by linarith, by linarith⟩
        have := tm0 _ mem r
        linarith [hy.2]
      · have := congrArg Complex.re e
        rw [add_re, V'.one, ofReal_re] at this
        simp at this
        linarith
  have free1 : ∀ y ∈ Ioo α1 γ1, (m : ℂ) + (y : ℂ) * I ∉ F := by
    rintro y hy (c | c)
    · rcases mem_range_extPath.1 c with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | ⟨a, ha, e⟩
      · have := congrArg Complex.re e
        rw [U'.zero] at this
        simp at this
        linarith
      · have r : (u (S0 + a * (S1 - S0))).re = m := by
          have := congrArg Complex.re e
          simpa [hu', cut] using this
        have i : (u (S0 + a * (S1 - S0))).im = y := by
          have := congrArg Complex.im e
          simpa [hu', cut] using this
        have mem : S0 + a * (S1 - S0) ∈ Icc S0 S1 := by
          have q1 : 0 ≤ a * (S1 - S0) := mul_nonneg ha.1 (by linarith)
          have q2 : a * (S1 - S0) ≤ S1 - S0 := mul_le_of_le_one_left (by linarith) ha.2
          exact ⟨by linarith, by linarith⟩
        have := sm1 _ mem r
        linarith [hy.1]
      · have := congrArg Complex.im e
        rw [u'1] at this
        simp at this
        linarith [hy.1]
    · rcases mem_range_extPath.1 c with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | ⟨a, ha, e⟩
      · have := congrArg Complex.re e
        rw [V'.zero] at this
        simp at this
        linarith
      · have r : (v (T0 + a * (T1 - T0))).re = m := by
          have := congrArg Complex.re e
          simpa [hv', cut] using this
        have i : (v (T0 + a * (T1 - T0))).im = y := by
          have := congrArg Complex.im e
          simpa [hv', cut] using this
        have mem : T0 + a * (T1 - T0) ∈ Icc T0 T1 := by
          have q1 : 0 ≤ a * (T1 - T0) := mul_nonneg ha.1 (by linarith)
          have q2 : a * (T1 - T0) ≤ T1 - T0 := mul_le_of_le_one_left (by linarith) ha.2
          exact ⟨by linarith, by linarith⟩
        have := tm1 _ mem r
        linarith [hy.2]
      · have := congrArg Complex.im e
        rw [v'1] at this
        simp at this
        linarith [hy.2]
  -- the heights of the arc left and right of the strip
  have hl : ∀ t, (p t).re ≤ 0 → (p t).im ∈ Ioo α0 γ0 := by
    intro t ht
    obtain ⟨-, -, dA, -⟩ := fu'.sides
    obtain ⟨-, -, dB, -⟩ := fv'.sides
    constructor
    · rcases lt_trichotomy α0 (p t).im with l | e | l
      · exact l
      · exact absurd (U'.left_mem ht e.symm) (pu t)
      · exact (dA.le_bot ⟨(pup t).1, (U'.side_left hm ht (pu t)).2 l⟩).elim
    · rcases lt_trichotomy (p t).im γ0 with l | e | l
      · exact l
      · exact absurd (V'.left_mem ht e) (pv t)
      · exact (dB.le_bot ⟨(V'.side_left hm ht (pv t)).1 l, (pup t).2⟩).elim
  have hr : ∀ t, m ≤ (p t).re → (p t).im ∈ Ioo α1 γ1 := by
    intro t ht
    obtain ⟨-, -, dA, -⟩ := fu'.sides
    obtain ⟨-, -, dB, -⟩ := fv'.sides
    constructor
    · rcases lt_trichotomy α1 (p t).im with l | e | l
      · exact l
      · refine absurd (U'.right_mem ht ?_) (pu t)
        rw [u'1]
        exact e.symm
      · exact (dA.le_bot ⟨(pup t).1, (U'.side_right hm ht (pu t)).2 (by rw [u'1]; exact l)⟩).elim
    · rcases lt_trichotomy (p t).im γ1 with l | e | l
      · exact l
      · refine absurd (V'.right_mem ht ?_) (pv t)
        rw [v'1]
        exact e
      · exact (dB.le_bot ⟨(V'.side_right hm ht (pv t)).1 (by rw [v'1]; exact l), (pup t).2⟩).elim
  -- the margin
  have near : ∀ K : Set ℂ, IsCompact K → Disjoint K F →
      ∃ δ > 0, ∀ k ∈ K, ∀ x : ℂ, dist x k ≤ δ → x ∉ F := by
    intro K hK hd
    obtain ⟨δ, δ0, hδ⟩ := hK.exists_cthickening_subset_open Fc.isOpen_compl
      (fun k hk => disjoint_left.1 hd hk)
    exact ⟨δ, δ0, fun k hk x hx => hδ (mem_cthickening_of_dist_le x k δ K hk hx)⟩
  obtain ⟨δ1, d1, n1⟩ := near (p '' Icc 0 1) (isCompact_Icc.image pc)
    (disjoint_left.2 (by
      rintro _ ⟨t, -, rfl⟩ (c | c)
      · exact pu t c
      · exact pv t c))
  have compL : IsCompact (Icc (0:ℝ) 1 ∩ {t | (p t).re ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le (continuous_re.comp pc) continuous_const)
  have compR : IsCompact (Icc (0:ℝ) 1 ∩ {t | m ≤ (p t).re}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_re.comp pc))
  obtain ⟨δ2, d2, n2⟩ := near
    ((fun t => ((0:ℝ) : ℂ) + ((p t).im : ℂ) * I) '' (Icc (0:ℝ) 1 ∩ {t | (p t).re ≤ 0}))
    (compL.image (continuous_const.add
      ((continuous_ofReal.comp (continuous_im.comp pc)).mul continuous_const)))
    (disjoint_left.2 (by
      rintro _ ⟨t, ht, rfl⟩
      exact free0 _ (hl t ht.2)))
  obtain ⟨δ3, d3, n3⟩ := near
    ((fun t => (m : ℂ) + ((p t).im : ℂ) * I) '' (Icc (0:ℝ) 1 ∩ {t | m ≤ (p t).re}))
    (compR.image (continuous_const.add
      ((continuous_ofReal.comp (continuous_im.comp pc)).mul continuous_const)))
    (disjoint_left.2 (by
      rintro _ ⟨t, ht, rfl⟩
      exact free1 _ (hr t ht.2)))
  set η := min (min δ1 δ2) (min δ3 (m / 3)) with hη
  have η0 : 0 < η := lt_min (lt_min d1 d2) (lt_min d3 (by linarith))
  have η1 : η ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have η2 : η ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
  have η3 : η ≤ δ3 := (min_le_right _ _).trans (min_le_left _ _)
  have ηm : η ≤ m / 3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φm, φc, φ0, φ1, φl, φi, φr⟩ := squeeze_spec η0 (show 2 * η ≤ m by linarith)
  set φ := squeeze m η with hφ
  set w : ℝ → ℂ := fun t => (φ (p t).re : ℂ) + ((p t).im : ℂ) * I with hw
  have wre : ∀ t, (w t).re = φ (p t).re := fun t => by simp [hw]
  have wim : ∀ t, (w t).im = (p t).im := fun t => by simp [hw]
  have split : ∀ t, p t = ((p t).re : ℂ) + ((p t).im : ℂ) * I := fun t => (re_add_im _).symm
  have wF : ∀ t ∈ Icc (0:ℝ) 1, w t ∉ F := by
    intro t ht
    rcases lt_or_ge (p t).re η with l | l
    · obtain ⟨a, b⟩ := φl _ l
      have a' : φ (p t).re ≤ η := (le_max_right _ _).trans a
      rcases le_or_gt (p t).re 0 with x0 | x0
      · have q : 0 ≤ φ (p t).re := by
          rw [← φ0]
          exact φm.monotone (pre t ht).1
        refine n2 _ ⟨t, ⟨ht, x0⟩, rfl⟩ _ ?_
        show dist ((φ (p t).re : ℂ) + ((p t).im : ℂ) * I) _ ≤ δ2
        rw [dist_re, sub_zero, abs_of_nonneg q]
        exact a'.trans η2
      · refine n1 _ ⟨t, ht, rfl⟩ _ ?_
        show dist ((φ (p t).re : ℂ) + ((p t).im : ℂ) * I) _ ≤ δ1
        conv_lhs => arg 2; rw [split t]
        rw [dist_re, abs_of_nonneg (sub_nonneg.2 b)]
        linarith
    rcases le_or_gt (p t).re (m - η) with l' | l'
    · have e : w t = p t := by
        simp only [hw]
        rw [φi _ l l']
        exact re_add_im _
      rw [e]
      rintro (c | c)
      · exact pu t c
      · exact pv t c
    · obtain ⟨a, b⟩ := φr _ l'
      rcases le_or_gt m (p t).re with x0 | x0
      · have q : φ (p t).re ≤ m := by
          rw [← φ1]
          exact φm.monotone (pre t ht).2
        refine n3 _ ⟨t, ⟨ht, x0⟩, rfl⟩ _ ?_
        show dist ((φ (p t).re : ℂ) + ((p t).im : ℂ) * I) _ ≤ δ3
        rw [dist_re, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 q)]
        linarith
      · refine n1 _ ⟨t, ht, rfl⟩ _ ?_
        show dist ((φ (p t).re : ℂ) + ((p t).im : ℂ) * I) _ ≤ δ1
        conv_lhs => arg 2; rw [split t]
        rw [dist_re, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 b)]
        linarith
  have w0 : w 0 = (y0 : ℂ) * I := by
    have r : (p 0).re = -1 := by rw [p0]; simp
    have i : (p 0).im = y0 := by rw [p0]; simp
    simp only [hw, r, i, φ0, ofReal_zero, zero_add]
  have w1r : (w 1).re = m := by
    have r : (p 1).re = m + 1 := by rw [p1]; simp
    rw [wre, r, φ1]
  have w1i : (w 1).im = y1 := by
    rw [wim, p1]
    simp
  have W : Cross m y0 w := by
    refine ⟨?_, ?_, w0, ?_, w1r⟩
    · exact ((continuous_ofReal.comp (φc.comp (continuous_re.comp pc))).add
        ((continuous_ofReal.comp (continuous_im.comp pc)).mul continuous_const)).continuousOn
    · intro a _ b _ e
      refine pinj (Complex.ext ?_ ?_)
      · exact φm.injective (by rw [← wre, ← wre, e])
      · rw [← wim, ← wim, e]
    · intro t ht
      rw [wre]
      refine ⟨?_, ?_⟩
      · rw [← φ0]
        exact φm.monotone (pre t ht).1
      · rw [← φ1]
        exact φm.monotone (pre t ht).2
  have fw := W.properLine hm
  have wFr : Disjoint (range (extPath w)) F := by
    refine disjoint_left.2 fun x hx c => ?_
    rcases mem_range_extPath.1 hx with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | ⟨a, ha, e⟩
    · rw [W.zero] at e
      have xr : x.re = a := by rw [← e]; simp
      have xi : x.im = y0 := by rw [← e]; simp
      rcases eq_or_lt_of_le ha with s0 | s0
      · refine free0 y0 y0I ?_
        rw [s0, ofReal_zero, add_zero] at e
        rw [ofReal_zero, zero_add, e]
        exact c
      rcases c with c | c
      · have := U'.im_of_re_neg c (xr ▸ s0)
        exact y0I.1.ne' (xi.symm.trans this)
      · have := V'.im_of_re_neg c (xr ▸ s0)
        exact y0I.2.ne (xi.symm.trans this)
    · exact wF a ha (e ▸ c)
    · have xr : x.re = m + a := by rw [← e, add_re, W.one, ofReal_re]
      have xi : x.im = y1 := by rw [← e, add_im, w1i, ofReal_im, add_zero]
      rcases eq_or_lt_of_le ha with s0 | s0
      · refine free1 y1 y1I ?_
        have : x = (m : ℂ) + (y1 : ℂ) * I := by
          apply Complex.ext <;> simp [xr, xi, ← s0]
        exact this ▸ c
      have gt : m < x.re := by rw [xr]; linarith
      rcases c with c | c
      · have := U'.im_of_lt_re hm c gt
        rw [u'1] at this
        exact y1I.1.ne' (xi.symm.trans this)
      · have := V'.im_of_lt_re hm c gt
        rw [v'1] at this
        exact y1I.2.ne (xi.symm.trans this)
  have wu' : Disjoint (range (extPath w)) (range (extPath u')) := wFr.mono_right subset_union_left
  have wv' : Disjoint (range (extPath w)) (range (extPath v')) := wFr.mono_right subset_union_right
  have ptw : extPath w (-1) = -1 + (y0 : ℂ) * I := by
    rw [extPath_left w (by norm_num), W.zero]
    push_cast
    ring
  have wup : range (extPath w) ⊆ upSet (extPath u') := by
    have q : extPath w (-1) ∈ upSet (extPath u') := by
      refine (U'.side_left hm (by rw [ptw]; simp) (disjoint_left.1 wu' ⟨-1, rfl⟩)).1 ?_
      rw [ptw]
      simpa using y0I.1
    exact sub_upSet fu' (isPreconnected_range fw.cont) wu' ⟨-1, rfl⟩ q
  have wdown : range (extPath w) ⊆ downSet (extPath v') := by
    have q : extPath w (-1) ∈ downSet (extPath v') := by
      refine (V'.side_left hm (by rw [ptw]; simp) (disjoint_left.1 wv' ⟨-1, rfl⟩)).2 ?_
      rw [ptw]
      simpa using y0I.2
    exact sub_downSet fv' (isPreconnected_range fw.cont) wv' ⟨-1, rfl⟩ q
  have vv : range (extPath v) ⊆ range (extPath v') ∪ upSet (extPath v') := by
    refine trim_range V hm T0n Tl T1n tr0 tr1
      (fun A hA hd x hx hs => sub_upSet fv' hA hd hx hs) (fun z0 => ?_) (fun z1 => ?_)
    · have ne : γ0 ≠ c0 := by
        intro e
        refine z0 (V.inj T0I ⟨le_rfl, zero_le_one⟩ ?_)
        rw [V.zero]
        apply Complex.ext
        · simp [tr0]
        · simpa using e
      have off : extPath v (-1) ∉ range (extPath v') := by
        intro c
        have := V'.im_of_re_neg c (by rw [ptv0]; simp)
        rw [ptv0] at this
        simp at this
        exact ne this.symm
      refine (V'.side_left hm (by rw [ptv0]; simp) off).1 ?_
      rw [ptv0]
      simpa using lt_of_le_of_ne γc0 ne
    · have ne : γ1 ≠ (v 1).im := by
        intro e
        refine z1 (V.inj T1I ⟨zero_le_one, le_rfl⟩ ?_)
        apply Complex.ext
        · rw [tr1, V.one]
        · exact e
      obtain ⟨r, i⟩ := re2 V
      have gt : m < (extPath v 2).re := by
        rw [extPath_right v one_le_two, add_re, V.one, ofReal_re]
        linarith
      have off : extPath v 2 ∉ range (extPath v') := by
        intro c
        have := V'.im_of_lt_re hm c gt
        rw [v'1, i] at this
        exact ne this.symm
      refine (V'.side_right hm r off).1 ?_
      rw [v'1, i]
      exact lt_of_le_of_ne γc1 ne
  have uu : range (extPath u) ⊆ range (extPath u') ∪ downSet (extPath u') := by
    refine trim_range U hm S0n Sl S1n sr0 sr1
      (fun A hA hd x hx hs => sub_downSet fu' hA hd hx hs) (fun z0 => ?_) (fun z1 => ?_)
    · have ne : α0 ≠ a0 := by
        intro e
        refine z0 (U.inj S0I ⟨le_rfl, zero_le_one⟩ ?_)
        rw [U.zero]
        apply Complex.ext
        · simp [sr0]
        · simpa using e
      have off : extPath u (-1) ∉ range (extPath u') := by
        intro c
        have := U'.im_of_re_neg c (by rw [ptu0]; simp)
        rw [ptu0] at this
        simp at this
        exact ne this.symm
      refine (U'.side_left hm (by rw [ptu0]; simp) off).2 ?_
      rw [ptu0]
      simpa using lt_of_le_of_ne a0α ne.symm
    · have ne : α1 ≠ (u 1).im := by
        intro e
        refine z1 (U.inj S1I ⟨zero_le_one, le_rfl⟩ ?_)
        apply Complex.ext
        · rw [sr1, U.one]
        · exact e
      obtain ⟨r, i⟩ := re2 U
      have gt : m < (extPath u 2).re := by
        rw [extPath_right u one_le_two, add_re, U.one, ofReal_re]
        linarith
      have off : extPath u 2 ∉ range (extPath u') := by
        intro c
        have := U'.im_of_lt_re hm c gt
        rw [u'1, i] at this
        exact ne this.symm
      refine (U'.side_right hm r off).2 ?_
      rw [u'1, i]
      exact lt_of_le_of_ne a1α ne.symm
  refine ⟨y0, ⟨lt_of_le_of_lt a0α y0I.1, lt_of_lt_of_le y0I.2 γc0⟩, w, W, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [wre]
    obtain ⟨a, b⟩ := popen t ht
    exact ⟨φ0 ▸ φm a, φ1 ▸ φm b⟩
  · rw [w1i]
    exact ⟨lt_of_le_of_lt a1α y1I.1, lt_of_lt_of_le y1I.2 γc1⟩
  · refine disjoint_left.2 fun x hx c => ?_
    rcases uu hx with h | h
    · exact disjoint_left.1 wu' c h
    · obtain ⟨-, -, dA, -⟩ := fu'.sides
      exact dA.le_bot ⟨wup c, h⟩
  · refine disjoint_left.2 fun x hx c => ?_
    rcases vv c with h | h
    · exact disjoint_left.1 wv' hx h
    · obtain ⟨-, -, dB, -⟩ := fv'.sides
      exact dB.le_bot ⟨h, wdown hx⟩

end IGBlueprint.Lib.N77_4
