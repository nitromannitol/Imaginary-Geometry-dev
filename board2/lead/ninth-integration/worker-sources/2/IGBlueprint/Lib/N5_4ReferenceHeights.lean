import IGBlueprint.Lib.N5_4CalibratedChart
import IGBlueprint.Lib.N5_4FirstVisit
import IGBlueprint.Lib.N14_1Cum

/-! The one-separated-mark reference has the launch and receiving
heights of any unforced word in the specified reading interval. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter

namespace IGBlueprint.Lib.N5_4

theorem reference_mark_free {m r t : ℝ} (ht : t ≠ 0) (hm : t ≠ m) :
    t ∉ (Word.one .right m r).marks := by
  rw [N7_1H.mem_marks]
  rintro (h | ⟨u,hu,he⟩ | ⟨u,hu,he⟩)
  · exact ht h
  · simp [Word.one,Side.select] at hu
  · have hu' : u = (m,r) := by simpa [Word.one,Side.select] using hu
    exact hm (he.symm.trans (congrArg Prod.fst hu'))

theorem reference_heights {m r : ℝ} (hm : 0 < m) (k : ℝ) {t : ℝ}
    (ht : t ≠ 0) (htm : t ≠ m) :
    (Word.one .right m r).heights k t =
      if t < 0 then -lam k else if t < m then lam k else lam k*(1+r) := by
  rw [N7_1H.heights_eq]
  by_cases h : t < 0
  · simp [h,Word.one,Side.select,lam,InteractingSLE.sleLambda]
  · by_cases ht' : t < m
    · simp [h,ht',not_le.2 ht',Word.one,Side.select,lam,InteractingSLE.sleLambda]
    · simp [h,ht',le_of_not_gt ht',Word.one,Side.select,lam,InteractingSLE.sleLambda]

/-- The actual unforced word has the reference launch heights on a
short ordinary real interval. -/
theorem unforced_heights_near_zero {w : Word} (hw : w.ordered)
    (hu : ∀ e, w.cum e 0 = 0) (k : ℝ) :
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, t ≠ 0 →
      t ∉ w.marks ∧ w.heights k t = if t < 0 then -lam k else lam k := by
  have hfinite : (w.marks \ {0}).Finite := (N7_1H.finite_marks w).subset sdiff_subset
  have hne : (0 : ℝ) ∉ w.marks \ {0} := fun h => h.2 rfl
  obtain ⟨ε,hε,hεb⟩ := Metric.isOpen_iff.1 hfinite.isClosed.isOpen_compl 0 hne
  have hfar (m : ℝ) (hm : m ∈ w.marks) (hm0 : m ≠ 0) : ε ≤ |m| := by
    by_contra h
    exact hεb (by simpa [mem_ball,Real.dist_eq] using lt_of_not_ge h) ⟨hm,hm0⟩
  refine ⟨ε,hε,fun t ht ht0 => ?_⟩
  have hdist : dist t 0 < ε := by rw [Real.dist_eq,sub_zero,abs_lt]; exact ht
  have hn : t ∉ w.marks := fun hm => hεb hdist ⟨hm,ht0⟩
  refine ⟨hn,?_⟩
  rw [N7_1H.heights_eq]
  by_cases htneg : t < 0
  · have hleft : (w.left.map fun m => if t < m.1 then m.2 else 0).sum = w.cum .left 0 := by
      rw [N14_1.cum_list']
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have hmp := N14_1.left_nonpos hw hm
      have hmk : m.1 ∈ w.marks := (N7_1H.mem_marks _ _).2 (Or.inr (Or.inl ⟨m,hm,rfl⟩))
      have he : t < m.1 ↔ |m.1| ≤ 0 := by
        by_cases hm0 : m.1 = 0
        · simp [hm0,htneg]
        · have h := hfar _ hmk hm0
          rw [abs_of_nonpos hmp] at h
          have h₁ : ¬ t < m.1 := by linarith [ht.1]
          have h₂ : ¬ |m.1| ≤ 0 := by
            exact not_le.2 (abs_pos.2 hm0)
          simp [h₁,h₂]
      exact if_congr he rfl rfl
    rw [if_pos htneg,if_pos htneg,hleft,hu]
    simp [lam,InteractingSLE.sleLambda]
  · have hright : (w.right.map fun m => if m.1 ≤ t then m.2 else 0).sum = w.cum .right 0 := by
      rw [N14_1.cum_list']
      congr 1
      refine List.map_congr_left fun m hm => ?_
      have hmp := N14_1.right_nonneg hw hm
      have hmk : m.1 ∈ w.marks := (N7_1H.mem_marks _ _).2 (Or.inr (Or.inr ⟨m,hm,rfl⟩))
      have he : m.1 ≤ t ↔ |m.1| ≤ 0 := by
        by_cases hm0 : m.1 = 0
        · simp [hm0,le_of_not_gt htneg]
        · have h := hfar _ hmk hm0
          rw [abs_of_nonneg hmp] at h
          have h₁ : ¬ m.1 ≤ t := by linarith [ht.2]
          have h₂ : ¬ |m.1| ≤ 0 := not_le.2 (abs_pos.2 hm0)
          simp [h₁,h₂]
      exact if_congr he rfl rfl
    rw [if_neg htneg,if_neg htneg,hright,hu]
    simp [lam,InteractingSLE.sleLambda]

/-- On a positive reading interval the inclusive right cumulative
is exactly the boundary-height parameter. -/
theorem receiving_height {w : Word} {J : Set ℝ} {r : ℝ} (hw : w.ordered)
    (hJ : OpenReading w .right J r) (k : ℝ) {t : ℝ} (ht : t ∈ J) :
    w.heights k t = lam k*(1+r) := by
  have htp : 0 < t := by simpa [Side.ray,Side.sign] using hJ.2.2.1 ht
  have he : (w.right.map fun m => if m.1 ≤ t then m.2 else 0).sum = w.cum .right |t| := by
    rw [N14_1.cum_list',abs_of_pos htp]
    congr 1
    exact List.map_congr_left fun m hm => by rw [abs_of_nonneg (N14_1.right_nonneg hw hm)]
  rw [N7_1H.heights_eq,if_neg htp.not_gt,he,hJ.2.2.2 _ ht]
  rfl

/-- The ordinary heights agree on smaller real launch and receiving
collars in the actual normalized chart, for the single reference
mark at half the positive receiving coordinate. -/
theorem match_reference_heights {w : Word} {J : Set ℝ} {r x b d : ℝ}
    (hw : w.ordered) (hu : ∀ e, w.cum e 0 = 0) (hJ : OpenReading w .right J r)
    (hmarks : Disjoint J w.marks) (hx : x ∈ J) (hb : 0 < b) (hd : 0 < d)
    {f : ℂ → ℂ} (hf : ContinuousOn f QuantumZipper.Hbar)
    (hf0 : f 0 = 0) (hfb : f b = (x : ℂ))
    (hreal₀ : ∀ t ∈ Ioo (-d) d, (f t).im = 0)
    (hreal₁ : ∀ t ∈ Ioo (b-d) (b+d), (f t).im = 0)
    (hmono₀ : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (-d) d))
    (k : ℝ) :
    ∃ e > 0, e < d ∧ e < b/2 ∧
      ∀ t ∈ Ioo (-e) e ∪ Ioo (b-e) (b+e), t ≠ 0 →
        (f t).re ∉ w.marks ∧ t ∉ (Word.one .right (b/2) r).marks ∧
        w.heights k (f t).re = (Word.one .right (b/2) r).heights k t := by
  obtain ⟨ε,hε,hεh⟩ := unforced_heights_near_zero hw hu k
  have hcont : Continuous (fun t : ℝ => (f t).re) := by
    have hc : ContinuousOn (fun t : ℝ => f t) univ :=
      hf.comp Complex.continuous_ofReal.continuousOn
        (fun t ht => by change 0 ≤ (t : ℂ).im; simp)
    exact Complex.continuous_re.comp (continuousOn_univ.1 hc)
  have hlaunch : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (f t).re ∈ Ioo (-ε) ε :=
    (hcont.tendsto 0).eventually (isOpen_Ioo.mem_nhds (by
      rw [show (f (0:ℝ)).re = 0 by simpa using congrArg Complex.re hf0]
      exact ⟨by linarith,hε⟩))
  have hreceive : ∀ᶠ t : ℝ in 𝓝 b, (f t).re ∈ J :=
    (hcont.tendsto b).eventually (hJ.1.mem_nhds (by rw [hfb,Complex.ofReal_re]; exact hx))
  obtain ⟨e₀,he₀,he₀'⟩ := Metric.eventually_nhds_iff.1 hlaunch
  obtain ⟨e₁,he₁,he₁'⟩ := Metric.eventually_nhds_iff.1 hreceive
  let e := min (min e₀ e₁) (min d (b/2)) / 2
  have he : 0 < e := half_pos (lt_min (lt_min he₀ he₁) (lt_min hd (half_pos hb)))
  have hed : e < d := by dsimp [e]; linarith [min_le_right (min e₀ e₁) (min d (b/2)),min_le_left d (b/2)]
  have heb : e < b/2 := by dsimp [e]; linarith [min_le_right (min e₀ e₁) (min d (b/2)),min_le_right d (b/2)]
  have he0 : e < e₀ := by dsimp [e]; linarith [min_le_left (min e₀ e₁) (min d (b/2)),min_le_left e₀ e₁]
  have he1 : e < e₁ := by dsimp [e]; linarith [min_le_left (min e₀ e₁) (min d (b/2)),min_le_right e₀ e₁]
  refine ⟨e,he,hed,heb,fun t ht ht0 => ?_⟩
  rcases ht with ht | ht
  · have htm : t < b/2 := ht.2.trans heb
    have htF : (f t).re ∈ Ioo (-ε) ε := he₀' (by
      rw [Real.dist_eq,sub_zero,abs_lt]
      constructor <;> linarith [ht.1,ht.2])
    have htd : t ∈ Ioo (-d) d := ⟨by linarith [ht.1],ht.2.trans hed⟩
    have h0d : (0:ℝ) ∈ Ioo (-d) d := ⟨by linarith,hd⟩
    have hf0r : (f (0:ℝ)).re = 0 := by simpa using congrArg Complex.re hf0
    have hsign : (f t).re < 0 ↔ t < 0 := by
      simpa only [hf0r] using hmono₀.lt_iff_lt htd h0d
    have htFn : (f t).re ≠ 0 := fun h => ht0 (hmono₀.injOn htd h0d (h.trans hf0r.symm))
    obtain ⟨hm,hh⟩ := hεh (f t).re htF htFn
    refine ⟨hm,reference_mark_free ht0 htm.ne,?_⟩
    rw [hh,reference_heights (half_pos hb) k ht0 htm.ne]
    by_cases htneg : t < 0
    · simp [htneg,hsign.2 htneg]
    · have hnot : ¬ (f t).re < 0 := fun h => htneg (hsign.1 h)
      simp [htneg,htm,hnot]
  · have htm : b/2 < t := by linarith [ht.1]
    have htF : (f t).re ∈ J := he₁' (by
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2])
    have htFp : 0 < (f t).re := by simpa [Side.ray,Side.sign] using hJ.2.2.1 htF
    have hm : (f t).re ∉ w.marks := fun h => Set.disjoint_left.1 hmarks htF h
    refine ⟨hm,reference_mark_free ht0 htm.ne',?_⟩
    rw [receiving_height hw hJ k htF,reference_heights (half_pos hb) k ht0 htm.ne',
      if_neg (by linarith),if_neg (not_lt_of_ge htm.le)]

end IGBlueprint.Lib.N5_4
