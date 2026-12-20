import IGBlueprint.Lib.N5_4Parametrize
import IGBlueprint.Lib.N30_1Disk

/-! The two Jordan faces of a disk crosscut glue along their common
parametrized diameter. This gives a closed-disk homeomorphism in which
a thin strip along the diameter supplies a buffered corridor. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open scoped ComplexConjugate
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N5_4

open IGBlueprint N30_1Arc

private theorem diameter_parameter {z : ℂ} (hz : z ∈ closedBall 0 1) (hi : z.im = 0) :
    ∃ t ∈ Icc (0:ℝ) 1, z = u₀ t := by
  have hnorm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have h := (Complex.abs_re_le_norm z).trans hnorm
  have hab := abs_le.1 h
  refine ⟨(1+z.re)/2,⟨by linarith [hab.1],by linarith [hab.2]⟩,?_⟩
  apply Complex.ext
  · simp [u₀]; ring
  · simpa [u₀] using hi

private theorem upper_circle_parameter {z : ℂ} (hz : z ∈ sphere 0 1) (hi : 0 ≤ z.im) :
    ∃ t ∈ Icc (0:ℝ) 1, z = v₀ t := by
  refine ⟨(1+z.re)/2,mem_Icc_half hz,?_⟩
  calc
    z = up z.re := eq_up hz hi
    _ = v₀ ((1+z.re)/2) := by unfold v₀; congr 1; ring

private theorem upper_circle_parameter_strict {z : ℂ} (hz : z ∈ sphere 0 1) (hi : 0 < z.im) :
    ∃ t ∈ Ioo (0:ℝ) 1, z = v₀ t := by
  obtain ⟨t,ht,he⟩ := upper_circle_parameter hz hi.le
  refine ⟨t,⟨?_,?_⟩,he⟩
  · by_contra hn
    have ht0 : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
    rw [he,ht0,isArc_v₀.2.2.1] at hi
    simp at hi
  · by_contra hn
    have ht1 : t = 1 := le_antisymm ht.2 (le_of_not_gt hn)
    rw [he,ht1,isArc_v₀.2.2.2] at hi
    simp at hi

/-- A genuine crosscut of the unit disk is the exact image of the
diameter under a continuous injective closed-disk parametrization
preserving both the open disk and its circle. -/
theorem exists_disk_straighten {w : ℝ → ℂ} {a b : ℂ}
    (hw : IsArcFrom w a b) (ha : a ∈ sphere 0 1) (hb : b ∈ sphere 0 1)
    (hab : a ≠ b) (hin : arcInt w ⊆ ball 0 1) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' ball 0 1 = ball 0 1 ∧ F '' sphere 0 1 = sphere 0 1 ∧
      ∀ t ∈ Icc 0 1, F (u₀ t) = w t := by
  obtain ⟨u,v,hu,hv,huv,hcircle,hfaces⟩ := N30_1Disk.disk_crosscut ha hb hab
  have huw : arc u ∩ arc w ⊆ {a,b} := by
    rintro z ⟨hu',hw'⟩
    rcases hw.mem_arc hw' with hi | rfl | rfl
    · have hs : z ∈ sphere (0:ℂ) 1 := hcircle ▸ Or.inl hu'
      exact False.elim ((mem_ball_zero_iff.1 (hin hi)).ne (mem_sphere_zero_iff_norm.1 hs))
    · simp
    · simp
  have hvw : arc v ∩ arc w ⊆ {a,b} := by
    rintro z ⟨hv',hw'⟩
    rcases hw.mem_arc hw' with hi | rfl | rfl
    · have hs : z ∈ sphere (0:ℂ) 1 := hcircle ▸ Or.inr hv'
      exact False.elim ((mem_ball_zero_iff.1 (hin hi)).ne (mem_sphere_zero_iff_norm.1 hs))
    · simp
    · simp
  obtain ⟨P,hPw,hPu,hP⟩ := exists_param_straighten hw hu (by simpa only [inter_comm] using huw)
  obtain ⟨Q,hQw,hQv,hQ⟩ := exists_param_straighten hw hv (by simpa only [inter_comm] using hvw)
  let A := jordanIn (arc w ∪ arc u)
  let B := jordanIn (arc w ∪ arc v)
  have hsplit : ball (0:ℂ) 1 \ arc w = A ∪ B := by
    simpa [A,B,union_comm] using (hfaces w hw hin).1
  have hAB : Disjoint A B := by simpa [A,B,union_comm] using (hfaces w hw hin).2.1
  have hAs : A ⊆ ball (0:ℂ) 1 \ arc w := by rw [hsplit]; exact subset_union_left
  have hBs : B ⊆ ball (0:ℂ) 1 \ arc w := by rw [hsplit]; exact subset_union_right
  have huS : arc u ⊆ sphere (0:ℂ) 1 := fun z hz => hcircle ▸ Or.inl hz
  have hvS : arc v ⊆ sphere (0:ℂ) 1 := fun z hz => hcircle ▸ Or.inr hz
  let F (z : ℂ) := if 0 ≤ z.im then P z else Q (conj z)
  let C := closedBall (0:ℂ) 1
  have hFplus {z : ℂ} (hz : 0 ≤ z.im) : F z = P z := if_pos hz
  have hFminus {z : ℂ} (hz : z ∈ C) (hi : z.im ≤ 0) : F z = Q (conj z) := by
    by_cases hneg : z.im < 0
    · exact if_neg hneg.not_ge
    · have hz0 := le_antisymm hi (le_of_not_gt hneg)
      obtain ⟨t,ht,rfl⟩ := diameter_parameter hz hz0
      have hre : conj (u₀ t) = u₀ t := by
        change conj (((2*t-1):ℝ):ℂ) = _
        simp only [Complex.conj_ofReal]
        rfl
      rw [hFplus (by simp [u₀]),hre,hPw t ht,hQw t ht]
  have hdia (t : ℝ) (ht : t ∈ Icc 0 1) : F (u₀ t) = w t := by
    rw [hFplus (by simp [u₀]),hPw t ht]
  have hpB (t : ℝ) (ht : t ∈ Icc 0 1) : F (v₀ t) = u t := by
    have h1 : 0 ≤ (v₀ t).im := by simp [v₀,up]
    rw [hFplus h1,hPu t ht]
  have hqB (t : ℝ) (ht : t ∈ Icc 0 1) : F (conj (v₀ t)) = v t := by
    have hs : v₀ t ∈ sphere (0:ℂ) 1 := up_mem (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2])
    have hs' : conj (v₀ t) ∈ C := by
      apply sphere_subset_closedBall
      simpa [mem_sphere_zero_iff_norm] using hs
    have hi : (conj (v₀ t)).im ≤ 0 := by simp [v₀,up]
    rw [hFminus hs' hi,Complex.conj_conj,hQv t ht]
  have hPc : ContinuousOn F (C ∩ {z | 0 ≤ z.im}) :=
    P.continuous.continuousOn.congr (fun z hz => hFplus hz.2)
  have hQc : ContinuousOn F (C ∩ {z | z.im ≤ 0}) :=
    (Q.continuous.comp Complex.continuous_conj).continuousOn.congr (fun z hz => hFminus hz.1 hz.2)
  have hcover : C ∩ {z : ℂ | 0 ≤ z.im} ∪ C ∩ {z : ℂ | z.im ≤ 0} = C := by
    ext z
    simp only [mem_union,mem_inter_iff,mem_setOf_eq,← and_or_left]
    simp [le_total 0 z.im]
  have hFc : ContinuousOn F C := by
    rw [← hcover]
    exact hPc.union_of_isClosed hQc (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))
      (isClosed_closedBall.inter (isClosed_le Complex.continuous_im continuous_const))
  have hPwA {z : ℂ} (hz : z ∈ ball 0 1) (hi : 0 < z.im) : F z ∈ A := by
    rw [hFplus hi.le]
    change P z ∈ jordanIn (arc w ∪ arc u)
    rw [← hP]
    exact mem_image_of_mem P ⟨hi,hz⟩
  have hQwB {z : ℂ} (hz : z ∈ ball 0 1) (hi : z.im < 0) : F z ∈ B := by
    rw [hFminus (ball_subset_closedBall hz) hi.le]
    have hz' : conj z ∈ H ∩ D := ⟨by change 0 < (conj z).im; simpa using hi,
      by change conj z ∈ ball 0 1; simpa [mem_ball_zero_iff] using hz⟩
    change Q (conj z) ∈ jordanIn (arc w ∪ arc v)
    rw [← hQ]
    exact mem_image_of_mem Q hz'
  have hupper {z : ℂ} (hz : z ∈ C) (hi : 0 ≤ z.im) : F z ∈ arc w ∪ A ∪ arc u := by
    rcases hi.eq_or_lt with hz0 | hz0
    · obtain ⟨t,ht,rfl⟩ := diameter_parameter hz hz0.symm
      rw [hdia t ht]
      exact Or.inl (Or.inl (mem_image_of_mem w ht))
    · rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hn | hn
      · exact Or.inl (Or.inr (hPwA (mem_ball_zero_iff.2 hn) hz0))
      · obtain ⟨t,ht,rfl⟩ := upper_circle_parameter (mem_sphere_zero_iff_norm.2 hn) hi
        rw [hpB t ht]
        exact Or.inr (mem_image_of_mem u ht)
  have hlower {z : ℂ} (hz : z ∈ C) (hi : z.im < 0) : F z ∈ B ∪ arcInt v := by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hn | hn
    · exact Or.inl (hQwB (mem_ball_zero_iff.2 hn) hi)
    · have hzc : conj z ∈ sphere (0:ℂ) 1 := by simpa using hn
      have hic : 0 < (conj z).im := by simpa using hi
      obtain ⟨t,ht,he⟩ := upper_circle_parameter_strict hzc hic
      have hez : z = conj (v₀ t) := by rw [← he,Complex.conj_conj]
      rw [hez,hqB t (Ioo_subset_Icc_self ht)]
      exact Or.inr (mem_image_of_mem v ht)
  have hdiff : Disjoint (arc w ∪ A ∪ arc u) (B ∪ arcInt v) := by
    rw [disjoint_left]
    intro z hz hz'
    rcases hz with hw' | hu'
    · rcases hw' with hw' | hA
      · rcases hz' with hB | hvi
        · exact (hBs hB).2 hw'
        · have hbad := hvw ⟨(image_mono Ioo_subset_Icc_self hvi),hw'⟩
          rcases hbad with rfl | rfl
          · obtain ⟨t,ht,he⟩ := hvi
            have ht0 := hv.2.1 (Ioo_subset_Icc_self ht) ⟨le_rfl,zero_le_one⟩ (he.trans hv.2.2.1.symm)
            exact ht.1.ne' ht0
          · obtain ⟨t,ht,he⟩ := hvi
            have ht1 := hv.2.1 (Ioo_subset_Icc_self ht) ⟨zero_le_one,le_rfl⟩ (he.trans hv.2.2.2.symm)
            exact ht.2.ne ht1
      · rcases hz' with hB | hvi
        · exact (disjoint_left.1 hAB) hA hB
        · exact (mem_ball_zero_iff.1 (hAs hA).1).ne (mem_sphere_zero_iff_norm.1 (hvS (image_mono Ioo_subset_Icc_self hvi)))
    · rcases hz' with hB | hvi
      · exact (mem_ball_zero_iff.1 (hBs hB).1).ne (mem_sphere_zero_iff_norm.1 (huS hu'))
      · have hbad := huv ⟨hu',image_mono Ioo_subset_Icc_self hvi⟩
        rcases hbad with rfl | rfl
        · obtain ⟨t,ht,he⟩ := hvi
          exact ht.1.ne' (hv.2.1 (Ioo_subset_Icc_self ht) ⟨le_rfl,zero_le_one⟩ (he.trans hv.2.2.1.symm))
        · obtain ⟨t,ht,he⟩ := hvi
          exact ht.2.ne (hv.2.1 (Ioo_subset_Icc_self ht) ⟨zero_le_one,le_rfl⟩ (he.trans hv.2.2.2.symm))
  have hFi : InjOn F C := by
    intro z hz z' hz' he
    rcases le_or_gt 0 z.im with hi | hi <;> rcases le_or_gt 0 z'.im with hi' | hi'
    · exact P.injective (by simpa only [hFplus hi,hFplus hi'] using he)
    · exact False.elim ((disjoint_left.1 hdiff) (hupper hz hi) (he ▸ hlower hz' hi'))
    · exact False.elim ((disjoint_left.1 hdiff) (hupper hz' hi') (he.symm ▸ hlower hz hi))
    · have hh := Q.injective (by simpa only [hFminus hz hi.le,hFminus hz' hi'.le] using he)
      simpa only [Complex.conj_conj] using congrArg conj hh
  have hBall : F '' ball (0:ℂ) 1 = ball 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rcases lt_trichotomy z.im 0 with hi | hi | hi
      · exact (hBs (hQwB hz hi)).1
      · obtain ⟨t,ht,he⟩ := diameter_parameter (ball_subset_closedBall hz) hi
        have ht' : t ∈ Ioo (0:ℝ) 1 := by
          refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
          · intro h; rw [he,← h,isArc_u₀.2.2.1] at hz; simpa using hz
          · intro h; rw [he,h,isArc_u₀.2.2.2] at hz; simpa using hz
        rw [he,hdia t ht]
        exact hin ⟨t,ht',rfl⟩
      · exact (hAs (hPwA hz hi)).1
    · intro z hz
      by_cases hwz : z ∈ arc w
      · obtain ⟨t,ht,rfl⟩ := hwz
        have ht' : t ∈ Ioo (0:ℝ) 1 := by
          refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
          · intro h; rw [← h,hw.2.2.1] at hz
            exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 ha)
          · intro h; rw [h,hw.2.2.2] at hz
            exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hb)
        refine ⟨u₀ t,?_,hdia t ht⟩
        rw [u₀,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
        constructor <;> linarith [ht'.1,ht'.2]
      · have hz' : z ∈ A ∪ B := hsplit ▸ ⟨hz,hwz⟩
        rcases hz' with hzA | hzB
        · change z ∈ jordanIn (arc w ∪ arc u) at hzA
          rw [← hP] at hzA
          obtain ⟨p,hp,rfl⟩ := hzA
          exact ⟨p,hp.2,hFplus hp.1.le⟩
        · change z ∈ jordanIn (arc w ∪ arc v) at hzB
          rw [← hQ] at hzB
          obtain ⟨q,hq,rfl⟩ := hzB
          have hq' : conj q ∈ ball (0:ℂ) 1 := by
            have hqB : q ∈ ball (0:ℂ) 1 := hq.2
            simpa [mem_ball_zero_iff] using hqB
          have hi : (conj q).im ≤ 0 := by simpa using (show 0 < q.im from hq.1).le
          refine ⟨conj q,hq',?_⟩
          rw [hFminus (ball_subset_closedBall hq') hi,Complex.conj_conj]
  have hSphere : F '' sphere (0:ℂ) 1 = sphere 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rcases le_or_gt 0 z.im with hi | hi
      · obtain ⟨t,ht,rfl⟩ := upper_circle_parameter hz hi
        rw [hpB t ht]
        exact huS ⟨t,ht,rfl⟩
      · have hz' : conj z ∈ sphere (0:ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
        obtain ⟨t,ht,he⟩ := upper_circle_parameter hz' (by simpa using hi.le)
        have hez : z = conj (v₀ t) := by rw [← he,Complex.conj_conj]
        rw [hez,hqB t ht]
        exact hvS ⟨t,ht,rfl⟩
    · intro z hz
      rw [← hcircle] at hz
      rcases hz with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact ⟨v₀ t,up_mem (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]),hpB t ht⟩
      · have hs : v₀ t ∈ sphere (0:ℂ) 1 := up_mem (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2])
        exact ⟨conj (v₀ t),by simpa [mem_sphere_zero_iff_norm] using hs,hqB t ht⟩
  exact ⟨F,hFc,hFi,hBall,hSphere,hdia⟩

end IGBlueprint.Lib.N5_4
