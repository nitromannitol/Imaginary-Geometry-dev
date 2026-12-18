import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N14_1RecordLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- A physical continuation of a prefix uses the same affine clock on the
actual simple curve. -/
theorem run_prefix {c : Curve} {b u : ℝ} (hb : b ∈ unitInterval) (hu : u ∈ unitInterval) :
    (c.part 0 b).run u = c.run (b*u) := by
  let U : unitInterval := ⟨u,hu⟩
  let B : unitInterval := ⟨b,hb⟩
  change (c.part 0 b).run (U : ℝ) = c.run ((N1_1.scaleI B U : unitInterval) : ℝ)
  rw [N1_2.run_eq_rep (c.part 0 b) U,N1_1.rep_part c hb,N1_2.run_eq_rep]
  rfl

theorem part_prefix_tail {c : Curve} {t b : ℝ} (ht : 0 < t) (htb : t < b) (hb : b ≤ 1) :
    (c.part 0 b).part (t/b) 1 = c.part t b := by
  have hb0 : 0 < b := ht.trans htb
  rw [N4_5B.part_eq (c.part 0 b) (t/b) 1,N4_5B.part_eq c t b]
  congr 1
  ext z
  change (c.part 0 b).run (t/b+(1-t/b)*(z : ℝ)) = c.run (t+(b-t)*(z : ℝ))
  have hr : t/b ∈ unitInterval := ⟨(div_pos ht hb0).le,(div_lt_one hb0).2 htb |>.le⟩
  have hz : t/b+(1-t/b)*(z : ℝ) ∈ unitInterval := by
    constructor <;> nlinarith [hr.1,hr.2,z.2.1,z.2.2]
  rw [run_prefix ⟨hb0.le,hb⟩ hz]
  congr 1
  field_simp

/-- Concatenating a strict positive prefix and the actual subsequent
piece gives the longer prefix. -/
theorem join_prefix_tail {c : Curve} (hc : c.Simple) {t b : ℝ}
    (ht : 0 < t) (htb : t < b) (hb : b ≤ 1) :
    (c.part 0 t).join (c.part t b) = c.part 0 b := by
  have hb0 : 0 < b := ht.trans htb
  have hr : t/b ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht hb0,(div_lt_one hb0).2 htb⟩
  have hbI : b ∈ unitInterval := ⟨hb0.le,hb⟩
  have htI : t ∈ unitInterval := ⟨ht.le,htb.le.trans hb⟩
  have hL : 0 < N1_1.Lc (c.part 0 b) := by
    apply N1_1.Lc_pos_of_ne
    rw [N1_1J.part_start,N1_1J.part_finish]
    exact fun he => hb0.ne' (hc ⟨le_rfl,zero_le_one⟩ hbI he).symm
  have hne : (c.part 0 b).run (t/b) ≠ (c.part 0 b).run 1 := by
    have hratio : b*(t/b) = t := by field_simp
    rw [run_prefix hbI (Ioo_subset_Icc_self hr),run_prefix hbI ⟨zero_le_one,le_rfl⟩,hratio,mul_one]
    exact fun he => htb.ne (hc htI hbI he)
  have hjoin := N1_1J.join_part (c.part 0 b) hr hL hne
  have hratio : b*(t/b) = t := by field_simp
  rw [N1_1.part_part c hbI (Ioo_subset_Icc_self hr),hratio,
    part_prefix_tail ht htb hb] at hjoin
  exact hjoin

/-- Equality of a directed incoming prefix and of its subsequent physical
piece yields equality of the longer prefixes. -/
theorem prefix_eq_of_piece_eq {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    {t s b e : ℝ} (ht : 0 < t) (hs : 0 < s) (htb : t < b) (hse : s < e)
    (hb : b ≤ 1) (he : e ≤ 1) (hpre : c.part 0 t = d.part 0 s)
    (hpiece : c.part t b = d.part s e) : c.part 0 b = d.part 0 e := by
  rw [← join_prefix_tail hc ht htb hb,← join_prefix_tail hd hs hse he,hpre,hpiece]

/-- Agreement past every positive common prefix extends to the entire simple
path. Compactness of the set of matching clock pairs handles limit contacts
without requiring a finite number of excursions. -/
theorem eq_of_prefix_extension {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (h0 : c.start = d.start) (h1 : c.finish = d.finish)
    (hstart : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo (0 : ℝ) 1, c.part 0 t = d.part 0 s)
    (hnext : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, c.part 0 t = d.part 0 s →
      ∃ b e, t < b ∧ b ≤ 1 ∧ s < e ∧ e ≤ 1 ∧ c.part t b = d.part s e) :
    c = d := by
  let I := Icc (0 : ℝ) 1
  let E := {z : ℝ × ℝ | z.1 ∈ I ∧ z.2 ∈ I ∧ c.part 0 z.1 = d.part 0 z.2}
  have hcont (f : Curve) : Continuous (fun t : ℝ => f.part 0 t) := by
    have h : Continuous (fun t : ℝ => Curve.ofRaw (CurveMeas.partOf f.rep 0 t)) :=
      CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    simpa only [← CurveMeas.part_eq_partOf] using h
  have hE : IsCompact E := by
    let A := {z : ℝ × ℝ | c.part 0 z.1 = d.part 0 z.2}
    have hA : IsClosed A := isClosed_eq ((hcont c).comp continuous_fst) ((hcont d).comp continuous_snd)
    have he : E = (I ×ˢ I) ∩ A := by ext z; simp only [E,A,mem_setOf_eq,mem_inter_iff,mem_prod,and_assoc]
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right hA
  obtain ⟨t₀,ht₀,s₀,hs₀,hinit⟩ := hstart
  have hEne : E.Nonempty := ⟨(t₀,s₀),Ioo_subset_Icc_self ht₀,Ioo_subset_Icc_self hs₀,hinit⟩
  obtain ⟨z,hz,hmax⟩ := hE.exists_isMaxOn hEne continuous_fst.continuousOn
  obtain ⟨t,s⟩ := z
  obtain ⟨ht,hs,hpre⟩ := hz
  have ht0 : 0 < t := ht₀.1.trans_le (hmax (show (t₀,s₀) ∈ E from
    ⟨Ioo_subset_Icc_self ht₀,Ioo_subset_Icc_self hs₀,hinit⟩))
  have hend := congrArg Curve.finish hpre
  rw [N1_1J.part_finish,N1_1J.part_finish] at hend
  have hs0 : 0 < s := by
    by_contra hn
    have he : s = 0 := le_antisymm (le_of_not_gt hn) hs.1
    rw [he] at hend
    change c.run t = d.start at hend
    rw [← h0] at hend
    exact ht0.ne' (hc ht ⟨le_rfl,zero_le_one⟩ hend)
  by_cases ht1 : t = 1
  · have hs1 : s = 1 := by
      rw [ht1] at hend
      change c.finish = d.run s at hend
      rw [h1] at hend
      exact (hd ⟨zero_le_one,le_rfl⟩ hs hend).symm
    simpa only [ht1,hs1,N1_1.part_zero_one] using hpre
  by_cases hs1 : s = 1
  · rw [hs1] at hend
    change c.run t = d.finish at hend
    rw [← h1] at hend
    exact False.elim (ht1 (hc ht ⟨zero_le_one,le_rfl⟩ hend))
  obtain ⟨b,e,htb,hb,hse,he,hpiece⟩ := hnext t ⟨ht0,lt_of_le_of_ne ht.2 ht1⟩
    s ⟨hs0,lt_of_le_of_ne hs.2 hs1⟩ hpre
  have hlong := prefix_eq_of_piece_eq hc hd ht0 hs0 htb hse hb he hpre hpiece
  have hmem : (b,e) ∈ E := ⟨⟨ht0.le.trans htb.le,hb⟩,⟨hs0.le.trans hse.le,he⟩,hlong⟩
  exact False.elim ((not_lt_of_ge (hmax hmem)) htb)

end IGBlueprint.Lib.N14_1
