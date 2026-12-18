import IGBlueprint.Lib.N21_1PairCodeCompact
import IGBlueprint.Lib.N21_1PairCutWord

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad exists_dyad_btwn)

theorem cut_atGap_sum (a : CircleWord) (R : Radial) (t : ℝ≥0) (e : ℝ) :
    (R.atCut a t).atGap e = ∑ i : a.Idx, if R.gap a i t=e then a.ρ i else 0 := by
  classical
  unfold CircleWord.atGap
  rw [← Equiv.sum_comp (cutLabel R a t)]
  simp only [Function.comp_apply,cutLabel_gap,cutLabel_ρ]

/-- The exact group at one end of the cut determines the killing test. -/
theorem cut_atGap_le_iff (a : CircleWord) (R : Radial) (t : ℝ≥0) (e : ℝ) :
    (R.atCut a t).atGap e ≤ -2 ↔
    ∃ G : Finset a.Idx, (∑ i ∈ G, a.ρ i) ≤ -2 ∧ ∀ i, i ∈ G ↔ R.gap a i t=e := by
  classical
  let G := Finset.univ.filter (fun i : a.Idx => R.gap a i t=e)
  have hG (i : a.Idx) : i ∈ G ↔ R.gap a i t=e := by simp [G]
  have hs : (R.atCut a t).atGap e=∑ i ∈ G, a.ρ i := by rw [cut_atGap_sum,Finset.sum_filter]
  constructor
  · intro h
    exact ⟨G,hs ▸ h,hG⟩
  · rintro ⟨S,hS,hS'⟩
    have he : S=G := Finset.ext fun i => (hS' i).trans (hG i).symm
    rwa [hs,← he]

/-- Every finite family of excluded force labels has a common strictly
positive distance from the chosen endpoint. -/
theorem contact_margin (a : CircleWord) (G : Finset a.Idx) (R : Radial) (t : ℝ≥0) (e : ℝ)
    (h : ∀ i ∉ G, R.gap a i t≠e) :
    ∃ n : ℕ, ∀ i ∉ G, 1/((n:ℝ)+1) ≤ |R.gap a i t-e| := by
  classical
  let A := insert 1 ((Finset.univ.filter (· ∉ G)).image (fun i => |R.gap a i t-e|))
  have hA : A.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hpos (x : ℝ) (hx : x ∈ A) : 0 < x := by
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · norm_num
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hx'
      exact abs_pos.2 (sub_ne_zero.2 (h i (Finset.mem_filter.1 hi).2))
  have hp := hpos _ (A.min'_mem hA)
  obtain ⟨n,hn⟩ := exists_nat_gt (A.min' hA)⁻¹
  refine ⟨n,fun i hi => ?_⟩
  have hmem : |R.gap a i t-e| ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩,rfl⟩)
  have hmin := A.min'_le _ hmem
  refine le_trans ?_ hmin
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
  have hh := mul_le_mul_of_nonneg_left hn.le hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hh
  nlinarith

/-- Existence of an earlier threshold contact is a Borel event in decoded
continuous path space, including exact contact weights when adjacent
groups coalesce. -/
theorem measurable_early_atGap (a : CircleWord) (e : ℝ) :
    Measurable (fun c : RadialCode => ∃ t : ℝ≥0, (t:ℝ≥0∞) < c.2.2 ∧ (decodeRadial c |>.atCut a t).atGap e ≤ -2) := by
  classical
  let Q (c : RadialCode) := ∃ j k : ℕ, (dyad j k:ℝ≥0∞) < c.2.2 ∧
    ∃ G : Finset a.Idx, (∑ i ∈ G,a.ρ i) ≤ -2 ∧
      ∃ n : ℕ, ∃ t ≤ dyad j k, contactScore a G e (1/((n:ℝ)+1)) c t=0
  have he (c : RadialCode) : (∃ t : ℝ≥0, (t:ℝ≥0∞) < c.2.2 ∧ (decodeRadial c |>.atCut a t).atGap e ≤ -2) ↔ Q c := by
    constructor
    · rintro ⟨t,ht,hkill⟩
      obtain ⟨j,k,htd,hd⟩ := exists_dyad_btwn ht
      obtain ⟨G,hG,hiff⟩ := (cut_atGap_le_iff a (decodeRadial c) t e).1 hkill
      obtain ⟨n,hn⟩ := contact_margin a G (decodeRadial c) t e (fun i hi h => hi ((hiff i).2 h))
      exact ⟨j,k,hd,G,hG,n,t,htd.le,(contactScore_zero_iff _ _ _ _ _ _).2 ⟨fun i hi => (hiff i).1 hi,hn⟩⟩
    · rintro ⟨j,k,hdk,G,hG,n,t,ht,hzero⟩
      obtain ⟨h1,h2⟩ := (contactScore_zero_iff _ _ _ _ _ _).1 hzero
      refine ⟨t,(ENNReal.coe_le_coe.2 ht).trans_lt hdk,(cut_atGap_le_iff a (decodeRadial c) t e).2 ⟨G,hG,fun i => ⟨h1 i,?_⟩⟩⟩
      intro hi
      by_contra hn
      have hh := h2 i hn
      rw [hi,sub_self,abs_zero] at hh
      exact (not_le_of_gt (by positivity : 0 < 1/((n:ℝ)+1))) hh
  have hQ : Measurable Q := by
    unfold Q
    apply Measurable.exists; intro j
    apply Measurable.exists; intro k
    refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_snd.snd)).and ?_
    apply Measurable.exists; intro G
    refine measurable_const.and ?_
    apply Measurable.exists; intro n
    exact measurableSet_setOfPred.1 (measurableSet_exists_zero_on
      (measurable_contactScore a G e _) (continuous_contactScore a G e _) (contactScore_nonneg a G e _) (dyad j k))
  have heq := funext (fun c => propext (he c))
  rw [heq]; exact hQ

theorem measurable_early_killed (a : CircleWord) :
    Measurable (fun c : RadialCode => ∃ t : ℝ≥0, (t:ℝ≥0∞) < c.2.2 ∧ (decodeRadial c |>.atCut a t).killed) := by
  have h := (measurable_early_atGap a 0).or (measurable_early_atGap a (2*π))
  have he : (fun c : RadialCode => ∃ t : ℝ≥0, (t:ℝ≥0∞) < c.2.2 ∧ (decodeRadial c |>.atCut a t).killed) =
      fun c => (∃ t : ℝ≥0, (t:ℝ≥0∞) < c.2.2 ∧ (decodeRadial c |>.atCut a t).atGap 0 ≤ -2) ∨
        ∃ t : ℝ≥0, (t:ℝ≥0∞) < c.2.2 ∧ (decodeRadial c |>.atCut a t).atGap (2*π) ≤ -2 := by
    funext c; apply propext
    simp only [CircleWord.killed,and_or_left,exists_or]
  rw [he]; exact h

/-- Killing at a specified measurable finite time is a Borel event. -/
theorem measurable_killed_at (a : CircleWord) {T : RadialCode → ℝ≥0} (hT : Measurable T) :
    Measurable (fun c => (decodeRadial c |>.atCut a (T c)).killed) := by
  have hg (i : a.Idx) := (measurable_decodeRadial_gap a i).comp (measurable_id.prodMk hT)
  have hsum (e : ℝ) : Measurable (fun c : RadialCode => (decodeRadial c |>.atCut a (T c)).atGap e) := by
    simp_rw [cut_atGap_sum]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite (measurableSet_eq_fun (hg i) measurable_const)
      measurable_const measurable_const
  exact (measurableSet_setOfPred.1 (measurableSet_le (hsum 0) measurable_const)).or
    (measurableSet_setOfPred.1 (measurableSet_le (hsum (2*π)) measurable_const))

end IGBlueprint.Lib.N21_1Pair
