import IGBlueprint.Lib.N21_1PairOneContact
import IGBlueprint.Lib.N21_1PairOrientedGaps

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A finite family outside the one contact group has bounded Lipschitz
cotangent drift on its common localized interval. -/
theorem one_contact_regular_terms {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ≥0} {X Y : ι → Angle} (hX : ∀ i, Continuous (X i)) (hY : ∀ i, Continuous (Y i))
    (ρ : ι → ℝ) (G : Finset ι) {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    (hXi : ∀ i ∉ G, ∀ t ≤ T, X i t ∈ Icc ε (2*π-ε))
    (hYi : ∀ i ∉ G, ∀ t ≤ T, Y i t ∈ Icc ε (2*π-ε)) :
    ∃ (A C : Angle) (L : ℝ), Continuous A ∧ Continuous C ∧ 0 ≤ L ∧
      (∀ t ≤ T, (∫ u in (0:ℝ)..t, A u.toNNReal) = ∑ i ∈ Finset.univ.filter (· ∉ G), (ρ i/2)*cotInt (X i) t) ∧
      (∀ t ≤ T, (∫ u in (0:ℝ)..t, C u.toNNReal) = ∑ i ∈ Finset.univ.filter (· ∉ G), (ρ i/2)*cotInt (Y i) t) ∧
      (∀ t ≤ T, |A t-C t| ≤ L*∑ i, |X i t-Y i t|) ∧
      ∀ i ∉ G, ∀ t ≤ T, |Real.cot (X i t/2)-Real.cot (Y i t/2)| ≤ L*∑ j, |X j t-Y j t| := by
  let J := Finset.univ.filter (· ∉ G)
  let c := GapPath.gDrift 1 0 ε
  obtain ⟨L₀,hc⟩ := (GapPath.admissible_gDrift (a := 1) (m := 0) zero_le_one hε hεπ).1
  have hcEq (x : ℝ) (hx : x ∈ Icc ε (2*π-ε)) : c x = Real.cot (x/2) := by
    simp [c,GapPath.gDrift,GapPath.clampE_of_mem hx]
  let A (t : ℝ≥0) := ∑ i ∈ J, (ρ i/2)*c (X i t)
  let C (t : ℝ≥0) := ∑ i ∈ J, (ρ i/2)*c (Y i t)
  let L : ℝ := (L₀:ℝ)*(1+∑ i ∈ J, |ρ i/2|)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg L₀.2 (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg (ρ i/2)))
  have hAc : Continuous A := continuous_finset_sum _ fun i _ => continuous_const.mul (hc.continuous.comp (hX i))
  have hCc : Continuous C := continuous_finset_sum _ fun i _ => continuous_const.mul (hc.continuous.comp (hY i))
  have hInt (Q : ι → Angle) (hQ : ∀ i, Continuous (Q i))
      (hQi : ∀ i ∉ G, ∀ t ≤ T, Q i t ∈ Icc ε (2*π-ε)) (t : ℝ≥0) (ht : t ≤ T) :
      (∫ u in (0:ℝ)..t, ∑ i ∈ J, (ρ i/2)*c (Q i u.toNNReal)) =
      ∑ i ∈ J, (ρ i/2)*cotInt (Q i) t := by
    have hi (i : ι) : IntervalIntegrable (fun u : ℝ => (ρ i/2)*c (Q i u.toNNReal)) volume 0 t :=
      ((hc.continuous.comp ((hQ i).comp continuous_real_toNNReal)).intervalIntegrable _ _).const_mul (ρ i/2)
    rw [intervalIntegral.integral_finset_sum fun i _ => hi i]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul]
    apply congrArg (fun x : ℝ => ρ i/2*x)
    unfold cotInt
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
    have hi' : i ∉ G := (Finset.mem_filter.1 hi).2
    exact hcEq _ (hQi i hi' _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
  have hdist (t : ℝ≥0) (i : ι) : |c (X i t)-c (Y i t)| ≤ (L₀:ℝ)*∑ j, |X j t-Y j t| := by
    have h := hc.dist_le_mul (X i t) (Y i t)
    simp only [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (X j t-Y j t)) (Finset.mem_univ i)) L₀.2)
  refine ⟨A,C,L,hAc,hCc,hL,hInt X hX hXi,hInt Y hY hYi,?_,?_⟩
  · intro t _
    unfold A C
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : (∑ i ∈ J, |ρ i/2*c (X i t)-ρ i/2*c (Y i t)|) ≤
        ∑ i ∈ J, |ρ i/2| *((L₀:ℝ)*∑ j, |X j t-Y j t|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (hdist t i) (abs_nonneg _)
    refine hsum.trans ?_
    rw [← Finset.sum_mul]
    have hs : 0 ≤ ∑ i ∈ J, |ρ i/2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hcoef : (∑ i ∈ J, |ρ i/2|)*(L₀:ℝ) ≤ L := by dsimp [L]; nlinarith [L₀.2]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · intro i hi t ht
    rw [← hcEq _ (hXi i hi t ht),← hcEq _ (hYi i hi t ht)]
    refine (hdist t i).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    dsimp [L]
    have hs : 0 ≤ ∑ i ∈ J, |ρ i/2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc
      (L₀:ℝ) = (L₀:ℝ)*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) L₀.2

/-- Frozen radial paths in a common one-contact window have identical
states throughout the window. The chosen contact group may be empty,
in which case any label can be chosen and all cotangent terms are
regular. -/
theorem radial_one_contact_window_unique_of_noise_eq {q μ : ℝ} {a : CircleWord} {R S : Radial} {B B' : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B')
    {T : ℝ≥0} (hT : (T:ℝ≥0∞) ≤ R.life) (hT' : (T:ℝ≥0∞) ≤ S.life)
    (hB : ∀ t ≤ T, B t=B' t)
    (reflect : Bool) (k : a.Idx) (G : Finset a.Idx)
    (hG : ∀ i ∈ G, a.gap i = a.gap k) (hρ : -2 < ∑ i ∈ G, a.ρ i)
    {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    (hR : ∀ i ∉ G, ∀ t ≤ T, orientGap reflect (R.gap a i t) ∈ Icc ε (2*π-ε))
    (hS : ∀ i ∉ G, ∀ t ≤ T, orientGap reflect (S.gap a i t) ∈ Icc ε (2*π-ε)) :
    ∀ t ≤ T, R.W t = S.W t ∧ ∀ i, R.V i t = S.V i t := by
  classical
  let X (i : a.Idx) (t : ℝ≥0) := orientGap reflect (R.gap a i t)
  let Y (i : a.Idx) (t : ℝ≥0) := orientGap reflect (S.gap a i t)
  have hX (i : a.Idx) : Continuous (X i) := (continuous_orientGap reflect).comp (((hs.1.2.1 _).add continuous_const).sub hs.1.1)
  have hY (i : a.Idx) : Continuous (Y i) := (continuous_orientGap reflect).comp (((hs'.1.2.1 _).add continuous_const).sub hs'.1.1)
  have hnx (i : a.Idx) : noCollisionTime (X i) T := noCollisionTime_orient ((hs.2 T hT).2.2.1 i).1 reflect
  have hny (i : a.Idx) : noCollisionTime (Y i) T := noCollisionTime_orient ((hs'.2 T hT').2.2.1 i).1 reflect
  obtain ⟨A,C,L,hAc,hCc,hL,hAi,hCi,hforce,hvel⟩ := one_contact_regular_terms hX hY a.ρ G hε hεπ hR hS
  let p := 1+(∑ i ∈ G, a.ρ i)/2
  have hp : 0 < p := by dsimp [p]; linarith
  let z (i : a.Idx) := orientGap reflect (a.gap i)
  let N (t : ℝ≥0) := if reflect then Real.sqrt q*B t+q*μ*t else -Real.sqrt q*B t-q*μ*t
  have hgroup (Q : Radial) {b : Angle} (hQ : Q.solves q μ a b) (hQT : (T:ℝ≥0∞) ≤ Q.life) :
    ∀ i ∈ insert k G, ∀ t ≤ T, orientGap reflect (Q.gap a i t) = orientGap reflect (Q.gap a k t) := by
    intro i hi t ht
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rfl
    · rw [radial_same_gap_persist hQ (hG i hi) t ((ENNReal.coe_le_coe.2 ht).trans hQT)]
  have hsum (Q : a.Idx → Angle) (hQ : ∀ i ∈ insert k G, ∀ t ≤ T, Q i t=Q k t)
      (t : ℝ≥0) (ht : t ≤ T) : (∑ i : a.Idx, (a.ρ i/2)*cotInt (Q i) t) =
        (p-1)*cotInt (Q k) t+∑ i ∈ Finset.univ.filter (· ∉ G), (a.ρ i/2)*cotInt (Q i) t := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G)]
    have he : Finset.univ.filter (· ∈ G) = G := by ext i; simp
    rw [he]
    have hh : ∑ i ∈ G, (a.ρ i/2)*cotInt (Q i) t = ∑ i ∈ G, (a.ρ i/2)*cotInt (Q k) t := by
      apply Finset.sum_congr rfl
      intro i hi
      apply congrArg (fun x : ℝ => (a.ρ i/2)*x)
      unfold cotInt
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      exact congrArg (fun x => Real.cot (x/2)) (hQ i (Finset.mem_insert_of_mem hi) _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht))
    rw [hh,← Finset.sum_mul,← Finset.sum_div]
    dsimp [p]; ring
  have heX (i : a.Idx) (t : ℝ≥0) (ht : t ≤ T) : X i t=z i+N t+cotInt (X i) t+(p-1)*cotInt (X k) t+
      ∫ u in (0:ℝ)..t, A u.toNNReal := by
    have h := radial_oriented_gap_equation hs reflect i ((ENNReal.coe_le_coe.2 ht).trans hT)
    change X i t=z i+N t+cotInt (X i) t+∑ j : a.Idx, (a.ρ j/2)*cotInt (X j) t at h
    rw [hsum X (hgroup R hs hT) t ht,← hAi t ht] at h
    rw [h]; ring
  have heY (i : a.Idx) (t : ℝ≥0) (ht : t ≤ T) : Y i t=z i+N t+cotInt (Y i) t+(p-1)*cotInt (Y k) t+
      ∫ u in (0:ℝ)..t, C u.toNNReal := by
    have h := radial_oriented_gap_equation hs' reflect i ((ENNReal.coe_le_coe.2 ht).trans hT')
    rw [← hB t ht] at h
    change Y i t=z i+N t+cotInt (Y i) t+∑ j : a.Idx, (a.ρ j/2)*cotInt (Y j) t at h
    rw [hsum Y (hgroup S hs' hT') t ht,← hCi t ht] at h
    rw [h]; ring
  have hgap := one_contact_family_unique hp hL hX hY hnx hny hAc hCc k (insert k G) (Finset.mem_insert_self _ _)
    (hgroup R hs hT) (hgroup S hs' hT') heX heY hforce
    (fun i hi => hvel i (fun hi' => hi (Finset.mem_insert_of_mem hi')))
  have hW (t : ℝ≥0) (ht : t ≤ T) : R.W t=S.W t := by
    have h1 := (hs.2 t ((ENNReal.coe_le_coe.2 ht).trans hT)).2.2.2
    have h2 := (hs'.2 t ((ENNReal.coe_le_coe.2 ht).trans hT')).2.2.2
    have hI (i : a.Idx) : cotInt (R.gap a i) t = cotInt (S.gap a i) t := by
      unfold cotInt
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (show 0 ≤ (t:ℝ) from t.2)] at hu
      have hh := hgap _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht) i
      exact congrArg (fun x => Real.cot (x/2)) (orientGap_injective reflect hh)
    rw [h1,h2,← hB t ht,Finset.sum_congr rfl (fun i _ => congrArg (fun x : ℝ => a.ρ i*x) (hI i))]
  exact fun t ht => ⟨hW t ht,radial_force_eq_of_driver_eq hs hs' hT hT' hW t ht⟩

theorem radial_one_contact_window_unique {q μ : ℝ} {a : CircleWord} {R S : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B)
    {T : ℝ≥0} (hT : (T:ℝ≥0∞) ≤ R.life) (hT' : (T:ℝ≥0∞) ≤ S.life)
    (reflect : Bool) (k : a.Idx) (G : Finset a.Idx)
    (hG : ∀ i ∈ G, a.gap i = a.gap k) (hρ : -2 < ∑ i ∈ G, a.ρ i)
    {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    (hR : ∀ i ∉ G, ∀ t ≤ T, orientGap reflect (R.gap a i t) ∈ Icc ε (2*π-ε))
    (hS : ∀ i ∉ G, ∀ t ≤ T, orientGap reflect (S.gap a i t) ∈ Icc ε (2*π-ε)) :
    ∀ t ≤ T, R.W t = S.W t ∧ ∀ i, R.V i t = S.V i t :=
  radial_one_contact_window_unique_of_noise_eq hs hs' hT hT' (fun _ _ => rfl) reflect k G hG hρ hε hεπ hR hS

end IGBlueprint.Lib.N21_1Pair
