import IGBlueprint.Lib.N21_1PairShift
import IGBlueprint.Lib.N21_1PairCoincidence

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Zero occupation of the endpoints and reciprocal integrability are
preserved under a finite cut within the original radial lifetime. -/
theorem noCollisionTime_cut {X : Angle} {s t : ℝ≥0} (hx : noCollisionTime X (s+t)) :
    noCollisionTime (fun u => X (s+u)) t := by
  have ha : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) ((s:ℝ)+t)), X u.toNNReal ∈ Ioo 0 (2*π) := by
    simpa only [NNReal.coe_add] using hx.1
  refine ⟨?_,ChartRad.intervalIntegrable_shift (f := fun u => (X u)⁻¹) s t.2
      (by simpa only [NNReal.coe_add] using hx.2.1),
    ChartRad.intervalIntegrable_shift (f := fun u => (2*π-X u)⁻¹) s t.2
      (by simpa only [NNReal.coe_add] using hx.2.2)⟩
  filter_upwards [ae_restrict_of_ae (ChartRad.ae_shift s t.2 ha),ae_restrict_mem measurableSet_Icc] with u hu hm
  have he : (u+(s:ℝ)).toNNReal = s+u.toNNReal := by
    calc
      _ = u.toNNReal+(s:ℝ).toNNReal := Real.toNNReal_add hm.1 s.2
      _ = s+u.toNNReal := by simp [add_comm]
  exact he ▸ hu hm

/-- A fixed-labelled gap obeys the same integrated force equation after
any deterministic cut within the lifetime. -/
theorem radial_gap_eq_cut_of_forces {a : CircleWord} {R : Radial}
    {z : a.Idx → ℝ} {T : ℝ≥0}
    (hR : Continuous R.W ∧ ∀ i, Continuous (R.V i))
    (hf : ∀ t ≤ T, ∀ i : a.Idx, noCollisionTime (R.gap a i) t ∧
      R.V i.val t=z i+cotInt (R.gap a i) t)
    (i : a.Idx) {s t : ℝ≥0} (ht : s+t ≤ T) :
    R.gap a i (s+t) = R.gap a i s+(R.W s-R.W (s+t)) + cotInt (fun u => R.gap a i (s+u)) t := by
  have hs' : s ≤ T := (show s ≤ s+t from le_self_add).trans ht
  have hct := (hf (s+t) ht i).2
  have hcs := (hf s hs' i).2
  have hc : Continuous (R.gap a i) := ((hR.2 _).add continuous_const).sub hR.1
  have hI := GapContraction.intervalIntegrable_cot hc (hf (s+t) ht i).1
  have hsplit := integral_split_shift (f := fun u => Real.cot (R.gap a i u/2)) hI
  change cotInt (R.gap a i) (s+t) = cotInt (R.gap a i) s+cotInt (fun u => R.gap a i (s+u)) t at hsplit
  rw [hsplit] at hct
  change R.V i.val (s+t)+a.offset i-R.W (s+t) = R.V i.val s+a.offset i-R.W s+(R.W s-R.W (s+t)) + cotInt (fun u => R.gap a i (s+u)) t
  rw [hct,hcs]
  ring

theorem radial_gap_eq_cut {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (i : a.Idx) {s t : ℝ≥0} (ht : ((s+t:ℝ≥0):ℝ≥0∞) ≤ R.life) :
    R.gap a i (s+t) = R.gap a i s+(R.W s-R.W (s+t)) + cotInt (fun u => R.gap a i (s+u)) t :=
  radial_gap_eq_cut_of_forces ⟨hs.1.1,hs.1.2.1⟩
    (fun u hu => (hs.2 u ((ENNReal.coe_le_coe.2 hu).trans ht)).2.2.1) i le_rfl

/-- The span between any two cut-ordered labelled forces is
nonincreasing on the original clock, including intervals containing
admissible contacts. -/
theorem radial_gap_distance_nonincreasing_of_forces {a : CircleWord} {R : Radial}
    {z : a.Idx → ℝ} {s t : ℝ≥0}
    (hR : Continuous R.W ∧ ∀ i, Continuous (R.V i))
    (hf : ∀ u ≤ t, ∀ i : a.Idx, noCollisionTime (R.gap a i) u ∧
      R.V i.val u=z i+cotInt (R.gap a i) u)
    (i j : a.Idx) (hst : s ≤ t) :
    |R.gap a i t-R.gap a j t| ≤ |R.gap a i s-R.gap a j s| := by
  let d := t-s
  have hd : s+d = t := add_tsub_cancel_of_le hst
  have hsd : s+d ≤ t := hd.le
  have hni := noCollisionTime_cut ((hf (s+d) hsd i).1)
  have hnj := noCollisionTime_cut ((hf (s+d) hsd j).1)
  have hci : Continuous (fun u => R.gap a i (s+u)) :=
    (((hR.2 _).add continuous_const).sub hR.1).comp (continuous_const.add continuous_id)
  have hcj : Continuous (fun u => R.gap a j (s+u)) :=
    (((hR.2 _).add continuous_const).sub hR.1).comp (continuous_const.add continuous_id)
  have hEq (k : a.Idx) (u : ℝ≥0) (hu : u ≤ d) :
      R.gap a k (s+u) = R.gap a k s+(R.W s-R.W (s+u))+
        1*cotInt (fun v => R.gap a k (s+v)) u + ∫ v in (0:ℝ)..u, (0:ℝ) := by
    have ht' : s+u ≤ t := (add_le_add (le_refl s) hu).trans hsd
    simpa only [one_mul,intervalIntegral.integral_zero,add_zero] using radial_gap_eq_cut_of_forces hR hf k ht'
  have h := forced_gap_comparison (p := 1) (B := fun u => R.W s-R.W (s+u))
    (A₁ := fun _ => 0) (A₂ := fun _ => 0) zero_le_one hci hcj continuous_const continuous_const hni hnj (hEq i) (hEq j) d le_rfl
  simpa only [hd,sub_self,abs_zero,intervalIntegral.integral_zero,add_zero] using h

theorem radial_gap_distance_nonincreasing {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (i j : a.Idx) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t:ℝ≥0∞) ≤ R.life) :
    |R.gap a i t-R.gap a j t| ≤ |R.gap a i s-R.gap a j s| :=
  radial_gap_distance_nonincreasing_of_forces ⟨hs.1.1,hs.1.2.1⟩
    (fun u hu => (hs.2 u ((ENNReal.coe_le_coe.2 hu).trans ht)).2.2.1) i j hst

/-- At every strictly positive time through the lifetime the radial cut
cannot have simultaneous contacts at opposite ends. Such a span would
force a span of at least one full turn at all earlier times, contradicting
zero occupation of the two endpoints. -/
theorem radial_gap_distance_lt_turn_of_forces {a : CircleWord} {R : Radial}
    {z : a.Idx → ℝ} {t : ℝ≥0}
    (hR : Continuous R.W ∧ ∀ i, Continuous (R.V i))
    (hf : ∀ u ≤ t, ∀ i : a.Idx, noCollisionTime (R.gap a i) u ∧
      R.V i.val u=z i+cotInt (R.gap a i) u)
    (i j : a.Idx) (ht₀ : 0 < t) : |R.gap a i t-R.gap a j t| < 2*π := by
  by_contra hbad
  have hle : 2*π ≤ |R.gap a i t-R.gap a j t| := not_lt.1 hbad
  have hi := (hf t le_rfl i).1.1
  have hj := (hf t le_rfl j).1.1
  have hfalse : ∀ᵐ u ∂volume.restrict (Icc 0 (t:ℝ)), False := by
    filter_upwards [hi,hj,ae_restrict_mem measurableSet_Icc] with u hui huj hu
    have hu' : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hh := hle.trans (radial_gap_distance_nonincreasing_of_forces hR hf i j hu')
    have habs : |R.gap a i u.toNNReal-R.gap a j u.toNNReal| < 2*π :=
      abs_lt.2 ⟨by linarith [hui.1,huj.2],by linarith [hui.2,huj.1]⟩
    exact (not_lt_of_ge hh) habs
  have hzero := ae_iff.1 hfalse
  simp only [not_false_eq_true,Set.setOf_true,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero] at hzero
  rw [ENNReal.ofReal_eq_zero] at hzero
  exact (not_le_of_gt (NNReal.coe_pos.2 ht₀)) hzero

theorem radial_gap_distance_lt_turn {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (i j : a.Idx) {t : ℝ≥0} (ht₀ : 0 < t)
    (ht : (t:ℝ≥0∞) ≤ R.life) : |R.gap a i t-R.gap a j t| < 2*π :=
  radial_gap_distance_lt_turn_of_forces ⟨hs.1.1,hs.1.2.1⟩
    (fun u hu => (hs.2 u ((ENNReal.coe_le_coe.2 hu).trans ht)).2.2.1) i j ht₀

end IGBlueprint.Lib.N21_1Pair
