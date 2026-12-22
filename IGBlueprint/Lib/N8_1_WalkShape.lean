import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_AllowedChart
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_1Meas

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

def walk8 (s : Side) (w : Word) : Curve :=
  if w.sites s ∩ s.ray = ∅ then alongRay s
  else Curve.ofRaw (rawLine (N7_3Geometry.connectX s w))

def Clear8 (s : Side) (w : Word) (r : ℝ) : Prop := 0 < r ∧ ∀ x ∈ w.sites s ∩ s.ray, r < |x|

theorem pole_mem_allowed (s : Side) : (pole : Sph) ∈ Allowed8 s := by
  refine ⟨N1_1.pole_mem_closure_half, fun ⟨x, _, hx⟩ => ?_⟩
  exact OnePoint.coe_ne_infty (x : ℂ) hx

theorem realPt_mem_allowed (s : Side) {a : ℝ} (ha : 0 ≤ a) : realPt (s.sign * a) ∈ Allowed8 s := by
  refine ⟨N4_5J.realPt_mem_closure _, fun ⟨x, hx, he⟩ => ?_⟩
  have h1 : x = s.sign * a := Complex.ofReal_injective (OnePoint.coe_injective he)
  have h2 : 0 < s.opp.sign * x := hx
  rw [h1] at h2
  cases s <;> simp [Side.opp, Side.sign] at h2 <;> linarith

theorem open_of_raw8 {p : RawCurve} (hp : Function.Injective p) :
    ∀ z ∈ (Curve.ofRaw p).openTrace, ∃ u : unitInterval, (0 : ℝ) < u ∧ (u : ℝ) < 1 ∧ z = p u := by
  rintro z ⟨t, ht, rfl⟩
  have hsimp : (Curve.ofRaw p).Simple := N4_5B.simple_ofRaw hp
  have htm : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hmem : (Curve.ofRaw p).run t ∈ (Curve.ofRaw p).trace := ⟨t, htm, rfl⟩
  rw [N4_1.trace_ofRaw] at hmem
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, lt_of_le_of_ne u.2.1 ?_, lt_of_le_of_ne u.2.2 ?_, hu.symm⟩
  · intro h
    have h1 : (Curve.ofRaw p).run t = (Curve.ofRaw p).run 0 := by
      rw [← hu, show u = 0 from Subtype.ext h.symm]; exact (N4_3Rep.start_ofRaw p).symm
    exact ht.1.ne' (hsimp htm unitInterval.zero_mem h1)
  · intro h
    have h1 : (Curve.ofRaw p).run t = (Curve.ofRaw p).run 1 := by
      rw [← hu, show u = 1 from Subtype.ext h]; exact (N4_3Rep.finish_ofRaw p).symm
    exact ht.2.ne (hsimp htm unitInterval.one_mem h1)

theorem WalkShape (s : Side) (w : Word) :
    (walk8 s w).Simple ∧ (walk8 s w).start = pt 0 ∧ (walk8 s w).trace ⊆ Allowed8 s ∧
    ∀ z ∈ (walk8 s w).openTrace, ∃ r, Clear8 s w r ∧ z = realPt (s.sign * r) := by
  have hsne : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
  by_cases hE : w.sites s ∩ s.ray = ∅
  · have hdef : walk8 s w = Curve.ofRaw (rawAlongRay s) := by
      unfold walk8; rw [if_pos hE, alongRay_eq_ofRaw]
    have happ : ∀ u : unitInterval, rawAlongRay s u =
        if (u : ℝ) < 1 then realPt (s.sign * ((u : ℝ) / (1 - (u : ℝ)))) else pole := by
      intro u
      show (if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole) = _
      rw [mul_div_assoc]
    have hinj : Function.Injective (rawAlongRay s) := by
      intro u v h
      rw [happ, happ] at h
      apply Subtype.ext
      by_cases hu : (u : ℝ) < 1
      · by_cases hv : (v : ℝ) < 1
        · rw [if_pos hu, if_pos hv] at h
          have h1 := mul_left_cancel₀ hsne
            (Complex.ofReal_injective (OnePoint.coe_injective h))
          rw [div_eq_div_iff (sub_pos.2 hu).ne' (sub_pos.2 hv).ne'] at h1
          linear_combination h1
        · rw [if_pos hu, if_neg hv] at h
          exact (OnePoint.coe_ne_infty _ h).elim
      · by_cases hv : (v : ℝ) < 1
        · rw [if_neg hu, if_pos hv] at h
          exact (OnePoint.coe_ne_infty _ h.symm).elim
        · rw [le_antisymm u.2.2 (not_lt.1 hu), le_antisymm v.2.2 (not_lt.1 hv)]
    rw [hdef]
    refine ⟨N4_5B.simple_ofRaw hinj, ?_, ?_, ?_⟩
    · rw [N4_3Rep.start_ofRaw, happ, if_pos (by norm_num)]
      simp [realPt]
    · rw [N4_1.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      rw [happ]
      split_ifs with hu
      · exact realPt_mem_allowed s (div_nonneg u.2.1 (sub_pos.2 hu).le)
      · exact pole_mem_allowed s
    · intro z hz
      obtain ⟨u, hu0, hu1, rfl⟩ := open_of_raw8 hinj z hz
      refine ⟨(u : ℝ) / (1 - (u : ℝ)), ⟨div_pos hu0 (sub_pos.2 hu1), ?_⟩, ?_⟩
      · rw [hE]; simp
      · rw [happ, if_pos hu1]
  · have hne : (abs '' (w.sites s ∩ s.ray)).Nonempty := (nonempty_iff_ne_empty.2 hE).image abs
    have hfin : (abs '' (w.sites s ∩ s.ray)).Finite :=
      ((finite_sites s w).subset inter_subset_left).image abs
    set R := sInf (abs '' (w.sites s ∩ s.ray)) with hR
    have hRpos : 0 < R := by
      obtain ⟨y, ⟨_, hy⟩, he⟩ := hne.csInf_mem hfin
      rw [hR, ← he]
      refine abs_pos.2 fun h0 => ?_
      rw [h0] at hy; simp [Side.ray] at hy
    have hx : N7_3Geometry.connectX s w = s.sign * R := rfl
    have hdef : walk8 s w = Curve.ofRaw (rawLine (s.sign * R)) := by
      unfold walk8; rw [if_neg hE, hx]
    have happ : ∀ u : unitInterval, rawLine (s.sign * R) u = realPt (s.sign * ((u : ℝ) * R)) := by
      intro u
      show realPt ((u : ℝ) * (s.sign * R)) = _
      rw [mul_left_comm]
    have hinj : Function.Injective (rawLine (s.sign * R)) := by
      intro u v h
      rw [happ, happ] at h
      apply Subtype.ext
      have h1 := mul_left_cancel₀ hsne (Complex.ofReal_injective (OnePoint.coe_injective h))
      exact mul_right_cancel₀ hRpos.ne' h1
    rw [hdef]
    refine ⟨N4_5B.simple_ofRaw hinj, ?_, ?_, ?_⟩
    · rw [N4_3Rep.start_ofRaw, happ]
      simp [realPt]
    · rw [N4_1.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      rw [happ]
      exact realPt_mem_allowed s (mul_nonneg u.2.1 hRpos.le)
    · intro z hz
      obtain ⟨u, hu0, hu1, rfl⟩ := open_of_raw8 hinj z hz
      refine ⟨(u : ℝ) * R, ⟨mul_pos hu0 hRpos, fun x hx => ?_⟩, happ u⟩
      have h1 : R ≤ |x| := csInf_le hfin.bddBelow ⟨x, hx, rfl⟩
      exact lt_of_lt_of_le (mul_lt_of_lt_one_left hRpos hu1) h1

end IGBlueprint.Lib.N8_1StageAlign
