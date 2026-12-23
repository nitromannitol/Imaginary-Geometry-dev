import IGBlueprint.Lib.N35_3FinChdMean
import IGBlueprint.Lib.N35_3PolePush
import IGBlueprint.S04Local
import IGBlueprint.Lib.N27_4FinRecover

/-!
# Node 35.3: the word and the opening as two launches in one half-disc window

`launch_valid35`: the word, seen through `targetMap e`, is a launch in the half disc of radius `3R < e`.
`launch_match35`: it matches the launch of the word of the opening. `common_read35`: one function reads both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

variable {K : ℝ} {w : Word} {v : ℂ} {e R x : ℝ}

/-- The word, seen from the chart in which infinity is at `-e`. -/
def lch35 (w : Word) (e : ℝ) : Launch := ⟨w, targetMap e, targetArgument e⟩

theorem targetMap_coe35 {e : ℝ} {z : ℂ} (h : (e:ℂ) + z ≠ 0) : targetMap e (pt z) = pt (e*z/(e+z)) := by
  change (if z = -(e:ℂ) then pole else pt (e*z/(e+z))) = _
  rw [if_neg fun h1 => h (by rw [h1]; ring)]

theorem targetMap_real35 {e t : ℝ} (ht : -e < t) : targetMap e (realPt t) = realPt (e*t/(e+t)) := by
  have h : (e:ℂ) + (t:ℂ) ≠ 0 := by exact_mod_cast (show 0 < e + t by linarith).ne'
  refine (targetMap_coe35 h).trans ?_
  show pt _ = pt _
  push_cast; rfl

theorem wall35 {t : ℝ} (ht : -e < t) : (lch35 w e).wall t = e*t/(e+t) := by
  show (value (targetMap e (realPt t))).re = _
  rw [targetMap_real35 ht]
  exact Complex.ofReal_re _

theorem wall_mono35 (he : 0 < e) {s t : ℝ} (hs : -e < s) (hst : s < t) : e*s/(e+s) < e*t/(e+t) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (mul_pos he he) (sub_pos.2 hst)]

theorem lift_targetMap35 (he : 0 < e) : Lift H (localCoord (targetMap e)) (targetArgument e) := by
  refine ⟨?_, fun z hz => ?_⟩
  · unfold targetArgument
    refine continuousOn_const.mul (ContinuousOn.sub (fun z hz => ?_) continuousOn_const)
    refine (Complex.continuousAt_arg (Or.inr ?_)).comp_continuousWithinAt
      (continuousWithinAt_id.add continuousWithinAt_const)
    show (z + (e:ℂ)).im ≠ 0
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact (show 0 < z.im from hz).ne'
  · have h1 : z + (e:ℂ) ≠ 0 := by rw [add_comm]; exact add_ne hz
    rw [(local_eventually hz).deriv_eq, (hasDerivAt_out hz).deriv]
    have h2 : ((e^2 : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero 2 he.ne')
    refine ⟨div_ne_zero h2 (pow_ne_zero 2 (add_ne hz)), ?_⟩
    have h3 : cis (targetArgument e z) = star (z+(e:ℂ))/(z+e) := by
      have h4 : targetArgument e z = -(2*(z+e).arg) := by
        unfold targetArgument
        rw [if_neg (not_lt.2 he.le)]; ring
      have h5 : cis (-(2*(z+(e:ℂ)).arg)) = (cis (2*(z+(e:ℂ)).arg))⁻¹ := by
        unfold cis
        rw [← Complex.exp_neg]
        congr 1; push_cast; ring
      rw [h4, h5, cis_two_arg35 h1, inv_div]
    have h6 : (z+(e:ℂ))*star (z+(e:ℂ)) = ((‖z+(e:ℂ)‖^2 : ℝ):ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h7 : ((‖z+(e:ℂ)‖^2 : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 h1))
    rw [h3, add_comm (e:ℂ) z, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg e)]
    rw [Complex.ofReal_div, div_mul_div_comm, div_eq_div_iff (pow_ne_zero 2 h1) (mul_ne_zero h7 h1), ← h6]
    ring

/-- The word is a launch in the window. -/
theorem launch_valid35 (hw : w.ready) (hR : 0 < R) (he : 3*R < e) :
    (lch35 w e).valid (N6_3Nest.semiNest R) := by
  have he0 : 0 < e := by linarith
  have h3R : 0 < 3*R := by linarith
  have hU : onSphere (N6_3Nest.semiNest R).outer.inside = pt '' halfDisk (3*R) := N6_3Nest.onSphere_hCap (3*R)
  have hP : points (N6_3Nest.semiNest R).outer.inside ⊆ H := fun z hz => (mem_hCap.1 hz).1
  have hflat : ∀ t ∈ (N6_3Nest.semiNest R).outer.flat, -e < t := fun t ht => by
    have : -(3*R) ≤ t := ht.1
    linarith
  refine ⟨hw, ?_, (continuous_targetMap he0.ne').continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (e:ℂ) + 0 ≠ 0 := by rw [add_zero]; exact Complex.ofReal_ne_zero.2 he0.ne'
    refine (targetMap_coe35 h).trans ?_
    rw [mul_zero, zero_div]
  · exact (Function.LeftInverse.injective (g := targetMap (-e))
      fun y => congrFun (targetMap_neg_comp he0.ne') y).injOn
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ H := hz.1
    refine ⟨outChart e z, outChart_mem he0.ne' hz', ?_⟩
    show pt _ = targetMap e (pt z)
    rw [targetMap_coe35 (add_ne hz'), outChart_eq (add_ne hz')]
  · rw [hU, N6_3Nest.closure_semi h3R]
    rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    have h1 : (e:ℂ) + z ≠ 0 := fun h0 => by
      have h2 : z = -(e:ℂ) := by linear_combination h0
      have h4 := hz.2
      rw [h2, norm_neg, Complex.norm_real, Real.norm_of_nonneg he0.le] at h4
      linarith
    change targetMap e (pt z) = pole at h
    rw [targetMap_coe35 h1] at h
    exact OnePoint.coe_ne_infty _ h
  · intro z hz
    exact ((hasDerivAt_out (hP hz)).differentiableAt.congr_of_eventuallyEq
      (local_eventually (hP hz))).differentiableWithinAt
  · exact ⟨(lift_targetMap35 he0).1.mono hP, fun z hz => (lift_targetMap35 he0).2 z (hP hz)⟩
  · intro s hs t ht hst
    rw [wall35 (hflat s hs), wall35 (hflat t ht)]
    exact wall_mono35 he0 (hflat s hs) hst
  · intro t ht
    rw [wall35 (hflat t ht)]
    exact targetMap_real35 (hflat t ht)

/-- The two launches match. -/
theorem launch_match35 (hw : w.ordered) (hK : 0 < K) (hs : (w.circular K v).strength K = 0) (hv : v ∈ H)
    (hR : 0 < R) (he : 3*R < e) (hem : e ∉ w.marks) (hg : Geo (opn35 K w v e R x)) :
    (lch35 w e).matchesOn (N6_3Nest.semiNest R) K (N37_3.idLaunch (opn35 K w v e R x).word) := by
  have he0 : 0 < e := by linarith
  intro t ht
  have ht1 : -(3*R) < t := ht.1
  have hte : -e < t := by linarith
  have hid : (N37_3.idLaunch (opn35 K w v e R x).word).wall t = t := Complex.ofReal_re _
  rw [wall35 hte, hid]
  have hm := marks_iff35 (R := R) (x := x) hv he0 hem hg hte
  refine ⟨hm, ⟨0, ?_, tendsto_const_nhds⟩, fun h => ?_⟩
  · have l4 := tendsto_argument (e := e) (y := t) (by linarith)
    rw [if_neg (by linarith)] at l4
    have l5 := l4.const_mul (-2)
    rw [mul_zero] at l5
    refine Tendsto.mono_left (l5.congr fun z => ?_) (nhdsWithin_mono _ fun z hz => (mem_hCap.1 hz).1)
    show _ = targetArgument e z
    unfold targetArgument
    rw [if_neg (not_lt.2 he0.le), sub_zero]
  · exact (heights35 hw hK hs hv he0 hg hte (fun h' => h (hm.2 h')) h).symm

/-- **One function reads the word and the opening in the window.** -/
theorem common_read35 (hw : w.legal) (hK : 0 < K) (hs : (w.circular K v).strength K = 0) (hv : v ∈ H)
    (hR : 0 < R) (he : 3*R < e) (hem : e ∉ w.marks) (ho : (opn35 K w v e R x).valid) :
    ∃ G : Fld (hCap (2*R)) → Curve,
      (∀ᵐ y ∂(opn35 K w v e R x).reference K, G y.2 = y.1) ∧
      ∀ᵐ y ∂paired K w, G ((lch35 w e).localField (N6_3Nest.semiNest R) K y.2) =
        (lch35 w e).segment (N6_3Nest.semiNest R) y.1 := by
  set o := opn35 K w v e R x with hoe
  have hg := geo_of_valid ho
  have hN := N6_3Nest.semiNest_valid hR
  have hr : o.word.ready := N5_2.ready_of_legal (N24_1.opening_word_legal ho)
  obtain ⟨-, G, hGm, h1, h2⟩ := (n4_1 K hK).1 (N6_3Nest.semiNest R) (lch35 w e) (N37_3.idLaunch o.word) hN
    (launch_valid35 (N5_2.ready_of_legal hw) hR he) (N37_3.idLaunch_valid hN hr)
    (launch_match35 hw.1 hK hs hv hR he hem hg)
  refine ⟨G, ?_, h1.1⟩
  have h3 : ∀ᵐ y ∂paired K o.word, G (restrictField (hCap (2*R)) y.2) =
      y.1.through (N6_3Nest.semiNest R).inner.edge.trace := by
    filter_upwards [h2.1, N37_3.ae_paired_geom hK hr.1] with y hy hy'
    rw [N37_3.localField_id hN, N37_3.segment_id hN _ hy'.1 hy'.2] at hy
    exact hy
  have hMC := N37_3.MC K o.word (N6_3Nest.semiNest R) hN
  have hrm : Measurable (restrictField (hCap (2*R)) : HField → Fld (hCap (2*R))) :=
    N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)
  have e1 : o.reference K = (paired K o.word).map fun y : Curve × HField =>
      (y.1.through (N6_3Nest.semiNest R).inner.edge.trace, restrictField (hCap (2*R)) y.2) := by
    unfold Opening.reference
    refine Measure.map_congr ?_
    filter_upwards [N37_3.ae_paired_geom hK hr.1] with y hy
    rw [show y.1.through (N6_3Nest.semiNest R).inner.edge.trace = _ from
      N27_4Fin.through_outer hy.1 hy.2 hR]
    rfl
  rw [e1]
  exact (ae_map_iff (p := fun y : Curve × Fld (hCap (2*R)) => G y.2 = y.1)
    (hMC.prodMk (hrm.comp measurable_snd).aemeasurable)
    (measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst)).2 h3

end IGBlueprint.Lib.N35_3
