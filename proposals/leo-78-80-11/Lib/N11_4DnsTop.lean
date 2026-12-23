import IGBlueprint.Lib.N11_4JnTop
import IGBlueprint.Lib.N11_4DnsKoe
import IGBlueprint.Lib.N11_4DnsRat
import IGBlueprint.Lib.N11_4DnsTrc
import IGBlueprint.Lib.N11_4DnsKer
import IGBlueprint.Lib.N9_4FinQ

/-! # 11.4: `density_record`

On `C.mTest L D out false`, almost surely under the reference, the density is within a constant factor of a
positive finite measurable function of the recorded middle piece. The constant depends only on the profile and
`k`; of the labels only `(A e).valid p e L` is used.

Two curves with one record have the same trace at all levels between `L - D` and `D - L` (`trace_eq_of_middle`), so
in the disc of radius `|x|/2` about every mark `x`, since `p.clearEnds (D - 40 * L)`. Hence their side derivatives at
`x` agree up to the factor 2304 (`sideD_near`) and their densities up to a constant (`density_near`). The function is
the conditional mean of the density given the record (`near_record`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Dns
open IGBlueprint IGBlueprint.Lib IGBlueprint.R11w.Jn

theorem disc_levels {L D q : ℝ} (hL : 1 ≤ L) (hq : 0 < q) (hl : |Real.log q| < D - 40 * L) :
    Real.exp (L - D) ≤ q / 2 ∧ 3 * q / 2 ≤ Real.exp (D - L) := by
  obtain ⟨a, b⟩ := abs_lt.1 hl
  have h40 : 40 ≤ Real.exp (39 * L) := by linarith [Real.add_one_le_exp (39 * L)]
  have a' : Real.exp (-(D - 40 * L)) < q := (Real.lt_log_iff_exp_lt hq).1 a
  have b' : q < Real.exp (D - 40 * L) := (Real.log_lt_iff_lt_exp hq).1 b
  have e1 : Real.exp (-(D - 40 * L)) = Real.exp (39 * L) * Real.exp (L - D) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (D - L) = Real.exp (39 * L) * Real.exp (D - 40 * L) := by
    rw [← Real.exp_add]; ring_nf
  have p1 := Real.exp_pos (L - D)
  have p2 := Real.exp_pos (D - 40 * L)
  rw [e1] at a'
  rw [e2]
  constructor <;> nlinarith

theorem sideD_of_middle {p : Profile} (hp : p.valid) {A : Scheme} {L D : ℝ} (hL : 1 ≤ L)
    (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) (he : p.clearEnds (D - 40 * L)) (out : Bool)
    {x y : Curve} (hx : x ∈ C.mTest L D out false) (hy : y ∈ C.mTest L D out false)
    (e : C.middle L D out x = C.middle L D out y) (s : Side) (i : (p.wall s).Idx) :
    sideD y (mark p s i) ≤ 2304 * sideD x (mark p s i) := by
  have q0 : 0 < (p.wall s).pos i := (hp.1 s).2 i
  have ab : |mark p s i| = (p.wall s).pos i := by
    unfold mark
    cases s <;> simp [Side.sign, abs_of_pos q0]
  have ray : mark p s i ∈ s.ray := by
    unfold mark
    cases s <;> simp [Side.sign, Side.ray, q0]
  obtain ⟨l1, l2⟩ := disc_levels hL q0 (he.2 s i)
  refine sideD_near hx.1 hy.1 ray fun z hz hzy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, ab] at hz
  have nm : ‖((mark p s i : ℝ) : ℂ)‖ = (p.wall s).pos i := by rw [Complex.norm_real, Real.norm_eq_abs, ab]
  have t1 := norm_sub_norm_le ((mark p s i : ℝ) : ℂ) z
  have t2 := norm_sub_norm_le z ((mark p s i : ℝ) : ℂ)
  rw [norm_sub_rev, nm] at t1
  rw [nm] at t2
  exact trace_eq_of_middle (by linarith) hA C hD out hx hy e (by linarith) (by linarith) hzy

/-- **`density_record` of 11.4.** -/
theorem densityRecord : DensityRecord := by
  intro k hk p hp h1
  obtain ⟨M, M0, near⟩ := density_near hp h1 k (K := 2304) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL A hA
  refine ⟨M, 40 * L + 1, M0, by linarith, fun C _ D hD he out => ?_⟩
  have hD' : 40 * L < D := by linarith
  have hv := hA.1
  set B := C.mTest L D out false with hB
  have Bm : MeasurableSet B := Lib.N11_4.measurableSet_mTest hv C out false
  have prob : IsProbabilityMeasure (p.reference k) := N7_2Pocket.isProbabilityMeasure_reference hk hp
  have Rm : Measurable (read C L D out) := read_meas hv C out
  have Tm : AEMeasurable (fun x => ENNReal.ofReal (p.density k x)) (p.reference k) :=
    (N9_4Fin.aem_dens hk hp).ennreal_ofReal
  obtain ⟨N, sN, Nm, N0⟩ := exists_measurable_superset_of_null (ae_iff.1 Tm.ae_eq_mk)
  have eqT : ∀ x ∉ N, ENNReal.ofReal (p.density k x) = Tm.mk _ x := fun x hx => by
    by_contra h
    exact hx (sN h)
  obtain ⟨g, gm, g0, hg⟩ := near_record (p.reference k) Rm (Bm.diff Nm) Tm.measurable_mk
    (M := ENNReal.ofReal M) ENNReal.ofReal_ne_top
    (fun x hx => by
      rw [← eqT x hx.2]
      exact ⟨(ENNReal.ofReal_pos.2 (N13_1Fin.density_pos hp k hx.1.1)).ne', ENNReal.ofReal_ne_top⟩)
    (fun x hx y hy e => by
      rw [← eqT x hx.2, ← eqT y hy.2, ← ENNReal.ofReal_mul M0.le]
      have e' : C.middle L D out x = C.middle L D out y := by rw [read_eq C out hx.1, read_eq C out hy.1, e]
      exact ENNReal.ofReal_le_ofReal (near y x hy.1.1 hx.1.1
        (fun s i => sideD_of_middle hp hL hv C hD' he out hy.1 hx.1 e'.symm s i)
        fun s i => sideD_of_middle hp hL hv C hD' he out hx.1 hy.1 e' s i))
    (measurableSet_eq_fun (Rm.comp measurable_snd) measurable_fst)
  refine ⟨g, gm, g0, ?_⟩
  filter_upwards [hg, measure_eq_zero_iff_ae_notMem.1 N0] with x hx xN xB
  have h := hx ⟨xB, xN⟩
  rwa [← eqT x xN, ← read_eq C out xB] at h

end IGBlueprint.R11w.Dns

#print axioms IGBlueprint.R11w.Dns.densityRecord
