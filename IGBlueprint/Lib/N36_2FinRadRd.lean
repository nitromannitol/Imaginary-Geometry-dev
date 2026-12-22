import IGBlueprint.Lib.N36_2FinRadLaw
import IGBlueprint.Lib.N29_2ChartPullback

/-!
# Node 36.2, `RadStep`: the path of the chain is read from the field

`Rd θ α x`: the path `x.1` is the turned path which `jointDisk` reads from the turned field `x.2`. `ae_rd`: this holds almost surely under
the disk kernel at the word of the chain. `meas_rd`: it is a measurable condition on the angles and the pair together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Rad

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

variable {α K θ : ℝ}

/-- The constant of the target as a function of the angle. -/
def tc (K α : ℝ) : ℝ := lam K - 2 * lam K * (α / π) - chi K * (π / 2) - (cw α K).harmonic K 0 0

theorem tc_eq {y : ℂ} (hy : y ∈ H) : Word.bare.diskConstant K y = tc K y.arg := by
  have hm : Word.bare.mean K y = lam K - 2 * lam K * (y.arg / π) := by
    rw [N36_2Fin.bare_mean K hy]; unfold N9_5Fin.two; ring
  unfold Word.diskConstant tc; rw [circ_eq, hm]

/-- The path of the target. -/
def Tp (K : ℝ) (p : (ℝ × ℝ) × DiskField) : Radial := jointDisk K 0 ((tc K p.1.2, cw p.1.2 K), rot p.1.1 (-(chi K * p.1.1)) p.2)

theorem rot_rot (c d : ℝ) (h : DiskField) : rot c (-d) (rot (-c) d h) = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [rot_apply, rot_apply]
  have h1 : rt (-c) (rt c φ) = φ := by
    refine DFunLike.ext _ _ fun z => ?_
    by_cases hz : z ∈ D
    · have e : ∀ (c : ℝ) (φ : DiskTest) (w : ℂ), w ∈ D → rt c φ (cis c * w) = φ w := fun c φ w hw => by
        have h2 := N9_5Fin.confPush_val (bij_turn c) φ (z := w) (points_dWin ▸ hw)
        have h3 : deriv (fun w : ℂ => cis c * w) w = cis c := by simpa using ((hasDerivAt_id w).const_mul (cis c)).deriv
        rw [h3, norm_cis, one_pow, mul_one] at h2
        exact h2
      have h4 := e (-c) (rt c φ) (cis c * z) (turn_mem c hz)
      rw [← mul_assoc, cis_neg_mul, one_mul, e c φ z hz] at h4
      exact h4
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (points_dWin ▸ TestFunction.tsupport_subset _ h'),
        image_eq_zero_of_notMem_tsupport fun h' => hz (points_dWin ▸ TestFunction.tsupport_subset _ h')]
  have h2 : ∫ z, rt c φ z = ∫ z, φ z := by
    have := against_rt c (fun _ => 1) φ
    simp only [against, one_mul] at this
    exact this
  rw [h1, h2]; ring

/-- The dense times. -/
def ds : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

/-- The path `x.1` is the turned path of the target. -/
def Rd (K : ℝ) (p : (ℝ × ℝ) × DiskPair) : Prop := Tp K (p.1, p.2.2) ∈ Cset ∧ p.2.1 ∈ Cset ∧
  ∀ n, p.2.1.W (ds n) = (Tp K (p.1, p.2.2)).W (ds n) + p.1.1 ∧ p.2.1.V 0 (ds n) = (Tp K (p.1, p.2.2)).V 1 (ds n) + (p.1.1 - 2 * π)

theorem Rd.all {p : (ℝ × ℝ) × DiskPair} (h : Rd K p) (t : ℝ≥0) :
    p.2.1.W t = (Tp K (p.1, p.2.2)).W t + p.1.1 ∧ p.2.1.V 0 t = (Tp K (p.1, p.2.2)).V 1 t + (p.1.1 - 2 * π) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  exact ⟨congrFun (Continuous.ext_on hd h2.1 (h1.1.add continuous_const) (by rintro _ ⟨n, rfl⟩; exact (h3 n).1)) t,
    congrFun (Continuous.ext_on hd (h2.2 0) ((h1.2 1).add continuous_const) (by rintro _ ⟨n, rfl⟩; exact (h3 n).2)) t⟩

theorem meas_cw (K : ℝ) : Measurable fun α : ℝ => cw α K := by
  have hl : Measurable fun α : ℝ => ([(2 * α, 0, 0), (2 * π, K - 6, 0), (2 * α + 2 * π, 0, 0)] : List (ℝ × ℝ × ℤ)) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun i => ?_)
    rcases i with _ | _ | _ | i
    · exact RMk.measurable_some' ((by fun_prop : Measurable fun α : ℝ => 2 * α).prodMk measurable_const)
    · exact measurable_const
    · exact RMk.measurable_some' ((by fun_prop : Measurable fun α : ℝ => 2 * α + 2 * π).prodMk measurable_const)
    · exact measurable_const
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap _ _) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 ((by fun_prop : Measurable fun α : ℝ => 2 * α).prodMk hl)

theorem meas_tc (K : ℝ) : Measurable (tc K) := by
  unfold tc
  simp only [harm_cw, zero_mul, sub_zero]
  fun_prop

/-- The turned field as one function of its arguments. -/
def rr (K : ℝ) (p : DiskField × ℝ) : DiskField := rot p.2 (-(chi K * p.2)) p.1

theorem meas_rot2 (K : ℝ) : Measurable (rr K) := by
  exact N29_2.measurable_pullAdd_chartFamily (Ω := ℝ) (U := dWin) (V := dWin) (fun c w => cis c * w) (fun c _ => -(chi K * c))
    (fun c => (bij_turn c).1) (fun c => (bij_turn c).2.injOn) (fun c => (bij_turn c).2.mapsTo)
    (fun w _ => by unfold cis; fun_prop) (fun c => continuousOn_const) (fun w _ => by fun_prop)

theorem meas_Tp (hK : 0 < K) : Measurable (Tp K) := by
  have h0 : Measurable (jointDisk K 0) := (jointDisk_spec (K := K) (b := 0) hK).1
  have h1 : Measurable fun p : (ℝ × ℝ) × DiskField => p.1.2 := measurable_fst.snd
  have h2 : Measurable fun p : (ℝ × ℝ) × DiskField => (p.2, p.1.1) := measurable_snd.prodMk measurable_fst.fst
  have h3 : Measurable fun p : (ℝ × ℝ) × DiskField => rot p.1.1 (-(chi K * p.1.1)) p.2 :=
    show Measurable (rr K ∘ fun p : (ℝ × ℝ) × DiskField => (p.2, p.1.1)) from Measurable.comp (meas_rot2 K) h2
  have h4 : Measurable fun p : (ℝ × ℝ) × DiskField => tc K p.1.2 := Measurable.comp (meas_tc K) h1
  have h5 : Measurable fun p : (ℝ × ℝ) × DiskField => cw p.1.2 K := Measurable.comp (meas_cw K) h1
  exact Measurable.comp h0 ((h4.prodMk h5).prodMk h3)

theorem meas_rd (hK : 0 < K) : MeasurableSet {p | Rd K p} := by
  have h1 : Measurable fun p : (ℝ × ℝ) × DiskPair => Tp K (p.1, p.2.2) := (meas_Tp hK).comp (measurable_fst.prodMk measurable_snd.snd)
  have h2 : Measurable fun p : (ℝ × ℝ) × DiskPair => p.2.1 := measurable_snd.fst
  have h3 : Measurable fun p : (ℝ × ℝ) × DiskPair => p.1.1 := measurable_fst.fst
  refine (h1 measurableSet_Cset).inter ((h2 measurableSet_Cset).inter ?_)
  have : {p : (ℝ × ℝ) × DiskPair | ∀ n, p.2.1.W (ds n) = (Tp K (p.1, p.2.2)).W (ds n) + p.1.1 ∧
      p.2.1.V 0 (ds n) = (Tp K (p.1, p.2.2)).V 1 (ds n) + (p.1.1 - 2 * π)} = ⋂ n, {p | p.2.1.W (ds n) =
      (Tp K (p.1, p.2.2)).W (ds n) + p.1.1 ∧ p.2.1.V 0 (ds n) = (Tp K (p.1, p.2.2)).V 1 (ds n) + (p.1.1 - 2 * π)} := by
    ext p; simp only [mem_iInter]; rfl
  show MeasurableSet {p : (ℝ × ℝ) × DiskPair | ∀ n, _ ∧ _}
  rw [this]
  exact MeasurableSet.iInter fun n =>
    (measurableSet_eq_fun ((N35_2Fin.measurable_W _).comp h2) (((N35_2Fin.measurable_W _).comp h1).add h3)).inter
      (measurableSet_eq_fun ((N35_2Fin.measurable_V 0 _).comp h2) (((N35_2Fin.measurable_V 1 _).comp h1).add (h3.sub_const _)))

/-- **The path is read from the field.** -/
theorem ae_rd (hK : 4 < K) (h : α ∈ Ioo 0 π) : ∀ᵐ x ∂diskK K 0 (cc K) (rcw θ α K), Rd K ((θ, α), x) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hy, ha⟩ := cis_half h
  have hm : MeasurableSet {x : DiskPair | Rd K ((θ, α), x)} := measurable_prodMk_left (meas_rd hK0)
  have hΦ : Measurable fun x : DiskPair => (mk' θ x.1, rot (-θ) (chi K * θ) x.2) :=
    ((measurable_mk' θ).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  rw [kernel_image (C := tc K α) (d := chi K * θ) hK0 (legal_cw hK h).1 (live_cw hK) (ordered_rcw h) (live_rcw hK) (turns_mk hK0 hK h)
    fun w _ => by have := harm_eq (θ := θ) hK hy w; rwa [tc_eq hy, ha] at this]
  refine (ae_map_iff hΦ.aemeasurable hm).2 ?_
  have h1 := ((jointDisk_spec (K := K) (b := 0) hK0).2 (tc K α) (cw α K) (legal_cw hK h)).2
  have h2 : ∀ᵐ x ∂diskK K 0 (tc K α) (cw α K), x.1 ∈ Cset := by
    have h3 := ((RepDisk.diskKernels_diskK (b := 0) (C := tc K α) hK0).2 _ (legal_cw hK h).1).1.1
    have h4 := RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 (legal_cw hK h).1
    rw [← h3] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  filter_upwards [h1, h2] with x hx hc
  have e : Tp K ((θ, α), rot (-θ) (chi K * θ) x.2) = x.1 := by
    show jointDisk K 0 (_, rot θ (-(chi K * θ)) (rot (-θ) (chi K * θ) x.2)) = _
    rw [rot_rot]; exact hx
  show Tp K ((θ, α), rot (-θ) (chi K * θ) x.2) ∈ Cset ∧ mk' θ x.1 ∈ Cset ∧ ∀ n, (mk' θ x.1).W (ds n) =
    (Tp K ((θ, α), rot (-θ) (chi K * θ) x.2)).W (ds n) + θ ∧
      (mk' θ x.1).V 0 (ds n) = (Tp K ((θ, α), rot (-θ) (chi K * θ) x.2)).V 1 (ds n) + (θ - 2 * π)
  rw [e, mk'_eq hc]
  exact ⟨hc, cont_mk hc, fun n => ⟨rfl, rfl⟩⟩

end IGBlueprint.Lib.N36_2Fin.Rad
