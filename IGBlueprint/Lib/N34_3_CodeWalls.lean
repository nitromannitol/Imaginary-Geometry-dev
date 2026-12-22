import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N34_3_Parameters
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_7FiniteCuts
import IGBlueprint.Lib.N28_4PathLimit
import IGBlueprint.Lib.N26_1GeometricRead

/-! Node 34.3, wide code: the two walls are a measurable function of the sample. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- The index read from the eventual value of the lift of the pieces of a ray. -/
def readIndex (a : Ray) : ℤ :=
  -⌊(liminf (fun n => (a n).U 0) atTop - fracTurn (liminf (fun n => (a n).U 0) atTop)) / fullTurn⌋

theorem measurable_readIndex : Measurable readIndex := by
  have hΛ : Measurable fun a : Ray => liminf (fun n => (a n).U 0) atTop :=
    Measurable.liminf fun n =>
      ((measurable_pi_apply (0 : ℝ)).comp N20_0.measurable_planeU).comp (measurable_pi_apply n)
  have hfrac : Measurable fracTurn := by
    have h : Measurable fun w : ℝ => cis w := by
      unfold cis
      fun_prop
    exact Complex.measurable_arg.comp h
  exact (Int.measurable_floor.comp ((hΛ.sub (hfrac.comp hΛ)).div_const _)).neg

private lemma exists_turn (x : ℝ) : ∃ n : ℤ, x = fracTurn x + n * fullTurn := by
  have h : Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp ((fracTurn x : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (cis x)
    have h2 : ‖cis x‖ = 1 := by
      unfold cis
      exact Complex.norm_exp_ofReal_mul_I x
    rw [h2, Complex.ofReal_one, one_mul] at h1
    unfold fracTurn
    rw [h1]
    rfl
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [fullTurn, mul_comm, mul_assoc, mul_left_comm] using this

/-- On a sampled ray the read index is the ground index. -/
theorem readIndex_eq {e : PlaneRay} (hg : e.generated) (he : N29_1.TipProps e) (i : ℤ) :
    readIndex (e.addIndex i).sequence = Ray.groundIndex (e.addIndex i).sequence := by
  set b := e.addIndex i with hb
  have hT := N28_4.tendsto_exitTime hg he.cont he.zero
  have hlim : liminf (fun n => (b.sequence n).U 0) atTop = b.U 0 := by
    refine Tendsto.liminf_eq (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [hT.eventually_ge_atTop 0] with n hn
    change b.U (min (e.exitTime (exhauster ⊤ n)) 0) = b.U 0
    rw [min_eq_right hn]
  have hidx : b.U 0 = fracTurn (b.U 0) + b.index 0 * fullTurn :=
    Classical.epsilon_spec (p := fun k : ℤ => b.U 0 = fracTurn (b.U 0) + k * fullTurn) (exists_turn _)
  have hgi : Ray.groundIndex b.sequence = -(b.index 0) := by
    change -((Ray.atClock ⊤ b.sequence 0).index 0) = _
    rw [hb, N29_7.Cuts.atClock_sequence he, N29_7.Cuts.index_absolute _ le_rfl]
  have hfull : (fullTurn : ℝ) ≠ 0 := by
    unfold fullTurn
    positivity
  have hq : (b.U 0 - fracTurn (b.U 0)) / fullTurn = (b.index 0 : ℝ) := by
    rw [div_eq_iff hfull]
    linear_combination hidx
  unfold readIndex
  rw [hlim, hq, Int.floor_intCast, hgi]

/-- The two walls are a measurable function of the sample, for every flowing `k`. -/
theorem walls_ae_flowing (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    AEMeasurable (wallData L R) P := by
  have hflow : flowing k := ⟨hk, hu⟩
  have hper : (Seed.flow k 0 0).r = period k := by
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
    have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    change (2 - k + fullTurn * 0 / lam k + 2) * (π / Real.sqrt k) =
      2 * π * (2 / Real.sqrt k - Real.sqrt k / 2)
    rw [mul_zero, zero_div, add_zero]
    field_simp
    rw [hsq]
    ring
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hq : (Seed.flow k 0 0).q < 4 := hu
  have hS : RaySample (.plane (Seed.flow k 0 0).r) (Seed.flow k 0 0) P z (π/2) h L := by
    rw [hper]
    exact hl.2.2
  have hQ : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, e.generated ∧ N29_1.LogProps e :=
    ((N21_3.rayLaw_planeLaw _ hgood).2.1.mono fun _ h => h.1).and (N29_1.ae_logProps hgood hq)
  have hL : AEMeasurable L P := hl.2.2.2.1
  have hR : AEMeasurable R P := hr.2.2.2.1
  let D : Ray × Ray → Walls := fun d =>
    (Ray.addIndex d.1 (readIndex d.1), Ray.addIndex d.2 (readIndex d.1))
  have hadd : Measurable fun q : Ray × ℤ => Ray.addIndex q.1 q.2 := by
    refine measurable_pi_iff.2 fun n => ?_
    have hf : Measurable fun q : Ray × ℤ => (q.1 n, q.2) :=
      ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
    exact N26_1.measurable_addIndex.comp hf
  have hD : Measurable D :=
    (hadd.comp (measurable_fst.prodMk (measurable_readIndex.comp measurable_fst))).prodMk
      (hadd.comp (measurable_snd.prodMk (measurable_readIndex.comp measurable_fst)))
  refine (hD.comp_aemeasurable (hL.prodMk hR)).congr ?_
  filter_upwards [ae_sample hgood hS hQ] with x ⟨e, ⟨hg, he⟩, i, hi⟩
  have hread : readIndex (L x) = Ray.groundIndex (L x) := by
    rw [hi]
    exact readIndex_eq hg he.toTipProps i
  change (Ray.addIndex (L x) (readIndex (L x)), Ray.addIndex (R x) (readIndex (L x))) = _
  rw [hread]
  rfl

/-- The two walls are a measurable function of the sample. -/
theorem walls_ae (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    AEMeasurable (wallData L R) P :=
  walls_ae_flowing k P z h L R hk (by linarith) hp hl hr

end IGBlueprint.Lib.N34_3
