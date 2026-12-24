import IGBlueprint.Lib.N53_3FinMeC
import IGBlueprint.Lib.N53_3FinLaw
import IGBlueprint.Lib.N46_2FinRcB
import IGBlueprint.Lib.N46_2FinSiE
import IGBlueprint.Lib.N46_3FinCht
import IGBlueprint.Lib.N53_1FinArm
import IGBlueprint.Lib.N53_1FinCRaw
import IGBlueprint.Lib.N53_2FinImp
import IGBlueprint.Lib.N21_1ParamWord

/-!
# Node 53.3, `MeasStep`: the pieces of the record

`read_tg`: the domain at zero, `read_path`: the path in spherical area and its length, `read_lab`: the logarithm of the label, `read_map`: the chart on
the closed disk, `read_imp`: the impressions on the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N29_5Fin (pk)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {o : WPField p.r → OuterView}

theorem read_ext (E : Env K G p z) (i : ℕ) : Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i)
    ((lowVisits K G p z).exteriorRecord i) := by
  obtain ⟨S, h1, h2⟩ := N46_2Fin.sightStep K p (wpField p.r) (lowVisits K G p z) E.sector E.adm E.tst
  exact N46_2Fin.recordStep K p (wpField p.r) (lowVisits K G p z) E.sector E.adm E.tst S h1 h2 i

theorem read_tg (E : Env K G p z) (i : ℕ) : Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i)
    fun h => (lowVisits K G p z).target h i := Recovers.mp (read_ext E i) (measurable_fst.comp measurable_snd)

theorem read_self (E : Env K G p z) (i : ℕ) : Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i)
    (record' (lowVisits K G p z) i) := ⟨(read_ext E i).1, id, measurable_id, ae_of_all _ fun _ => rfl⟩

theorem read_path (E : Env K G p z) (i : ℕ) :
    Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) (fun h => ((lowVisits K G p z).past h i).sTime 1) ∧
    Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) (fun h => ((lowVisits K G p z).past h i).sPath) :=
  ⟨Recovers.mp (read_self E i) measurable_fst, Recovers.mp (read_self E i) (measurable_fst.comp measurable_snd)⟩

/-- The first sample of an arm is its starting point. -/
theorem sample_zero {a : OffRay} {u : ℂ} (h : N53_1Fin.Arm a u) : a.sample 0 = some (Curve.ofFun fun _ => pt u) := by
  have e : a.liftedPart 0 = Curve.ofFun fun _ => pt u := by
    unfold OffRay.liftedPart; congr 1; funext v; rw [zero_mul, h.base 0 le_rfl]
  have hs : a.size 0 = 0 := by
    unfold OffRay.size
    rw [e]
    have hc : ContinuousOn (fun _ : ℝ => pt u) (Icc 0 1) := continuousOn_const
    refine N1_1.clock_const (fun v => ?_) 1
    have key : ∀ v : unitInterval, (Curve.ofFun fun _ : ℝ => pt u).rep v = pt u := fun v => by
      have h1 : (Curve.ofFun fun _ : ℝ => pt u).run v ∈ (Curve.ofFun fun _ : ℝ => pt u).trace := ⟨v, v.2, rfl⟩
      have h2 : (Curve.ofFun fun _ : ℝ => pt u).trace ⊆ {pt u} := by
        rw [N53_1Fin.ofFun_trace hc]; rintro _ ⟨_, -, rfl⟩; rfl
      have h3 := h2 h1
      unfold Curve.run at h3
      rwa [dite_eq_left v.2] at h3
    rw [key, key]
  have h0 : sInf {t : ℝ | 0 ≤ t ∧ a.size t = ((0 : ℚ) : ℝ)} = 0 :=
    le_antisymm (csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨le_rfl, by rw [hs]; norm_num⟩) (le_csInf ⟨0, le_rfl, by rw [hs]; norm_num⟩ fun _ ht => ht.1)
  unfold OffRay.sample
  rw [ite_eq_left ⟨0, le_rfl, by rw [hs]; norm_num⟩, h0, e]

/-- **The logarithm of the label in the section of the record.** -/
theorem read_lab (E : Env K G p z) (i : ℕ) : Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i)
    fun h => (cutAt K G p z i h).u := by
  have h1 : Measurable fun x : ℝ × (ℝ → Sph) × (ℕ → Option RegularPair) × Patch =>
      value (((x.2.2.1 i).getD default).1.1 0 |>.getD default).start :=
    N46_2Fin.measurable_start.comp ((N21_1Pair.measurable_option_getD _).comp ((measurable_pi_apply (0 : ℚ)).comp (measurable_fst.comp (measurable_fst.comp
      ((N21_1Pair.measurable_option_getD _).comp ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))))))
  refine Recovers.cg (Recovers.mp (read_self E i) h1) ?_
  filter_upwards [seen_ae E i, ae_restrict_of_ae (N53_1Fin.arms_ae E.sector (z i))] with h h2 h3
  have h4 := (h3 ((lowVisits K G p z).pin h i) ((lowVisits K G p z).chosen h i + (lowVisits K G p z).pin h i)).1
  have h5 : (record' (lowVisits K G p z) i h).2.2.1 i = some ((lowVisits K G p z).success h i ((lowVisits K G p z).pin h i)) := by
    show (if (lowVisits K G p z).prior h i i then _ else _) = _
    exact ite_eq_left ⟨h2, le_rfl⟩
  have h6 : ((((record' (lowVisits K G p z) i h).2.2.1 i).getD default).1.1 0) = some (Curve.ofFun fun _ => pt (cutAt K G p z i h).u) := by
    rw [h5]; exact sample_zero h4
  show value (((((record' (lowVisits K G p z) i h).2.2.1 i).getD default).1.1 0).getD default).start = _
  rw [h6]
  show value (Curve.ofFun fun _ => pt (cutAt K G p z i h).u).start = _
  rw [N4_3Rep.start_ofFun continuousOn_const]; rfl

end IGBlueprint.Lib.N53_3Fin.Me
