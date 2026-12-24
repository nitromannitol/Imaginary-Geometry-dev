import IGBlueprint.Lib.N42_4FinLin
import IGBlueprint.Lib.N42_4FinMsr
import IGBlueprint.Lib.N40_4FinEqu
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N30_4FinCurDec

/-!
# Node 42.4: the walls, the field of the sector and the conditional law

`ae_sector`, `ae_walls`: an almost sure property of the field of the sector, or of the walls, holds almost everywhere for its law.
`ae_fib`: an almost sure property of the walls and the field holds for almost every value of the walls almost surely under the
conditional law. `exists_vals`: the values of the two wall lines at the rational times are a Borel function of the walls.
`fib_walls`: under the conditional law, the walls are the given ones.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.PlaneDictionary (dense)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt n40_2_rep)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls LineP stdAe_wp fieldStep exists_walls_smp shiftStep turned)
open IGBlueprint.Lib.N40_3Fin (of_plaw tipProps_of_proper ae_ln)
open IGBlueprint.Lib.N22_1Fin (StdAe Good measurableSet_good)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N29_8Fin (nu gr)
open IGBlueprint.Lib.N28_4Fin (plaw)
open IGBlueprint.Lib.N29_7Fin (Fine sheet_line sheet_zero)

variable {p : Seed} {K : ℝ} {u : StrictPlan} {J : Walls → Measure PlaneField}

instance : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤

theorem r_pos (hp : p.sector K) : 0 < p.r := N21_2.seed_r_pos hp.2.2.1

theorem prob_wp (hp : p.sector K) : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (r_pos hp)).1

theorem exists_given (hp : p.sector K) : ∃ J : Walls → Measure PlaneField, Given (wpField p.r) (walls p) (sectorField p) J := by
  obtain ⟨J, hJ, -⟩ := fieldStep K p hp
  exact ⟨J, hJ⟩

theorem aem_walls (hp : p.sector K) : AEMeasurable (walls p) (wpField p.r) := (exists_given hp).choose_spec.1

theorem aem_sector (hp : p.sector K) : AEMeasurable (sectorField p) (wpField p.r) := (exists_given hp).choose_spec.2.1

theorem reduce_sector (hp : p.sector K) (x : WPField p.r) : reduceField p.r (sectorField p x) = x := by
  obtain ⟨m, hm⟩ := N40_4Fin.sector_shift p x
  rw [hm]
  have h : reduceField p.r x.rep = reduceField p.r (shift x.rep (m * p.r)) := Quot.sound ⟨m, rfl⟩
  exact h.symm.trans (N21_2.reduce_rep (r_pos hp) x)

/-- **An almost sure property of the field of the sector.** -/
theorem ae_sector (hp : p.sector K) {q : PlaneField → Prop} (h : ∀ᵐ x ∂wpField p.r, q (sectorField p x)) :
    ∀ᵐ y ∂(wpField p.r).map (sectorField p), q y := by
  have := prob_wp hp
  exact N30_4Fin.ae_map_std (stdAe_wp (r_pos hp)) (aem_sector hp) (N24_2Fin.stdAe_std _) h

/-- A function of the field of the sector which is measurable on the sample space is measurable. -/
theorem aem_of_sector (hp : p.sector K) {T : Type} [MeasurableSpace T] {z : PlaneField → T}
    (h : AEMeasurable (fun x => z (sectorField p x)) (wpField p.r)) : AEMeasurable z ((wpField p.r).map (sectorField p)) := by
  refine ⟨h.mk _ ∘ reduceField p.r, h.measurable_mk.comp (N21_2.measurable_reduce p.r), ae_sector hp ?_⟩
  filter_upwards [h.ae_eq_mk] with x hx
  show z (sectorField p x) = h.mk _ (reduceField p.r (sectorField p x))
  rw [reduce_sector hp]; exact hx

theorem ae_good (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, (∀ n, (walls p x).1 n ∈ Good) ∧ ∀ n, (walls p x).2 n ∈ Good := by
  obtain ⟨γ, e, j, S, hw⟩ := exists_walls_smp hp (3 * π / 2)
  filter_upwards [hw, of_plaw hp.2.2.1 S.nice] with h a1 a2
  have e1 : (walls p h).1 = (e h.rep 0).sequence := a1.2.1
  have e2 : (walls p h).2 = (nu e j h.rep).sequence := a1.2.2
  rw [e1, e2]
  exact ⟨fun n => N29_7Fin.good_seq (a2 0).1 n, fun n => N32_3Fin.good_seq (a2 1).1 _ n⟩

theorem std_walls (hp : p.sector K) : StdAe ((wpField p.r).map (walls p)) :=
  N29_9Fin.stdAe_rays ((ae_map_iff (aem_walls hp) N40_4Fin.meas_good).2 (ae_good hp))

/-- **An almost sure property of the walls.** -/
theorem ae_walls (hp : p.sector K) {q : Walls → Prop} (h : ∀ᵐ x ∂wpField p.r, q (walls p x)) :
    ∀ᵐ d ∂(wpField p.r).map (walls p), q d := by
  have := prob_wp hp
  exact N30_4Fin.ae_map_std (stdAe_wp (r_pos hp)) (aem_walls hp) (std_walls hp) h

theorem std_pair (hp : p.sector K) : StdAe ((wpField p.r).map fun x => (walls p x, sectorField p x)) := by
  have hm := (aem_walls hp).prodMk (aem_sector hp)
  have hG : MeasurableSet {z : Walls × PlaneField | (∀ n, z.1.1 n ∈ Good) ∧ ∀ n, z.1.2 n ∈ Good} := measurable_fst N40_4Fin.meas_good
  have h := (ae_map_iff hm hG).2 (ae_good hp)
  exact ⟨(RayStd × RayStd) × PlaneField, inferInstance, inferInstance, fun x => ((encR x.1.1, encR x.1.2), x.2),
    fun s => ((decR s.1.1, decR s.1.2), s.2), by
      exact ((measurable_encR.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_encR.comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd, by
      exact ((measurable_decR.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_decR.comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd,
    h.mono fun x hx => Prod.ext (Prod.ext (decR_encR hx.1) (decR_encR hx.2)) rfl⟩

/-- **An almost sure property under the conditional law.** -/
theorem ae_fib (hp : p.sector K) (hJ : Given (wpField p.r) (walls p) (sectorField p) J) {q : Walls → PlaneField → Prop}
    (h : ∀ᵐ x ∂wpField p.r, q (walls p x) (sectorField p x)) : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ y ∂J d, q d y := by
  have := prob_wp hp
  have hm := (aem_walls hp).prodMk (aem_sector hp)
  have h1 : ∀ᵐ z ∂(wpField p.r).map (fun x => (walls p x, sectorField p x)), q z.1 z.2 :=
    N30_4Fin.ae_map_std (stdAe_wp (r_pos hp)) hm (std_pair hp) h
  have h2 := N8_1Fin.given_null hJ (measurableSet_toMeasurable ((wpField p.r).map fun x => (walls p x, sectorField p x)) {z | ¬ q z.1 z.2})
    (by rw [measure_toMeasurable]; exact ae_iff.1 h1)
  refine ae_walls hp ?_
  filter_upwards [h2] with x h3
  filter_upwards [h3] with y hy
  by_contra hn
  exact hy (subset_toMeasurable _ _ hn)

/-- **The lines of the walls are read from the walls.** -/
theorem exists_vals (hp : p.sector K) : ∃ ℓ : Walls → Lq, Measurable ℓ ∧ ∀ᵐ d ∂(wpField p.r).map (walls p),
    (∀ s : ℚ, (wallLines p d).1.pos s = (ℓ d).1 s) ∧ ∀ s : ℚ, (wallLines p d).2.pos s = (ℓ d).2 s := by
  have := prob_wp hp
  have hg := hp.2.2.1
  obtain ⟨γ, e, j, S, hw⟩ := exists_walls_smp hp (3 * π / 2)
  choose M hM hMe using fun s : ℚ => N29_2.exists_measurable_tipLog_at (s : ℝ)
  have hrep := N21_2.measurable_rep (r_pos hp)
  have hmap : (wpField p.r).map (fun h => h.rep) = plaw p := by unfold plaw; rw [N28_3.plane_background_law hg]
  let v : Walls → Lq := fun d => (fun s => (wallLines p d).1.pos s, fun s => (wallLines p d).2.pos s)
  have hv : ∀ᵐ x ∂wpField p.r, v (walls p x) = (fun s => M s (e x.rep 0), fun s => M s (nu e j x.rep)) := by
    filter_upwards [hw, of_plaw hg S.nice] with x a1 a2
    have e1 : (walls p x).1 = (e x.rep 0).sequence := a1.2.1
    have e2 : (walls p x).2 = (nu e j x.rep).sequence := a1.2.2
    have f1 : Fine (e x.rep 0) := (a2 0).2
    have f2 : Fine (nu e j x.rep) := (a2 1).2.addIndex _
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
    · show (sheets p (π / 2) (walls p x).1 0).pos s = _
      rw [e1, sheet_zero f1 p]; exact (hMe s _ f1.gen (f1.ne _)).symm
    · show (sheets p (3 * π / 2) (walls p x).2 0).pos s = _
      rw [e2, sheet_zero f2 p]; exact (hMe s _ f2.gen (f2.ne _)).symm
  have hvm : AEMeasurable (fun x => v (walls p x)) (wpField p.r) := by
    have h1 : AEMeasurable (fun x : WPField p.r => e x.rep 0) (wpField p.r) :=
      AEMeasurable.comp_aemeasurable (g := fun g => e g 0) (hmap.symm ▸ S.meas_e 0) hrep.aemeasurable
    have h2 : AEMeasurable (fun x : WPField p.r => nu e j x.rep) (wpField p.r) :=
      AEMeasurable.comp_aemeasurable (g := nu e j) (hmap.symm ▸ S.aem_nu) hrep.aemeasurable
    refine AEMeasurable.congr ?_ (hv.mono fun _ h => h.symm)
    exact (aemeasurable_pi_iff.2 fun s => (hM s).comp_aemeasurable h1).prodMk
      (aemeasurable_pi_iff.2 fun s => (hM s).comp_aemeasurable h2)
  obtain ⟨g, hg', h⟩ := N26_1Fin.inj_factor (stdAe_wp (r_pos hp)) (P := wpField p.r)
    (F := fun x => (encR (walls p x).1, encR (walls p x).2))
    (((measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)).comp_aemeasurable (aem_walls hp))
    hvm (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl) (ae_good hp) (by
      rintro x ⟨a1, a2⟩ y ⟨b1, b2⟩ hxy
      have h1 : walls p x = walls p y := Prod.ext ((decR_encR a1).symm.trans ((congrArg (fun q => decR q.1) hxy).trans (decR_encR b1)))
        ((decR_encR a2).symm.trans ((congrArg (fun q => decR q.2) hxy).trans (decR_encR b2)))
      show v (walls p x) = v (walls p y)
      rw [h1])
  refine ⟨fun d => g (encR d.1, encR d.2), hg'.comp ((measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)),
    ae_walls hp ?_⟩
  filter_upwards [h] with x hx
  exact ⟨fun s => congrFun (congrArg Prod.fst hx) s, fun s => congrFun (congrArg Prod.snd hx) s⟩

end IGBlueprint.Lib.N42_4Fin
