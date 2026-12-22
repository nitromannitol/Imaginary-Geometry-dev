import IGBlueprint.Lib.N26_1FinMain
import IGBlueprint.Lib.N21_2FinCanon

/-!
# Node 26.1: passivity of the exit separators from the comparison with the plane ray

Almost every plane ray has a passive separator (`N21_2Fin.ae_canonical`). If the unlifted stopped
ray of an exit law is absolutely continuous with respect to the unlifted stopped plane ray, the
exit law has a passive separator (`passive_of_ac`). The comparison is contained in the predicate
`N22_1Fin.ExistsExit` of node 22.1 (`passive_of_existsExit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

variable {U V O : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- Passivity only reads the separator and the increments of the driver. -/
theorem passiveTo_shift {e e' : PlaneRay} {T c : ℝ} (hU : ∀ u ≤ T, e'.U u = e.U u + c)
    (hX : ∀ u ≤ T, e'.X u = e.X u) (h : e.passiveTo T) : e'.passiveTo T := by
  have hold : ∀ s t x y, s ≤ t → t ≤ T → (e'.oldPoint s t x y ↔ e.oldPoint s t x y) :=
    fun s t x y hst ht => oldPoint_shift hst fun u hu => hU u (hu.2.trans ht)
  have hcut : ∀ s ≤ T, e'.cut s = e.cut s := fun s hs => by
    unfold PlaneRay.cut; rw [hX s hs]
  refine ⟨fun s t hst ht x y hxy => ?_, fun s t hst ht => ?_⟩
  · rw [hcut s (hst.le.trans ht), hcut t ht]
    exact h.1 s t hst ht x y ((hold s t x y hst.le ht).1 hxy)
  · have hS : {y | ∃ x, e'.oldPoint s t x y} = {y | ∃ x, e.oldPoint s t x y} := by
      ext y; exact exists_congr fun x => hold s t x y hst.le ht
    intro S hne
    have h1 := h.2 s t hst ht (by rwa [← hS])
    rw [hcut s (hst.le.trans ht), hcut t ht, show S = _ from hS]
    exact ⟨h1.1, fun y hy => h1.2 y ((hold s t _ y hst.le ht).1 hy)⟩

/-- the unlifted ray stopped at the exit from `V` -/
def bare (V : Window) (e : PlaneRay) : PlaneRay := e.noLift (e.exitTime V)

theorem bare_exit {e : PlaneRay} (hl : Leaves V e) : (bare V e).exitTime V = e.exitTime V := by
  show (e.absolute (e.exitTime V)).exitTime V = e.exitTime V
  exact exitTime_congr (SamePast.absolute e (e.exitTime V)) hl le_rfl

theorem bare_passive {e : PlaneRay} (hl : Leaves V e) :
    (bare V e).passiveTo ((bare V e).exitTime V) ↔ e.passiveTo (e.exitTime V) := by
  rw [bare_exit hl]
  have hU : ∀ u ≤ e.exitTime V, (bare V e).U u =
      e.U u + (fracTurn (e.U (e.exitTime V)) - e.U (e.exitTime V)) := fun u hu => by
    show fracTurn (e.U (e.exitTime V)) + (e.U (min u (e.exitTime V)) - e.U (e.exitTime V)) = _
    rw [min_eq_left hu]; ring
  have hX : ∀ u ≤ e.exitTime V, (bare V e).X u = e.X u := fun u hu => by
    show e.X (min (e.exitTime V) u) = _
    rw [min_eq_right hu]
  constructor
  · exact passiveTo_shift (c := -(fracTurn (e.U (e.exitTime V)) - e.U (e.exitTime V)))
      (fun u hu => by rw [hU u hu]; ring) fun u hu => (hX u hu).symm
  · exact passiveTo_shift hU hX

/-- **Passivity from the comparison of the stopped rays.** -/
theorem passive_of_ac (hp : p.good) (hV : exitWindow V U) (hJ : ExitPrescription p m V J)
    (hac : J.map (fun x => bare V x.1) ≪ p.rayLaw.map (bare V)) :
    ∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V) := by
  have : Fact p.good := ⟨hp⟩
  have hst := ae_rayLaw_starts hp
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := hst.mono fun _ h => h.1.1
  have hprob : IsProbabilityMeasure p.rayLaw :=
    (Classical.epsilon_spec (n20_0 p.q p.ρ p.μ hp.1 hp.2).2.2.2.2.1.exists :
      PlaneLaw p.q p.ρ p.μ p.rayLaw).1
  have hm : AEMeasurable (bare V) p.rayLaw :=
    aemeasurable_noLift hgood (aemeasurable_exitTime hgood V)
  have hq : ∀ᵐ e ∂p.rayLaw, (bare V e).passiveTo ((bare V e).exitTime V) := by
    filter_upwards [hst, N21_2Fin.ae_canonical (p := p)] with e h1 h2
    have hl : Leaves V e := leaves_of hV.1 (Starts.tendsto h1.1) h1.1.1.2.1
      (h1.2.2.2 V U hV.2.2)
    exact (bare_passive hl).2 (h2.1.2 _).2
  have himg : ∀ᵐ e ∂p.rayLaw.map (bare V), e.passiveTo (e.exitTime V) := by
    rw [Measure.map_congr hm.ae_eq_mk]
    refine ae_map_of_ae' hm.measurable_mk (stdAe_ray hgood) (stdAe_ray ?_) ?_
    · refine (ae_map_iff hm.measurable_mk.aemeasurable measurableSet_good).2 ?_
      filter_upwards [hgood, hm.ae_eq_mk] with e h1 h2
      rw [← h2]; exact good_noLift h1 _
    · filter_upwards [hq, hm.ae_eq_mk] with e h1 h2
      rwa [← h2]
  have hgJ := ae_good hJ
  have hprobJ := hJ.1.1
  have hmJ : AEMeasurable (fun x : ExitPair U => bare V x.1) J :=
    (aemeasurable_noLift (ae_ray hJ) (aemeasurable_exitTime (ae_ray hJ) V)).comp_measurable
      measurable_fst
  filter_upwards [ae_of_ae_map hmJ (hac.ae_le himg), ae_adm hJ] with x h1 h2
  exact (bare_passive h2.leaves).1 h1

/-- **Passivity from the comparison in node 22.1.** -/
theorem passive_of_existsExit (hp : p.good) (hent : (entrance p).map Prod.fst = p.rayLaw)
    (hV : exitWindow V U) (hO : exitWindow O U) (hE : ExistsExit p U m V O)
    (hQ : UniqueExit p U m V) :
    ∀ᵐ x ∂exitJoint p m V U, x.1.passiveTo (x.1.exitTime V) := by
  obtain ⟨J, hJ, hac⟩ := hE
  rw [← eq_exitJoint hQ hJ]
  refine passive_of_ac hp hV hJ ?_
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have h := hac.map (measurable_snd (α := ModField O p.r) (β := PlaneRay))
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := (ae_rayLaw_starts hp).mono fun _ h => h.1.1
  have hm : AEMeasurable (bare V) p.rayLaw :=
    aemeasurable_noLift hgood (aemeasurable_exitTime hgood V)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (aemeasurable_localRead hOU (ae_good hJ)),
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (aemeasurable_planeRead hp hent)] at h
  have e1 : (entrance p).map (Prod.snd ∘ planeRead p V O) = p.rayLaw.map (bare V) := by
    rw [← hent] at hm ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hm measurable_fst.aemeasurable]; rfl
  rw [e1] at h
  exact h

end IGBlueprint.Lib.N26_1Fin
