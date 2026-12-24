import IGBlueprint.Lib.N72_8FinDrcRec
import IGBlueprint.Lib.N72_8FinDryDefs
import IGBlueprint.Lib.N72_3FinRooNeb
import IGBlueprint.Lib.N72_4FinGeo

/-!
# Node 72.8, `PastChart`: the restarted path is good near its root

`ae_nr`: at the first full turn the restarted path satisfies `Nr`. It is known for the disk law of one start; the set is turned to the start of the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr)
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N72_8Fin.Dry
open IGBlueprint.Lib.N40_2Rep (turnA continuous_turnA_iff)

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The turn of a path is measurable jointly with the angle. -/
theorem meas_turn : Measurable fun x : ℝ × Radial => turnA 1 x.1 x.2 := by
  have hobs := RadTransfer.measurable_obs
  have hm : Measurable fun x : ℝ × Radial => ((turnA 1 x.1 x.2).W, (turnA 1 x.1 x.2).V, (turnA 1 x.1 x.2).life,
      decide (Continuous (turnA 1 x.1 x.2).W ∧ ∀ i, Continuous ((turnA 1 x.1 x.2).V i))) := by
    have e : (fun x : ℝ × Radial => decide (Continuous (turnA 1 x.1 x.2).W ∧ ∀ i, Continuous ((turnA 1 x.1 x.2).V i))) =
        fun x : ℝ × Radial => decide (Continuous x.2.W ∧ ∀ i, Continuous (x.2.V i)) := funext fun x => decide_eq_decide.2 continuous_turnA_iff
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk (hobs.snd.snd.fst.comp measurable_snd) ?_))
    · exact measurable_pi_iff.2 fun s => ((RadTransfer.measurable_W s).comp measurable_snd).add measurable_fst
    · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun s => ?_
      by_cases hi : i < 1
      · have e1 : (fun x : ℝ × Radial => (turnA 1 x.1 x.2).V i s) = fun x => x.2.V i s + x.1 := funext fun x => N40_2Rep.turnA_V hi s
        rw [e1]; exact ((RadTransfer.measurable_V i s).comp measurable_snd).add measurable_fst
      · have e1 : (fun x : ℝ × Radial => (turnA 1 x.1 x.2).V i s) = fun x => x.2.V i s := funext fun x => congrFun (N40_2Rep.turnA_V' hi) s
        rw [e1]; exact (RadTransfer.measurable_V i s).comp measurable_snd
    · rw [e]; exact hobs.snd.snd.snd.comp measurable_snd
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

theorem meas_pth : Measurable fun x : ℝ × Radial => pth x.1 x.2 := (N20_1R.measurable_Sh _).comp meas_turn

/-- **The restarted path is good near its root.** -/
theorem ae_nr {p : ConeProfile} (hp : Fit p) : ∀ᵐ x ∂entrance (xs p), Nr (rst x (ft x.1)).1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := src_facts hp
  have hq : (xs p).good := N46_3Fin.ext_good h4
  have hc := N72_3Fin.low hp
  have hK := hK0 hp
  have hav : (xs p).ρ < avoid (xs p).q := by rw [show (xs p).ρ = p.c from h2, show (xs p).q = p.K from h1]; exact hp.2.2
  have hN : ∀ᵐ u ∂one p 0, Nr u.1 := one_ae_path hp (N72_3Fin.Roo.nearStep p.K p.c _ 0 hp.1.1 (N72_3Fin.crit_le hp) hp.2.2)
  have hN' : ∀ᵐ r ∂(one p 0).map Prod.fst, Nr r := by
    rw [one_fst hp]
    exact N72_3Fin.Roo.nearStep p.K p.c _ 0 hp.1.1 (N72_3Fin.crit_le hp) hp.2.2
  set S₀ : Set Radial := (toMeasurable ((one p 0).map Prod.fst) {r | ¬ Nr r})ᶜ with hS₀
  have mS₀ : MeasurableSet S₀ := (measurableSet_toMeasurable _ _).compl
  have sS₀ : ∀ r ∈ S₀, Nr r := fun r hr => not_not.1 fun h => hr (subset_toMeasurable _ _ h)
  have aS₀ : ∀ᵐ u ∂one p 0, u.1 ∈ S₀ := by
    have h6 : (one p 0).map Prod.fst (toMeasurable ((one p 0).map Prod.fst) {r | ¬ Nr r}) = 0 := by rw [measure_toMeasurable]; exact hN'
    exact ae_of_ae_map measurable_fst.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h6)
  have hS : MeasurableSet {z : Xs × Radial × ModField punctured (xs p).r | pth (0 - z.1.2) z.2.1 ∈ S₀} :=
    (meas_pth.comp ((measurable_const.sub measurable_fst.snd).prodMk measurable_snd.fst)) mS₀
  have key := cond_ft hq hav hS (A := fun _ => True) fun y _ => by
    obtain ⟨d, hd⟩ := one_rot hK hc (-p.b) (xs p).C p.C y.2 0
    have e1 : diskK (xs p).q (xs p).b (xs p).C (tw (xs p) y.2) = diskK p.K (-p.b) (xs p).C (.reciprocal y.2 (y.2 - 2 * π) p.c) := by
      unfold tw; rw [show (xs p).ρ = p.c from h2, show (xs p).q = p.K from h1, show (xs p).b = -p.b from h3]; rfl
    rw [e1]
    unfold one at aS₀
    rw [hd] at aS₀
    have hm : AEMeasurable (fun x : DiskPair => (pth (0 - y.2) x.1, N36_2Fin.Rad.rot (-(0 - y.2)) d x.2)) (diskK p.K (-p.b) (xs p).C (.reciprocal y.2 (y.2 - 2 * π) p.c)) :=
      (Measurable.prodMk (((N20_1R.measurable_Sh _).comp (N40_2Rep.measurable_turnA 1 _)).comp measurable_fst) ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)).aemeasurable
    exact ae_of_ae_map hm aS₀
  filter_upwards [key] with x hx
  have h7 := sS₀ _ (hx trivial)
  set r := (rst x (ft x.1)).1
  set θ := (hb (x.1.record (xs p).ρ (ft x.1))).2
  have hW : r.W = fun t => θ + (pth (0 - θ) r).W t := funext fun t => by show _ = θ + (r.W t + (0 - θ)); ring
  exact h7.turn h7.gen (by rw [hW]; exact N68_3Fin.allGen_turn h7.gen θ) hW

end IGBlueprint.Lib.N72_8Fin.Drc
