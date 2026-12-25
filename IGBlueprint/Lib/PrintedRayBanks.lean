import IGBlueprint.Lib.PrintedRayPassive
import IGBlueprint.Lib.N29_7TerminalSetup
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N22_1FinExistsExit

/-!
# A ray sampled in a window has its banks up to its exit
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

/-- Turning the ray and stopping it at its exit keeps the banks up to the exit. -/
theorem banks_exit_addIndex {p : Seed} (hp : p.good) {V : Window} (e : PlaneRay) (n : ℤ) (hl : Leaves V e)
    (hg : e.geometricTo (e.exitTime V)) (hb : ∀ t, e.hasBanks p t) :
    ∀ t ≤ ((e.addIndex n).exitRay V).exitTime V, ((e.addIndex n).exitRay V).hasBanks p t := by
  intro t ht
  have hl' : Leaves V (e.addIndex n) := hl
  have hT0 : (e.addIndex n).exitTime V = e.exitTime V := rfl
  have hsp : SamePast (e.addIndex n) ((e.addIndex n).exitRay V) ((e.addIndex n).exitTime V) :=
    SamePast.absolute _ _
  have hT := exitTime_congr hsp hl' le_rfl
  have ht' : t ≤ (e.addIndex n).exitTime V := ht.trans_eq hT
  have ho : IsOpen (e.outside t) :=
    IGBlueprint.Lib.N22_1Fin.SamePast.isOpen_outside (a := e) hg.1 hg.2.2.1 (ht'.trans_eq hT0)
  have h5 : (e.addIndex n).hasBanks p t := IGBlueprint.Lib.N26_1Fin.hasBanks_addIndex e n p hp.1 (hb t) ho
  exact hsp.hasBanks hg.1 hg.2.2.1 ht' p h5

/-- Under the exit law of a window the ray has its banks at every time up to the exit. -/
theorem ae_exit_banks {p : Seed} (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) :
    ∀ᵐ y ∂exitJoint p m V U, ∀ t ≤ y.1.exitTime V, y.1.hasBanks p t := by
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  obtain ⟨T, M₀, S⟩ := exists_setup hp hU hV.1 hO.2.2 hVO
  rw [← eq_exitJoint (uniqueExit p hp U m hU V hV) S.prescription]
  refine S.ae_law (R := fun y => ∀ t ≤ y.1.exitTime V, y.1.hasBanks p t) ?_
  have hb : ∀ᵐ x ∂entrance p, ∀ t, x.1.hasBanks p t :=
    ae_of_ae_map measurable_fst.aemeasurable
      (by rw [entrance_fst hp]; exact IGBlueprint.Lib.N29_7.Setup.ae_hasBanks p hp)
  filter_upwards [S.ae_of_plane S.hleave, S.ae_of_plane S.hcan, S.ae_of_plane hb] with x h1 h2 h3
  exact banks_exit_addIndex hp x.1.1 (lvl T M₀ x) h1.1 (h2.2 (x.1.1.exitTime V)).1 h3

/-- The same for every stage of a ray sampled in a proper window. -/
theorem ae_sample_banks {Ω : Type} [MeasurableSpace Ω] {b : Background} {p : Seed} (hp : p.good)
    (hb : b.fits p) (hbU : b.U ≠ ⊤) {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U}
    {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, ∀ n, ∀ t ≤ Ray.endTime (around b.U z) (γ x) n, (γ x n).hasBanks p t := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)))
        (maximal p (around U z) fun w => m (w + z) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hV := IGBlueprint.Lib.N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz
    have hE := exitLaws_of IGBlueprint.Lib.N22_1Fin.n22_1_of hp hV
    have h4 : ∀ᵐ y ∂maximal p (around U z) (fun w => m (w + z) + θ * p.σ), ∀ n,
        ∀ t ≤ Ray.endTime (around U z) y.1 n, (y.1 n).hasBanks p t := ae_all_iff.2 fun n => by
      have h5 := ae_exit_banks hp hV (hE.ex.1 n).1
      rw [← (hE.max.2.2 n).2] at h5
      exact ae_of_ae_map (hE.max.2.2 n).1 h5
    rw [← hs'.2] at h4
    exact ae_of_ae_map hs'.1 h4
  · exact absurd rfl hbU

end IGBlueprint.PrintedP5
