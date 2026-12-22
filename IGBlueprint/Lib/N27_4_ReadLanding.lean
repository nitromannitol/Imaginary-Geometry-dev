import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4_ChartParam
import IGBlueprint.Lib.N27_4_ReachTarget
import IGBlueprint.Lib.N27_4_ChooseScale

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar fwdMapInv)
open QuantumZipper.RS (shiftDrive)
local notation "HH" => QuantumZipper.H

theorem read_landing {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ : ℝ} {e : Side}
    {h : HeldCut e.opp.sign Q P f j.D.cball S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {U : ℂ → ℂ} {ε : ℝ}
    (d : DiskReading Ψ j w h K' U ε)
    (hd : DifferentiableOn ℂ P H) (ha : a = fun u => value ((Ψ w).1.run u))
    (hb : b = fun u => value ((Ψ w).2.run u))
    (hs : localRec_sRec Ψ j w = s₀) (hu : localRec_tRec Ψ j w = t₁)
    {t : ℝ} (ht : t ∈ Ico t₁ 1) (htR : (Q.η (φ t)).im = 0)
    (hw : ∀ u ∈ Icc (0 : ℝ) ((φ t : ℝ) - (φ t₁ : ℝ)),
      ‖loewnerTip (shiftDrive Q.toDrive.realDriver (φ t₁)) u‖ < capRatio*ε) :
    ∃ (q : ℚ) (hq : 0 < (q : ℝ)),
      CoverParam e Ψ (scaleSpec j q hq) w ∧
      MapsTo (localRec_F Ψ (scaleSpec j q hq) w) (halfDisk 4) K' ∧
      MapsTo (fun z => f (localRec_F Ψ (scaleSpec j q hq) w z)) (halfDisk 4) (P '' H) ∧
      (∃ l ∈ Ioo t 1, ∀ v ∈ Icc t₁ l, dist (b v) j.D.center < (j.D.rad : ℝ) ∧
        ‖localRec_invExt Ψ (scaleSpec j q hq) w (b v)‖ ≤ 1/2) ∧
      b t ∈ localRec_Fext Ψ (scaleSpec j q hq) w '' (Complex.ofReal '' Ioo (-1) 1) := by
  obtain ⟨q, hq, J, G, c, hg, hJi, hJu, hJr, hJm⟩ := choose_scale d hd
  have eK : localRec_Kpre Ψ (scaleSpec j q hq) w = localRec_Kpre Ψ j w := rfl
  have es : localRec_sRec Ψ (scaleSpec j q hq) w = localRec_sRec Ψ j w := rfl
  have et : localRec_tRec Ψ (scaleSpec j q hq) w = localRec_tRec Ψ j w := rfl
  have hparam : CoverParam e Ψ (scaleSpec j q hq) w :=
    chart_param c ha hb (es.trans hs) (et.trans hu) (by rw [eK]; exact d.pre)
  have himg : MapsTo (fun z => f (localRec_F Ψ (scaleSpec j q hq) w z)) (halfDisk 4) (P '' H) := by
    intro z hz
    have hG : G z ∈ HH := c.G_H hz
    change f (localRec_F Ψ (scaleSpec j q hq) w z) ∈ P '' H
    rw [c.eq z hz]
    refine ⟨fwdMapInv Q.toDrive.realDriver (φ t₁) (G z), ?_, ?_⟩
    · exact (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.driver_cont h.driver_zero
        (φ t₁).coe_nonneg hG).1
    · rw [← h.bdry_of_mem hG]; rfl
  obtain ⟨h1, h2⟩ := reach_target c hb d.pos hg hJi hJu hJr hJm d.small ht htR hw
  refine ⟨q, hq, hparam, c.maps, himg, ?_, h2⟩
  rw [hb]; exact h1

end IGBlueprint.Lib.N27_4
