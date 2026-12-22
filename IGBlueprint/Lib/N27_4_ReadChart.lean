import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N27_4HeldCap
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N62_4ImReflection
import InteractingSLE.Spec.Sec7.SideHeightGeom
import IGBlueprint.Lib.N27_4_RealLimit
import IGBlueprint.Lib.N27_4_FlatReflect
import IGBlueprint.Lib.N27_4_LiveChart

/-!
# Node 27.4: the reflected chart of the cap read at the landing (card 39)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

theorem read_chart {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hp : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) (hb : MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)))
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
    {s₁ t₀ : ℝ} (hc : N27_4HeldCut.PocketCut σ Q P f (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ s₁ t₀)
    (ht : localRec_tRec Ψ j w ∈ Ioo t₀ 1)
    {S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f (Metric.closedBall j.D.center (j.D.rad : ℝ)) S (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ (localRec_sRec Ψ j w) t₀ (localRec_tRec Ψ j w))
    {Φ : ℂ → ℂ} (hl : ∀ z ∈ H, Φ (P z) = z)
    (hΦ : DifferentiableOn ℂ Φ (P '' H)) (hf : DifferentiableOn ℂ f H)
    (hm : ∀ z ∈ halfDisk 4, ∀ u ∈ Icc 0 (localRec_tRec Ψ j w),
      localRec_F Ψ j w z ≠ value ((Ψ w).2.run u))
    (hside : CapSide Ψ j w) (hclear : ∀ z ∈ halfDisk 4, f (localRec_F Ψ j w z) ∉ S) :
    let A := fun z => Φ (f (localRec_F Ψ j w z))
    let L := N37_3.lchart Q.toDrive.realDriver (φ (localRec_tRec Ψ j w))
    MapsTo A (halfDisk 4) L.dom ∧
    ∃ G : ℂ → ℂ, N27_4HeldCut.CapChart h (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) (localRec_F Ψ j w) G ∧
      EqOn G (L.1 ∘ A) (halfDisk 4) ∧
      ∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d : ℝ, 0 < d ∧ deriv G (x : ℂ) = (d : ℂ) := by
  intro A L
  obtain ⟨hLA, hLd, hLi, hLH, hLb, hsh⟩ := live_chart hp hb hc ht h hl hΦ hf hm hside hclear
  have hlim := real_limit hp hb hc ht h (G := L.1 ∘ A) hLH hLb hsh
  obtain ⟨G, hGd, hGg, hreal, hderiv, hmono, hinj⟩ := flat_reflect hLd hLi hLH hlim
  have hr : 0 < (j.D.rad : ℝ) := j.hDv.1
  have c : N27_4HeldCut.CapRead h (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8))
      (localRec_F Ψ j w) G :=
    { cpt := isCompact_closedBall _ _
      sub := closedBall_subset_closedBall (by linarith)
      maps := hb
      G_diff := hGd
      G_H := fun z hz => by rw [hGg hz]; exact hLH hz
      G_real := hreal
      G_mono := hmono
      G_inj := hinj
      eq := fun z hz => by rw [hGg hz]; exact hsh z hz }
  have hsub : N27_4CapBoundary.closedHalf 2 ⊆ N27_4CapBoundary.shoreDisk 4 :=
    N27_4CapBoundary.closedHalf_subset (by norm_num)
  have hEc : ContinuousOn (localRec_Fext Ψ j w) (N27_4CapBoundary.closedHalf 2) := by
    rw [localRec_Fext_eq_extH]; exact c.ext_cont.mono hsub
  have hEi : InjOn (localRec_Fext Ψ j w) (N27_4CapBoundary.closedHalf 2) := by
    rw [localRec_Fext_eq_extH]; exact c.ext_inj.mono hsub
  have htip := exists_tip hEc hEi hside (hc.a_cont.continuousAt (isOpen_Ioo.mem_nhds h.s_mem))
  exact ⟨hLA, G, { toCapRead := c, tip := htip }, hGg, hderiv⟩

end IGBlueprint.Lib.N27_4
