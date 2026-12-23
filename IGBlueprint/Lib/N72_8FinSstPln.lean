import IGBlueprint.Lib.N72_8FinSstPce
import IGBlueprint.Lib.N72_8FinRayDefs
import IGBlueprint.Lib.N72_8FinLstGeo
import IGBlueprint.Lib.N72_7FinAbf

/-!
# Node 72.8, `StartStage`: the field of the receiver

`near_plane`: in the chart `f` of `Near` the passage field is the field `plane` of the banks, on each window which `f` maps into the window of `plane`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_6Fin.Car (passage_eq padd padd_cont proj_val turn_neg)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Abf
open Goi (plane corr corr_cont proj_facts proj_plane)
open IGBlueprint.Lib.N46_3Fin (dpts)
open QuantumZipper (H Hbar)

variable {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {y ρ : ℝ} {f : SphereMap} {a : ℂ → ℝ}

theorem near_hinj (hN : Near p x v y ρ f) : InjOn (localCoord f) H := fun z hz w hw e => by
  have h1 : f (pt z) = f (pt w) := by rw [(Near.loc hN hz).1, (Near.loc hN hw).1, e]
  exact OnePoint.coe_injective (hN.chart.1.1.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)

theorem near_pinj (hN : Near p x v y ρ f) : InjOn (localCoord (coneProjection ∘ f)) H := fun z hz w hw e => by
  refine near_hinj hN hz hw ?_
  have h1 : ∀ z ∈ H, coneProjection (f (pt z)) = pt (localCoord (coneProjection ∘ f) z) := fun z hz => by
    obtain ⟨w, -, e⟩ := (hN.off _ (subset_closure ⟨z, hz, rfl⟩)).1
    show coneProjection (f (pt z)) = pt (value (coneProjection (f (pt z))))
    rw [← e]; rfl
  have h2 := hN.inj ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ((h1 z hz).trans ((congrArg pt e).trans (h1 w hw).symm))
  exact congrArg value h2

/-- **The passage field in the plane of the banks.** -/
theorem near_plane (hN : Near p x v y ρ f) (ha : Lift H (localCoord f) a) {B V : Window} (hB : points B ⊆ H) (hV : points V ⊆ H)
    (hVi : InjOn (localCoord coneProjection) (points V)) (hm : MapsTo (localCoord f) (points B) (points V)) (c : ℝ) :
    shift (restrictField B (passageField p x f a)) c = coordField B (localCoord f) a (chi (dual p.K)) (shift (plane p x V) c) := by
  have hf1 : ∀ z ∈ H, f (pt z) = pt (localCoord f z) := fun z hz => (Near.loc hN hz).1
  have hfm : MapsTo (localCoord f) H H := fun z hz => (Near.loc hN hz).2
  have hfd := Near.diff hN
  have hBle : B ≤ hWin := hB
  obtain ⟨g1, g2⟩ := proj_facts hV
  have hHp : points hWin = H := rfl
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ f)) (points hWin) := by
    rw [hHp]
    refine (DifferentiableOn.cexp (f := fun z => coverTurn (localCoord f z)) ?_).congr fun z hz => proj_val hf1 hfm hz
    exact (differentiableOn_const _).div hfd fun y hy => N72_7Fin.Abf.ne0 (hfm hy)
  have q3 : MapsTo (localCoord (coneProjection ∘ f)) (points hWin) (points dWin) := fun z hz => by
    rw [hHp] at hz
    rw [dpts, proj_val hf1 hfm hz]
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg (hfm hz)
  have e1 : restrictField B (passageField p x f a) = pullAdd B (localCoord (coneProjection ∘ f)) (padd p f a) (-x.2) := by
    rw [passage_eq]
    exact N21_2.restrictField_pullAdd hBle q2 (by rw [hHp]; exact near_pinj hN) q3 (by rw [hHp]; exact padd_cont hfd hfm ha.1) _
  have fd := hfd.mono hB
  have fi := (near_hinj hN).mono hB
  have ac : ContinuousOn (fun z => -chi (dual p.K) * a z) (points B) := continuousOn_const.mul (ha.1.mono hB)
  have e2 : pullAdd B (localCoord (coneProjection ∘ f)) (padd p f a) (-x.2) = pullAdd B (localCoord f) (fun z => -chi (dual p.K) * a z) (plane p x V) := by
    unfold Goi.plane
    rw [N4_6FieldCompose.pullAdd_comp g1 hVi g2 ((corr_cont (p := p)).mono hV) fd fi hm ac]
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
    · show value (coneProjection (f (pt z))) = value (coneProjection (pt (localCoord f z))); rw [hf1 z (hB hz)]
    · simp only [padd, corr]; ring
  rw [e1, e2]
  exact (N21_2.pullAdd_shift_window fd fi hm ac _ c).symm

end IGBlueprint.Lib.N72_8Fin.Sst
