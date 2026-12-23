import IGBlueprint.Lib.N47_3FinRid
import IGBlueprint.Lib.N47_3FinPcz
import IGBlueprint.Lib.N47_3FinAep

/-!
# Node 47.3, `ContStep`: the rides, almost surely

`ae_rides`: the strands of a plan at the tip of a slit follow the rays of the outward field. `ae_keeps`: two rays with one angle which arrive together go
on together. `inner_two`: so do two paths which run along such rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead half_keep co_of_meet ahead_of_co)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

local notation "𝕀" => unitInterval

variable {K : ℝ} {w : Word} {d : Candidate} {V : BoundaryPlan} {i : BoundaryTurn} {z : ℕ → ℂ} {C : Set Sample}

/-- **The strands follow the rays.** -/
theorem ae_rides (hK : 4 < K) (hC : Carrier (dual K) C) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2)
    (hz : denseList hWin z) : ∀ᵐ g ∂w.field K, d.available K w g →
      Rides (dual K) (w.outerSteps K) V i (root d) (d.slit K w g) z (centeredOut (dual K) g) := by
  have hk := dual_flowing hK
  obtain ⟨ι, _, q, v, hq, hvB, hR⟩ := exists_lists hK hw hd hz i.θ
  have hF := ae_all_iff.2 fun T : ℚ => ae_all_iff.2 fun m : ℕ => show ∀ᵐ g ∂w.field K, 0 < rt T → d.available K w g → _ → Fol _ _ _ from by
    by_cases hT : 0 < rt T
    · exact (cand_fol (i := i) hK hw hd hV hVa hT hq hvB m).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hT
  obtain ⟨o1, o2⟩ := out_law K w
  have hG := rays_known hk (outerSteps_valid K w) hz i.θ
  have hfine := ae_all_iff.2 fun j => N43_2Fin.ae_fine_half (θ := i.θ) hk (outerSteps_valid K w) (hz.1 (mem_range_self j))
  rw [← o2] at hG hfine
  filter_upwards [ae_prg hK hC hw hd hV hVa, hF, hR, ae_of_ae_map o1 hG, ae_of_ae_map o1 hfine] with g f1 f2 f3 f4 f5 ha
  have hp := f1 ha
  refine ⟨fun j => hz.1 (mem_range_self j), fun j => f4.2 j.1 j.2, f5, fun T hT m hA => ?_⟩
  set c := d.slit K w g
  set T' := translate ((root d : ℝ) : ℂ) with hT'
  have hTc : Continuous T' := N5_2.continuous_translate _
  have h0 := f2 T m hT ha hA
  have hsub : (piece (dual K) i (rt T) (runL (dual K) V c m)).trace ⊆ closure half :=
    piece_sub (st_pre (l := c.log) (st_after.1 (hp.st m))) (pre_launch.2 (hp.launch m)) hA
  have hYs : (far (dual K) V i (rt T) m c).trace ⊆ closure half := by
    unfold far
    rw [N19_2.trace_map_eq hsub hp.fit.geo.cont]; exact image_subset_iff.2 fun x hx => hp.fit.geo.maps (hsub hx)
  have hYc := N17_2Window.continuous_run (far (dual K) V i (rt T) m c)
  have h1 : Fol (half \ T' '' c.state.past.trace) (T' ∘ (far (dual K) V i (rt T) m c).run) fun j => (cds (dual K) i.θ q v (slitField d K g) j).map T' := by
    refine fol_map (B := half) hTc.continuousOn subset_closure (tr_inj _).injOn sdiff_subset hYc.continuousOn (fun t ht => hYs ⟨t, ht, rfl⟩)
      (fun j => (f3 j).1) (fun t _ h => ?_) h0
    exact ⟨(tr_half _).1 h.1, fun h' => h.2 ⟨_, h', rfl⟩⟩
  have h2 : Fol (half \ T' '' c.state.past.trace) (T' ∘ (far (dual K) V i (rt T) m c).run)
      (rays (dual K) i.θ (w.outerSteps K) z (centeredOut (dual K) g)) := fol_prefix (fun j => (f3 j).2) h1
  have hS : (stem (root d) c).trace = T' '' c.state.past.trace := N19_2.trace_map_eq hp.fit.geo.sub hTc.continuousOn
  rw [hS]
  exact fol_ofFun (hTc.comp hYc).continuousOn h2

/-- Two rays with one angle which arrive together go on together. -/
def Keeps (k θ : ℝ) (b : Steps) (z : ℕ → ℂ) (ω : HField) : Prop :=
  ∀ i j, ∀ s ∈ Lv k θ b (z j) ω, ∀ t ∈ Lv k θ b (z i) ω, Xr k θ b (z j) ω s = Xr k θ b (z i) ω t →
    Co (neg (Xr k θ b (z j) ω)) (neg (Xr k θ b (z i) ω)) (-s) (-t) → Co (Xr k θ b (z j) ω) (Xr k θ b (z i) ω) s t

theorem ae_keeps (hK : 4 < K) (hz : denseList hWin z) (θ : ℝ) :
    ∀ᵐ g ∂w.field K, Keeps (dual K) θ (w.outerSteps K) z (centeredOut (dual K) g) := by
  have hkeep := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    half_keep (dual_flowing hK) (outerSteps_valid K w) θ (hz.1 (mem_range_self i)) (hz.1 (mem_range_self j))
  rw [← N56_9Fin.out_law] at hkeep
  exact ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable hkeep

/-- **Two paths along rays.** -/
theorem inner_two {k θ : ℝ} {b : Steps} {ω : HField} (hk : Keeps k θ b z ω) {A B : Curve} (hA : A.Simple) (hB : B.Simple) {t v : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hm : Meet A B t v) (hh : A.run t ∈ half)
    (r1 : ∃ j, ∃ τ ∈ Lv k θ b (z j) ω, Germ (fun x => value (A.run x)) (Xr k θ b (z j) ω) t τ)
    (r2 : ∃ j, ∃ τ ∈ Lv k θ b (z j) ω, Germ (fun x => value (B.run x)) (Xr k θ b (z j) ω) v τ) : Ahead A B t v := by
  have hrun := hm.run
  obtain ⟨i, τ, hτ, g1⟩ := r1
  obtain ⟨j, τ', hτ', g2⟩ := r2
  have hc := co_of_meet hA hB ht hv hm hh
  have hst := g1.pos.trans ((congrArg value hrun).trans g2.pos.symm)
  have hc' := hk j i τ hτ τ' hτ' hst ((g1.co_neg.symm.trans hc).trans g2.co_neg)
  exact ahead_of_co hA hB ht hv hh (hrun ▸ hh) ((g1.co.trans hc').trans g2.co.symm)

end IGBlueprint.Lib.N47_3Fin
