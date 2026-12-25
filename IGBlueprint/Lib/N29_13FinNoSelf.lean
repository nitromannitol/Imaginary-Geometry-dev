import IGBlueprint.Lib.N29_13FinNoCo
import IGBlueprint.Lib.N29_13FinNoRev
import IGBlueprint.Lib.N29_13FinNoLap
import IGBlueprint.Lib.N29_13Fin
import IGBlueprint.Lib.PrintedP4OffOrbit

/-!
# Node 29.13: a path does not run along itself

`noForward`: almost surely no flow path of the plane conic field has a common directed arc with itself at two different
times. `noSelfArc`: the same for both directions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.PrintedIV (lap_of_co false_of_follow)
open IGBlueprint.PrintedP5 (Rul)

/-- A common arc of two paths in the log plane is one of their images. -/
theorem co_ex {x y : ℝ → ℂ} {s t : ℝ} (h : Co x y s t) : Co (ex x) (ex y) s t := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h
  exact ⟨u, hu, σ, h0, hσ.cont, hσ.mono, fun r hr => congrArg Complex.exp (hσ.pos r hr)⟩

/-- **No common arc forwards.** -/
theorem noForward {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {F : WPField (sd p.q).r → PlaneRay}
    (φ : ℝ) (w : ℂ) (hp : p.good) (hF : PlaneVersion (sd p.q) F) :
    ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
      ∀ s t, s < t → ¬ Co (ex z) (ex z) s t := by
  obtain ⟨Φ, hΦ⟩ := N29_2Closed.exists_planeVersion_of_good frozen27_5 N28_2Proof.n28_2 hp hk.2
  choose S hS using fun α => exists_smp hp hk.2 hΦ α
  filter_upwards [run_con hk hG φ w hp hF, noRev hk hG φ w hp hF, noCoStep hk hG φ w hp hF hS,
    noLapStep hk hG φ w hp hF hS, loopStep hk hG φ w hp hF hS] with H h1 h2 h3 h4 h5 j u₀ z hz s t hst hco
  have hr : Rul p.q u₀ z := ⟨hz.cont, hz.bot, fun s => (hz.fl s).locArc, hz.nolim,
    fun i => ⟨_, fun s r h => h1 j u₀ z hz i s r h⟩⟩
  obtain ⟨i, R, hRs, hc, hm, hlt, hR, hfol⟩ := lap_of_co hr hst hco
  by_cases hi : i = 0
  · subst hi
    have hR0 : ∀ t ∈ Ici s, z (R t) = z t := fun t ht => by rw [hR t ht]; simp [deck]
    have harc : ∀ t, LocArc z t := fun t => by
      obtain ⟨d, hd, -, h⟩ := (hz.fl t).locArc
      exact ⟨d, hd, hz.cont.continuousOn, fun x hx y hy he => h hx hy (congrArg Complex.exp he)⟩
    refine false_of_follow hz.cont harc (h5 j u₀ z hz)
      (fun a b hab he hinj h => h3 j u₀ z hz a b hab he hinj (co_ex h))
      (fun a b h => h2 j u₀ z hz a b (co_ex h)) hst fun U hU => ⟨R, hRs, ?_⟩
    exact ⟨(hfol U hU).cont, (hfol U hU).mono, fun r hr => hR0 r hr.1⟩
  · exact h4 j u₀ z hz i s R hi hc hm hlt hR

/-- **A path does not run along itself**, forwards or backwards. -/
theorem noSelfArc {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {F : WPField (sd p.q).r → PlaneRay}
    (φ : ℝ) (w : ℂ) (hp : p.good) (hF : PlaneVersion (sd p.q) F) : NoSelfArc p hk hG F φ w := by
  filter_upwards [noForward hk hG φ w hp hF, noRev hk hG φ w hp hF] with H h1 h2 j u₀ z hz s t hst
  exact ⟨h1 j u₀ z hz s t hst, h2 j u₀ z hz s t⟩

end IGBlueprint.Lib.N29_13Fin

#print axioms IGBlueprint.Lib.N29_13Fin.noForward
#print axioms IGBlueprint.Lib.N29_13Fin.noSelfArc
