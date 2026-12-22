import IGBlueprint.Lib.N27_1FinKer

/-!
# Node 27.1: the wall trial has positive outer measure

`lands_not_null`: under the maximal law the landing event is not a null event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N22_1Fin (StdAe)

local notation "V₀" => around hWin Complex.I

theorem lands_not_null {k : ℝ} (hk : flowing k) (d : Side) {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    maximal (Seed.flow k 0 0) V₀ (fun _ => d.sign * lam k) {x | Lands k d J x.1} ≠ 0 := by
  intro hnull
  have hp := good_flow hk
  have hU := prop_V₀ (d.sign * lam k)
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  obtain ⟨n₀, hn₀⟩ := exists_level₀
  obtain ⟨hPp, hPi, hfine, κ, hκ, hg, hR⟩ := rec_law (μ := d.sign * lam k) hk hn₀
  set P := maximal (Seed.flow k 0 0) V₀ fun _ => d.sign * lam k with hP
  have h1 := ae_of_ae_map hg.mF (N25_6Fin.fibre' hg (q := fun x => ¬ Lands k d J x.1) (by rw [ae_iff]; simpa using hnull))
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = d.sign := by
    rcases sign_cases d with h | h
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num⟩
  have h2 : ∀ᵐ x ∂P, ¬ Wall d n (pr n₀ x).1 (Seed.flow k 0 0).ρ t₀ := by
    filter_upwards [h1, hR] with x a1 a2 hW
    refine a2.pos hk hn hW hJ h0 ?_
    rw [ae_iff] at a1
    simpa using a1
  have hstd : StdAe P := N26_1Fin.stdAe_max (hfine.mono fun x hx => hx.2)
  have hstd' : StdAe (P.map (pr n₀)) := by
    rw [hPi]; exact N22_1Fin.stdAe_pair (N22_1Fin.ae_good (hE.pres _ (hE.ex.1 n₀).1))
  have h3 := N22_1Fin.ae_map_of_ae' (measurable_pr n₀) hstd hstd' (p := fun y => ¬ Wall d n y.1 (Seed.flow k 0 0).ρ t₀) h2
  rw [hPi] at h3
  refine wall_pos hU (hE.ex.1 n₀).1 hp (d := d) (s := t₀) ?_ n h3
  obtain ⟨hL, -⟩ := level_law (μ := d.sign * lam k) hk (hE.ex.1 n₀).1 hn₀
  filter_upwards [hL] with x hx
  obtain ⟨⟨T, hT, hgeo⟩, -, hsm, hX⟩ := hx
  exact exists_wall hgeo hT.le hp.2 hsm hX d

end IGBlueprint.Lib.N27_1Fin
