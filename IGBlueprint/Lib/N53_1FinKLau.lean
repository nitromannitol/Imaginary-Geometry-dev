import IGBlueprint.Lib.N53_1FinPrs
import IGBlueprint.Lib.N36_2FinReaHlf
import IGBlueprint.Lib.N36_2FinReaMov

/-!
# Node 53.1, `HostStep`: the short curves from a prescribed label

`code_prefix`: of two curves read at one point, the one with the smaller window is a beginning of the other one. `codes_ae`: the same for the curves of a
sequence of travel disks and for the curves of the list. `exists_disks`: travel disks which shrink to a point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang exists_version launch_code)
open IGBlueprint.Lib.N43_1Fin (Basis Pair codeO code_sample half_greenian exists_familyM fst_law)
open IGBlueprint.Lib.N28_4Fin (plaw sd good)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)

variable {k : ℝ} {m : ℂ → ℝ} {x : ℂ}

/-- **The curve of a smaller window is a beginning of the curve of a larger one.** -/
theorem code_prefix (hk : flowing k) (hm : Harmonic (points hWin) m) {w w' : Window × Window} (p : Pair (points hWin) w) (p' : Pair (points hWin) w')
    (hx : x ∈ points w.1) (hw : w.1 ≤ w'.1) (θ : ℝ) :
    ∀ᵐ g ∂gffLaw hWin m, (codeO (sd k) x (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)).Prefix
      (codeO (sd k) x (θ * (sd k).σ) w'.1 w'.2 (restrictField w'.2 g)) := by
  have hF := exists_version hk
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hxX : x ∈ points hWin := p.sub (subset_closure (p.ins.2 (subset_closure hx)))
  obtain ⟨Λ, hO, -⟩ := exists_familyM N22_1Fin.n22_1_of hk hHG hHt hHc (fun _ => x) (fun _ => hxX) θ hm
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  rw [← fst_law hHt hO]
  refine N27_3Fin.ae_map_of_ae measurable_fst ?_
  filter_upwards [code_sample (good hk) hF hO.2.1 (hO.2.2.2.2.1 0) hx p.c1 p.c2 p.ins (p.inside subset_rfl),
    code_sample (good hk) hF hO.2.1 (hO.2.2.2.2.1 0) (hw hx) p'.c1 p'.c2 p'.ins (p'.inside subset_rfl)] with y h1 h2 using h1.prefix h2 hw

/-- **The curves at one label.** -/
theorem codes_ae (hk : flowing k) (hm : Harmonic (points hWin) m) {D : ℕ → TravelDisk} (hD : ∀ j, (D j).allowed hWin) (hx : ∀ j, x ∈ points (D j).inside)
    {ι : Type} [Countable ι] (q : ℕ → ℂ) {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ g ∂gffLaw hWin m, ∀ e : Side,
      (∀ j, ((D j).launch k (ang e) x g).trace ⊆ pt '' closure (points (D j).inside)) ∧
      (∀ i j, (D i).inside ≤ (D j).inside → ((D i).launch k (ang e) x g).Prefix ((D j).launch k (ang e) x g)) ∧
      ∀ p : Ix q w, q p.1.1 = x → ∀ j, (D j).inside ≤ (w p.1.2).1 → ((D j).launch k (ang e) x g).Prefix (cds k (ang e) q w g p) := by
  refine ae_all_iff.2 fun e => ?_
  have a1 : ∀ᵐ g ∂gffLaw hWin m, ∀ j, (D j).launch k (ang e) x g = codeO (sd k) x (ang e * (sd k).σ) (D j).inside (D j).collar (restrictField (D j).collar g) :=
    ae_all_iff.2 fun j => (launch_code hk hm (hD j) (hx j) (ang e)).2
  have pj := fun j => (launch_code hk hm (hD j) (hx j) (ang e)).1
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have a2 : ∀ᵐ g ∂gffLaw hWin m, ∀ j, _ := ae_all_iff.2 fun j => N43_1Fin.ae_trace hk (exists_version hk) hHG hHt hHc hm (ang e) (pj j) (hx j)
  have a3 : ∀ᵐ g ∂gffLaw hWin m, ∀ i j, (D i).inside ≤ (D j).inside →
      (codeO (sd k) x (ang e * (sd k).σ) (D i).inside (D i).collar (restrictField (D i).collar g)).Prefix
        (codeO (sd k) x (ang e * (sd k).σ) (D j).inside (D j).collar (restrictField (D j).collar g)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases h : (D i).inside ≤ (D j).inside
    · exact (code_prefix hk hm (pj i) (pj j) (hx i) h (ang e)).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h' => absurd h' h
  have a4 : ∀ᵐ g ∂gffLaw hWin m, ∀ p : Ix q w, q p.1.1 = x → ∀ j, (D j).inside ≤ (w p.1.2).1 →
      (codeO (sd k) x (ang e * (sd k).σ) (D j).inside (D j).collar (restrictField (D j).collar g)).Prefix (cds k (ang e) q w g p) := by
    refine ae_all_iff.2 fun p => ?_
    by_cases h0 : q p.1.1 = x
    · have : ∀ᵐ g ∂gffLaw hWin m, ∀ j, (D j).inside ≤ (w p.1.2).1 →
          (codeO (sd k) x (ang e * (sd k).σ) (D j).inside (D j).collar (restrictField (D j).collar g)).Prefix (cds k (ang e) q w g p) := by
        refine ae_all_iff.2 fun j => ?_
        by_cases h : (D j).inside ≤ (w p.1.2).1
        · refine (code_prefix hk hm (pj j) (hw.pair p.1.2) (hx j) h (ang e)).mono fun g hg _ => ?_
          unfold cds; rw [h0]; exact hg
        · exact ae_of_all _ fun g h' => absurd h' h
      exact this.mono fun g hg _ => hg
    · exact ae_of_all _ fun g h' => absurd h' h0
  filter_upwards [a1, a2, a3, a4] with g b1 b2 b3 b4
  refine ⟨fun j => ?_, fun i j h => ?_, fun p hp j h => ?_⟩
  · rw [b1]; exact b2 j
  · rw [b1, b1]; exact b3 i j h
  · rw [b1]; exact b4 p hp j h

/-- **Travel disks which shrink to a point.** -/
theorem exists_disks (hx : x ∈ H) : ∃ D : ℕ → TravelDisk, (∀ j, (D j).allowed hWin) ∧ (∀ j, x ∈ points (D j).inside) ∧
    ∀ ε > 0, ∃ j, closure (points (D j).inside) ⊆ Metric.ball x ε := by
  have h1 : ∀ j : ℕ, ∃ B : TravelDisk, B.allowed hWin ∧ x ∈ points B.inside ∧ B.r < 1 / ((j : ℝ) + 1) := fun j => by
    obtain ⟨t, h⟩ := N36_2Fin.exists_tdk hx (δ := 1 / ((j : ℝ) + 1)) (by positivity)
    exact ⟨_, h⟩
  choose D h2 h3 h4 using h1
  refine ⟨D, h2, h3, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
  refine ⟨j, fun y hy => ?_⟩
  have hb : points (D j).inside = Metric.ball (D j).z (D j).r := Metric.isOpen_ball.interior_eq
  have h5 : dist x (D j).z < (D j).r := by have := h3 j; rw [hb] at this; exact this
  have h6 : dist y (D j).z ≤ (D j).r := Metric.closure_ball_subset_closedBall (hb ▸ hy)
  have := h4 j
  rw [Metric.mem_ball]
  linarith [dist_triangle_right y x (D j).z]

end IGBlueprint.Lib.N53_1Fin
