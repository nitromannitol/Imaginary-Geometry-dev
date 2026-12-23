import IGBlueprint.Lib.N47_3FinExi

/-!
# Node 47.3, `JoinStep`: the pieces of the first strand

`ae_pieces0`: the pieces in the disc of the first strand of a program are pieces of the rays of the outward field from a dense list of seeds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie

variable {D : HitBook} {p : HitProgram} {K : ℝ} {w : Word} {d : Candidate} {u : ℂ}

/-- The strands of a program at the tip follow the curves of the slit field, for every stage and every turn. -/
theorem cand_fol {ι : Type} [Countable ι] {V : BoundaryPlan} (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid)
    (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) {i : BoundaryTurn} {T : ℝ≥0} (hT : 0 < T) {q : ℕ → ℂ} (hq : denseList hWin q) {v : ι → Window × Window}
    (hv : N43_1Fin.Basis (points hWin) v) (m : ℕ) :
    ∀ᵐ g ∂w.field K, d.available K w g → Act (dual K) V i T (runL (dual K) V (d.slit K w g) m) →
      Fol (half \ (d.slit K w g).state.past.trace) (far (dual K) V i T m (d.slit K w g)).run (cds (dual K) i.θ q v (slitField d K g)) := by
  have hk := dual_flowing hK
  have hb := cb_valid d K w
  have : IsProbabilityMeasure ((d.profile K w).moved d.x).law := prob_law hk hb
  have ha := profile_permits hK hw hd (plan_angles hd)
  have hu := hd.2.2.1.1
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hP := ae_path hk hb hu ha
  have h2 := slit_fol (i := i) hk (shortHelpers hk) (IGBlueprint.Lib.N47_2Fin.Pie.planeVersion hk) hV hI (slit_permitsV hK hw hd hV hVa) (by
    filter_upwards [hP] with g hg
    have e := result_eq hk hu.2.2 hg
    exact e.symm ▸ lifted_path hg _) hT hq hv m
  filter_upwards [slit_ae hK hw hd h2, slit_ae hK hw hd (slit_state hK hw hd)] with g a2 a3 ha
  exact a2 (live_of_available (K := K) (w := w) a3 ha)

/-- **The pieces of the first strand.** -/
theorem ae_pieces0 (hc : Case D K w u p) (hd : d.valid K w) {z : ℕ → ℂ} (hz : denseList hWin z) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ T : ℚ, 0 < rt T → ((rt T : ℝ≥0) : ℝ≥0∞) ≤ ftime (Outward.initial (dual K)
      ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h) (dual K) (shiftT (d.slit K w g).log (turn0 p D d u)) →
      Act (dual K) (PV p D d u) (turn0 p D d u) (rt T) (runL (dual K) (PV p D d u) (d.slit K w g) 0) →
      ∀ x y : ℝ, 0 < x → x < y → y < 1 →
        (((fst0 p D K w d u g (rt T)).map (d.place u ∘ (d.slit K w g).state.chart)).part x y).trace ⊆ disc →
        ∃ i n, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
          ((Ray.geometry hWin (z i) (halfRay (dual K) (p.first - π) (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map (roundOut u)).part r t =
            ((fst0 p D K w d u g (rt T)).map (d.place u ∘ (d.slit K w g).state.chart)).part x y := by
  have hK : 4 < K := by linarith [hc.hK]
  have hk := dual_flowing hK
  obtain ⟨ι, _, q, v, hq, hvB, hR⟩ := exists_lists hK hc.hw hd hz (p.first - π)
  have hF := ae_all_iff.2 fun T : ℚ => show ∀ᵐ g ∂w.field K, 0 < rt T → d.available K w g → _ → Fol _ _ _ from by
    by_cases hT : 0 < rt T
    · exact (cand_fol (i := turn0 p D d u) hK hc.hw hd (PV_valid hc hd) (PV_angles hc) hT hq hvB 0).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hT
  obtain ⟨o1, o2⟩ := out_law K w
  have hG := rays_known hk (outerSteps_valid K w) hz (p.first - π)
  rw [← o2] at hG
  filter_upwards [ae_fine hc hd, hF, hR, ae_of_ae_map o1 hG] with g f1 f2 f3 f4 ha T hT hTf hA x y hx hxy hy hs
  have hFi := f1 ha
  obtain ⟨c1, c2, c3, c4⟩ := hFi.curve0 hc hd hK hT hTf
  obtain ⟨j, r, hr, t, ht, h1, -⟩ := pieces_disc hc.hu hd.1 hd.2.1 hFi.geo c1 c2 c3 c4 (fun p => (f3 p).1)
    (G := fun j : ℕ × ℕ => Ray.geometry hWin (z j.1) (halfRay (dual K) (p.first - π) (w.outerSteps K) (z j.1) (centeredOut (dual K) g)) j.2)
    (fun j => f4.2 j.1 j.2) (fun p => (f3 p).2) (f2 T hT ha hA) hx hxy hy hs
  exact ⟨j.1, j.2, r, hr, t, ht, h1⟩

end IGBlueprint.Lib.N47_3Fin
