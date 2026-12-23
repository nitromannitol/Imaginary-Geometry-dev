import IGBlueprint.Lib.N9_3FinRedraw
import IGBlueprint.Lib.N9_3FinStages
import IGBlueprint.S09Data

/-!
# Node 9.3: uniform tightness under stationarity

`n9_3_of`: the frozen statement of node 9.3 from the frozen statement of node 7.3. For a real point
outside a pass the arc of the pass has a uniform chance to stay away from it (`pass_bound`), so the
shield on the other side of the point stays away (`shield_bound`), and so does the path redrawn between
the shields (`redraw_bound`). Only the marginal law of the redrawn path is used. The file `S09` is
imported for the definition of `approaches`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint

/-- The two passes along a valid wall have fresh fields and regular stages. -/
theorem two_of {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} (hu : u.valid)
    (hup : Pass.fresh ((passWord k s u).field k) k (fun _ => ()) (upPass k s u))
    (hdn : Pass.fresh ((passWord k s u).field k) k (fun h => (upPass k s u h).endHistory)
      (fun h => (upPass k s u h).down))
    (hm : AEMeasurable (bothPasses k s u) ((passWord k s u).field k)) : Two k s u := by
  have : IsProbabilityMeasure ((passWord k s u).field k) := N7_1F.isProb_word k _
  have h1 : ∀ᵐ h ∂(passWord k s u).field k, N7_3Fin.Regular (upPass k s u h) :=
    ae_regular hk hup (fun _ => rfl) (fun _ => rfl) (ae_of_all _ fun _ => hu)
  refine ⟨hup, hdn, hm, h1, ae_regular (s := s.opp) hk hdn (fun _ => rfl) (fun _ => rfl) ?_⟩
  filter_upwards [h1] with h hh
  obtain ⟨m, h3, h4⟩ := N7_3Fin.exists_end (p := upPass k s u h) hk hu hh
  exact N8_1Fin.flip_valid (N7_3Fin.end_at (p := upPass k s u h) hk hu hh h3 h4).1.2.2.2.2.2.2.1.1

/-- **Node 9.3**, uniform tightness under stationarity, from node 7.3. -/
theorem n9_3_of
    (h73 : ∀ (k : ℝ) (s : Side) (u : Wall), ordinary k → u.valid →
      let P := (passWord k s u).field k
      let A := upPass k s u
      Sampler sampleStage ∧ IsProbabilityMeasure P ∧
      (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
        (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
      Pass.fresh P k (fun _ => ()) A ∧
      Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
      ∀ M, Middle M →
        IsProbabilityMeasure (bufferedWalks k s u M) ∧
        (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W))
    (k : ℝ) (hk : ordinary k) (n : ℕ) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 →
        (∀ h ∈ Ioo 0 δ, μ.real (approaches x h) < ε) ∧
        μ.real {c | M < sideD c x} < ε := by
  obtain ⟨η, hη, H⟩ := tight_of hk (n := n) hB (half_pos hε)
    (fun s u hu => by
      obtain ⟨-, -, -, h4, h5, -⟩ := h73 k s u hk hu
      exact two_of hk hu h4 h5 (N8_1Fin.dbl_of (N8_1Fin.base_of h73 hk hu)).meas)
    (fun s u M hu hM => (h73 k s u hk hu).2.2.2.2.2 M hM)
  refine ⟨η, 48 / η, hη, by positivity, fun p hv hone hb μ hμ x hx => ?_⟩
  obtain ⟨hmid, hE⟩ := H p hv hone hb μ hμ
  have hx0 : 0 < |x| := abs_pos.2 hx
  have key : ∀ S : Set Curve, (∀ᵐ c ∂μ, c ∈ S → ¬ Disjoint c.trace (nearSet x (η * |x|))) →
      μ.real S < ε := by
    intro S hS
    have h1 : μ S ≤ ENNReal.ofReal (ε / 2) := (measure_mono_ae hS).trans (hE x hx)
    have h2 : μ.real S ≤ ε / 2 := by
      unfold Measure.real
      exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h1
    linarith
  refine ⟨fun h hh => key _ (ae_of_all _ fun c hc => ?_), key _ ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hc
    refine not_disjoint_iff.2 ⟨pt z, hz, z, ?_, rfl⟩
    exact Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hh.2.le hx0.le)
      (Metric.ball_subset_closedBall hz')
  · filter_upwards [hmid] with c hc hlt hd
    refine absurd (sideD_le hc.2.1 hc.1 hx hη fun z hz hz' => ?_) (not_le.2 hlt)
    exact disjoint_left.1 hd hz' ⟨z, Metric.ball_subset_closedBall hz, rfl⟩

end IGBlueprint.Lib.N9_3Fin
