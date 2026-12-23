import IGBlueprint.Lib.N27_1Q10Disc

/-!
# Node 27.1, piece Q10: trials at a constant time, from the disc to every background

`fixed_of_disc`: if the trials at a constant time exist for the standard families over the zero boundary field
of a disc, they exist for every ordinary family over every background, the plane included. Up to `q` the
receiver stays in one of countably many windows, its visit lies in one of countably many small discs, and all
but finitely many helpers start in this disc; `in_disc` treats each choice.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (FixedDisc)
open IGBlueprint.Lib.N28_2Fin (Fine)

namespace IGBlueprint.Lib.N27_1Q10

/-- A small closed disc with a centre from a dense sequence. -/
theorem exists_disc {G : Set ℂ} (hG : IsOpen G) {v : ℂ} (hv : v ∈ G) : ∃ m l : ℕ,
    v ∈ ball (TopologicalSpace.denseSeq ℂ m) (1 / ((l : ℝ) + 1)) ∧
      closedBall (TopologicalSpace.denseSeq ℂ m) (1 / ((l : ℝ) + 1)) ⊆ G := by
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG v hv
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt v (Nat.one_div_pos_of_nat (n := l))
  refine ⟨m, l, hm, fun w hw => hεG ?_⟩
  have h1 := dist_triangle_right w v (TopologicalSpace.denseSeq ℂ m)
  have h2 := mem_closedBall.1 hw
  exact mem_ball.2 (by linarith)

/-- **The trials at a constant time in every background**, once they exist in the discs. -/
theorem fixed_of_disc {k : ℝ} (hk : flowing k) (h : FixedDisc k) : N27_1Q1.FixedTrials k := by
  intro Ω _ b P z θ f γ hf q s i e V a hR
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hs := hf.2.2.2.2.1 0
  obtain ⟨W, hW⟩ := N25_1Fin.exists_wins hs.1
  have h1 : ∀ᵐ x ∂P, ∀ (n m l N : ℕ)
      (_ : closedBall (TopologicalSpace.denseSeq ℂ m) (1 / ((l : ℝ) + 1)) ⊆ points b.U),
      q < (Ray.stop V (W n) (γ x 0)).exitTime (W n) →
      (a x 0).pos (s x) ∈ ball (TopologicalSpace.denseSeq ℂ m) (1 / ((l : ℝ) + 1)) →
      (∀ j, z (i x (j + N)) ∈ ball (TopologicalSpace.denseSeq ℂ m) (1 / ((l : ℝ) + 1))) → s x < q →
      (a x 0).isolatedIn ((a x 0).I ∩ Iic q) (s x) → (a x 0).pos (s x) ≠ z 0 → Function.Injective (z ∘ i x) →
      (∀ n, i x n ≠ 0) → (a x 0).approaching (s x) e (z ∘ i x) →
      ∀ O ∈ 𝓝 ((a x 0).pos (s x)), ∃ᶠ n in atTop, (a x 0).trial (a x (i x n)) k e q O :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun l => ae_all_iff.2 fun N =>
      ae_all_iff.2 fun hB => in_disc h hk hf hR (hW.zero n) (hW.conn n) (hW.cpt n) (hW.sub n)
        Nat.one_div_pos_of_nat hB N
  filter_upwards [h1, ae_rg1 hp hf.2.1 hs, N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp
    (show (Seed.flow k 0 0).q < 4 from hk.2) hf.2.1 hs] with x x1 x2 x3
  intro hlive hsq hiso hne hinj hi0 happ
  obtain ⟨n, hn⟩ := N27_3K8.exists_window x2 x3 hW hlive
  have hpos : (a x 0).pos (s x) ∈ points b.U := by
    obtain ⟨c, hc⟩ := hiso.2.1.1
    have h2 : (a x 0).pos (s x) = N25_6Fin.posAt V (γ x 0) (s x) + z 0 := x3.pos_eq ⟨c, hc⟩
    rw [h2, (x3.walks.read hc).2]
    exact N25_1Fin.mem_around.1 (x3.walks.inside c _ hc)
  obtain ⟨m, l, hm, hB⟩ := exists_disc b.U.isOpen hpos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (happ.1.eventually (isOpen_ball.mem_nhds hm))
  exact x1 n m l N hB hn hm (fun j => hN (j + N) (Nat.le_add_left N j)) hsq hiso hne hinj hi0 happ

end IGBlueprint.Lib.N27_1Q10
