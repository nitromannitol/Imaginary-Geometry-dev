import IGBlueprint.Lib.N65_3FinWco
import IGBlueprint.Lib.N65_4FinK1
import IGBlueprint.Lib.N65_4FinK3

/-!
# Node 65.3: `WallStep`

`wall_ray` (deterministic): the arm of a late comparison is the front of the comparison seen from outside, and the front rides on the listed rays (59.1, step 2). So near the real
point of the wall the chart of the cut carries the reals along a listed ray. `wallStep`: `WallStep` from the inputs of 65.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_3Fin (arm)
open IGBlueprint.Lib.N47_2Fin (exists_seen)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N65_4Fin (Facts Split Two)
open IGBlueprint.Fusion (parentArm)
open IGBlueprint.Lib.N63_7Fin (Fo)

/-- **A listed ray along the wall** (deterministic). -/
theorem wall_ray {d : Fusion} {c : OneCut} {c₀ : Candidate} {n : ℕ → ℕ} (hcu : N49_1Fin.Cu c)
    (hn : ∀ j, planeList (n j) ∈ H)
    (hfs : (c₀.front d.K d.w d.g (Fusion.side d)).Simple)
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, (c₀.front d.K d.w d.g (Fusion.side d)).run t ∈ half → ∃ i, ∃ τ ∈ Lv (dual d.K) (Fusion.side d).θ (d.w.outerSteps d.K) (planeList (n i)) (centeredOut (dual d.K) d.g),
      Germ (fun x => value ((c₀.front d.K d.w d.g (Fusion.side d)).run x)) (Xr (dual d.K) (Fusion.side d).θ (d.w.outerSteps d.K) (planeList (n i)) (centeredOut (dual d.K) d.g)) t τ)
    (hf : ∀ j, N28_2Fin.Fine (around hWin (planeList (n j))) (halfRay (dual d.K) (Fusion.side d).θ (d.w.outerSteps d.K) (planeList (n j)) (centeredOut (dual d.K) d.g)))
    {y ε : ℝ} (hε : 0 < ε) (hR : N60_3Fin.Runs (arm d c₀ (Fusion.side d)) (Fusion.side d) (cch c) (Ioo (y - ε) (y + ε))) (hin : Fo c (realPt y) ∈ half) :
    ∃ i, planeList i ∈ H ∧ WallFor d c y i := by
  set σ := Fusion.side d with hσ
  set F := c₀.front d.K d.w d.g σ with hF
  have hE := N47_2Fin.turn_exchange
  obtain ⟨ρ, hρ⟩ := exists_seen (c := F) (Φ := exchange) hE.cont.continuousOn hE.inj.injOn
  obtain ⟨τ, h1, h2⟩ := hR
  have hex : ∀ x ∈ Ioo (y - ε) (y + ε), ∃ v ∈ Ioo (0 : ℝ) 1, ρ v = τ x := fun x hx => by
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc zero_le_one hρ.cont.continuousOn (show τ x ∈ Icc (ρ 0) (ρ 1) by
      rw [hρ.zero, hρ.one]; exact Ioo_subset_Icc_self (h1 x hx).1)
    refine ⟨v, ⟨hv.1.lt_of_ne fun e' => ?_, hv.2.lt_of_ne fun e' => ?_⟩, e⟩
    · rw [← e', hρ.zero] at e; exact absurd (h1 x hx).1.1 (by rw [← e]; exact lt_irrefl _)
    · rw [e', hρ.one] at e; exact absurd (h1 x hx).1.2 (by rw [← e]; exact lt_irrefl _)
  choose! v hv hve using hex
  have hrun : ∀ x ∈ Ioo (y - ε) (y + ε), F.run (v x) = Fo c (realPt x) := fun x hx => by
    have h3 := hρ.run (v x) (Ioo_subset_Icc_self (hv x hx))
    rw [hve x hx] at h3
    have h4 : (arm d c₀ σ).run (τ x) = exchange (F.run (v x)) := h3
    rw [Fo_cch, ← (h1 x hx).2, h4, N3_2.exchange_exchange]
  have hFc : ContinuousOn (fun x : ℝ => Fo c (realPt x)) (Ioo (y - ε) (y + ε)) :=
    hE.cont.comp_continuousOn ((cch_ext hcu).2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun x _ => N9_8.realPt_mem_closure_half x)
  have hvc : ContinuousOn v (Ioo (y - ε) (y + ε)) := N60_1Fin.time_cont hfs hFc fun x hx => ⟨Ioo_subset_Icc_self (hv x hx), hrun x hx⟩
  have hvm : ∀ a ∈ Ioo (y - ε) (y + ε), ∀ b ∈ Ioo (y - ε) (y + ε), τ a < τ b → v a < v b := fun a ha b hb h =>
    (hρ.mono.lt_iff_lt (Ioo_subset_Icc_self (hv a ha)) (Ioo_subset_Icc_self (hv b hb))).1 (by rw [hve a ha, hve b hb]; exact h)
  have hy : y ∈ Ioo (y - ε) (y + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨j, τ₀, hτ₀, η, hη, μ, hμ, hfol⟩ := hr (v y) (hv y hy) (by rw [hrun y hy]; exact hin)
  have hloc : (lray d σ (n j)).localArc τ₀ := (N28_2Fin.Fine.isPath (p := .flow (dual d.K) 0 0) (θ := σ.θ) (j := 0) (hf j)).arc τ₀ hτ₀
  have hN : Ioo (y - ε) (y + ε) ∈ 𝓝 y := Ioo_mem_nhds hy.1 hy.2
  have hvy : ContinuousAt v y := hvc.continuousAt hN
  have k1 : ∀ᶠ x in 𝓝 y, v x ∈ Icc (v y - η) (v y + η) := hvy.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have k2 : ∀ᶠ x in 𝓝 y, Fo c (realPt x) ∈ half := (hFc.continuousAt hN).eventually (N17_2Far.isOpen_half.mem_nhds hin)
  have k3 : ∀ᶠ x in 𝓝 y, μ (v x) ∈ (lray d σ (n j)).I := by
    obtain ⟨δ, hδ, hI, -⟩ := hloc
    have h5 : ContinuousAt μ (v y) := hfol.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have h6 : Tendsto (fun x => μ (v x)) (𝓝 y) (𝓝 τ₀) := hμ ▸ h5.tendsto.comp hvy
    exact (h6.eventually (Icc_mem_nhds (by linarith) (by linarith))).mono fun z hz => hI hz
  obtain ⟨δ, hδ, h7⟩ := Metric.eventually_nhds_iff_ball.1 (k1.and (k2.and (Filter.inter_mem hN k3)))
  rw [Real.ball_eq_Ioo] at h7
  refine ⟨n j, hn j, δ, hδ, fun x => μ (v x), by simp only [hμ]; exact hloc, hfol.cont.comp (hvc.mono fun x hx => (h7 x hx).2.2.1) fun x hx => (h7 x hx).1,
    fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · have h8 := h2 (h7 a ha).2.2.1 (h7 b hb).2.2.1 hab
    have h9 : ∀ a ∈ Ioo (y - δ) (y + δ), ∀ b ∈ Ioo (y - δ) (y + δ), τ a < τ b → μ (v a) < μ (v b) := fun a ha b hb h =>
      hfol.mono (h7 a ha).1 (h7 b hb).1 (hvm a (h7 a ha).2.2.1 b (h7 b hb).2.2.1 h)
    have m1 := h9 a ha b hb
    have m2 := h9 b hb a ha
    show (Fusion.side d).opp.sign * μ (v a) < (Fusion.side d).opp.sign * μ (v b)
    rw [← hσ]
    clear_value σ
    cases σ <;> simp only [Side.opp, Side.sign] at h8 ⊢
    · have := m1 (by linarith); linarith
    · have := m2 (by linarith); linarith
  · obtain ⟨q1, q2, q3, q4⟩ := h7 x hx
    have h8 : (lray d σ (n j)).pos (μ (v x)) = Xr (dual d.K) σ.θ (d.w.outerSteps d.K) (planeList (n j)) (centeredOut (dual d.K) d.g) (μ (v x)) :=
      N43_1Fin.ray_pos_eq (hf j) q4
    show pt ((lray d σ (n j)).pos (μ (v x))) = _
    rw [h8, hfol.pos (v x) q1]
    show pt (value (F.run (v x))) = _
    rw [hrun x q3, N59_1Fin.half_val q2]

/-- **The wall in the chart of a late cut** (deterministic). -/
theorem wall_det {d : Fusion} {n : ℕ → ℕ} (hn : ∀ j, planeList (n j) ∈ H) (h2' : Two d)
    (hr : ∀ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g → ∀ s : Side, (c.front d.K d.w d.g s).Simple ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (c.front d.K d.w d.g s).run t ∈ half → ∃ i, ∃ τ ∈ Lv (dual d.K) s.θ (d.w.outerSteps d.K) (planeList (n i)) (centeredOut (dual d.K) d.g),
        Germ (fun x => value ((c.front d.K d.w d.g s).run x)) (Xr (dual d.K) s.θ (d.w.outerSteps d.K) (planeList (n i)) (centeredOut (dual d.K) d.g)) t τ)
    (hf : ∀ j, ∀ s : Side, N28_2Fin.Fine (around hWin (planeList (n j))) (halfRay (dual d.K) s.θ (d.w.outerSteps d.K) (planeList (n j)) (centeredOut (dual d.K) d.g)))
    (h3 : ∀ (s : Side) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 → ∃ T ∈ Ioo a b, (parentArm (N65_4Fin.low d) s).run T ∈ half) :
    ∃ t₀ < Fusion.time d, ∀ t > t₀, ∀ d' c O, Cutting d t d' c O → Facts d' → ∀ p q χ κ ψ, Split d (opc d) p q χ κ ψ → ∀ x y, Touch d d' c p x y →
      (parentArm d (opc d)).run p ∈ half → ∃ i, planeList i ∈ H ∧ WallFor d c y i := by
  obtain ⟨ξ, c1, c2, c3⟩ := lap_clock h2'.base.glue
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have m1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
  have hpos : 0 < ξ (-1) := (c3 _ m0).1.1.trans_lt (c2 m1 m0 (by norm_num))
  obtain ⟨c₀, t₁, W, hW⟩ := exists_wit h2'.base (θ := ξ (-1) / 2) ⟨by linarith, by linarith [(c3 _ m1).1.2]⟩
  refine ⟨t₁, hW.late.lt, fun t ht d' c O hC hd' p q χ κ ψ hS x y hT hin => ?_⟩
  have he : (Fusion.side d).orient (opc d) = .left := by
    show (Fusion.side d).orient (Fusion.side d).opp = _
    cases Fusion.side d <;> rfl
  obtain rfl := last_time hS h2' he
  obtain ⟨ε, hε, hR⟩ := wall_side h2' (h3 (opc d)) c1 c2 c3 hW hC ht hd' hS hT hin
  obtain ⟨hs1, hs2⟩ := hr c₀ hW.mem (by obtain ⟨h4, -⟩ := hW.rep; exact h4) (Fusion.side d)
  refine wall_ray hC.cu hn hs1 hs2 (fun j => hf j _) hε hR ?_
  obtain ⟨a, b, a', b', ζ, hζ, hx, hxp⟩ := hT.clk
  rw [← hT.real, ← hζ.run x (Ioo_subset_Icc_self hx), hxp]; exact hin

/-- **`WallStep`**, from the inputs of 65.3 (35.3, 47.2, the first clause of 50.2, 63.7). -/
theorem wallStep (hi : N66_3Fin.Inp) : WallStep := by
  intro K w u hK hw hu
  have hL := N65_4Fin.lowStep hi.h35
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae hi.h47 hK hw hu
  obtain ⟨n, hn, -⟩ := exists_list
  have hfine : ∀ᵐ g ∂w.field K, ∀ j, ∀ s : Side, N28_2Fin.Fine (around hWin (planeList (n j)))
      (halfRay (dual K) s.θ (w.outerSteps K) (planeList (n j)) (centeredOut (dual K) g)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    refine ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable (f := centeredOut (dual K))
      (p := fun g => N28_2Fin.Fine (around hWin (planeList (n i))) (halfRay (dual K) s.θ (w.outerSteps K) (planeList (n i)) g)) ?_
    rw [N56_9Fin.out_law]
    exact N43_2Fin.ae_fine_half (N47_2Fin.dual_flowing hK.1) (N47_2Fin.outerSteps_valid K w) (hn.1 (mem_range_self i))
  have hleave := hL K w u hK hw hu (fun s' g => ∀ (s : Side) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
    ∃ T ∈ Ioo a b, (parentArm (fusedAt K (s'.rootWord K) g Complex.I) s).run T ∈ half) (N65_4Fin.leaveStep hi K hK)
  filter_upwards [(ae_ball_iff hfam.1).2 fun c hc => N59_1Fin.walk_rides hK.1 hw hn (hfam.2.1 c hc), hfine, N65_4Fin.two_ae hi hL hK hw hu, hleave] with g hr hf h2 h3
  exact wall_det (d := fusedAt K w g u) (fun j => N7_3Fin.points_hWin ▸ hn.1 (mem_range_self j)) h2 hr hf h3

end IGBlueprint.Lib.N65_3Fin
