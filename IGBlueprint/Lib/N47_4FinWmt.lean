import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N59_1FinInr
import IGBlueprint.Lib.N43_4FinPln

/-!
# Node 47.4, `MeetStep`

**`meetStep : MeetStep`**: for `8 ≤ K` the two walks of a candidate meet inside the disc only at the tip. Near each interior time a walk follows a ray of
the outward field (`N59_1Fin.walk_rides`), the left one at the angle `π/2`, the right one at `-π/2`. For `dual K ≤ 2` rays of opposite angles never
meet (`N43_4Fin.half_opp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N61_4Fin (Arm)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

variable {K : ℝ} {w : Word} {d : Candidate} {u : ℂ}

theorem dual_le_two (hK : 8 ≤ K) : dual K ≤ 2 := by
  unfold dual
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The walks of a candidate before they are placed in the disc. -/
theorem ae_arm (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) : ∀ᵐ g ∂w.field K, d.available K w g →
    (d.slit K w g).state.past.finish ∈ half ∧ (d.slit K w g).state.chart (pt 0) = (d.slit K w g).state.past.finish ∧
      ∀ s : Side, Arm (d.outward ∘ (d.slit K w g).state.chart) (d.walks K w g s) := by
  have hk := dual_flowing hK
  filter_upwards [slitStep K w d hK hw hd, slit_ae hK hw hd (slit_state hK hw hd), slit_ae hK hw hd (slit_path hK hw hd .left),
    slit_ae hK hw hd (slit_path hK hw hd .right)] with g h2 h4 h5 h6 ha
  have hl := live_of_available (K := K) (w := w) h4 ha
  have hS := h2 ha
  refine ⟨hS.tip, hS.geo.tip, fun s => ?_⟩
  have hP : N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) [foreverTurn s.θ s] (d.slit K w g).state.h := by
    cases s
    · exact h5 hl
    · exact h6 hl
  obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
  exact N61_4Fin.arm_of hS.geo (turn_frame hd.1 hd.2.1) (frame_pole hd.1 hd.2.1) a1 a2 a3 a4 (hS.off s)

/-- The rays of the two colours of the outward field never meet. -/
theorem ae_opp (hK : 8 ≤ K) (w : Word) {z : ℕ → ℂ} (hz : denseList hWin z) : ∀ᵐ g ∂w.field K, ∀ i j,
    ∀ s ∈ Lv (dual K) (Side.θ .left) (w.outerSteps K) (z i) (centeredOut (dual K) g),
    ∀ t ∈ Lv (dual K) (Side.θ .right) (w.outerSteps K) (z j) (centeredOut (dual K) g),
      Xr (dual K) (Side.θ .left) (w.outerSteps K) (z i) (centeredOut (dual K) g) s ≠
        Xr (dual K) (Side.θ .right) (w.outerSteps K) (z j) (centeredOut (dual K) g) t := by
  have hk := dual_flowing (show 4 < K by linarith)
  have h1 := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    N43_4Fin.half_opp (θ := Side.θ .right) hk (dual_le_two hK) (outerSteps_valid K w) (hz.1 (mem_range_self j)) (hz.1 (mem_range_self i))
  have e : Side.θ .right + π = Side.θ .left := by simp [Side.θ, Side.sign]; ring
  rw [e, ← N56_9Fin.out_law] at h1
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h1] with g h i j s hs t ht he
  exact h i j t ht s hs he.symm

/-- **`MeetStep`**: the two walks of a candidate meet inside the disc only at the tip. -/
theorem meetStep : MeetStep := by
  intro K w u d hK8 hw hu hd
  have hK : 4 < K := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, denseList hWin z :=
    N28_2Fin.exists_dense_seeds hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u hu hd.1 hd.2.1
  filter_upwards [ae_arm hK hw hd, N59_1Fin.walk_rides hK hw hz hd, ae_opp hK8 w hz] with g h1 h2 h3 ha
  obtain ⟨htip, hgeo, hA⟩ := h1 ha
  have hr := h2 ha
  set φ := d.outward ∘ (d.slit K w g).state.chart with hφ
  have e0 : ∀ x, d.chart K w u g x = roundOut u (φ x) := fun x => by
    show roundIn _ _ = roundIn _ (exchange (exchange _))
    rw [N3_2.exchange_exchange]
  have hfront : ∀ s, d.front K w g s = (d.walks K w g s).map φ := fun s => rfl
  have hbank : ∀ s, d.banks K w u g s = (d.front K w g s).map (roundOut u) := fun s => by
    rw [hfront, N17_2Chart.map_map compact_chalf compact_chalf (hA s).sub (hA s).cont (hA s).maps (N61_4Fin.cont_out hu),
      show roundOut u ∘ φ = d.chart K w u g from funext fun x => (e0 x).symm]
    rfl
  have hsub : ∀ s, (d.front K w g s).trace ⊆ closure half := fun s => by
    rw [hfront, N19_2.trace_map_eq (hA s).sub (hA s).cont]; exact ((hA s).maps.mono_left (hA s).sub).image_subset
  have htr : ∀ s, (d.banks K w u g s).trace = roundOut u '' (d.front K w g s).trace := fun s => by
    rw [hbank]; exact N19_2.trace_map_eq (hsub s) (N61_4Fin.cont_out hu)
  have hst : ∀ s, (d.front K w g s).start = φ (pt 0) := fun s => by
    rw [hfront, (N7_3Fin.map_facts (hA s).sub (hA s).cont).1, (hA s).start]
  have htp : roundOut u (φ (pt 0)) = d.tip K w u g := by
    rw [← e0]; show d.place u ((d.slit K w g).state.chart (pt 0)) = _; rw [hgeo]; rfl
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨⟨hq1, hq2⟩, hqd⟩
    have hq1' : q ∈ (d.banks K w u g .left).trace := hq1
    have hq2' : q ∈ (d.banks K w u g .right).trace := hq2
    rw [htr] at hq1' hq2'
    obtain ⟨x, ⟨s, hs, rfl⟩, hx⟩ := hq1'
    obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := hq2'
    have hxy : (d.front K w g .left).run s = (d.front K w g .right).run t :=
      N61_4Fin.inj_out hu (hsub _ ⟨s, hs, rfl⟩) (hsub _ ⟨t, ht, rfl⟩) (hx.trans hy.symm)
    have hin : (d.front K w g .left).run s ∈ half := by
      obtain ⟨y, hy, e⟩ := (bijOn_roundIn hu).surjOn hqd
      have hy' : exchange y ∈ half := turn_exchange.maps hy
      have h4 : roundOut u (exchange y) = q := by
        show roundIn u (exchange (exchange y)) = q; rw [N3_2.exchange_exchange]; exact e
      exact N61_4Fin.inj_out hu (hsub _ ⟨s, hs, rfl⟩) (subset_closure hy') (hx.trans h4.symm) ▸ hy'
    have hfi : ∀ e, (d.front K w g e).run 1 ∉ half := fun e h => by
      have h4 : (d.front K w g e).finish = pole := by
        rw [hfront, (N7_3Fin.map_facts (hA e).sub (hA e).cont).2.1, (hA e).finish, (hA e).pol]
      exact pole_not_half (h4 ▸ h)
    show q = d.tip K w u g
    by_cases hs0 : s = 0
    · rw [← hx, hs0, ← htp, ← hst .left]; rfl
    by_cases ht0 : t = 0
    · rw [← hy, ht0, ← htp, ← hst .right]; rfl
    exfalso
    have hs1 : s ≠ 1 := fun h => hfi .left (h ▸ hin)
    have ht1 : t ≠ 1 := fun h => hfi .right (h ▸ hxy ▸ hin)
    obtain ⟨i, τ, hτ, g1⟩ := (hr .left).2 s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ hin
    obtain ⟨j, τ', hτ', g2⟩ := (hr .right).2 t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ (hxy ▸ hin)
    exact h3 i j τ hτ τ' hτ' (g1.pos.trans ((congrArg value hxy).trans g2.pos.symm))
  · rintro _ rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show _ ∈ (d.banks K w u g .left).trace
      rw [htr, ← htp, ← hst .left]
      exact mem_image_of_mem _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · show _ ∈ (d.banks K w u g .right).trace
      rw [htr, ← htp, ← hst .right]
      exact mem_image_of_mem _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact hPb.mapsTo htip

end IGBlueprint.Lib.N47_4Fin
