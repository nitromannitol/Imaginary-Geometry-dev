import IGBlueprint.Lib.N65_3FinCvm
import IGBlueprint.Lib.N65_3FinLan
import IGBlueprint.Lib.N65_4FinJ2

/-!
# Node 65.3: one listed ray follows a copy of the chord into a point of the half-plane

`chord_ray`: if the chord of the copy `N` is in the open half-plane on `[s₀, T)` and its image in the chart of the fusion at the time `T` is in the open
half-plane, then one listed ray of the original field follows the image up to the time `T` (`stitch` for the germs of `chord_lists`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N64_4Fin (arr)
open IGBlueprint.Lib.N63_3Fin (nmap nrun)
open IGBlueprint.Lib.N63_1Fin (Cvd)
open IGBlueprint.Lib.N43_1Fin (ratW ratW_basis)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N47_2Fin.Pie (cds)
open IGBlueprint.Lib.N64_3Fin (outChart chartStep)
open IGBlueprint.Lib.N43_4Fin (ae_phys)

/-- The chart of a copy, read in the original half-plane. -/
def big (d : Fusion) (a : Arrival) (j : ℕ) : SphereMap := outChart d ∘ nmap a j

/-- The chart is good in the open half-plane and continuous up to the boundary. -/
structure BigOk (d : Fusion) (a : Arrival) (j : ℕ) : Prop where
  cont : ContinuousOn (big d a j) (closure half)
  inj : InjOn (big d a j) half
  maps : MapsTo (big d a j) half half

theorem big_ok {d : Fusion} (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : BigOk d a j := by
  obtain ⟨-, -, -, c4, c5, c6, -⟩ := chartStep d hC
  have r := N63_3Fin.nlyr_rdg S j
  have hm : MapsTo (nmap a j) half half := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := N63_3Fin.nmap_pt S j hz
    rw [h1]; exact ⟨_, h2, rfl⟩
  refine ⟨c4.comp (N63_3Fin.nmap_cont S j) (N63_3Fin.nmap_maps S j), c5.2.2.1.injOn.comp ?_ hm, (mapsTo_iff_image_subset.2 c6).comp hm⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
  exact congrArg pt (r.inj hz hw (congrArg value e))

/-- A listed ray follows the image of the copy `N` up to the time `T`. -/
def Tracks (d : Fusion) (a : Arrival) (t : Side) (N : ℕ) (s₀ T : ℝ) : Prop :=
  ∃ j, planeList j ∈ H ∧ ∃ p ∈ Ico s₀ T, ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc p T) ∧ StrictMonoOn σ (Icc p T) ∧
    ∀ r ∈ Icc p T, σ r ∈ (lray d t j).I ∧ pt ((lray d t j).pos (σ r)) = big d a N ((nrun a N).run r)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **A listed ray follows a copy of the chord into a point of the half-plane.** -/
theorem chord_ray (h35 : Open35_3) (h63 : N63_7Fin.Goal) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) : ∀ᵐ g ∂w.field K,
    let d := fusedAt K w g u
    let a := arr K (Fusion.side d) t (rootSigned K 0 (Fusion.unsigned d))
    Slit a.stem a.z a.x a.port a.seam → ∀ N ≤ a.turns, (nrun a N).Simple → ∀ s₀ T, 0 < s₀ → s₀ < T → T < 1 →
      (∀ r ∈ Ico s₀ T, (nrun a N).run r ∈ half) → (nrun a N).run T ∈ closure half → big d a N ((nrun a N).run T) ∈ half → Tracks d a t N s₀ T := by
  obtain ⟨n, hn, hn'⟩ := exists_list
  set z : ℕ → ℂ := fun i => planeList (n i) with hzd
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  have hzH : ∀ i, z i ∈ H := fun i => hn.1 (mem_range_self i)
  filter_upwards [ae_all_iff.2 fun j => chord_lists h35 h63 hK hw hu t hn (ratW_basis (points hWin)) j, N65_4Fin.rayStep K w hK hw z hn,
    N65_4Fin.out_ae w (N47_2Fin.Pie.rays_known hk hb hn t.θ), N51_1Fin.Krn.tgt_ae h35 hK hw hu] with g h1 h2 h3 h4
  intro d a S N hN hsim s₀ T hs₀ hsT hT1 hin hTc hT
  have B : BigOk d a N := big_ok (d := fusedAt K w g u) h4.ck S N
  have hf : ∀ i, N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) t.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) := fun i => (h2.good i t).1.1
  have hcov : Cvd (nrun a N) (big d a N) (cds (dual K) t.θ z (ratW (points hWin)) (originalField d)) := by
    have e : yr a N = nrun a N := ite_eq_left hN
    rw [← e]; exact h1 N
  set X := nrun a N with hX
  set G : ℝ → ℂ := fun r => value (big d a N (X.run r)) with hG
  set p := (s₀ + T) / 2 with hp
  have hhalf : ∀ r ∈ Icc p T, big d a N (X.run r) ∈ half := fun r hr => by
    rcases hr.2.lt_or_eq with h | h
    · exact B.maps (hin r ⟨by linarith [hr.1], h⟩)
    · rw [h]; exact hT
  have hcl : ∀ r ∈ Icc p T, X.run r ∈ closure half := fun r hr => by
    rcases hr.2.lt_or_eq with h | h
    · exact subset_closure (hin r ⟨by linarith [hr.1], h⟩)
    · rw [h]; exact hTc
  have hGc : ContinuousOn G (Icc p T) := fun r hr => by
    have c1 : ContinuousWithinAt (fun r => big d a N (X.run r)) (Icc p T) r :=
      (B.cont.comp (N17_2Window.continuous_run X).continuousOn hcl) r hr
    exact ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (half_pole (hhalf r hr))) c1
  have hGpt : ∀ r ∈ Icc p T, pt (G r) = big d a N (X.run r) := fun r hr => N59_1Fin.half_val (hhalf r hr)
  have hGH : G '' Icc p T ⊆ H := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨v, hv, e⟩ := hhalf r hr
    show value _ ∈ H
    rw [← e]; exact hv
  obtain ⟨i, σ, hσ, hσT⟩ := stitch (Y := fun i => Xr (dual K) t.θ (w.outerSteps K) (z i) (centeredOut (dual K) g))
    (A := fun i => Lv (dual K) t.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) (G := G) (s := p) (T := T)
    (fun i b hb a ha => N65_4Fin.lv_down hb ha) (fun i => (N43_2Fin.path_of_fine (hf i)).op) (fun i => N43_2Fin.locArc_of_fine (hf i))
    (fun i j => h2.keep i j t) (by linarith) hGc
    (fun i => N65_4Fin.good_stay (hzH i) (h2.good i t) (isCompact_Icc.image_of_continuousOn hGc) hGH) fun r hr => by
      obtain ⟨i, τ, h5, h6⟩ := cvd_germ hcov hsim hzH hf (fun q => ⟨q.1.1, h3.1 q⟩) hs₀.le hT1.le (t₀ := r) ⟨by linarith [hr.1], hr.2⟩
        (fun r hr => hin r ⟨hr.1.le, hr.2⟩) (B.cont.mono subset_closure) B.inj B.maps
      exact ⟨i, τ, h5, h6⟩
  refine ⟨n i, hzH i, p, ⟨by linarith, by linarith⟩, σ, hσ.cont, hσ.mono, fun r hr => ?_⟩
  have h7 : σ r ∈ Lv (dual K) t.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) := N65_4Fin.lv_down hσT (hσ.maps hr).2
  refine ⟨h7, ?_⟩
  have h8 : (lray d t (n i)).pos (σ r) = Xr (dual K) t.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) (σ r) := N43_1Fin.ray_pos_eq (hf i) h7
  rw [h8, hσ.pos r hr]
  exact hGpt r hr

end IGBlueprint.Lib.N65_3Fin
