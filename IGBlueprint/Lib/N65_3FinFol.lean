import IGBlueprint.Lib.N65_3FinRid
import IGBlueprint.Lib.N65_3FinClk
import IGBlueprint.Lib.N65_3FinSyn
import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N64_4FinKno
import IGBlueprint.Lib.N62_2FinTl

/-!
# Node 65.3: a listed ray along the stem

`list_joins`: at each live time of the ray from the image of the target a listed ray has the same germ (`rayStep` of 65.4 for the list with this
point added). `stem_follows`: a listed ray follows the image of the stem into the landing point and through it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N64_3Fin (chartStep outChart neg_inv_H)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N64_4Fin (arr reg_ae slit_ae lift_ae)

local notation "I" => unitInterval

/-- **A listed ray joins the ray from the image of the target**, at each live time. -/
theorem list_joins {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, ∀ s : Side,
    N28_2Fin.Fine (around hWin (-u⁻¹)) (halfRay (dual K) s.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)) ∧
    ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g),
      ∃ j, planeList j ∈ H ∧ ∃ τ', (lray (fusedAt K w g u) s j).localArc τ' ∧ ∃ ε > 0, ∃ ω : ℝ → ℝ, ω τ = τ' ∧
        ContinuousOn ω (Icc (τ - ε) (τ + ε)) ∧ StrictMonoOn ω (Icc (τ - ε) (τ + ε)) ∧ ∀ r ∈ Icc (τ - ε) (τ + ε), ω r ∈ (lray (fusedAt K w g u) s j).I ∧
          (lray (fusedAt K w g u) s j).pos (ω r) = Xr (dual K) s.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) r := by
  obtain ⟨n, hn, -⟩ := exists_list
  let z : ℕ → ℂ := fun i => Nat.casesOn i (-u⁻¹) fun i => planeList (n i)
  have hz : denseList hWin z := by
    refine ⟨?_, hn.2.trans (closure_mono ?_)⟩
    · rintro _ ⟨i, rfl⟩
      cases i with
      | zero => exact N7_3Fin.points_hWin ▸ neg_inv_H hu
      | succ i => exact hn.1 (mem_range_self i)
    · rintro _ ⟨i, rfl⟩; exact ⟨i + 1, rfl⟩
  filter_upwards [N65_4Fin.rayStep K w hK hw z hz] with g hg s
  have hf0 := (hg.good 0 s).1.1
  refine ⟨hf0, fun τ hτ => ?_⟩
  have hne : Xr (dual K) s.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) τ ≠ -u⁻¹ := fun e => by
    have h1 : N25_6Fin.posAt (around hWin (-u⁻¹)) (halfRay (dual K) s.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)) τ + -u⁻¹ = -u⁻¹ := e
    exact hf0.ne_zero hτ (add_eq_right.1 h1)
  obtain ⟨j, hj, τ', hτ', -, ε, hε, ω, h1, h2⟩ := hg.short 0 s τ hτ _ (isOpen_ne.mem_nhds hne)
  cases j with
  | zero => exact absurd rfl hj
  | succ j =>
    have hf := (hg.good (j + 1) s).1.1
    have hL : ∀ᶠ r in 𝓝 τ, ω r ∈ Lv (dual K) s.θ (w.outerSteps K) (planeList (n j)) (centeredOut (dual K) g) := by
      have hc : ContinuousAt ω τ := h2.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      exact hc.eventually ((N43_2Fin.path_of_fine hf).op.mem_nhds (h1 ▸ hτ'))
    obtain ⟨δ, hδ, hL⟩ := Metric.eventually_nhds_iff.1 hL
    have hm : ∀ r ∈ Icc (τ - min ε (δ / 2)) (τ + min ε (δ / 2)), ω r ∈ Lv (dual K) s.θ (w.outerSteps K) (planeList (n j)) (centeredOut (dual K) g) := fun r hr =>
      hL (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right ε (δ / 2)])
    have hs : Icc (τ - min ε (δ / 2)) (τ + min ε (δ / 2)) ⊆ Icc (τ - ε) (τ + ε) :=
      Icc_subset_Icc (by linarith [min_le_left ε (δ / 2)]) (by linarith [min_le_left ε (δ / 2)])
    refine ⟨n j, N7_3Fin.points_hWin ▸ hn.1 (mem_range_self j), τ', (N28_2Fin.Fine.isPath (p := .flow (dual K) 0 0) (θ := s.θ) (j := 0) hf).arc τ' hτ',
      min ε (δ / 2), lt_min hε (by linarith), ω, h1, h2.cont.mono hs, h2.mono.mono hs, fun r hr => ⟨hm r hr, ?_⟩⟩
    exact (N43_1Fin.ray_pos_eq hf (hm r hr)).trans (h2.pos r (hs hr))

/-- A listed ray follows the image of the stem into the landing point. -/
def Follows (d : Fusion) (a : Arrival) (s : Side) : Prop :=
  ∃ j, planeList j ∈ H ∧ ∃ η ∈ Ioo (0:ℝ) 1, ∃ ω : ℝ → ℝ, ContinuousOn ω (Icc (1 - η) 1) ∧ StrictMonoOn ω (Icc (1 - η) 1) ∧
    (lray d s j).localArc (ω 1) ∧ ∀ t ∈ Icc (1 - η) 1, ω t ∈ (lray d s j).I ∧ pt ((lray d s j).pos (ω t)) = outChart d (a.stem.run t)

/-- **A listed ray follows the image of the stem into the landing point.** -/
theorem stem_follows (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h60 : N60_1Fin.Statement) (h63 : N63_7Fin.Goal) {K : ℝ} {w : Word} {u : ℂ}
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (t : Side) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      Follows d (arr K (Fusion.side d) t (rootSigned K 0 (Fusion.unsigned d))) t := by
  have h1 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => N62_7Fin.Slit (arr K s t (rootSigned K 0 h)).stem (arr K s t (rootSigned K 0 h)).z
      (arr K s t (rootSigned K 0 h)).x (arr K s t (rootSigned K 0 h)).port (arr K s t (rootSigned K 0 h)).seam ∧
      ∃ T, N62_7Fin.LogLift (arr K s t (rootSigned K 0 h)).z (arr K s t (rootSigned K 0 h)).stem T) fun s => by
    filter_upwards [to_signed hK s (slit_ae h63 hK s t), to_signed hK s (lift_ae h63 hK s t)] with h a1 a2 using ⟨a1, a2⟩
  filter_upwards [h1, stem_rides h35 h57 h60 h63 hK hw hu t, list_joins hK hw hu, N51_1Fin.Krn.tgt_ae h35 hK hw hu] with g ⟨S, T, hT⟩ hr hl ht
  intro d
  obtain ⟨hf, hj⟩ := hl t
  obtain ⟨r1, r2, i, r3⟩ := hr
  obtain ⟨-, -, -, c4, c5, -⟩ := chartStep d ht.ck
  set a := arr K (Fusion.side d) t (rootSigned K 0 (Fusion.unsigned d)) with ha
  set X := Xr (dual K) t.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) with hX
  have hcl : ∀ r ∈ I, a.stem.run r ∈ closure half := fun r hr => r1 ⟨r, hr, rfl⟩
  have hfc : ContinuousOn (outChart d ∘ a.stem.run) I := c4.comp (N17_2Window.continuous_run _).continuousOn hcl
  have hnc : ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → ∃ c ∈ Icc p q, outChart d (a.stem.run c) ≠ outChart d (a.stem.run p) := fun p q hp hpq hq => by
    obtain ⟨q', h1, h2⟩ := exists_between hpq
    obtain ⟨c, hc, hn⟩ := stem_nc hT p q' hp h1 (h2.le.trans hq)
    exact ⟨c, ⟨hc.1, hc.2.trans h2.le⟩, fun e => hn (c5.2.2.1.injOn (S.run_half ⟨hp.trans hc.1, (hc.2.trans_lt h2).trans_le hq⟩)
      (S.run_half ⟨hp, hpq.trans_le hq⟩) e)⟩
  -- the clock of the image of the stem
  obtain ⟨ψ, hψ⟩ := exists_clocked hfc
  have hψs := hψ.strict hnc
  have hψr : ∀ r ∈ I, (a.stem.map (outChart d)).run (ψ r) = outChart d (a.stem.run r) := hψ.run
  obtain ⟨hβ, e1⟩ := N43_2Fin.trk_fine hf i
  have hLv : ∀ r ≤ Ray.endTime (around hWin (-u⁻¹)) (halfRay (dual K) t.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)) i,
      r ∈ Lv (dual K) t.θ (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g) := fun r hr => ⟨i, hr⟩
  rw [e1] at r3
  obtain ⟨μ, m1, m2, m3⟩ := prefix_ride hβ (fun p q hpq hq => by
      obtain ⟨δ, hδ, -, hinj⟩ := N43_2Fin.locArc_of_fine hf p (hLv p (hpq.le.trans hq))
      refine ⟨min q (p + δ), ⟨le_min hpq.le (by linarith), min_le_left _ _⟩, fun e => ?_⟩
      have h3 : p < min q (p + δ) := lt_min hpq (by linarith)
      exact h3.ne' (hinj ⟨by linarith, min_le_right _ _⟩ ⟨by linarith, by linarith⟩ e)) r3 (by
    obtain ⟨c, hc, hn⟩ := hnc 0 1 le_rfl one_pos le_rfl
    exact ⟨ψ c, hψ.maps hc, by rw [hψr c hc, ← hψ.zero, hψr 0 ⟨le_rfl, zero_le_one⟩]; exact hn⟩)
  have h11 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨j, hjH, τ', l1, ε, hε, ω, o1, o2, o3, o4⟩ := hj (μ 1) (hLv _ (m3 1 h11).1.le)
  -- times near the end
  have hψp : ∀ r ∈ Ioc (0:ℝ) 1, ψ r ∈ Ioc (0:ℝ) 1 := fun r hr => ⟨by
    rw [← hψ.zero]; exact hψs ⟨le_rfl, zero_le_one⟩ (Ioc_subset_Icc_self hr) hr.1, (hψ.maps (Ioc_subset_Icc_self hr)).2⟩
  have hc : ContinuousOn (μ ∘ ψ) (Ioc 0 1) := m1.comp (hψ.cont.mono Ioc_subset_Icc_self) hψp
  have hm : StrictMonoOn (μ ∘ ψ) (Ioc 0 1) := m2.comp (hψs.mono Ioc_subset_Icc_self) hψp
  have h1' : (μ ∘ ψ) 1 = μ 1 := congrArg μ hψ.one
  obtain ⟨δ, hδ, h5⟩ := Metric.continuousWithinAt_iff.1 (hc 1 h11) ε hε
  set η := min (δ / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hsub : Icc (1 - η) 1 ⊆ Ioc (0:ℝ) 1 := fun r hr => ⟨by linarith [hr.1], hr.2⟩
  have hmap : MapsTo (μ ∘ ψ) (Icc (1 - η) 1) (Icc (μ 1 - ε) (μ 1 + ε)) := fun r hr => by
    have h6 := h5 (hsub hr) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_left (δ / 2) (1 / 2)])
    rw [h1', Real.dist_eq, abs_lt] at h6
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
  refine ⟨j, hjH, η, ⟨hη0, by linarith⟩, ω ∘ μ ∘ ψ, o2.comp (hc.mono hsub) hmap, o3.comp (hm.mono hsub) hmap, ?_, fun r hr => ?_⟩
  · show (lray d t j).localArc (ω ((μ ∘ ψ) 1))
    rw [h1', o1]; exact l1
  · obtain ⟨p1, p2⟩ := o4 _ (hmap hr)
    refine ⟨p1, ?_⟩
    show pt ((lray d t j).pos (ω ((μ ∘ ψ) r))) = _
    rw [p2, ← hψr r (Ioc_subset_Icc_self (hsub hr)), (m3 _ (hψp r (hsub hr))).2]; rfl

end IGBlueprint.Lib.N65_3Fin
