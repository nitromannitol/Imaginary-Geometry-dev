import IGBlueprint.Lib.N40_4FinBkr

/-!
# Node 40.4: the mean of the residual at the sides of the run, assembled

`bank_run`: at every point of the circle whose neighbourhood in the disk is mapped by the chart of the run at `q` into the
domain left by the walls and the run, the mean of the residual field and the harmonic function of the word of the run at `q`
have the same boundary values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

variable {p : Seed} {K θ : ℝ} {u : StrictPlan}

/-- The chart of the exterior in the coordinate of the cover. -/
theorem chart_cover {e : PlaneRay} (hg : e.generated) (t : ℝ) {v : ℂ} (hv : v ∈ H) :
    localCoord (e.inv t) (Complex.exp (Complex.I * v)) = Complex.exp (Psi e t v) := by
  show value (e.inv t (pt _)) = _
  rw [inv_exp hg (vis_of_pos hg t hv)]
  exact N21_3.value_pt _

/-- The difference of the mean `J` of the plane field and the mean of the word `w`, in the chart of the ray at `q`. -/
def gapJ (e : PlaneRay) (p : Seed) (q c : ℝ) (w : CircleWord) (J : ℂ → ℝ) (v : ℂ) : ℝ :=
  J (Complex.exp (Psi e q v)) + c - e.chartTerm p q (Complex.exp (Psi e q v)) - w.harmonic p.q p.C (Complex.exp (Complex.I * v))

/-- The mean of the residual field has the boundary values of the word of the run at `q`. -/
def RunBank (u : StrictPlan) (p : Seed) (q : ℝ) (J : ℂ → ℝ) (x : WPField p.r) : Prop :=
  let c := run u p (sectorField p x)
  c.done = false → (∀ i ∈ c.stages, i.2 < q) → ∀ φ ρ : ℝ, 0 < ρ →
    (∀ v ∈ H ∩ ball (φ : ℂ) ρ, Complex.exp (Psi c.e q v) ∈ offRun u p q x) →
    Tendsto (gapJ c.e p q (c.angle * p.σ) (c.marks q) J) (𝓝[H] (φ : ℂ)) (𝓝 0)

/-- **The mean at the sides of the run.** -/
theorem bank_run (hp : p.sector K) (hu : u.valid) {q : ℚ} {D : WPField p.r → PlaneField} (R : RunRes u p q D) :
    ∀ᵐ x ∂wpField p.r, RunBank u p q (hvalue (sectorField p x - D x)) x := by
  obtain ⟨κ, hκ, W, hW⟩ := disk_at hp hu q
  have hWk (k : κ) : ∀ᵐ x ∂wpField p.r, x ∈ (W k).E → AtOk u p q (W k) x := hW.mono fun x hx hk => hx.2 k hk
  have key : ∀ᵐ x ∂wpField p.r, ∀ (k : κ) (a ρ : ℚ), 0 < ρ → ρ ≤ 1 → x ∈ (W k).E →
      MapsTo (arc a) (halfDisk ρ) (pre (run u p (sectorField p x)).e q (offRun u p q x)) →
      ∀ v ∈ Ioo (0 : ℝ) ρ, oddAcross v (hvalue (rsd p ((W k).Y x) - DD u p q D x) ∘ arc a) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun a => ae_all_iff.2 fun ρ => ?_
    by_cases h1 : 0 < ρ
    · by_cases h2 : ρ ≤ 1
      · filter_upwards [R.odd hp hu (W k) (hWk k) a (ρ := ρ) (by exact_mod_cast h1) (by exact_mod_cast h2)] with x hx _ _ using hx
      · exact ae_of_all _ fun x _ h3 => absurd h3 h2
    · exact ae_of_all _ fun x h3 => absurd h3 h1
  filter_upwards [hW, key, run_off hp hu, R.harm] with x h1 h2 ⟨b₁, b₂, h3⟩ ⟨M, h4, h5⟩ hd hs φ ρ hρ hmap
  set c := run u p (sectorField p x) with hc
  have hg := (h3 q).hr.gen
  obtain ⟨k, hk⟩ := h1.1 hd hs
  obtain ⟨-, -, a₀, k7, k8⟩ := h1.2 k hk
  obtain ⟨m1, m2⟩ := disk_diff hg (h3 q).isOpen h4 h5 k7 k8
  change Represents (_ - DD u p q D x) _ _ at m2
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn (show (0 : ℝ) < min ρ 1 / 2 by positivity)
  have hδ0' : (0 : ℝ) < δ := hδ0
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show φ - (δ : ℝ) / 2 < φ by linarith)
  have hδ1 : (δ : ℝ) < ρ / 2 := hδ.trans_le (by linarith [min_le_left ρ 1])
  have hδ2 : (δ : ℝ) < 1 := hδ.trans_le (by linarith [min_le_right ρ 1])
  have hpre : ∀ v ∈ H ∩ ball (φ : ℂ) ρ, Complex.exp (Complex.I * v) ∈ pre c.e q (offRun u p q x) := fun v hv => by
    refine ⟨?_, ?_⟩
    · rw [N21_2Fin.points_punctured]; exact ⟨exp_mem_D hv.1, Complex.exp_ne_zero _⟩
    · rw [mem_preimage, chart_cover hg _ hv.1]; exact hmap v hv
  have hm : MapsTo (arc a) (halfDisk δ) (pre c.e q (offRun u p q x)) := fun w hw => by
    refine hpre _ ⟨add_mem_H hw.1, ?_⟩
    have h6 := mem_ball_zero_iff.1 hw.2
    rw [mem_ball, dist_eq_norm]
    have h7 : ‖((a : ℝ) : ℂ) + w - φ‖ ≤ ‖w‖ + ‖((a - φ : ℝ) : ℂ)‖ := by
      rw [show ((a : ℝ) : ℂ) + w - φ = w + ((a - φ : ℝ) : ℂ) by push_cast; ring]
      exact norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at h7
    linarith
  have h6 := h2 k a δ (by exact_mod_cast hδ0') (by exact_mod_cast hδ2.le) hk hm
  obtain ⟨v₀, hu1, hu2⟩ := exists_between (show (δ : ℝ) / 2 < δ by linarith)
  have h7 := odd_lim (h6 v₀ ⟨by linarith, hu2⟩) (x := φ - a) (by rw [abs_of_pos (by linarith)]; linarith)
  have h8 : Tendsto (fun v : ℂ => v - ((a : ℝ) : ℂ)) (𝓝[H] (φ : ℂ)) (𝓝[H] ((φ - a : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [Complex.ofReal_sub]
      exact ((by fun_prop : Continuous fun v : ℂ => v - ((a : ℝ) : ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      show 0 < (v - ((a : ℝ) : ℂ)).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hv
  refine (h7.comp h8).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hρ))] with v hv hv2
  have h9 := hpre v ⟨hv, hv2⟩
  have h10 : arc a (v - ((a : ℝ) : ℂ)) = Complex.exp (Complex.I * v) := by
    unfold arc; rw [add_sub_cancel]
  show hvalue _ (arc a (v - ((a : ℝ) : ℂ))) = _
  rw [h10, N26_2.hvalue_eq (isOpen_pre hg q (h3 q).isOpen) inter_subset_left m1 m2 h9, chart_cover hg _ hv]
  unfold gapJ
  rw [N26_2.hvalue_eq (h3 q).isOpen (subset_univ _) h4 h5 (hmap v ⟨hv, hv2⟩)]

end IGBlueprint.Lib.N40_4Fin
