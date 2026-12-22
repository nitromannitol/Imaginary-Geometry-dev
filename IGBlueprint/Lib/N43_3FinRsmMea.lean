import IGBlueprint.Lib.N43_3FinRsmRun

/-!
# Node 43.3, `MeanStep`: the mean given the ray

`exists_mean`: the mean of 30.2 of the run, with its comparisons (`N30_2Fin.Compares`), is known from the ray alone, and
given the ray the field is the free field off the arc with this mean. The integer of 30.5 plays no part in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rsm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N30_5Fin (esc)
open IGBlueprint.Lib.N30_5FinMk (NorM good Ys Vs Ys_eq mean_split norAll_all)
open IGBlueprint.Lib.N25_1Fin (Com le_com measurable_com_congr)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem field_apply (φ : HTest) (h : HField) : Ys (run k θ b z) φ h = h φ := by
  refine (Ys_eq (run k θ b z) φ h).trans ?_
  have h0 : (((run k θ b z).origin h : ℤ) : ℝ) = 0 := by rw [origin_eq]; simp
  show h φ - (((run k θ b z).origin h : ℤ) : ℝ) * _ = h φ
  rw [h0, zero_mul, sub_zero]

/-- **The mean given the ray.** -/
theorem exists_mean (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ∃ M : HField → HField,
    GreenGiven b.law (readSigma b.law (halfRay k θ b z)) id M (points ∘ (run k θ b z).complement) ∧
    (∀ᵐ h ∂b.law, HarmonicDist (M h) (points ((run k θ b z).complement h))) ∧
    SplitMean (.proper hWin b.mean) b.law (readSigma b.law fun h => ((run k θ b z).R h, M h)) id (run k θ b z).complement M ∧
    N30_2Fin.Compares (srv k θ b z).b b.law (id : HField → HField) (srv k θ b z).z (rays k θ b z)
      (run k θ b z).complement M := by
  have hP := isProb_law hk hb
  set r := run k θ b z with hr
  have hs := samples (θ := θ) hk hb hz
  have ha := adapted (θ := θ) hk hb hz
  have hpos : ∀ᵐ h ∂b.law, h ∈ r.positive := ae_of_all _ positive
  obtain ⟨M, ⟨-, hM⟩, hC⟩ := N30_2Fin.compare hs.1 hs.2.2.2 ha hpos
  have hN : N30_5FinMk.NorAll b.law r := norAll_all hs ha
  choose c hcm hc using hN
  have hg : ∀ᵐ h ∂b.law, h ∈ good r := (ae_esc hk hb hz).mono fun h h1 => ⟨positive h, h1⟩
  have key : ∀ φ : HTest, ∀ᵐ h ∂b.law, M h φ = c φ h := fun φ => by
    have h1 := mean_split (r := r) hs ha hpos hM (E := univ) MeasurableSet.univ (hg.mono fun h h1 _ => h1) (φ := φ)
      (c := c φ) ⟨hcm φ, hc φ⟩ (fun _ => rfl) (field_apply φ)
    exact h1.mono fun h h2 => h2 trivial
  have hMm : AEMeasurable M b.law := hM.2.1
  have hMc : Measurable[Com (readSigma b.law r.R) b.law] M := by
    refine (@N25_2.measurable_fld_iff _ _ (Com (readSigma b.law r.R) b.law) _).2 fun φ => ?_
    exact measurable_com_congr (key φ) ((hcm φ).mono le_com le_rfl)
  refine ⟨M, ?_, hM.2.2.2.1, hM, fun s₁ => hC s₁⟩
  rw [← sigma_eq]
  refine ⟨hMm, fun B hB => hMc hB, fun φ => ?_⟩
  filter_upwards [hc φ 1, key φ, hg] with h h1 h2 h3
  have h4 := h1 h3
  simp only [one_mul, one_pow] at h4
  have e : (fun y => cis (Ys r φ y)) = fun y : HField => cis (id y φ) := funext fun y => by rw [field_apply]; rfl
  rw [e] at h4
  exact h4.trans (congrArg (fun a => charGaussian a (Vs r φ h)) h2.symm)

end IGBlueprint.Lib.N43_3Fin.Rsm
