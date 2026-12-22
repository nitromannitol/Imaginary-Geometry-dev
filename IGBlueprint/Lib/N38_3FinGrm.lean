import IGBlueprint.Lib.N38_3FinDefs

/-!
# Node 38.3: trace, path data, and points swallowed at once

The driver `cD K ρ` is the driver of a chord with one mark of weight `ρ` at `0⁺`, read from its Brownian path. On the side
of the mark points are swallowed at once for `ρ < avoid K`; on the other side for `4 < K` (the same statement for the
reflected chord, with weight zero there).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu

variable {k ρ : ℝ} {μ : Measure CPath}

/-- **The chord as a function of the Brownian path.** -/
theorem exists_stage (hk : 0 < k) (hρ : -2 < ρ) (hμ : IsBrownianReal canonBM μ) :
    ∃ Y : CPath → Stage, Measurable Y ∧ stageLaw k ⟨[], [(0, ρ)]⟩ = μ.map Y ∧
      ∀ᵐ f ∂μ, Y f ∈ StrongMarkov.GoodSt ∧ (Y f).W = cD k ρ f := by
  have hleg := legal_right hρ
  obtain ⟨Y, G, hY, hlaw, -, hG0, hs⟩ := ExtYuOne.strong hk hleg.1 hμ
  have hgood : ∀ᵐ f ∂μ, Y f ∈ StrongMarkov.GoodSt := by
    have := N6_5Fin.ae_goodSt_legal hk hleg
    rw [hlaw] at this
    exact ae_of_ae_map hY.aemeasurable this
  have hpath : ∀ᵐ f ∂μ, Gap k ρ (fun t => (Y f).W t)
      (fun t => (Y f).toDrive.right ⟨[], [(0, ρ)]⟩ (0 : Fin 1) t - (Y f).W t) (fun t => canonBM t f) := by
    filter_upwards [hgood, measure_eq_zero_iff_ae_notMem.1 hG0] with f h1 h2
    have h3 := hs f (by simpa using h2)
    unfold ExtYuOne.Solves at h3
    rw [h1.2.1] at h3
    exact bessel_of_path (ρ := ρ) hρ rfl (fun i => i.elim0) rfl h3
  have hD := ae_eq_cD (W := fun t f => (Y f).W t) hk hρ measurable_canonBM continuous_canonBM
    hμ.toIsPreBrownianReal (ae_of_all _ fun _ _ => rfl)
    (hpath.mono fun ω h => h.2.2.1) (hpath.mono fun ω h => h.2.2.2)
  refine ⟨Y, hY, hlaw, ?_⟩
  filter_upwards [hgood, hD] with f h1 h2 using ⟨h1, h2⟩

/-- The path data. -/
theorem ae_pth (hk : 0 < k) (hρ : -2 < ρ) (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ f ∂μ, Continuous (cD k ρ f) ∧ cD k ρ f 0 = 0 ∧
      ∃ V, Pth (cDr k ρ f) (fun s => cT k ρ f s.toNNReal) V := by
  have h0 : ∀ᵐ f ∂μ, canonBM 0 f = 0 := hμ.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [ae_BesG (κ := k) (ρ := ρ) hk hρ hμ, h0] with f h1 h2
  have h3 := pth_of_bessel hρ (continuous_canonBM f) h2 h1
  have h4 : Continuous (cDr k ρ f) := h3.wc
  have h5 : cDr k ρ f 0 = 0 := h3.w0
  refine ⟨?_, by simpa [cDr] using h5, _, h3⟩
  convert h4.comp NNReal.continuous_coe using 1
  funext t
  simp [cDr]

/-- Swallowing on the side of the mark. -/
theorem ae_right (hk : 0 < k) (hρ : -2 < ρ) (ha : ρ < avoid k) (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ f ∂μ, (∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (cDr k ρ f) x t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (cDr k ρ f) x t := by
  obtain ⟨ν, hν, h1⟩ := exists_wiener hk hρ ha
  rw [wiener_unique hν hμ] at h1
  filter_upwards [h1, ae_pth hk hρ hμ] with f h2 h3
  exact (mem_SwS_iff h3.1 h3.2.1).1 h2

/-- The reflected chord gives the swallowing events on the side without mark. -/
theorem exists_wiener_left (hk : 4 < k) (hρ : -2 < ρ) :
    ∃ μ : Measure CPath, IsBrownianReal canonBM μ ∧ ∀ᵐ f ∂μ, (fun t => -cD k ρ f t) ∈ SwS := by
  have hk0 : 0 < k := by linarith
  obtain ⟨-, e, X, hR, -, -⟩ := StageLaw.exists_isStageLaw hk0 (N6_3.ordered_adjacent ρ 0)
  obtain ⟨F, B, hP, hE⟩ := hR.2.1
  have hE2 : IsIntegratedSLEEvolution k LP.twoSeedXL LP.twoSeedXR (fun _ => ρ) (fun _ => (0 : ℝ))
      e.law F (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left (Word.adjacent ρ 0) i t)
      (fun i t ω => (X ω).toDrive.right (Word.adjacent ρ 0) i t) B
      (Drive.life ∘ Stage.toDrive ∘ X) := by
    have hE' := hE
    rw [N6_3.ρL_adjacent, N6_3.ρR_adjacent] at hE'
    rw [N6_3.xL_adjacent, N6_3.xR_adjacent] at hE'
    exact hE'
  have h0 : (-2 : ℝ) < 0 := by norm_num
  have h0a : (0 : ℝ) < k / 2 - 2 := by linarith
  have hlife := Sec2.Assembly2.ae_lifetime_eq_top_twoSeed hk0 hE2 hρ h0
  have hsw := RLCJ.ae_swallowed_twoSeed hk0 hρ h0 h0a hE2
  have hge := N6_2Germ.ae_swalGerm_twoSeed hk0 hρ h0 h0a hE2
  have hE3 := hE2.reflect
  have hpath : ∀ᵐ ω ∂e.law, Gap k ρ (fun t => -(X ω).W t)
      (fun t => -(X ω).toDrive.left (Word.adjacent ρ 0) (0 : Fin 1) t - -(X ω).W t) (fun t => (-B) t ω) := by
    filter_upwards [hlife, hE3.2.2.2.2] with ω h1 h2
    rw [h1] at h2
    exact bessel_of_path hρ (neg_zero : -(0 : ℝ) = 0) (fun _ => rfl) rfl h2
  obtain ⟨b, hbm, hbc, -, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hE3.1.1
  refine ⟨e.law.map (toCPath b hbc), QuantumZipper.RS.isBrownianReal_canonBM
    hbB.toIsPreBrownianReal hbm hbc, ?_⟩
  have hm : Measurable fun (f : CPath) (t : ℝ≥0) => -cD k ρ f t :=
    measurable_pi_iff.2 fun t => (measurable_pi_iff.1 (measurable_cD hk0 hρ) t).neg
  rw [ae_map_iff (measurable_toCPath hbm hbc).aemeasurable (measurableSet_SwS.preimage hm)]
  have hD := ae_eq_cD (W := fun t ω => -(X ω).W t) hk0 hρ hbm hbc hbB.toIsPreBrownianReal hbe
    (hpath.mono fun ω h => h.2.2.1) (hpath.mono fun ω h => h.2.2.2)
  filter_upwards [hD, hpath, hsw, hge] with ω h1 h2 h3 h4
  have e1 : (fun t => -cD k ρ (toCPath b hbc ω) t) = fun t => (X ω).W t := by
    funext t; rw [← h1]; exact neg_neg _
  rw [e1]
  have hc : Continuous fun t => (X ω).W t := (Continuous.neg h2.1).congr fun t => neg_neg _
  have hz : (X ω).W 0 = 0 := neg_eq_zero.1 h2.2.1
  exact (mem_SwS_iff hc hz).2 ⟨fun x hx => (h3 x hx).imp fun T hT h =>
    hT (N2_6.isForwardSol_of_alive h), fun t ht => (h4 t ht).imp fun x hx =>
      ⟨hx.1, fun h => hx.2 (N2_6.isForwardSol_of_alive h)⟩⟩

/-- Swallowing on the side without mark. -/
theorem ae_left (hk : 4 < k) (hρ : -2 < ρ) (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ f ∂μ, ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (fun s => -cDr k ρ f s) x t := by
  obtain ⟨ν, hν, h1⟩ := exists_wiener_left hk hρ
  rw [wiener_unique hν hμ] at h1
  filter_upwards [h1, ae_pth (by linarith : 0 < k) hρ hμ] with f h2 h3
  exact ((mem_SwS_iff h3.1.neg (by simp [h3.2.1])).1 h2).2

/-- **Trace, path data, and points swallowed at once.** -/
theorem germStep : GermStep := by
  intro K ρ hK hρ ν hν
  have hK0 : 0 < K := by linarith
  obtain ⟨Y, -, -, hY⟩ := exists_stage hK0 hρ hν
  have hr : ∀ᵐ f ∂ν, ρ < avoid K → ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (cDr K ρ f) x t := by
    by_cases h : ρ < avoid K
    · filter_upwards [ae_right hK0 hρ h hν] with f hf _ using hf.2
    · exact ae_of_all _ fun f hf => absurd hf h
  filter_upwards [hY, ae_pth hK0 hρ hν, ae_left hK hρ hν, hr] with f h1 h2 h3 h4
  refine ⟨⟨(Y f).η, ?_⟩, h2.1, h2.2.1, h2.2.2, h3, h4⟩
  have h5 := h1.1.1.1
  rw [h1.1.2.1, h1.2] at h5
  exact h5

end IGBlueprint.Lib.N38_3Fin
