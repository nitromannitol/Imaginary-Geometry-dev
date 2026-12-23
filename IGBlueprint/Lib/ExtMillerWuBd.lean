import IGBlueprint.Lib.ExtMillerWuCan
import IGBlueprint.Lib.ExtMillerWuLink
import IGBlueprint.Lib.N6_5FinSame
import IGBlueprint.Lib.N6_3Zero
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.ExtYuOneWord

/-!
# Miller–Wu, Theorem 1.6: the dimension of the boundary intersection
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib

/-- An almost sure property passes to an image law on a standard Borel space, measurable or not. -/
theorem ae_map_of_ae {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {Φ : X → Y} (hΦ : Measurable Φ)
    {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (Φ x)) : ∀ᵐ y ∂μ.map Φ, p y := by
  let _ := upgradeStandardBorel Y
  set N := toMeasurable μ {x | ¬ p (Φ x)}
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hA : AnalyticSet (Φ '' Nᶜ) := hNm.compl.analyticSet_image hΦ
  have hAn : NullMeasurableSet (Φ '' Nᶜ)ᶜ (μ.map Φ) :=
    (QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hA (μ.map Φ)).compl
  have h0 : (μ.map Φ) (Φ '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hΦ.aemeasurable hAn]
    refine measure_mono_null (fun x hx => ?_) hN
    by_contra hx'
    exact hx ⟨x, hx', rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
  have hy' : y ∈ Φ '' Nᶜ := by simpa using hy
  obtain ⟨x, hx, rfl⟩ := hy'
  by_contra hp
  exact hx (subset_toMeasurable _ _ hp)

/-- The driver `w` starts at `0` and its gap `u` is the Bessel path of `b`. -/
def Gap (k ρ : ℝ) (w u b : ℝ≥0 → ℝ) : Prop :=
  Continuous w ∧ w 0 = 0 ∧ Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√k * b t)) (fun t => u t) ∧
    ∀ t, w t = 2 / (ρ + 2) * (u t + √k * b t) - u t

/-- The swallowing events hold for the driver built from the Wiener path. -/
theorem exists_wiener {k ρ : ℝ} (hk : 0 < k) (hρ : -2 < ρ) (hρ₃ : ρ < k / 2 - 2) :
    ∃ μ : Measure CPath, IsBrownianReal canonBM μ ∧ ∀ᵐ f ∂μ, cD k ρ f ∈ SwS := by
  obtain ⟨-, e, X, hR, -, -⟩ := StageLaw.exists_isStageLaw hk (N6_3.ordered_adjacent 0 ρ)
  obtain ⟨F, B, hP, hE⟩ := hR.2.1
  have hE' := hE
  rw [N6_3.ρL_adjacent, N6_3.ρR_adjacent] at hE'
  have hE2 : IsIntegratedSLEEvolution k LP.twoSeedXL LP.twoSeedXR (fun _ => (0 : ℝ)) (fun _ => ρ)
      e.law F (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left (Word.adjacent 0 ρ) i t)
      (fun i t ω => (X ω).toDrive.right (Word.adjacent 0 ρ) i t) B
      (Drive.life ∘ Stage.toDrive ∘ X) := by
    rw [N6_3.xL_adjacent, N6_3.xR_adjacent] at hE'
    exact hE'
  have hL : (-2 : ℝ) < 0 := by norm_num
  have hlife := Sec2.Assembly2.ae_lifetime_eq_top_twoSeed hk hE2 hL hρ
  have hsw := RLCJ.ae_swallowed_twoSeed hk hL hρ hρ₃ hE2
  have hge := N6_2Germ.ae_swalGerm_twoSeed hk hL hρ hρ₃ hE2
  have hpath : ∀ᵐ ω ∂e.law, Gap k ρ (fun t => (X ω).W t)
      (fun t => (X ω).toDrive.right (Word.adjacent 0 ρ) (0 : Fin 1) t - (X ω).W t) (fun t => B t ω) := by
    filter_upwards [hlife, hE2.2.2.2.2] with ω h1 h2
    rw [h1] at h2
    exact bessel_of_path hρ rfl (fun _ => rfl) rfl h2
  obtain ⟨b, hbm, hbc, -, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hE.1.1
  refine ⟨e.law.map (toCPath b hbc), QuantumZipper.RS.isBrownianReal_canonBM
    hbB.toIsPreBrownianReal hbm hbc, ?_⟩
  rw [ae_map_iff (measurable_toCPath hbm hbc).aemeasurable
    (measurableSet_SwS.preimage (measurable_cD hk hρ))]
  have hD := ae_eq_cD (W := fun t ω => (X ω).W t) hk hρ hbm hbc hbB.toIsPreBrownianReal hbe
    (hpath.mono fun ω h => h.2.2.1) (hpath.mono fun ω h => h.2.2.2)
  filter_upwards [hD, hpath, hsw, hge] with ω h1 h2 h3 h4
  rw [← h1]
  exact (mem_SwS_iff h2.1 h2.2.1).2 ⟨fun x hx => (h3 x hx).imp fun T hT h =>
    hT (N2_6.isForwardSol_of_alive h), fun t ht => (h4 t ht).imp fun x hx =>
      ⟨hx.1, fun h => hx.2 (N2_6.isForwardSol_of_alive h)⟩⟩

theorem legal_right {ρ : ℝ} (hρ : -2 < ρ) : (⟨[], [(0, ρ)]⟩ : Word).legal := by
  have h := ExtYuOne.rW_legal (n := 0) (p := Fin.elim0) (σ := fun _ => ρ)
    ⟨fun i => i.elim0, fun i => i.elim0⟩ fun _ => hρ
  have e : ExtYuOne.rW (n := 0) Fin.elim0 (fun _ => ρ) = ⟨[], [(0, ρ)]⟩ := by
    simp [ExtYuOne.rW]
  rwa [e] at h

/-- **Miller–Wu, Theorem 1.6.** -/
theorem boundary_intersection_dimH (k : ℝ) (hk : 0 < k) (ρ : ℝ) (hρ₁ : -2 < ρ)
    (hρ₂ : k / 2 - 4 < ρ) (hρ₃ : ρ < k / 2 - 2) :
    ∀ᵐ c ∂chordal k ⟨[], [(0, ρ)]⟩,
      dimH (c.realTrace ∩ Ioi 0) = ENNReal.ofReal (1 - (ρ + 2) * (ρ + 4 - k / 2) / k) := by
  have hleg := legal_right hρ₁
  obtain ⟨μ, hμ, hSw⟩ := exists_wiener hk hρ₁ hρ₃
  have hprob := ExtYuOne.bm_prob hμ
  obtain ⟨Y, G, hY, hlaw, -, hG0, hs⟩ := ExtYuOne.strong hk hleg.1 hμ
  have hgood : ∀ᵐ f ∂μ, Y f ∈ StrongMarkov.GoodSt := by
    have := N6_5Fin.ae_goodSt_legal hk hleg
    rw [hlaw] at this
    exact ae_of_ae_map hY.aemeasurable this
  have hpath : ∀ᵐ f ∂μ, Gap k ρ (fun t => (Y f).W t)
      (fun t => (Y f).toDrive.right ⟨[], [(0, ρ)]⟩ (0 : Fin 1) t - (Y f).W t)
      (fun t => canonBM t f) := by
    filter_upwards [hgood, measure_eq_zero_iff_ae_notMem.1 hG0] with f h1 h2
    have h3 := hs f (by simpa using h2)
    unfold ExtYuOne.Solves at h3
    rw [h1.2.1] at h3
    exact bessel_of_path (ρ := ρ) hρ₁ rfl (fun i => i.elim0) rfl h3
  have hD := ae_eq_cD (W := fun t f => (Y f).W t) hk hρ₁ measurable_canonBM continuous_canonBM
    hμ.toIsPreBrownianReal (ae_of_all _ fun _ _ => rfl)
    (hpath.mono fun ω h => h.2.2.1) (hpath.mono fun ω h => h.2.2.2)
  have hS : ∀ᵐ f ∂μ,
      (∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (fun s : ℝ => (Y f).W s.toNNReal) x t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (fun s : ℝ => (Y f).W s.toNNReal) x t := by
    filter_upwards [hD, hpath, hSw] with f h1 h2 h3
    have h4 : cD k ρ (toCPath canonBM continuous_canonBM f) ∈ SwS := h3
    rw [← h1] at h4
    exact (mem_SwS_iff h2.1 h2.2.1).1 h4
  have hα : al k ρ ≤ 1 := by
    unfold al
    rw [div_le_one hk]
    nlinarith
  have hdim := ae_dim_of_bessel hk hρ₁ (by linarith) (by linarith) hα hμ
    (hpath.mono fun ω h => h.2.2.1) (hpath.mono fun ω h => h.2.2.2)
    (hS.mono fun ω h => h.1) (hS.mono fun ω h => h.2)
  have hae : ∀ᵐ f ∂μ, dimH ((Curve.ofRaw (PathMeasurable.raw (Y f))).realTrace ∩ Ioi 0) =
      ENNReal.ofReal (1 - (ρ + 2) * (ρ + 4 - k / 2) / k) := by
    filter_upwards [hdim, hgood] with f h1 h2
    rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h2.1)]
    exact h1 _ (fun a b _ => isCompact_realTrace _ a b)
      (fun x y hx _ ⟨s, h3, h4⟩ => hit_of_swallow h2.1 h2.2.1 h2.2.2.1.1 h2.2.2.2 hx h3 h4)
      (fun c hc x y hx hxc hcy =>
        swallow_of_hit h2.1 h2.2.1 h2.2.2.1.1 h2.2.2.2 hc hx hxc hcy)
  have hlawc : chordal k ⟨[], [(0, ρ)]⟩ =
      μ.map fun f => Curve.ofRaw (PathMeasurable.raw (Y f)) := by
    show (stageLaw k ⟨[], [(0, ρ)]⟩).map Stage.path = _
    rw [hlaw]
    have h1 : ∀ᵐ x ∂μ.map Y, x ∈ PathMeasurable.good := by
      rw [ae_map_iff (p := fun x : Stage => x ∈ PathMeasurable.good) hY.aemeasurable
        PathMeasurable.measurableSet_good]
      exact hgood.mono fun f h => PathMeasurable.good_of_generated h.1
    rw [Measure.map_congr (h1.mono fun x hx => PathMeasurable.path_eq_raw hx),
      Measure.map_map PathMeasurable.measurable_path' hY]
    rfl
  rw [hlawc]
  have := borel_cpath
  have hSb : StandardBorelSpace Curve := inferInstance
  exact ae_map_of_ae (PathMeasurable.measurable_path'.comp hY) hae

end IGBlueprint.Lib.ExtMillerWu
