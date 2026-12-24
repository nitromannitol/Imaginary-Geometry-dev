/-
Transport of the radial window theorem to the reciprocal paths of the plane law: under a plane
law, at all rational cuts the radial tip arcs have shadow covers.
-/
import IGBlueprint.Lib.SeamRandom
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N73_1FinKer
import IGBlueprint.Lib.N20_1Z

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib ChartPath OneRad OneLaw ChartRad ChartProc ChartInst RadSew WinDet
  IGBlueprint.SeamCharts IGBlueprint.Lib.SW QuantumZipper.JS OneUnique
  QuantumZipper.RS RadTransfer N28_1Fin

/-- The conclusion of the window theorem at cut zero, for every rational pole and window, as a
property of the driver `W` and the force angle `V`. -/
def WindowGood (W V : ℝ≥0 → ℝ) : Prop :=
  ∀ (pole : ℚ) (k : ℤ) (n : ℕ), AvoidsMod (pole : ℝ) (V 0) →
    ∀ T : ℝ, 0 < T → T < 1 →
    (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ) - wOf W 0 0 - 2*π*k)
      (wOf W 0) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
    (∀ a ∈ Icc 0 T, V a.toNNReal - W a.toNNReal ∈ Ioo 0 (2*π)) →
    ∀ t0 : ℝ≥0, 0 < t0 → (t0 : ℝ) ≤ T → ShadowCovered (radialTip W '' Icc t0 T.toNNReal)

theorem continuous_inn {a : PlaneRay} (hg : a.generated) (hX : Continuous a.X) (s : ℝ) :
    Continuous (inn a s).W ∧ Continuous ((inn a s).V 0) := by
  have hU : Continuous a.U := continuous_iff_continuousAt.2 fun t =>
    (hg (t + 1)).2.1.continuousAt (Iic_mem_nhds (lt_add_one t))
  have hs : Continuous fun t : ℝ≥0 => s + (t : ℝ) := continuous_const.add NNReal.continuous_coe
  have hW : Continuous (inn a s).W := by
    rw [inn_W]
    exact continuous_const.sub ((hU.comp hs).sub continuous_const)
  refine ⟨hW, ?_⟩
  have e : (inn a s).V 0 = fun t : ℝ≥0 => (inn a s).W t + (2 * π - a.X (s + t)) := by
    funext t
    have := inn_V a s t
    linarith
  rw [e]
  exact hW.add (continuous_const.sub (hX.comp hs))

/-- **Shadow covers of the reciprocal radial tips.** -/
theorem ae_ray_window_shadow {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ) {P : Measure PlaneRay}
    (hP : PlaneLaw q ρ μ P) :
    ∀ᵐ a ∂P, ∀ σ : ℚ, WindowGood (inn a (σ : ℝ)).W ((inn a (σ : ℝ)).V 0) := by
  obtain ⟨hprob, hgen, hall⟩ := hP
  refine ae_all_iff.2 fun σ => ?_
  obtain ⟨W0, hW0, hB, -⟩ := exists_wiener
  have hBm := measurable_canonBM0
  have hBc := continuous_canonBM0
  obtain ⟨-, hG, -, -, hK⟩ := (hall (σ : ℝ)).2.2
  set g : PlaneRay → Radial := fun a => inn a (σ : ℝ) with hgdef
  have hSh := N20_1R.measurable_Sh (2 * π)
  have hg : AEMeasurable g P := hSh.comp_aemeasurable hG
  have hrW : ∀ t : ℝ≥0, Measurable fun r : Radial => r.W t := fun t =>
    (measurable_pi_apply t).comp N20_1R.measurable_W
  have hrV : ∀ t : ℝ≥0, Measurable fun r : Radial => r.V 0 t := fun t =>
    (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp N20_1Z.measurable_V)
  set c : Radial → ℝ × ℝ := fun r => (r.W 0, r.V 0 0 - r.W 0) with hcdef
  have hc : Measurable c := (hrW 0).prodMk ((hrV 0).sub (hrW 0))
  set m : Measure (ℝ × ℝ) := (P.map g).map c with hmdef
  have : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hg).2 hprob
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 this
  have hmP : m = P.map (c ∘ g) := by
    rw [hmdef, AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hg]
  have hx : ∀ᵐ a ∂P, (c (g a)).2 ∈ Icc (0 : ℝ) (2 * π) ∧
      (c (g a)).2 = a.v (σ : ℝ) + 2 * π - a.w (σ : ℝ) ∧ (c (g a)).1 = a.w (σ : ℝ) := by
    filter_upwards [hgen] with a ha
    obtain ⟨-, -, -, hs⟩ := ha.1 (σ : ℝ)
    have hX := (hs (σ : ℝ) le_rfl).1
    have h1 : (c (g a)).1 = a.w (σ : ℝ) := by
      change (inn a (σ : ℝ)).W 0 = _
      rw [inn_W]
      simp [PlaneRay.inward]
    have h2 : (c (g a)).2 = 2 * π - a.X (σ : ℝ) := by
      change (inn a (σ : ℝ)).V 0 0 - (inn a (σ : ℝ)).W 0 = _
      have := inn_V a (σ : ℝ) 0
      simpa using this
    refine ⟨?_, ?_, h1⟩
    · rw [h2]
      unfold fullTurn at hX
      exact ⟨by linarith [hX.2], by linarith [hX.1]⟩
    · rw [h2]; unfold PlaneRay.v; ring
  have hm : ∀ᵐ z ∂m, z.2 ∈ Icc (0 : ℝ) (2 * π) := by
    rw [hmP]
    exact (ae_map_iff (hc.comp_aemeasurable hg) (measurable_snd measurableSet_Icc)).2
      (hx.mono fun a h => h.1)
  set Rp : (ℝ × ℝ) × CPath → Radial :=
    fun p => radProc q ρ (-μ) p.1.1 p.1.2 canonBM0 p.2 with hRp
  have hRm : Measurable Rp := RMk.measurable_radProc2 (μ := -μ) hBm hBc hq.1 hρ
  -- the law of the reciprocal path is the mixture of the radial processes
  have hlaw : (m.prod W0).map Rp = P.map g := by
    refine Measure.ext fun S hS => ?_
    have hfm : Measurable fun z : ℝ × ℝ => W0 (Prod.mk z ⁻¹' (Rp ⁻¹' S)) :=
      measurable_measure_prodMk_left (hRm hS)
    rw [Measure.map_apply hRm hS, Measure.prod_apply (hRm hS), hmP,
      lintegral_map' hfm.aemeasurable (hc.comp_aemeasurable hg),
      Measure.map_apply_of_aemeasurable hg hS]
    let B : Set Radial := N20_1R.Sh (2 * π) ⁻¹' S
    have h1 := hK univ B MeasurableSet.univ (hSh hS)
    have he : g ⁻¹' S = {a | a.record ρ (σ : ℝ) ∈ univ ∧ a.inward (σ : ℝ) ∈ B} := by
      ext a; simp [B, hgdef, inn]
    rw [he, h1, preimage_univ, Measure.restrict_univ]
    refine lintegral_congr_ae ?_
    filter_upwards [hx] with a ha
    obtain ⟨hI, h2, h3⟩ := ha
    have hx' : a.v (σ : ℝ) + 2 * π - a.w (σ : ℝ) ∈ Icc (0 : ℝ) (2 * π) := h2 ▸ hI
    have e1 : Prod.mk ((c ∘ g) a) ⁻¹' (Rp ⁻¹' S) =
        radProc q ρ (-μ) (a.w (σ : ℝ)) (a.v (σ : ℝ) + 2 * π - a.w (σ : ℝ)) canonBM0 ⁻¹' S := by
      ext f
      simp only [mem_preimage, hRp, Function.comp_apply, h2, h3]
    change W0 (Prod.mk ((c ∘ g) a) ⁻¹' (Rp ⁻¹' S)) =
      radial q (-μ) (CircleWord.reciprocal (a.w (σ : ℝ)) (a.v (σ : ℝ)) ρ) B
    rw [e1, ← Measure.map_apply (measurable_radProc hBm hBc hρ) hS,
      ← radial_eq_map (q := q) (ρ := ρ) (μ := -μ) hρ hx' hB hBm hBc canonBM0_zero]
    change OneRadial q ρ (-μ) (a.w (σ : ℝ)) (a.v (σ : ℝ) + 2 * π - a.w (σ : ℝ)) S = _
    rw [← radial_reciprocal_map hρ hx', Measure.map_apply hSh hS]
  -- transfer through the values at rational times
  set dec : Radial → ℚ → ℝ × ℝ := fun r c =>
    (r.W (c : ℝ).toNNReal, r.V 0 (c : ℝ).toNNReal) with hdec
  have hdm : Measurable dec := measurable_pi_iff.2 fun c => (hrW _).prodMk (hrV _)
  have hdense : DenseRange fun c : ℚ => (c : ℝ).toNNReal :=
    (Function.Surjective.denseRange fun t : ℝ≥0 => ⟨(t : ℝ), Real.toNNReal_coe⟩).comp
      Rat.denseRange_cast continuous_real_toNNReal
  let pr : (ℚ → ℝ × ℝ) → Prop := fun d => ∀ W V : ℝ≥0 → ℝ, Continuous W → Continuous V →
    (∀ c : ℚ, (W (c : ℝ).toNNReal, V (c : ℝ).toNNReal) = d c) → WindowGood W V
  have hwin : ∀ᵐ p ∂m.prod W0, pr (dec (Rp p)) := by
    have h1 : ∀ᵐ p ∂m.prod W0, ∀ (pole : ℚ) (k : ℤ) (n : ℕ),
        AvoidsMod (pole : ℝ) ((Rp p).V 0 0) → ∀ T : ℝ, 0 < T → T < 1 →
        (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ) - wOf (Rp p).W 0 0 - 2*π*k)
          (wOf (Rp p).W 0) a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
        (∀ a ∈ Icc 0 T, (Rp p).V 0 (0+a.toNNReal) - (Rp p).W (0+a.toNNReal) ∈ Ioo 0 (2*π)) →
        ∀ t0 : ℝ≥0, 0 < t0 → (t0 : ℝ) ≤ T →
          ShadowCovered (radialTip (shiftW (Rp p).W 0) '' Icc t0 T.toNNReal) := by
      refine ae_all_iff.2 fun pole => ae_all_iff.2 fun k => ae_all_iff.2 fun n => ?_
      exact ae_random_window_shadow (μ := -μ) hm hq hρ hB hBm hBc 0 pole k n
    filter_upwards [h1] with p hp
    intro W V hW hV hd
    have hc' := continuous_radProc (q := q) (μ := -μ) (w := p.1.1) (x := p.1.2) hBc hρ p.2
    have eW : W = (Rp p).W := hdense.equalizer hW hc'.1
      (funext fun c => (Prod.ext_iff.1 (hd c)).1)
    have eV : V = (Rp p).V 0 := hdense.equalizer hV (hc'.2 0)
      (funext fun c => (Prod.ext_iff.1 (hd c)).2)
    subst eW eV
    intro pole k n hav T hT hT1 hin hgap t0 ht0 ht0T
    have e : shiftW (Rp p).W 0 = (Rp p).W := by funext r; simp [shiftW]
    have := hp pole k n hav T hT hT1 hin (fun a ha => by simpa using hgap a ha) t0 ht0 ht0T
    rwa [e] at this
  have : StandardBorelSpace CPath := N73_1Fin.borel_cpath
  have h2 := AeFactor.ae_map_of_ae (P := m.prod W0) (p := pr) (hdm.comp hRm) hwin
  rw [← Measure.map_map hdm hRm, hlaw,
    AEMeasurable.map_map_of_aemeasurable hdm.aemeasurable hg] at h2
  have h3 := ae_of_ae_map (hdm.comp_aemeasurable hg) h2
  filter_upwards [h3, hgen] with a h ha
  have hco := continuous_inn ha.1 ha.2.1 (σ : ℝ)
  exact h _ _ hco.1 hco.2 fun c => rfl

end IGBlueprint.Lib.N23_1
