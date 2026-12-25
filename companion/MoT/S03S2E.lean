import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S03S2D

/-!
# 3.S2, part E: charts which carry a flat edge into a flat edge

`exists_refl`: near a point of the edge such a chart is the restriction of a conformal map of a disk, symmetric under
`z ↦ z̄` (Schwarz reflection; the derivative on the edge is not zero). `locGFFEdge_chg`: the class at the edge is stable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2
open MoT.Anc

theorem exists_refl {ψ : ℂ → ℂ} {V U : Window} {I J : Set ℝ} {g : ℝ → ℝ} (hJ : FlatEdge U J) (H : EdgeChart ψ V U I J g)
    {y : ℝ} (hy : y ∈ I) {R : ℝ} (hR : 0 < R) :
    ∃ s > 0, ∃ Ψ : ℂ → ℂ, points (halfBallW y s) ⊆ points V ∧ EqOn Ψ ψ (points (halfBallW y s)) ∧
      Conf Ψ (ballW y s) (ballW (g y) R) ∧
      MapsTo Ψ (Metric.ball (y : ℂ) s ∩ {z | 0 ≤ z.im}) (Metric.ball (g y : ℂ) R ∩ {z | 0 ≤ z.im}) ∧
      MapsTo Ψ (points (halfBallW y s)) (points (halfBallW (g y) R)) ∧
      ∀ z ∈ Metric.ball (y : ℂ) s, Ψ (star z) = star (Ψ z) := by
  obtain ⟨hψ, ⟨hI, hV⟩, hg⟩ := H
  obtain ⟨r₁, hr₁, hU1⟩ := hJ.2 (g y) (hg y hy).1
  obtain ⟨ρ₁, hρ₁, hV1⟩ := hV y hy
  obtain ⟨ρ₂, hρ₂, hI2⟩ := Metric.isOpen_iff.1 hI y hy
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  set F : ℂ → ℂ := extendFrom (points V) ψ
  -- upper points near `y` are in `V`
  have hup : ∀ z ∈ Metric.ball (y : ℂ) ρ, 0 < z.im → z ∈ points V := fun z hz h0 => by
    have : z ∈ Metric.ball (y : ℂ) ρ₁ ∩ {z | 0 < z.im} := ⟨Metric.ball_subset_ball (min_le_left _ _) hz, h0⟩
    rw [← hV1] at this
    exact this.1
  have hcl : ∀ z ∈ Metric.ball (y : ℂ) ρ, 0 ≤ z.im → z ∈ closure (points V) := fun z hz h0 => by
    have h1 : z ∈ closure {z : ℂ | 0 < z.im} := by rw [Complex.closure_setOfPred_lt_im]; exact h0
    exact closure_mono (fun w hw => hup w hw.1 hw.2) (Metric.isOpen_ball.inter_closure ⟨hz, h1⟩)
  have hre : ∀ z ∈ Metric.ball (y : ℂ) ρ, z.im = 0 → z.re ∈ I ∧ ((z.re : ℝ) : ℂ) = z := fun z hz h0 => by
    refine ⟨hI2 ?_, Complex.ext (by simp) (by simp [h0])⟩
    have h5 : dist z y < ρ := hz
    have h6 : dist z.re y ≤ dist z y := by
      rw [Real.dist_eq, Complex.dist_eq]; simpa using Complex.abs_re_le_norm (z - y)
    exact Metric.mem_ball.2 ((h6.trans_lt h5).trans_le (min_le_right _ _))
  have hin : ∀ z ∈ points V, Tendsto ψ (𝓝[points V] z) (𝓝 (ψ z)) := fun z hz => hψ.diff.continuousOn z hz
  have hFin : ∀ z ∈ points V, F z = ψ z := fun z hz => extendFrom_eq (subset_closure hz) (hin z hz)
  have hFre : ∀ z ∈ Metric.ball (y : ℂ) ρ, z.im = 0 → F z = (g z.re : ℂ) := fun z hz h0 => by
    obtain ⟨h1, h2⟩ := hre z hz h0
    refine extendFrom_eq (hcl z hz h0.ge) ?_
    have := (hg _ h1).2
    rwa [h2] at this
  have hFc : ContinuousOn F ({z : ℂ | 0 ≤ z.im} ∩ Metric.ball (y : ℂ) ρ) := by
    refine continuousOn_extendFrom (fun z hz => hcl z hz.2 hz.1) fun z hz => ?_
    rcases (show 0 ≤ z.im from hz.1).lt_or_eq with h0 | h0
    · exact ⟨_, hin z (hup z hz.2 h0)⟩
    · obtain ⟨h1, h2⟩ := hre z hz.2 h0.symm
      have := (hg _ h1).2
      rw [h2] at this
      exact ⟨_, this⟩
  have hyb : (y : ℂ) ∈ Metric.ball (y : ℂ) ρ := Metric.mem_ball_self hρ
  have hFy : F y = (g y : ℂ) := by have := hFre y hyb (by simp); simpa using this
  -- a disk in which the values are close to `g y`
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousWithinAt_iff.1 (hFc y ⟨by simp, hyb⟩) r₁ hr₁
  set s₀ := min ρ δ
  have hs₀ : 0 < s₀ := lt_min hρ hδ
  have hb₀ : Metric.ball (y : ℂ) s₀ ⊆ Metric.ball (y : ℂ) ρ := Metric.ball_subset_ball (min_le_left _ _)
  have hpos : ∀ z ∈ QuantumZipper.H ∩ Metric.ball (y : ℂ) s₀, 0 < (F z).im := fun z hz => by
    have h0 : 0 < z.im := hz.1
    have hzV := hup z (hb₀ hz.2) h0
    have h4 := h3 (x := z) ⟨h0.le, hb₀ hz.2⟩ (lt_of_lt_of_le hz.2 (min_le_right _ _))
    rw [hFy] at h4
    have h5 : F z ∈ points U ∩ Metric.ball (g y : ℂ) r₁ := ⟨hFin z hzV ▸ hψ.maps hzV, h4⟩
    rw [hU1] at h5
    exact h5.2
  have hreal : ∀ z ∈ Metric.ball (y : ℂ) s₀, z.im = 0 → (F z).im = 0 := fun z hz h0 => by
    rw [hFre z (hb₀ hz) h0, Complex.ofReal_im]
  have hFd : DifferentiableOn ℂ F (QuantumZipper.H ∩ Metric.ball (y : ℂ) s₀) :=
    (hψ.diff.mono fun z hz => hup z (hb₀ hz.2) hz.1).congr fun z hz => hFin z (hup z (hb₀ hz.2) hz.1)
  obtain ⟨G, hG, hGF, hsym, -, hd⟩ := QuantumZipper.FieldLawler.fl3Refl_real_pos hs₀ hFd
    (hFc.mono fun z hz => ⟨hz.1, hb₀ hz.2⟩) hreal hpos
  have hyb₀ : (y : ℂ) ∈ Metric.ball (y : ℂ) s₀ := Metric.mem_ball_self hs₀
  have hGy : G y = (g y : ℂ) := (hGF ⟨by show (0 : ℝ) ≤ (y : ℂ).im; simp, hyb₀⟩).trans hFy
  -- injective near `y`
  have hst : HasStrictDerivAt G (deriv G y) y :=
    ((hG.analyticAt (Metric.isOpen_ball.mem_nhds hyb₀)).hasStrictDerivAt)
  obtain ⟨N, hN, hNi⟩ : ∃ N ∈ 𝓝 (y : ℂ), InjOn G N :=
    ⟨_, ((hst.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph G).open_source.mem_nhds
      (hst.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source,
      ((hst.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph G).injOn⟩
  have hGc : G ⁻¹' Metric.ball (g y : ℂ) R ∈ 𝓝 (y : ℂ) :=
    (hG.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyb₀)).preimage_mem_nhds
      (by rw [hGy]; exact Metric.ball_mem_nhds _ hR)
  obtain ⟨s, hs, hsb⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hN hGc) (Metric.isOpen_ball.mem_nhds hyb₀))
  have b1 : Metric.ball (y : ℂ) s ⊆ Metric.ball (y : ℂ) s₀ := fun z hz => (hsb hz).2
  have b2 : ∀ z ∈ Metric.ball (y : ℂ) s, G z ∈ Metric.ball (g y : ℂ) R := fun z hz => (hsb hz).1.2
  have hh : ∀ z ∈ points (halfBallW y s), z ∈ Metric.ball (y : ℂ) s ∧ 0 < z.im := fun z hz => ⟨hz.1, hz.2⟩
  have c1 : ∀ z ∈ Metric.ball (y : ℂ) s, 0 < z.im → 0 < (G z).im := fun z hz h0 => by
    rw [hGF ⟨show (0 : ℝ) ≤ z.im from h0.le, b1 hz⟩]
    exact hpos z ⟨h0, b1 hz⟩
  refine ⟨s, hs, G, fun z hz => hup z (hb₀ (b1 (hh z hz).1)) (hh z hz).2, fun z hz => ?_,
    ⟨hG.mono b1, hNi.mono fun z hz => (hsb hz).1.1, b2⟩, fun z hz => ⟨b2 z hz.1, ?_⟩,
    fun z hz => ⟨b2 z (hh z hz).1, c1 z (hh z hz).1 (hh z hz).2⟩, fun z hz => hsym z (b1 hz)⟩
  · obtain ⟨h1, h0⟩ := hh z hz
    rw [hGF ⟨show (0 : ℝ) ≤ z.im from h0.le, b1 h1⟩]
    exact hFin z (hup z (hb₀ (b1 h1)) h0)
  · rcases (show 0 ≤ z.im from hz.2).lt_or_eq with h0 | h0
    · exact (c1 z hz.1 h0).le
    · show 0 ≤ (G z).im
      rw [hGF ⟨show (0 : ℝ) ≤ z.im from h0.le, b1 hz.1⟩, hreal z (b1 hz.1) h0.symm]

theorem locGFFEdge_chg (γ : ℝ) {U V : Window} {μ : Measure (Fld U)} {ψ : ℂ → ℂ} {I J : Set ℝ} {g : ℝ → ℝ}
    (hJ : FlatEdge U J) (hψ : EdgeChart ψ V U I J g) (H : LocGFFEdge U J μ) : LocGFFEdge V I (μ.map (chg γ V ψ)) := by
  refine locGFFEdge_of fun y hy => ?_
  obtain ⟨R, hR, h1⟩ := edge_pt H (hψ.2.2 y hy).1
  obtain ⟨h2, h3⟩ := h1 R le_rfl
  obtain ⟨s, hs, Ψ, k1, k2, k3, k4, k5, k6⟩ := exists_refl hJ hψ hy hR
  refine ⟨s, hs, k1, ?_⟩
  have hle : halfBallW y s ≤ V := k1
  have hc : Conf Ψ (halfBallW y s) (halfBallW (g y) R) :=
    ⟨k3.diff.mono (half_le _ _), k3.inj.mono (half_le _ _), k5⟩
  have h4 := domMixed_chg γ k3 k4 k5 k6 h3
  rw [Measure.map_map (measurable_chg γ hc) (Lib.N2_3R.measurable_restrictField h2)] at h4
  rw [Measure.map_map (Lib.N2_3R.measurable_restrictField hle) (measurable_chg γ hψ.1)]
  convert h4 using 2
  funext k
  show restrictField (halfBallW y s) (chg γ V ψ k) = chg γ (halfBallW y s) Ψ (restrictField (halfBallW (g y) R) k)
  rw [rest_chg γ hψ.1 hle, chg_rest γ hc h2]
  exact (chg_congr' γ k2 k).symm

/-- **The class is stable**: word for word `Anc.anc_3_text_closed`. -/
theorem closed_aux (γ : ℝ) {U V : Window} {μ : Measure (Fld U)} :
    (∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U) (u : Ω → ℂ → ℝ), SFinite P → AEMeasurable h P →
      (∀ z, Measurable fun ω => u ω z) →
      ((∀ ω, ContinuousOn (u ω) (points U)) → LocGFF U (P.map h) → LocGFF U (P.map fun ω => h ω + regular U (u ω))) ∧
      ∀ J : Set ℝ, FlatEdge U J → (∀ ω, ContinuousOn (u ω) (points U ∪ onLine J)) → LocGFFEdge U J (P.map h) →
        LocGFFEdge U J (P.map fun ω => h ω + regular U (u ω))) ∧
    (∀ ψ : ℂ → ℂ, Conf ψ V U → LocGFF U μ → LocGFF V (μ.map (chg γ V ψ))) ∧
    ∀ (ψ : ℂ → ℂ) (I J : Set ℝ) (g : ℝ → ℝ), FlatEdge U J → EdgeChart ψ V U I J g → LocGFFEdge U J μ →
      LocGFFEdge V I (μ.map (chg γ V ψ)) :=
  ⟨fun _ _ _ _ _ _ hh mu => ⟨fun cu H => locGFF_add' hh mu cu H, fun _ hJ cu H => locGFFEdge_add' hJ.1 hh mu cu H⟩,
    fun _ hψ H => locGFF_chg γ hψ H, fun _ _ _ _ hJ hψ H => locGFFEdge_chg γ hJ hψ H⟩

end MoT.S03S2
