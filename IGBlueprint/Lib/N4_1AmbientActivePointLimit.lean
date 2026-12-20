import IGBlueprint.Lib.N4_1AmbientActiveMean

/-! At an active point the actual old and image mean reads converge
along the common announcing sequence to their closed-cap values. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {q : ℝ} {w v : Word} {W V : ℝ≥0 → Ω → ℝ}
    {WL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {WR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {VL : Fin v.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin v.right.length → ℝ≥0 → Ω → ℝ}

theorem ambient_active_point_limit (ω : Ω)
    (hW : Continuous (W · ω)) (hWL : ∀ i, Continuous (WL i · ω)) (hWR : ∀ i, Continuous (WR i · ω))
    (hV : Continuous (V · ω)) (hVL : ∀ i, Continuous (VL i · ω)) (hVR : ∀ i, Continuous (VR i · ω))
    {T U : ℝ≥0} {z y : ℂ}
    (hz : z∈H\fwdHull (Ito.rpath (W · ω)) T)
    (hy : y∈H\fwdHull (Ito.rpath (V · ω)) U)
    {τ η : ℕ → ℝ≥0} (hτ : ∀ n, τ n≤T) (hη : ∀ n, η n≤U)
    (hτlim : Tendsto τ atTop (𝓝 T)) (hηlim : Tendsto η atTop (𝓝 U)) (c : ℝ) :
    let m₁ (t : ℝ≥0) := couplingMean q (Ito.rpath (W · ω)) t
      (ambientEvolutionMean q w W WL WR ω t) z
    let m₂ (t : ℝ≥0) := couplingMean q (Ito.rpath (V · ω)) t
      (ambientEvolutionMean q v V VL VR ω t) y
    Tendsto (fun n => m₂ (η n)-m₁ (τ n)-c) atTop (𝓝 (m₂ U-m₁ T-c)) := by
  intro m₁ m₂
  have h1 := ambient_active_evolution_mean_continuous (q:=q) ω hW hWL hWR hz
  have h2 := ambient_active_evolution_mean_continuous (q:=q) ω hV hVL hVR hy
  have hτ' : Tendsto (fun n => (τ n:ℝ)) atTop (𝓝[Icc 0 (T:ℝ)] (T:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto T).comp hτlim,
      Eventually.of_forall fun n => ⟨(τ n).coe_nonneg,NNReal.coe_le_coe.2 (hτ n)⟩⟩
  have hη' : Tendsto (fun n => (η n:ℝ)) atTop (𝓝[Icc 0 (U:ℝ)] (U:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto U).comp hηlim,
      Eventually.of_forall fun n => ⟨(η n).coe_nonneg,NNReal.coe_le_coe.2 (hη n)⟩⟩
  have h1' := (h1 T ⟨T.coe_nonneg,le_rfl⟩).tendsto.comp hτ'
  have h2' := (h2 U ⟨U.coe_nonneg,le_rfl⟩).tendsto.comp hη'
  have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have h := (h2'.sub h1').sub hc
  simpa only [Function.comp_def,Real.toNNReal_coe,m₁,m₂] using h

theorem ambient_lost_sequence_limit {τ : ℕ → ℝ≥0} {T : ℝ} {f : ℝ → ℝ} {m : ℕ → ℝ}
    (ht : ∀ n, (τ n:ℝ)<T) (hτ : Tendsto (fun n => (τ n:ℝ)) atTop (𝓝 T))
    (hLost : Tendsto f (𝓝[<] T) (𝓝 0))
    (hread : ∀ n, m n=-(f (τ n))) :
    Tendsto m atTop (𝓝 0) := by
  have h := hLost.comp (tendsto_nhdsWithin_iff.2 ⟨hτ,Eventually.of_forall ht⟩)
  have h' := h.neg
  rw [neg_zero] at h'
  exact h'.congr fun n => (hread n).symm

end IGBlueprint.Lib.N4_1
