import IGBlueprint.Lib.N10_1KeptPath

/-! Adaptedness and sampling on a compact kept interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1

variable {nL nR : ℕ} (K : CapObs nL nR)
open ProbabilityTheory InteractingSLE.Zhan IGBlueprint.Lib.N2_6
open scoped Classical
variable {Ω : Type*} (S : Proc Ω nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0)
  (M : ℝ) (n : ℕ)

variable {K S G T M n} {x r m : ℝ}
  {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

theorem stopped_meas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℝ≥0 → Ω → E} (hm : ∀ t, Measurable[𝓖 t] (Y t))
    (hc : ∀ ω, Continuous (Y · ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[𝓖 t] fun ω => Y (min t (τ ω)) ω := by
  have h := InteractingSLE.Ito.measurable_stopped_of_agree
    (X := Y) hτ hm MeasurableSet.univ (0 : E) (fun _ _ _ _ => rfl)
    (fun ω _ => (hc ω).continuousOn) t
  simpa only [mem_univ,↓reduceIte] using h

theorem measurable_readWidth
    (hm : ∀ t, Measurable[𝓖 t] (pack K S G T M n t))
    (hb : ∀ t, Measurable[𝓖 t] (S.Bg G t)) (t : ℝ≥0) :
    Measurable[𝓖 t] (readWidth K S G T M n t) :=
  (contDiff_cH K (n := 0)).continuous.measurable.comp ((hm t).prodMk (hb t))

namespace CapData
variable (D : CapData K S x r m)
include D

theorem terminal_meas (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n)
    (hm : ∀ t, Measurable[𝓖 t] (pack K S G T M n t))
    (hb : ∀ t, Measurable[𝓖 t] (S.Bg G t))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0))
    (hle : ∀ ω, τ ω ≤ capExit K S G T M n ω) :
    Measurable fun ω => livePhi K (packedX K S G T M n (τ ω) ω) := by
  have hX : Measurable fun ω => packedX K S G T M n (τ ω) ω := by
    have h := stopped_meas (Y := packedX K S G T M n)
      (fun t => (hm t).prodMk (hb t)) (continuous_packedX hG) hτ n
    have he (ω) : min (n : ℝ≥0) (τ ω) = τ ω :=
      min_eq_right ((hle ω).trans (capExit_le ω).2)
    simpa only [he] using h.mono (𝓖.le n) le_rfl
  have hsub (ω : Ω) : packedX K S G T M n (τ ω) ω ∈ liveRegion K :=
    keepSet_subset (packedX_mem D.sq_pos hG hinit (hle ω))
  exact (continuousOn_iff_continuous_restrict.mp
    (contDiffOn_livePhi D.hα D.hB (zero_le_one.trans D.hb)).continuousOn).measurable.comp
      (hX.subtype_mk (p := liveRegion K) (h := hsub))

theorem sampling [IsProbabilityMeasure P] (hG : ∀ ω ∈ G, S.Good T ω)
    (hinit : startPt S ∉ exitSet (liveRegion K) (ratioQ K) M n)
    (hm : ∀ t, Measurable[𝓖 t] (pack K S G T M n t))
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hσ : IsStoppingTime 𝓖 fun ω => (capExit K S G T M n ω : WithTop ℝ≥0)) :
    let V := fun t ω => livePhi K (packedX K S G T M n t ω)
    Integrable (fun ω => V (capExit K S G T M n ω) ω) P ∧
      (∫ ω, V (capExit K S G T M n ω) ω ∂P) ≤
        ∫ ω, V (driftStart K S G T M n x ω) ω ∂P := by
  intro V
  let σ := capExit K S G T M n
  let τ := driftStart K S G T M n x
  have hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0) :=
    stopping_widthStop (measurable_readWidth hm hB.2.1) (continuous_readWidth hG) hσ
  have hle (ω : Ω) : τ ω ≤ σ ω := widthStop_le _ _ _ _ _
  have hN (ω : Ω) : σ ω ≤ n := (capExit_le ω).2
  have hΛc := continuous_pack (K := K) (M := M) (n := n) hG
  have hB' := Proc.continuous_Bg hG
  have hΦ := contDiffOn_livePhi D.hα D.hB (zero_le_one.trans D.hb)
  have hKc := isCompact_keepSet (L := M) (n := n) (continuousOn_ratioQ K)
  have hi (ω : Ω) := (pack_eq_integral D.sq_pos hG ω (σ ω) (le_refl (σ ω))).1
  have he (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) :=
    (pack_eq_integral D.sq_pos hG ω t ht).2
  have hv := pack_variation D.sq_pos hG hinit
  have hk (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) :=
    packedX_mem D.sq_pos hG hinit ht
  have h0 (ω : Ω) : (pack K S G T M n 0 ω,S.Bg G 0 ω) = startPt S :=
    Prod.ext (pack_zero D.sq_pos hG ω) (Proc.Bg_zero D.sq_pos hG ω)
  have hmf := D.terminal_meas hG hinit hm hB.2.1 hσ (fun _ => le_rfl)
  have hmi := D.terminal_meas hG hinit hm hB.2.1 hτ hle
  have hU := isOpen_liveRegion K
  exact ⟨(stopped_identity (Λ := pack K S G T M n) (lam := packRate K S G T M n)
      hB hB' hU hΦ hKc keepSet_subset hσ hN (stopped_meas hm hΛc hσ)
      hi he hv hk h0 hmf).1,
    integral_stopped_le_two' (Λ := pack K S G T M n) (lam := packRate K S G T M n)
      hB hB' hU hΦ hKc keepSet_subset hτ hσ hle hN
      (stopped_meas hm hΛc hτ) (stopped_meas hm hΛc hσ)
      hi he hv hk h0 (D.ae_kept_drift hG hinit) hmi hmf⟩

end CapData
end IGBlueprint.Lib.N10_1
