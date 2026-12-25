import IGBlueprint.Lib.PrintedR4ALawCut
import IGBlueprint.Lib.PrintedR4AGlue
import InteractingSLE.Spec.Sec2.AddMarksInverse
import InteractingSLE.Spec.Sec2.RestartMarkov
import InteractingSLE.Spec.Theorem15Inputs

/-!
# The law of the driving function of a singular line

Two couplings have driving functions and force points of one law. Below the cutoff the change of
measure which removes the drift is read from the data of an evolution without drift, whose law is
fixed by uniqueness.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull fwdMap IsForwardSol)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.DriveLaw

open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec5 InteractingSLE.Girsanov

variable {nL nR m : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}

theorem measurableSet_state {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hW : AdaptedBefore 𝓕 ζ W) (hVL : ∀ i, AdaptedBefore 𝓕 ζ (VL i))
    (hVR : ∀ j, AdaptedBefore 𝓕 ζ (VR j)) (r : ℝ≥0) (A : Set (St nL nR)) (hA : MeasurableSet A) :
    MeasurableSet {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, (fun i => VL i r ω), fun j => VR j r ω) ∈ A} := by
  have hζ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := fun t => by
    simpa using hW t univ MeasurableSet.univ
  have hm : ∀ X : ℝ≥0 → Ω → ℝ, AdaptedBefore 𝓕 ζ X →
      Measurable fun ω => if (r : ℝ≥0∞) < ζ ω then X r ω else 0 := fun X hX =>
    (measurable_killed_of_adaptedBefore hX hζ r).mono (𝓕.le r) le_rfl
  have hf : Measurable fun ω => ((if (r : ℝ≥0∞) < ζ ω then W r ω else 0),
      (fun i => if (r : ℝ≥0∞) < ζ ω then VL i r ω else 0),
      fun j => if (r : ℝ≥0∞) < ζ ω then VR j r ω else 0) :=
    (hm W hW).prodMk ((measurable_pi_iff.2 fun i => hm _ (hVL i)).prodMk
      (measurable_pi_iff.2 fun j => hm _ (hVR j)))
  have e : {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, (fun i => VL i r ω), fun j => VR j r ω) ∈ A} =
      {ω | (r : ℝ≥0∞) < ζ ω} ∩ (fun ω => ((if (r : ℝ≥0∞) < ζ ω then W r ω else 0),
        (fun i => if (r : ℝ≥0∞) < ζ ω then VL i r ω else 0),
        fun j => if (r : ℝ≥0∞) < ζ ω then VR j r ω else 0)) ⁻¹' A := by
    ext ω
    refine and_congr_right fun h => ?_
    have h' : (r : ℝ≥0∞) < ζ ω := h
    simp only [mem_preimage, if_pos h']
  rw [e]
  exact (𝓕.le r _ (hζ r)).inter (hf hA)

/-- The joint state of a driving function and its force points. -/
def stt {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ω : Ω) (t : ℝ≥0) : St nL nR :=
  (W t ω, (fun i => VL i t ω), fun j => VR j t ω)

section One

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
  {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {G : Set Ω}
  (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G)

/-- The cutoff and the data before it. -/
def Xd (ts : Fin m → ℝ≥0) (z : ℂ) (N : ℕ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : Code nL nR m :=
  Phi ts z N (kd ts (stt W VL VR ω) (ζ ω))

include S

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
theorem measurable_Xd (ts : Fin m → ℝ≥0) (N : ℕ) : Measurable (Xd ts z N W VL VR ζ) :=
  (measurable_Phi ts z N).comp (measurable_kd ts (S := fun t ω => stt W VL VR ω t)
    (measurableSet_state S.adW S.adVL S.adVR))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
theorem Xd_eq (ts : Fin m → ℝ≥0) {N : ℕ} {ω : Ω} (hω : ω ∈ G) :
    Xd ts z N W VL VR ζ ω =
      (nu z W ζ G N ω, kd ts (stt W VL VR ω) (nu z W ζ G N ω : ℝ≥0∞)) := by
  have hτ : tauD z N (kd ts (stt W VL VR ω) (ζ ω)) = nu z W ζ G N ω := by
    refine tauD_kd (contW S hω) (S.path ω hω).1 (nu_le_N S N ω)
      (fun t ht => ⟨(of_lt_nu S hω ht).2.1, (of_lt_nu S hω ht).2.2⟩) (fun hN s hs hsζ => ?_)
    have him : (flow z W ω (nu z W ζ G N ω)).im ≤ 1 / (N : ℝ) := by
      rcases nu_mem S (N := N) hω with h | h | h
      · exact absurd h (not_le.2 hN)
      · exact absurd (lt_of_lt_of_le hsζ (h.trans (ENNReal.coe_le_coe.2 hs.le))) (lt_irrefl _)
      · exact h
    exact (anti_im S hω hs.le hsζ).trans him
  unfold Xd Phi
  rw [hτ, gate_kd ts _ (nu_le_zeta S N ω)]

/-- Under the new measure the data before the cutoff are those of the continued evolution. -/
theorem ae_Xd_eq_Y (ts : Fin m → ℝ≥0) {N : ℕ} (hN0 : 0 < N) (hN : 1 / (N : ℝ) < z.im) :
    ∀ᵐ ω ∂(Qm α β z P 𝓕 B W ζ G N), Xd ts z N W VL VR ζ ω =
      Phi ts z N (kd ts (stt (wY a α β ρL ρR z B W VL VR ζ G N)
        (vLY a α β ρL ρR z B W VL VR ζ G N) (vRY a α β ρL ρR z B W VL VR ζ G N) ω)
        (zY a α β ρL ρR z B W VL VR ζ G N ω)) := by
  have hQ := (girsanov S (α := α) (β := β) N).1
  filter_upwards [hQ.ac.ae_le S.Gae, ae_pathY S (α := α) (β := β) hN0 hN] with ω hω hY
  rw [Xd_eq S ts hω]
  set ν := nu z W ζ G N ω with hν
  set WY := wY a α β ρL ρR z B W VL VR ζ G N with hWY
  set VLY := vLY a α β ρL ρR z B W VL VR ζ G N with hVLY
  set VRY := vRY a α β ρL ρR z B W VL VR ζ G N with hVRY
  set ζY := zY a α β ρL ρR z B W VL VR ζ G N ω with hζY
  have hcY : ContinuousOn (fun s => WY s ω) {s | (s : ℝ≥0∞) < ζY} := hY.2.2.2.1
  have h0Y : WY 0 ω = 0 := hY.1
  have heq : ∀ t < ν, WY t ω = W t ω := fun t ht => (stateY_eq S ht).1
  have hltY : ∀ t < ν, (t : ℝ≥0∞) < ζY := fun t ht => lt_zY S ht
  have hflow : ∀ t < ν, fwdMap (fun s => (stt WY VLY VRY ω s.toNNReal).1) t z = flow z W ω t := by
    intro t ht
    refine Ito.fwdMap_congr_of_eqOn fun s hs => ?_
    have h : s.toNNReal ≤ t := (Real.toNNReal_le_toNNReal hs.2).trans_eq Real.toNNReal_coe
    exact heq _ (h.trans_lt ht)
  have hτ : tauD z N (kd ts (stt WY VLY VRY ω) ζY) = ν := by
    refine tauD_kd hcY h0Y (nu_le_N S N ω) (fun t ht => ⟨hltY t ht, ?_⟩) (fun hN' s hs hsζ => ?_)
    · rw [hflow t ht]
      exact (of_lt_nu S hω ht).2.2
    have hνζ : (ν : ℝ≥0∞) < ζ ω := by
      by_contra h
      have h' : ¬ (nu z W ζ G N ω : ℝ≥0∞) < ζ ω := h
      have e : ζY = (ν : ℝ≥0∞) := by rw [hζY, zY, if_neg h']
      rw [e] at hsζ
      exact absurd (ENNReal.coe_lt_coe.1 hsζ) (not_lt.2 hs.le)
    have hνY : (ν : ℝ≥0∞) < ζY := lt_trans (ENNReal.coe_lt_coe.2 hs) hsζ
    have hν0 : 0 < ν := nu_pos S hN0 hN hω
    have hWν : WY ν ω = W ν ω := by
      have h1 : ContinuousAt (fun s => WY s ω) ν := hcY.continuousAt
        ((isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds hνY)
      have h2 : ContinuousAt (fun s => W s ω) ν := (contW S hω).continuousAt
        ((isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds hνζ)
      have : NeBot (𝓝[<] ν) := nhdsLT_neBot_of_exists_lt ⟨0, hν0⟩
      refine tendsto_nhds_unique (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ν))) ?_
      refine (h2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (heq s hs).symm
    have him : (flow z W ω ν).im ≤ 1 / (N : ℝ) := by
      rcases nu_mem S (N := N) hω with h | h | h
      · exact absurd h (not_le.2 hN')
      · exact absurd (lt_of_lt_of_le hνζ h) (lt_irrefl _)
      · exact h
    set dY : ℝ → ℝ := fun r => (stt WY VLY VRY ω r.toNNReal).1 with hdY
    have hdYc : ContinuousOn dY (Icc 0 (s : ℝ)) :=
      hcY.comp continuous_real_toNNReal.continuousOn fun r hr =>
        lt_of_le_of_lt (ENNReal.coe_le_coe.2
          ((Real.toNNReal_le_toNNReal hr.2).trans_eq Real.toNNReal_coe)) hsζ
    by_cases hsol : ∃ u, IsForwardSol dY z s u
    swap
    · have e : fwdMap dY s z = 0 := by rw [fwdMap, dif_neg hsol]
      rw [e, Complex.zero_im]
      positivity
    have h1 := Ito.antitoneOn_im_fwdMap_of_continuousOn s.2 hdYc S.hz hsol
      ⟨ν.2, NNReal.coe_le_coe.2 hs.le⟩ ⟨s.2, le_rfl⟩ (NNReal.coe_le_coe.2 hs.le)
    have h2 : fwdMap dY ν z = flow z W ω ν := by
      refine Ito.fwdMap_congr_of_eqOn fun r hr => ?_
      have h : r.toNNReal ≤ ν := (Real.toNNReal_le_toNNReal hr.2).trans_eq Real.toNNReal_coe
      rcases h.eq_or_lt with h | h
      · show WY r.toNNReal ω = W r.toNNReal ω
        rw [h, hWν]
      · exact heq _ h
    refine h1.trans ?_
    show (fwdMap dY (ν : ℝ) z).im ≤ _
    rw [h2]
    exact him
  have hgate : kd ts (stt WY VLY VRY ω) (ν : ℝ≥0∞) = kd ts (stt W VL VR ω) (ν : ℝ≥0∞) := by
    funext i
    unfold kd
    split_ifs with h
    · have h' := stateY_eq S (a := a) (α := α) (β := β) (ρL := ρL) (ρR := ρR) (z := z) (B := B)
        (VL := VL) (VR := VR) (N := N) (ω := ω) (ENNReal.coe_lt_coe.1 h)
      refine congrArg Sum.inl (Prod.ext h'.1 (Prod.ext (funext h'.2.1) (funext h'.2.2)))
    · rfl
  have hle : (ν : ℝ≥0∞) ≤ ζY := by
    refine le_of_forall_lt fun c hc => ?_
    lift c to ℝ≥0 using ne_top_of_lt hc
    exact hltY c (ENNReal.coe_lt_coe.1 hc)
  unfold Phi
  rw [hτ, gate_kd ts _ hle, hgate]

/-- The continued process is an integrated evolution under the new measure. -/
theorem evolutionY {N : ℕ} (hN0 : 0 < N) (hN : 1 / (N : ℝ) < z.im) :
    IsIntegratedSLEEvolution a xL xR ρL ρR (Qm α β z P 𝓕 B W ζ G N) 𝓕
      (wY a α β ρL ρR z B W VL VR ζ G N) (vLY a α β ρL ρR z B W VL VR ζ G N)
      (vRY a α β ρL ρR z B W VL VR ζ G N) (be α β z B W ζ G N)
      (zY a α β ρL ρR z B W VL VR ζ G N) := by
  have hcat : ∀ (σ t : ℝ≥0) (f g : ℝ≥0 → ℝ) (c : ℝ), σ ≤ t →
      concatAt σ f c g t = c + g (t - σ) := fun σ t f g c h => by
    rw [concatAt, if_neg (not_lt.2 h)]
  refine ⟨(girsanov S (α := α) (β := β) N).2, fun t A hA => ?_, fun i t A hA => ?_,
    fun j t A hA => ?_, ae_pathY S hN0 hN⟩
  · refine adapted_Y S N t A hA W S.adW (fun x => x.1) measurable_fst _
      (fun ω s hs => (stateY_eq S hs).1) fun ω h h' => ?_
    rw [wY, if_pos h, hcat _ _ _ _ _ h']
    rfl
  · refine adapted_Y S N t A hA (VL i) (S.adVL i) (fun x => x.2.1 i)
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) _
      (fun ω s hs => (stateY_eq S hs).2.1 i) fun ω h h' => ?_
    rw [vLY, if_pos h, hcat _ _ _ _ _ h']
    rfl
  · refine adapted_Y S N t A hA (VR j) (S.adVR j) (fun x => x.2.2 j)
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)) _
      (fun ω s hs => (stateY_eq S hs).2.2 j) fun ω h h' => ?_
    rw [vRY, if_pos h, hcat _ _ _ _ _ h']
    rfl

/-- The law of the data before the cutoff is that read from any evolution without drift. -/
theorem law_Xd (ts : Fin m → ℝ≥0) {N : ℕ} (hN0 : 0 < N) (hN : 1 / (N : ℝ) < z.im)
    {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {𝓕₀ : Filtration ℝ≥0 m₀} {W₀ : ℝ≥0 → Ω₀ → ℝ} {VL₀ : Fin nL → ℝ≥0 → Ω₀ → ℝ}
    {VR₀ : Fin nR → ℝ≥0 → Ω₀ → ℝ} {B₀ : ℝ≥0 → Ω₀ → ℝ} {ζ₀ : Ω₀ → ℝ≥0∞}
    (h₀ : IsIntegratedSLEEvolution a xL xR ρL ρR P₀ 𝓕₀ W₀ VL₀ VR₀ B₀ ζ₀) :
    (Qm α β z P 𝓕 B W ζ G N).map (Xd ts z N W VL VR ζ) =
      (P₀.map fun ω => kd ts (stt W₀ VL₀ VR₀ ω) (ζ₀ ω)).map (Phi ts z N) := by
  have := (girsanov S (α := α) (β := β) N).1.isProb
  have hY := evolutionY S (α := α) (β := β) hN0 hN
  have hmY : Measurable fun ω => kd ts (stt (wY a α β ρL ρR z B W VL VR ζ G N)
      (vLY a α β ρL ρR z B W VL VR ζ G N) (vRY a α β ρL ρR z B W VL VR ζ G N) ω)
      (zY a α β ρL ρR z B W VL VR ζ G N ω) :=
    measurable_kd ts (S := fun t ω => stt _ _ _ ω t) (measurableSet_state hY.2.1 hY.2.2.1
      hY.2.2.2.1)
  have hm0 : Measurable fun ω => kd ts (stt W₀ VL₀ VR₀ ω) (ζ₀ ω) :=
    measurable_kd ts (S := fun t ω => stt _ _ _ ω t) (measurableSet_state h₀.2.1 h₀.2.2.1
      h₀.2.2.2.1)
  have e := map_kd_eq S.ha S.hF ts hY h₀ hmY hm0
  rw [Measure.map_congr (ae_Xd_eq_Y S ts hN0 hN)]
  have e2 := Measure.map_map (μ := Qm α β z P 𝓕 B W ζ G N) (measurable_Phi (nL := nL)
    (nR := nR) ts z N) hmY
  exact e2.symm.trans (congrArg (Measure.map (Phi ts z N)) e)

/-! ### The Riemann sums -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
theorem noise_be {N : ℕ} (hN0 : 0 < N) {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0}
    (ht : t < nu z W ζ G N ω) :
    noise a ρL xL ρR xR (stt W VL VR ω t) = be α β z B W ζ G N t ω := by
  have htζ := (of_lt_nu S hω ht).2.1
  obtain ⟨-, -, -, -, -, -, -, hode, -⟩ := S.path ω hω
  have key : ∀ (ρ x v : ℝ) (V : ℝ≥0 → ℝ),
      v = x + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal ω) →
      (∫ s in (0 : ℝ)..t, ρ / (W s.toNNReal ω - V s.toNNReal)) = -(ρ * (v - x) / 2) := by
    intro ρ x v V h
    have e : (fun s : ℝ => ρ / (W s.toNNReal ω - V s.toNNReal)) =
        fun s => -(ρ / 2) * (2 / (V s.toNNReal - W s.toNNReal ω)) := by
      funext s
      rw [← neg_sub (V s.toNNReal), div_neg]
      ring
    rw [e, intervalIntegral.integral_const_mul, h]
    ring
  have hL : ∀ i, (∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal ω - VL i s.toNNReal ω)) =
      -(ρL i * (VL i t ω - xL i) / 2) := fun i =>
    key _ _ _ (fun r => VL i r ω) ((hode t htζ).1 i).2
  have hR : ∀ j, (∫ s in (0 : ℝ)..t, ρR j / (W s.toNNReal ω - VR j s.toNNReal ω)) =
      -(ρR j * (VR j t ω - xR j) / 2) := fun j =>
    key _ _ _ (fun r => VR j r ω) ((hode t htζ).2 j).2
  have h := eqn_be S hN0 hω ht
  simp only [hL, hR, Finset.sum_neg_distrib] at h
  unfold noise stt
  rw [div_eq_iff (Real.sqrt_pos.2 S.ha).ne']
  try dsimp only
  linear_combination h

omit [𝓕.IsRightContinuous] in
/-- The Riemann sums read from the data approximate the stochastic integral of the drift. -/
theorem tendsto_RX (ts : Fin m → ℝ≥0) {N : ℕ} (hN0 : 0 < N) :
    TendstoInMeasure (Qm α β z P 𝓕 B W ζ G N)
      (fun M ω => RX a α β z ρL xL ρR xR M (Xd ts z N W VL VR ζ ω)) atTop
      (stochIntegral (Qm α β z P 𝓕 B W ζ G N) 𝓕 (be α β z B W ζ G N)
        (th α β z W ζ G N) (N + 1)) := by
  obtain ⟨hQ, hbm⟩ := girsanov S (α := α) (β := β) N
  have := hQ.isProb
  set Q := Qm α β z P 𝓕 B W ζ G N with hQd
  set θ := th α β z W ζ G N with hθ
  set b := be α β z B W ζ G N with hb
  set I := stochIntegral Q 𝓕 b θ (N + 1) with hI
  have hreg : IsRiemannRegular Q θ := hQ.ac.ae_le (regular_th S (α := α) (β := β) N)
  have hsum := tendstoInMeasure_riemannSum (isFilteredPreBrownian_of_isFilteredBrownianReal hbm)
    (progressive_th (α := α) (β := β) S N).stronglyAdapted (abs_th_le S N) hreg (N + 1)
  set D : ℕ → Ω → ℝ := fun M ω =>
    RX a α β z ρL xL ρR xR M (Xd ts z N W VL VR ζ ω) - riemannSum b θ M (N + 1) ω with hD
  have hD0 : ∀ᵐ ω ∂Q, Tendsto (fun M => D M ω) atTop (𝓝 0) := by
    filter_upwards [hQ.ac.ae_le S.Gae] with ω hω
    set ν := nu z W ζ G N ω with hν
    set Δ : ℕ → ℕ → ℝ := fun M i =>
      b (min (dyad M (i + 1)) (N + 1)) ω - b (min (dyad M i) (N + 1)) ω with hΔ
    have hterm : ∀ M, D M ω = -∑ i ∈ Finset.range (cells M),
        if ν ≤ dyad M (i + 1) ∧ dyad M i ≤ ν then θ (dyad M i) ω * Δ M i else 0 := by
      intro M
      simp only [hD]
      rw [Xd_eq S ts hω, RX_kd (contW S hω |>.mono fun s hs =>
        lt_of_lt_of_le hs (nu_le_zeta S N ω)) (S.path ω hω).1, riemannSum, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (if dyad M (i + 1) < ν then _ else 0) - θ (dyad M i) ω * Δ M i = _
      have hmono : dyad M i ≤ dyad M (i + 1) := by
        unfold dyad; gcongr; omega
      have hνN : ν ≤ N := nu_le_N S N ω
      by_cases h : dyad M (i + 1) < ν
      · have hi : dyad M i < ν := lt_of_le_of_lt hmono h
        have h1 : dyad M (i + 1) ≤ N + 1 := (h.le.trans hνN).trans (le_self_add)
        rw [if_pos h, if_neg (show ¬ (ν ≤ dyad M (i + 1) ∧ dyad M i ≤ ν) from
          fun h' => absurd h'.1 (not_le.2 h)), neg_zero, sub_eq_zero]
        have e1 := noise_be S (α := α) (β := β) hN0 hω h
        have e2 := noise_be S (α := α) (β := β) hN0 hω hi
        have e3 := th_eq S (α := α) (β := β) hN0 hω hi
        show thf α β (flow z W ω (dyad M i)) * _ = _
        rw [e1, e2, ← e3]
        simp only [hΔ, min_eq_left h1, min_eq_left (hmono.trans h1)]
        rfl
      · rw [if_neg h, zero_sub]
        by_cases h' : dyad M i ≤ ν
        · rw [if_pos (And.intro (not_lt.1 h) h')]
        · rw [if_neg (show ¬ (ν ≤ dyad M (i + 1) ∧ dyad M i ≤ ν) from fun h'' => h' h''.2), hθ, th_zero S (not_le.1 h'), zero_mul]
    set k : ℕ → ℕ := fun M => flr M ν with hk
    have hbound : ∀ M, ‖D M ω‖ ≤ Cb α β N * (|Δ M (k M - 1)| + |Δ M (k M)|) := by
      intro M
      have hC := Cb_nonneg α β N
      rw [hterm M, norm_neg, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ i ∈ Finset.range (cells M),
          |if ν ≤ dyad M (i + 1) ∧ dyad M i ≤ ν then θ (dyad M i) ω * Δ M i else 0| ≤
            if i ∈ ({k M - 1, k M} : Finset ℕ) then Cb α β N * |Δ M i| else 0 := by
        intro i _
        by_cases h : ν ≤ dyad M (i + 1) ∧ dyad M i ≤ ν
        · have h2 : (0 : ℝ≥0) < 2 ^ M := by positivity
          have hik : i ≤ k M := by
            refine Nat.le_floor ?_
            have := h.2
            unfold dyad at this
            rwa [div_le_iff₀ h2] at this
          have hki : k M ≤ i + 1 := by
            have := h.1
            unfold dyad at this
            rw [le_div_iff₀ h2] at this
            exact Nat.floor_le_of_le this
          have hmem : i ∈ ({k M - 1, k M} : Finset ℕ) := by
            rw [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [if_pos h, if_pos hmem, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_th_le S N _ ω) (abs_nonneg _)
        · rw [if_neg h, abs_zero]
          split_ifs
          exacts [mul_nonneg hC (abs_nonneg _), le_rfl]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_ite_mem]
      refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun i _ _ => mul_nonneg hC (abs_nonneg _)).trans ?_
      rw [mul_add]
      by_cases h : k M - 1 = k M
      · rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
        exact le_add_of_nonneg_left (mul_nonneg hC (abs_nonneg _))
      · rw [Finset.sum_pair h]
    have hd0 : Tendsto (fun M => dyad M (k M)) atTop (𝓝 ν) := tendsto_dyad_flr ν
    have hd1 : Tendsto (fun M => dyad M (k M + 1)) atTop (𝓝 ν) := (tendsto_dyad_above ν).2
    have hdm : Tendsto (fun M => dyad M (k M - 1)) atTop (𝓝 ν) := by
      have h2 : Tendsto (fun M => dyad M (k M) - (1 / 2) ^ M) atTop (𝓝 ν) := by
        have h := hd0.sub (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0))
          (by rw [div_lt_one two_pos]; exact one_lt_two))
        rwa [tsub_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 hd0 (fun M => ?_) (fun M => ?_)
      · rw [tsub_le_iff_right]
        unfold dyad
        have e : ((1 : ℝ≥0) / 2) ^ M = 1 / 2 ^ M := by rw [div_pow, one_pow]
        rw [e, ← add_div]
        refine div_le_div_of_nonneg_right ?_ bot_le
        have : k M ≤ (k M - 1) + 1 := by omega
        exact_mod_cast this
      · unfold dyad; gcongr; omega
    have hbc : ∀ d : ℕ → ℝ≥0, Tendsto d atTop (𝓝 ν) →
        Tendsto (fun M => b (min (d M) (N + 1)) ω) atTop (𝓝 (b ν ω)) := by
      intro d hd
      have h := hd.min (tendsto_const_nhds (x := (N + 1 : ℝ≥0)))
      rw [min_eq_left ((nu_le_N S N ω).trans le_self_add)] at h
      exact (cont_be S N ω).continuousAt.tendsto.comp h
    have hΔ1 : Tendsto (fun M => Δ M (k M - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M => dyad M (k M - 1 + 1)) atTop (𝓝 ν) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd0 hd1 (fun M => ?_) (fun M => ?_)
        · unfold dyad; gcongr; omega
        · unfold dyad; gcongr; omega
      have h := (hbc _ h1).sub (hbc _ hdm)
      rwa [sub_self] at h
    have hΔ2 : Tendsto (fun M => Δ M (k M)) atTop (𝓝 0) := by
      have h := (hbc _ hd1).sub (hbc _ hd0)
      rwa [sub_self] at h
    refine squeeze_zero_norm hbound ?_
    simpa using (hΔ1.abs.add hΔ2.abs).const_mul (Cb α β N)
  have hDm : ∀ M, AEStronglyMeasurable (D M) Q := by
    intro M
    have h1 : Measurable fun ω => RX a α β z ρL xL ρR xR M (Xd ts z N W VL VR ζ ω) :=
      (measurable_RX a α β z ρL xL ρR xR M).comp (measurable_Xd S ts N)
    have h2 : Measurable (riemannSum b θ M (N + 1)) := by
      unfold riemannSum
      refine Finset.measurable_fun_sum _ fun i _ => ?_
      have hbm' : ∀ t, Measurable (b t) := fun t => (hbm.2.1 t).mono (𝓕.le t) le_rfl
      have hθm : ∀ t, Measurable (θ t) := fun t =>
        (((progressive_th (α := α) (β := β) S N).stronglyAdapted t).measurable).mono (𝓕.le t) le_rfl
      exact (hθm _).mul ((hbm' _).sub (hbm' _))
    exact (h1.sub h2).aestronglyMeasurable
  have hDμ := tendstoInMeasure_of_tendsto_ae hDm (g := fun _ => (0 : ℝ)) hD0
  rw [tendstoInMeasure_iff_norm] at hsum hDμ ⊢
  intro ε hε
  have h := (hsum (ε / 2) (half_pos hε)).add (hDμ (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun M => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union, sub_zero] at hω ⊢
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  have e : RX a α β z ρL xL ρR xR M (Xd ts z N W VL VR ζ ω) - I ω =
      (riemannSum b θ M (N + 1) ω - I ω) + D M ω := by simp only [hD]; ring
  rw [e] at hω
  exact absurd hω (not_le.2 ((norm_add_le _ _).trans_lt (by linarith [hc.1, hc.2])))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
theorem qX_eq (ts : Fin m → ℝ≥0) {N : ℕ} (hN0 : 0 < N) {ω : Ω} (hω : ω ∈ G) :
    qX α β z (Xd ts z N W VL VR ζ ω) = quadInt (th α β z W ζ G N) (N + 1) ω := by
  set ν := nu z W ζ G N ω with hν
  set θ := th α β z W ζ G N with hθ
  have hθc : ∀ u : ℝ, 0 < u → u < (ν : ℝ) → Tendsto
      (fun M => θ (Real.toNNReal ((dyad M (flr M u.toNNReal) : ℝ≥0) : ℝ)) ω) atTop
      (𝓝 (θ u.toNNReal ω)) := by
    intro u hu0 huν
    have hun : u.toNNReal < ν := (Real.toNNReal_lt_iff_lt_coe hu0.le).2 huν
    have huζ := (of_lt_nu S hω hun).2.1
    have hlt : ∀ M, dyad M (flr M u.toNNReal) < ν := fun M =>
      lt_of_le_of_lt (dyad_flr_le M _) hun
    have hU : ∀ s < ν, θ s ω = Ud α β z W ζ G s ω := by
      intro s hs
      rw [hθ, th_eq S hN0 hω hs, Ud, if_pos ⟨hω, (of_lt_nu S hω hs).2.1⟩]
    have hc : ContinuousAt (fun s => Ud α β z W ζ G s ω) u.toNNReal := (cont_Ud S hω).continuousAt
      ((isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds huζ)
    have h := hc.tendsto.comp (tendsto_dyad_flr u.toNNReal)
    rw [hU _ hun]
    refine h.congr fun M => ?_
    rw [Real.toNNReal_coe, hU _ (hlt M), Function.comp_apply]
  rw [Xd_eq S ts hω, qX_kd (contW S hω |>.mono fun s hs => lt_of_lt_of_le hs (nu_le_zeta S N ω))
    (S.path ω hω).1 α β (θ := fun u => θ u.toNNReal ω) (fun t ht => by
      simp only [Real.toNNReal_coe]
      rw [hθ, th_eq S hN0 hω ht]
      rfl) hθc]
  unfold quadInt
  have hT : (0 : ℝ) ≤ ((N + 1 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ u : ℝ, u ≠ (ν : ℝ) := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with u hu
  have hνN : (ν : ℝ) < ((N + 1 : ℝ≥0) : ℝ) := by
    have : ν < (N : ℝ≥0) + 1 := lt_of_le_of_lt (nu_le_N S N ω) (lt_add_one _)
    exact_mod_cast this
  unfold indicator
  by_cases h0 : 0 < u
  swap
  · simp [h0]
  rcases lt_or_gt_of_ne hu with h | h
  · rw [if_pos (And.intro h0 h)]
    split_ifs with h1
    · rfl
    · exact absurd (show u ∈ Ioc (0 : ℝ) ((N + 1 : ℝ≥0) : ℝ) from ⟨h0, (h.trans hνN).le⟩) h1
  · have hz : θ u.toNNReal ω = 0 := by
      rw [hθ]
      exact th_zero S ((Real.lt_toNNReal_iff_coe_lt).2 h)
    rw [if_neg (show ¬ (0 < u ∧ u < (ν : ℝ)) from fun h' => absurd h'.2 (not_lt.2 h.le))]
    split_ifs
    · show (0 : ℝ) = θ u.toNNReal ω ^ 2
      rw [hz]; norm_num
    · rfl

/-- The set of data with all the values asked for. -/
def Sset (A : Fin m → Set (St nL nR)) : Set (Code nL nR m) :=
  {x | ∀ j, x.2 (.inr j) ∈ Sum.inl '' A j}

omit S in
/-- The change of measure read through the law of the data and of the stochastic integral, for any
bounded drift whose quadratic term is a function of the data. -/
theorem measure_preimage_eq_lintegral_map {E : Type*} [MeasurableSpace E] {θ : ℝ≥0 → Ω → ℝ}
    (hBF : IsFilteredBrownianReal 𝓕 B P) (hθ : IsStronglyProgressive 𝓕 θ) {C : ℝ}
    (hθb : ∀ t ω, |θ t ω| ≤ C) (hθreg : IsRiemannRegular P θ) {T : ℝ≥0}
    (hθT : ∀ t ω, T ≤ t → θ t ω = 0) {X : Ω → E} (hX : Measurable X) {A : Set E}
    (hA : MeasurableSet A) {q : E → ℝ} (hq : Measurable q)
    (hqX : ∀ᵐ ω ∂(girsanovMeasure P 𝓕 B θ T), quadInt θ T ω = q (X ω))
    (hI : AEStronglyMeasurable (fun ω => stochIntegral (girsanovMeasure P 𝓕 B θ T) 𝓕
      (girsanovProcess B θ) θ T ω) (girsanovMeasure P 𝓕 B θ T)) :
    P (X ⁻¹' A) =
      ∫⁻ p, (Prod.fst ⁻¹' A).indicator
          (fun p : E × ℝ => ENNReal.ofReal (Real.exp (p.2 - q p.1 / 2))) p
        ∂((girsanovMeasure P 𝓕 B θ T).map fun ω => (X ω,
          stochIntegral (girsanovMeasure P 𝓕 B θ T) 𝓕 (girsanovProcess B θ) θ T ω)) := by
  have hG : Measurable ((Prod.fst ⁻¹' A).indicator
      (fun p : E × ℝ => ENNReal.ofReal (Real.exp (p.2 - q p.1 / 2)))) :=
    (((measurable_snd.sub ((hq.comp measurable_fst).div_const 2)).exp
      ).ennreal_ofReal).indicator (hA.preimage measurable_fst)
  rw [measure_preimage_eq_lintegral_girsanov hBF hθ hθb hθreg hθT hX hA,
    lintegral_map' hG.aemeasurable (hX.aemeasurable.prodMk hI.aemeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [hqX] with ω hω
  simp only [indicator_apply, mem_preimage, hω]

/-- The probability of the values before the cutoff, through the law of the data and of the
stochastic integral. -/
theorem measure_Xd (ts : Fin m → ℝ≥0) {N : ℕ} (hN0 : 0 < N) {A : Fin m → Set (St nL nR)}
    (hA : ∀ j, MeasurableSet (A j)) :
    P (Xd ts z N W VL VR ζ ⁻¹' Sset A) =
      ∫⁻ p, (Prod.fst ⁻¹' Sset A).indicator
          (fun p : Code nL nR m × ℝ => ENNReal.ofReal (Real.exp (p.2 - qX α β z p.1 / 2))) p
        ∂((Qm α β z P 𝓕 B W ζ G N).map fun ω => (Xd ts z N W VL VR ζ ω,
          stochIntegral (Qm α β z P 𝓕 B W ζ G N) 𝓕 (be α β z B W ζ G N)
            (th α β z W ζ G N) (N + 1) ω)) := by
  have hS : MeasurableSet (Sset (nL := nL) (nR := nR) A) := by
    have e : Sset (nL := nL) (nR := nR) A =
        ⋂ j, (fun x : Code nL nR m => x.2 (.inr j)) ⁻¹' (Sum.inl '' A j) := by
      ext x; simp [Sset]
    rw [e]
    exact MeasurableSet.iInter fun j =>
      ((measurable_pi_apply _).comp measurable_snd) (measurableSet_inl_image.2 (hA j))
  have hθ0 : ∀ t ω, (N + 1 : ℝ≥0) ≤ t → th α β z W ζ G N t ω = 0 := fun t ω ht =>
    th_zero S (lt_of_lt_of_le (lt_of_le_of_lt (nu_le_N S N ω) (lt_add_one _)) ht)
  obtain ⟨hQ, -⟩ := girsanov S (α := α) (β := β) N
  have hI := (tendsto_RX S (α := α) (β := β) ts hN0).aestronglyMeasurable fun M =>
    ((measurable_RX a α β z ρL xL ρR xR M).comp (measurable_Xd S ts N)).aestronglyMeasurable
  have hq : ∀ᵐ ω ∂(Qm α β z P 𝓕 B W ζ G N), quadInt (th α β z W ζ G N) (N + 1) ω =
      qX α β z (Xd ts z N W VL VR ζ ω) := by
    filter_upwards [hQ.ac.ae_le S.Gae] with ω hω
    exact (qX_eq S (α := α) (β := β) ts hN0 hω).symm
  exact measure_preimage_eq_lintegral_map S.bm (progressive_th (α := α) (β := β) S N)
    (abs_th_le S N) (regular_th S N) hθ0 (measurable_Xd S ts N) hS (measurable_qX α β z) hq hI

end One

/-! ### Two couplings -/

/-- A coupling on an extended space. -/
structure Ext (a α β : ℝ) (z : ℂ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) where
  Ω' : Type
  m : MeasurableSpace Ω'
  P' : Measure Ω'
  prob : IsProbabilityMeasure P'
  pr : Ω' → Ω
  mp : MeasurePreserving pr P' P
  𝓕 : Filtration ℝ≥0 m
  rc : 𝓕.IsRightContinuous
  B : ℝ≥0 → Ω' → ℝ
  G : Set Ω'
  S : Setup a α β z xL xR ρL ρR P' 𝓕 B (fun t ω => W t (pr ω)) (fun i t ω => VL i t (pr ω))
    (fun j t ω => VR j t (pr ω)) (fun ω => ζ (pr ω)) G

theorem exists_ext (ha : 0 < a) (hz : 0 < z.im) (hF : IsOrderedForceWord xL xR)
    (nd : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, SingularPath xL xR ρL ρR z (W · ω) (fun i => (VL i · ω))
      (fun j => (VR j · ω)) (ζ ω))
    {Ω' : Type} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {pr : Ω' → Ω} (mp : MeasurePreserving pr P' P) {𝓕 : Filtration ℝ≥0 m'} {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P')
    (hW : AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => W t (pr ω)))
    (hVL : ∀ i, AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => VL i t (pr ω)))
    (hVR : ∀ j, AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => VR j t (pr ω)))
    (heq : ∀ᵐ ω ∂P', ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ (pr ω) →
      W t (pr ω) = Real.sqrt a * B t ω
        + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal (pr ω) - VL i s.toNNReal (pr ω)))
        + (∑ j, ∫ s in (0 : ℝ)..t, ρR j / (W s.toNNReal (pr ω) - VR j s.toNNReal (pr ω)))
        + Real.sqrt a * ∫ s in (0 : ℝ)..t,
            thf α β (fwdMap (fun r => W r.toNNReal (pr ω)) s z)) :
    Nonempty (Ext a α β z xL xR ρL ρR P W VL VR ζ) := by
  obtain ⟨B', -, hBc, hB', hae⟩ := Sec2.Restart.exists_continuous_version hB
  set 𝓖 := InteractingSLE.usualAugmentation 𝓕 P' with h𝓖
  have hgood : ∀ᵐ ω ∂P', SingularPath xL xR ρL ρR z (fun t => W t (pr ω))
        (fun i t => VL i t (pr ω)) (fun j t => VR j t (pr ω)) (ζ (pr ω)) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ (pr ω) →
        W t (pr ω) = Real.sqrt a * B' t ω
          + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal (pr ω) - VL i s.toNNReal (pr ω)))
          + (∑ j, ∫ s in (0 : ℝ)..t, ρR j / (W s.toNNReal (pr ω) - VR j s.toNNReal (pr ω)))
          + Real.sqrt a * ∫ s in (0 : ℝ)..t,
              thf α β (fwdMap (fun r => W r.toNNReal (pr ω)) s z) := by
    filter_upwards [mp.quasiMeasurePreserving.ae hpath, heq, hae] with ω h1 h2 h3
    refine ⟨h1, fun t ht => ?_⟩
    rw [h3 t]
    exact h2 t ht
  obtain ⟨M, hMsub, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hle : ∀ s, 𝓕 s ≤ 𝓖 s := fun s => Ito.le_usualAugmentation 𝓕 P' s
  have had : ∀ X : ℝ≥0 → Ω' → ℝ, AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) X →
      AdaptedBefore 𝓖 (fun ω => ζ (pr ω)) X := fun X hX t A hA => hle t _ (hX t A hA)
  refine ⟨{ Ω' := Ω', m := m', P' := P', prob := inferInstance, pr := pr, mp := mp, 𝓕 := 𝓖,
            rc := Ito.isRightContinuous_usualAugmentation 𝓕 P', B := B', G := Mᶜ, S := ?_ }⟩
  have hGgood : ∀ ω ∈ Mᶜ, _ := fun ω hω => by_contra fun h => hω (hMsub h)
  exact
    { ha := ha
      hz := hz
      hF := hF
      nd := nd
      bm := hB'
      Bc := hBc
      adW := had _ hW
      adVL := fun i => had _ (hVL i)
      adVR := fun j => had _ (hVR j)
      Gm := (Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓕) hMm hM0 0).compl
      Gae := measure_eq_zero_iff_ae_notMem.1 hM0
      path := fun ω hω => (hGgood ω hω).1
      eqn := fun ω hω => (hGgood ω hω).2 }

/-- Below the cutoffs, two couplings give the values one probability. -/
theorem measure_below_eq (ts : Fin m → ℝ≥0) {A : Fin m → Set (St nL nR)}
    (hA : ∀ j, MeasurableSet (A j)) {N : ℕ} (hN0 : 0 < N) (hN : 1 / (N : ℝ) < z.im)
    {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {W₁ : ℝ≥0 → Ω₁ → ℝ}
    {VL₁ : Fin nL → ℝ≥0 → Ω₁ → ℝ} {VR₁ : Fin nR → ℝ≥0 → Ω₁ → ℝ} {ζ₁ : Ω₁ → ℝ≥0∞}
    (E₁ : Ext a α β z xL xR ρL ρR P₁ W₁ VL₁ VR₁ ζ₁)
    {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} {W₂ : ℝ≥0 → Ω₂ → ℝ}
    {VL₂ : Fin nL → ℝ≥0 → Ω₂ → ℝ} {VR₂ : Fin nR → ℝ≥0 → Ω₂ → ℝ} {ζ₂ : Ω₂ → ℝ≥0∞}
    (E₂ : Ext a α β z xL xR ρL ρR P₂ W₂ VL₂ VR₂ ζ₂) :
    letI := E₁.m
    letI := E₂.m
    E₁.P' (Xd ts z N (fun t ω => W₁ t (E₁.pr ω)) (fun i t ω => VL₁ i t (E₁.pr ω))
        (fun j t ω => VR₁ j t (E₁.pr ω)) (fun ω => ζ₁ (E₁.pr ω)) ⁻¹' Sset A) =
      E₂.P' (Xd ts z N (fun t ω => W₂ t (E₂.pr ω)) (fun i t ω => VL₂ i t (E₂.pr ω))
        (fun j t ω => VR₂ j t (E₂.pr ω)) (fun ω => ζ₂ (E₂.pr ω)) ⁻¹' Sset A) := by
  letI := E₁.m
  letI := E₂.m
  have := E₁.prob
  have := E₂.prob
  have := E₁.rc
  have := E₂.rc
  have S₁ := E₁.S
  have S₂ := E₂.S
  obtain ⟨Ω₀, m₀, P₀, hP₀, 𝓕₀, W₀, VL₀, VR₀, B₀, ζ₀, h₀⟩ :=
    exists_isIntegratedSLEEvolution_assembled (ρL := ρL) (ρR := ρR) S₁.ha S₁.hF
  have := (girsanov S₁ (α := α) (β := β) N).1.isProb
  have := (girsanov S₂ (α := α) (β := β) N).1.isProb
  have hlaw := (law_Xd S₁ (α := α) (β := β) ts hN0 hN h₀).trans
    (law_Xd S₂ (α := α) (β := β) ts hN0 hN h₀).symm
  have hmap := map_prod_eq_of_tendstoInMeasure (measurable_Xd S₁ ts N) (measurable_Xd S₂ ts N)
    hlaw (measurable_RX a α β z ρL xL ρR xR) (tendsto_RX S₁ (α := α) (β := β) ts hN0)
    (tendsto_RX S₂ (α := α) (β := β) ts hN0)
  rw [measure_Xd S₁ (α := α) (β := β) ts hN0 hA, measure_Xd S₂ (α := α) (β := β) ts hN0 hA, hmap]

/-- The values at finitely many times along the life of a coupling, as a limit over the cutoffs. -/
theorem tendsto_below (ts : Fin m → ℝ≥0) {A : Fin m → Set (St nL nR)}
    (hA : ∀ j, MeasurableSet (A j)) {N₀ : ℕ} (hN0 : 0 < N₀) (hN : 1 / (N₀ : ℝ) < z.im)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (E : Ext a α β z xL xR ρL ρR P W VL VR ζ)
    (hE : MeasurableSet {ω | ∀ j, (ts j : ℝ≥0∞) < ζ ω ∧ stt W VL VR ω (ts j) ∈ A j}) :
    letI := E.m
    Tendsto (fun k => E.P' (Xd ts z (N₀ + k) (fun t ω => W t (E.pr ω))
        (fun i t ω => VL i t (E.pr ω)) (fun j t ω => VR j t (E.pr ω)) (fun ω => ζ (E.pr ω)) ⁻¹'
          Sset A)) atTop
      (𝓝 (P {ω | ∀ j, (ts j : ℝ≥0∞) < ζ ω ∧ stt W VL VR ω (ts j) ∈ A j})) := by
  letI := E.m
  have S := E.S
  set W' : ℝ≥0 → E.Ω' → ℝ := fun t ω => W t (E.pr ω) with hW'
  set ζ' : E.Ω' → ℝ≥0∞ := fun ω => ζ (E.pr ω) with hζ'
  set F : ℕ → Set E.Ω' := fun k => {ω | ω ∈ E.G ∧ ∀ j, ts j < nu z W' ζ' E.G (N₀ + k) ω ∧
    stt W VL VR (E.pr ω) (ts j) ∈ A j} with hF
  have hinv : ∀ k : ℕ, 1 / ((N₀ + k : ℕ) : ℝ) < z.im := fun k => by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (Nat.cast_pos.2 hN0) ?_) hN
    exact_mod_cast Nat.le_add_right N₀ k
  have hXF : ∀ k, (Xd ts z (N₀ + k) W' (fun i t ω => VL i t (E.pr ω))
      (fun j t ω => VR j t (E.pr ω)) ζ' ⁻¹' Sset A : Set E.Ω') =ᵐ[E.P'] F k := by
    intro k
    filter_upwards [S.Gae] with ω hω
    refine propext ?_
    show Xd ts z (N₀ + k) _ _ _ _ ω ∈ Sset A ↔ ω ∈ F k
    rw [Xd_eq S ts hω]
    simp only [Sset, hF, mem_ofPred_eq, hω, true_and]
    refine forall_congr' fun j => ?_
    have e : (tm ts (.inr j) : ℝ≥0∞) = (ts j : ℝ≥0∞) := rfl
    by_cases h : ts j < nu z W' ζ' E.G (N₀ + k) ω
    · have h' : (tm ts (.inr j) : ℝ≥0∞) < (nu z W' ζ' E.G (N₀ + k) ω : ℝ≥0∞) :=
        ENNReal.coe_lt_coe.2 h
      simp only [kd, if_pos h', h, true_and, Sum.inl_injective.mem_set_image]
      rfl
    · have h' : ¬ (tm ts (.inr j) : ℝ≥0∞) < (nu z W' ζ' E.G (N₀ + k) ω : ℝ≥0∞) := fun c =>
        h (ENNReal.coe_lt_coe.1 c)
      simp only [kd, if_neg h', h, false_and, iff_false]
      rintro ⟨_, _, c⟩
      cases c
  have hmono : Monotone F := by
    intro k k' hk ω hω
    obtain ⟨hG, h⟩ := hω
    refine ⟨hG, fun j => ⟨lt_of_lt_of_le (h j).1 ?_, (h j).2⟩⟩
    have hsub : hit z W' ζ' (N₀ + k') ω ⊆ hit z W' ζ' (N₀ + k) ω := by
      rintro s (hs | hs | hs)
      · exact Or.inl (le_trans (by exact_mod_cast Nat.add_le_add_left hk N₀) hs)
      · exact Or.inr (Or.inl hs)
      · refine Or.inr (Or.inr (hs.trans (one_div_le_one_div_of_le ?_ ?_)))
        · exact_mod_cast Nat.add_pos_left hN0 k
        · exact_mod_cast Nat.add_le_add_left hk N₀
    exact (nu_le_iff S hG).2 (hsub (nu_mem S hG))
  have hunion : (⋃ k, F k : Set E.Ω') =ᵐ[E.P']
      E.pr ⁻¹' {ω | ∀ j, (ts j : ℝ≥0∞) < ζ ω ∧ stt W VL VR ω (ts j) ∈ A j} := by
    filter_upwards [S.Gae] with ω hω
    refine propext ?_
    show ω ∈ (⋃ k, F k) ↔ ∀ j, (ts j : ℝ≥0∞) < ζ' ω ∧ stt W VL VR (E.pr ω) (ts j) ∈ A j
    rw [mem_iUnion]
    constructor
    · rintro ⟨k, -, h⟩ j
      exact ⟨(of_lt_nu S hω (h j).1).2.1, (h j).2⟩
    intro h
    have hev : ∀ j, ∀ᶠ k : ℕ in atTop, ts j < nu z W' ζ' E.G (N₀ + k) ω := by
      intro j
      have htζ := (h j).1
      have him : 0 < (flow z W' ω (ts j)).im :=
        Ito.im_fwdMap_pos_of_continuousOn (ts j).2 (contDr S hω htζ) S.hz (exists_sol S hω htζ)
          ⟨(ts j).2, le_rfl⟩
      have h1 : ∀ᶠ k : ℕ in atTop, ts j < ((N₀ + k : ℕ) : ℝ≥0) := by
        filter_upwards [eventually_ge_atTop (⌈ts j⌉₊ + 1)] with k hk
        refine lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.2 ?_)
        omega
      have h2 : ∀ᶠ k : ℕ in atTop, 1 / ((N₀ + k : ℕ) : ℝ) < (flow z W' ω (ts j)).im := by
        have : Tendsto (fun k : ℕ => 1 / ((N₀ + k : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_atTop_mono (fun k => Nat.le_add_left k N₀) tendsto_id)
        exact this.eventually (gt_mem_nhds him)
      filter_upwards [h1, h2] with k hk1 hk2
      by_contra hc
      rcases (nu_le_iff S hω).1 (not_lt.1 hc) with c | c | c
      · exact absurd hk1 (not_lt.2 c)
      · exact absurd htζ (not_lt.2 c)
      · exact absurd hk2 (not_lt.2 c)
    obtain ⟨k, hk⟩ := (eventually_all.2 hev).exists
    exact ⟨k, hω, fun j => ⟨hk j, (h j).2⟩⟩
  have h := tendsto_measure_iUnion_atTop (μ := E.P') hmono
  rw [measure_congr hunion, E.mp.measure_preimage hE.nullMeasurableSet] at h
  exact h.congr fun k => (measure_congr (hXF k)).symm

end IGBlueprint.PrintedIV.DriveLaw

namespace IGBlueprint.PrintedIV

open InteractingSLE DriveLaw

/-- The driving function and the force points of a singular line have one law for all
couplings. -/
theorem singular_drive_law_holds (k α β x θ : ℝ) (z : ℂ) (hk : flowing k) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid)
    {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (h₁ : Ω₁ → HField)
    (η₁ : Ω₁ → ℝ≥0 → ℂ) (ζ₁ : Ω₁ → ℝ≥0∞) (W₁ : ℝ≥0 → Ω₁ → ℝ)
    (VL₁ : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω₁ → ℝ)
    (VR₁ : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω₁ → ℝ)
    (hm₁ : Measurable h₁) (hlaw₁ : HasLawOn P₁ h₁ (gffLaw hWin (mirrorMean b α β z)))
    (hd₁ : SingularDrive k α β b x θ z P₁ h₁ η₁ ζ₁ W₁ VL₁ VR₁)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] (h₂ : Ω₂ → HField)
    (η₂ : Ω₂ → ℝ≥0 → ℂ) (ζ₂ : Ω₂ → ℝ≥0∞) (W₂ : ℝ≥0 → Ω₂ → ℝ)
    (VL₂ : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω₂ → ℝ)
    (VR₂ : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω₂ → ℝ)
    (hm₂ : Measurable h₂) (hlaw₂ : HasLawOn P₂ h₂ (gffLaw hWin (mirrorMean b α β z)))
    (hd₂ : SingularDrive k α β b x θ z P₂ h₂ η₂ ζ₂ W₂ VL₂ VR₂)
    (n : ℕ) (ts : Fin n → ℝ≥0)
    (A : Fin n → Set (ℝ × (Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ) ×
      (Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ)))
    (hA : ∀ j, MeasurableSet (A j)) :
    P₁ {ω | ∀ j, (ts j : ℝ≥0∞) < ζ₁ ω ∧
        (W₁ (ts j) ω, (fun i => VL₁ i (ts j) ω), fun i => VR₁ i (ts j) ω) ∈ A j} =
      P₂ {ω | ∀ j, (ts j : ℝ≥0∞) < ζ₂ ω ∧
        (W₂ (ts j) ω, (fun i => VL₂ i (ts j) ω), fun i => VR₂ i (ts j) ω) ∈ A j} := by
  have hk0 : 0 < k := by
    have := hk
    unfold flowing at this
    exact this.1
  have hz' : 0 < (z - x).im := by simpa using hz
  set xL := InteractingSLE.flowLineXL b.value b.changes x with hxL
  set xR := InteractingSLE.flowLineXR b.value b.changes x with hxR
  set ρL := InteractingSLE.flowLineRhoL k b.value b.changes x θ with hρL
  set ρR := InteractingSLE.flowLineRhoR k b.value b.changes x θ with hρR
  have hF : IsOrderedForceWord xL xR := Theorem15.isOrderedForceWord_flowLine _ _ _
  have data : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
      (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
      (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ),
      SingularDrive k α β b x θ z P h η ζ W VL VR →
      (∀ᵐ ω ∂P, SingularPath xL xR ρL ρR (z - x) (W · ω) (fun i => (VL i · ω))
        (fun j => (VR j · ω)) (ζ ω)) ∧ IsMeasurableKilledDriving W VL VR ζ := by
    intro Ω _ P _ h η ζ W VL VR hd
    unfold SingularDrive at hd
    dsimp only at hd
    obtain ⟨h', -, -, hae, hX, -⟩ := hd
    exact ⟨hae.mono fun ω h => h.1, hX⟩
  obtain ⟨hp₁, hX₁⟩ := data P₁ h₁ η₁ ζ₁ W₁ VL₁ VR₁ hd₁
  obtain ⟨hp₂, hX₂⟩ := data P₂ h₂ η₂ ζ₂ W₂ VL₂ VR₂ hd₂
  have hE : ∀ {Ω : Type} [MeasurableSpace Ω] (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
      (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
      (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ),
      IsMeasurableKilledDriving W VL VR ζ →
      MeasurableSet {ω | ∀ j, (ts j : ℝ≥0∞) < ζ ω ∧ stt W VL VR ω (ts j) ∈ A j} := by
    intro Ω _ ζ W VL VR hX
    have e : {ω | ∀ j, (ts j : ℝ≥0∞) < ζ ω ∧ stt W VL VR ω (ts j) ∈ A j} =
        ⋂ j, {ω | (ts j : ℝ≥0∞) < ζ ω ∧ stt W VL VR ω (ts j) ∈ A j} := by
      ext ω; simp
    rw [e]
    exact MeasurableSet.iInter fun j => hX (ts j) (A j) (hA j)
  by_cases nd : ForceWord.ThresholdCondition ρL ρR 0 xL xR
  · have dead : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
        (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
        (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ),
        (∀ᵐ ω ∂P, SingularPath xL xR ρL ρR (z - x) (W · ω) (fun i => (VL i · ω))
          (fun j => (VR j · ω)) (ζ ω)) →
        P {ω | ∀ j, (ts j : ℝ≥0∞) < ζ ω ∧ stt W VL VR ω (ts j) ∈ A j} =
          if n = 0 then 1 else 0 := by
      intro Ω _ P _ ζ W VL VR hp
      have h0 : ∀ᵐ ω ∂P, ζ ω = 0 := by
        filter_upwards [hp] with ω h
        obtain ⟨h0, hL, hR, -, -, -, -, -, -, -, hthr, -⟩ := h
        by_contra hc
        have := (hthr 0 (by simpa using pos_iff_ne_zero.2 hc)).1
        simp only [h0, hL, hR] at this
        exact this nd
      split_ifs with hn
      · subst hn
        have e : {ω | ∀ j : Fin 0, (ts j : ℝ≥0∞) < ζ ω ∧ stt W VL VR ω (ts j) ∈ A j} = univ := by
          ext ω; simp
        rw [e, measure_univ]
      · refine measure_eq_zero_iff_ae_notMem.2 (h0.mono fun ω h hmem => ?_)
        have := (hmem ⟨0, Nat.pos_of_ne_zero hn⟩).1
        rw [h] at this
        exact absurd this (by simp)
    exact (dead P₁ ζ₁ W₁ VL₁ VR₁ hp₁).trans (dead P₂ ζ₂ W₂ VL₂ VR₂ hp₂).symm
  have ext : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
      (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
      (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ),
      Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
      SingularDrive k α β b x θ z P h η ζ W VL VR →
      Nonempty (Ext k α β (z - x) xL xR ρL ρR P W VL VR ζ) := by
    intro Ω _ P _ h η ζ W VL VR hm hlaw hd
    obtain ⟨Ω', m', P', _, pr, 𝓕, B, mp, hB, hW, hVL, hVR, heq⟩ :=
      singular_drive_equation_holds k α β x θ z hk hz b hb P h η ζ W VL VR hm hlaw hd
    refine exists_ext hk0 hz' hF nd (data P h η ζ W VL VR hd).1 mp hB hW hVL hVR ?_
    filter_upwards [heq] with ω h t ht
    rw [(h t ht).2, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [singularDrift, thf]
    ring
  obtain ⟨E₁⟩ := ext P₁ h₁ η₁ ζ₁ W₁ VL₁ VR₁ hm₁ hlaw₁ hd₁
  obtain ⟨E₂⟩ := ext P₂ h₂ η₂ ζ₂ W₂ VL₂ VR₂ hm₂ hlaw₂ hd₂
  obtain ⟨N₀, hN⟩ := exists_nat_one_div_lt hz'
  have hN' : 1 / ((N₀ + 1 : ℕ) : ℝ) < (z - x).im := by exact_mod_cast hN
  have t₁ := tendsto_below ts hA (Nat.succ_pos N₀) hN' E₁ (hE ζ₁ W₁ VL₁ VR₁ hX₁)
  have t₂ := tendsto_below ts hA (Nat.succ_pos N₀) hN' E₂ (hE ζ₂ W₂ VL₂ VR₂ hX₂)
  refine tendsto_nhds_unique t₁ (t₂.congr fun j => ?_)
  refine (measure_below_eq ts hA (Nat.add_pos_left (Nat.succ_pos N₀) j) ?_ E₁ E₂).symm
  refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN'
  exact_mod_cast Nat.le_add_right (N₀ + 1) j


end IGBlueprint.PrintedIV
