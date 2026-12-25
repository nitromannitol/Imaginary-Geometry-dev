import IGBlueprint.Lib.PrintedR4AQMart
import IGBlueprint.Lib.PrintedR4ACont
import IGBlueprint.Lib.PrintedR4AOptional
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71
import InteractingSLE.Spec.Sec7.Lemma71Joint

/-!
# The coupling facts under the limit law

The harmonic function of the singular line along the limit drive, and the facts which the
construction of the coupling uses of the limit drive: the functional is measurable at stopping
times, its integral over events of the past does not change between stopping times, and at time
zero it is the characteristic function of the zero boundary field shifted by the initial function.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {Br : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {κ α β θ : ℝ} {z : ℂ} {a : ℝ≥0} {B : ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ}
  {T : ℕ → Ω → ℝ≥0} {e : ℕ → Win z a}
  {Q : Measure (SkelObs (DState nL nR))} {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
  {c : ℕ → SkelObs (DState nL nR) → ℝ≥0} {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)}

/-- A stopped path whose point is still in the upper half plane has not swallowed it. -/
theorem mem_compl_hull_of_stateIm_pos (hz : 0 < z.im) (f : C(ℝ≥0, DState nL nR)) {r : ℝ≥0}
    (h : 0 < stateIm z (f, r)) : z ∈ H \ fwdHull (drvC f r) r := by
  refine (FwdHolo.mem_compl_fwdHull_iff r.coe_nonneg).2 ⟨hz, ?_⟩
  have hc := continuous_drvC f r
  rcases eq_or_ne r 0 with hr | hr
  · obtain ⟨S, hS, u, hu⟩ := QuantumZipper.exists_isForwardSol_small hc hz
    exact ⟨S, by simpa [hr] using hS, u, hu⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast pos_iff_ne_zero.2 hr
  have key : ∀ s ∈ Ico (0 : ℝ) r, (∃ u, IsForwardSol (drvC f r) z s u)
      ∧ stateIm z (f, r) ≤ ‖fwdMap (drvC f r) s z‖ := by
    intro s hs
    have hsr : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2.le
    have hs' : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
    have hle := stateIm_anti hz hsr h
    have heq : EqOn (drvC f s.toNNReal) (drvC f r) (Icc 0 s) := by
      intro q hq
      have h1 : q.toNNReal ≤ s.toNNReal := Real.toNNReal_le_toNNReal hq.2
      simp only [drvC, min_eq_left h1, min_eq_left (h1.trans hsr)]
    have hpos : 0 < (fwdMap (drvC f s.toNNReal) s z).im := by
      have h2 : stateIm z (f, s.toNNReal) = (fwdMap (drvC f s.toNNReal) s z).im := by
        show (fwdMap (drvC f s.toNNReal) ((s.toNNReal : ℝ≥0) : ℝ) z).im = _
        rw [hs']
      rw [← h2]
      exact lt_of_lt_of_le h hle
    obtain ⟨u, hu⟩ := InteractingSLE.Ito.exists_isForwardSol_of_im_pos hpos
    refine ⟨⟨u, (InteractingSLE.Ito.isForwardSol_iff_of_eqOn heq u).1 hu⟩, ?_⟩
    have h3 : fwdMap (drvC f r) s z = fwdMap (drvC f s.toNNReal) s z :=
      (InteractingSLE.Ito.fwdMap_congr_of_eqOn heq).symm
    have h4 : stateIm z (f, r) ≤ (fwdMap (drvC f r) s z).im := by
      rw [h3]
      refine hle.trans_eq ?_
      show (fwdMap (drvC f s.toNNReal) ((s.toNNReal : ℝ≥0) : ℝ) z).im = _
      rw [hs']
    exact h4.trans (Complex.im_le_norm _)
  exact QuantumZipper.CoreArc.exists_isForwardSol_beyond hc hz hr0 h (fun s hs => (key s hs).1)
    fun s hs => (key s hs).2

/-- The harmonic function of the singular line along the limit drive. -/
def qU (κ α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ)
    (Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR))
    (c : ℕ → SkelObs (DState nL nR) → ℝ≥0) (y : SkelObs (DState nL nR)) (s : ℝ≥0) : ℂ → ℝ :=
  open Classical in
  if h : ∃ J, s ≤ c J y ∧ z ∈ H \ fwdHull (drvC (Z J y) s) s then
    singU α β (drvC (Z (Nat.find h) y) s) s z (stateExt κ ρL ρR (Z (Nat.find h) y s))
  else stateExt κ ρL ρR (limPath Z s y)

/-- The harmonic function of the singular line at time zero. -/
def qU₀ (κ α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) (vL₀ : Fin nL → ℝ)
    (vR₀ : Fin nR → ℝ) : ℂ → ℝ :=
  singU α β (fun _ => 0) 0 z (stateExt κ ρL ρR (0, vL₀, vR₀))

theorem harmonicOnNhd_qU (y : SkelObs (DState nL nR)) (s : ℝ≥0) :
    InnerProductSpace.HarmonicOnNhd (qU κ α β ρL ρR z Z c y s) H := by
  classical
  unfold qU
  split
  next h =>
    exact harmonicOnNhd_singU (continuous_drvC _ _) (drvC_zero _ _) s.coe_nonneg
      (Nat.find_spec h).2 (extension_stateExt (κ := κ) (ρL := ρL) (ρR := ρR) _).1
  next => exact (extension_stateExt (κ := κ) (ρL := ρL) (ρR := ρR) _).1

theorem zero_mem_compl_hull (hz : 0 < z.im) : z ∈ H \ fwdHull (fun _ => (0 : ℝ)) 0 := by
  obtain ⟨S, hS, u, hu⟩ := QuantumZipper.exists_isForwardSol_small (W := fun _ => (0 : ℝ))
    continuous_const hz
  exact (FwdHolo.mem_compl_fwdHull_iff le_rfl).2 ⟨hz, S, hS, u, hu⟩

theorem harmonicOnNhd_qU₀ (hz : 0 < z.im) :
    InnerProductSpace.HarmonicOnNhd (qU₀ κ α β ρL ρR z vL₀ vR₀) H :=
  harmonicOnNhd_singU continuous_const rfl le_rfl (zero_mem_compl_hull hz)
    (extension_stateExt (κ := κ) (ρL := ρL) (ρR := ρR) _).1

section Path

variable {y : SkelObs (DState nL nR)}

theorem qU_apply (hcons : Consistent Z c y) {J : ℕ} {s : ℝ≥0} (hs : s ≤ c J y)
    (hz : z ∈ H \ fwdHull (drvC (Z J y) s) s) {w : ℂ}
    (hw : w ∈ H \ fwdHull (drvC (Z J y) s) s) :
    qU κ α β ρL ρR z Z c y s (fwdMap (drvC (Z J y) s) s w)
      = stateExt κ ρL ρR (Z J y s) (fwdMap (drvC (Z J y) s) s w)
        + flowShift α β (drvC (Z J y) s) s z w + mirrorPart α β z w := by
  classical
  have h : ∃ J, s ≤ c J y ∧ z ∈ H \ fwdHull (drvC (Z J y) s) s := ⟨J, hs, hz⟩
  have hle : Nat.find h ≤ J := Nat.find_min' h ⟨hs, hz⟩
  have heq : ∀ t ≤ s, Z (Nat.find h) y t = Z J y t := by
    intro t ht
    rw [hcons.2 _ _ hle t, min_eq_left (ht.trans (Nat.find_spec h).1)]
  have hd : drvC (Z (Nat.find h) y) s = drvC (Z J y) s := by
    funext t
    simp only [drvC, heq _ (min_le_right _ _), heq 0 zero_le]
  rw [qU, dif_pos h, hd, heq s le_rfl]
  exact singU_fwdMap (continuous_drvC _ _) (drvC_zero _ _) s.coe_nonneg rfl rfl rfl hw z _

theorem cfAt_qU (hcons : Consistent Z c y) (h0 : ∀ J, (Z J y 0).1 = 0) {J : ℕ} {r : ℝ≥0}
    (hr : r ≤ c J y) (hz : z ∈ H \ fwdHull (drvC (Z J y) r) r) {ψ : ℂ → ℝ}
    (hψ : tsupport ψ ⊆ H \ fwdHull (drvC (Z J y) r) r) :
    cfAt κ (fun t y => (limPath Z t y).1) (qU κ α β ρL ρR z Z c) ψ θ (fun _ => r) y
      = canonVal κ α β θ ρL ρR z ψ (Z J y, r) := by
  refine cfAt_eq_canonVal (fun t ht => ?_) (h0 J) (fun w hw => ?_) hz hψ
  · exact congrArg Prod.fst (limPath_eq hcons (ht.trans hr))
  · exact qU_apply hcons hr hz (hψ hw)

/-- The hull of the limit drive before the lifetime is that of a stopped path. -/
theorem fwdHull_limPath_eq (hcons : Consistent Z c y) (h0 : ∀ J, (Z J y 0).1 = 0) {J : ℕ}
    {r : ℝ≥0} (hr : r ≤ c J y) (hlt : (r : ℝ≥0∞) < limLife c y) :
    fwdHull (fun s : ℝ => (limPath Z s.toNNReal y).1) r = fwdHull (drvC (Z J y) r) r := by
  obtain ⟨J', hJ'⟩ := (lt_limLife_iff).1 hlt
  have hW : ∀ (J : ℕ) (u : ℝ≥0) (s : ℝ), s.toNNReal ≤ u → u ≤ c J y →
      (limPath Z s.toNNReal y).1 = drvC (Z J y) u s := by
    intro J u s hs hu
    rw [limPath_eq hcons (hs.trans hu), drvC, min_eq_left hs, h0 J, sub_zero]
  have h1 : fwdHull (fun s : ℝ => (limPath Z s.toNNReal y).1) r
      = fwdHull (drvC (Z J' y) (c J' y)) r :=
    InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt r.coe_nonneg
      (NNReal.coe_lt_coe.2 hJ') fun s hs =>
        hW J' _ s (Real.toNNReal_le_iff_le_coe.2 hs.2) le_rfl
  rw [h1]
  refine InteractingSLE.LocalExt.fwdHull_congr_of_continuousOn (t' := (r : ℝ) + 1)
    (continuous_drvC _ _).continuousOn (continuous_drvC _ _).continuousOn r.coe_nonneg
    (lt_add_one _) fun s hs => ?_
  have hsr : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2
  rw [← hW J' (c J' y) s (hsr.trans hJ'.le) le_rfl, ← hW J r s hsr hr]

end Path

/-- **Optional sampling under the limit law**, the path being stopped before the hull comes
near the support of the test function. -/
theorem limit_level
    (hF : CfFacts κ P 𝓕 X ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀))
    (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (hz : 0 < z.im)
    {x₀ : DState nL nR}
    (hL : LimitDrive P X VL VR ζ
      (dens κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR))
      (winSeq P X VL VR ζ vL₀ vR₀ T e) z ρL ρR x₀ Q Z c Y)
    {J : ℕ} (hgood : ∀ᵐ q ∂Q, (Z J q 0).1 = 0 ∧ 0 < stateIm z (Z J q, c J q))
    (ψ : LQGMetric.TestOn upperHalfPlaneOpens) (k : ℕ) {σ τ : SkelObs (DState nL nR) → ℝ≥0}
    (hσ : IsStoppingTime (usualAugmentation (qG hL.mZ hL.mc) Q)
      fun q => (σ q : WithTop ℝ≥0))
    (hτ : IsStoppingTime (usualAugmentation (qG hL.mZ hL.mc) Q)
      fun q => (τ q : WithTop ℝ≥0))
    (hle : ∀ q, σ q ≤ τ q) {S : Set (SkelObs (DState nL nR))}
    (hSm : MeasurableSet[hσ.measurableSpace] S) :
    ∫ q in S, canonVal κ α β θ ρL ρR z ψ
        (Z J q, Min.min (τ q) (Min.min (c J q) (gaugeT (tsupport ψ) k (Z J q)))) ∂Q
      = ∫ q in S, canonVal κ α β θ ρL ρR z ψ
        (Z J q, Min.min (σ q) (Min.min (c J q) (gaugeT (tsupport ψ) k (Z J q)))) ∂Q := by
  have hQprob := hL.prob
  have hKH : tsupport ψ ⊆ H := ψ.tsupport_subset
  obtain ⟨R, hR⟩ : ∃ R : SkelObs (DState nL nR) → ℝ≥0, ∀ q,
      R q = Min.min (c J q) (gaugeT (tsupport ψ) k (Z J q)) := ⟨_, fun _ => rfl⟩
  simp only [← hR]
  have hRm : Measurable R := by
    rw [funext hR]
    exact (hL.mc J).min ((measurable_gaugeT hKH).comp (hL.mZ J))
  have hRc : ∀ q, R q ≤ c J q := fun q => (hR q).le.trans (min_le_left _ _)
  have hsubR : ∀ q (r : ℝ≥0), r ≤ R q → tsupport ψ ⊆ H \ fwdHull (drvC (Z J q) r) r :=
    fun q r hr => subset_of_le_gaugeT hKH (hr.trans ((hR q).le.trans (min_le_right _ _)))
  have hoff : ∀ q (r : ℝ≥0), r ≤ c J q → 0 < stateIm z (Z J q, c J q) →
      z ∈ H \ fwdHull (drvC (Z J q) r) r := fun q r hr h =>
    mem_compl_hull_of_stateIm_pos hz _ (lt_of_lt_of_le h (stateIm_anti hz hr h))
  have hFm : ∀ r : SkelObs (DState nL nR) → ℝ≥0, Measurable r →
      Measurable fun q => canonVal κ α β θ ρL ρR z ψ (Z J q, r q) := fun r hr =>
    measurable_canonVal (hL.mZ J) hr ψ.continuous.measurable
  obtain ⟨G, hG⟩ : ∃ G : Set (SkelObs (DState nL nR)),
      G = {q | (Z J q 0).1 = 0 ∧ 0 < stateIm z (Z J q, c J q)} := ⟨_, rfl⟩
  have hGm : MeasurableSet G := by
    rw [hG]
    refine MeasurableSet.inter ?_ ?_
    · have h : Measurable fun q => (Z J q 0).1 :=
        measurable_fst.comp ((continuous_eval_const (0 : ℝ≥0)).measurable.comp (hL.mZ J))
      exact h (measurableSet_singleton 0)
    · have h : Measurable fun q => stateIm z (Z J q, c J q) :=
        (measurable_stateIm z).comp ((hL.mZ J).prodMk (hL.mc J))
      exact h measurableSet_Ioi
  have hGmem : ∀ q ∈ G, (Z J q 0).1 = 0 ∧ 0 < stateIm z (Z J q, c J q) := fun q hq => by
    rw [hG] at hq
    exact hq
  obtain ⟨N, hN⟩ : ∃ N : ℝ≥0 → SkelObs (DState nL nR) → ℂ, ∀ t, N t =
      G.indicator fun q => canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min t (R q)) :=
    ⟨_, fun _ => rfl⟩
  have hGae : ∀ᵐ q ∂Q, q ∈ G := hgood.mono fun q hq => by
    rw [hG]
    exact hq
  have hNm : ∀ t, Measurable (N t) := fun t => by
    rw [hN]
    exact (hFm _ (measurable_const.min hRm)).indicator hGm
  have hNb : ∀ t q, ‖N t q‖ ≤ 1 := by
    intro t q
    rw [hN]
    by_cases hq : q ∈ G
    · rw [indicator_of_mem hq]
      have hr : Min.min t (R q) ≤ c J q := (min_le_right _ _).trans (hRc q)
      exact norm_canonVal_le (hGmem q hq).1 (hoff q _ hr (hGmem q hq).2)
        (hsubR q _ (min_le_right _ _))
    · rw [indicator_of_notMem hq, norm_zero]
      exact zero_le_one
  have hNc : ∀ q, Continuous fun t => N t q := by
    intro q
    by_cases hq : q ∈ G
    · have e : (fun t => N t q)
          = fun t => canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min t (R q)) := by
        funext t
        rw [hN, indicator_of_mem hq]
      rw [e]
      have hcont := continuousOn_canonVal (κ := κ) (α := α) (β := β) (θ := θ) (ρL := ρL)
        (ρR := ρR) (z := z) (f := Z J q) (R := R q) (φ := ψ) (hGmem q hq).1
        (hoff q _ (hRc q) (hGmem q hq).2) (hsubR q _ le_rfl)
      exact hcont.comp_continuous (continuous_id.min continuous_const)
        fun t => ⟨zero_le, min_le_right _ _⟩
    · have e : (fun t => N t q) = fun _ => 0 := by
        funext t
        rw [hN, indicator_of_notMem hq]
      rw [e]
      exact continuous_const
  have hNae : ∀ t, ∀ᵐ q ∂Q,
      N t q = canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min t (R q)) := fun t =>
    hGae.mono fun q hq => by rw [hN, indicator_of_mem hq]
  have hNi : ∀ t, Integrable (N t) Q := fun t =>
    Integrable.of_bound (hNm t).aestronglyMeasurable 1 (ae_of_all _ (hNb t))
  have he : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[qG hL.mZ hL.mc s] A →
      ∫ q in A, N t q ∂Q = ∫ q in A, N s q ∂Q := by
    intro s t hst A hA
    have h := integral_limit_canon (α := α) (β := β) (θ := θ) hF hD hS hz hL J k ψ hst hA
    simp only [← hR] at h
    have hi : ∀ t, IntegrableOn (fun q =>
        canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min t (R q))) A Q := fun t =>
      ((hNi t).congr (hNae t)).integrableOn
    rw [integral_sub (hi t) (hi s), sub_eq_zero] at h
    rw [integral_congr_ae (ae_restrict_of_ae (hNae t)),
      integral_congr_ae (ae_restrict_of_ae (hNae s))]
    exact h
  have h := setIntegral_stopped_eq (μ := Q) (𝓖 := qG hL.mZ hL.mc) (N := N)
    (fun t => (hNm t).aestronglyMeasurable) hNb (ae_of_all _ hNc) he hσ hτ hle hSm
  have hE : ∀ r : SkelObs (DState nL nR) → ℝ≥0,
      (fun q => canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (r q) (R q)))
        =ᵐ[Q] fun q => N (r q) q := fun r =>
    hGae.mono fun q hq => by
      show _ = N (r q) q
      rw [hN, indicator_of_mem hq]
  rw [integral_congr_ae (ae_restrict_of_ae (hE τ)),
    integral_congr_ae (ae_restrict_of_ae (hE σ))]
  exact h

/-- **The coupling facts under the limit law.** -/
theorem limit_cfFacts
    (hF : CfFacts κ P 𝓕 X ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀))
    (hE : ExtData κ ρL ρR P X VL VR ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀) vL₀ vR₀ B)
    (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (hz : 0 < z.im)
    (hL : LimitDrive P X VL VR ζ
      (dens κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR))
      (winSeq P X VL VR ζ vL₀ vR₀ T e) z ρL ρR (0, vL₀, vR₀) Q Z c Y)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o)) :
    CfFacts κ Q (qG hL.mZ hL.mc) (fun t y => (limPath Z t y).1) (limLife c)
      (qU κ α β ρL ρR z Z c) (qU₀ κ α β ρL ρR z vL₀ vR₀) := by
  have hPprob := hF.prob
  have hQprob := hL.prob
  have hdens := dens_zero_ae (α := α) (β := β) (a := a) hF hE hz
  have hstop := hL.ae_stopped hz hI
  have hlt := hL.ae_lt_limLife hz hdens hI
  have hgood : ∀ᵐ q ∂Q, Consistent Z c q ∧ (∀ J, (Z J q 0).1 = 0)
      ∧ (∀ J, 0 < stateIm z (Z J q, c J q)) ∧ (∀ J, (c J q : ℝ≥0∞) < limLife c q) := by
    filter_upwards [hL.consistent, hL.start, hstop, hlt] with q h1 h2 h3 h4
    exact ⟨h1, fun J => congrArg Prod.fst (h2 J), fun J => (h3 J).2, h4⟩
  have hoff : ∀ (f : C(ℝ≥0, DState nL nR)) (u r : ℝ≥0), r ≤ u → 0 < stateIm z (f, u) →
      z ∈ H \ fwdHull (drvC f r) r := fun f u r hru h =>
    mem_compl_hull_of_stateIm_pos hz f (lt_of_lt_of_le h (stateIm_anti hz hru h))
  have hmeas : ∀ {τ : SkelObs (DState nL nR) → ℝ≥0},
      IsStoppingTime (usualAugmentation (qG hL.mZ hL.mc) Q)
        (fun q => (τ q : WithTop ℝ≥0)) → Measurable τ := by
    intro τ hτ
    refine measurable_of_Iic fun s => ?_
    have h := (usualAugmentation (qG hL.mZ hL.mc) Q).le s _ (hτ s)
    have e : τ ⁻¹' Iic s = {q | (τ q : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
      ext q
      exact ⟨fun h => WithTop.coe_le_coe.2 h, fun h => WithTop.coe_le_coe.1 h⟩
    rw [e]
    exact h
  refine
    { prob := hL.prob
      adapted := adaptedBefore_qG hL.mZ hL.mc measurable_fst
      path := (hL.cfDrive hz hI).path.mono fun q h => ⟨h.2.1, h.1⟩
      harm := fun q s => harmonicOnNhd_qU q s
      harm₀ := harmonicOnNhd_qU₀ hz
      meas := ?_
      mart := ?_
      zero := ?_ }
  · intro ψ τ hτ hsafe θ
    have hτm := hmeas hτ
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun J q => canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (τ q) (c J q)))
      (fun J => (measurable_canonVal (hL.mZ J) (hτm.min (hL.mc J))
        ψ.continuous.measurable).aestronglyMeasurable) ?_
    filter_upwards [hgood, hsafe] with q hq hs
    obtain ⟨hcons, h0, him, -⟩ := hq
    obtain ⟨J₀, hJ₀⟩ := (lt_limLife_iff).1 hs.1
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨J₀, fun J hJ => ?_⟩)
    have hτc : τ q ≤ c J q := hJ₀.le.trans (hcons.1 hJ)
    have hsub : tsupport ψ ⊆ H \ fwdHull (drvC (Z J q) (τ q)) (τ q) := by
      have h := hs.2
      rw [fwdHull_limPath_eq hcons h0 hτc hs.1] at h
      exact fun w hw => ⟨ψ.tsupport_subset hw, Set.disjoint_left.1 h hw⟩
    show cfAt κ (fun t q => (limPath Z t q).1) (qU κ α β ρL ρR z Z c) ψ θ τ q
      = canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (τ q) (c J q))
    rw [min_eq_left hτc]
    exact cfAt_qU hcons h0 hτc (hoff _ _ _ hτc (him J)) hsub
  · intro ψ σ τ hσ hτ hle hsafe S hSm θ
    have hσm := hmeas hσ
    have hτm := hmeas hτ
    have hKc : IsCompact (tsupport ψ) := ψ.hasCompactSupport
    have hKH : tsupport ψ ⊆ H := ψ.tsupport_subset
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ → SkelObs (DState nL nR) → ℝ≥0, ∀ J k q,
        R J k q = Min.min (c J q) (gaugeT (tsupport ψ) k (Z J q)) := ⟨_, fun _ _ _ => rfl⟩
    have hRm : ∀ J k, Measurable (R J k) := fun J k => by
      rw [funext (hR J k)]
      exact (hL.mc J).min ((measurable_gaugeT hKH).comp (hL.mZ J))
    have hFm : ∀ J (r : SkelObs (DState nL nR) → ℝ≥0), Measurable r →
        Measurable fun q => canonVal κ α β θ ρL ρR z ψ (Z J q, r q) := fun J r hr =>
      measurable_canonVal (hL.mZ J) hr ψ.continuous.measurable
    have hbd : ∀ J q (r : ℝ≥0), (Z J q 0).1 = 0 → 0 < stateIm z (Z J q, c J q) → r ≤ c J q →
        tsupport ψ ⊆ H \ fwdHull (drvC (Z J q) r) r →
        ‖canonVal κ α β θ ρL ρR z ψ (Z J q, r)‖ ≤ 1 := fun J q r h0 him hr hsub =>
      norm_canonVal_le h0 (hoff _ _ _ hr him) hsub
    have hlevel : ∀ J k, ∫ q in S, canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (τ q) (R J k q)) ∂Q
        = ∫ q in S, canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (σ q) (R J k q)) ∂Q := by
      intro J k
      simp only [hR]
      exact limit_level (α := α) (β := β) (θ := θ) hF hD hS hz hL
        (hgood.mono fun q hq => ⟨hq.2.1 J, hq.2.2.1 J⟩) ψ k hσ hτ hle hSm
    -- the two limits, for a stopping time below `τ`
    have hlim : ∀ ρ : SkelObs (DState nL nR) → ℝ≥0, Measurable ρ → (∀ q, ρ q ≤ τ q) →
        (∀ J, Tendsto (fun k => ∫ q in S,
            canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (ρ q) (R J k q)) ∂Q) atTop
          (𝓝 (∫ q in S, canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (ρ q) (c J q)) ∂Q)))
        ∧ Tendsto (fun J => ∫ q in S,
            canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (ρ q) (c J q)) ∂Q) atTop
          (𝓝 (∫ q in S, cfAt κ (fun t q => (limPath Z t q).1) (qU κ α β ρL ρR z Z c) ψ θ ρ q
            ∂Q)) := by
      intro ρ hρm hρτ
      have hpath : ∀ᵐ q ∂Q, ∀ J (r : ℝ≥0), r ≤ ρ q → r ≤ c J q →
          tsupport ψ ⊆ H \ fwdHull (drvC (Z J q) r) r := by
        filter_upwards [hgood, hsafe] with q hq hs J r hrρ hrc
        have hrτ : r ≤ τ q := hrρ.trans (hρτ q)
        have hrl : (r : ℝ≥0∞) < limLife c q :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrτ) hs.1
        have h := disjoint_hull_mono (NNReal.coe_le_coe.2 hrτ) hs.2
        rw [fwdHull_limPath_eq hq.1 hq.2.1 hrc hrl] at h
        exact fun w hw => ⟨hKH hw, Set.disjoint_left.1 h hw⟩
      have hb : ∀ J (r : SkelObs (DState nL nR) → ℝ≥0), (∀ q, r q ≤ ρ q) → (∀ q, r q ≤ c J q) →
          ∀ᵐ q ∂Q.restrict S, ‖canonVal κ α β θ ρL ρR z ψ (Z J q, r q)‖ ≤ 1 := by
        intro J r h1 h2
        refine ae_restrict_of_ae ?_
        filter_upwards [hgood, hpath] with q hq hp
        exact hbd J q _ (hq.2.1 J) (hq.2.2.1 J) (h2 q) (hp J _ (h1 q) (h2 q))
      constructor
      · intro J
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => (hFm J _ (hρm.min (hRm J k))).aestronglyMeasurable) (integrable_const _)
          (fun k => hb J _ (fun q => min_le_left _ _)
            fun q => (min_le_right _ _).trans ((hR J k q).le.trans (min_le_left _ _)))
          (ae_restrict_of_ae ?_)
        filter_upwards [hpath] with q hp
        have hsub := hp J _ (min_le_left (ρ q) (c J q)) (min_le_right _ _)
        refine tendsto_const_nhds.congr' ((eventually_le_gaugeT hKc hKH hsub).mono fun k hk => ?_)
        have e : Min.min (ρ q) (R J k q) = Min.min (ρ q) (c J q) := by
          rw [hR, ← min_assoc, min_eq_left hk]
        show _ = canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (ρ q) (R J k q))
        rw [e]
      · refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun J => (hFm J _ (hρm.min (hL.mc J))).aestronglyMeasurable) (integrable_const _)
          (fun J => hb J _ (fun q => min_le_left _ _) fun q => min_le_right _ _)
          (ae_restrict_of_ae ?_)
        filter_upwards [hgood, hsafe, hpath] with q hq hs hp
        have hρl : (ρ q : ℝ≥0∞) < limLife c q :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hρτ q)) hs.1
        obtain ⟨J₀, hJ₀⟩ := (lt_limLife_iff).1 hρl
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨J₀, fun J hJ => ?_⟩)
        have hρc : ρ q ≤ c J q := hJ₀.le.trans (hq.1.1 hJ)
        show cfAt κ (fun t q => (limPath Z t q).1) (qU κ α β ρL ρR z Z c) ψ θ ρ q
          = canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (ρ q) (c J q))
        rw [min_eq_left hρc]
        exact cfAt_qU hq.1 hq.2.1 hρc (hoff _ _ _ hρc (hq.2.2.1 J)) (hp J _ le_rfl hρc)
    have hτl := hlim τ hτm fun q => le_rfl
    have hσl := hlim σ hσm hle
    have heq : ∀ J, ∫ q in S, canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (τ q) (c J q)) ∂Q
        = ∫ q in S, canonVal κ α β θ ρL ρR z ψ (Z J q, Min.min (σ q) (c J q)) ∂Q := fun J =>
      tendsto_nhds_unique (hτl.1 J) ((hσl.1 J).congr fun k => (hlevel J k).symm)
    exact tendsto_nhds_unique hτl.2 (hσl.2.congr fun J => (heq J).symm)
  · intro ψ θ
    have h : ∀ᵐ q ∂Q, cfAt κ (fun t q => (limPath Z t q).1) (qU κ α β ρL ρR z Z c) ψ θ
        (fun _ => 0) q = Complex.exp (Complex.I * θ *
          ((∫ w, qU₀ κ α β ρL ρR z vL₀ vR₀ w * ψ w : ℝ) : ℂ) -
          θ ^ 2 * ((greenEnergy0 ψ : ℝ) : ℂ) / 2) := by
      filter_upwards [hgood, hL.start] with q hq hs
      obtain ⟨hcons, h0, him, -⟩ := hq
      have hw0 : (fun s : ℝ => (limPath Z s.toNNReal q).1) 0 = 0 := by
        show (limPath Z (Real.toNNReal 0) q).1 = 0
        rw [Real.toNNReal_zero, limPath_eq hcons (n := 0) zero_le]
        exact h0 0
      have hu : qU κ α β ρL ρR z Z c q 0 = qU₀ κ α β ρL ρR z vL₀ vR₀ := by
        classical
        have hex : ∃ J, (0 : ℝ≥0) ≤ c J q ∧ z ∈ H \ fwdHull (drvC (Z J q) 0) (0 : ℝ≥0) :=
          ⟨0, zero_le, hoff _ _ _ zero_le (him 0)⟩
        have hd : ∀ J, drvC (Z J q) 0 = fun _ => (0 : ℝ) := by
          intro J
          funext t
          simp only [drvC, min_eq_right (zero_le (a := t.toNNReal)), sub_self]
        rw [qU, dif_pos hex, qU₀, hd, hs (Nat.find hex), NNReal.coe_zero]
      have hE0 : loewnerGreenEnergy (fun s : ℝ => (limPath Z s.toNNReal q).1) 0 ψ
          = greenEnergy0 ψ := by
        rw [InteractingSLE.Coupling.MartMeans2.loewnerGreenEnergy_zero_eq hw0, InteractingSLE.Sec7.Lemma71J.loewnerGreenEnergy_const_zero,
          ← greenEnergy0_eq_zeroGFFTestCov]
      have hM : (∫ w, couplingMean κ (fun s : ℝ => (limPath Z s.toNNReal q).1) 0
            (qU₀ κ α β ρL ρR z vL₀ vR₀) w * ψ w)
          = ∫ w, qU₀ κ α β ρL ρR z vL₀ vR₀ w * ψ w := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        by_cases hw : ψ w = 0
        · simp only [hw, mul_zero]
        have hwH : w ∈ H := ψ.tsupport_subset (subset_tsupport _ hw)
        have hw' : w ≠ 0 := by
          intro h
          rw [h] at hwH
          exact lt_irrefl _ (show (0 : ℂ).im > 0 from hwH)
        rw [InteractingSLE.Coupling.MartMeans2.couplingMean_zero κ hw0 _ hw']
      unfold cfAt
      rw [NNReal.coe_zero, hu, hE0, hM]
    rw [integral_congr_ae h, integral_const]
    simp

end IGBlueprint.PrintedIV.R4A
