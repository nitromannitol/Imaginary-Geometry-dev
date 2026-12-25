import IGBlueprint.Lib.PrintedR4APSide

/-!
# The integral identity on the ordinary side

Against the density at the window time, the increment of the characteristic functional of the
stopped path integrates to zero over every event of the past.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling QuantumZipper ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {κ α β θ : ℝ} {z : ℂ}
  {a : ℝ≥0} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ}
  {T : ℕ → Ω → ℝ≥0} {e : ℕ → Win z a} {σ τ : Ω → ℝ≥0} {Y : Ω → C(ℝ≥0, DState nL nR)}

/-! ### The canonical functional depends on the path up to the time -/

theorem canonVal_congr {f g : C(ℝ≥0, DState nL nR)} {r : ℝ≥0} (h : ∀ u ≤ r, f u = g u)
    (ψ : ℂ → ℝ) :
    canonVal κ α β θ ρL ρR z ψ (f, r) = canonVal κ α β θ ρL ρR z ψ (g, r) := by
  have hv : drvC f r = drvC g r := funext fun t => by
    simp only [drvC, h _ (min_le_right _ _), h 0 zero_le]
  have hm : ∀ w, canonMean κ α β ρL ρR z (f, r) w = canonMean κ α β ρL ρR z (g, r) w := fun w => by
    simp only [canonMean, hv, h r le_rfl]
  have he : canonEnergy (f, r) ψ = canonEnergy (g, r) ψ := by simp only [canonEnergy, hv]
  simp only [canonVal, hm, he]

/-- The canonical functional has modulus at most one where the hull misses the points. -/
theorem norm_canonVal_le {f : C(ℝ≥0, DState nL nR)} {r : ℝ≥0} {ψ : TestOn upperHalfPlaneOpens}
    (hf0 : (f 0).1 = 0) (hz : z ∈ H \ fwdHull (drvC f r) r)
    (hψ : tsupport ψ ⊆ H \ fwdHull (drvC f r) r) :
    ‖canonVal κ α β θ ρL ρR z ψ (f, r)‖ ≤ 1 := by
  set W : ℝ≥0 → Unit → ℝ := fun t _ => (f (min t r)).1 with hWdef
  set u : Unit → ℝ≥0 → ℂ → ℝ := fun _ _ =>
    singU α β (drvC f r) r z (stateExt κ ρL ρR (f r)) with hudef
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  have heq : EqOn (InteractingSLE.Ito.rpath (W · ())) (drvC f r) (Icc 0 (r : ℝ)) := by
    intro q _
    simp only [InteractingSLE.Ito.rpath, hWdef, drvC, hf0, sub_zero]
  have hc := cfAt_eq_canonVal (κ := κ) (α := α) (β := β) (θ := θ) (ρL := ρL) (ρR := ρR) (z := z)
    (W := W) (u := u) (f := f) (r := r) (ω := ()) (ψ := ψ)
    (fun t ht => by simp only [hWdef, min_eq_left ht]) hf0
    (fun w hw => singU_fwdMap (continuous_drvC f r) (drvC_zero f r) hr0 rfl rfl rfl (hψ hw) z _)
    hz hψ
  rw [← hc]
  refine norm_cfAt_le_one u θ ψ (r := fun _ => r) (ω := ()) ?_ ?_ fun y hy => ?_
  · exact (continuous_drvC f r).continuousOn.congr heq
  · show (f (min 0 r)).1 = 0
    rw [min_eq_left zero_le]
    exact hf0
  · obtain ⟨-, T', hT', v, hv⟩ := (FwdHolo.mem_compl_fwdHull_iff hr0).1 (hψ hy)
    have hv' : IsForwardSol (drvC f r) y r v :=
      ⟨hv.1.mono (Icc_subset_Icc_right hT'.le), fun q hq => hv.2 q ⟨hq.1, hq.2.trans hT'.le⟩⟩
    exact ⟨v, (isForwardSol_congr_drive heq).2 hv'⟩

/-! ### The stopped state process of the ordinary drive -/

/-- The state stopped at `σ` on the good set. -/
def stS (G : Set Ω) (σ : Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (o : Ω) : DState nL nR :=
  (stp G σ X u o, fun i => stp G σ (VL i) u o, fun i => stp G σ (VR i) u o)

theorem stS_facts (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a σ) :
    (∀ u, Measurable[usualAugmentation 𝓕 P u]
      (stS (goodSet P X VL VR ζ vL₀ vR₀ σ) σ X VL VR u)) ∧
    ∀ o, Continuous fun u => stS (goodSet P X VL VR ζ vL₀ vR₀ σ) σ X VL VR u o := by
  have hW := stp_facts hD hX hD.adW (fun o ho => (goodPath_of_mem ho).1.2.1)
  have hL := fun i => stp_facts hD hX (hD.adL i) (fun o ho => (goodPath_of_mem ho).1.2.2.1 i)
  have hR := fun i => stp_facts hD hX (hD.adR i) (fun o ho => (goodPath_of_mem ho).1.2.2.2.1 i)
  refine ⟨fun u => ?_, fun o => ?_⟩
  · let _ : MeasurableSpace Ω := usualAugmentation 𝓕 P u
    exact (hW.1 u).prodMk ((measurable_pi_iff.2 fun i => (hL i).1 u).prodMk
      (measurable_pi_iff.2 fun i => (hR i).1 u))
  · exact (hW.2 o).prodMk ((continuous_pi fun i => (hL i).2 o).prodMk
      (continuous_pi fun i => (hR i).2 o))

/-- The stopped state process at a stopping time is measurable at that time. -/
theorem measurable_stS_stopping (hD : CfDrive P 𝓕 X VL VR ζ)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a σ) (hτ : IsST (usualAugmentation 𝓕 P) τ) (u : ℝ≥0) :
    Measurable[IsStoppingTime.measurableSpace hτ]
      (fun o => stS (goodSet P X VL VR ζ vL₀ vR₀ σ) σ X VL VR (min u (τ o)) o) := by
  have hm : IsST (usualAugmentation 𝓕 P) fun o => Min.min u (τ o) :=
    IsST.min (isStoppingTime_const (usualAugmentation 𝓕 P) u) hτ
  have hle : IsStoppingTime.measurableSpace hm ≤ IsStoppingTime.measurableSpace hτ :=
    IsStoppingTime.measurableSpace_mono hm hτ fun o => WithTop.coe_le_coe.2 (min_le_right _ _)
  have key : ∀ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[usualAugmentation 𝓕 P t] (Y t)) →
      (∀ o, Continuous fun t => Y t o) →
      Measurable[IsStoppingTime.measurableSpace hτ] fun o => Y (min u (τ o)) o := by
    intro Y hY hYc
    have hp : IsStronglyProgressive (usualAugmentation 𝓕 P) Y :=
      isStronglyProgressive_of_rightContinuous (fun t => (hY t).stronglyMeasurable)
        fun o t => (hYc o).continuousWithinAt
    have h := measurable_stoppedValue hp hm
    exact h.mono hle le_rfl
  have hW := stp_facts hD hX hD.adW (fun o ho => (goodPath_of_mem ho).1.2.1)
  have hL := fun i => stp_facts hD hX (hD.adL i) (fun o ho => (goodPath_of_mem ho).1.2.2.1 i)
  have hR := fun i => stp_facts hD hX (hD.adR i) (fun o ho => (goodPath_of_mem ho).1.2.2.2.1 i)
  let _ : MeasurableSpace Ω := IsStoppingTime.measurableSpace hτ
  exact (key _ hW.1 hW.2).prodMk
    ((measurable_pi_iff.2 fun i => key _ (hL i).1 (hL i).2).prodMk
      (measurable_pi_iff.2 fun i => key _ (hR i).1 (hR i).2))

/-- The path of the state stopped at `τ`. -/
def stPath (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a σ)
    (τ : Ω → ℝ≥0) (o : Ω) : C(ℝ≥0, DState nL nR) :=
  ⟨fun u => stS (goodSet P X VL VR ζ vL₀ vR₀ σ) σ X VL VR (min u (τ o)) o,
    ((stS_facts hD hX).2 o).comp (continuous_id.min continuous_const)⟩

theorem measurable_stPath (hD : CfDrive P 𝓕 X VL VR ζ)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a σ) (hτ : IsST (usualAugmentation 𝓕 P) τ) :
    Measurable[IsStoppingTime.measurableSpace hτ] (stPath hD hX τ) := by
  let _ : MeasurableSpace Ω := IsStoppingTime.measurableSpace hτ
  exact ContinuousMap.measurable_iff_eval.2 fun u => measurable_stS_stopping hD hX hτ u

theorem stPath_eq (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a σ)
    {o : Ω} (ho : o ∈ goodSet P X VL VR ζ vL₀ vR₀ σ)
    (hY : ∀ t, Y o t = killedState X VL VR ζ (min t (σ o)) o) (hτσ : τ o ≤ σ o) {u : ℝ≥0}
    (hu : u ≤ τ o) : stPath hD hX τ o u = Y o u := by
  have huσ : u ≤ σ o := hu.trans hτσ
  have huζ : (u : ℝ≥0∞) < ζ o :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 huσ) (goodPath_of_mem ho).2.2.2
  rw [hY u, min_eq_left huσ, killedState, ite_eq_left huζ]
  show stS _ σ X VL VR (min u (τ o)) o = _
  simp only [stS, min_eq_left hu, stp_of_le ho huσ]

/-! ### The identity -/

/-- A real function clamped to `[-1, 1]`. -/
def clamp1 (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem norm_clamp1_le (x : ℝ) : ‖clamp1 x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp1_eq {x : ℝ} (h : |x| ≤ 1) : clamp1 x = x := by
  rw [abs_le] at h
  rw [clamp1, min_eq_right h.2, max_eq_right h.1]

theorem measurable_clamp1 : Measurable clamp1 :=
  measurable_const.max (measurable_const.min measurable_id)

/-- **The identity on the ordinary side.** -/
theorem integral_dens_canon
    (hF : CfFacts κ P 𝓕 X ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀))
    (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (hz : 0 < z.im)
    (J k : ℕ) (φ : TestOn upperHalfPlaneOpens)
    (hsol : ∀ᵐ o ∂P, ∃ u, IsForwardSol (fun s : ℝ => X s.toNNReal o) z
      (winSeq P X VL VR ζ vL₀ vR₀ T e J o) u)
    (hY : ∀ᵐ o ∂P, ∀ t, Y o t
      = killedState X VL VR ζ (min t (winSeq P X VL VR ζ vL₀ vR₀ T e J o)) o)
    (hYm : Measurable Y)
    {ρ : Ω → ℝ≥0} (hρ : IsST (usualAugmentation 𝓕 P) ρ)
    (hρY : ρ =ᵐ[P] fun o => gaugeT (tsupport φ) k (Y o))
    {s t : ℝ≥0} (hst : s ≤ t) {C : Set Ω} (hC : MeasurableSet[usualAugmentation 𝓕 P s] C)
    (hCs : ∀ o ∈ C, s < Min.min (winSeq P X VL VR ζ vL₀ vR₀ T e J o) (ρ o)) :
    ∫ o in C, (dens κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR)
          (winSeq P X VL VR ζ vL₀ vR₀ T e J o) o : ℂ)
        * (canonVal κ α β θ ρL ρR z φ (Y o, Min.min t
              (Min.min (winSeq P X VL VR ζ vL₀ vR₀ T e J o) (gaugeT (tsupport φ) k (Y o))))
          - canonVal κ α β θ ρL ρR z φ (Y o, s)) ∂P = 0 := by
  have := hF.prob
  have hE := extData_stU (κ := κ) (ρL := ρL) (ρR := ρR) hD hS.startL hS.startR
  set σ : Ω → ℝ≥0 := winSeq P X VL VR ζ vL₀ vR₀ T e J with hσdef
  set 𝓤 := usualAugmentation 𝓕 P with h𝓤
  have hσ : IsST 𝓤 σ := (opt_winSeq (α := α) (β := β) (e := e) hF hD hE hS hz J).1
  have hDσ := (opt_winSeq (α := α) (β := β) (e := e) hF hD hE hS hz J).2
  have hσζ : ∀ᵐ o ∂P, (σ o : ℝ≥0∞) < ζ o :=
    (winSeq_lt (e := e) hD hS).mono fun o ho => ho J
  have hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a σ := ⟨hσ, hσζ, hS.startL, hS.startR, hS.gauge⟩
  obtain ⟨hR, hZ⟩ := opt_cfZ_gauge (α := α) (β := β) (θ := θ) hF hD hS hz J k φ hY hρ hρY
  set R : Ω → ℝ≥0 := fun o => Min.min (σ o) (ρ o) with hRdef
  set s' : Ω → ℝ≥0 := fun o => Min.min s (R o) with hs'def
  set t' : Ω → ℝ≥0 := fun o => Min.min t (R o) with ht'def
  have hs' : IsST 𝓤 s' := IsST.min (isStoppingTime_const 𝓤 s) hR
  have ht' : IsST 𝓤 t' := IsST.min (isStoppingTime_const 𝓤 t) hR
  have hs't' : ∀ o, s' o ≤ t' o := fun o => min_le_min hst le_rfl
  have ht'R : ∀ o, t' o ≤ R o := fun o => min_le_right _ _
  have ht'σ : ∀ o, t' o ≤ σ o := fun o => (ht'R o).trans (min_le_left _ _)
  have hs'σ : ∀ o, s' o ≤ σ o := fun o => (hs't' o).trans (ht'σ o)
  have hCs' : ∀ o ∈ C, s' o = s := fun o ho => min_eq_left (hCs o ho).le
  have hCm : MeasurableSet C := 𝓤.le s _ hC
  have hC' : MeasurableSet[IsStoppingTime.measurableSpace hs'] C := by
    rw [IsStoppingTime.measurableSet]
    refine ⟨le_iSup (fun i => 𝓤 i) s _ hC, fun i => ?_⟩
    rcases le_or_gt s i with hsi | hsi
    · refine MeasurableSet.inter (𝓤.mono hsi _ hC) ?_
      exact hs' i
    · have h0 : C ∩ {o | (s' o : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} = ∅ := by
        refine eq_empty_of_forall_notMem fun o ho => ?_
        have h := WithTop.coe_le_coe.1 ho.2
        rw [hCs' o ho.1] at h
        exact absurd h (not_le.2 hsi)
      rw [h0]
      exact @MeasurableSet.empty _ (𝓤 i)
  have hC't : MeasurableSet[IsStoppingTime.measurableSpace ht'] C :=
    IsStoppingTime.measurableSpace_mono hs' ht' (fun o => WithTop.coe_le_coe.2 (hs't' o)) _ hC'
  set D := dens κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR) with hDdef
  set cv := canonVal κ α β θ ρL ρR z φ with hcv
  have hψm : Measurable (φ : ℂ → ℝ) := φ.contDiff.continuous.measurable
  have hcanon := cfZ_eq_canon (κ := κ) (α := α) (β := β) (θ := θ) (ρL := ρL) (ρR := ρR)
    (a := a) (vL₀ := vL₀) (vR₀ := vR₀) (ζ := ζ) (σ := σ) hD hz hσζ hsol hY φ k
  -- the value at a stopping time below `R`, as a function measurable at that time
  have main : ∀ (τ : Ω → ℝ≥0) (hτ : IsST 𝓤 τ), (∀ o, τ o ≤ R o) →
      MeasurableSet[IsStoppingTime.measurableSpace hτ] C →
      (∫ o in C, (D (σ o) o : ℂ) * cv (Y o, τ o) ∂P
        = ∫ o in C, cfZ κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR) φ θ
            (τ o) o ∂P) ∧
      Integrable (fun o => (D (σ o) o : ℂ) * cv (Y o, τ o)) (P.restrict C) := by
    intro τ hτ hτR hCτ
    have hτσ : ∀ o, τ o ≤ σ o := fun o => (hτR o).trans (min_le_left _ _)
    set W : Ω → ℂ := fun o => cv (stPath hD hX τ o, τ o) with hW
    have hWm : Measurable[IsStoppingTime.measurableSpace hτ] W := by
      let _ : MeasurableSpace Ω := IsStoppingTime.measurableSpace hτ
      have hτm : Measurable[IsStoppingTime.measurableSpace hτ] τ :=
        WithTop.measurable_untopA.comp hτ.measurable
      exact measurable_canonVal (measurable_stPath hD hX hτ) hτm hψm
    have hgood : ∀ᵐ o ∂P, W o = cv (Y o, τ o) ∧ ‖cv (Y o, τ o)‖ ≤ 1 ∧
        cfZ κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR) φ θ (τ o) o
          = (D (τ o) o : ℂ) * cv (Y o, τ o) := by
      filter_upwards [goodSet_ae hD hX, hY, hρY, hcanon, hD.path, hsol, hσζ]
        with o ho hYo hρo hco hp hsolo hσo
      have hτg : τ o ≤ gaugeT (tsupport φ) k (Y o) := by
        rw [← hρo]
        exact (hτR o).trans (min_le_right _ _)
      refine ⟨canonVal_congr (fun u hu => stPath_eq hD hX ho hYo (hτσ o) hu) _, ?_,
        hco (τ o) (hτσ o) hτg⟩
      have hτζ : (τ o : ℝ≥0∞) < ζ o := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hτσ o)) hσo
      have hsub := subset_of_le_gaugeT (K := tsupport φ) (k := k) (f := Y o) φ.tsupport_subset hτg
      have hst' : ∀ u ≤ τ o, Y o u = (X u o, fun i => VL i u o, fun i => VR i u o) := by
        intro u hu
        have huζ : (u : ℝ≥0∞) < ζ o := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) hτζ
        rw [hYo u, min_eq_left (hu.trans (hτσ o)), killedState, ite_eq_left huζ]
      have hf0 : (Y o 0).1 = 0 := by
        rw [hst' 0 zero_le]
        exact hp.1
      have heq : EqOn (fun q : ℝ => X q.toNNReal o) (drvC (Y o) (τ o)) (Icc 0 (τ o : ℝ)) := by
        intro q hq
        have hqτ : q.toNNReal ≤ τ o := Real.toNNReal_le_iff_le_coe.2 hq.2
        simp only [drvC, hf0, sub_zero, min_eq_left hqτ, hst' _ hqτ]
      have hzK : z ∈ H \ fwdHull (drvC (Y o) (τ o)) (τ o) := by
        obtain ⟨u, hu⟩ := hsolo
        have hτσ' : (τ o : ℝ) ≤ σ o := NNReal.coe_le_coe.2 (hτσ o)
        have h1 : z ∉ fwdHull (fun q : ℝ => X q.toNNReal o) (τ o) :=
          notMem_fwdHull_of_alive (w := fun q => X q o) hp.2.1 hτζ hz
            ⟨u, hu.1.mono (Icc_subset_Icc_right hτσ'),
              fun q hq => hu.2 q ⟨hq.1, hq.2.trans hτσ'⟩⟩
        obtain ⟨t', hrt', ht'ζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hτζ
        have hrt : (τ o : ℝ) < t' := by exact_mod_cast ENNReal.coe_lt_coe.1 hrt'
        have hWc : ContinuousOn (fun q : ℝ => X q.toNNReal o) (Icc 0 (t' : ℝ)) :=
          hp.2.1.comp continuous_real_toNNReal.continuousOn fun q hq =>
            lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hq.2)) ht'ζ
        have hK := LocalExt.fwdHull_congr_of_continuousOn hWc
          (continuous_drvC (Y o) (τ o)).continuousOn (τ o).coe_nonneg hrt heq
        exact ⟨hz, hK ▸ h1⟩
      exact norm_canonVal_le hf0 hzK hsub
    set g1 : Ω → ℝ := C.indicator fun o => clamp1 (W o).re with hg1
    set g2 : Ω → ℝ := C.indicator fun o => clamp1 (W o).im with hg2
    have hg : ∀ (q : ℂ → ℝ), Measurable q →
        StronglyMeasurable[IsStoppingTime.measurableSpace hτ]
          (C.indicator fun o => clamp1 (q (W o))) ∧
        ∀ o, ‖C.indicator (fun o => clamp1 (q (W o))) o‖ ≤ (1 : ℝ) := by
      intro q hq
      refine ⟨?_, fun o => (norm_indicator_le_norm_self _ _).trans (norm_clamp1_le _)⟩
      exact ((measurable_clamp1.comp (hq.comp hWm)).indicator hCτ).stronglyMeasurable
    have h1 := hDσ.integral_smul hτ hσ hτσ (fun _ => le_rfl) (hg _ Complex.measurable_re).1
      (hg _ Complex.measurable_re).2
    have h2 := hDσ.integral_smul hτ hσ hτσ (fun _ => le_rfl) (hg _ Complex.measurable_im).1
      (hg _ Complex.measurable_im).2
    have hm : IsStoppingTime.measurableSpace hτ ≤ mΩ := IsStoppingTime.measurableSpace_le hτ
    have hWm' : Measurable W := hWm.mono hm le_rfl
    have hint : ∀ r : Ω → ℝ≥0, IsST 𝓤 r → (∀ o, r o ≤ σ o) →
        Integrable (fun o => (D (r o) o : ℂ) * C.indicator (fun o =>
          (⟨clamp1 (W o).re, clamp1 (W o).im⟩ : ℂ)) o) P := by
      intro r hr hrσ
      have hD1 : Integrable (fun o => (D (r o) o : ℂ)) P := (hDσ.int r hr hrσ).ofReal
      refine hD1.mul_bdd (c := 2) ?_ (Eventually.of_forall fun o => ?_)
      · refine (Measurable.indicator ?_ hCm).aestronglyMeasurable
        have he : (fun o => (⟨clamp1 (W o).re, clamp1 (W o).im⟩ : ℂ))
            = fun o => ((clamp1 (W o).re : ℝ) : ℂ) + (clamp1 (W o).im : ℝ) * Complex.I :=
          funext fun o => Complex.mk_eq_add_mul_I _ _
        rw [he]
        exact (Complex.measurable_ofReal.comp (measurable_clamp1.comp
          (Complex.measurable_re.comp hWm'))).add ((Complex.measurable_ofReal.comp
            (measurable_clamp1.comp (Complex.measurable_im.comp hWm'))).mul_const _)
      · refine (norm_indicator_le_norm_self _ _).trans ?_
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have h3 := norm_clamp1_le (W o).re
        have h4 := norm_clamp1_le (W o).im
        rw [Real.norm_eq_abs] at h3 h4
        simp only
        linarith
    have hsplit : ∀ r : Ω → ℝ≥0, IsST 𝓤 r → (∀ o, r o ≤ σ o) →
        ∫ o, (D (r o) o : ℂ) * C.indicator (fun o =>
            (⟨clamp1 (W o).re, clamp1 (W o).im⟩ : ℂ)) o ∂P
          = ((∫ o, g1 o • D (r o) o ∂P : ℝ) : ℂ)
            + ((∫ o, g2 o • D (r o) o ∂P : ℝ) : ℂ) * Complex.I := by
      intro r hr hrσ
      have hi := hint r hr hrσ
      have hre : ∀ o, ((D (r o) o : ℂ) * C.indicator (fun o =>
          (⟨clamp1 (W o).re, clamp1 (W o).im⟩ : ℂ)) o).re = g1 o • D (r o) o := by
        intro o
        by_cases ho : o ∈ C
        · simp [hg1, ho, mul_comm]
        · simp [hg1, ho]
      have him : ∀ o, ((D (r o) o : ℂ) * C.indicator (fun o =>
          (⟨clamp1 (W o).re, clamp1 (W o).im⟩ : ℂ)) o).im = g2 o • D (r o) o := by
        intro o
        by_cases ho : o ∈ C
        · simp [hg2, ho, mul_comm]
        · simp [hg2, ho]
      have h5 := integral_re hi
      have h6 := integral_im hi
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, hre, him] at h5 h6
      rw [h5, h6, Complex.re_add_im]
    have hae : ∀ r : Ω → ℝ≥0, (fun o => (D (r o) o : ℂ) * C.indicator (fun o =>
          (⟨clamp1 (W o).re, clamp1 (W o).im⟩ : ℂ)) o)
        =ᵐ[P] C.indicator fun o => (D (r o) o : ℂ) * cv (Y o, τ o) := by
      intro r
      filter_upwards [hgood] with o ho
      by_cases hoC : o ∈ C
      · have h3 : |(cv (Y o, τ o)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans ho.2.1
        have h4 : |(cv (Y o, τ o)).im| ≤ 1 := (Complex.abs_im_le_norm _).trans ho.2.1
        simp only [indicator_of_mem hoC, ho.1, clamp1_eq h3, clamp1_eq h4, Complex.eta]
      · simp only [indicator_of_notMem hoC, mul_zero]
    have hkey : ∫ o in C, (D (σ o) o : ℂ) * cv (Y o, τ o) ∂P
        = ∫ o in C, (D (τ o) o : ℂ) * cv (Y o, τ o) ∂P := by
      rw [← integral_indicator hCm, ← integral_indicator hCm, ← integral_congr_ae (hae σ),
        ← integral_congr_ae (hae τ), hsplit σ hσ (fun _ => le_rfl), hsplit τ hτ hτσ, h1, h2]
    refine ⟨?_, ?_⟩
    · rw [hkey]
      exact integral_congr_ae (ae_restrict_of_ae (hgood.mono fun o ho => ho.2.2.symm))
    · exact (integrable_indicator_iff hCm).1 ((hint σ hσ fun _ => le_rfl).congr (hae σ))
  have hs'R : ∀ o, s' o ≤ R o := fun o => min_le_right _ _
  obtain ⟨e1, i1⟩ := main t' ht' ht'R hC't
  obtain ⟨e0, i0⟩ := main s' hs' hs'R hC'
  have hZeq := hZ.eq t' s' hs' ht' hs't' ht'R C hC'
  have hfin : ∫ o in C, (D (σ o) o : ℂ) * cv (Y o, t' o) ∂P
      = ∫ o in C, (D (σ o) o : ℂ) * cv (Y o, s' o) ∂P := by
    rw [e1, e0]
    exact hZeq
  have hae : ∀ᵐ o ∂P.restrict C, (D (σ o) o : ℂ) * (cv (Y o, Min.min t
          (Min.min (σ o) (gaugeT (tsupport φ) k (Y o)))) - cv (Y o, s))
      = (D (σ o) o : ℂ) * cv (Y o, t' o) - (D (σ o) o : ℂ) * cv (Y o, s' o) := by
    filter_upwards [ae_restrict_of_ae hρY, ae_restrict_mem hCm] with o hρo ho
    simp only [ht'def, hRdef, hCs' o ho, hρo, mul_sub]
  rw [integral_congr_ae hae, integral_sub i1 i0, hfin, sub_self]

end IGBlueprint.PrintedIV.R4A
