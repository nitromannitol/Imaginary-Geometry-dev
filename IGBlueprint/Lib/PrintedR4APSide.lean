import IGBlueprint.Lib.PrintedR4AGaugeT
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-!
# The ordinary side of the martingale

The harmonic function of the ordinary line is the explicit extension of its force data. The hull
stopping time of the stopped path is, up to a null set, a stopping time of the ordinary drive. Up
to it the density times the characteristic functional has equal integrals at bounded stopping
times, and it is the density times a measurable function of the stopped path.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.Coupling QuantumZipper
  ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {κ α β θ : ℝ} {z : ℂ}
  {a : ℝ≥0} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ}
  {T : ℕ → Ω → ℝ≥0} {e : ℕ → Win z a} {σ : Ω → ℝ≥0} {Y : Ω → C(ℝ≥0, DState nL nR)}

/-! ### The harmonic functions of the ordinary line -/

/-- The harmonic function of the ordinary line: the explicit extension of its force data. -/
def stU (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (o : Ω) (s : ℝ≥0) : ℂ → ℝ :=
  stateExt κ ρL ρR (X s o, fun i => VL i s o, fun i => VR i s o)

/-- The harmonic function at time zero. -/
def stU₀ (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ) :
    ℂ → ℝ :=
  stateExt κ ρL ρR (0, vL₀, vR₀)

/-- The bound of the extensions. -/
def boundU (κ : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) : ℝ :=
  |Real.pi / Real.sqrt κ| * (3 + 2 * ∑ i, |ρL i| + ∑ i, |ρR i|)

theorem extension_stateExt (p : DState nL nR) :
    IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData κ ρL ρR (fun i => p.2.1 i - p.1) (fun i => p.2.2 i - p.1))
      (InteractingSLE.forceJumpSet (fun i => p.2.1 i - p.1) (fun i => p.2.2 i - p.1))
      (stateExt κ ρL ρR p) :=
  Exist.Param12.isBoundedHarmonicExtension_wordExt κ _ _ ρL ρR

theorem abs_stateExt_le (p : DState nL nR) {w : ℂ} (hw : w ∈ H) :
    |stateExt κ ρL ρR p w| ≤ boundU κ ρL ρR :=
  InteractingSLE.Impl.abs_forceExt_le κ (InteractingSLE.Ito.weightWord ρL ρR) _ _ hw

theorem extData_stU (hD : CfDrive P 𝓕 X VL VR ζ) (hL : ∀ᵐ o ∂P, ∀ i, VL i 0 o = vL₀ i)
    (hR : ∀ᵐ o ∂P, ∀ i, VR i 0 o = vR₀ i) :
    ExtData κ ρL ρR P X VL VR ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀) vL₀ vR₀
      (boundU κ ρL ρR) where
  bdd _ _ _ hy := abs_stateExt_le _ hy
  ext₀ := by
    have h := extension_stateExt (κ := κ) (ρL := ρL) (ρR := ρR) (0, vL₀, vR₀)
    simp only [sub_zero] at h
    exact h
  start := by
    filter_upwards [hD.path, hL, hR] with o h1 h2 h3 y _
    have hVL : (fun i => VL i 0 o) = vL₀ := funext h2
    have hVR : (fun i => VR i 0 o) = vR₀ := funext h3
    have h0 : X 0 o = 0 := h1.1
    simp only [stU, stU₀, h0, hVL, hVR]
  ext := Eventually.of_forall fun o t _ => extension_stateExt _

/-! ### The hull stopping time of the ordinary drive -/

/-- Up to a null set the hull stopping time of the stopped path is a stopping time. -/
theorem exists_isST_gaugeT (hD : CfDrive P 𝓕 X VL VR ζ)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a σ)
    (hY : ∀ᵐ o ∂P, ∀ t, Y o t = killedState X VL VR ζ (min t (σ o)) o)
    {K : Set ℂ} (hK : K ⊆ H) (k : ℕ) :
    ∃ ρ : Ω → ℝ≥0, IsST (usualAugmentation 𝓕 P) ρ ∧ ρ =ᵐ[P] fun o => gaugeT K k (Y o) := by
  have : (usualAugmentation 𝓕 P).IsRightContinuous := InteractingSLE.Ito.isRightContinuous_usualAugmentation _ _
  set G := goodSet P X VL VR ζ vL₀ vR₀ σ with hG
  obtain ⟨h1, h2⟩ := stp_facts hD hX hD.adW (fun o ho => (goodPath_of_mem ho).1.2.1)
  rw [← hG] at h1 h2
  have h0 : ∀ o, stp G σ X 0 o = 0 := fun o => by
    by_cases ho : o ∈ G
    · rw [stp_of_le ho zero_le]
      exact (goodPath_of_mem ho).1.1
    · rw [stp, indicator_of_notMem ho]
  refine ⟨fun o => exitT (fun t => stp G σ X t o) (fun _ => 0) K (winc k) k,
    isStoppingTime_exitT (𝓖 := usualAugmentation 𝓕 P) (W := stp G σ X) (N := fun _ _ => 0) h1
      (fun _ => measurable_const) h2 (fun _ => continuous_const) h0
      (fun _ => NNReal.coe_nonneg _) hK winc_pos winc_le_one, ?_⟩
  filter_upwards [goodSet_ae hD hX, hY] with o ho hYo
  have hg := goodPath_of_mem ho
  have hY1 : ∀ t, (Y o t).1 = X (min t (σ o)) o := fun t => by
    have hlt : ((min t (σ o) : ℝ≥0) : ℝ≥0∞) < ζ o :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) hg.2.2.2
    rw [hYo t, killedState, if_pos hlt]
  unfold gaugeT
  congr 1
  funext t
  have h00 : (Y o 0).1 = 0 := by
    rw [hY1 0, min_eq_left zero_le]
    exact hg.1.1
  simp only [pathV, h00, sub_zero, hY1 t]
  exact indicator_of_mem ho _

/-! ### The identity on the ordinary side -/

/-- Up to the hull stopping time the density times the characteristic functional has equal
integrals at stopping times. -/
theorem opt_cfZ_gauge (hF : CfFacts κ P 𝓕 X ζ (stU κ ρL ρR X VL VR) (stU₀ κ ρL ρR vL₀ vR₀))
    (hD : CfDrive P 𝓕 X VL VR ζ) (hS : SeqData P 𝓕 VL VR ζ vL₀ vR₀ a T) (hz : 0 < z.im)
    (J k : ℕ) (φ : TestOn upperHalfPlaneOpens)
    (hY : ∀ᵐ o ∂P, ∀ t, Y o t
      = killedState X VL VR ζ (min t (winSeq P X VL VR ζ vL₀ vR₀ T e J o)) o)
    {ρ : Ω → ℝ≥0} (hρ : IsST (usualAugmentation 𝓕 P) ρ)
    (hρY : ρ =ᵐ[P] fun o => gaugeT (tsupport φ) k (Y o)) :
    IsST (usualAugmentation 𝓕 P)
        (fun o => Min.min (winSeq P X VL VR ζ vL₀ vR₀ T e J o) (ρ o)) ∧
      Opt P (usualAugmentation 𝓕 P)
        (fun r o => cfZ κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR) φ θ r o)
        (fun o => Min.min (winSeq P X VL VR ζ vL₀ vR₀ T e J o) (ρ o)) := by
  have := hF.prob
  have hE := extData_stU (κ := κ) (ρL := ρL) (ρR := ρR) hD hS.startL hS.startR
  set s : Finset (Win z a) := (Finset.range (J + 1)).image e with hs
  have hsne : s.Nonempty := Finset.nonempty_range_add_one.image e
  set W : ℕ → Ω → ℝ≥0 := fun j =>
    winSup (goodSet P X VL VR ζ vL₀ vR₀ (T j)) (T j) X VL VR s with hW
  have hsup : (fun o => Min.min (winSeq P X VL VR ζ vL₀ vR₀ T e J o) (ρ o))
      = fun o => (Finset.range (J + 1)).sup fun j => Min.min (W j o) (ρ o) := by
    funext o
    exact Finset.sup_inf_distrib_right _ _ _
  have hle : ∀ j ∈ Finset.range (J + 1), ∀ o, W j o ≤ winSeq P X VL VR ζ vL₀ vR₀ T e J o :=
    fun j hj o => Finset.le_sup (f := fun j => W j o) hj
  have hST : ∀ j, IsST (usualAugmentation 𝓕 P) fun o => Min.min (W j o) (ρ o) := fun j =>
    IsST.min (opt_dens_sup (α := α) (β := β) (z := z) hF hD hE (hS.exitData j) hS.abs_vL
      hS.abs_vR hz s).1 hρ
  have hdis : ∀ j ∈ Finset.range (J + 1), ∀ b : Ω → ℝ≥0, (∀ o, b o ≤ Min.min (W j o) (ρ o)) →
      ∀ᵐ o ∂P, Disjoint (tsupport φ) (fwdHull (fun s : ℝ => X s.toNNReal o) (b o)) := by
    intro j hj b hb
    filter_upwards [hρY, hY, hD.path, winSeq_lt (e := e) hD hS] with o hρo hYo hp hlt
    have hbσ : b o ≤ winSeq P X VL VR ζ vL₀ vR₀ T e J o :=
      ((hb o).trans (min_le_left _ _)).trans (hle j hj o)
    have hbρ : b o ≤ gaugeT (tsupport φ) k (Y o) := by
      rw [← hρo]
      exact (hb o).trans (min_le_right _ _)
    have hbζ : (b o : ℝ≥0∞) < ζ o := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hbσ) (hlt J)
    have hsub := subset_of_le_gaugeT (K := tsupport φ) (k := k) (f := Y o) φ.tsupport_subset hbρ
    obtain ⟨v, hv, -, heq, hK1, -, -⟩ := exists_drive_eqOn hp.2.1 hp.1 hbζ
    have hY1 : ∀ t ≤ b o, (Y o t).1 = X t o := fun t ht => by
      have htσ := ht.trans hbσ
      have htζ : (t : ℝ≥0∞) < ζ o := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hbζ
      rw [hYo t, min_eq_left htσ, killedState, if_pos htζ]
    have heq' : EqOn (drvC (Y o) (b o)) v (Icc 0 (b o : ℝ)) := by
      intro t ht
      have ht' : t.toNNReal ≤ b o := Real.toNNReal_le_iff_le_coe.2 ht.2
      rw [heq ht]
      simp only [drvC, min_eq_left ht', hY1 _ ht', hY1 0 zero_le, hp.1, sub_zero]
    have hK2 : fwdHull (drvC (Y o) (b o)) (b o) = fwdHull v (b o) :=
      LocalExt.fwdHull_congr_of_continuousOn (t' := (b o : ℝ) + 1)
        (continuous_drvC _ _).continuousOn hv.continuousOn (b o).coe_nonneg (lt_add_one _) heq'
    refine Set.disjoint_left.2 fun y hy hyK => (hsub hy).2 ?_
    rwa [hK2, hK1]
  have hopt : ∀ j ∈ Finset.range (J + 1), Opt P (usualAugmentation 𝓕 P)
      (fun r o => cfZ κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR) φ θ r o)
      (fun o => Min.min (W j o) (ρ o)) := by
    intro j hj
    refine ⟨fun b hb hbf => ?_, fun b c hc hb hcb hbf S hS' => ?_⟩
    · exact (cfZ_identity (α := α) (β := β) (z := z) hF hD hE (hS.exitData j) hS.abs_vL hS.abs_vR
        hz φ θ hsne hb hb (fun _ => le_rfl) (fun o => (hbf o).trans (min_le_left _ _))
        (hdis j hj b hbf) MeasurableSet.univ).1.1
    · exact (cfZ_identity (α := α) (β := β) (z := z) hF hD hE (hS.exitData j) hS.abs_vL hS.abs_vR
        hz φ θ hsne hc hb hcb (fun o => (hbf o).trans (min_le_left _ _)) (hdis j hj b hbf) hS').2
  have h := Opt.finset_sup Finset.nonempty_range_add_one (fun j _ => hST j) hopt
  rw [hsup]
  exact h

/-- Up to the hull stopping time the density times the characteristic functional is the density
times a measurable function of the stopped path. -/
theorem cfZ_eq_canon (hD : CfDrive P 𝓕 X VL VR ζ) (hz : 0 < z.im)
    (hσ : ∀ᵐ o ∂P, (σ o : ℝ≥0∞) < ζ o)
    (hsol : ∀ᵐ o ∂P, ∃ u, IsForwardSol (fun s : ℝ => X s.toNNReal o) z (σ o) u)
    (hY : ∀ᵐ o ∂P, ∀ t, Y o t = killedState X VL VR ζ (min t (σ o)) o)
    (φ : TestOn upperHalfPlaneOpens) (k : ℕ) :
    ∀ᵐ o ∂P, ∀ r : ℝ≥0, r ≤ σ o → r ≤ gaugeT (tsupport φ) k (Y o) →
      cfZ κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR) φ θ r o
        = (dens κ α β z a (stU₀ κ ρL ρR vL₀ vR₀) X VL VR ζ (stU κ ρL ρR X VL VR) r o : ℂ)
          * canonVal κ α β θ ρL ρR z φ (Y o, r) := by
  filter_upwards [hD.path, hσ, hsol, hY] with o hp hσo hsolo hYo r hrσ hrg
  have hrζ : (r : ℝ≥0∞) < ζ o := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrσ) hσo
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  have hst : ∀ t ≤ r, Y o t = (X t o, fun i => VL i t o, fun i => VR i t o) := fun t ht => by
    have htζ : (t : ℝ≥0∞) < ζ o := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hrζ
    rw [hYo t, min_eq_left (ht.trans hrσ), killedState, if_pos htζ]
  have hf0 : (Y o 0).1 = 0 := by
    rw [hst 0 zero_le]
    exact hp.1
  have hsub := subset_of_le_gaugeT (K := tsupport φ) (k := k) (f := Y o) φ.tsupport_subset hrg
  obtain ⟨t', hrt', ht'ζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrζ
  have hrt : (r : ℝ) < t' := by exact_mod_cast ENNReal.coe_lt_coe.1 hrt'
  have hWc : ContinuousOn (fun s : ℝ => X s.toNNReal o) (Icc 0 (t' : ℝ)) :=
    hp.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht'ζ
  have hVc := continuous_drvC (Y o) r
  have heq : EqOn (fun s : ℝ => X s.toNNReal o) (drvC (Y o) r) (Icc 0 (r : ℝ)) := by
    intro s hs
    have hsr : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2
    simp only [drvC, hf0, sub_zero, min_eq_left hsr, hst _ hsr]
  have hK : fwdHull (fun s : ℝ => X s.toNNReal o) r = fwdHull (drvC (Y o) r) r :=
    LocalExt.fwdHull_congr_of_continuousOn hWc hVc.continuousOn hr0 hrt heq
  have hinv : fwdMapInv (fun s : ℝ => X s.toNNReal o) r = fwdMapInv (drvC (Y o) r) r :=
    funext fun w => LocalExt.fwdMapInv_congr_of_continuousOn hWc hVc.continuousOn hr0 hrt heq w
  have hf : fwdMap (fun s : ℝ => X s.toNNReal o) r = fwdMap (drvC (Y o) r) r :=
    funext fun w => InteractingSLE.Ito.fwdMap_congr_of_eqOn heq
  have hzK : z ∈ H \ fwdHull (drvC (Y o) r) r := by
    refine ⟨hz, hK ▸ ?_⟩
    obtain ⟨u, hu⟩ := hsolo
    have hrσ' : (r : ℝ) ≤ σ o := NNReal.coe_le_coe.2 hrσ
    exact notMem_fwdHull_of_alive (w := fun t => X t o) hp.2.1 hrζ hz
      ⟨u, hu.1.mono (Icc_subset_Icc_right hrσ'),
        fun s hs => hu.2 s ⟨hs.1, hs.2.trans hrσ'⟩⟩
  have hu : ∀ w ∈ tsupport φ,
      singUPath α β z X (stU κ ρL ρR X VL VR) o r (fwdMap (drvC (Y o) r) r w)
        = stateExt κ ρL ρR (Y o r) (fwdMap (drvC (Y o) r) r w)
          + flowShift α β (drvC (Y o) r) r z w + mirrorPart α β z w := by
    intro w hw
    have h := singU_fwdMap (α := α) (β := β) hVc (drvC_zero (Y o) r) hr0 hinv hf hK (hsub hw) z
      (stU κ ρL ρR X VL VR o r)
    rw [singUPath, h]
    simp only [stU, hst r le_rfl]
  have hc := cfAt_eq_canonVal (κ := κ) (α := α) (β := β) (θ := θ) (ρL := ρL) (ρR := ρR) (z := z)
    (W := X) (u := singUPath α β z X (stU κ ρL ρR X VL VR)) (f := Y o) (r := r) (ω := o)
    (ψ := φ) (fun t ht => by rw [hst t ht]) hf0 hu hzK hsub
  rw [cfZ, hc]

end IGBlueprint.PrintedIV.R4A
