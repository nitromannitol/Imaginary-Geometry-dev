import InteractingSLE.Spec.Sec2.AddMarksPath
import IGBlueprint.Lib.N4_1RecordInnovation

/-! Canonical closed force reads on every continuous driving record.
The retained and omitted coordinates are the actual original labels. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.Sec7.Lemma71B InteractingSLE.MartChar.RealFlow

def recordLeft (x : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  -rightImg (fun s => -Ito.rpath w s) (-x) t

def recordRight (x : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  rightImg (Ito.rpath w) x t

theorem recordLeft_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (x : ℝ) :
    recordLeft x w t=recordLeft x v t := by
  unfold recordLeft
  congr 1
  apply rightImg_congr (hv.comp continuous_real_toNNReal).neg t.coe_nonneg
  intro u hu
  exact congrArg Neg.neg (he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hu.2⟩)

theorem recordRight_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (x : ℝ) :
    recordRight x w t=recordRight x v t :=
  rightImg_congr (hv.comp continuous_real_toNNReal) t.coe_nonneg
    (fun u hu => he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hu.2⟩) x

theorem recordLeft_continuous {w : ℝ≥0 → ℝ} (hw : Continuous w) (x : ℝ) :
    Continuous (recordLeft x w) :=
  (MartChar.isForcePath_rightImg (hw.comp continuous_real_toNNReal).neg (-x)).1.neg

theorem recordRight_continuous {w : ℝ≥0 → ℝ} (hw : Continuous w) (x : ℝ) :
    Continuous (recordRight x w) :=
  (MartChar.isForcePath_rightImg (hw.comp continuous_real_toNNReal) x).1

theorem recordLeft_zero {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0=0)
    {x : ℝ} (hx : x≤0) : recordLeft x w 0=x := by
  unfold recordLeft
  have h : Continuous (fun s => -Ito.rpath w s) := (hw.comp continuous_real_toNNReal).neg
  rw [NNReal.coe_zero,rightImg_zero h (by simp [Ito.rpath,hw0]) (neg_nonneg.2 hx),neg_neg]

theorem recordRight_zero {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0=0)
    {x : ℝ} (hx : 0≤x) : recordRight x w 0=x := by
  unfold recordRight
  have h : Continuous (Ito.rpath w) := hw.comp continuous_real_toNNReal
  rw [NNReal.coe_zero,rightImg_zero h (by simp [Ito.rpath,hw0]) hx]

theorem adapted_recordLeft {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → ℝ} (hw : Adapted F w)
    (hc : ∀ ω, Continuous (w · ω)) (x : ℝ) :
    Adapted F (fun t ω => recordLeft x (w · ω) t) :=
  (MartChar.stronglyAdapted_geomL hw.stronglyAdapted hc (fun _ : Fin 1 => x) 0).adapted

theorem adapted_recordRight {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → ℝ} (hw : Adapted F w)
    (hc : ∀ ω, Continuous (w · ω)) (x : ℝ) :
    Adapted F (fun t ω => recordRight x (w · ω) t) :=
  (MartChar.stronglyAdapted_geomR hw.stronglyAdapted hc (fun _ : Fin 1 => x) 0).adapted

variable {nL nR mL mR : ℕ}

def retainedRecordForces (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : Fin mL ⊕ Fin mR → ℝ :=
  Sum.elim (fun i => recordLeft (xL (eL i)) w t) (fun j => recordRight (xR (eR j)) w t)

def remoteRecordDrift (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := by
  classical
  exact (∑ i∈Finset.univ.filter (fun i => i∉range eL), ρL i/(w t-recordLeft (xL i) w t))+
    ∑ i∈Finset.univ.filter (fun i => i∉range eR), ρR i/(w t-recordRight (xR i) w t)

theorem retainedRecordForces_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) :
    retainedRecordForces xL xR eL eR w t=retainedRecordForces xL xR eL eR v t := by
  funext i
  cases i with
  | inl i => exact recordLeft_prefix hv he _
  | inr i => exact recordRight_prefix hv he _

theorem remoteRecordDrift_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) :
    remoteRecordDrift xL ρL xR ρR eL eR w t=remoteRecordDrift xL ρL xR ρR eL eR v t := by
  classical
  unfold remoteRecordDrift
  rw [he ⟨bot_le,le_rfl⟩]
  simp_rw [recordLeft_prefix hv he,recordRight_prefix hv he]

theorem recordInnovation_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (q : ℝ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ) :
    recordInnovation q xL ρL xR ρR w t=recordInnovation q xL ρL xR ρR v t := by
  change (w t - (∑ i,(-ρL i/2)*(recordLeft (xL i) w t-xL i)) -
    (∑ i,(-ρR i/2)*(recordRight (xR i) w t-xR i)))/Real.sqrt q = _
  rw [he ⟨bot_le,le_rfl⟩]
  simp_rw [recordLeft_prefix hv he,recordRight_prefix hv he]
  rfl

end IGBlueprint.Lib.N4_1


/-! The canonical original force reads preserve the closed bank
ordering and both sides of the stopping threshold. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1

variable {nL nR : ℕ} {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
  {w β : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {ζ : ℝ≥0∞} {T : ℝ≥0}

theorem record_path_conditions (hp : IsIntegratedSLEPath q xL xR ρL ρR w vL vR β ζ)
    (hW : Continuous w) (hLc : ∀ i, Continuous (vL i)) (hRc : ∀ j, Continuous (vR j))
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤ζ) {v : ℝ≥0 → ℝ}
    (hV : Continuous v) (he : EqOn v w (Icc 0 T)) :
    let L := fun t i => recordLeft (xL i) v t
    let R := fun t i => recordRight (xR i) v t
    (∀ t≤T, Antitone (L t) ∧ (∀ i, L t i≤v t) ∧
      (∀ j, v t≤R t j) ∧ Monotone (R t)) ∧
    (∀ t<T, ¬ForceWord.ThresholdCondition ρL ρR (v t) (L t) (R t)) ∧
    ((T:ℝ≥0∞)=ζ → ForceWord.ThresholdCondition ρL ρR (v T) (L T) (R T)) := by
  intro L R
  obtain ⟨hL,hR⟩ := stopped_force_read hp hW hLc hRc hT hTl hV he
  have hp' := hp.isSLEPathUpTo hTl
  have hle_of_prefix {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ t<T, f t≤g t) (t : ℝ≥0) (ht : t≤T) : f t≤g t := by
    have hcl : closure (Ico 0 T)⊆{t | f t≤g t} :=
      closure_minimal (fun t ht => h t ht.2) (isClosed_le hf hg)
    rw [closure_Ico hT.ne] at hcl
    exact hcl ⟨bot_le,ht⟩
  have hLe (t : ℝ≥0) (ht : t≤T) : L t=(fun i => vL i t) :=
    funext fun i => (hL i ⟨bot_le,ht⟩).symm
  have hRe (t : ℝ≥0) (ht : t≤T) : R t=(fun i => vR i t) :=
    funext fun i => (hR i ⟨bot_le,ht⟩).symm
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [hLe t ht,hRe t ht,he ⟨bot_le,ht⟩]
    refine ⟨fun i j hij => ?_,fun i => ?_,fun j => ?_,fun i j hij => ?_⟩
    · exact hle_of_prefix (hLc j) (hLc i) (fun s hs => hp'.antitone_vL (ENNReal.coe_lt_coe.2 hs) hij) t ht
    · exact hle_of_prefix (hLc i) hW (fun s hs => hp'.vL_le_w (ENNReal.coe_lt_coe.2 hs) i) t ht
    · exact hle_of_prefix hW (hRc j) (fun s hs => hp'.w_le_vR (ENNReal.coe_lt_coe.2 hs) j) t ht
    · exact hle_of_prefix (hRc i) (hRc j) (fun s hs => hp'.monotone_vR (ENNReal.coe_lt_coe.2 hs) hij) t ht
  · intro t ht
    rw [hLe t ht.le,hRe t ht.le,he ⟨bot_le,ht.le⟩]
    exact hp'.not_threshold (ENNReal.coe_lt_coe.2 ht)
  · intro ht
    rw [hLe T le_rfl,hRe T le_rfl,he ⟨bot_le,le_rfl⟩]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hterm⟩ := hp
    have hcont : Continuous (fun t => (w t,fun i => vL i t,fun j => vR j t)) :=
      hW.prodMk ((continuous_pi hLc).prodMk (continuous_pi hRc))
    exact hterm T hT ht _ _ _ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_path_conditions
