import IGBlueprint.Lib.N4_1ClosedLevLimit
import IGBlueprint.Lib.N4_1AmbientBrownianStop
import IGBlueprint.Lib.N4_1ReferenceObservation

/-! The full reference edge-or-lifetime observation is a finite stopping
time, obtained from the genuine driving-filtration announcing sequence. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N4_1Hit N4_1Cut N2_2Ito N2_2Integrand N2_2Adapt CurveBorel PathMeasurable
attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {q : ℝ} {w : Word}

set_option maxHeartbeats 1000000 in
theorem ambient_reference_closed_stop (hq : 0<q) (hw : w.ready)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F (drvW X) (drvL w X) (drvR w X) B (drvζ X))
    (r : RecordedDrive w X) (hXm : Measurable X) (hreg : Regular X P)
    {E : Set Sph} (hEc : IsClosed E)
    (hex : ∀ᵐ ω ∂P, ∃ T : ℝ≥0, 0<T ∧ (T:ℝ≥0∞)≤(X ω).life ∧
      (∀ t<T, pt ((X ω).η t)∉E) ∧ ((T:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η T)∈E)) :
    ∃ σ : Ω → ℝ≥0, IsStoppingTime (usualAugmentation F P) (stopE σ) ∧
      ∀ᵐ ω ∂P, 0<σ ω ∧ (σ ω:ℝ≥0∞)≤(X ω).life ∧
        (∀ t<σ ω, pt ((X ω).η t)∉E) ∧
        ((σ ω:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η (σ ω))∈E) := by
  obtain ⟨R,⟨hRst,hRmono,hRlt,hRex⟩,hRn⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hw.2 r
  let u (t : ℝ≥0) (ω : Ω) := pt (etaC X t ω)
  let τ (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    min ((hittingBtwn u E 0 (n:ℝ≥0) ω : ℝ≥0) : ℝ≥0∞) (R n ω)
  have hτ (n : ℕ) : IsStoppingTime (driveInfo P w X r) (τ n) :=
    (isStoppingTime_hit r hXm hreg hEc n).min (hRst n)
  let S (ω : Ω) := ⨆ n,τ n ω
  have hS : IsStoppingTime (driveInfo P w X r) S := by
    intro t
    have he : {ω | S ω≤(t:ℝ≥0∞)}=⋂ n,{ω | τ n ω≤(t:ℝ≥0∞)} := by
      ext ω
      simp [S,iSup_le_iff]
    change MeasurableSet[driveInfo P w X r t] {ω | S ω≤(t:ℝ≥0∞)}
    rw [he]
    exact MeasurableSet.iInter fun n => hτ n t
  have hSae : ∀ᵐ ω ∂P, S ω≠⊤ ∧ 0<(S ω).toNNReal ∧ S ω≤(X ω).life ∧
      (∀ t<(S ω).toNNReal, pt ((X ω).η t)∉E) ∧
      (S ω=(X ω).life ∨ pt ((X ω).η (S ω).toNNReal)∈E) := by
    filter_upwards [hreg,hex,ae_all_iff.2 hRlt,hRex] with ω hg ⟨T,hT,hTl,hbefore,hterm⟩ hlt hexh
    have hmono : Monotone fun n => (R n ω:ℝ≥0∞) := fun i j hij => ENNReal.coe_le_coe.2 (hRmono ω hij)
    have hsup : (⨆ n,(R n ω:ℝ≥0∞))=(X ω).life := by
      refine le_antisymm (iSup_le fun n => (hlt n).le) ?_
      by_contra hcon
      push Not at hcon
      obtain ⟨t,ht1,ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcon
      obtain ⟨n,hn⟩ := hexh t ht2
      have : (t:ℝ≥0∞)≤⨆ n,(R n ω:ℝ≥0∞) := le_iSup_of_le n (by exact_mod_cast hn)
      exact absurd ht1 (not_lt.2 this)
    have hRt := hsup ▸ tendsto_atTop_iSup hmono
    have hm : Monotone fun n => τ n ω := fun i j hij =>
      min_le_min (ENNReal.coe_le_coe.2 (hittingBtwn_mono_right u _ 0 (by exact_mod_cast hij))) (hmono hij)
    have hfin (n : ℕ) : τ n ω=(lev u E (fun n ω => (R n ω:ℝ≥0∞)) n ω:ℝ≥0∞) :=
      (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).symm
    have hv := closed_lev_tendsto (u:=u) (ω:=ω) hg.2.2 (fun t => by
      change pt (etaC X t ω)=pt ((X ω).η t)
      rw [etaC_eq (N4_3Start.eta_continuous hg.2.2)])
      hEc hTl hbefore hterm (R:=fun n ω => (R n ω:ℝ≥0∞)) hlt
      (fun n => by exact_mod_cast hRn n ω) hRt
    have he : S ω=(T:ℝ≥0∞) := tendsto_nhds_unique (tendsto_atTop_iSup hm)
      (hv.congr fun n => (hfin n).symm)
    rw [he,ENNReal.toNNReal_coe]
    exact ⟨ENNReal.coe_ne_top,hT,hTl,hbefore,hterm⟩
  let σ (ω : Ω) := (S ω).toNNReal
  have hSF := Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE r hS
  have hm : Measurable σ := ENNReal.measurable_toNNReal.comp hS.measurable'
  have hstop : IsStoppingTime (usualAugmentation F P) (stopE σ) := by
    intro t
    have haug : usualAugmentation (usualAugmentation F P) P=usualAugmentation F P := by
      rw [Ito.usualAugmentation_eq_rightCont,Ito.nullAugmented_usualAugmentation,Filtration.IsRightContinuous.eq]
    rw [← haug]
    apply N4_1Hit.measurableSet_aug_of_ae (P:=P) (F:=usualAugmentation F P)
      (A:={ω | stopE σ ω≤(t:ℝ≥0∞)}) (E:={ω | S ω≤(t:ℝ≥0∞)})
    · exact measurableSet_le (measurable_coe_nnreal_ennreal.comp hm) measurable_const
    · exact hSF t
    · filter_upwards [hSae] with ω hω
      change ((σ ω:ℝ≥0):ℝ≥0∞)≤(t:ℝ≥0∞) ↔ S ω≤(t:ℝ≥0∞)
      rw [ENNReal.coe_toNNReal hω.1]
  refine ⟨σ,hstop,?_⟩
  filter_upwards [hSae] with ω hω
  simpa only [σ,ENNReal.coe_toNNReal hω.1] using hω.2

end IGBlueprint.Lib.N4_1
