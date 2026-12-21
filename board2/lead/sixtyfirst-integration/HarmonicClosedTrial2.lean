import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N4_1ConditionalTerminalGreen
import IGBlueprint.Lib.N25_2GffLaw
import InteractingSLE.GFF.LocalSets.GermVersion
import Mathlib.Topology.Bases
import IGBlueprint.Lib.N4_1AmbientReferenceCondMean
import IGBlueprint.Lib.N4_5CompactMeanLimit

/-! Any own stop, capped at the actual lifetime, is the monotone limit of
pre-lifetime stops. This includes infinite holds. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Announced

open InteractingSLE N2_2Integrand N4_1 N4_1Rec

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The lifetime is a stopping time of the killed driving filtration. -/
theorem isStoppingTime_life (r : RecordedDrive w X) :
    IsStoppingTime (driveInfo P w X r) (fun ω => (X ω).life) := by
  intro t
  have hm : MeasurableSet[killedDrivingFiltration r t] {ω | (t:ℝ≥0∞) < (X ω).life} :=
    measurableSet_lt_life le_rfl
  have he : {ω | (X ω).life ≤ (t:ℝ≥0∞)} = {ω | (t:ℝ≥0∞) < (X ω).life}ᶜ := by
    ext ω
    simp [not_lt]
  change MeasurableSet[driveInfo P w X r t] {ω | (X ω).life ≤ (t:ℝ≥0∞)}
  rw [he]
  exact Ito.le_usualAugmentation _ _ _ _ hm.compl

/-- The actual capped stop admits an increasing pre-lifetime sequence. -/
theorem announce_capped_stop (hq : 0 < q) (hw : w.ready)
    (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
    {T : Ω → ℝ≥0∞} (hT : IsStoppingTime (driveInfo P w X r) T) :
    let σ := fun ω => min (T ω) (X ω).life
    ∃ (τ : ℕ → Ω → ℝ≥0∞),
      (∀ n, IsStoppingTime (driveInfo P w X r) (τ n)) ∧
      (∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life) ∧ Monotone τ ∧
      (∀ n, τ n ≤ σ) ∧ (∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) ∧
      (∀ᵐ ω ∂P, (∀ n, τ n ω < T ω) ↔ (X ω).life ≤ T ω) := by
  let σ := fun ω => min (T ω) (X ω).life
  have hσ : IsStoppingTime (driveInfo P w X r) σ := hT.min (isStoppingTime_life r)
  obtain ⟨R,hRst,hRae⟩ := N2_2.announced_of_coupling hq hw hC r
  let τ (n : ℕ) (ω : Ω) := min (σ ω) (runMax R n ω)
  refine ⟨τ,fun n => hσ.min (isStoppingTime_runMax hRst n),?_,?_,fun n ω => min_le_left _ _,?_,?_⟩
  · intro n
    filter_upwards [hRae] with ω ⟨hm,hR,_⟩
    exact (min_le_right _ _).trans_lt (by rw [runMax_eq hm]; exact (hR n).1)
  · intro n m hnm ω
    exact min_le_min_left _ (runMax_mono R ω hnm)
  · filter_upwards [hRae] with ω ⟨hm,hR,hlim⟩
    have h : Tendsto (fun n => min (σ ω) (R n ω)) atTop (𝓝 (min (σ ω) (X ω).life)) :=
      tendsto_const_nhds.min hlim
    have he : min (σ ω) (X ω).life = σ ω := min_eq_left (min_le_right _ _)
    rw [he] at h
    exact h.congr fun n => by rw [show τ n ω = min (σ ω) (runMax R n ω) from rfl,runMax_eq hm]
  · filter_upwards [hRae] with ω ⟨hm,hR,hlim⟩
    constructor
    · intro hall
      by_contra hn
      have ht : T ω < (X ω).life := not_le.1 hn
      obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds ht)).exists
      have he : τ n ω = T ω := by
        simp only [τ,σ,runMax_eq hm,min_eq_left ht.le,min_eq_left hn.le]
      exact (hall n).ne he
    · intro hl n
      exact ((min_le_right _ _).trans_lt (by rw [runMax_eq hm]; exact (hR n).1)).trans_le hl

/-- The open complement at a finite stop or at the full infinite lifetime. -/
def stoppedDomain (a : Stage) (s : ℝ≥0∞) : Set ℂ :=
  if s = ⊤ then N4_5K.offTr a.path else N4_5L.offAt a s

/-- The actual scalar Green covariance converges along a sequence of
pre-lifetime stops to the full stopped trace, also for infinite holds. -/
theorem stopped_cov_limit {a : Stage} (ha : a.generated) {s : ℝ≥0∞} (hs : s ≤ a.life)
    {t : ℕ → ℝ≥0∞} (hmono : Monotone t) (hlt : ∀ n, t n < a.life) (hle : ∀ n, t n ≤ s)
    (hlim : Tendsto t atTop (𝓝 s)) (φ : HTest) :
    Tendsto (fun n => greenCov (N4_5L.offAt a (t n)) φ φ) atTop
      (𝓝 (greenCov (stoppedDomain a s) φ φ)) := by
  by_cases hfin : s = ⊤
  · have he : s = a.life := le_antisymm hs (hfin.symm ▸ le_top)
    rw [stoppedDomain,if_pos hfin]
    rw [he] at hlim
    exact N4_5Q.traceCov a ha t hmono hlt hlim φ
  · rw [stoppedDomain,if_neg hfin]
    exact greenCov_closed_left ha hfin hs hmono hle hlim φ

/-- Actual bracket covariance of the stopped trace, including a full hold. -/
theorem vcov_stoppedDomain (hC : SignedCoupling q w P F X B h)
    (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hσ : ∀ᵐ ω ∂P, σ ω ≤ (X ω).life)
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (φ : HTest) :
    ∀ᵐ ω ∂P, vcov P X σ φ φ ω = greenCov (stoppedDomain (X ω) (σ ω)) φ φ := by
  filter_upwards [hgen,hσ,hlim,ae_all_iff.2 hτζ,ae_all_iff.2 (fun n => vcov_eq_greenCov hC (hτζ n) φ φ)]
    with ω hg hs hl hlt he
  have hA := vcov_tendsto_stop (A := ⟨w,id,fun _ => 0⟩) hC (fun n m hnm => hmono hnm ω)
    (fun n => hle n ω) hl φ φ
  have hB := stopped_cov_limit hg hs (fun n m hnm => hmono hnm ω) hlt (fun n => hle n ω) hl φ
  exact tendsto_nhds_unique (hA.congr fun n => he n) hB

end IGBlueprint.Lib.N42_1Announced
end


/-! Harmonicity of a limiting conditional mean is local on the surviving
open domain. Countable compactly supported tests allow one common
full-measure event even when the open domain is random. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1HarmonicLimit

open InteractingSLE InteractingSLE.LocalSets LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovAsm

/-- The finite unions of countable basis sets inside the half plane. -/
abbrev BasisIndex := Finset {s : Set ℂ // s ∈ countableBasis ℂ}

local instance : Countable {s : Set ℂ // s ∈ countableBasis ℂ} := (countable_countableBasis ℂ).to_subtype

def localWindow (i : BasisIndex) : Window :=
  ⟨H ∩ ⋃ s ∈ i, (s.1 : Set ℂ), QuantumZipper.isOpen_H.inter
    (isOpen_biUnion fun s _ => (isBasis_countableBasis ℂ).isOpen s.2)⟩

theorem localWindow_le (i : BasisIndex) : localWindow i ≤ hWin := inter_subset_left

/-- Every compact set in an open subset of the half plane has a
neighborhood from this countable family contained in that subset. -/
theorem exists_localWindow {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hOH : O ⊆ H) :
    ∃ i : BasisIndex, K ⊆ (localWindow i : Set ℂ) ∧ (localWindow i : Set ℂ) ⊆ O := by
  let V := {s : {s : Set ℂ // s ∈ countableBasis ℂ} | s.1 ⊆ O}
  have hcover : K ⊆ ⋃ s : V, s.1.1 := by
    intro z hz
    obtain ⟨s,hs,hzs,hsO⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (hKO hz) hO
    exact mem_iUnion.2 ⟨⟨⟨s,hs⟩,hsO⟩,hzs⟩
  obtain ⟨g,hg⟩ := hK.elim_finite_subcover (fun s : V => s.1.1)
    (fun s => (isBasis_countableBasis ℂ).isOpen s.1.2) hcover
  let i : BasisIndex := g.image Subtype.val
  refine ⟨i,?_,?_⟩
  · intro z hz
    refine ⟨hOH (hKO hz),?_⟩
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 (hg hz)
    exact mem_iUnion₂.2 ⟨s.1,Finset.mem_image.2 ⟨s,hs,rfl⟩,hzs⟩
  · intro z hz
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 hz.2
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hs
    exact v.2 hzs

/-- Harmonicity on every contained basis window implies harmonicity on the
whole open set, by the countable Laplacian-test characterization. -/
theorem harmonic_of_localWindows {T : HField} {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H)
    (h : ∀ i : BasisIndex, (localWindow i : Set ℂ) ⊆ O → IsHarmonicDistOn T (localWindow i)) :
    IsHarmonicDistOn T O := by
  let U : Window := ⟨O,hO⟩
  refine isHarmonicDistOn_of_lapTest (U := U) hOH fun j => ?_
  let f := toZs (distGen U j)
  obtain ⟨i,hi,hiO⟩ := exists_localWindow f.2.2.1 hO f.2.2.2 hOH
  let g : zsSub (localWindow i : Set ℂ) := ⟨f.1,f.2.1,f.2.2.1,hi⟩
  rw [lapTest_congr hOH (localWindow_le i) f g rfl]
  exact IsHarmonicDistOn.apply_lapTest_eq_zero (localWindow i).isOpen (h i hiO)
    (localWindow_le i) subset_rfl g

/-- A tested almost-sure limit of harmonic distributions is harmonic on
any open subset common to the earlier domains. No measurability of the
random domain or its support condition is needed here. -/
theorem ae_harmonic_tested_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → HField} {Mn : ℕ → Ω → HField} {O : Ω → Set ℂ} {On : ℕ → Ω → Set ℂ}
    (hO : ∀ᵐ ω ∂P, IsOpen (O ω) ∧ O ω ⊆ H)
    (hOn : ∀ n, ∀ᵐ ω ∂P, IsOpen (On n ω) ∧ O ω ⊆ On n ω ∧ IsHarmonicDistOn (Mn n ω) (On n ω))
    (hlim : ∀ φ : HTest, ∀ᵐ ω ∂P, Tendsto (fun n => Mn n ω φ) atTop (𝓝 (M ω φ))) :
    ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (O ω) := by
  have he (i : BasisIndex) (j : ℕ × ℕ) := hlim (lapTest (localWindow i) (toZs (distGen (localWindow i) j)))
  filter_upwards [hO,ae_all_iff.2 hOn,ae_all_iff.2 fun i => ae_all_iff.2 (he i)] with ω h₀ hn ht
  refine harmonic_of_localWindows h₀.1 h₀.2 fun i hi => ?_
  refine isHarmonicDistOn_of_lapTest (localWindow_le i) fun j => ?_
  have hz (n : ℕ) : Mn n ω (lapTest (localWindow i) (toZs (distGen (localWindow i) j))) = 0 :=
    IsHarmonicDistOn.apply_lapTest_eq_zero (hn n).1 (hn n).2.2 (localWindow_le i) (hi.trans (hn n).2.1) _
  exact tendsto_nhds_unique (ht i j) (tendsto_const_nhds.congr fun n => (hz n).symm)

end IGBlueprint.Lib.N42_1HarmonicLimit
end


/-! The actual stopped conditional mean is a distribution. The scalar
reference character and mean theorem applies to an arbitrary ordered
word and to any recorded sigma field that reads the terminal integral
and bracket. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedMean

open N2_2Integrand N2_2Ito InteractingSLE InteractingSLE.Coupling N4_1

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The scalar closed character and covariance readers determine a
measurable distributional mean for the same actual stopped field. -/
theorem exists_closed_mean (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace)
    (hI : ∀ φ : HTest, @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; ilimF hC (isStoppingTime_filt hC r hσ) φ) P)
    (hV : ∀ φ : HTest, @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; vcov P X σ φ φ) P) :
    letI := mΩ
    ∃ M : Ω → HField, Measurable[G] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (vcov P X σ φ φ ω)) := by
  letI := mΩ
  have hGm := hG.trans (stop_le hσ)
  have hχ (φ : HTest) := ambient_reference_condExp_cexp hq hw hC r hσ hG φ (hI φ) (hV φ)
  have hmean₀ (ψ : HTest) := ambient_reference_cond_mean hq hw hC r hσ hG ψ
    (fun t => hI (t • ψ)) (fun t => hV (t • ψ))
  have hcf (ψ : HTest) (t : ℝ) :
      P[fun ω => cexp (I*((t*(h ω-meanD w q) ψ:ℝ):ℂ)) | G] =ᵐ[P]
      fun ω => cexp (I*((t*(P[fun ω => (h ω-meanD w q) ψ | G]) ω:ℝ):ℂ)) *
        ((Real.exp (-(1/2)*(t^2*vcov P X σ ψ ψ ω)) : ℝ):ℂ) := by
    let c := cexp (-(I*(meanD w q (t • ψ):ℂ)))
    have he : (fun ω => cexp (I*((t*(h ω-meanD w q) ψ:ℝ):ℂ))) =
        c • fun ω => cexp (I*(h ω (t • ψ):ℂ)) := by
      funext ω
      simp only [Pi.smul_apply,smul_eq_mul,c,← Complex.exp_add,sub_apply,map_smul]
      congr 1
      push_cast
      ring
    rw [he]
    filter_upwards [condExp_smul c (fun ω => cexp (I*(h ω (t • ψ):ℂ))) G,hχ (t • ψ),
      ilimF_smul hC (isStoppingTime_filt hC r hσ) t ψ,hmean₀ ψ] with ω h1 h2 h3 h4
    rw [h1,Pi.smul_apply,h2,kexp,charGaussian,h3,vcov_smul_left,vcov_smul_right,
      show c = cexp (-(I*(meanD w q (t • ψ):ℂ))) from rfl,smul_eq_mul,
      h4,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,map_smul]
    congr 1
    push_cast
    ring
  obtain ⟨M₀,hM₀,hMread⟩ := WholeField.exists_condMean_version (gff_centred hC) hGm (q := fun ψ => vcov P X σ ψ ψ) hcf
  have hm (φ : HTest) : (fun ω => (M₀ ω+meanD w q) φ) =ᵐ[P]
      fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω := by
    filter_upwards [hMread φ,hmean₀ φ] with ω h1 h2
    simp only [add_apply]
    rw [h1,h2]
    ring
  refine ⟨fun ω => M₀ ω+meanD w q,(measurable_add_distOnConst _).comp hM₀,hm,fun φ => ?_⟩
  filter_upwards [hχ φ,hm φ] with ω h1 h2
  rw [h1,kexp,h2]

/-- The increasing pre-lifetime records supply both actual readers.
The identity launch is used only to specialize the existing word theorem. -/
theorem exists_announced_mean (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) :
    let G := ⨆ n, (hτ n).measurableSpace
    letI := mΩ
    ∃ M : Ω → HField, Measurable[G] M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD w q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (vcov P X σ φ φ ω)) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hG : G ≤ hσ.measurableSpace := iSup_le fun n => (hτ n).measurableSpace_mono hσ (hle n)
  have ha (φ : HTest) := aesm_terminal_record (A := ⟨w,id,fun _ => 0⟩) hq hC r hτ hτζ hmono hσ hle hlim φ φ
  exact exists_closed_mean hq hw hC r hσ hG (fun φ => (ha φ).1) (fun φ => (ha φ).2)

end IGBlueprint.Lib.N42_1ClosedMean
end


/-! The conditional field mean at the closed horizon is harmonic off
the entire actual stopped trace. The earlier master fields converge
on every tested coordinate by the increasing-record martingale theorem.
This retains the cut-off components as well as the active component. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ClosedHarmonic

open N42_1Announced N42_1HarmonicLimit N2_2Integrand N4_1 N4_5L
open InteractingSLE InteractingSLE.LocalSets LQGMetric

theorem stopped_open {a : Stage} (ha : a.generated) {s : ℝ≥0∞} (hs : s ≤ a.life) :
    IsOpen (stoppedDomain a s) ∧ stoppedDomain a s ⊆ H := by
  by_cases ht : s = ⊤
  · rw [stoppedDomain,if_pos ht]
    exact ⟨(N4_5K.offTr a.path).isOpen,N4_5K.offTr_sub a.path⟩
  · rw [stoppedDomain,if_neg ht,N4_5ZP.offAt_eq]
    refine ⟨QuantumZipper.isOpen_H.sdiff ?_,sdiff_subset⟩
    exact (isCompact_Icc.image_of_continuousOn (ha.1.2.1.mono fun t ht =>
      (ENNReal.coe_le_coe.2 ht.2).trans (ENNReal.coe_toNNReal_le_self.trans hs))).isClosed

theorem stopped_subset {a : Stage} (ha : a.generated) {s t : ℝ≥0∞} (ht : t ≤ s) :
    stoppedDomain a s ⊆ offAt a t := by
  by_cases htop : s = ⊤
  · rw [stoppedDomain,if_pos htop]
    exact N4_5CompactMeanLimit.subset_offAt ha (fun _ h => h) t
  · rw [stoppedDomain,if_neg htop]
    exact N4_5ZO.offAt_anti ht htop

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- All earlier stopped mean distributions converge on each fixed test to
the exact stochastic-integral reader at the announced closed horizon. -/
theorem tested_mean_limit (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    {Mn : ℕ → Ω → HField} {M : Ω → HField}
    (hmn : ∀ n φ, (fun ω => Mn n ω φ) =ᵐ[P]
      fun ω => meanD w q φ - ilimF hC (isStoppingTime_filt hC r (hτ n)) φ ω)
    (hm : ∀ φ, (fun ω => M ω φ) =ᵐ[P]
      fun ω => meanD w q φ - ilimF hC (isStoppingTime_filt hC r hσ) φ ω)
    (φ : HTest) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Mn n ω φ) atTop (𝓝 (M ω φ)) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hG : G ≤ hσ.measurableSpace := iSup_le fun n => (hτ n).measurableSpace_mono hσ (hle n)
  have ha (t : ℝ) := aesm_terminal_record (A := ⟨w,id,fun _ => 0⟩) hq hC r hτ hτζ hmono hσ hle hlim (t • φ) (t • φ)
  have hc := ambient_reference_cond_mean hq hw hC r hσ hG φ (fun t => (ha t).1) (fun t => (ha t).2)
  have hcn := fun n => condExp_centred hC hq hw r (hτ n) (hτζ n) φ
  have ht := tendsto_ae_condExp (μ := P) (ℱ := stopFilt hτ (fun n => hmono (Nat.le_succ n)))
    (fun ω => (h ω - meanD w q) φ)
  filter_upwards [ht,hc,hm φ,ae_all_iff.2 hcn,ae_all_iff.2 fun n => hmn n φ] with ω ht hc hm hcn hmn
  change Tendsto (fun n => P[fun ω => (h ω - meanD w q) φ | (hτ n).measurableSpace] ω)
    atTop (𝓝 (P[fun ω => (h ω - meanD w q) φ | G] ω)) at ht
  have hz : Tendsto (fun n => meanD w q φ +
      P[fun ω => (h ω - meanD w q) φ | (hτ n).measurableSpace] ω) atTop
      (𝓝 (meanD w q φ + P[fun ω => (h ω - meanD w q) φ | G] ω)) :=
    tendsto_const_nhds.add ht
  have he : meanD w q φ + P[fun ω => (h ω - meanD w q) φ | G] ω = M ω φ := by
    rw [hc,hm]
    ring
  rw [he] at hz
  exact hz.congr (fun n => by rw [hcn n,hmn n]; ring)

/-- Harmonicity persists across the finite lifetime or an infinite hold,
including every component separated from the active hull. -/
theorem ae_harmonic_closed (hq : 0 < q) (hw : w.ordered)
    (hC : SignedCoupling q w P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P w X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ (X ω).life)
    (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    {M : Ω → HField}
    (hm : ∀ φ, (fun ω => M ω φ) =ᵐ[P]
      fun ω => meanD w q φ - ilimF hC (isStoppingTime_filt hC r hσ) φ ω) :
    ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (stoppedDomain (X ω) (σ ω)) := by
  have hex (n : ℕ) := exists_master hC hq hw r (hτ n) (hτζ n)
  choose Mn hMn hmn hχ using hex
  have hharm (n : ℕ) := ae_isHarmonicDistOn_master hC hq hw r (hτ n) (hτζ n) (hmn n)
  refine ae_harmonic_tested_limit (Mn := Mn) (On := fun n ω => offAt (X ω) (τ n ω)) ?_ ?_
    (tested_mean_limit hq hw hC r hτ hτζ hmono hσ hle hlim hmn hm)
  · filter_upwards [hgen,hσζ] with ω hg hs
    exact stopped_open hg hs
  · intro n
    filter_upwards [hgen,hτζ n,hharm n] with ω hg ht hh
    exact ⟨(N4_5M.offAt_open hg.1 ht).1,stopped_subset hg (hle n ω),hh⟩

end IGBlueprint.Lib.N42_1ClosedHarmonic

#print axioms IGBlueprint.Lib.N42_1ClosedHarmonic.stopped_open
#print axioms IGBlueprint.Lib.N42_1ClosedHarmonic.stopped_subset
#print axioms IGBlueprint.Lib.N42_1ClosedHarmonic.tested_mean_limit
#print axioms IGBlueprint.Lib.N42_1ClosedHarmonic.ae_harmonic_closed
end
