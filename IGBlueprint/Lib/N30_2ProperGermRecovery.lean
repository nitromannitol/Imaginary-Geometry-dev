import IGBlueprint.Lib.N30_2GermPrescribed
import IGBlueprint.Lib.N30_2PairRecovery
import IGBlueprint.Lib.N30_2RecordedMean
import IGBlueprint.Lib.N30_2SplitConditional

/-! Assemble the actual proper-domain analytic inputs with the frozen
absolute split mean and labelled germ. The only remaining inputs are
labelled containment on the record events and the paired geometric
near-bank and dimension conditions. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N30_2ProperGermRecovery

open N30_2GermContainment N30_2GermPrescribed N30_2CountableCutoffs N30_2PairLaw N30_2PairRecovery

/-- The actual frozen absolute split mean has a single centered
version measurable in its original observation sigma algebra. -/
theorem exists_centered_mean_version {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {b : Background} (hb : b.gauge = .absolute) {G : MeasurableSpace Ω} {h M : Ω → Fld b.U} {A : Ω → Window}
    (hs : letI := mΩ; SplitMean b P G h A M) :
    ∃ Mc : Ω → Fld b.U, Measurable[G] Mc ∧ Mc =ᵐ[P] fun ω => M ω-regular b.U b.m := by
  letI := mΩ
  have hrec : Recorded P G M := by
    have hId : b.gauge.pin ∘ M = M := by rw [hb]; rfl
    rw [← hId]
    exact hs.2.2.1
  obtain ⟨M',hM',he⟩ := N30_2RecordedMean.exists_measurable_of_recorded hrec
  let c := regular b.U b.m
  exact ⟨fun ω => M' ω-c,(N25_2.measurable_sub_fld c).comp hM',he.symm.mono fun ω hw => by change M' ω-c = M ω-c; rw [hw]⟩

/-- Centering the original field and a version of its split mean by the
same regular distribution preserves the exact scalar conditional mean. -/
theorem centered_split_mean_eval {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.gauge = .absolute) (hU : ZBAdmissible b.U) (hm : Harmonic (points b.U) b.m)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {h M Mc : Ω → Fld b.U} {A : Ω → Window}
    (hA : ∀ᵐ ω ∂P, A ω ≤ b.U) (hh : letI := mΩ; GFF P h b.m) (hs : letI := mΩ; SplitMean b P G h A M)
    (he : Mc =ᵐ[P] fun ω => M ω-regular b.U b.m) (φ : Test b.U) :
    (fun ω => Mc ω φ) =ᵐ[P] condExp G P (fun ω => (h ω-regular b.U b.m) φ) := by
  letI := mΩ
  have hml : LocallyIntegrableOn b.m (points b.U) := hm.continuousOn.locallyIntegrableOn b.U.isOpen.measurableSet
  let c := regular b.U b.m
  have hh₀ := ((N25_2.gff_iff hml).1 hh).2.2
  have hi : Integrable (fun ω => h ω φ) P := by
    refine ((N30_2ZeroBoundaryIso.memLp_eval hh₀ φ).integrable one_le_two |>.add (integrable_const (c φ))).congr ?_
    exact ae_of_all _ fun ω => by change h ω φ-c φ+c φ=h ω φ; ring
  have hcond := N30_2SplitConditional.splitMean_eval_condExp hb hU hG hA hh hs φ
  have hsub := condExp_sub hi (integrable_const (c φ)) G
  rw [condExp_const hG] at hsub
  filter_upwards [he,hcond,hsub] with ω hMc hM hsubω
  change Mc ω φ = condExp G P ((fun ω => h ω φ) - (fun _ => c φ)) ω
  rw [hMc,hsubω]
  change M ω φ-c φ = condExp G P (fun ω => h ω φ) ω-c φ
  rw [hM]

/-- The fixed local window for a given rational cutoff. It contains a
compact wall on the corresponding containment event and is disjoint
from the supported exterior energy tests. -/
def cutoffWindow (b : Background) (i : CutoffIdx) : Window :=
  ⟨points b.U ∩ interior (fixedCutoff i).F,b.U.isOpen.inter isOpen_interior⟩

theorem cutoffWindow_le (b : Background) (i : CutoffIdx) : cutoffWindow b i ≤ b.U := inter_subset_left

/-- Analytic recovery of the proper frozen germ mean on the actual
marked record, with explicit geometric and labelled-containment
inputs, using a centered measurable version of the original mean. -/
theorem recovers_proper_split_mean {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} (hb : b.gauge = .absolute) (hUne : (b.U : Set ℂ).Nonempty)
    (hU : ZBAdmissible b.U) (hm : Harmonic (points b.U) b.m)
    {h M Mc : Ω → Fld b.U} {A : Ω → Window} {R : Ω → X} (hR : Measurable R)
    (hh : GFF P h b.m) (hA : ∀ᵐ ω ∂P, A ω ≤ b.U) (hcompact : ∀ᵐ ω ∂P, IsCompact (b.wall (A ω)))
    {a : X → Window} (ha : Measurable a) (hee : A =ᵐ[P] a ∘ R)
    (hs : SplitMean b P (germ b P h R A) h A M)
    (hMc : Measurable[germ b P h R A] Mc) (hversion : Mc =ᵐ[P] fun ω => M ω-regular b.U b.m)
    (htest : ∀ (i : CutoffIdx) (B : Set Ω), MeasurableSet[observed R] B →
      let E := {ω | b.wall (a (R ω)) ⊆ interior (fixedCutoff i).F}
      condExp (readSigma P h) P ((E ∩ B).indicator (1 : Ω → ℝ)) =ᵐ[P]
        condExp (readSigma P (fun ω => restrictField (cutoffWindow b i) (h ω))) P ((E ∩ B).indicator (1 : Ω → ℝ)))
    {q : X × ((Fld b.U × Fld b.U) × (Fld b.U × Fld b.U)) → ℂ → ℝ}
    (hK : ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω-regular b.U b.m,Mc ω)), IsCompact (b.wall (a p.1)))
    (hrep : ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω-regular b.U b.m,Mc ω)),
      Harmonic ((b.U : Set ℂ) \ b.wall (a p.1)) (q p) ∧ Represents (p.2.1.2-p.2.2.2) ((b.U : Set ℂ) \ b.wall (a p.1)) (q p))
    (hnear : ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω-regular b.U b.m,Mc ω)),
      ∀ x ∈ (b.U : Set ℂ) \ b.wall (a p.1), ∀ t > 0, ∃ O : Set ℂ, IsOpen O ∧ b.wall (a p.1) ⊆ O ∧ O ⊆ b.U ∧
        ∀ z ∈ connectedComponentIn ((b.U : Set ℂ) \ b.wall (a p.1)) x ∩ O, |q p z| ≤ t)
    (hdim : ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω-regular b.U b.m,Mc ω)), ∀ C, IsCompact C → C ⊆ b.U →
      dimH (b.wall (a p.1) ∩ C) < ENNReal.ofReal (7/4 : ℝ)) : Recovers P R M := by
  let G := germ b P h R A
  letI := mΩ
  have hG : G ≤ mΩ := germ_le_ambient
  have hRg : Measurable[G] R := Measurable.of_comap_le (observed_record_le_germ hR)
  have hml : LocallyIntegrableOn b.m (points b.U) := hm.continuousOn.locallyIntegrableOn b.U.isOpen.measurableSet
  have hh₀ := ((N25_2.gff_iff hml).1 hh).2.2
  let K (r : X) := b.wall (a r)
  have hEm (i : CutoffIdx) : MeasurableSet {r : X | K r ⊆ interior (fixedCutoff i).F} :=
    ha (N30_2ContainmentEvent.measurableSet_wall_subset_open b.U isOpen_interior)
  have hzero (i : CutoffIdx) (f : zsSub b.U) (_ : (ratUnion i.1.2 : Set ℂ) ⊆ b.U) (hf : tsupport f.1 ⊆ (fixedCutoff i).Fᶜ) :
      condExp G P (fun ω => (h ω-regular b.U b.m) (cmTestOn f)) =ᵐ[P.restrict {ω | K (R ω) ⊆ interior (fixedCutoff i).F}] 0 := by
    let E := {ω | K (R ω) ⊆ interior (fixedCutoff i).F}
    have hE : MeasurableSet[observed R] E := ⟨_,hEm i,rfl⟩
    have hEm' : MeasurableSet E := hR.comap_le _ hE
    have hKE : ∀ᵐ ω ∂P.restrict E, IsCompact (b.wall (A ω)) ∧ b.wall (A ω) ⊆ points (cutoffWindow b i) := by
      filter_upwards [ae_restrict_of_ae hcompact,ae_restrict_of_ae hee,ae_restrict_mem hEm'] with ω hc he hω
      refine ⟨hc,fun z hz => ⟨hz.1,?_⟩⟩
      apply hω
      change z ∈ b.wall (a (R ω))
      rwa [← show A ω = a (R ω) from he]
    have hdis : Disjoint (tsupport f.1) (cutoffWindow b i : Set ℂ) := Set.disjoint_left.2 fun z hz hzV =>
      (hf hz) (interior_subset hzV.2)
    exact dirichlet_centered_zero_on_germ hb hUne hU hm (cutoffWindow_le b i) hR hh ha hee hE hKE (htest i) f hdis
  have hrec := recovers_mean_of_component_pair_inputs hUne hU hh₀ hG hRg hMc
    (centered_split_mean_eval hb hU hm hG hA hh hs hversion) hK hrep hnear hdim hEm hzero
  obtain ⟨hRm,F,hF,hFe⟩ := hrec
  refine ⟨hRm,fun r => F r + regular b.U b.m,(N25_2.measurable_add_fld _).comp hF,?_⟩
  filter_upwards [hFe,hversion] with ω hFω hv
  change F (R ω)+regular b.U b.m=M ω
  rw [hFω,hv,sub_add_cancel]

end IGBlueprint.Lib.N30_2ProperGermRecovery
