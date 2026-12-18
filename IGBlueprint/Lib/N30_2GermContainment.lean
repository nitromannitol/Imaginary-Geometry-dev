import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N30_2GermEventApprox
import IGBlueprint.Lib.N30_2DirichletContainment

/-! The exact compact absolute-gauge labelled germ has centered
exterior smooth Dirichlet noise on each containment event. Record
event containment extends to the joint local field and record, and
replayed smaller grid patches determine the germ event eventually. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2GermContainment

open N30_2ReadIndependence N30_2JointContainment N30_2GermEventApprox

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]
  {b : Background} {R : Ω → X} {h : Ω → Fld b.U} {A : Ω → Window}

/-- The labelled record is measurable in the actual frozen germ. -/
theorem observed_record_le_germ (hR : Measurable R) : observed R ≤ germ b P h R A := by
  refine le_iInf fun n => ?_
  intro B hB
  obtain ⟨s,hs,rfl⟩ := hB
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨hR hs,⟨(fun ω => (R ω,germPatch b (h ω) (A ω) n)) ⁻¹' (s ×ˢ Set.univ),
    ⟨s ×ˢ Set.univ,hs.prod MeasurableSet.univ,rfl⟩,?_⟩⟩
  exact ae_of_all _ fun ω => by simp

/-- The frozen labelled germ is an ambient sub-sigma algebra. -/
theorem germ_le_ambient : germ b P h R A ≤ mΩ :=
  (iInf_le _ 0).trans (readSigma_le_ambient _)

/-- Every measurable germ event is approximated on the fixed
containment event by measurable events of the joint record/local field. -/
theorem exists_eventually_joint {V : Window} (hVU : V ≤ b.U) (hb : b.gauge = .absolute)
    {a : X → Window} (ha : Measurable a) (hee : A =ᵐ[P] a ∘ R)
    {E : Set Ω} (hK : ∀ᵐ ω ∂P.restrict E, IsCompact (b.wall (A ω)) ∧ b.wall (A ω) ⊆ points V)
    {B : Set Ω} (hB : MeasurableSet[germ b P h R A] B) :
    ∃ Bₙ : ℕ → Set Ω, (∀ n, MeasurableSet[observed (fun ω => (R ω,restrictField V (h ω)))] (Bₙ n)) ∧
      (∀ᵐ ω ∂P.restrict E, ∀ᶠ n : ℕ in atTop, ω ∈ Bₙ n ↔ ω ∈ B) := by
  let T (ω : Ω) := (R ω,restrictField V (h ω))
  let S (n : ℕ) (ω : Ω) := (R ω,germPatch b (h ω) (A ω) n)
  have hread (n : ℕ) := known_of_readSigma (S n) ((iInf_le (fun k => readSigma P (S k)) n) _ hB)
  have hcode (n : ℕ) : ∃ D : Set (X × Patch), MeasurableSet D ∧ ∀ᵐ ω ∂P, ω ∈ B ↔ S n ω ∈ D := by
    obtain ⟨C,hC,hBC⟩ := hread n
    obtain ⟨D,hD,rfl⟩ := hC
    exact ⟨D,hD,hBC⟩
  choose D hD hBD using hcode
  let F (n : ℕ) (p : X × Fld V) := (p.1,N30_2PatchReplay.replay b V n (a p.1,p.2))
  have hF (n : ℕ) : Measurable (F n) := measurable_fst.prodMk
    ((N30_2PatchReplay.measurable_replay b V n).comp ((ha.comp measurable_fst).prodMk measurable_snd))
  refine ⟨fun n => T ⁻¹' ((F n) ⁻¹' D n),fun n => ⟨_,hF n (hD n),rfl⟩,?_⟩
  have hAll := ae_all_iff.2 hBD
  filter_upwards [hK,ae_restrict_of_ae hee,ae_restrict_of_ae hAll] with ω ⟨hc,hcV⟩ hA hobs
  filter_upwards [N30_2GridClearance.eventually_grid_subset hc V.isOpen hcV] with n hn
  have he := N30_2PatchReplay.replay_eq_germPatch hb hVU n (h ω) (A ω) hn
  have hFn : F n (T ω) = S n ω := by
    change (R ω,N30_2PatchReplay.replay b V n (a (R ω),restrictField V (h ω))) = (R ω,germPatch b (h ω) (A ω) n)
    rw [← show A ω = a (R ω) from hA,he]
  change F n (T ω) ∈ D n ↔ ω ∈ B
  rw [hFn]
  exact (hobs n).symm

/-- Exterior noise is centered on a compact record-containment event
given the entire exact labelled germ, assuming the original labelled
containment test on record events. -/
theorem condExp_zero_on_germ {V : Window} (hVU : V ≤ b.U) (hb : b.gauge = .absolute)
    (hR : Measurable R) (hh : Measurable h) {a : X → Window} (ha : Measurable a) (hee : A =ᵐ[P] a ∘ R)
    {E : Set Ω} (hE : MeasurableSet[observed R] E)
    (hK : ∀ᵐ ω ∂P.restrict E, IsCompact (b.wall (A ω)) ∧ b.wall (A ω) ⊆ points V)
    {Y : Ω → ℝ} (hYi : Integrable Y P) (hYH : AEStronglyMeasurable[readSigma P h] Y P)
    (hzero : condExp (readSigma P (fun ω => restrictField V (h ω))) P Y =ᵐ[P] 0)
    (htest : ∀ B, MeasurableSet[observed R] B → condExp (readSigma P h) P ((E ∩ B).indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (fun ω => restrictField V (h ω))) P ((E ∩ B).indicator (1 : Ω → ℝ))) :
    condExp (germ b P h R A) P Y =ᵐ[P.restrict E] 0 := by
  let G := germ b P h R A
  let L (ω : Ω) := restrictField V (h ω)
  letI := mΩ
  have hG : G ≤ mΩ := germ_le_ambient
  have hEg : MeasurableSet[G] E := observed_record_le_germ hR _ hE
  have hLm : Measurable L := (N2_3R.measurable_restrictField hVU).comp hh
  have hLH : readSigma P L ≤ readSigma P h := N30_2Ker.readSigma_mono (N2_3R.measurable_restrictField hVU) (ae_of_all _ fun _ => rfl)
  have hInt (B : Set Ω) (hB : MeasurableSet[G] B) : ∫ ω in B, Y ω ∂P.restrict E = 0 := by
    obtain ⟨Bₙ,hBn,happ⟩ := exists_eventually_joint hVU hb ha hee hK hB
    have hBnm : ∀ n, MeasurableSet (Bₙ n) := fun n => (hR.prodMk hLm).comap_le _ (hBn n)
    apply integral_zero_of_eventually_events hYi.restrict (hG B hB) hBnm ?_ happ
    intro n
    exact integral_zero_on_joint hR hLm (readSigma_le_ambient h) hLH (measurable_readSigma hLm)
      hYi hYH hzero hE htest (hBn n)
  have h := ae_eq_condExp_of_forall_setIntegral_eq hG hYi.restrict
    (fun B _ _ => integrableOn_zero) (fun B hB _ => by rw [integral_zero]; exact (hInt B hB).symm)
    (stronglyMeasurable_zero.aestronglyMeasurable : AEStronglyMeasurable[G] (0 : Ω → ℝ) (P.restrict E))
  exact (condExp_restrict_ae_eq_restrict hG hEg hYi).symm.trans h.symm

end IGBlueprint.Lib.N30_2GermContainment
