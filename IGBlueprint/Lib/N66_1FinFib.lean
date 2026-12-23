import IGBlueprint.Lib.N66_1FinLaw
import IGBlueprint.Lib.N47_2FinLawEnv

/-!
# Node 66.1: the product law on a fibre of the banks

`fibreStep`: a law of the field which is, off the banks, a free field around a mean `T` of logarithmic growth, and which has the heights of the
words in the cells, is the product law of the cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5J
open SupercriticalConformalCovariance (IsConformalBijection)

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve}

/-- The field in a valid cell, as a function of the outward field, is measurable. -/
theorem meas_coord (hu : u ∈ H) (h : Z.occupiedAt u X) {C : Chamber} {d : RoundCell} (hC : C ∈ Z.disks) (hv : d.coverValid K w u Z C) :
    Measurable (coordField (U := hWin) hWin (gc d u) (d.projected u).arg (chi (dual K))) := by
  have hG := gc_conf hu h hC hv.1
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := hWin) (V := hWin) (fun _ z => gc d u z)
    (fun _ z => -chi (dual K) * (d.projected u).arg z) (fun _ => hG.hol) (fun _ => hG.inj) (fun _ => hG.maps) (fun _ _ => measurable_const)
    (fun _ => continuousOn_const.mul hv.2.2.2.2.1) fun _ _ => measurable_const
  exact h1.comp (measurable_id.prodMk (measurable_const (a := ())))

theorem fibreStep : FibreStep := by
  intro K w u hK hu Z X T d J hJ hX hT hg hc hd hh
  have hK0 : 0 < K := by linarith [hK.1]
  set k := dual K
  have hout : Measurable (centeredOut k) := N56_9Fin.meas_out _
  set μ : Measure HField := J.map (centeredOut k) with hμ
  have hμp : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hout.aemeasurable).2 inferInstance
  let U : TopologicalSpace.Opens ℂ := ⟨H \ trc u Z, off_open hu hX⟩
  have hU : (U : Set ℂ) ⊆ H := sdiff_subset
  have hc' : ∀ φ : HTest, ∫ g : HField, cis (g φ) ∂μ = charGaussian (T φ) (greenCov (U : Set ℂ) φ φ) := fun φ => by
    rw [hμ, integral_map hout.aemeasurable]
    · exact hc φ
    · exact ((show Continuous cis by unfold cis; fun_prop).measurable.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable
  have hz := zb hU hT hc'
  -- one cell
  have hmc : ∀ C ∈ Z.disks, Measurable (coordField (U := hWin) hWin (gc (d C) u) ((d C).projected u).arg (chi k)) := fun C hC =>
    meas_coord hu hX hC (hd C hC)
  have heq : ∀ C, (d C).coverField K u = signedIn k ∘ coordField hWin (gc (d C) u) ((d C).projected u).arg (chi k) ∘ centeredOut k := fun C => rfl
  have hms : Measurable (signedIn k) := meas_in _
  have hmf : ∀ C ∈ Z.disks, Measurable ((d C).coverField K u) := fun C hC => by
    rw [heq]; exact hms.comp ((hmc C hC).comp hout)
  refine ⟨fun C hC => ⟨hd C hC, (hmf C hC).aemeasurable, ?_⟩, ?_⟩
  · have hv := hd C hC
    have hbv := hv.2.2.2.1.1
    have hhC : ∀ᵐ g ∂μ, Heights (d C).b (coordField hWin (gc (d C) u) ((d C).projected u).arg (chi k) g) := by
      obtain ⟨S, hS, hSJ⟩ : ∃ S : Set HField, S ∈ ae J ∧ ∀ g ∈ S, Heights (d C).b (outF (d C) K u g) := ⟨_, hh, fun g hg => hg C hC⟩
      -- the inverse of the outward map
      have hinv : ∀ᵐ g ∂μ, signedIn k g ∈ S := by
        obtain ⟨S', h2, h3, h4⟩ : ∃ S' ⊆ S, MeasurableSet S' ∧ S' ∈ ae J := by
          refine ⟨(toMeasurable J Sᶜ)ᶜ, compl_subset_comm.1 (subset_toMeasurable _ _), (measurableSet_toMeasurable _ _).compl, ?_⟩
          rw [mem_ae_iff, compl_compl, measure_toMeasurable]
          exact hS
        have h5 : ∀ᵐ g ∂μ, signedIn k g ∈ S' := by
          rw [hμ]
          refine (ae_map_iff hout.aemeasurable (hms h3)).2 ?_
          filter_upwards [h4] with g hg
          rw [in_out]; exact hg
        exact h5.mono fun g hg => h2 hg
      filter_upwards [hinv] with g hg
      have h1 := hSJ _ hg
      have h2 : centeredOut k (signedIn k g) = g := by rw [N42_3Fin.signedIn_eq]; exact N47_2Fin.out_ret k g
      show Heights (d C).b (coordField hWin (gc (d C) u) ((d C).projected u).arg (chi k) g)
      conv_rhs => rw [← h2]
      exact h1
    have h1 := cell_law (T := T) hbv hU hT hz (cel_comp hu hX hC hv.1) (cel_bij hu hX hC hv.1) hv.2.2.2.2 (R := trc u Z) rfl hg (hmc C hC) hhC
    rw [heq, ← Measure.map_map hms ((hmc C hC).comp hout), ← Measure.map_map (hmc C hC) hout, h1]
    exact inner_law hK0 hbv
  · -- independence
    have hind : iIndepFun (fun (C : Z.disks) => signedIn k ∘ coordField (U := hWin) hWin (gc (d C.1) u) ((d C.1).projected u).arg (chi k)) μ := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hs
      let e : Fin S.card ≃ S := S.equivFin.symm
      let D : Fin S.card → Chamber := fun i => (e i).1.1
      have hD : ∀ i, D i ∈ Z.disks := fun i => (e i).1.2
      have hDi : Function.Injective D := fun i j hij => e.injective (Subtype.ext (Subtype.ext hij))
      have hcf := fun i => gc_conf hu hX (hD i) (hd _ (hD i)).1
      have hpc : ∀ i, (pchart (gc (d (D i)) u) ((d (D i)).projected u).arg).IsConformal := fun i => isConformal_pchart (hcf i).hol (hcf i).maps (hcf i).inj
      have hdm : ∀ i, ((pchart (gc (d (D i)) u) ((d (D i)).projected u).arg).dom : Set ℂ) = cel (d (D i)) u := fun i => (hpc i).coe_dom
      have h1 := indep_pull (U := U) (fun i => gc (d (D i)) u) (fun i => ((d (D i)).projected u).arg) hpc (fun i => (hcf i).inj)
        (fun i => (hd _ (hD i)).2.2.2.2.1) (fun i z hz => by
          have hz' : z ∈ cel (d (D i)) u := hdm i ▸ hz
          exact cel_sub hu hX (hD i) (hd _ (hD i)).1 hz') hU
        (fun i => by rw [hdm]; exact isOpen_diff_comp U.isOpen (cel_comp hu hX (hD i) (hd _ (hD i)).1))
        (fun i j hij => by
          show Disjoint ((pchart _ _).dom : Set ℂ) ((pchart _ _).dom : Set ℂ)
          rw [hdm, hdm]; exact cel_disj hu hX (hD i) (hd _ (hD i)).1 (hD j) (hd _ (hD j)).1 fun h => hij (hDi h)) (chi k) hz
      have h2 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (h1.comp (fun _ => signedIn k) fun _ => hms)) Finset.univ
        (sets := fun i => sets (e i).1) fun i _ => hs _ (e i).2
      have h3 : (⋂ i ∈ (Finset.univ : Finset (Fin S.card)), (signedIn k ∘ fun h => pullAdd hWin (gc (d (D i)) u) (fun z => -chi k * ((d (D i)).projected u).arg z) h) ⁻¹' sets (e i).1) =
          ⋂ C ∈ S, (signedIn k ∘ coordField (U := hWin) hWin (gc (d C.1) u) ((d C.1).projected u).arg (chi k)) ⁻¹' sets C := by
        ext g
        simp only [mem_iInter, Finset.mem_univ, true_imp_iff]
        constructor
        · intro h C hC
          have := h (e.symm ⟨C, hC⟩)
          simp only [D, Equiv.apply_symm_apply] at this
          exact this
        · exact fun h i => h _ (e i).2
      rw [h3] at h2
      rw [h2, ← Finset.prod_coe_sort S]
      exact Fintype.prod_equiv e _ _ fun i => rfl
    have h4 := N47_2FinLaw.indep_map hout.aemeasurable (fun C : Z.disks => hms.comp (hmc C.1 C.2)) hind
    exact h4

end IGBlueprint.Lib.N66_1Fin
