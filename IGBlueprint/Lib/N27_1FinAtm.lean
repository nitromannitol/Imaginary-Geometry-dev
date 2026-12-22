import IGBlueprint.Lib.N27_1FinRec
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N25_6FinDisk
import IGBlueprint.Lib.N31_4
import IGBlueprint.Lib.N4_5O
import IGBlueprint.Lib.N26_1FinField

/-!
# Node 27.1: the observed experiments have no atoms

A comparison law which is equivalent to a chordal experiment cannot be a point mass
(`experiment_no_atom`); so an observation whose law is compared with the experiment is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem test_pos {φ : Test hWin} (hφ : φ ≠ 0) : 0 < greenCov (points hWin) φ φ := by
  have hE : 0 < InteractingSLE.LocalSets.energyC (φ : ℂ → ℝ) := by
    have h1 := N31_4.energy_eq φ
    have h2 : 0 < N31_4.ip (φ : ℂ → ℝ) φ :=
      (N31_4.ip_self_nonneg φ).lt_of_ne fun h => hφ (N31_4.eq_zero_of_ip_self φ h.symm)
    rw [← h1, QuantumZipper.K3.energy_eq_of_tsupport_subset φ.tsupport_subset] at h2
    exact h2
  have h3 := N4_5O.sup_le_cov (V := points hWin) hWin.isOpen subset_rfl φ (N31_4.mem_zeroSpace φ) hE
  refine lt_of_lt_of_le (div_pos (pow_pos ?_ 2) hE) h3
  obtain ⟨z, hz⟩ : ∃ z, φ z ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (DFunLike.ext _ _ fun z => by rw [h z]; rfl)
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) (φ.continuous.mul φ.continuous)
    φ.hasCompactSupport.mul_left (fun z => mul_self_nonneg _) (mul_ne_zero hz hz)

theorem exists_test {V : Window} (hV : (points V).Nonempty) : ∃ φ : Test V, φ ≠ 0 := by
  obtain ⟨z, hz⟩ := hV
  obtain ⟨f, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (E := ℂ) (n := ⊤) (V.isOpen.mem_nhds hz)
  refine ⟨⟨f, h3, h2, h1⟩, fun h => ?_⟩
  have h6 : f z = 0 := congrArg (fun φ : Test V => φ z) h
  rw [h5] at h6; exact one_ne_zero h6

theorem middle_nonempty {N : Nest} (hN : N.valid) : (points N.middle.inside).Nonempty := by
  obtain ⟨z, hz, he⟩ := hN.2.1.2.2.2.2.2.1
  have h2 : z ∈ onSphere N.middle.inside := he ▸ mem_connectedComponentIn hz
  obtain ⟨w, hw, -⟩ := h2
  exact ⟨w, hw⟩

theorem Clear.ready {w : Word} (hw : w.ordered) {c : ℝ} (hc : 0 < c) (h : Clear w c) : w.ready :=
  (N4_6.ready_of_away hw fun e p hp => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    cases e
    · exact fun h0 => absurd (h.1 i) (by rw [show w.xL i = 0 from h0]; linarith)
    · exact fun h0 => absurd (h.2 i) (by rw [show w.xR i = 0 from h0]; linarith)).1

theorem experiment_no_atom {k : ℝ} (hk : 0 < k) {o : Opening} {N : Nest} (hN : N.valid) (hw : o.word.ready)
    (y : Curve × Fld N.middle.inside) : ¬ o.model.experiment N k ≪ Measure.dirac y := by
  intro hac
  have hv := N37_3.idLaunch_valid hN hw
  have hP : IsProbabilityMeasure (paired k o.word) := N4_1.isProbabilityMeasure_paired hk hw.1
  have hsm := N4_1.experiment_aemeasurable hN hv hk
  have hso : StandardBorelSpace (Fld N.middle.inside) := LQGMetric.standardBorelSpace_distOn _
  have h1 : ∀ᵐ p ∂o.model.experiment N k, p = y := 
    hac.ae_le ((ae_dirac_iff (p := fun p => p = y) (measurableSet_singleton y)).2 rfl)
  have h2 := ae_of_ae_map hsm h1
  have hle : N.middle.inside ≤ hWin := N25_6Fin.middle_le hN
  obtain ⟨φ, hφ⟩ := exists_test (middle_nonempty hN)
  set ψ : Test hWin := asTest hWin φ with hψ
  have hψφ : ∀ z, ψ z = φ z := fun z => congrFun (N2_3.coe_asTest φ (φ.tsupport_subset.trans hle)) z
  have hψ0 : ψ ≠ 0 := fun h => hφ (DFunLike.ext _ _ fun z => by rw [← hψφ, h]; rfl)
  have h3 : ∀ᵐ p ∂paired k o.word, p.2 ψ = y.2 φ := by
    filter_upwards [h2] with p hp
    have h4 : restrictField N.middle.inside p.2 = y.2 := by
      have := congrArg Prod.snd hp
      exact (N37_3.localField_id hN k o.word p.2).symm.trans this
    rw [← h4, N2_3R.restrictField_apply hle]
  have hsnd : (paired k o.word).map Prod.snd = o.word.field k := N4_1.paired_snd' hk hw.1
  have hZ := N25_2.gff_gffLaw (N37_3.hWin_adm) (N7_1F.locInt_mean k o.word)
  have h5 := N26_1Fin.gff_char N37_3.hWin_adm hZ ψ
  have h7 : ∫ ω : HField, cis (ω ψ) ∂gffLaw hWin (o.word.mean k) = ∫ p, cis (p.2 ψ) ∂paired k o.word := by
    have h8 : gffLaw hWin (o.word.mean k) = (paired k o.word).map Prod.snd := hsnd.symm
    rw [h8]
    exact integral_map measurable_snd.aemeasurable
      (cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply ψ)).aestronglyMeasurable
  have h9 : ∫ p, cis (p.2 ψ) ∂paired k o.word = cis (y.2 φ) := by
    rw [integral_congr_ae (h3.mono fun p hp => by show cis (p.2 ψ) = cis (y.2 φ); rw [hp]), integral_const,
      probReal_univ, one_smul]
  have h6 := congrArg norm (h9.symm.trans (h7.symm.trans h5))
  unfold cis charGaussian at h6
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp] at h6
  have h10 := test_pos hψ0
  have h11 : (Complex.I * ((∫ z, o.word.mean k z * ψ z : ℝ) : ℂ) -
      ((greenCov (points hWin) ψ ψ : ℝ) : ℂ) / 2).re = -(greenCov (points hWin) ψ ψ) / 2 := by
    rw [show ((greenCov (points hWin) ψ ψ : ℝ) : ℂ) / 2 = ((greenCov (points hWin) ψ ψ / 2 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h11] at h6
  have h12 : Real.exp (-(greenCov (points hWin) ψ ψ) / 2) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  linarith

end IGBlueprint.Lib.N27_1Fin
