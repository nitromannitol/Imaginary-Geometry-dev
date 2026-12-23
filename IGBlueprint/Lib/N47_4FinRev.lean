import IGBlueprint.Lib.N47_4FinGau
import IGBlueprint.Lib.N47_4FinLawDefs
import IGBlueprint.Lib.N37_4FinFld

/-!
# Node 47.4: the fields in the cells from the Gaussian characters

`fields_of_gau`: if the outward field has Gaussian characters in the cells, then the fields in the cells are independent and have the laws of
their words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (gc)
open IGBlueprint.Lib.N21_2Fin (IsPush)

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {t : Sph} {ν : Measure HField}

/-- The characters determine the law of a free field. -/
theorem law_of_char' [IsProbabilityMeasure ν] {h : HField → HField} (hh : Measurable h) {b : Steps} (hb : b.valid)
    (hc : ∀ φ : HTest, ∫ g, cis (h g φ) ∂ν = charGaussian (∫ z, b.mean z * φ z) (gc H φ φ)) : ν.map h = b.law := by
  have hbh : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have hbc : ContinuousOn b.mean (points hWin) := fun z hz => (hbh z hz).1.continuousAt.continuousWithinAt
  have hm1 : LocallyIntegrableOn b.mean (points hWin) := hbc.locallyIntegrableOn hWin.isOpen.measurableSet
  set M : HField := regular hWin b.mean with eM
  have hMd : HarmonicDist (restrictField hWin M) (points hWin) :=
    N37_4Fin.harm_part (U := hWin) ⟨b.mean, hbh, fun φ _ => N25_2.regular_apply hm1 φ⟩ le_rfl le_rfl
  have h1 := N37_4Fin.law_part (A := hWin) (C := hWin) N7_1F.hWin_adm le_rfl hh (M := M) (fun φ => by
    rw [hc φ, eM, N25_2.regular_apply hm1]; rfl) le_rfl (by rw [Set.sdiff_self]; exact isOpen_empty) hMd
  have h2 : ∀ T : HField, restrictField hWin T = T := fun T => by
    refine DFunLike.ext _ _ fun φ => ?_
    rw [N37_4Fin.part_apply le_rfl]
    congr 1
    exact DFunLike.coe_injective (InteractingSLE.GFF.coe_testIncl le_rfl φ)
  simp only [h2] at h1
  rw [h1]
  refine N15_6.gffLaw_congr fun z hz => ?_
  exact N26_2.hvalue_eq hWin.isOpen subset_rfl hbh (fun φ _ => N25_2.regular_apply hm1 φ) hz

/-- The field in a chart of a cell is a measurable function. -/
theorem meas_cOut (h : Rnd K u Z X t) {C : Chamber} (hC : C ∈ Z.disks) {R : RoundCell} (hR : R.valid K w u Z C) : Measurable (cOut R K u) := by
  have hU := h.uni hC hR.1
  have hac : ContinuousOn R.arg H := hR.2.2.1.2.1.1
  exact (N4_1.measurable_pullAdd (V := hWin) hU.hol hU.inj hU.map
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hU.hol hU.inj hz)
    (continuousOn_const.mul hac)).comp (N56_9Fin.meas_out _)

/-- **The law of the field in one cell.** -/
theorem field_of_gau [IsProbabilityMeasure ν] (h : Rnd K u Z X t) (hK : 0 < K) {mf : ℂ → ℝ} (hm : MeanOf K w u Z mf) (hG : GauC K u Z mf ν)
    {C : Chamber} (hC : C ∈ Z.disks) {R : RoundCell} (hR : R.valid K w u Z C) : HasLawOn ν (R.field K u) ((R.b.innerWord K).field K) := by
  have hU := h.uni hC hR.1
  have eC : Ce u C = localCoord (R.chart u) '' H := cell_img h hC hR.1
  have hac : ContinuousOn R.arg H := hR.2.2.1.2.1.1
  have hbv := hR.2.2.2.1
  have hbc : ContinuousOn R.b.mean (points hWin) := fun z hz => ((N25_6Fin.mean_spec hbv).1 z hz).1.continuousAt.continuousWithinAt
  have hmc := meas_cOut h hC hR
  have hl : ν.map (cOut R K u) = R.b.law := by
    refine law_of_char' hmc hbv fun ψ => ?_
    obtain ⟨φ, hp, -⟩ := hU.push ψ
    have hφC : tsupport (φ : ℂ → ℝ) ⊆ Ce u C := eC ▸ hU.supp hp
    have hap := hU.apply hp (β := fun z => -(chi (dual K)) * R.arg z) (continuousOn_const.mul hac)
    have e2 : ∫ z, -(chi (dual K)) * R.arg z * ψ z = -∫ z, chi (dual K) * R.arg z * ψ z := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun z => by simp only [neg_mul])
    have hval : ∀ g, cOut R K u g ψ = centeredOut (dual K) g φ + -∫ z, chi (dual K) * R.arg z * ψ z := fun g => by
      rw [← e2]; exact hap (centeredOut (dual K) g)
    have hcov : gc (Ot u Z) φ φ = gc (Ce u C) φ φ := by
      have h1 : Ce u C ∪ (Ot u Z \ Ce u C) = Ot u Z := union_sdiff_cancel (Ce_sub hC)
      have h2 := N42_1Fin.cov_part (cell_op h hC) (Ce_split h hC) disjoint_sdiff_right (by rw [h1]; exact Ot_H h) φ φ hφC
      rwa [h1] at h2
    have hi1 : Integrable fun z => R.b.mean z * ψ z := N21_2Fin.integrable_mul_test (V := hWin) hbc ψ
    have hi2 : Integrable fun z => chi (dual K) * R.arg z * ψ z := N21_2Fin.integrable_mul_test (V := hWin) (continuousOn_const.mul hac) ψ
    have hmi : ∫ y, mf y * φ y = (∫ z, R.b.mean z * ψ z) + ∫ z, chi (dual K) * R.arg z * ψ z := by
      rw [hU.integral hp (m := mf) (m' := cellMean K R) fun z hz => hm C hC R hR z hz, ← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show (R.b.mean z + chi (dual K) * R.arg z) * ψ z = _
      ring
    simp only [hval, cis_add]
    rw [integral_mul_const, hG φ (hφC.trans (Ce_sub hC)), hmi, hcov, eC,
      show gc (localCoord (R.chart u) '' H) φ φ = gc H ψ ψ from hU.green hp]
    unfold cis charGaussian
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have e : R.field K u = signedIn (dual K) ∘ cOut R K u := rfl
  refine ⟨(e ▸ (N48_1Fin.meas_in _).comp hmc : Measurable (R.field K u)).aemeasurable, ?_⟩
  rw [e, ← Measure.map_map (N48_1Fin.meas_in _) hmc, hl, N66_1Fin.inner_law hK hbv]

/-- A window of a cell. -/
def cW (h : Rnd K u Z X t) (C : Z.disks) : Window := ⟨Ce u C.val, cell_op h C.2⟩

theorem cW_le (h : Rnd K u Z X t) (C : Z.disks) : cW h C ≤ hWin := (Ce_sub C.2).trans (Ot_H h)

/-- The field in the cell, read from the restriction. -/
def rdC (h : Rnd K u Z X t) (C : Z.disks) (R : RoundCell) (T : Fld (cW h C)) : HField :=
  signedIn (dual K) (pullAdd hWin (localCoord (R.chart u)) (fun z => -(chi (dual K)) * R.arg z) T)

theorem map_cW (h : Rnd K u Z X t) (C : Z.disks) {R : RoundCell} (hR : R.valid K w u Z C.val) :
    MapsTo (localCoord (R.chart u)) (points hWin) (points (cW h C)) := fun z hz => by
  show _ ∈ Ce u C.val
  rw [show Ce u C.val = _ from cell_img h C.2 hR.1]; exact ⟨z, hz, rfl⟩

theorem rdC_eq (h : Rnd K u Z X t) (C : Z.disks) {R : RoundCell} (hR : R.valid K w u Z C.val) (g : HField) :
    R.field K u g = rdC h C R (restrictField (cW h C) (centeredOut (dual K) g)) := by
  have hU := h.uni C.2 hR.1
  have hac : ContinuousOn (fun z => -(chi (dual K)) * R.arg z) (points hWin) := continuousOn_const.mul hR.2.2.1.2.1.1
  unfold rdC
  rw [N25_6Fin.pullAdd_restr hU.hol hU.inj (map_cW h C hR) (cW_le h C) hac]; rfl

theorem rdC_meas (h : Rnd K u Z X t) (C : Z.disks) {R : RoundCell} (hR : R.valid K w u Z C.val) : Measurable (rdC h C R) := by
  have hU := h.uni C.2 hR.1
  have hac : ContinuousOn (fun z => -(chi (dual K)) * R.arg z) (points hWin) := continuousOn_const.mul hR.2.2.1.2.1.1
  refine (N48_1Fin.meas_in _).comp (N25_2.measurable_fld_iff.2 fun φ => ?_)
  obtain ⟨ψ, hp, -⟩ := N21_2Fin.exists_push (V := hWin) (U := cW h C) hU.hol hU.inj (map_cW h C hR) φ
  have e : (fun T : Fld (cW h C) => pullAdd hWin (localCoord (R.chart u)) (fun z => -(chi (dual K)) * R.arg z) T φ) = fun T => T ψ + ∫ z, -(chi (dual K)) * R.arg z * φ z :=
    funext fun T => hp.apply (V := hWin) (U := cW h C) hU.hol hU.inj (map_cW h C hR) hac T
  rw [e]
  exact (N25_2.measurable_eval ψ).add_const _

/-- The restrictions to finitely many cells are independent. -/
theorem indep_restr [IsProbabilityMeasure ν] (h : Rnd K u Z X t) {mf : ℂ → ℝ} (hmc : ContinuousOn mf (Ot u Z)) (hG : GauC K u Z mf ν)
    {n : ℕ} (σ : Fin n → Z.disks) (hσ : Function.Injective σ) :
    iIndepFun (fun i g => restrictField (cW h (σ i)) (centeredOut (dual K) g)) ν := by
  let W : Window := ⟨Ot u Z, Ot_open h⟩
  have hW : W ≤ hWin := Ot_H h
  have hWa : LQGMetric.ZBAdmissible W := InteractingSLE.GFF.zbAdmissible_mono hW N7_1F.hWin_adm
  have hm1 : LocallyIntegrableOn mf (points W) := hmc.locallyIntegrableOn W.isOpen.measurableSet
  have hf : Measurable fun g : HField => restrictField W (centeredOut (dual K) g) := (N2_3R.measurable_restrictField hW).comp (N56_9Fin.meas_out _)
  have hgau : N37_4Fin.Gau W ν (fun g : HField => restrictField W (centeredOut (dual K) g)) (regular W mf) := fun φ => by
    have e : ((InteractingSLE.GFF.testIncl W hWin φ : HTest) : ℂ → ℝ) = φ := InteractingSLE.GFF.coe_testIncl hW φ
    have h1 := hG (InteractingSLE.GFF.testIncl W hWin φ) (by rw [e]; exact φ.tsupport_subset)
    unfold gc at h1
    rw [e] at h1
    rw [N25_2.regular_apply hm1]
    refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans h1
    show cis (restrictField W (centeredOut (dual K) g) φ) = _
    rw [N37_4Fin.part_apply hW]
  have hCW : ∀ i, cW h (σ i) ≤ W := fun i => Ce_sub (σ i).2
  have h2 := N37_4Fin.indep_parts hWa le_rfl hf hgau (fun i => cW h (σ i)) hCW (fun i => Ce_split h (σ i).2) fun i j hij =>
    Ce_disj h (σ i).2 (σ j).2 fun e => hij (hσ (Subtype.ext e))
  exact h2.congr fun i => ae_of_all _ fun g => N28_2Fin.restrict_restrict (hCW i) hW _

/-- **The fields in the cells are independent.** -/
theorem indep_of_gau [IsProbabilityMeasure ν] (h : Rnd K u Z X t) {mf : ℂ → ℝ} (hmc : ContinuousOn mf (Ot u Z)) (hG : GauC K u Z mf ν)
    {c : Chamber → RoundCell} (hc : ∀ C ∈ Z.disks, (c C).valid K w u Z C) : iIndepFun (fun C : Z.disks => (c C.val).field K u) ν := by
  classical
  rw [iIndepFun_iff_finset]
  intro S
  obtain ⟨n, ⟨σ⟩⟩ : ∃ n, Nonempty (Fin n ≃ S) := ⟨_, ⟨S.equivFin.symm⟩⟩
  have h2 := indep_restr h hmc hG (fun i => (σ i).1) (Subtype.val_injective.comp σ.injective)
  have h3 := h2.comp (fun i T => rdC h (σ i).1 (c (σ i).1.val) T) fun i => rdC_meas h _ (hc _ (σ i).1.2)
  have h3' : iIndepFun (fun i => (c (σ i).1.val).field K u) ν := h3.congr fun i => ae_of_all _ fun g => (rdC_eq h _ (hc _ (σ i).1.2) g).symm
  have h4 := h3'.precomp σ.symm.injective
  refine h4.congr fun C => ae_of_all _ fun g => ?_
  simp only [Equiv.apply_symm_apply]; rfl

/-- **The fields in the cells.** -/
theorem fields_of_gau [IsProbabilityMeasure ν] (h : Rnd K u Z X t) (hK : 0 < K) {mf : ℂ → ℝ} (hm : MeanOf K w u Z mf) (hG : GauC K u Z mf ν)
    (hg : ∀ C ∈ Z.disks, ∃ R : RoundCell, R.valid K w u Z C) : FieldsAt K w u Z ν := by
  refine ⟨hg, fun C hC R hR => field_of_gau h hK hm hG hC hR, fun c hc => indep_of_gau h (fun ζ hζ => ?_) hG hc⟩
  obtain ⟨C, hC, h1⟩ := mem_Ot.1 hζ
  obtain ⟨R, h2⟩ := hg C hC
  exact (hm.harm h hC h2 ζ h1).1.continuousAt.continuousWithinAt

end IGBlueprint.Lib.N47_4Fin
