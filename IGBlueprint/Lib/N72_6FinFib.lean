import IGBlueprint.Lib.N72_6FinFibTrn
import IGBlueprint.Lib.N47_2FinLawEnv

/-!
# Node 72.6: `FibreStep`

`fieldLaw_of`: one fixed law of the pair, under which the field of the disc is a free field around a mean `T` of logarithmic growth off the projected banks, and
which has the heights of the words in the cells, is the product law of the cells. It holds for every `p` with `0 < p.K`; no other condition on `p` is used.
`fibreStep`: the part of 72.6. Model: `N66_1Fin.fibreStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Fib

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_3Fin (cy toH meas_toH)
open IGBlueprint.Lib.N66_1Fin (Heights zb in_out meas_in inner_law)
open IGBlueprint.Lib.N4_5J
open LQGMetric (IsZBGFFProcess)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell} {T : DiskField} {J : Measure DiskPair}

/-- The moved field in the chart of a cell. -/
def fld (p : ConeProfile) (d : RoundCell) (g : HField) : HField := pullAdd hWin (gch d) (corr p d) g

/-- The mean in the chart of a cell. -/
def mch (p : ConeProfile) (T : DiskField) (d : RoundCell) (z : ℂ) : ℝ := -hvalue T (ech d z) + corr p d z

theorem meas_fld (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) : Measurable (fld p d) := by
  have hG := gch_conf h hC hf
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := hWin) (V := hWin) (fun _ z => gch d z) (fun _ z => corr p d z)
    (fun _ => hG.hol) (fun _ => hG.inj) (fun _ => hG.maps) (fun _ _ => measurable_const) (fun _ => corr_cont h hC hf hg) fun _ _ => measurable_const
  exact h1.comp (measurable_id.prodMk (measurable_const (a := ())))

theorem mch_harm (h : shape p x Z) (hT : HarmonicDist T (D \ ctr Z)) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) :
    Harmonic H (mch p T d) := by
  have h1 : Harmonic H fun z => hvalue T (ech d z) := fun z hz =>
    N4_1.harmonicAt_comp ((harm_val h hT).1 _ ⟨ech_D h hC hf hz, ech_off h hC hf hz⟩) ((ech_diff h hC hf).analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
  exact fun z hz => (h1 z hz).neg.add (corr_harm h hC hf hg z hz)

theorem mch_bd (h : shape p x Z) (hl : logBound (hvalue T) D (ctr Z ∪ circle)) (hC : C ∈ Z.disks) (hf : Z.fits C d.f)
    (hg : Lift H (localCoord d.f) d.arg) : Bd (mch p T d) := by
  have h1 : Bd fun z => hvalue T (ech d z) := bd_log (ech_diff h hC hf) (ech_inj h hC hf) (fun z hz => ⟨ech_D h hC hf hz, by
    rintro (e | e)
    · exact ech_off h hC hf hz e
    · exact absurd (mem_sphere_zero_iff_norm.1 e) (mem_ball_zero_iff.1 (ech_D h hC hf hz)).ne⟩) hl
  exact ((h1.smul (-1)).add (corr_bd h hC hf hg)).congr fun z _ => by simp only [mch]; ring

/-- The open set of the half-plane as a window. -/
def opw (h : shape p x Z) : Window := ⟨opn Z, opn_open h⟩

/-- **The moved field in the chart of a cell is a free field around the mean in the chart.** -/
theorem fld_proc (h : shape p x Z) (hT : HarmonicDist T (D \ ctr Z)) {μ : Measure HField} (hz : IsZBGFFProcess (opw h) (offProc (opw h) (hvalue (toH T))) μ)
    (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) :
    IsZBGFFProcess hWin (fun φ g => fld p d g φ - ∫ z, mch p T d z * φ z) μ := by
  have hG := gch_conf h hC hf
  have hV := gch_comp h hC hf
  have hVU : gch d '' H ⊆ opn Z := by obtain ⟨q, -, hq⟩ := hV; rw [hq]; exact connectedComponentIn_subset _ _
  have hc : (pchart (gch d) (corr p d)).IsConformal := isConformal_pchart hG.hol hG.maps hG.inj
  have hd : ((pchart (gch d) (corr p d)).dom : Set ℂ) = gch d '' H := hc.coe_dom
  have hdU : (pchart (gch d) (corr p d)).dom ≤ opw h := fun z hz => hVU (hd ▸ hz)
  have hsp : IsOpen ((opw h : Set ℂ) \ (pchart (gch d) (corr p d)).dom) := by rw [hd]; exact isOpen_diff_comp (opn_open h) hV
  have hUH : opw h ≤ hWin := opn_sub
  convert zbgff_pull hc hdU hsp hz using 2 with φ
  funext g
  have h1 := pull_apply hc hG.inj (corr_cont h hC hf hg) hdU hUH (-1) (hvalue (toH T)) g φ
  have e0 : fld p d g = pullAdd hWin (gch d) (fun z => -(-1) * corr p d z) g := by
    unfold fld; congr 1; funext z; ring
  rw [e0, h1]
  have hv : ∀ z ∈ H, hvalue (toH T) (gch d z) = -hvalue T (ech d z) := fun z hz => by
    rw [toH_value h hT (hVU ⟨z, hz, rfl⟩), cy_gch h hC hf hz]
  have h3 : Harmonic H fun z => hvalue T (ech d z) := fun z hz =>
    N4_1.harmonicAt_comp ((harm_val h hT).1 _ ⟨ech_D h hC hf hz, ech_off h hC hf hz⟩) ((ech_diff h hC hf).analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
  have e1 : pmean (gch d) (corr p d) (-1) (hvalue (toH T)) φ = ∫ z, mch p T d z * φ z := by
    unfold pmean
    have e2 : ∫ w, hvalue (toH T) (gch d w) * φ w = ∫ w, -hvalue T (ech d w) * φ w := N7_1F.integral_congr_H hv φ
    have i1 : Integrable fun w => -hvalue T (ech d w) * φ w :=
      N27_1Fin.integrable_harm (g := fun w => -hvalue T (ech d w)) (harm_cont h3).neg φ φ.tsupport_subset
    rw [e2, neg_one_mul, sub_neg_eq_add, ← integral_add i1 (N27_1Fin.integrable_harm (corr_cont h hC hf hg) φ φ.tsupport_subset)]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [mch]; ring)
  rw [e1]; ring

theorem cellField_out (p : ConeProfile) (d : RoundCell) (x : DiskPair) : cellField p d x = signedIn (dual p.K) (outC p d x) := (in_out _ _).symm

/-- **The product law on a fibre of the banks.** Only `0 < p.K` and the shape of the banks are used. -/
theorem fieldLaw_of (hK : 0 < p.K) (d : Chamber → RoundCell) (hJ : IsProbabilityMeasure J) (h : shape p x Z) (hT : HarmonicDist T (D \ ctr Z))
    (hl : logBound (hvalue T) D (ctr Z ∪ circle)) (hc : ∀ φ : DiskTest, ∫ x, cis (x.2 φ) ∂J = charGaussian (T φ) (greenCov (D \ ctr Z) φ φ))
    (hd : ∀ C ∈ Z.disks, Z.fits C (d C).f ∧ Lift H (localCoord (d C).f) (d C).arg ∧ (d C).b.valid)
    (hh : ∀ᵐ x ∂J, ∀ C ∈ Z.disks, Heights (d C).b (outC p (d C) x)) : FieldLaw p Z d J := by
  have hY : Measurable fun x : DiskPair => toH x.2 := meas_toH.comp measurable_snd
  set μ : Measure HField := J.map fun x => toH x.2 with hμ
  have hμp : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hU : ((opw h : Window) : Set ℂ) ⊆ H := opn_sub
  have hz : IsZBGFFProcess (opw h) (offProc (opw h) (hvalue (toH T))) μ := zb hU (toH_harm h hT) (toH_char h hc)
  have hmc : ∀ C ∈ Z.disks, Measurable (fld p (d C)) := fun C hC => meas_fld h hC (hd C hC).1 (hd C hC).2.1
  have hms : Measurable (signedIn (dual p.K)) := meas_in _
  have hof : ∀ C ∈ Z.disks, outC p (d C) = fun x => fld p (d C) (toH x.2) := fun C hC => funext (outC_eq h hC (hd C hC).1 (hd C hC).2.1)
  have heq : ∀ C ∈ Z.disks, cellField p (d C) = signedIn (dual p.K) ∘ fun x => fld p (d C) (toH x.2) := fun C hC => by
    rw [← hof C hC]; exact funext (cellField_out p (d C))
  refine ⟨fun C hC => ?_, ?_⟩
  · -- one cell
    obtain ⟨hf, hg, hb⟩ := hd C hC
    have hm : Measurable fun x : DiskPair => fld p (d C) (toH x.2) := (hmc C hC).comp hY
    have h1 := InteractingSLE.Restart.isZBGFFProcess_comp hY (fld_proc (p := p) h hT hz hC hf hg)
    have h2 := law_of_heights hb hm (mch_harm h hT hC hf hg) (mch_bd h hl hC hf hg) h1 (hh.mono fun x hx => by
      have := hx C hC; rwa [hof C hC] at this)
    rw [heq C hC]
    refine ⟨(hms.comp hm).aemeasurable, ?_⟩
    rw [← Measure.map_map hms hm, h2]
    exact inner_law hK hb
  · -- independence
    have hind : iIndepFun (fun C : Z.disks => signedIn (dual p.K) ∘ fld p (d C.1)) μ := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hs
      let e : Fin S.card ≃ S := S.equivFin.symm
      let E : Fin S.card → Chamber := fun i => (e i).1.1
      have hE : ∀ i, E i ∈ Z.disks := fun i => (e i).1.2
      have hEi : Function.Injective E := fun i j hij => e.injective (Subtype.ext (Subtype.ext hij))
      have hcf := fun i => gch_conf h (hE i) (hd _ (hE i)).1
      have hpc : ∀ i, (pchart (gch (d (E i))) (corr p (d (E i)))).IsConformal := fun i => isConformal_pchart (hcf i).hol (hcf i).maps (hcf i).inj
      have hdm : ∀ i, ((pchart (gch (d (E i))) (corr p (d (E i)))).dom : Set ℂ) = gch (d (E i)) '' H := fun i => (hpc i).coe_dom
      have h1 := indep_pull (U := opw h) (fun i => gch (d (E i))) (fun i => corr p (d (E i))) hpc (fun i => (hcf i).inj)
        (fun i => corr_cont h (hE i) (hd _ (hE i)).1 (hd _ (hE i)).2.1) (fun i z hz => by
          have hz' : z ∈ gch (d (E i)) '' H := hdm i ▸ hz
          obtain ⟨q, -, hq⟩ := gch_comp h (hE i) (hd _ (hE i)).1
          rw [hq] at hz'; exact connectedComponentIn_subset _ _ hz') hU
        (fun i => by rw [hdm]; exact isOpen_diff_comp (opn_open h) (gch_comp h (hE i) (hd _ (hE i)).1))
        (fun i j hij => by
          show Disjoint ((pchart _ _).dom : Set ℂ) ((pchart _ _).dom : Set ℂ)
          rw [hdm, hdm]; exact gch_disj h (hE i) (hd _ (hE i)).1 (hE j) (hd _ (hE j)).1 fun h => hij (hEi h)) (-1) hz
      have h2 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (h1.comp (fun _ => signedIn (dual p.K)) fun _ => hms)) Finset.univ
        (sets := fun i => sets (e i).1) fun i _ => hs _ (e i).2
      have h0 : ∀ i g, pullAdd hWin (gch (d (E i))) (fun z => -(-1) * corr p (d (E i)) z) g = fld p (d (E i)) g := fun i g => by
        unfold fld; congr 1; funext z; ring
      have h3 : (⋂ i ∈ (Finset.univ : Finset (Fin S.card)),
          (signedIn (dual p.K) ∘ fun g => pullAdd hWin (gch (d (E i))) (fun z => -(-1) * corr p (d (E i)) z) g) ⁻¹' sets (e i).1) =
          ⋂ C ∈ S, (signedIn (dual p.K) ∘ fld p (d C.1)) ⁻¹' sets C := by
        ext g
        simp only [mem_iInter, Finset.mem_univ, true_imp_iff, mem_preimage, Function.comp_apply, h0]
        constructor
        · intro h C hC
          have := h (e.symm ⟨C, hC⟩)
          simp only [E, Equiv.apply_symm_apply] at this
          exact this
        · exact fun h i => h _ (e i).2
      rw [h3] at h2
      rw [h2, ← Finset.prod_coe_sort S]
      refine Fintype.prod_equiv e _ _ fun i => ?_
      congr 1
      ext g
      simp only [mem_preimage, Function.comp_apply, h0]; rfl
    have h4 := N47_2FinLaw.indep_map hY.aemeasurable (fun C : Z.disks => hms.comp (hmc C.1 C.2)) hind
    have e4 : (fun C : Z.disks => cellField p (d C.1)) = fun C : Z.disks => (signedIn (dual p.K) ∘ fld p (d C.1)) ∘ fun x : DiskPair => toH x.2 :=
      funext fun C => heq C.1 C.2
    rw [e4]; exact h4

end IGBlueprint.Lib.N72_6Fin.Fib

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib

/-- **The product law on a fibre of the banks.** -/
theorem fibreStep : FibreStep := by
  intro p hp x₀ Z T d J hJ h hT hl hc hd hh
  exact Fib.fieldLaw_of (by linarith [hp.1.1]) d hJ h hT hl hc (fun C hC => ⟨(hd C hC).fits, (hd C hC).ground.2.1, (hd C hC).valid⟩) hh

end IGBlueprint.Lib.N72_6Fin
