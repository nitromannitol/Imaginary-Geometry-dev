import IGBlueprint.Lib.N78_MzpCnd

/-!
# Node 78.1, `cx_cond`: the law of the lines of one field as a kernel in the pair

`exp_eq`: `N78_Mzi.expBoth` is `expL` with the two Borel sets `Lnd`. **`field_ker`**: the law of the four curves on the fields with `condF` is, for almost every pair, a kernel;
the two inequalities of `N78_MziLaw` and `N78_MzpLgw` meet. `field_aem`: so its integrals are a.e. measurable in the pair.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Myv (Lnd lnd_meas lands_joint)
open IGBlueprint.Lib.N78_Mzi (FSet expBoth both_kernel rect_meanB)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {P : Measure DirectedPair} {j n : Bool} {sm sh : ℂ}

theorem sideRay_prob (hp : p.good) (σ c : Bool) {u : ℂ} (hu : u.im = 1) : IsProbabilityMeasure (sideRayLaw p σ c u) := by
  have huH : u ∈ H := by show 0 < u.im; rw [hu]; exact one_pos
  have hv := N43_2Fin.version (θ := rayAngle p σ c) (show flowing p.q from ⟨hp.1.1, hp.1.2⟩) (N63_3Fin.two_valid (bankL p σ) (bankR p σ)) huH
  rw [N78_Mof.sideLaw_eq ⟨hp.1.1, hp.1.2⟩ σ c huH]
  have : IsProbabilityMeasure (N78_Mof.bnk p σ).law := N43_2Fin.isProb_law ⟨hp.1.1, hp.1.2⟩ (N63_3Fin.two_valid (bankL p σ) (bankR p σ))
  exact (Measure.isProbabilityMeasure_map_iff hv.1.aemeasurable).2 inferInstance

theorem exp_eq (hp : p.good) (j n : Bool) (sm sh : ℂ) (B : Set Four) (x : DirectedPair) :
    expBoth p j n sm sh B x = expL p j n sm sh (Lnd (!n)) (Lnd (!n)) B x := by
  unfold expBoth expL
  dsimp only
  split_ifs with hx
  · have h1 := lands_joint hp (flag j n) (!j) (!n) (N78_Mof.Sid.seed_height (e := n) (x := sj j x) (j := sm) hx.1)
    have h2 := lands_joint hp (flag j (!n)) j (!n) (N78_Mof.Sid.seed_height (e := !n) (x := sj j x) (j := sh) hx.2)
    have := sideRay_prob hp (flag j n) (!j) (N78_Mof.Sid.seed_height (e := n) (x := sj j x) (j := sm) hx.1)
    have := sideRay_prob hp (flag j (!n)) j (N78_Mof.Sid.seed_height (e := !n) (x := sj j x) (j := sh) hx.2)
    have i1 := (Measure.quasiMeasurePreserving_fst (ν := sideRayLaw p (flag j (!n)) j (N78_Mof.Sid.chartSeed (!n) (sj j x) sh))).ae h1
    have i2 := (Measure.quasiMeasurePreserving_snd (μ := sideRayLaw p (flag j n) (!j) (N78_Mof.Sid.chartSeed n (sj j x) sm))).ae h2
    refine measure_congr ?_
    filter_upwards [i1, i2] with γ h3 h4
    exact propext (and_congr h3 (and_congr_left fun _ => h4))
  · rfl

/-- **The law of the lines on the fields with `condF`, as a kernel.** -/
theorem field_ker (hp : p.good) (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) :
    ∃ Θ : Kernel DirectedPair Four, IsFiniteKernel Θ ∧ ∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh},
      Θ x = (((movingWord p j).field p.q).restrict (FSet condF p j n sm sh (pr x j))).map (two p j n sm sh (pr x j)) := by
  have := hP.1
  set S : Set DirectedPair := {x | Same (pr x j) sm sh} with hS
  obtain ⟨Λ, i1, h1⟩ := expL_kernel hp hP j n sm sh (lnd_meas (!n)) (lnd_meas (!n))
  have h2 : ∀ᵐ x ∂P.restrict S, ∀ B, MeasurableSet B → expBoth p j n sm sh B x = Λ x B := h1.mono fun x hx B hB => (exp_eq hp j n sm sh B x).trans (hx B hB)
  obtain ⟨Θ, i2, a1, a2⟩ := rect_meanB reads_condF hp hP j n sm sh h2
  obtain ⟨Θ', i3, b1, b2⟩ := rect_meanL back_condF hp hP j n (lnd_meas (!n)) (lnd_meas (!n)) sm sh h1
  have hm : ∫⁻ x, Θ' x univ ∂P.restrict S ≤ ∫⁻ x, Θ x univ ∂P.restrict S := by
    have c1 := a2 univ univ MeasurableSet.univ MeasurableSet.univ
    have c2 := b2 univ univ MeasurableSet.univ MeasurableSet.univ
    simp only [preimage_univ, Measure.restrict_univ] at c1 c2
    rw [← c1, ← c2]
  have hfin : ∫⁻ x, Θ x univ ∂P.restrict S ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => Kernel.measure_le_bound Θ x univ)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (Kernel.bound_ne_top Θ) (measure_ne_top _ _)
  have hle : (fun x => Θ x univ) ≤ᵐ[P.restrict S] fun x => Θ' x univ := by
    filter_upwards [a1, b1] with x c1 c2
    exact (c1.trans c2) univ
  have he := ae_eq_of_ae_le_of_lintegral_le hle hfin (Θ'.measurable_coe MeasurableSet.univ).aemeasurable hm
  refine ⟨Θ, i2, ?_⟩
  filter_upwards [a1, b1, he] with x c1 c2 c3
  have c4 : Θ x = Θ' x := Measure.eq_of_le_of_measure_univ_eq (c1.trans c2) c3
  exact le_antisymm c1 (by rw [c4]; exact c2)

/-- **The integrals over the fields are a.e. measurable in the pair.** -/
theorem field_aem (hp : p.good) (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) {Φ : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞} (hΦ : Measurable Φ) :
    AEMeasurable (fun x => ∫⁻ h in FSet condF p j n sm sh (pr x j), Φ (rec j sm x, two p j n sm sh (pr x j) h) ∂(movingWord p j).field p.q)
      (P.restrict {x | Same (pr x j) sm sh}) := by
  have := hP.1
  obtain ⟨Θ, i, h1⟩ := field_ker hp hP j n sm sh
  have hR : AEMeasurable (rec j sm) (P.restrict {x | Same (pr x j) sm sh}) := (rec_aem hP j sm).mono_measure Measure.restrict_le_self
  refine ⟨fun x => ∫⁻ t, Φ (hR.mk _ x, t) ∂Θ x, ?_, ?_⟩
  · exact Measurable.lintegral_kernel_prod_right' (κ := Θ) (f := fun z : DirectedPair × Four => Φ (hR.mk _ z.1, z.2))
      (hΦ.comp ((hR.measurable_mk.comp measurable_fst).prodMk measurable_snd))
  · filter_upwards [h1, hR.ae_eq_mk, ae_restrict_mem₀ (null_same hP j sm sh), ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x a1 a2 hx hg
    obtain ⟨b1, b2, b3⟩ := (same_iff (show orderedLifts (heldLift (pr x j)) _ _ from hg)).1 hx
    have hT := (field_law hp j n b1 b2 b3).1
    rw [a1, ← a2]
    exact (lintegral_map' (f := fun t => Φ (rec j sm x, t)) (hΦ.comp measurable_prodMk_left).aemeasurable (hT.mono_measure Measure.restrict_le_self)).symm

end IGBlueprint.Lib.N78_Mzp
