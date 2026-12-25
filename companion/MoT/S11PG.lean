import MoT.S11PD
import MoT.S11M2
import MoT.S03A12

/-!
# 11.P2, part C: the conditional law of the field given the second access (text `13-roots.tex` 232 to 266)

`camp_null`: the rooted formula 3.A12, read for null sets: an event which for almost every `u > 0` is null for the field rooted at `u` is, for almost every
field of law `lawS`, null for its length. With 11.Y: for almost every value `u` of `y` the conditional law of `H` off the bump, given `y = u`, is absolutely
continuous with respect to the law of the field rooted at `u`, off the bump.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11P

open MoT.Anc MoT.Sk11

variable {γ w : ℝ} {σ : Test hWin}

theorem cont_potT (σ : Test hWin) : Continuous (S03F1.potT S03F1.kerH σ) := (potT_smooth σ).continuous

theorem loc_pinT (γ w : ℝ) (σ : Test hWin) (u : ℝ) :
    LocallyIntegrableOn (fun z => γ / 2 * S03F1.pinT S03F1.kerH σ z (u : ℂ)) (points hWin) := by
  refine ((meanR_loc γ w σ u).sub (meanS_loc γ w)).congr (ae_of_all _ fun z => ?_)
  show meanR γ w σ u z - meanS γ w z = _
  unfold meanR; ring

theorem meas_rooted (γ : ℝ) (σ : Test hWin) : Measurable fun q : ℝ × HField => rooted γ σ q.1 q.2 := by
  have hp := (cont_potT σ).measurable
  refine S03S2.meas_add measurable_snd ((S03S2.meas_reg (u := fun (x : ℝ) z => γ / 2 * S03F1.pinT S03F1.kerH σ z (x : ℂ)) ?_
    fun x => loc_pinT γ 0 σ x).comp measurable_fst)
  have h1 : Measurable fun p : ℝ × ℂ => (p.1 : ℂ) := Complex.measurable_ofReal.comp measurable_fst
  have h2 : Measurable fun p : ℝ × ℂ => star (p.1 : ℂ) := continuous_star.measurable.comp h1
  have h0 : Measurable fun p : ℝ × ℂ => p.2 := measurable_snd
  have h3 : Measurable fun p : ℝ × ℂ => S03F1.potT S03F1.kerH σ p.2 := hp.comp h0
  have h4 : Measurable fun p : ℝ × ℂ => S03F1.potT S03F1.kerH σ (p.1 : ℂ) := hp.comp h1
  exact measurable_const.mul (((((h0.sub h1).norm.log.neg.sub (h0.sub h2).norm.log).sub h3).sub h4).add_const _)

/-- The rooted field off the bump. -/
def seen (γ : ℝ) (σ : Test hWin) (q : ℝ × HField) : Fld offBump := restrictField offBump (rooted γ σ q.1 q.2)

theorem meas_off : Measurable (restrictField offBump : HField → _) := Lib.N2_3R.measurable_restrictField S11M2.offBump_le

theorem meas_seen (γ : ℝ) (σ : Test hWin) : Measurable (seen γ σ) := meas_off.comp (meas_rooted γ σ)

/-- **Campbell for null sets.** -/
theorem camp_null (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (h1 : ∫ z, σ z = 1) {A : Set (Fld offBump × ℝ)} (hA : MeasurableSet A)
    (h : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ k ∂lawS γ w σ, (seen γ σ (u, k), u) ∉ A) :
    ∀ᵐ k ∂lawS γ w σ, ∀ᵐ u ∂(qLenOn γ offTwo k).restrict (Ioi 0), (restrictField offBump k, u) ∉ A := by
  set μ := gaussField hWin (S03F1.pinT S03F1.kerH σ) with hμ
  set m : HField → HField := fun G => G + regular hWin (meanS γ w) with hm
  have hmm : Measurable m := meas_addF _
  have hlaw : lawS γ w σ = μ.map m := rfl
  have hP : IsProbabilityMeasure (lawS γ w σ) := S11M2.prob_lawS h1
  have hg := S11M2.gauss_pin h1
  have hf : S03F1.IsFree hWin S03F1.kerH μ id := S11S4.free_smooth hg
  set g : ℂ → ℂ → ℝ := fun z z' => -S03F1.potT S03F1.kerH σ z - S03F1.potT S03F1.kerH σ z' + S03F1.pair S03F1.kerH σ σ with hgd
  have hge : edgeKer g = S03F1.pinT S03F1.kerH σ := by
    funext z z'; simp only [edgeKer, hgd, S03F1.pinT]; ring
  have hc := cont_potT σ
  have hg2 : Cont2 g (points hWin ∪ onLine offTwo) :=
    Continuous.continuousOn (((hc.comp continuous_fst).neg.sub (hc.comp continuous_snd)).add continuous_const)
  have hfl : FlatEdge hWin offTwo := S11S4.flat_of_open S11S4.open_offTwo
  have hloc : LocGFFEdge hWin offTwo μ := by
    have := S03S2.edge_free hf offTwo
    rwa [Measure.map_id] at this
  -- the event
  set E : Set (HField × ℝ) := {q | 0 < q.2 ∧ (restrictField offBump q.1, q.2) ∈ A} with hE
  have hEm : MeasurableSet E := (measurableSet_lt measurable_const measurable_snd).inter
    (((meas_off.comp measurable_fst).prodMk measurable_snd) hA)
  set F : HField × ℝ → ℝ≥0∞ := E.indicator 1 with hF
  have hFm : Measurable F := measurable_one.indicator hEm
  have key := (S03A12.campbell hγ).2 hWin offTwo g (meanS γ w) μ hfl hg2 (fun z _ z' _ => by simp only [hgd]; ring)
    (S11S4.cont_mean (γ := γ) (w := w)) (by rw [hge]; exact S03F1.isGauss_id.1 hg) hloc F hFm
  have hzero : ∫⁻ k, ∫⁻ x, F (k + regular hWin (meanS γ w), x) ∂edgeLen γ offTwo (k + regular hWin (meanS γ w)) ∂μ = 0 := by
    rw [key]
    refine (lintegral_eq_zero_of_ae_eq_zero ?_)
    refine ae_restrict_of_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 h] with x hx
    show _ * _ = (0 : ℝ≥0∞)
    refine mul_eq_zero_of_right _ (lintegral_eq_zero_of_ae_eq_zero ?_)
    by_cases h0 : 0 < x
    · have h2 := ae_of_ae_map hmm.aemeasurable (hx h0)
      filter_upwards [h2] with k hk
      refine indicator_of_notMem (fun hE' => hk ?_) _
      have e : rooted γ σ x (m k) = k + regular hWin fun z => meanS γ w z + γ / 2 * edgeKer g z x := by
        rw [hge]; exact rooted_eq (meanS_loc γ w) k
      show (restrictField offBump (rooted γ σ x (m k)), x) ∈ A
      rw [e]; exact hE'.2
    · exact Eventually.of_forall fun k => indicator_of_notMem (fun hE' => h0 hE'.1) _
  -- the length as an s-finite kernel
  have hfin : ∀ᵐ k ∂lawS γ w σ, ∀ x x' : ℝ, edgeLen γ offTwo k (Icc x x') < ⊤ := by
    have h2 := S11S4.fin_H hγ hw (S11S4.free_of_lawS (γ := γ) (w := w) (H := id) h1 hP ⟨aemeasurable_id, Measure.map_id⟩)
    simp only [neg_add_cancel_right] at h2
    exact h2
  have hLm : Measurable (edgeLen γ offTwo : HField → Measure ℝ) := ((S03A2M.choice_borel γ).2 hWin offTwo hfl).1
  have hB : ∀ n : ℕ, MeasurableSet (Icc (-(n : ℝ)) n) := fun n => measurableSet_Icc
  obtain ⟨κ, hκ, hκe⟩ := S03A12.exists_kernel (μ := lawS γ w σ) (M := edgeLen γ offTwo) hLm (T := univ)
    (D := disjointed fun n : ℕ => Icc (-(n : ℝ)) n) (fun n => MeasurableSet.disjointed hB n) (disjoint_disjointed _)
    (by
      rw [iUnion_disjointed]
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩)
    (Eventually.of_forall fun k => by simp) fun n => hfin.mono fun k hk => (measure_mono (disjointed_subset _ n)).trans_lt (hk _ _)
  have hGm : Measurable fun k => ∫⁻ x, F (k, x) ∂κ k := Measurable.lintegral_kernel_prod_right' hFm
  have hz2 : ∫⁻ k, ∫⁻ x, F (k, x) ∂κ k ∂lawS γ w σ = 0 := by
    rw [hlaw, lintegral_map hGm hmm, ← hzero]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_of_ae_map hmm.aemeasurable (hlaw ▸ hκe)] with k hk
    rw [hk]
  filter_upwards [(lintegral_eq_zero_iff hGm).1 hz2, hκe] with k hk hk'
  have hsec : MeasurableSet {x | (k, x) ∈ E} := measurable_prodMk_left hEm
  have e : ∫⁻ x, F (k, x) ∂κ k = κ k {x | (k, x) ∈ E} := by
    rw [← lintegral_indicator_one hsec]; rfl
  have h3 : qLenOn γ offTwo k {x | (k, x) ∈ E} = 0 := by rw [← edgeLen_half, ← hk', ← e]; exact hk
  refine (ae_restrict_iff' measurableSet_Ioi).2 (measure_mono_null (fun x hx => ?_) h3)
  have hx' : ¬(x ∈ Ioi (0 : ℝ) → (restrictField offBump k, x) ∉ A) := hx
  push Not at hx'
  exact hx'

instance : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
/-- The laws of the rooted field off the bump, as a kernel. -/
def seenKer (γ w : ℝ) (σ : Test hWin) : Kernel ℝ (Fld offBump) := (Kernel.id ×ₖ Kernel.const ℝ (lawS γ w σ)).map (seen γ σ)

theorem seenKer_apply [IsProbabilityMeasure (lawS γ w σ)] (u : ℝ) :
    seenKer γ w σ u = (lawS γ w σ).map fun k => seen γ σ (u, k) := by
  rw [seenKer, Kernel.map_apply _ (meas_seen γ σ), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (meas_seen γ σ) measurable_prodMk_left]
  rfl

/-- **The conditional law off the bump.** -/
theorem cond_ac {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Stage} {G : Ω → HField}
    (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, 0 < y ω ∧ bdry (slitMap (S ω)) (y ω) = 0) :
    ∀ᵐ u ∂(P.map y), (condDistrib (fun ω => fieldS γ w σ (S ω) (G ω)) y P u).map (restrictField offBump) ≪
      (lawS γ w σ).map fun k => seen γ σ (u, k) := by
  set X := fun ω => fieldS γ w σ (S ω) (G ω) with hX
  obtain ⟨hym, hY⟩ := S11M2.law_access hγ hw hS hy
  have hXm : AEMeasurable X P := (MoT.S11S1.prezip_law_aux hγ hw hS).2.2.1
  have hP : IsProbabilityMeasure (lawS γ w σ) := S11M2.prob_lawS hS.mass
  have : IsMarkovKernel (seenKer γ w σ) := by unfold seenKer; exact Kernel.IsMarkovKernel.map _ (meas_seen γ σ)
  have hac : (P.map y) ⊗ₘ ((condDistrib X y P).map (restrictField offBump)) ≪ (volume.restrict (Ioi (0 : ℝ))) ⊗ₘ seenKer γ w σ := by
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    have h1 : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ k ∂lawS γ w σ, (seen γ σ (u, k), u) ∉ Prod.swap ⁻¹' B := by
      have h2 := Measure.ae_ae_of_ae_compProd (p := fun q => q ∉ B) (measure_eq_zero_iff_ae_notMem.1 h0)
      filter_upwards [h2] with u hu
      rw [seenKer_apply] at hu
      exact ae_of_ae_map ((meas_seen γ σ).comp measurable_prodMk_left).aemeasurable hu
    have h3 := hY _ (measurable_swap hB) (camp_null hγ hw hS.mass (measurable_swap hB) h1)
    rw [Measure.compProd_map meas_off, compProd_map_condDistrib hym hXm,
      AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap meas_off).aemeasurable (hym.prodMk hXm),
      Measure.map_apply_of_aemeasurable ((measurable_id.prodMap meas_off).comp_aemeasurable (hym.prodMk hXm)) hB]
    exact measure_eq_zero_iff_ae_notMem.2 h3
  filter_upwards [hac.kernel_of_compProd] with u hu
  rwa [seenKer_apply, Kernel.map_apply _ meas_off] at hu

end MoT.S11P
