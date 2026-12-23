import IGBlueprint.Lib.N49_1FinStp
import IGBlueprint.Lib.N49_1FinRst
import IGBlueprint.Lib.N49_1FinMap
import IGBlueprint.Lib.N14_1ConditionalGraph
import IGBlueprint.Lib.N27_1FinUni

/-!
# Node 49.1: the strong Markov property of the branch (`MarkovStep`)

The third clause of 21.1 at the stop `τ` of `exists_stop` gives the law of the rest and of its field given the record. `rest_law` and
`rest_path` turn it into the law of the field of the cut and the path of the new branch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N36_2Fin.Rad (cw tc tc_eq circ_eq legal_cw meas_cw meas_tc sum_cw)
open IGBlueprint.Lib.RMk (Rec)

variable {K : ℝ} {v : ℂ}

/-! ### The word in the record -/

/-- The driver, the closing mark, the turn, and the new target. -/
def zW (z : Rec) : ℝ := z.2.2.w
def zV (z : Rec) : ℝ := (z.2.2.data[1]?).elim 0 Prod.fst
def zc (z : Rec) : ℝ := 2*π - zV z
def zα (z : Rec) : ℝ := (zW z + zc z) / 2
def zy (z : Rec) : ℂ := cis (zα z)

theorem meas_zW : Measurable zW := RMk.measurable_cw.comp measurable_snd.snd
theorem meas_zV : Measurable zV := ((RMk.measurable_elim measurable_fst 0).comp (RMk.measurable_getElem 1)).comp measurable_snd.snd
theorem meas_zc : Measurable zc := measurable_const.sub meas_zV
theorem meas_zα : Measurable zα := (meas_zW.add meas_zc).div_const _
theorem meas_zy : Measurable zy := meas_cis.comp meas_zα

/-- The records with a separated cut. -/
def zS : Set Rec := {z | zV z - zW z ∈ Ioo 0 (2*π)}
theorem meas_zS : MeasurableSet zS := (meas_zV.sub meas_zW) measurableSet_Ioo

/-- The field of the cut, from the record and the rest. -/
def T1 (K : ℝ) (p : Rec × DiskPair) : HField := hFm K (nfm K (p.2.2, zc p.1), zy p.1)

theorem meas_T1 : Measurable (T1 K) :=
  (meas_hFm K).comp (((meas_nfm K).comp (measurable_snd.snd.prodMk (meas_zc.comp measurable_fst))).prodMk (meas_zy.comp measurable_fst))

/-- The path of the new target. -/
def T2 (K : ℝ) (p : Rec × DiskPair) : Radial := IGBlueprint.jointDisk K 0 ((tc K (zα p.1), cw (zα p.1) K), nfm K (p.2.2, zc p.1))

theorem meas_T2 (hK : 0 < K) : Measurable (T2 K) := by
  have h0 : Measurable (IGBlueprint.jointDisk K 0) := (jointDisk_spec (K := K) (b := 0) hK).1
  have h1 : Measurable fun p : Rec × DiskPair => zα p.1 := meas_zα.comp measurable_fst
  have h2 : Measurable fun p : Rec × DiskPair => nfm K (p.2.2, zc p.1) :=
    (meas_nfm K).comp (measurable_snd.snd.prodMk (meas_zc.comp measurable_fst))
  have h4 : Measurable fun p : Rec × DiskPair => tc K (zα p.1) := (meas_tc K).comp h1
  have h5 : Measurable fun p : Rec × DiskPair => cw (zα p.1) K := (meas_cw K).comp h1
  have h6 : Measurable fun p : Rec × DiskPair => ((tc K (zα p.1), cw (zα p.1) K), nfm K (p.2.2, zc p.1)) := (h4.prodMk h5).prodMk h2
  exact h0.comp h6

/-- The new path is the turned rest. -/
def Qs (K : ℝ) : Set (Rec × DiskPair) := {p | T2 K p ∈ Cset ∧ p.2.1 ∈ Cset ∧
  ∀ n, (T2 K p).W (qs n) = p.2.1.W (qs n) + zc p.1 ∧ (T2 K p).V 1 (qs n) = p.2.1.V 1 (qs n) + zc p.1}

theorem meas_Qs (hK : 0 < K) : MeasurableSet (Qs K) := by
  have h1 := meas_T2 hK
  have h2 : Measurable fun p : Rec × DiskPair => p.2.1 := measurable_snd.fst
  have h3 : Measurable fun p : Rec × DiskPair => zc p.1 := meas_zc.comp measurable_fst
  have h4 : ∀ n, MeasurableSet {p : Rec × DiskPair | (T2 K p).W (qs n) = p.2.1.W (qs n) + zc p.1 ∧ (T2 K p).V 1 (qs n) = p.2.1.V 1 (qs n) + zc p.1} :=
    fun n => (measurableSet_eq_fun ((N35_2Fin.measurable_W _).comp h1) (((N35_2Fin.measurable_W _).comp h2).add h3)).inter
      (measurableSet_eq_fun ((N35_2Fin.measurable_V 1 _).comp h1) (((N35_2Fin.measurable_V 1 _).comp h2).add h3))
  have e : Qs K = (T2 K ⁻¹' Cset ∩ ((fun p : Rec × DiskPair => p.2.1) ⁻¹' Cset ∩ ⋂ n, {p : Rec × DiskPair |
      (T2 K p).W (qs n) = p.2.1.W (qs n) + zc p.1 ∧ (T2 K p).V 1 (qs n) = p.2.1.V 1 (qs n) + zc p.1})) := by
    ext p; simp only [Qs, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  exact (h1 measurableSet_Cset).inter ((h2 measurableSet_Cset).inter (MeasurableSet.iInter h4))

/-! ### The kernel at a record -/

/-- The records which occur. -/
def zO (K : ℝ) : Set Rec := {z | z.2.2.ordered ∧ ∃ w v₀ v₁ v₂, z.2.2 = tw w v₀ v₁ v₂ K}

theorem ker_law (h35 : Open35_3) (hK : 4 < K) {z : Rec} (hz : z ∈ zO K) (hs : z ∈ zS) :
    (diskK K 0 (cq K) z.2.2).map (fun x => T1 K (z, x)) = J K := by
  obtain ⟨ho, w, v₀, v₁, v₂, e⟩ := hz
  have e1 : zW z = w := by unfold zW; rw [e]; rfl
  have e2 : zV z = v₁ := by unfold zV; rw [e]; rfl
  have hs : zV z - zW z ∈ Ioo 0 (2*π) := hs
  rw [e1, e2] at hs
  obtain ⟨hy, ha⟩ := N36_2Fin.Rad.cis_half (al_mem hs)
  rw [e] at ho ⊢
  have h := rest_law h35 hK ho hs hy ha
  have e3 : (fun x : DiskPair => T1 K (z, x)) = fun x => hF K (cis ((w + (2*π - v₁)) / 2)) (nf K (2*π - v₁) x.2) := by
    funext x
    show hF K (sn (cis ((zW z + (2*π - zV z)) / 2))) (nf K (2*π - zV z) x.2) = _
    rw [e1, e2, sn_eq hy]
  rw [e3]; exact h

theorem ker_path (hK : 4 < K) {z : Rec} (hz : z ∈ zO K) (hs : z ∈ zS) : ∀ᵐ x ∂diskK K 0 (cq K) z.2.2, (z, x) ∈ Qs K := by
  obtain ⟨ho, w, v₀, v₁, v₂, e⟩ := hz
  have e1 : zW z = w := by unfold zW; rw [e]; rfl
  have e2 : zV z = v₁ := by unfold zV; rw [e]; rfl
  have hs : zV z - zW z ∈ Ioo 0 (2*π) := hs
  rw [e1, e2] at hs
  rw [e] at ho ⊢
  filter_upwards [rest_path hK ho hs] with x hx
  have e3 : T2 K (z, x) = IGBlueprint.jointDisk K 0 ((tc K ((w + (2*π - v₁)) / 2), cw ((w + (2*π - v₁)) / 2) K), nf K (2*π - v₁) x.2) := by
    show IGBlueprint.jointDisk K 0 ((tc K ((zW z + (2*π - zV z)) / 2), cw ((zW z + (2*π - zV z)) / 2) K), nf K (2*π - zV z) x.2) = _
    rw [e1, e2]
  have e4 : zc z = 2*π - v₁ := by unfold zc; rw [e2]
  refine ⟨e3 ▸ hx.1, hx.2.1, fun n => ?_⟩
  show (T2 K (z, x)).W _ = x.1.W _ + zc z ∧ (T2 K (z, x)).V 1 _ = x.1.V 1 _ + zc z
  rw [e3, e4]; exact hx.2.2 (qs n)

/-! ### Two facts on conditional laws -/

section Giv
variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Y] {P : Measure Ω}
  [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y} {S : Set X}

/-- The image has a fixed law on the event `F ∈ S`. -/
theorem giv_law (h : Given P F G κ) (hF : Measurable F) {T : X × Y → Z} (hT : Measurable T) {μ : Measure Z}
    (hS : ∀ᵐ ω ∂P, F ω ∈ S → (κ (F ω)).map (fun y => T (F ω, y)) = μ) {A : Set X} (hA : MeasurableSet A) (hAS : A ⊆ S) {B : Set Z}
    (hB : MeasurableSet B) : P {ω | F ω ∈ A ∧ T (F ω, G ω) ∈ B} = μ B * P (F ⁻¹' A) := by
  rw [(N14_1.given_dependent_output hF h hT).2.2.2.2 A B hA hB]
  have h1 : ∫⁻ ω in F ⁻¹' A, ((κ (F ω)).map fun y => T (F ω, y)) B ∂P = ∫⁻ _ω in F ⁻¹' A, μ B ∂P := by
    refine setLIntegral_congr_fun_ae (hF hA) ?_
    filter_upwards [hS] with ω h1 h2
    rw [h1 (hAS h2)]
  rw [h1, setLIntegral_const]

/-- What holds almost surely in the fibres holds for the sample. -/
theorem giv_ae (h : Given P F G κ) (hF : Measurable F) (hSm : MeasurableSet S) {Q : Set (X × Y)} (hQ : MeasurableSet Q)
    (hS : ∀ᵐ ω ∂P, F ω ∈ S → ∀ᵐ y ∂κ (F ω), (F ω, y) ∈ Q) : ∀ᵐ ω ∂P, F ω ∈ S → (F ω, G ω) ∈ Q := by
  have hi : Measurable (Q.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hQ
  have h1 := (N14_1.given_dependent_output hF h hi).2.2.2.2 S {0} hSm (measurableSet_singleton _)
  have h2 : ∫⁻ ω in F ⁻¹' S, ((κ (F ω)).map fun y => Q.indicator (fun _ => (1 : ℝ)) (F ω, y)) {0} ∂P = 0 := by
    rw [← lintegral_zero (μ := P.restrict (F ⁻¹' S))]
    refine setLIntegral_congr_fun_ae (hF hSm) ?_
    filter_upwards [hS] with ω h1 h2
    have hm : Measurable fun y => Q.indicator (fun _ => (1 : ℝ)) (F ω, y) := hi.comp measurable_prodMk_left
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 (h1 h2))
    intro hq
    have : Q.indicator (fun _ => (1 : ℝ)) (F ω, y) = 0 := hy
    rw [indicator_of_mem hq] at this
    exact one_ne_zero this
  rw [h2] at h1
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h1
  have hω : ¬(F ω ∈ S → (F ω, G ω) ∈ Q) := hω
  obtain ⟨a, b⟩ := Classical.not_imp.1 hω
  exact ⟨a, indicator_of_notMem b _⟩

end Giv

theorem strength_cw (hK : 0 < K) (α : ℝ) : (cw α K).strength K = 0 := by
  have h1 : (cw α K).total = K - 6 := by
    unfold CircleWord.total
    rw [sum_cw]
    show 0 + (K - 6) + 0 = _
    ring
  unfold CircleWord.strength
  rw [h1, N36_2Fin.Rad.chi_eq hK]
  have h4 : (Real.sqrt K) ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  field_simp; ring

end IGBlueprint.Lib.N49_1Fin
