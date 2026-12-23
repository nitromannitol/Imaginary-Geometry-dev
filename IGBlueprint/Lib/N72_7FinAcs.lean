import IGBlueprint.Lib.N72_7FinAcsMea
import IGBlueprint.Lib.N72_7FinFotTgt
import IGBlueprint.Lib.N72_7FinFplFix

/-!
# Node 72.7: `SwStep`

`sw_law`: the law of the field after the change of target and scale. `rel_one`: for one word almost surely the relation `Rel` of the two chords (`target_ready`, `graph_dil`,
`stop_pre`). `turns_of`: `Rel` gives `Turns`. As `Rel` is Borel, the statement passes to a random word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acs

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Acn (gp gp_pos gp_eq gp_meas ws sw sm sa sw_meas Turns SwStep)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

variable {K x c : ℝ} {w : Word} {C N : Curve}

theorem sw_eq (hx : 0 < x) (hc : 0 < c) (g : HField) : sw K x c g = dilField (inv_pos.2 hc) (targetField K x g) := by
  rw [← Fpl.tf_eq hx hc]
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) g
  · exact (N44_2Fin.psi_val (N44_2Fin.H_ne' (Fpl.mul_H hc hz))).symm
  · show -chi K * (-2 * ((x : ℂ) + c * z).arg) = -chi K * (-2 * (((c : ℂ) * z + x).arg - if x < 0 then π else 0))
    rw [ite_eq_right (not_lt.2 hx.le), sub_zero, add_comm]

/-- **The law.** -/
theorem sw_law (hK : 0 < K) (hw : w.ordered) (hx : 0 < x) (hc : 0 < c) : (w.field K).map (sw K x c) = (ws K x c w).field K := by
  rw [show sw K x c = dilField (inv_pos.2 hc) ∘ targetField K x from funext fun g => sw_eq hx hc g,
    ← Measure.map_map (measurable_dilField _) (N33_1FinBd.measurable_targetField hx.ne'), N49_3Fin.target_law hK hw hx.ne',
    (Fpl.graph_dil hK (Fpl.retarget_ord hx hw) (inv_pos.2 hc)).1]
  rfl

/-- `crd` is the path of the field. -/
theorem crd_ae (hK : 0 < K) (hw : w.ordered) : ∀ᵐ g ∂w.field K, crd K w g = graphPath K w g := by
  have h1 := (N47_2Fin.Wal.jointGraph_spec.2 K w hK hw).2
  exact N5_2Fin.ae_graph hK hw (Q := fun p => crd K w p.2 = p.1) h1

theorem map_start {F : SphereMap} (hF : Continuous F) (Y : Curve) : (Y.map F).run 0 = F (Y.run 0) := by
  obtain ⟨φ, h1, h2, -, h4, h5, -⟩ := N77_3Fin.Sup.map_clock (c := Y) hF.continuousOn
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨s, hs, e⟩ := h4 0 z
  have h6 : φ 0 = 0 := le_antisymm (e ▸ h1 z hs hs.1) (h2 z).1
  have := h5 0 z
  rwa [h6] at this

/-- **One word.** -/
theorem rel_one (hK : 0 < K) (hw : w.legal) (hx : 0 < x) (hc : 0 < c) (hv : (ws K x c w).legal) :
    ∀ᵐ g ∂w.field K, Rel (crd K w g) (crd K (ws K x c w) (sw K x c g)) x c := by
  have hk := inv_pos.2 hc
  have ho := Fpl.retarget_ord (k := K) hx hw.1
  have hr : (w.retarget K x).ready := N61_1.ready_of ho fun s => by
    rw [← N61_1.cum_wdil_zero hk]; exact hv.2 s 0 le_rfl
  have ms : Measurable (sw K x c) := by
    rw [show sw K x c = dilField (inv_pos.2 hc) ∘ targetField K x from funext fun g => sw_eq hx hc g]
    exact (measurable_dilField _).comp (N33_1FinBd.measurable_targetField hx.ne')
  have h1 := Fot.target_ready hK (N5_2.ready_of_legal hw) hx.ne' hr
  have h2 := (Fpl.graph_dil hK ho hk).2
  rw [← N49_3Fin.target_law hK hw.1 hx.ne'] at h2
  have h2' := ae_of_ae_map (N33_1FinBd.measurable_targetField hx.ne').aemeasurable h2
  have h3 := (N49_3Fin.graph_side hK hv).and (crd_ae hK hv.1)
  rw [← sw_law hK hw.1 hx hc] at h3
  have h3' := ae_of_ae_map ms.aemeasurable h3
  filter_upwards [h1, h2', h3', N49_3Fin.graph_side hK hw, crd_ae hK hw.1] with g a1 a2 ⟨⟨b1, b2, b3⟩, b4⟩ ⟨_, _, a4⟩ a5
  have a2' : graphPath K (ws K x c w) (sw K x c g) = (graphPath K (w.retarget K x) (targetField K x g)).map (dilation c⁻¹) := by
    rw [sw_eq hx hc]; exact a2
  have h0 : (graphPath K (w.retarget K x) (targetField K x g)).run 0 = pt 0 := by
    have e1 : (graphPath K (ws K x c w) (sw K x c g)).run 0 = pt 0 := b1
    rw [a2', map_start (N61_1.continuous_dilation hk.ne')] at e1
    generalize (graphPath K (w.retarget K x) (targetField K x g)).run 0 = q at e1
    cases q using OnePoint.rec with
    | infty => exact absurd e1.symm (OnePoint.coe_ne_infty _)
    | coe z =>
      have e2 : ((c⁻¹ : ℝ) : ℂ) * z = 0 := OnePoint.coe_injective e1
      rw [(mul_eq_zero.1 e2).resolve_left (Complex.ofReal_ne_zero.2 hk.ne')]; rfl
  rw [a5, b4]
  refine ⟨b2, a4, b3, (rel_iff hx hc).2 ?_⟩
  rw [a2']
  exact scl hx hc (stop_pre hx h0 a1)

/-- **From the relation to the parts.** -/
theorem turns_of {q : (Word × ℝ × ℝ) × HField} (hx : 0 < q.1.2.1) (hc : 0 < q.1.2.2)
    (h : Rel (crd K q.1.1 q.2) (crd K (ws K q.1.2.1 q.1.2.2 q.1.1) (sw K q.1.2.1 q.1.2.2 q.2)) q.1.2.1 q.1.2.2) : Turns K q :=
  ⟨h.2.1, h.2.2.1, fun _ hσ hC => turn_of hx hc h.1 ((rel_iff hx hc).1 h.2.2.2) hσ hC⟩

/-- **The change of the target.** -/
theorem swStep : SwStep := by
  intro K hK4
  have hK : 0 < K := by linarith
  refine ⟨fun w x c hw hx hc _ => sw_law hK hw.1 hx hc, fun X _ μ a hμ ha hl => ?_⟩
  set η := N40_1Fin.fk K (Prod.fst : Word × ℝ × ℝ → Word) measurable_fst with hη
  let E : Set ((Word × ℝ × ℝ) × HField) := {q | 0 < q.1.2.1 ∧ 0 < q.1.2.2} ∩
    {q | Rel (crd K q.1.1 q.2) (crd K (ws K (gp q.1.2.1) (gp q.1.2.2) q.1.1) (sw K (gp q.1.2.1) (gp q.1.2.2) q.2)) (gp q.1.2.1) (gp q.1.2.2)}
  have m0 : Measurable fun q : (Word × ℝ × ℝ) × HField => q.1.2.1 := measurable_fst.snd.fst
  have m1 : Measurable fun q : (Word × ℝ × ℝ) × HField => q.1.2.2 := measurable_fst.snd.snd
  have mJ : ∀ {v : (Word × ℝ × ℝ) × HField → Word} {g : (Word × ℝ × ℝ) × HField → HField}, Measurable v → Measurable g → Measurable fun q => crd K (v q) (g q) :=
    fun hv hg => N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk hv).prodMk hg)
  have mE : MeasurableSet E := by
    refine ((measurableSet_lt measurable_const m0).inter (measurableSet_lt measurable_const m1)).inter ?_
    exact rel_meas (mJ measurable_fst.fst measurable_snd) (mJ ((ws_meas K).comp measurable_fst) ((sw_meas K).comp (measurable_snd.prodMk (m0.prodMk m1))))
      (gp_meas.comp m0) (gp_meas.comp m1) (fun _ => gp_pos _) fun _ => gp_pos _
  have hD : MeasurableSet {t | η t (Prod.mk t ⁻¹' Eᶜ) = 0} := (Kernel.measurable_kernel_prodMk_left mE.compl) (measurableSet_singleton 0)
  have h1 : ∀ᵐ t ∂μ.map a, η t (Prod.mk t ⁻¹' Eᶜ) = 0 := by
    refine (ae_map_iff ha.aemeasurable hD).2 ?_
    filter_upwards [hl] with z ⟨l1, l2, l3, l4⟩
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    have h2 := rel_one hK l1 l2 l3 l4
    filter_upwards [h2] with g hg hn
    refine hn ⟨⟨l2, l3⟩, ?_⟩
    show Rel _ (crd K (ws K (gp (a z).2.1) (gp (a z).2.2) (a z).1) (sw K (gp (a z).2.1) (gp (a z).2.2) g)) (gp (a z).2.1) (gp (a z).2.2)
    rw [gp_eq l2, gp_eq l3]; exact hg
  have h3 : ∀ᵐ q ∂(μ.map a ⊗ₘ η), q ∈ E := by
    refine Measure.ae_compProd_of_ae_ae mE ?_
    filter_upwards [h1] with t ht
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ht] with g hg using not_not.1 hg
  filter_upwards [h3] with q hq
  obtain ⟨⟨p1, p2⟩, hq⟩ := hq
  refine turns_of p1 p2 ?_
  have hq' : Rel (crd K q.1.1 q.2) (crd K (ws K (gp q.1.2.1) (gp q.1.2.2) q.1.1) (sw K (gp q.1.2.1) (gp q.1.2.2) q.2)) (gp q.1.2.1) (gp q.1.2.2) := hq
  rwa [gp_eq p1, gp_eq p2] at hq'

end IGBlueprint.Lib.N72_7Fin.Acs
