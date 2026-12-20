import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N5_2FullBoundary
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2ConditionalPocket
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_2PhysicalCapFamily
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N4_6

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N4_6FieldCompose

/-- Recenter the same field at a different horizontal root without
changing the already absorbed common angle. -/
theorem recenter_comp (u v a : ℝ) (H₀ : HField) :
    pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) (pullAdd hWin (fun z=>z+u) (fun _=>a) H₀)=
      pullAdd hWin (fun z=>z+v) (fun _=>a) H₀ := by
  have hd (x : ℝ) : DifferentiableOn ℂ (fun z : ℂ=>z+x) H := (differentiable_id.add_const _).differentiableOn
  have hi (x : ℝ) : InjOn (fun z : ℂ=>z+x) H := fun _ _ _ _ h=>add_right_cancel h
  have hm (x : ℝ) : MapsTo (fun z : ℂ=>z+x) H H := fun _ hz=>add_real_mem hz x
  rw [pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (hd u) (hi u) (hm u) continuousOn_const
    (hd (v-u)) (hi (v-u)) (hm (v-u)) continuousOn_const]
  apply N4_6FieldRead.pullAdd_congr_on H₀
  · intro z hz; change z+((v-u:ℝ):ℂ)+u=z+v; push_cast; ring
  · intro z hz; simp

theorem measurable_recenter (x : ℝ) : Measurable (pullAdd hWin (fun z : ℂ=>z+x) (fun _=>0) : HField→HField) :=
  measurable_pullAdd (differentiable_id.add_const _).differentiableOn (fun _ _ _ _ h=>add_right_cancel h)
    (fun _ hz=>add_real_mem hz x) (fun z _=>by rw [deriv_add_const,deriv_id'']; exact one_ne_zero) continuousOn_const

/-- The centered field translation transports the field marginal of
one actual boundary-line coupling to the marginal of the other. -/
theorem recentered_word_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k u v θ : ℝ} (hk : 0<k) {b : Steps} {H₀ : Ω → HField} {A B : Ω → Curve}
    (hA : BoundaryLine k b u θ P H₀ A) (hB : BoundaryLine k b v θ P H₀ B) :
    HasLawOn ((b.word k u θ).field k) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0)) ((b.word k v θ).field k) := by
  obtain ⟨HA,hTA,hPA⟩ := pathOf_boundary_all hk hA
  obtain ⟨HB,hTB,hPB⟩ := pathOf_boundary_all hk hB
  have hLA : HasLawOn P HA ((b.word k u θ).field k) := by
    refine ⟨measurable_snd.comp_aemeasurable hPA.1,?_⟩
    rw [←paired_snd' hk (word_ordered b k u θ),←hPA.2,AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hPA.1]
    rfl
  have hLB : HasLawOn P HB ((b.word k v θ).field k) := by
    refine ⟨measurable_snd.comp_aemeasurable hPB.1,?_⟩
    rw [←paired_snd' hk (word_ordered b k v θ),←hPB.2,AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hPB.1]
    rfl
  have hm := measurable_recenter (v-u)
  refine ⟨hm.aemeasurable,?_⟩
  rw [←hLA.2,AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hLA.1,←hLB.2]
  congr 1
  funext ω
  change pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) (HA ω)=HB ω
  rw [translate_eq_pullAdd (hTA ω),translate_eq_pullAdd (hTB ω),recenter_comp]

/-- The conull geometry and common graph observations of the second
ambient continuation survive conditioning on the actual first holder. -/
theorem fixed_conditional_comparison {k u v θ : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) {b : Steps}
    (hu : (b.word k u θ).ready) (hv : (b.word k v θ).ready)
    [IsProbabilityMeasure (paired k (b.word k u θ))]
    (hLaw : HasLawOn ((b.word k u θ).field k) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0)) ((b.word k v θ).field k)) :
    ∃ Fset : Set {N : Nest // N.valid},Fset.Countable ∧
      (∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
        K⊆innerRelative N.val → outerRelative N.val⊆V →
        ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V) ∧
      ∃ G : (N : Fset) → Fld N.val.val.middle.inside → Curve,
        (∀ N : Fset,∀ B : Launch,B.valid N.val.val → (⟨b.word k v θ,id,fun _=>0⟩ : Launch).matchesOn N.val.val k B →
          ∀ᵐ H ∂B.word.field k,G N (B.localField N.val.val k H)=B.segment N.val.val (graphPath k B.word H)) ∧
        ∀ᵐ c ∂(paired k (b.word k u θ)).map Prod.fst,
          PocketFields k (b.word k u θ) c ((paired k (b.word k u θ)).condKernel c) ∧
          ∀ᵐ H ∂(paired k (b.word k u θ)).condKernel c,
            let H' := pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H
            let C := graphPath k (b.word k v θ) H'
            C.start=pt 0 ∧ C.trace⊆closure half ∧ C.Simple ∧
            ∀ N : Fset,G N ((⟨b.word k v θ,id,fun _=>0⟩ : Launch).localField N.val.val k H')=
              (⟨b.word k v θ,id,fun _=>0⟩ : Launch).segment N.val.val C := by
  obtain ⟨Fset,hFc,hF⟩ := countable_physical_nests
  letI : Countable Fset := hFc.to_subtype
  let A : Launch := ⟨b.word k v θ,id,fun _=>0⟩
  have hG (N : Fset) := fixed_ambient_graph hk.1 h41 N.val.property hv
  choose G hGm hGA hGB using hG
  refine ⟨Fset,hFc,hF,G,hGB,?_⟩
  haveI : IsProbabilityMeasure (paired k (b.word k u θ)) := N4_5K.isProb_paired ⟨hk.1,hk.2.le⟩ hu
  have hgeom := N5_4.hasLawOn_graphPath hk.1 hv.1
  have hcon : ∀ᵐ C ∂chordal k (b.word k v θ),C.start=pt 0 ∧ C.trace⊆closure half ∧ C.Simple := by
    filter_upwards [N15_1.ae_start_ready hk.1 hv,N3_2.ae_trace hk.1 hv.1,ae_chordal_simple_ready hk hv] with C h1 h2 h3
    exact ⟨h1,h2,h3⟩
  rw [←hgeom.2] at hcon
  have hR : ∀ᵐ H ∂(b.word k v θ).field k,∀ N : Fset,G N (A.localField N.val.val k H)=A.segment N.val.val (graphPath k A.word H) := by
    rw [ae_all_iff]
    intro N
    exact hGB N A (launch_valid_id N.val.property hv) (fun t ht=>⟨Iff.rfl,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,fun _=>rfl⟩)
  have hR' : ∀ᵐ H ∂(b.word k v θ).field k,
      let C := graphPath k (b.word k v θ) H
      C.start=pt 0 ∧ C.trace⊆closure half ∧ C.Simple ∧
      ∀ N : Fset,G N (A.localField N.val.val k H)=A.segment N.val.val C := by
    filter_upwards [ae_of_ae_map hgeom.1 hcon,hR] with H h hR
    exact ⟨h.1,h.2.1,h.2.2,hR⟩
  rw [←hLaw.2] at hR'
  have hpair := ae_of_ae_map hLaw.1 hR'
  rw [←paired_snd' hk.1 hu.1] at hpair
  apply conditional_holder ⟨hk.1,hk.2.le⟩ hu
  exact ae_of_ae_map measurable_snd.aemeasurable hpair

end IGBlueprint.Lib.N5_2
