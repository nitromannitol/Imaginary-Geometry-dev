import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.CurveBorel
import LQGMetric.Field.StandardBorelRange

/-! Node 27.1 (board draft, igc-c2), interface I-d, route (a) of the lead's 07:24Z decision: a decoder
of the chordal model path from the field that is jointly Borel in (word, field).
1. `pairedKernel q`: a Markov kernel `Word → Curve × HField` equal to `paired q w` on ordered words,
   built from `N2_3KK.exists_coupled_kernel` and `N4_6.rawPair` by the pattern of
   `N5_3.orderedWordKernel`.
2. Swap to (field, curve) and disintegrate with Mathlib's `Kernel.condKernel`, parametrized by
   (word, field). `Curve` is standard Borel (CurveBorel); `HField` is standard Borel (LQGMetric).
3. Measurable inverse of `dirac`: `G (w, f) = g (∫ e dη(w, f))`, where `e = embeddingReal Curve` and `g`
   is a measurable left inverse of `e`.
4. For an ordered word the model path is a function of the field (`N5_4.fieldGraph_graphPath`), so the
   swapped law is `field ⊗ₘ deterministic graphPath`. Uniqueness of conditional kernels
   (`eq_condKernel_of_measure_eq_compProd`) gives `η (w, f) = dirac (graphPath q w f)` for a.e. `f`,
   hence `G (w, ·) = graphPath q w` a.e. and `FieldGraph q w (G (w, ·))`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The paired model law as a Markov kernel in the word. -/
def pairedKernel (q : ℝ) : Kernel Word (Curve × HField) := by
  let L := N2_3KK.exists_coupled_kernel.choose
  have hL : Measurable L := N2_3KK.exists_coupled_kernel.choose_spec.1
  have hLq : Measurable fun w : Word => L (q, w) := hL.comp (measurable_const.prodMk measurable_id)
  let R (w : Word) : Measure (Curve × HField) :=
    if L (q, w) univ = 1 then (L (q, w)).map N4_6.rawPair
    else Measure.dirac ((default : Curve), (0 : HField))
  have hR : Measurable R := Measurable.ite
    (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hLq) measurable_const)
    ((Measure.measurable_map _ N4_6.measurable_rawPair).comp hLq) measurable_const
  exact ⟨R, hR⟩

instance pairedKernel_markov (q : ℝ) : IsMarkovKernel (pairedKernel q) := by
  constructor
  intro w
  change IsProbabilityMeasure (if N2_3KK.exists_coupled_kernel.choose (q, w) univ = 1 then
      (N2_3KK.exists_coupled_kernel.choose (q, w)).map N4_6.rawPair
      else Measure.dirac ((default : Curve), (0 : HField)))
  split_ifs with h
  · haveI : IsProbabilityMeasure (N2_3KK.exists_coupled_kernel.choose (q, w)) := ⟨h⟩
    exact isProbabilityMeasure_map N4_6.measurable_rawPair.aemeasurable
  · infer_instance

theorem pairedKernel_spec {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    pairedKernel q w = paired q w := by
  have h := N2_3KK.exists_coupled_kernel.choose_spec.2 q w hq hw
  haveI := N2_3KK.isProbabilityMeasure_coupled hq hw
  have h1 : N2_3KK.exists_coupled_kernel.choose (q, w) univ = 1 := by
    rw [h]
    exact measure_univ
  change (if N2_3KK.exists_coupled_kernel.choose (q, w) univ = 1 then
      (N2_3KK.exists_coupled_kernel.choose (q, w)).map N4_6.rawPair
      else Measure.dirac ((default : Curve), (0 : HField))) = _
  rw [if_pos h1, h, N4_6.paired_eq_map_raw hq hw]

/-- **Jointly Borel graph decoder for a kernel of graphs.** Let `κ` be a finite kernel from a
parameter space `W` to pairs (observation, output) in standard Borel spaces. One Borel map
`G : W × F → C` then agrees, for every parameter `w` at which the output is an a.s. Borel function
`Gw` of the observation, with `Gw` almost surely in the observation. The proof disintegrates `κ`
(`Kernel.condKernel`) and inverts `dirac` measurably. This is the reusable core of I-d. Applied to the
cap-local kernel `(word, chart data) ↦ law of (local field, segment)`, it gives the cap step decoders. -/
theorem exists_measurable_graph {W F C : Type} [MeasurableSpace W] [MeasurableSpace F]
    [StandardBorelSpace F] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (κ : Kernel W (F × C)) [IsFiniteKernel κ] :
    ∃ G : W × F → C, Measurable G ∧ ∀ (w : W) (Gw : F → C), Measurable Gw →
      (∀ᵐ p ∂κ w, Gw p.1 = p.2) → ∀ᵐ f ∂(κ w).fst, G (w, f) = Gw f := by
  let η : Kernel (W × F) C := κ.condKernel
  let e : C → ℝ := embeddingReal C
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal C
  obtain ⟨g, hgm, hge⟩ :=
    he.exists_measurable_extend (g := id) measurable_id fun _ => (inferInstance : Nonempty C)
  have hint : Measurable fun p : W × F => ∫ c, e c ∂η p :=
    (he.measurable.stronglyMeasurable.integral_kernel (κ := η)).measurable
  refine ⟨fun p => g (∫ c, e c ∂η p), hgm.comp hint, fun w Gw hGw hgraph => ?_⟩
  -- the law at `w` is the observation law composed with the deterministic graph
  have h1 : κ w = (κ w).fst ⊗ₘ Kernel.deterministic Gw hGw := by
    rw [Measure.compProd_deterministic hGw, Measure.fst, Measure.map_map
      (measurable_id'.prodMk hGw) measurable_fst]
    conv_lhs => rw [← Measure.map_id (μ := κ w)]
    refine Measure.map_congr ?_
    filter_upwards [hgraph] with p hp
    show p = (p.1, Gw p.1)
    exact Prod.ext rfl hp.symm
  -- the conditional kernel at the parameter `w`
  have h2 : κ w = (κ w).fst ⊗ₘ η.sectR w := by
    have hd := Kernel.disintegrate κ κ.condKernel
    calc κ w = (κ.fst ⊗ₖ κ.condKernel) w := by rw [hd]
      _ = (κ.fst w) ⊗ₘ η.sectR w := Kernel.compProd_apply_eq_compProd_sectR _ _ w
      _ = (κ w).fst ⊗ₘ η.sectR w := congrArg (fun μ => μ ⊗ₘ η.sectR w) (Kernel.fst_apply κ w)
  have hA := eq_condKernel_of_measure_eq_compProd _ h1
  have hB := eq_condKernel_of_measure_eq_compProd _ h2
  filter_upwards [hA, hB] with f hfA hfB
  have hη : η (w, f) = Measure.dirac (Gw f) := by
    rw [show η (w, f) = η.sectR w f from rfl, hfB, ← hfA, Kernel.deterministic_apply]
  show g (∫ c, e c ∂η (w, f)) = Gw f
  rw [hη, integral_dirac' _ _ he.measurable.stronglyMeasurable]
  exact congrFun hge (Gw f)

/-- **Jointly Borel model decoder.** One Borel map of (word, field) reads the chordal model path off
the field for every ordered word. -/
theorem exists_measurable_fieldGraph {q : ℝ} (hq : 0 < q) :
    ∃ G : Word × HField → Curve, Measurable G ∧
      ∀ w : Word, w.ordered → FieldGraph q w (fun f => G (w, f)) := by
  let κ : Kernel Word (HField × Curve) := (pairedKernel q).map Prod.swap
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_swap
  obtain ⟨G, hG, hspec⟩ := exists_measurable_graph κ
  refine ⟨G, hG, fun w hw => ⟨hG.comp measurable_prodMk_left, ?_⟩⟩
  obtain ⟨hGwm, hGwa⟩ := N5_4.fieldGraph_graphPath hq hw
  have hκw : κ w = (paired q w).map Prod.swap := by
    show ((pairedKernel q).map Prod.swap) w = _
    rw [Kernel.map_apply _ measurable_swap, pairedKernel_spec hq hw]
  have hgr : ∀ᵐ p ∂κ w, graphPath q w p.1 = p.2 := by
    rw [hκw]
    exact (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun (hGwm.comp measurable_fst) measurable_snd :
        MeasurableSet {x : HField × Curve | graphPath q w x.1 = x.2})).2 hGwa
  have hfst : (κ w).fst = (paired q w).map Prod.snd := by
    rw [hκw, Measure.fst]
    exact Measure.map_map measurable_fst measurable_swap
  have hC := hspec w (graphPath q w) hGwm hgr
  rw [hfst] at hC
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hC, hGwa] with p hp hp'
  exact hp.trans hp'

/-- Two field-graph decoders of the same ordered model agree for almost every field. -/
theorem fieldGraph_ae_eq {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) {G G' : HField → Curve}
    (h : FieldGraph q w G) (h' : FieldGraph q w G') : ∀ᵐ f ∂w.field q, G f = G' f := by
  rw [← N4_1.paired_snd' hq hw, ae_map_iff measurable_snd.aemeasurable
    (measurableSet_eq_fun h.1 h'.1)]
  filter_upwards [h.2, h'.2] with p hp hp'
  exact hp.trans hp'.symm

/-- **I-d, the per-word agreement.** The jointly Borel decoder agrees, field-almost surely, with any
fixed-word decoder, for instance the existential decoder of `InteriorTests` / `Launch41` once it is
read as a field graph of the cap model. So it may replace that decoder in every per-slice statement. -/
theorem exists_measurable_decoder {q : ℝ} (hq : 0 < q) :
    ∃ G : Word × HField → Curve, Measurable G ∧ ∀ w : Word, w.ordered →
      FieldGraph q w (fun f => G (w, f)) ∧
      ∀ G₀ : HField → Curve, FieldGraph q w G₀ → ∀ᵐ f ∂w.field q, G (w, f) = G₀ f := by
  obtain ⟨G, hG, hgraph⟩ := exists_measurable_fieldGraph hq
  exact ⟨G, hG, fun w hw => ⟨hgraph w hw, fun G₀ h0 => fieldGraph_ae_eq hq hw (hgraph w hw) h0⟩⟩

section Restart

open InteractingSLE IGBlueprint.Lib.N2_3KK InteractingSLE.Exist.Staged

/-- **The restarted model path is decoded by the jointly Borel decoder.** At a restart (conditional
law of the lifted future and active field given the stopped σ-algebra equal to the paired law of the
restarted word), the lifted future is almost surely `G (restarted word, active field)`. Here the
decoded set depends on the restarted word. Joint Borel measurability of `G` is what makes this set
measurable, so the parametrized disintegration (`ae_imp_of_ae_condExpKernel_param`) applies. -/
theorem ae_restart_decoded {k : ℝ} (hk : 0 < k) {nL nR : ℕ} {Ω : Type} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : N4_6.Restart k nL nR m P) {G : Word × HField → Curve} (hG : Measurable G)
    (hgraph : ∀ w : Word, w.ordered → FieldGraph k w (fun f => G (w, f))) :
    ∀ᵐ ω ∂P, ω ∈ R.F → (R.u ω).ordered → G (R.u ω, (R.Y ω).2) = (R.Y ω).1 := by
  set d : Ω → WordData nL nR := fun ω => N2_3KK.encN nL nR (R.u ω) with hd
  have hdm : Measurable[m] d := (N2_3KK.measurable_encN nL nR).comp R.mu
  have hdw : ∀ ω, N2_3KK.wordOf (d ω) = R.u ω := fun ω => N4_6.wordOf_encN (R.lenL ω) (R.lenR ω)
  set O : Set (WordData nL nR) := {θ | IsOrderedForceWord θ.1.1 θ.1.2} with hO
  have hOm : MeasurableSet O := Exist.Param12.measurableSet_isOrderedForceWord nL nR
  have hF' : MeasurableSet[m] (R.F ∩ d ⁻¹' O) := R.mF.inter (hdm hOm)
  set A : Set (WordData nL nR × Ω) :=
    {q | G (N2_3KK.wordOf q.1, (R.Y q.2).2) = (R.Y q.2).1} with hA
  have hAm : MeasurableSet A :=
    measurableSet_eq_fun
      (hG.comp ((N4_6.measurable_wordOf.comp measurable_fst).prodMk
        ((measurable_snd.comp R.mY).comp measurable_snd)))
      ((measurable_fst.comp R.mY).comp measurable_snd)
  have h := InteractingSLE.Theorem14.Disintegrate.ae_imp_of_ae_condExpKernel_param
    (P := P) R.le hdm hAm hF' ?_
  · filter_upwards [h] with ω hω hωF hord
    have hmem := hω ⟨hωF, (N4_6.ordered_iff_encN (R.lenL ω) (R.lenR ω)).1 hord⟩
    simp only [hA, mem_setOf_eq, hdw ω] at hmem
    exact hmem
  · filter_upwards [R.law] with ω₀ h₀ hω₀
    have hord : (R.u ω₀).ordered := (N4_6.ordered_iff_encN (R.lenL ω₀) (R.lenR ω₀)).2 hω₀.2
    have hset : MeasurableSet {x : Curve × HField | G (R.u ω₀, x.2) = x.1} :=
      measurableSet_eq_fun (hG.comp (measurable_const.prodMk measurable_snd)) measurable_fst
    have h1 : ∀ᵐ x ∂(condExpKernel P m ω₀).map R.Y, G (R.u ω₀, x.2) = x.1 := by
      rw [h₀ hω₀.1 hord]
      exact (hgraph _ hord).2
    filter_upwards [(ae_map_iff R.mY.aemeasurable hset).1 h1] with ω hω
    show G (N2_3KK.wordOf (d ω₀), (R.Y ω).2) = (R.Y ω).1
    rw [hdw ω₀]
    exact hω

end Restart

/-- **Jointly Borel cap decoder (I-d at a cap).** Fix a nest `N`. Suppose the identity-launch segment
has a word-independent Borel version `S` (a.e. for every ordered word) and the identity-launch local
field is the Borel map `LF`. Then one Borel map `Gc (word, local field)` decodes the actual cap
segment almost surely for every tested opening with an ordered word: `o.tested` gives a decoder `G`
of the actual experiment that also decodes the model, `Gc (o.word, ·) = G` a.e. for the model local
field law, and the actual local field law is absolutely continuous with respect to it. -/
theorem exists_measurable_capDecoder {k : ℝ} (hk : 0 < k) (N : Nest)
    {S : Curve → Curve} (hS : Measurable S) {LF : HField → Fld N.middle.inside}
    (hLF : Measurable LF) {Cl : Word → Prop} (hCl : ∀ w, Cl w → w.ordered)
    (hSeg : ∀ w : Word, Cl w →
      ∀ᵐ x ∂paired k w, S x.1 = (⟨w, id, fun _ => 0⟩ : Launch).segment N x.1)
    (hLoc : ∀ w : Word, (⟨w, id, fun _ => 0⟩ : Launch).localField N k = LF) :
    ∃ Gc : Word × Fld N.middle.inside → Curve, Measurable Gc ∧
      ∀ (o : Opening) (J : Measure (Curve × Fld N.middle.inside)), Cl o.word →
        o.tested N k J → ∀ᵐ x ∂J, Gc (o.word, x.2) = x.1 := by
  let Ψ : Curve × HField → Fld N.middle.inside × Curve := fun x => (LF x.2, S x.1)
  have hΨ : Measurable Ψ := (hLF.comp measurable_snd).prodMk (hS.comp measurable_fst)
  let κ : Kernel Word (Fld N.middle.inside × Curve) := (pairedKernel k).map Ψ
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hΨ
  obtain ⟨Gc, hGc, hspec⟩ := exists_measurable_graph κ
  refine ⟨Gc, hGc, fun o J hcl htest => ?_⟩
  have hord := hCl _ hcl
  obtain ⟨hequiv, G, hGm, hGJ, hGmod, -⟩ := htest
  have hκ : κ o.word = (paired k o.word).map Ψ := by
    show ((pairedKernel k).map Ψ) o.word = _
    rw [Kernel.map_apply _ hΨ, pairedKernel_spec hk hord]
  -- the common decoder reads the Borel segment off the model local field
  have hgr : ∀ᵐ p ∂κ o.word, G p.1 = p.2 := by
    rw [hκ]
    refine (ae_map_iff hΨ.aemeasurable
      (measurableSet_eq_fun (hGm.comp measurable_fst) measurable_snd :
        MeasurableSet {p : Fld N.middle.inside × Curve | G p.1 = p.2})).2 ?_
    filter_upwards [hGmod.1, hSeg o.word hcl] with x hx hs
    show G (LF x.2) = S x.1
    rw [hs, ← hLoc o.word]
    exact hx
  have hfst : (κ o.word).fst = (paired k o.word).map fun x => LF x.2 := by
    rw [hκ, Measure.fst]
    exact Measure.map_map measurable_fst hΨ
  have hC := hspec o.word G hGm hgr
  rw [hfst] at hC
  -- the actual local field law is absolutely continuous with respect to the model one
  have hm2 : Measurable fun x : Curve × HField => (S x.1, LF x.2) :=
    (hS.comp measurable_fst).prodMk (hLF.comp measurable_snd)
  have hexp : o.model.experiment N k = (paired k o.word).map fun x => (S x.1, LF x.2) := by
    refine Measure.map_congr ?_
    filter_upwards [hSeg o.word hcl] with x hs
    show ((⟨o.word, id, fun _ => 0⟩ : Launch).segment N x.1,
      (⟨o.word, id, fun _ => 0⟩ : Launch).localField N k x.2) = (S x.1, LF x.2)
    rw [hs, hLoc o.word]
  have hac : J.map Prod.snd ≪ (paired k o.word).map fun x => LF x.2 := by
    have h1 := hequiv.1.map measurable_snd
    rw [hexp, Measure.map_map measurable_snd hm2] at h1
    exact h1
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hac.ae_le hC), hGJ] with x hx hx'
  exact hx.trans hx'

/-- **Word-independent Borel segment of identity launches.** For an identity launch the segment map
`c ↦ (c.through E).map g` does not depend on the word. A Borel version is the piecewise map on the
closed set of curves with trace in the image of the closed inner cap, where the curve map is
continuous (`continuousOn_map`). It agrees with the segment almost surely for every valid
identity launch. -/
theorem exists_borel_segment {N : Nest} (hN : N.valid) {w₀ : Word}
    (h₀ : (⟨w₀, id, fun _ => 0⟩ : Launch).valid N) :
    ∃ S : Curve → Curve, Measurable S ∧ ∀ {q : ℝ}, 0 < q → ∀ w : Word,
      (⟨w, id, fun _ => 0⟩ : Launch).valid N →
      ∀ᵐ x ∂paired q w, S x.1 = (⟨w, id, fun _ => 0⟩ : Launch).segment N x.1 := by
  classical
  set A₀ : Launch := ⟨w₀, id, fun _ => 0⟩ with hA₀
  set E : Set Sph := A₀.embed '' N.inner.edge.trace with hE
  set F : Set Sph := A₀.embed '' closure (onSphere N.inner.inside) with hF
  set g : SphereMap := InverseOn A₀.embed (closure (onSphere N.outer.inside)) with hg
  set T : Set Curve := {d | d.trace ⊆ F} with hT
  have hEc : IsClosed E := N4_1.isClosed_E hN h₀
  have hFc : IsCompact F := N4_1.isCompact_F hN h₀
  have hgc : ContinuousOn g F := N4_1.continuousOn_inverseOn hN h₀
  have hTm : MeasurableSet T := (N17_2Chart.isClosed_traceIn hFc.isClosed).measurableSet
  have hpw : Measurable (T.piecewise (fun d : Curve => d.map g) fun _ => default) :=
    (N17_2Chart.continuousOn_map hFc hgc).measurable_piecewise continuousOn_const hTm
  refine ⟨fun c => T.piecewise (fun d : Curve => d.map g) (fun _ => default) (c.through E),
    hpw.comp (N37_3.measurable_through hEc), fun {q} hq w hw => ?_⟩
  filter_upwards [N4_1.ae_paired_geom hq hw.1.1] with x hx
  have hsub : (x.1.through E) ∈ T := N4_1.segment_trace_subset hN hw hx.1 hx.2
  show T.piecewise (fun d : Curve => d.map g) (fun _ => default) (x.1.through E) = _
  rw [Set.piecewise_eq_of_mem _ _ _ hsub]
  rfl

/-- **I-d at a cap, unconditional form.** With a valid identity launch on the nest, the Borel segment
and the identity local field give a jointly Borel cap decoder for every opening whose identity
launch is valid. -/
theorem exists_measurable_capDecoder_of_valid {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid)
    {w₀ : Word} (h₀ : (⟨w₀, id, fun _ => 0⟩ : Launch).valid N) :
    ∃ Gc : Word × Fld N.middle.inside → Curve, Measurable Gc ∧
      ∀ (o : Opening) (J : Measure (Curve × Fld N.middle.inside)),
        (⟨o.word, id, fun _ => 0⟩ : Launch).valid N →
        o.tested N k J → ∀ᵐ x ∂J, Gc (o.word, x.2) = x.1 := by
  obtain ⟨S, hS, hSeg⟩ := exists_borel_segment hN h₀
  exact exists_measurable_capDecoder hk N hS (N4_1.measurable_localField hN h₀ k)
    (Cl := fun w => (⟨w, id, fun _ => 0⟩ : Launch).valid N) (fun w hw => hw.1.1)
    (fun w hw => hSeg hk w hw) (fun w => rfl)

end IGBlueprint.Lib.N27_1
