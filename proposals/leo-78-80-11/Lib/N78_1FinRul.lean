import IGBlueprint.Lib.N78_1FinRotDef

/-! Node 78.1: `rules` from three open parts. From `StubLenses.lean` of the other group (l. 1381 to 1728), text and names unchanged, over the common words;
the three open statements are hypotheses under their old names. -/

section
/-! Root of E5 (`IGBlueprint.E3.rules`) of node 78.1: three open pieces and, without further gaps, the statement of `rules`.

Over `PiecesE3` f9dd88be669d: the trial's field is sampled by `δ.field` from the source's uniform number, so `Observed`
no longer forces success to have mass 0 (`MEMBER-Observed.md, paper). No statement here changed in text.
By w1.

* `held_rules` (deep): given the cut and ONE crossing, the other crossing has the law of `crossingKernel`. This is the end
  of the proof of lem:annobserver (IG.tex, "This proves both normalized conditional laws") with sec:twoannular:
  independent chordal flow lines in the chambers, the terminal chamber, the ordering and the first match. 27.1, 27.3-27.5,
  28.3, 4.1, 4.5, 4.6.
* `held_determines` (elementary): each crossing is a measurable function `h` of the cut and its full path (the lift of the
  cut piece which starts at the mark); the FIRST path is in turn a function `g` of the cut and its crossing (stub, crossing,
  tail of the outer line); the cut and the two crossings are a crossing. On success these are `OuterTrial.success`.
* `inner_independent`: the second path is NOT a function of the cut and its crossing: before the mark `O` it has chords
  inside the filled stub `K`. lem:singlestub: given the first path they are independent chords whose law depends only on the
  retained segment; lem:annobserver: "no successful observation enters an enclosed disk of K, so its independent q
  coordinate integrates to one". So holding the whole second path says no more about the first crossing.

The first clause of `rules` (the two rules given the data) is disintegration of `held_rules`: nothing is needed about
uniqueness of `crossingKernel`. The other two clauses are `held_rules` with the condition replaced, by `held_determines`
for the first path and by `inner_independent` for the second.
Statements are for the success law `M`; if success has mass 0 then `M = 0` and the pieces are empty. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)

/-- **Open.** The words of the piece `held_rules`. -/
def HeldRules : Prop := ∀ (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (j : Bool),
   
    Conditional (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, pr x.crossing j)) (fun x => pr x.crossing (!j))
      (fun z N => z.1.crossingKernel p z.2 (!j) N)

/-- **Open.** The words of the piece `held_determines`. -/
def HeldDetermines : Prop := ∀ (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ),
   
    let M := normalize (onSuccess (S.R δ u D))
    (∀ᵐ z ∂M.map (fun x => (x.data, x.crossing)), z.1.crossing z.2) ∧
    (∀ j : Bool, ∃ h : AnnularCut × Curve → Curve, Measurable h ∧
      (∀ᵐ x ∂M, h (x.data, pr x.full j) = pr x.crossing j) ∧
      ∀ᵐ z ∂M.map (fun x => (x.data, pr x.full j)), logCrossing z.1 j z.2 (h z)) ∧
    ∃ g : AnnularCut × Curve → Curve, Measurable g ∧ ∀ᵐ x ∂M, g (x.data, x.crossing.1) = x.full.1

/-- **Open.** The words of the piece `inner_independent`. -/
def InnerIndependent : Prop := ∀ (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (h : AnnularCut × Curve → Curve) (hh : Measurable h)
    (hae : ∀ᵐ x ∂normalize (onSuccess (S.R δ u D)), h (x.data, x.full.2) = x.crossing.2)
    (K : AnnularCut × Curve → Measure Curve)
    (hK : Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.crossing.2)) (fun x => x.crossing.1) K),
   
    Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z => K (z.1, h z))

/-! ### Measure theory (proved) -/

section Glue

variable {Ω Z A B : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]

theorem exists_markov [Nonempty B] (ν : Measure Z) (K : Z → Measure B) (hK : AEMeasurable K ν)
    (hp : ∀ᵐ z ∂ν, IsProbabilityMeasure (K z)) :
    ∃ L : Kernel Z B, IsMarkovKernel L ∧ K =ᵐ[ν] L := by
  set K0 := hK.mk K with hK0
  have hm : Measurable K0 := hK.measurable_mk
  set s := {z | K0 z univ = 1} with hs
  have hsm : MeasurableSet s :=
    (Measure.measurable_coe MeasurableSet.univ).comp hm (measurableSet_singleton 1)
  let L : Kernel Z B := ⟨fun z => if z ∈ s then K0 z else Measure.dirac (Classical.arbitrary B),
    Measurable.ite hsm hm measurable_const⟩
  refine ⟨L, ⟨fun z => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (if z ∈ s then K0 z else Measure.dirac (Classical.arbitrary B))
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  · filter_upwards [hK.ae_eq_mk, hp] with z hz hzp
    show K z = if z ∈ s then K0 z else Measure.dirac (Classical.arbitrary B)
    have h : z ∈ s := by
      show K0 z univ = 1
      have hz' : K0 z = K z := hz.symm
      rw [hz']; exact measure_univ
    rw [if_pos h]; exact hz

theorem conditional_map (M : Measure Ω) (T : Ω → Z) (hT : Measurable T) (F : Z → A) (G : Z → B)
    (hF : Measurable F) (hG : Measurable G) (R : A → Measure B → Prop)
    (h : Conditional M (fun x => F (T x)) (fun x => G (T x)) R) : Conditional (M.map T) F G R := by
  obtain ⟨K, ⟨-, -, hKm, hKp, hK⟩, hR⟩ := h
  have e : (M.map T).map F = M.map (fun x => F (T x)) := Measure.map_map hF hT
  refine ⟨K, ⟨hF.aemeasurable, hG.aemeasurable, by rw [e]; exact hKm, by rw [e]; exact hKp, ?_⟩,
    by rw [e]; exact hR⟩
  intro S U hS hU
  have h1 : (M.map T) {ω | F ω ∈ S ∧ G ω ∈ U} = M {x | F (T x) ∈ S ∧ G (T x) ∈ U} :=
    Measure.map_apply hT ((hF hS).inter (hG hU))
  have h2 : ∫⁻ ω in F ⁻¹' S, K (F ω) U ∂(M.map T)
      = ∫⁻ x in (fun x => F (T x)) ⁻¹' S, K (F (T x)) U ∂M := by
    have hk : AEMeasurable (fun ω => K (F ω) U) (M.map T) :=
      (Measure.measurable_coe hU).comp_aemeasurable
        ((show AEMeasurable K ((M.map T).map F) by rw [e]; exact hKm).comp_measurable hF)
    rw [Measure.restrict_map hT (hF hS)]
    exact lintegral_map' (hk.mono_measure (by
      rw [← Measure.restrict_map hT (hF hS)]; exact Measure.restrict_le_self)) hT.aemeasurable
  rw [h1, h2]
  exact hK S U hS hU

theorem conditional_swap (N : Measure (A × B)) (R : B → Measure A → Prop)
    (h : Conditional (N.map Prod.swap) Prod.fst Prod.snd R) : Conditional N Prod.snd Prod.fst R := by
  obtain ⟨K, ⟨-, -, hKm, hKp, hK⟩, hR⟩ := h
  have e : (N.map Prod.swap).map Prod.fst = N.map Prod.snd := by
    rw [Measure.map_map measurable_fst measurable_swap]; rfl
  rw [e] at hKm hKp hR
  refine ⟨K, ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hKm, hKp, ?_⟩, hR⟩
  intro S U hS hU
  have h1 := hK S U hS hU
  have h2 : (N.map Prod.swap) {ω | ω.1 ∈ S ∧ ω.2 ∈ U} = N {ω | ω.2 ∈ S ∧ ω.1 ∈ U} :=
    Measure.map_apply measurable_swap ((measurable_fst hS).inter (measurable_snd hU))
  have hk : AEMeasurable (fun ω : B × A => K ω.1 U) (N.map Prod.swap) :=
    (Measure.measurable_coe hU).comp_aemeasurable
      ((show AEMeasurable K ((N.map Prod.swap).map Prod.fst) by rw [e]; exact hKm).comp_measurable measurable_fst)
  have h3 : ∫⁻ ω in Prod.fst ⁻¹' S, K ω.1 U ∂(N.map Prod.swap) = ∫⁻ ω in Prod.snd ⁻¹' S, K ω.2 U ∂N := by
    rw [Measure.restrict_map measurable_swap (measurable_fst hS)]
    exact lintegral_map' (hk.mono_measure (by
      rw [← Measure.restrict_map measurable_swap (measurable_fst hS)]; exact Measure.restrict_le_self))
      measurable_swap.aemeasurable
  rw [h2, h3] at h1
  exact h1

/-- A conditional law given `(z, a)` gives, for almost every `z`, a conditional law given `a` inside the fibre of `z`. -/
theorem fibre_conditional [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B] [Nonempty B]
    (ρ : Measure (Z × A × B)) [IsFiniteMeasure ρ] (R : Z → A → Measure B → Prop)
    (h : Conditional ρ (fun w => (w.1, w.2.1)) (fun w => w.2.2) (fun y N => R y.1 y.2 N)) :
    ∀ᵐ z ∂ρ.fst, Conditional (ρ.condKernel z) Prod.fst Prod.snd (fun a N => R z a N) := by
  obtain ⟨K, ⟨-, -, hKm, hKp, hK⟩, hR⟩ := h
  have hF : Measurable fun w : Z × A × B => (w.1, w.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hG : Measurable fun w : Z × A × B => w.2.2 := measurable_snd.comp measurable_snd
  obtain ⟨L, hL, hKL⟩ := exists_markov _ K hKm hKp
  set κ1 : Kernel Z A := Kernel.fst ρ.condKernel with hκ1
  set ν := ρ.map (fun w : Z × A × B => (w.1, w.2.1)) with hνd
  have hν : ν = ρ.fst ⊗ₘ κ1 := by
    have e : (fun w : Z × A × B => (w.1, w.2.1)) = Prod.map id Prod.fst := rfl
    rw [hνd, e]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq]
  have h3 : ρ.map MeasurableEquiv.prodAssoc.symm = ν ⊗ₘ L := by
    refine Measure.ext_prod fun {S U} hS hU => ?_
    rw [Measure.map_apply (MeasurableEquiv.measurable _) (hS.prod hU), Measure.compProd_apply_prod hS hU]
    have e : MeasurableEquiv.prodAssoc.symm ⁻¹' (S ×ˢ U)
        = {w : Z × A × B | (w.1, w.2.1) ∈ S ∧ w.2.2 ∈ U} := rfl
    rw [e, hK S U hS hU]
    have e2 : ∫⁻ a in S, L a U ∂ν = ∫⁻ w in (fun w : Z × A × B => (w.1, w.2.1)) ⁻¹' S, L (w.1, w.2.1) U ∂ρ :=
      setLIntegral_map hS (L.measurable_coe hU) hF
    rw [e2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hF.aemeasurable hKL] with w hw
    rw [hw]
  have hρ : ρ = ρ.fst ⊗ₘ (κ1 ⊗ₖ L) := by
    have h4 : (ρ.fst ⊗ₘ (κ1 ⊗ₖ L)).map MeasurableEquiv.prodAssoc.symm = ρ.map MeasurableEquiv.prodAssoc.symm := by
      rw [Measure.compProd_assoc, ← hν, h3]
    have h5 := congrArg (Measure.map MeasurableEquiv.prodAssoc) h4
    rw [MeasurableEquiv.map_map_symm, MeasurableEquiv.map_map_symm] at h5
    exact h5.symm
  have hc : ρ.condKernel =ᵐ[ρ.fst] (κ1 ⊗ₖ L : Kernel Z (A × B)) := by
    exact (eq_condKernel_of_measure_eq_compProd (κ1 ⊗ₖ L) hρ).mono fun _ h => h.symm
  have hR' : ∀ᵐ y ∂(ρ.fst ⊗ₘ κ1), R y.1 y.2 (L y) := by
    rw [← hν]
    filter_upwards [hR, hKL] with y hy hy2
    rw [← hy2]; exact hy
  filter_upwards [hc, Measure.ae_ae_of_ae_compProd hR'] with z hz hz2
  set Mz : Kernel A B := L.comap (fun a => (z, a)) measurable_prodMk_left with hMz
  have : IsMarkovKernel Mz := by rw [hMz]; infer_instance
  have hJ : ρ.condKernel z = (κ1 z) ⊗ₘ Mz := by
    rw [hz]
    ext s hs
    rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
    rfl
  have hfst : (ρ.condKernel z).map Prod.fst = κ1 z := by
    rw [hJ]
    exact Measure.fst_compProd _ _
  refine ⟨fun a => Mz a, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, Mz.measurable.aemeasurable,
    Eventually.of_forall fun a => IsMarkovKernel.isProbabilityMeasure a, ?_⟩, by rw [hfst]; exact hz2⟩
  intro S U hS hU
  have h1 : (ρ.condKernel z) {ω | ω.1 ∈ S ∧ ω.2 ∈ U} = ∫⁻ a in S, Mz a U ∂(κ1 z) := by
    have e : {ω : A × B | ω.1 ∈ S ∧ ω.2 ∈ U} = S ×ˢ U := rfl
    rw [e, hJ, Measure.compProd_apply_prod hS hU]
  have h2 : ∫⁻ ω in Prod.fst ⁻¹' S, Mz ω.1 U ∂(ρ.condKernel z) = ∫⁻ a in S, Mz a U ∂(κ1 z) := by
    rw [← hfst]
    exact (setLIntegral_map hS (Mz.measurable_coe hU) measurable_fst).symm
  rw [h1, h2]

end Glue

/-! ### The statement of `rules` -/

variable (held_rules : HeldRules) (held_determines : HeldDetermines) (inner_independent : InnerIndependent)

include held_rules held_determines inner_independent

theorem rules_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) :
    let M := normalize (onSuccess (S.R δ u D))
    Conditional M (fun x => x.data) OuterTrial.crossing (fun I => I.twoRules p) ∧
    Conditional M (fun x => (x.data, x.full.1)) (fun x => x.crossing.2)
      (fun z N => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true N) ∧
    Conditional M (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z N => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false N) := by
  intro M
  have hfin : IsFiniteMeasure (onSuccess (S.R δ u D)) := by
    unfold onSuccess Source.R; infer_instance
  have hM : IsFiniteMeasure M := by
    show IsFiniteMeasure (normalize (onSuccess (S.R δ u D)))
    unfold normalize
    by_cases h : onSuccess (S.R δ u D) = 0
    · rw [h, smul_zero]; infer_instance
    · exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 (Measure.measure_univ_ne_zero.2 h))
  have hT : Measurable fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test) := comap_measurable _
  have hdata : Measurable fun x : OuterTrial => x.data := measurable_fst.comp (measurable_snd.comp hT)
  have hcr : Measurable fun x : OuterTrial => x.crossing :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT)))
  have hfull : Measurable fun x : OuterTrial => x.full :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT))))
  obtain ⟨hcross, hdet, g, hg, haeg⟩ := held_determines p P J hp hP u hu hJ δ hδ e S D
  have held (j : Bool) := held_rules p P J hp hP u hu hJ δ hδ e S D j
  -- the clause with the first path held
  have full1 : Conditional M (fun x => (x.data, x.full.1)) (fun x => x.crossing.2)
      (fun z N => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true N) := by
    obtain ⟨h, hh, hae0, hlog0⟩ := hdet false
    have hae : ∀ᵐ x ∂M, h (x.data, x.full.1) = x.crossing.1 := hae0
    have hlog : ∀ᵐ z ∂M.map (fun x => (x.data, x.full.1)), logCrossing z.1 false z.2 (h z) := hlog0
    have h0 : Conditional M (fun x => (x.data, x.crossing.1)) (fun x => x.crossing.2)
        (fun z N => z.1.crossingKernel p z.2 true N) := held false
    obtain ⟨K, ⟨-, hG, hKm, hKp, hK⟩, hR⟩ := h0
    set T := fun x : OuterTrial => (x.data, x.full.1) with hTd
    set U := fun x : OuterTrial => (x.data, x.crossing.1) with hUd
    have hTm : Measurable T := hdata.prodMk (measurable_fst.comp hfull)
    set ψ := fun z : AnnularCut × Curve => (z.1, h z) with hψd
    have hψ : Measurable ψ := measurable_fst.prodMk hh
    set φ := fun y : AnnularCut × Curve => (y.1, g y) with hφd
    have hφ : Measurable φ := measurable_fst.prodMk hg
    have hTU : ∀ᵐ x ∂M, T x = φ (U x) ∧ U x = ψ (T x) := by
      filter_upwards [hae, haeg] with x hx hxg
      refine ⟨?_, ?_⟩
      · show (x.data, x.full.1) = (x.data, g (x.data, x.crossing.1))
        rw [hxg]
      · show (x.data, x.crossing.1) = (x.data, h (x.data, x.full.1))
        rw [hx]
    have hmap : (M.map T).map ψ = M.map U := by
      rw [Measure.map_map hψ hTm]
      exact Measure.map_congr (hTU.mono fun x hx => hx.2.symm)
    rw [← hmap] at hKm hKp hR
    refine ⟨fun z => K (ψ z), ⟨hTm.aemeasurable, hG, hKm.comp_measurable hψ,
      ae_of_ae_map hψ.aemeasurable hKp, ?_⟩, ?_⟩
    · intro A B hA hB
      have h1 : M {x | T x ∈ A ∧ x.crossing.2 ∈ B} = M {x | U x ∈ φ ⁻¹' A ∧ x.crossing.2 ∈ B} := by
        refine measure_congr (hTU.mono fun x hx => ?_)
        show (T x ∈ A ∧ x.crossing.2 ∈ B) = (φ (U x) ∈ A ∧ x.crossing.2 ∈ B)
        rw [← hx.1]
      have hset : (T ⁻¹' A : Set OuterTrial) =ᵐ[M] (U ⁻¹' (φ ⁻¹' A) : Set OuterTrial) := by
        refine hTU.mono fun x hx => ?_
        show (T x ∈ A) = (φ (U x) ∈ A)
        rw [← hx.1]
      rw [h1, hK _ B (hφ hA) hB, Measure.restrict_congr_set hset]
      refine lintegral_congr_ae (ae_restrict_of_ae (hTU.mono fun x hx => ?_))
      show K (U x) B = K (ψ (T x)) B
      rw [← hx.2]
    · filter_upwards [hlog, ae_of_ae_map hψ.aemeasurable hR] with z hz hz2
      exact ⟨h z, hz, hz2⟩
  -- the clause with the second path held
  have full2 : Conditional M (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z N => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false N) := by
    obtain ⟨h, hh, hae0, hlog0⟩ := hdet true
    have hae : ∀ᵐ x ∂M, h (x.data, x.full.2) = x.crossing.2 := hae0
    have hlog : ∀ᵐ z ∂M.map (fun x => (x.data, x.full.2)), logCrossing z.1 true z.2 (h z) := hlog0
    have h0 : Conditional M (fun x => (x.data, x.crossing.2)) (fun x => x.crossing.1)
        (fun z N => z.1.crossingKernel p z.2 false N) := held true
    obtain ⟨K, hK, hR⟩ := h0
    have hTm : Measurable fun x : OuterTrial => (x.data, x.full.2) := hdata.prodMk (measurable_snd.comp hfull)
    set ψ := fun z : AnnularCut × Curve => (z.1, h z) with hψd
    have hψ : Measurable ψ := measurable_fst.prodMk hh
    have hmap : (M.map (fun x => (x.data, x.full.2))).map ψ = M.map (fun x => (x.data, x.crossing.2)) := by
      rw [Measure.map_map hψ hTm]
      refine Measure.map_congr (hae.mono fun x hx => ?_)
      show (x.data, h (x.data, x.full.2)) = (x.data, x.crossing.2)
      rw [hx]
    rw [← hmap] at hR
    refine ⟨fun z => K (ψ z), inner_independent p P J hp hP u hu hJ δ hδ e S D h hh hae K hK, ?_⟩
    filter_upwards [hlog, ae_of_ae_map hψ.aemeasurable hR] with z hz hz2
    exact ⟨h z, hz, hz2⟩
  refine ⟨?_, full1, full2⟩
  -- the two rules, by disintegration over the data
  set ρ : Measure (AnnularCut × DirectedPair) := M.map (fun x => (x.data, x.crossing)) with hρd
  have hpm : Measurable fun x : OuterTrial => (x.data, x.crossing) := hdata.prodMk hcr
  have hfst : ρ.fst = M.map (fun x => x.data) := by
    rw [Measure.fst, hρd, Measure.map_map measurable_fst hpm]; rfl
  refine ⟨fun I => ρ.condKernel I, ⟨hdata.aemeasurable, hcr.aemeasurable, ρ.condKernel.measurable.aemeasurable,
    Eventually.of_forall fun I => IsMarkovKernel.isProbabilityMeasure I, ?_⟩, ?_⟩
  · intro A B hA hB
    have h1 : M {x | x.data ∈ A ∧ x.crossing ∈ B} = ρ (A ×ˢ B) := by
      rw [hρd, Measure.map_apply hpm (hA.prod hB)]; rfl
    rw [h1, ← Measure.setLIntegral_condKernel_eq_measure_prod hA hB, hfst]
    exact setLIntegral_map hA (ρ.condKernel.measurable_coe hB) hdata
  rw [← hfst]
  -- first rule
  have r1 : ∀ᵐ I ∂ρ.fst, Conditional (ρ.condKernel I) Prod.fst Prod.snd (fun A N => I.crossingKernel p A true N) := by
    refine fibre_conditional ρ (fun I A N => I.crossingKernel p A true N) ?_
    exact conditional_map M _ hpm (fun w => (w.1, w.2.1)) (fun w => w.2.2)
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd) _
      (held false)
  -- second rule, on the swapped pair
  set ρs : Measure (AnnularCut × Curve × Curve) := ρ.map (Prod.map id Prod.swap) with hρs
  have hsm : Measurable (Prod.map id Prod.swap : AnnularCut × Curve × Curve → AnnularCut × Curve × Curve) :=
    measurable_id.prodMap measurable_swap
  have hsfst : ρs.fst = ρ.fst := by
    rw [Measure.fst, hρs, Measure.map_map measurable_fst hsm]; rfl
  have r2 : ∀ᵐ I ∂ρs.fst, Conditional (ρs.condKernel I) Prod.fst Prod.snd (fun A N => I.crossingKernel p A false N) := by
    refine fibre_conditional ρs (fun I A N => I.crossingKernel p A false N) ?_
    have e : ρs = M.map (fun x => (x.data, x.crossing.swap)) := by
      rw [hρs, hρd, Measure.map_map hsm hpm]; rfl
    rw [e]
    exact conditional_map M _ (hdata.prodMk (measurable_swap.comp hcr)) (fun w => (w.1, w.2.1)) (fun w => w.2.2)
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd) _
      (held true)
  have hsw : ρs.condKernel =ᵐ[ρ.fst] ρ.condKernel.map Prod.swap := by
    have e : ρs = ρ.fst ⊗ₘ (ρ.condKernel.map Prod.swap) := by
      rw [hρs, Measure.compProd_map measurable_swap, ρ.disintegrate ρ.condKernel]
    have : IsMarkovKernel (ρ.condKernel.map Prod.swap) := Kernel.IsMarkovKernel.map _ measurable_swap
    have h1 := eq_condKernel_of_measure_eq_compProd (ρ := ρs) (ρ.condKernel.map Prod.swap) (by rw [hsfst]; exact e)
    rw [hsfst] at h1
    exact h1.mono fun _ h => h.symm
  have hc : ∀ᵐ I ∂ρ.fst, ∀ᵐ c ∂ρ.condKernel I, I.crossing c := by
    refine Measure.ae_ae_of_ae_compProd (p := fun z : AnnularCut × DirectedPair => z.1.crossing z.2) ?_
    rw [ρ.disintegrate ρ.condKernel]
    exact hcross
  rw [hsfst] at r2
  filter_upwards [r1, r2, hsw, hc] with I h1 h2 h3 h4
  refine ⟨IsMarkovKernel.isProbabilityMeasure I, h4, h1, conditional_swap _ _ ?_⟩
  have e : (ρ.condKernel I).map Prod.swap = ρs.condKernel I := by
    rw [h3, Kernel.map_apply _ measurable_swap]
  rw [e]
  exact h2

/-- The piece `rules` from its three parts. -/
theorem rules_of : Rules :=
  fun p P J hp hP u hu hJ δ hδ e S D => rules_of_pieces p P J held_rules held_determines inner_independent hp hP u hu hJ δ hδ e S D

end IGBlueprint.E3
end
