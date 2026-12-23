import IGBlueprint.Lib.N79_1Select
import IGBlueprint.Laws

/-!
# Node 79.1: one Borel version of the grown cut, for each sequence of trial laws

`growth_select`: the grown cut of the field is a Borel function `Ψ` of the cut and the first lines, and
on the trials `Ψ` of the data and the crossing lines is a Borel function `F` of what is observed.  No
measurability of the set of good cuts is used.  The words are abstract: `C` are the cuts, `D` the line
pairs, `ν c` the field law of `c`, `e c` the experiment, `U c` the grown cut, `Q` a Borel description
of growth with witnesses in `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Select

/-- The projection of a Borel set is null measurable. -/
theorem nullMeasurableSet_proj {X Y W : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace W]
    [StandardBorelSpace W] {Q : Set ((X × Y) × W)} (hQ : MeasurableSet Q)
    (μ : Measure X) [IsFiniteMeasure μ] :
    NullMeasurableSet {x | ∃ y w, ((x, y), w) ∈ Q} μ := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have : {x | ∃ y w, ((x, y), w) ∈ Q} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨_, w, _⟩ => isEmptyElim w
    rw [this]
    exact nullMeasurableSet_empty
  set Q' : Set ((X × (Y × W)) × Unit) := (fun p => ((p.1.1, p.1.2.1), p.1.2.2)) ⁻¹' Q with hQ'
  have hm : MeasurableSet Q' :=
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_fst.snd.snd) hQ
  obtain ⟨G, hG, hsel⟩ := exists_select hm fun _ : Unit => μ
  have hB : MeasurableSet {x | ((x, (G x).1), (G x).2) ∈ Q} :=
    ((measurable_id.prodMk hG.fst).prodMk hG.snd) hQ
  refine hB.nullMeasurableSet.congr ?_
  filter_upwards [hsel ()] with x hx
  refine propext ⟨fun h => ⟨_, _, h⟩, fun ⟨y, w, h⟩ => ?_⟩
  obtain ⟨_, h'⟩ := hx ⟨(y, w), (), h⟩
  exact h'

/-- The law of the pair of a disintegration is the composition with a Markov kernel. -/
theorem map_pair_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hF : Measurable F) (hG : Measurable G) (h : Given P F G K) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ := by
  classical
  obtain ⟨-, -, hK, hprob, hrect⟩ := h
  set K' := hK.mk K with hK'
  have hK'm : Measurable K' := hK.measurable_mk
  set S : Set X := {x | K' x univ = 1} with hS
  have hSm : MeasurableSet S :=
    (Measure.measurable_coe MeasurableSet.univ).comp hK'm (measurableSet_singleton 1)
  set y0 : Y := Classical.arbitrary Y
  let κ : Kernel X Y :=
    ⟨S.piecewise K' fun _ => Measure.dirac y0, hK'm.piecewise hSm measurable_const⟩
  have hκ : IsMarkovKernel κ := by
    refine ⟨fun x => ⟨?_⟩⟩
    change (S.piecewise K' (fun _ => Measure.dirac y0) x) univ = 1
    by_cases hx : x ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact hx
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact measure_univ
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hprob, hK.ae_eq_mk] with x hx he
    have : x ∈ S := by
      change K' x univ = 1
      rw [show K' x = K x from he.symm]
      exact hx.measure_univ
    change S.piecewise K' (fun _ => Measure.dirac y0) x = K x
    exact (piecewise_eq_of_mem _ _ _ this).trans he.symm
  refine ⟨κ, hκ, hae, ?_⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (κ.measurable_coe hB) hF]
  rw [show (fun ω => (F ω, G ω)) ⁻¹' A ×ˢ B = {ω | F ω ∈ A ∧ G ω ∈ B} from rfl, hrect A B hA hB]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_of_ae_map hF.aemeasurable hae] with ω hω
  rw [hω]

/-- **One Borel version of growth for countably many trial laws.** -/
theorem growth_select {ι : Type*} {Ω C D : Type} {Z W : Type*} [Countable ι] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace W] [StandardBorelSpace W]
    {H : C → Type*} [∀ c, MeasurableSpace (H c)] (ν : ∀ c, Measure (H c))
    (e : ∀ c, H c → D) (U : ∀ c, H c → C) (ok : C → D → Prop) (good : C → Prop)
    {Q : Set (((C × D) × C) × W)} (hQ : MeasurableSet Q)
    -- the field
    (he : ∀ c, good c → IsFiniteMeasure (ν c) ∧ AEMeasurable (e c) (ν c))
    (hok : ∀ c, good c → NullMeasurableSet {A | ok c A} ((ν c).map (e c)))
    (hpos : ∀ c, good c → (ν c).map (e c) {A | ok c A} ≠ 0)
    (complete : ∀ c, good c → ∀ᵐ h ∂ν c, ok c (e c h) → ∃ w, (((c, e c h), U c h), w) ∈ Q)
    (unique : ∀ c, good c → ∀ᵐ h ∂ν c, ok c (e c h) →
      ∀ J w, (((c, e c h), J), w) ∈ Q → J = U c h)
    -- the trials
    (P : ι → Measure Ω) [∀ i, IsFiniteMeasure (P i)] (data : Ω → C) (cross : Ω → D) (obs : Ω → Z)
    (hdata : Measurable data) (hcross : Measurable cross) (hobs : Measurable obs)
    (hgood : ∀ i, ∀ᵐ c ∂(P i).map data, good c)
    (K : ι → C → Measure D) (hgiven : ∀ i, Given (P i) data cross (K i))
    (hK : ∀ i, ∀ᵐ c ∂(P i).map data,
      K i c = ((ν c).map (e c) {A | ok c A})⁻¹ • ((ν c).map (e c)).restrict {A | ok c A})
    -- the grown cut is determined by what is observed
    (dom trial : Ω → Prop) (hdom : MeasurableSet {x | dom x})
    (htrial : ∀ i, ∀ᵐ x ∂P i, dom x → trial x)
    (same : ∀ x x', trial x → trial x' → obs x = obs x' → ∀ J J' w w',
      (((data x, cross x), J), w) ∈ Q → (((data x', cross x'), J'), w') ∈ Q → J = J') :
    ∃ (Ψ : C × D → C) (F : Z → C), Measurable Ψ ∧ Measurable F ∧ ∀ i,
      (∀ᵐ x ∂P i, ∀ᵐ h ∂ν (data x), ok (data x) (e (data x) h) →
        U (data x) h = Ψ (data x, e (data x) h)) ∧
      (∀ᵐ x ∂P i, dom x → Ψ (data x, cross x) = F (obs x) ∧
        ∃ w, (((data x, cross x), Ψ (data x, cross x)), w) ∈ Q) := by
  have hpair : Measurable fun x => (data x, cross x) := hdata.prodMk hcross
  obtain ⟨Ψ, hΨ, hsel⟩ := exists_select hQ fun i => (P i).map fun x => (data x, cross x)
  have main : ∀ i,
      (∀ᵐ x ∂P i, ∀ᵐ h ∂ν (data x), ok (data x) (e (data x) h) →
        U (data x) h = Ψ (data x, e (data x) h)) ∧
      ∀ᵐ x ∂P i, ∃ w, (((data x, cross x), Ψ (data x, cross x)), w) ∈ Q := by
    intro i
    obtain ⟨κ, hκ, hκK, hlaw⟩ := map_pair_of_given hdata hcross (hgiven i)
    have hsel' := hsel i
    rw [hlaw] at hsel'
    have hS := Measure.ae_ae_of_ae_compProd hsel'
    constructor
    · refine ae_of_ae_map (p := fun c => ∀ᵐ h ∂ν c, ok c (e c h) → U c h = Ψ (c, e c h))
        hdata.aemeasurable ?_
      filter_upwards [hgood i, hS, hκK, hK i] with c hc hSc hκc hKc
      obtain ⟨hfin, hem⟩ := he c hc
      rw [hκc, hKc] at hSc
      replace hSc := ae_of_ae_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hSc
      rw [ae_restrict_iff'₀ (hok c hc)] at hSc
      filter_upwards [ae_of_ae_map hem hSc, complete c hc, unique c hc] with h hS1 hc1 hu hokh
      obtain ⟨w, hw⟩ := hc1 hokh
      obtain ⟨w', hw'⟩ := hS1 hokh ⟨_, w, hw⟩
      exact (hu hokh _ w' hw').symm
    · have hne : ∀ᵐ z ∂(P i).map (fun x => (data x, cross x)), ∃ y w, ((z, y), w) ∈ Q := by
        rw [hlaw]
        have hnm := nullMeasurableSet_proj hQ (((P i).map data) ⊗ₘ κ)
        have hin : ∀ᵐ c ∂(P i).map data, ∀ᵐ A ∂κ c, ∃ y w, (((c, A), y), w) ∈ Q := by
          filter_upwards [hgood i, hκK, hK i] with c hc hκc hKc
          obtain ⟨hfin, hem⟩ := he c hc
          rw [hκc, hKc]
          refine Measure.ae_smul_measure ?_ _
          rw [ae_restrict_iff'₀ (hok c hc)]
          have hsecm : MeasurableSet {p : (D × C) × W | (((c, p.1.1), p.1.2), p.2) ∈ Q} :=
            (((measurable_const.prodMk measurable_fst.fst).prodMk measurable_fst.snd).prodMk
              measurable_snd) hQ
          have hsec : NullMeasurableSet {A | ∃ y w, (((c, A), y), w) ∈ Q} ((ν c).map (e c)) :=
            nullMeasurableSet_proj (X := D) (Y := C) (W := W) hsecm _
          have h1 : ∀ᵐ h ∂ν c, ok c (e c h) → ∃ y w, (((c, e c h), y), w) ∈ Q :=
            (complete c hc).mono fun h hh hokh => ⟨_, hh hokh⟩
          have hnm2 : NullMeasurableSet {A | ok c A → ∃ y w, (((c, A), y), w) ∈ Q}
              ((ν c).map (e c)) := by
            refine ((hok c hc).compl.union hsec).congr (Eventually.of_forall fun A => ?_)
            exact propext (imp_iff_not_or (a := ok c A)).symm
          have e1 := hnm2.toMeasurable_ae_eq
          have h2 : ∀ᵐ h ∂ν c,
              e c h ∈ toMeasurable ((ν c).map (e c))
                {A | ok c A → ∃ y w, (((c, A), y), w) ∈ Q} := by
            filter_upwards [h1, ae_of_ae_map hem e1.mem_iff] with h a b
            exact b.2 a
          have h3 := (ae_map_iff hem (measurableSet_toMeasurable _ _)).2 h2
          filter_upwards [h3, e1.mem_iff] with A a b
          exact b.1 a
        have e1 := hnm.toMeasurable_ae_eq
        have h2 : ∀ᵐ z ∂((P i).map data) ⊗ₘ κ,
            z ∈ toMeasurable (((P i).map data) ⊗ₘ κ) {x | ∃ y w, ((x, y), w) ∈ Q} := by
          rw [Measure.ae_compProd_iff (p := fun z => z ∈ toMeasurable (((P i).map data) ⊗ₘ κ)
            {x | ∃ y w, ((x, y), w) ∈ Q}) (measurableSet_toMeasurable _ _)]
          filter_upwards [hin, Measure.ae_ae_of_ae_compProd e1.mem_iff] with c a b
          filter_upwards [a, b] with A a' b'
          exact b'.2 a'
        filter_upwards [h2, e1.mem_iff] with z a b
        exact b.1 a
      have h := ae_of_ae_map hpair.aemeasurable ((hsel i).and hne)
      exact h.mono fun x hx => hx.1 hx.2
  set good' : Ω → Prop := fun x =>
    trial x ∧ ∃ w, (((data x, cross x), Ψ (data x, cross x)), w) ∈ Q with hgood'
  obtain ⟨F, hF, hfac⟩ := exists_factor (π := obs) (g := fun x => Ψ (data x, cross x)) hobs
    (hΨ.comp hpair) good'
    (fun x x' hx hx' ho => by
      obtain ⟨w, hw⟩ := hx.2
      obtain ⟨w', hw'⟩ := hx'.2
      exact same x x' hx.1 hx'.1 ho _ _ w w' hw hw')
    (fun i => (P i).restrict {x | dom x})
    (fun i => (ae_restrict_iff' hdom).2 (by
      filter_upwards [htrial i, (main i).2] with x a b hx using ⟨a hx, b⟩))
  refine ⟨Ψ, F, hΨ, hF, fun i => ⟨(main i).1, ?_⟩⟩
  filter_upwards [(ae_restrict_iff' hdom).1 (hfac i), (main i).2] with x a b hx
  exact ⟨(a hx).symm, b⟩

end IGBlueprint.Lib.N79_1Select
