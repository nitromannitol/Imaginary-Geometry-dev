import IGBlueprint.Lib.N78_1FinRot
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.KoebeChartUnique
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N77_4Swap
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N27_1PrefixState

/-! Node 78.1: `trial_events` from `trial_measurable`. From `81.2/EndsBeforePole.lean` of the other group (l. 1363 to the end), text and names unchanged, over
the common words. New: `trialEvents`. -/

/-! `EndsBeforePole` (81.2, def at Root81_2.lean l.1428, same words as in `PiecesE3`) for the experiments of 78.1,
from the named part `TrialMeasurable`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### A measurable reader -/

theorem reader {Ω Z Y C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace C] [StandardBorelSpace C]
    (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → Z) (k : Ω → Y) (hf : Measurable f) (hk : Measurable k)
    (e : Z → C) (he : Measurable e) (hei : Function.Injective e)
    (N : Set Ω) (hN : ∀ᵐ ω ∂ν, ω ∈ N) (hfib : ∀ ω ∈ N, ∀ ω' ∈ N, f ω = f ω' → k ω = k ω') :
    ∃ h : Z → Y, Measurable h ∧ (∀ᵐ ω ∂ν, h (f ω) = k ω) ∧
      ∀ q : Z → Y → Prop, (∀ ω ∈ N, q (f ω) (k ω)) → ∀ᵐ z ∂ν.map f, q z (h z) := by
  classical
  obtain ⟨N', hN'm, hsub, hN'0⟩ : ∃ N' : Set Ω, MeasurableSet N' ∧ N' ⊆ N ∧ ν N'ᶜ = 0 := by
    refine ⟨(toMeasurable ν Nᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl, fun ω hω => ?_, ?_⟩
    · by_contra h
      exact hω (subset_toMeasurable _ _ h)
    · rw [compl_compl, measure_toMeasurable]
      exact ae_iff.1 hN
  obtain ⟨tΩ, hbΩ, hpΩ⟩ := StandardBorelSpace.polish (α := Ω)
  obtain ⟨tC, hbC, hpC⟩ := StandardBorelSpace.polish (α := C)
  obtain ⟨tY, hbY, hpY⟩ := StandardBorelSpace.polish (α := Y)
  have hF : Measurable fun ω => (e (f ω), k ω) := (he.comp hf).prodMk hk
  have key : ∃ K : ℕ → Set Ω, (∀ n, K n ⊆ N') ∧ (∀ n, MeasurableSet (K n)) ∧
      (∀ n : ℕ, ν N' < ν (K n) + ((n : ℝ≥0∞)+1)⁻¹) ∧
      ∀ (n : ℕ) (C0 : Set Y), IsClosed C0 → IsCompact ((fun ω => e (f ω)) '' (K n ∩ k ⁻¹' C0)) := by
    obtain ⟨t', hle, hcont, hpol⟩ := hF.exists_continuous
    have hbor : @borel Ω t' = @borel Ω tΩ := MeasureTheory.borel_eq_borel_of_le hpol hpΩ hle
    have hms : ‹MeasurableSpace Ω› = @borel Ω t' := hbΩ.measurable_eq.trans hbor.symm
    let := t'
    have := hpol
    have : BorelSpace Ω := ⟨hms⟩
    have hex : ∀ n : ℕ, ∃ K, K ⊆ N' ∧ IsCompact K ∧ ν N' < ν K + ((n : ℝ≥0∞)+1)⁻¹ := fun n =>
      hN'm.exists_isCompact_lt_add (measure_ne_top _ _)
        (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩))
    choose K hKN hKc hKm using hex
    refine ⟨K, hKN, fun n => (hKc n).isClosed.measurableSet, hKm, fun n C0 hC0 => ?_⟩
    have h1 : IsClosed (k ⁻¹' C0) := hC0.preimage (continuous_snd.comp hcont)
    exact ((hKc n).inter_right h1).image (continuous_fst.comp hcont)
  obtain ⟨K, hKN, hKm, hKν, hKc⟩ := key
  set L : Set Ω := ⋃ n, K n with hL
  have hLN : L ⊆ N' := iUnion_subset hKN
  have hLm : MeasurableSet L := MeasurableSet.iUnion hKm
  have hdiff : ν (N' \ L) = 0 := by
    have hle : ∀ n : ℕ, ν (N' \ L) ≤ ((n : ℝ≥0∞)+1)⁻¹ := by
      intro n
      calc ν (N' \ L) ≤ ν (N' \ K n) := measure_mono (diff_subset_diff_right (subset_iUnion K n))
        _ = ν N' - ν (K n) := measure_diff (hKN n) (hKm n).nullMeasurableSet (measure_ne_top _ _)
        _ ≤ ((n : ℝ≥0∞)+1)⁻¹ := tsub_le_iff_left.2 (hKν n).le
    have ht : Tendsto (fun n : ℕ => (((n+1 : ℕ)) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine le_antisymm (ge_of_tendsto' ht fun n => ?_) bot_le
    rw [Nat.cast_add, Nat.cast_one]
    exact hle n
  have haeL : ∀ᵐ ω ∂ν, ω ∈ L := by
    rw [ae_iff]
    refine measure_mono_null (t := N'ᶜ ∪ (N' \ L)) (fun ω hω => ?_) (measure_union_null hN'0 hdiff)
    by_cases h : ω ∈ N'
    · exact Or.inr ⟨h, hω⟩
    · exact Or.inl h
  set g : Ω → C := fun ω => e (f ω) with hg
  set S : Set C := g '' L with hS
  have hSm : MeasurableSet S := by
    rw [hS, hL, image_iUnion]
    refine MeasurableSet.iUnion fun n => ?_
    have h1 := hKc n univ isClosed_univ
    rw [preimage_univ, inter_univ] at h1
    exact h1.isClosed.measurableSet
  set H : C → Y := fun c => if h : c ∈ S then k (Classical.choose h) else Classical.arbitrary Y with hH
  have hHS : ∀ ω ∈ L, H (g ω) = k ω := by
    intro ω hω
    have h : g ω ∈ S := mem_image_of_mem g hω
    have h1 := Classical.choose_spec h
    simp only [hH, dif_pos h]
    exact hfib _ (hsub (hLN h1.1)) ω (hsub (hLN hω)) (hei h1.2)
  have hHm : Measurable H := by
    refine measurable_of_isClosed fun C0 hC0 => ?_
    have hset : H ⁻¹' C0 = (⋃ n, g '' (K n ∩ k ⁻¹' C0)) ∪ (if Classical.arbitrary Y ∈ C0 then Sᶜ else ∅) := by
      ext c
      by_cases hc : c ∈ S
      · have hif : c ∉ (if Classical.arbitrary Y ∈ C0 then Sᶜ else (∅ : Set C)) := by
          split_ifs
          · exact fun h => h hc
          · exact notMem_empty _
        rw [mem_union, or_iff_left hif, mem_preimage, mem_iUnion]
        constructor
        · intro h
          obtain ⟨ω, hω, rfl⟩ := hc
          rw [hHS ω hω] at h
          obtain ⟨n, hn⟩ := mem_iUnion.1 hω
          exact ⟨n, ω, ⟨hn, h⟩, rfl⟩
        · rintro ⟨n, ω, ⟨hn, h⟩, rfl⟩
          rw [hHS ω (mem_iUnion_of_mem n hn)]
          exact h
      · have h1 : c ∉ ⋃ n, g '' (K n ∩ k ⁻¹' C0) := by
          intro h
          obtain ⟨n, ω, ⟨hn, -⟩, rfl⟩ := mem_iUnion.1 h
          exact hc (mem_image_of_mem g (mem_iUnion_of_mem n hn))
        have h2 : H c = Classical.arbitrary Y := by simp only [hH, dif_neg hc]
        rw [mem_union, or_iff_right h1, mem_preimage, h2]
        split_ifs with h3
        · exact iff_of_true h3 hc
        · exact iff_of_false h3 (notMem_empty _)
    rw [hset]
    refine MeasurableSet.union (MeasurableSet.iUnion fun n => (hKc n C0 hC0).isClosed.measurableSet) ?_
    split_ifs
    · exact hSm.compl
    · exact MeasurableSet.empty
  refine ⟨H ∘ e, hHm.comp he, ?_, fun q hq => ?_⟩
  · filter_upwards [haeL] with ω hω
    exact hHS ω hω
  · have h1 : ∀ᵐ z ∂ν.map f, e z ∈ S := by
      refine (ae_map_iff hf.aemeasurable (he hSm)).2 ?_
      filter_upwards [haeL] with ω hω
      exact mem_image_of_mem g hω
    filter_upwards [h1] with z hz
    obtain ⟨ω, hω, hz'⟩ := hz
    have hfz : f ω = z := hei hz'
    rw [← hfz]
    show q (f ω) (H (g ω))
    rw [hHS ω hω]
    exact hq ω (hsub (hLN hω))

/-! ### The cut in a standard Borel space -/

abbrev CutCode := (DirectedPair × (Bool → ℝ × ℝ) × (ℕ → (ℝ × ℝ) × Bool) × (Bool → ℤ) × (Bool → ℂ) ×
  (Bool → ℂ × ℝ)) × Curve × ℝ × ℝ × ℝ × ℝ

def markCode (l : Marks) : ℕ → (ℝ × ℝ) × Bool := fun i => ((l[i]?).getD (0,0), (l[i]?).isSome)

def encodeCut (I : AnnularCut) : CutCode :=
  ((I.outer.paths, I.outer.receiverEnds, markCode I.outer.jumps, I.outer.offsets, I.outer.seeds, I.outer.spots),
    I.stub, I.time, I.modulus, I.driver, I.force)

theorem measurable_optionCode : Measurable fun o : Option (ℝ × ℝ) => (o.getD (0,0), o.isSome) := by
  have hsome : ∀ A : Set (ℝ × ℝ), MeasurableSet A → MeasurableSet (some '' A : Set (Option (ℝ × ℝ))) :=
    fun A hA => MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)
  have hnone : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  refine Measurable.prodMk (fun A hA => ?_) (measurable_to_countable' fun b => ?_)
  · have : (fun o : Option (ℝ × ℝ) => o.getD (0,0)) ⁻¹' A =
        some '' A ∪ (if ((0,0) : ℝ × ℝ) ∈ A then {none} else ∅) := by
      ext o
      cases o <;> split_ifs <;> simp_all
    rw [this]
    refine (hsome A hA).union ?_
    split_ifs
    exacts [hnone, MeasurableSet.empty]
  · cases b
    · have : (Option.isSome : Option (ℝ × ℝ) → Bool) ⁻¹' {false} = {none} := by
        ext o; cases o <;> simp
      rw [this]; exact hnone
    · have : (Option.isSome : Option (ℝ × ℝ) → Bool) ⁻¹' {true} = {none}ᶜ := by
        ext o; cases o <;> simp
      rw [this]; exact hnone.compl

theorem measurable_markCode : Measurable markCode := by
  have h : Measurable fun l : Marks => fun i : ℕ => l[i]? := comap_measurable _
  exact measurable_pi_iff.2 fun i => measurable_optionCode.comp ((measurable_pi_apply i).comp h)

theorem markCode_injective : Function.Injective markCode := by
  intro l l' h
  refine List.ext_getElem? fun i => ?_
  have hi := congrFun h i
  simp only [markCode, Prod.mk.injEq] at hi
  rcases h1 : l[i]? with _ | a <;> rcases h2 : l'[i]? with _ | b <;> simp_all

theorem measurable_encodeCut : Measurable encodeCut := by
  have hI : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) :=
    comap_measurable _
  have hM : Measurable fun M : OuterObservation => (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots) :=
    comap_measurable _
  have ho := hM.comp hI.fst
  exact (ho.fst.prodMk (ho.snd.fst.prodMk ((measurable_markCode.comp ho.snd.snd.fst).prodMk
    ho.snd.snd.snd))).prodMk hI.snd

theorem encodeCut_injective : Function.Injective encodeCut := by
  rintro ⟨⟨a, b, c, d, f, g⟩, s, t, m, dr, fo⟩ ⟨⟨a', b', c', d', f', g'⟩, s', t', m', dr', fo'⟩ h
  simp only [encodeCut, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, h3, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain rfl := markCode_injective h3
  rfl

/-- The first clause of `trial_measurable` (E3m of `PiecesE3`), with `Observed` for the two measurability clauses. -/
def TrialMeasurable : Prop := ∀ (p : PairParameters) (P J : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ u : ℝ, SingleTips P u → J = P → ∀ (e : Exp) (S : Source p J e) (δ : Decor), Observed p P u δ → ∀ D : ℝ,
    AEMeasurable (S.trial δ u D) S.μ

/-! ### From the source to the law, without measurability of the event -/

/-- An a.e. statement which depends on the sample only through a standard Borel readout holds under the law of the
sample. The set where it holds need not be measurable. -/
theorem ae_map_code {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → X) (hT : AEMeasurable T μ)
    (rd : X → Y) (hrd : Measurable rd) (q : Y → Prop) (h : ∀ᵐ ω ∂μ, q (rd (T ω))) :
    ∀ᵐ x ∂μ.map T, q (rd x) := by
  set f : Ω → Y := rd ∘ hT.mk T with hf
  have hfm : Measurable f := hrd.comp hT.measurable_mk
  have hae : ∀ᵐ ω ∂μ, q (f ω) := by
    filter_upwards [h, hT.ae_eq_mk] with ω hω he
    show q (rd (hT.mk T ω))
    rwa [← he]
  obtain ⟨g, -, -, hq⟩ := reader (C := Y) (Y := Unit) μ f (fun _ => ()) hfm measurable_const id measurable_id
    Function.injective_id {ω | q (f ω)} hae (fun _ _ _ _ _ => rfl)
  have h1 : ∀ᵐ z ∂μ.map f, q z := hq (fun z _ => q z) (fun _ hω => hω)
  have h2 : μ.map f = (μ.map T).map rd := by
    rw [Measure.map_congr hT.ae_eq_mk, Measure.map_map hrd hT.measurable_mk]
  rw [h2] at h1
  exact ae_of_ae_map hrd.aemeasurable h1

/-- Everything of a trial but the field, in a standard Borel space. -/
def trialCode (x : OuterTrial) : CutCode × CutCode × DirectedPair × DirectedPair × DirectedPair × Bool :=
  (encodeCut x.data, encodeCut ⟨x.observation, x.data.stub, 0, 0, 0, 0⟩, x.auxiliary, x.crossing, x.full, x.test)

theorem measurable_trialCode : Measurable trialCode := by
  have h : Measurable fun T : OuterTrial =>
      (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
  have hobs : Measurable fun T : OuterTrial => T.observation := h.fst
  have hdata : Measurable fun T : OuterTrial => T.data := h.snd.fst
  have haux : Measurable fun T : OuterTrial => T.auxiliary := h.snd.snd.fst
  have hcr : Measurable fun T : OuterTrial => T.crossing := h.snd.snd.snd.fst
  have hfull : Measurable fun T : OuterTrial => T.full := h.snd.snd.snd.snd.fst
  have htest : Measurable fun T : OuterTrial => T.test := h.snd.snd.snd.snd.snd.snd
  have hstub : Measurable fun T : OuterTrial => T.data.stub := by
    have hI : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) :=
      comap_measurable _
    exact hI.snd.fst.comp hdata
  have hcut : Measurable fun T : OuterTrial => (⟨T.observation, T.data.stub, 0, 0, 0, 0⟩ : AnnularCut) := by
    refine measurable_comap_iff.2 ?_
    exact hobs.prodMk (hstub.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_const))))
  exact (measurable_encodeCut.comp hdata).prodMk ((measurable_encodeCut.comp hcut).prodMk
    (haux.prodMk (hcr.prodMk (hfull.prodMk htest))))

/-- Trials with the same code differ in the field only. -/
theorem trialCode_eq {x y : OuterTrial} (h : trialCode x = trialCode y) :
    (x.success ↔ y.success) ∧ x.test = y.test ∧ x.observation = y.observation ∧ x.data = y.data ∧
      x.crossing = y.crossing := by
  obtain ⟨o, d, a, c, f, φ, t⟩ := x
  obtain ⟨o', d', a', c', f', φ', t'⟩ := y
  simp only [trialCode, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl, rfl, rfl, rfl⟩ := h
  obtain rfl := encodeCut_injective h1
  obtain rfl : o = o' := congrArg AnnularCut.outer (encodeCut_injective h2)
  exact ⟨Iff.rfl, rfl, rfl, rfl, rfl⟩

/-! ### `EndsBeforePole` for the experiments of 78.1 -/

variable {p : PairParameters} {P J : Measure DirectedPair} {e : Exp}

/-- On the source: the bit is success, and a set bit gives the order of the two times. -/
theorem source_ends (u : ℝ) (hJ : J = P) (δ : Decor) (hδ : Observed p P u δ) (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, ((S.trial δ u D ω).test = true ↔ (S.trial δ u D ω).success) ∧
      ((S.trial δ u D ω).test = true →
        (S.trial δ u D ω).observation.paths.1.firstTime
            {((S.trial δ u D ω).crossing.1.map ((S.trial δ u D ω).data.logPoint ∘ value)).finish} <
          (S.trial δ u D ω).observation.paths.1.firstTime {pole}) := by
  filter_upwards [hδ.good J hJ _ S] with ω hgood
  have ht : (S.trial δ u D ω).test = true ↔ Succeeds e δ u D (S.X ω) (S.Γ ω) := trial_test _ _ _ _ _ _
  have hsp := fun h : Succeeds e δ u D (S.X ω) (S.Γ ω) =>
    trial_success_spec δ u D _ _ (S.U ω) (hgood h.1).1 h
  refine ⟨⟨fun h => (hsp (ht.1 h)).1, fun h => ?_⟩, fun h => (hsp (ht.1 h)).2.2⟩
  rw [ht]
  by_contra hn
  have hbad : S.trial δ u D ω = badTrial e δ (S.X ω) (S.Γ ω) := by
    unfold Source.trial trialMap; rw [dif_neg hn]
  rw [hbad] at h
  exact lt_irrefl (0 : ℝ) h.2.1.2.2.2.1

/-- `EndsBeforePole` (81.2) for every experiment of 78.1. -/
theorem endsBeforePole (htm : TrialMeasurable) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P)
    (δ : Decor) (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) : EndsBeforePole (S.R δ u D) := by
  have hT : AEMeasurable (S.trial δ u D) S.μ := htm p P J hp hP u hu hJ e S δ hδ D
  have hlaw : ∀ᵐ x ∂S.μ.map (S.trial δ u D), x.test = true →
      x.observation.paths.1.firstTime {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
        x.observation.paths.1.firstTime {pole} := by
    have h := ae_map_code S.μ (S.trial δ u D) hT trialCode measurable_trialCode
      (fun y => ∀ x : OuterTrial, trialCode x = y → x.test = true →
        x.observation.paths.1.firstTime {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
          x.observation.paths.1.firstTime {pole}) (by
        filter_upwards [source_ends u hJ δ hδ S D] with ω hω x hx hxt
        obtain ⟨-, h1, h2, h3, h4⟩ := trialCode_eq hx
        rw [h2, h3, h4]
        exact hω.2 (h1 ▸ hxt))
    filter_upwards [h] with x hx
    exact hx x rfl
  have htest : MeasurableSet {x : OuterTrial | x.test = true} := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  unfold EndsBeforePole onSuccess Source.R
  exact (ae_restrict_iff' htest).2 hlaw

/-- The first event of `trial_events` (E3). -/
theorem success_nullMeasurable (htm : TrialMeasurable) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P)
    (δ : Decor) (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) :
    NullMeasurableSet {x : OuterTrial | x.success} (S.R δ u D) := by
  have hT : AEMeasurable (S.trial δ u D) S.μ := htm p P J hp hP u hu hJ e S δ hδ D
  have h := ae_map_code S.μ (S.trial δ u D) hT trialCode measurable_trialCode
    (fun y => ∀ x : OuterTrial, trialCode x = y → (x.test = true ↔ x.success)) (by
      filter_upwards [source_ends u hJ δ hδ S D] with ω hω x hx
      obtain ⟨h0, h1, -⟩ := trialCode_eq hx
      rw [h0, h1]
      exact hω.1)
  have htest : MeasurableSet {x : OuterTrial | x.test = true} := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  unfold Source.R
  refine htest.nullMeasurableSet.congr ?_
  filter_upwards [h] with x hx
  exact propext (hx x rfl)

/-- The second event of `trial_events` (E3). -/
theorem ends_nullMeasurable (htm : TrialMeasurable) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P)
    (δ : Decor) (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) :
    NullMeasurableSet {x : OuterTrial | x.observation.paths.1.firstTime
          {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
        x.observation.paths.1.firstTime {pole}} (onSuccess (S.R δ u D)) := by
  refine MeasurableSet.univ.nullMeasurableSet.congr ?_
  filter_upwards [endsBeforePole htm hp hP u hu hJ δ hδ e S D] with x hx
  exact (propext (iff_of_true trivial hx))

/-- `trial_events` of `PiecesE3`, its words with the one named part added. -/
theorem trial_events_of (htm : TrialMeasurable) (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : Observed p P u δ) (D : ℝ) :
    NullMeasurableSet {x : OuterTrial | x.success} (S.R δ u D) ∧
      NullMeasurableSet {x : OuterTrial | x.observation.paths.1.firstTime
          {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
        x.observation.paths.1.firstTime {pole}} (onSuccess (S.R δ u D)) :=
  ⟨success_nullMeasurable htm hp hP u hu hJ δ hδ e S D, ends_nullMeasurable htm hp hP u hu hJ δ hδ e S D⟩

/-- The piece `trial_events` from the piece `trial_measurable`. -/
theorem trialEvents (h : TrialMeas) : TrialEvents := fun p P J hp hP u hu hJ e S δ hδ D =>
  trial_events_of (fun p P J hp hP u hu hJ e S δ hδ D => h p P J hp hP u hu hJ e S δ hδ.measurable hδ.field_measurable D)
    p P J hp hP u hu hJ e S δ hδ D

end IGBlueprint.E3
