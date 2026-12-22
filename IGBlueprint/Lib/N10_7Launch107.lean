import IGBlueprint.Lib.N10_7Past
import IGBlueprint.Lib.N10_7OutwardDefs
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N8_2FoldRead

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # The launch law of the first piece of the far leg (node 10.7, `launch107`). -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib

section Transport

variable {Ω X X' Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X']
  [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Ω} {F : Ω → X} {G : Ω → Y}
  {K : X → Measure Y}

/-- The conditioning data may be replaced by data carrying the same information. -/
theorem given_change107 (h : Given μ F G K) {Ψ : X → X'} {Φ : X' → X} (hΨ : Measurable Ψ)
    (hΦ : Measurable Φ) {F' : Ω → X'} (hF' : F' =ᵐ[μ] fun ω => Ψ (F ω))
    (hback : ∀ᵐ ω ∂μ, Φ (F' ω) = F ω) : Given μ F' G (fun x => K (Φ x)) := by
  obtain ⟨hF, hG, hK, hp, hrect⟩ := h
  have hF'm : AEMeasurable F' μ := (hΨ.comp_aemeasurable hF).congr hF'.symm
  have hmap : (μ.map F').map Φ = μ.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hF'm]
    exact Measure.map_congr hback
  have hK' : AEMeasurable K ((μ.map F').map Φ) := by rw [hmap]; exact hK
  refine ⟨hF'm, hG, hK'.comp_measurable hΦ, ?_, fun A B hA hB => ?_⟩
  · have : ∀ᵐ x ∂(μ.map F').map Φ, IsProbabilityMeasure (K x) := by rw [hmap]; exact hp
    exact ae_of_ae_map hΦ.aemeasurable this
  · have hΨ' : ∀ᵐ ω ∂μ, F' ω ∈ A ↔ F ω ∈ Ψ ⁻¹' A := by
      filter_upwards [hF'] with ω hω
      rw [hω]; rfl
    have hset : μ {ω | F' ω ∈ A ∧ G ω ∈ B} = μ {ω | F ω ∈ Ψ ⁻¹' A ∧ G ω ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hΨ'] with ω hω
      exact propext (and_congr_left' hω)
    have hres : μ.restrict (F' ⁻¹' A) = μ.restrict (F ⁻¹' (Ψ ⁻¹' A)) := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [hΨ'] with ω hω
      exact propext hω
    rw [hset, hrect _ B (hΨ hA) hB, hres]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hback] with ω hω
    rw [hω]

/-- The second variable and the kernel may be changed on null sets. -/
theorem given_congr107 (h : Given μ F G K) {G' : Ω → Y} (hG : G' =ᵐ[μ] G) {K' : X → Measure Y}
    (hK : K' =ᵐ[μ.map F] K) : Given μ F G' K' := by
  refine ⟨h.1, h.2.1.congr hG.symm, h.2.2.1.congr hK.symm, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.2.2.2.1, hK] with x hx e
    rw [e]; exact hx
  · have hset : μ {ω | F ω ∈ A ∧ G' ω ∈ B} = μ {ω | F ω ∈ A ∧ G ω ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hG] with ω hω
      exact propext (show F ω ∈ A ∧ G' ω ∈ B ↔ F ω ∈ A ∧ G ω ∈ B by rw [hω])
    rw [hset, h.2.2.2.2 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map h.1 hK] with ω hω
    rw [hω]

/-- A function of both variables has the conditional law obtained by pushing the kernel. -/
theorem given_push107 [IsFiniteMeasure μ] [Nonempty Y] (h : Given μ F G K) {g : X × Y → Z}
    (hg : Measurable g) :
    Given μ F (fun ω => g (F ω, G ω)) (fun x => (K x).map fun y => g (x, y)) := by
  obtain ⟨κ, hκ, hκK, hFG⟩ := N1_1.map_pair_eq_compProd h
  have hF := h.1
  have hG := h.2.1
  have hgx : ∀ x, Measurable fun y => g (x, y) := fun x => hg.comp measurable_prodMk_left
  set L : X → Measure Z := fun x => (κ x).map fun y => g (x, y) with hL
  have hLm : Measurable L := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have : (fun x => L x B) = fun x => κ x (Prod.mk x ⁻¹' (g ⁻¹' B)) := by
      funext x
      exact Measure.map_apply (hgx x) hB
    rw [this]
    exact Kernel.measurable_kernel_prodMk_left (hg hB)
  have hLK : ∀ᵐ x ∂μ.map F, L x = (K x).map fun y => g (x, y) := by
    filter_upwards [hκK] with x hx
    rw [hL]; dsimp only; rw [hx]
  refine ⟨hF, hg.comp_aemeasurable (hF.prodMk hG), hLm.aemeasurable.congr hLK, ?_,
    fun A B hA hB => ?_⟩
  · filter_upwards [hκK, h.2.2.2.1] with x hx hp
    rw [← hx] at hp ⊢
    exact (Measure.isProbabilityMeasure_map_iff (hgx x).aemeasurable).2 hp
  · have hS : MeasurableSet {q : X × Y | q.1 ∈ A ∧ g q ∈ B} := (measurable_fst hA).inter (hg hB)
    have h1 : μ {ω | F ω ∈ A ∧ g (F ω, G ω) ∈ B}
        = ((μ.map F) ⊗ₘ κ) {q : X × Y | q.1 ∈ A ∧ g q ∈ B} := by
      rw [← hFG, Measure.map_apply_of_aemeasurable (hF.prodMk hG) hS]
      rfl
    have h2 : ∀ x, κ x (Prod.mk x ⁻¹' {q : X × Y | q.1 ∈ A ∧ g q ∈ B})
        = A.indicator (fun x => L x B) x := by
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        change _ = (κ x).map (fun y => g (x, y)) B
        rw [Measure.map_apply (hgx x) hB]
        congr 1; ext y; simp [hx]
      · rw [indicator_of_notMem hx]
        have : Prod.mk x ⁻¹' {q : X × Y | q.1 ∈ A ∧ g q ∈ B} = ∅ := by ext y; simp [hx]
        rw [this, measure_empty]
    rw [h1, Measure.compProd_apply hS]
    simp_rw [h2]
    have hLB : Measurable fun x => L x B := (Measure.measurable_coe hB).comp hLm
    rw [lintegral_indicator hA, Measure.restrict_map_of_aemeasurable hF hA,
      lintegral_map' (f := fun x => L x B) hLB.aemeasurable
        (hF.mono_measure Measure.restrict_le_self)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (s := F ⁻¹' A) (ae_of_ae_map hF hLK)] with ω hω
    exact congrArg (fun m : Measure Z => m B) hω

/-- A measurable property which holds for the kernel holds for the pair. -/
theorem given_ae107 [IsFiniteMeasure μ] [Nonempty Y] (h : Given μ F G K) {R : Set (X × Y)}
    (hR : MeasurableSet R) (hae : ∀ᵐ ω ∂μ, ∀ᵐ y ∂K (F ω), (F ω, y) ∈ R) :
    ∀ᵐ ω ∂μ, (F ω, G ω) ∈ R := by
  obtain ⟨κ, hκ, hκK, hFG⟩ := N1_1.map_pair_eq_compProd h
  have hF := h.1
  have hG := h.2.1
  have hm : MeasurableSet {x | ∀ᵐ y ∂κ x, (x, y) ∈ R} := by
    have : {x | ∀ᵐ y ∂κ x, (x, y) ∈ R} = {x | κ x (Prod.mk x ⁻¹' Rᶜ) = 0} := by
      ext x
      exact ae_iff
    rw [this]
    exact Kernel.measurable_kernel_prodMk_left hR.compl (measurableSet_singleton 0)
  have h1 : ∀ᵐ x ∂μ.map F, ∀ᵐ y ∂κ x, (x, y) ∈ R := by
    rw [ae_map_iff hF hm]
    filter_upwards [hae, ae_of_ae_map hF hκK] with ω hω hκ'
    rw [hκ']; exact hω
  have h2 : ∀ᵐ q ∂(μ.map F ⊗ₘ κ), q ∈ R := (Measure.ae_compProd_iff hR).2 h1
  rw [← hFG] at h2
  exact ae_of_ae_map (hF.prodMk hG) h2

end Transport

theorem measurable_optionElim107 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {d : β → α}
    (hd : Measurable d) : Measurable fun p : Option α × β => p.1.elim (d p.2) id := by
  intro B hB
  have h1 : MeasurableSet ({none} : Set (Option α)) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  have h2 : MeasurableSet (some '' B) :=
    MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨B, hB, rfl⟩)
  have e : (fun p : Option α × β => p.1.elim (d p.2) id) ⁻¹' B
      = (Prod.fst ⁻¹' {none} ∩ (d ∘ Prod.snd) ⁻¹' B) ∪ Prod.fst ⁻¹' (some '' B) := by
    ext ⟨o, b⟩
    cases o <;> simp
  rw [e]
  exact ((measurable_fst h1).inter ((hd.comp measurable_snd) hB)).union (measurable_fst h2)

/-- The sampled stage over the field of a ready word has the stage law. -/
theorem map_sample107 {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    (w.field k).map (fun h => sampleStage (k, w, h)) = stageLaw k w := by
  have hm := N7_4.measurable_sampleStage_field N7_3Base.sampler_sampleStage k w
  rw [← N15_6.coupled_fst hk.1 hw.1,
    ← N7_4.coupled_eq_map_sampleStage hk hw N7_3Base.sampler_sampleStage,
    Measure.map_map measurable_fst hm]
  rfl

/-- The chord of a ready word, written over its field with a Borel version of the path. -/
theorem chordal_field107 {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    (w.field k).map (fun h => Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, h))))
      = chordal k w := by
  have hm : Measurable fun h => sampleStage (k, w, h) :=
    measurable_fst.comp (N7_4.measurable_sampleStage_field N7_3Base.sampler_sampleStage k w)
  have hgood : ∀ᵐ a ∂stageLaw k w, a ∈ PathMeasurable.good := by
    have hS : IsStageLaw k w (stageLaw k w) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
    obtain ⟨e, X, ⟨-, -, hae⟩, hXa, hlaw⟩ := hS
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ PathMeasurable.good) hXa
      PathMeasurable.measurableSet_good]
    filter_upwards [hae] with ω h
    exact PathMeasurable.good_of_generated h.2
  have e : Stage.path =ᵐ[stageLaw k w] fun a => Curve.ofRaw (PathMeasurable.raw a) := by
    filter_upwards [hgood] with a ha
    exact PathMeasurable.path_eq_raw ha
  unfold chordal
  rw [Measure.map_congr e, ← map_sample107 hk hw,
    Measure.map_map PathMeasurable.measurable_path' hm]
  rfl

/-- A simple curve from `0` comes after the constant curve at `0` as itself. -/
theorem after_const107 {c : Curve} (hc : c.Simple) (h0 : c.start = pt 0) :
    c.after (Curve.const (pt 0)) = c := by
  have hpart : c.part 0 0 = Curve.const (pt 0) := by
    show Curve.ofFun (fun s => c.run (0 + (0 - 0) * s)) = Curve.ofFun (fun _ => pt 0)
    congr 1
    funext s
    rw [show (0 : ℝ) + (0 - 0) * s = 0 by ring]
    exact h0
  have hex : ∃ d : Curve, ∃ t ∈ unitInterval, c.part 0 t = Curve.const (pt 0) ∧ c.part t 1 = d :=
    ⟨_, 0, unitInterval.zero_mem, hpart, rfl⟩
  obtain ⟨t, ht, h1, h2⟩ := Classical.epsilon_spec hex
  unfold Curve.after
  rw [← h2]
  have hf := congrArg Curve.finish h1
  rw [N1_1J.part_finish, N7_4.curve_finish_const] at hf
  have ht0 : t = 0 := hc ht unitInterval.zero_mem (hf.trans h0.symm)
  rw [ht0]
  exact N1_1.part_zero_one c

theorem launch107 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid)
    (r : SideRun) (d : ℝ) (h : Input107 k s e u r d) (hd : 0 < e.displacement r.u)
    (T : TailPlan) (i : Leg) (hi : i.away e) (hn : i.2 = 0) :
    Given (r.law.restrict {h | r.stochastic h i}) (fun h => T.past r e i h)
        (fun h => (r.stage h i).path) (fun p => chordal r.k (word107 i p)) ∧
      ∀ᵐ h ∂r.law, r.stochastic h i →
        r.activeOut h i e = (r.stage h i).path.map (T.chart r e i h) := by
  have hk' : ordinary r.k := h.1.symm ▸ hk
  have hvalid := input_wall_valid h
  have hM : Middle r.M := h.2.2.2.2.2.2.1
  obtain ⟨-, -, hgood, hfresh1, hfresh2, -⟩ :=
    N7_3.n7_3_strict r.k r.s (r.u.inSide r.disk) hk' hvalid
  haveI := input_law_isProbability hk h
  obtain ⟨b, n⟩ := i
  obtain rfl : n = 0 := hn
  have hsimple_side : ∀ t : Side, t.sign ∈ t.ray := N7_3OnePass.sign_mem_ray
  -- the data before the launch and the field of the launch
  set pre : HField → Option (ℕ → Rec107) × (ℕ → Rec107) := fun f => r.pre (b, 0) f with hpre
  set h0 : HField → HField := fun f => (r.here f (b, 0)).h with hh0
  set w0 : Option (ℕ → Rec107) × (ℕ → Rec107) → Word := fun p => (p.2 0).2.1 with hw0
  have hw0m : Measurable w0 :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
  have hstep : Given r.law pre h0 (fun p => (w0 p).field r.k) := by
    cases b with
    | false =>
      have h1 := hfresh1.1 0
      have hu0 : {f : HField | ((upPass r.k r.s (r.u.inSide r.disk) f).cursor 0).done = false}
          = univ := eq_univ_of_forall fun _ => rfl
      rw [hu0, Measure.restrict_univ] at h1
      have h2 := given_change107 (μ := r.law) h1
        (Ψ := fun x => ((none : Option (ℕ → Rec107)), x.2.1))
        (Φ := fun p : Option (ℕ → Rec107) × (ℕ → Rec107) => ((), p.2, (p.2 0).2.1))
        (measurable_const.prodMk (measurable_fst.comp measurable_snd))
        (measurable_const.prodMk (measurable_snd.prodMk hw0m))
        (F' := pre) (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      exact h2
    | true =>
      have h1 := hfresh2.1 0
      have hu0 : {f : HField |
          ((upPass r.k r.s (r.u.inSide r.disk) f).down.cursor 0).done = false} = univ :=
        eq_univ_of_forall fun _ => rfl
      rw [hu0, Measure.restrict_univ] at h1
      have h2 := given_change107 (μ := r.law) h1
        (Ψ := fun x => (some x.1, x.2.1))
        (Φ := fun p : Option (ℕ → Rec107) × (ℕ → Rec107) =>
          (p.1.elim (fun _ => p.2 0) id, p.2, (p.2 0).2.1))
        ((measurable_some107.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
        ((measurable_optionElim107 (d := fun q : ℕ → Rec107 => fun _ => q 0)
          (measurable_pi_iff.2 fun _ => measurable_pi_apply 0)).prodMk
          (measurable_snd.prodMk hw0m))
        (F' := pre) (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      exact h2
  -- the walk is good, so the launch is used
  have hgoodpass : ∀ᵐ f ∂r.law, (r.pass f (b, 0)).terminates := by
    refine Filter.Eventually.mono hgood fun f hf => ?_
    cases b with
    | false => exact hf.1.1
    | true => exact hf.2.1.1
  set R : Set (Option (ℕ → Rec107) × (ℕ → Rec107)) := {p | (w0 p).ready} with hR
  have hRm : MeasurableSet R := hw0m N7_3Base.measurableSet_word_ready
  have hS : {f | r.stochastic f (b, 0)} =ᵐ[r.law] pre ⁻¹' R := by
    filter_upwards [hgoodpass] with f hf
    refine propext (show r.used f (b, 0) ∧ (r.here f (b, 0)).w.ready ↔ (r.here f (b, 0)).w.ready
      from and_iff_right ?_)
    show 0 < (r.pass f (b, 0)).length
    refine Nat.pos_of_ne_zero fun h0' => ?_
    have hmem : (r.pass f (b, 0)).length ∈ {n | ((r.pass f (b, 0)).cursor n).done = true} :=
      Nat.sInf_mem hf
    rw [h0'] at hmem
    exact Bool.false_ne_true hmem
  -- regularity of the launched stage
  have hsidep : ∀ f, (r.pass f (b, 0)).side = if b then r.s.opp else r.s := fun f => by
    cases b <;> rfl
  have hword : ∀ᵐ f ∂r.law, N7_3Base.PassWordOK r.k (if b then r.s.opp else r.s) (w0 (pre f)) := by
    filter_upwards [hgood] with f hf
    cases b with
    | false => exact N7_3Base.passWord_ok hk' r.s hvalid
    | true =>
      exact N7_3Base.passWord_ok hk' r.s.opp (N7_2Algebra.Wall.valid_flip hf.1.2.2.2.2.2.2.1.1)
  obtain ⟨GoodReg, hGm, hGsub, hGae⟩ :=
    N7_3ActiveStep.exists_measurable_regular_set hk' (if b then r.s.opp else r.s)
  have hreg : ∀ᵐ f ∂r.law, (w0 (pre f), h0 f) ∈ GoodReg := by
    have hRm' : MeasurableSet {q : (Option (ℕ → Rec107) × (ℕ → Rec107)) × HField |
        (w0 q.1, q.2) ∈ GoodReg} :=
      ((hw0m.comp measurable_fst).prodMk measurable_snd) hGm
    exact given_ae107 hstep hRm' (hword.mono fun f hf => hGae hf)
  -- the path
  set g : (Option (ℕ → Rec107) × (ℕ → Rec107)) × HField → Curve :=
    fun q => Curve.ofRaw (PathMeasurable.raw (sampleStage (r.k, w0 q.1, q.2))) with hg
  have hgm : Measurable g :=
    PathMeasurable.measurable_path'.comp (N7_3Base.sampler_sampleStage.1.comp
      (measurable_const.prodMk ((hw0m.comp measurable_fst).prodMk measurable_snd)))
  set μS := r.law.restrict {f | r.stochastic f (b, 0)} with hμS
  have hμS' : μS = r.law.restrict (pre ⁻¹' R) := Measure.restrict_congr_set hS
  have hstepS : Given μS pre h0 (fun p => (w0 p).field r.k) := by
    rw [hμS']
    exact N7_3OnePass.given_restrict_preimage hstep hRm
  have hpreR : ∀ᵐ f ∂μS, pre f ∈ R := by
    rw [hμS']
    exact ae_restrict_mem₀ (hstep.1.nullMeasurable hRm)
  have hpush := given_push107 hstepS hgm
  have hpath : ∀ᵐ f ∂μS, (r.stage f (b, 0)).path = g (pre f, h0 f) := by
    have h1 : ∀ᵐ f ∂μS, (w0 (pre f), h0 f) ∈ GoodReg := ae_restrict_of_ae hreg
    filter_upwards [h1, hpreR] with f hf hfR
    have hgen := (hGsub hf hfR).1
    exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)
  have hker : (fun p => chordal r.k (w0 p)) =ᵐ[μS.map pre]
      fun p => ((w0 p).field r.k).map fun y => g (p, y) := by
    have h1 : ∀ᵐ p ∂μS.map pre, p ∈ R := (ae_map_iff hstepS.1 hRm).2 hpreR
    filter_upwards [h1] with p hp
    exact (chordal_field107 hk' hp).symm
  have hG : Given μS pre (fun f => (r.stage f (b, 0)).path) (fun p => chordal r.k (w0 p)) :=
    given_congr107 hpush hpath hker
  -- change the conditioning data to the past
  have hdisjM : Disjoint r.M.trace r.s.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxr, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have h1 : pt 0 = realPt x := hM.1.1.symm.trans htz
      exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have h1 : pole = realPt x := hM.1.2.1.symm.trans htz
        exact OnePoint.coe_ne_infty _ h1.symm
      · have hhalf : realPt x ∈ half := htz ▸ hM.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        obtain ⟨w, hw, hwx⟩ := hhalf
        have hw' : w = (x : ℂ) := OnePoint.coe_injective hwx
        have h0 : 0 < w.im := hw
        rw [hw', Complex.ofReal_im] at h0
        exact absurd h0 (lt_irrefl _)
  have hdisk : Measurable r.disk.chart :=
    measurable_chart107 (hsimple_side r.s)
      (N7_3Pocket.full_ray_pocket (s := r.s) hM.2.1 hM.1 hdisjM).1
  have hex : Measurable exchange := by
    haveI : BorelSpace Sph := ⟨rfl⟩
    exact N17_2Rev.continuous_exchange.measurable
  set chartFn : Option (ℕ → Rec107) × (ℕ → Rec107) → SphereMap := fun p =>
    if b then cut107 (fun z => r.disk.chart (N7_3Pocket.fillChart
        (N7_3Pocket.wallChartAt r.s.opp r.s.opp.sign
          (arc107 (p.1.elim (fun _ => p.2 0) id))) (exchange z)))
    else cut107 r.disk.chart with hchartFn
  have hchm : Measurable chartFn := by
    cases b with
    | false =>
      simp only [hchartFn, Bool.false_eq_true, if_false]
      exact measurable_const
    | true =>
      simp only [hchartFn, if_true]
      have hA : Measurable fun p : Option (ℕ → Rec107) × (ℕ → Rec107) =>
          N7_3Pocket.wallChartAt r.s.opp r.s.opp.sign
            (arc107 (p.1.elim (fun _ => p.2 0) id)) :=
        (N7_3Pocket.measurable_wallChartAt _ _).comp (measurable_arc107.comp
          (measurable_optionElim107 (d := fun q : ℕ → Rec107 => fun _ => q 0)
            (measurable_pi_iff.2 fun _ => measurable_pi_apply 0)))
      have hC : Measurable fun q : N3_2.BankMap =>
          cut107 (fun z => r.disk.chart (N7_3Pocket.fillChart q (exchange z))) :=
        measurable_cut107 fun z _ => hdisk.comp (N7_3Pocket.measurable_fillChart_joint.comp
          (measurable_id.prodMk measurable_const))
      exact hC.comp hA
  have hchart : ∀ᵐ f ∂r.law, T.chart r e (b, 0) f = chartFn (pre f) := by
    filter_upwards [hgood] with f hf
    have hT : T.chart r e (b, 0) f = cut107 (r.frame f (b, 0)) := by
      unfold TailPlan.chart
      simp only [if_pos hi]
      rfl
    rw [hT]
    cases b with
    | false => rfl
    | true =>
      have hspec : N9_8.ispec (r.up f).arc r.s.opp.sign (r.up f).retained :=
        (N7_3Pocket.full_ray_pocket (s := r.s.opp) hf.1.2.2.1 hf.1.2.1 hf.1.2.2.2.1).1
      have hret : ∀ w, (r.up f).retained.chart w = N7_3Pocket.fillChart
          (N7_3Pocket.wallChartAt r.s.opp r.s.opp.sign (r.up f).arc) w := fun w => by
        by_cases hw : w ∈ closure half
        · exact (N7_3Pocket.wallChartAt_spec (hsimple_side _) hspec hw).symm
        · rw [hspec.2.2.2.1 w hw]
          unfold N7_3Pocket.fillChart
          rw [dif_neg hw]
      show cut107 (fun z => r.disk.chart ((r.up f).retained.chart (exchange z))) =
        cut107 (fun z => r.disk.chart (N7_3Pocket.fillChart
          (N7_3Pocket.wallChartAt r.s.opp r.s.opp.sign (r.up f).arc) (exchange z)))
      simp only [hret]
  have hpast : ∀ f, T.past r e (b, 0) f
      = (pre f, Curve.const (pt 0), T.chart r e (b, 0) f, ((0 : ℝ), (0 : ℝ))) := fun f => by
    unfold TailPlan.past TailPlan.gaps
    simp only [if_pos hi]
    rfl
  refine ⟨?_, ?_⟩
  · have h1 := given_change107 (μ := μS) hG
      (Ψ := fun p => (p, Curve.const (pt 0), chartFn p, ((0 : ℝ), (0 : ℝ))))
      (Φ := fun q : Past107 => q.1)
      (measurable_id.prodMk (measurable_const.prodMk (hchm.prodMk measurable_const)))
      measurable_fst (F' := fun f => T.past r e (b, 0) f)
      (by
        filter_upwards [ae_restrict_of_ae (s := {f | r.stochastic f (b, 0)}) hchart] with f hf
        rw [hpast, hf])
      (Eventually.of_forall fun f => by rw [hpast])
    exact h1
  · filter_upwards [hreg] with f hf hst
    have hrdy : (w0 (pre f)).ready := hst.2
    have hG' := hGsub hf hrdy
    have hgen : (r.stage f (b, 0)).generated := hG'.1
    have hsim : (r.stage f (b, 0)).path.Simple := hG'.2.2.2.1
    have hstart : (r.stage f (b, 0)).path.start = pt 0 := N4_3Start.path_start hgen
    have htr := N7_4.stage_path_trace_sub_closure_half hgen
    set c0 : Cursor := (r.pass f (b, 0)).cursor 0 with hc0
    have hcid : c0.chart = id := rfl
    have hcpast : c0.past = Curve.const (pt 0) := rfl
    have hcdone : c0.done = false := rfl
    have hcw : c0.w.ready := hst.2
    have hk0 : (r.pass f (b, 0)).k = r.k := by cases b <;> rfl
    have hnext : ((r.pass f (b, 0)).cursor 1).past = (r.stage f (b, 0)).path := by
      have h1 : (r.pass f (b, 0)).cursor 1
          = c0.step (r.pass f (b, 0)).k (r.pass f (b, 0)).side := rfl
      have h2 : ((r.pass f (b, 0)).cursor 1).past
          = c0.past.join ((r.stage f (b, 0)).path.map c0.chart) := by
        rw [h1, hk0]
        unfold Cursor.step Cursor.activeStep
        rw [if_neg (by rw [hcdone]; exact Bool.false_ne_true), if_pos hcw]
        dsimp only
        split_ifs <;> rfl
      rw [h2, hcid, hcpast, N7_3Base.curve_map_id]
      exact N7_3Geometry.const_join_eq hstart
    have hpiece : r.piece f (b, 0) = (r.stage f (b, 0)).path.map (r.frame f (b, 0)) := by
      show ((((r.pass f (b, 0)).cursor 1).past).after c0.past).map (r.frame f (b, 0)) = _
      rw [hnext, hcpast, after_const107 hsim hstart]
    have hT : T.chart r e (b, 0) f = cut107 (r.frame f (b, 0)) := by
      unfold TailPlan.chart
      simp only [if_pos hi]
      rfl
    unfold SideRun.activeOut
    rw [if_pos hi, hpiece, hT]
    refine N8_2FoldRead.map_congr_trace htr fun z hz => ?_
    exact (if_pos hz).symm

end IGBlueprint.Lib.N10_7
