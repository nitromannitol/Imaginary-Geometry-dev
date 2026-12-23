import IGBlueprint.Lib.N37_4FinSys
import IGBlueprint.Lib.StrongMarkovLive

/-!
# Node 37.4: the pieces of BankStep, TipStep and SealStep

`traced`: in every nest at the root of the view, the path which is read from the field in the coordinates of the view is an initial
part of the response. `charted`: a chart with valid heights in which the path is traced.

The pieces, each a `def … : Prop` which stands alone:
* `InheritStep`: a law with the Green form of `B`, a harmonic mean and a chart as above has the boundary graph with inherited data.
* `BankMean`: the heights along the two banks of a face. `BankPath`: the path from the opening of a face, in the view along its banks.
* `TipKernel`: the field given a stopped part with a free tip, and the view at the tip. `TipPath`: heights and path in a view at the tip.
`bankStep_from`, `tipStep_from`: the steps from these pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-! ### The path in a view -/

/-- **The path of the field in the view is an initial part of the response**, in each nest at the root. The map `G` is any version of the
graph of the opening with two adjacent forces, so that nothing is asked of the law of the whole field in the coordinates of the view. -/
def traced {C : Window} (v : SlitView) (p : Seed) (φ l r : ℝ) (L : ℂ → ℂ) (α : ℂ → ℝ) (a : Curve) (J : Measure (Reply C)) : Prop :=
  ∀ N : Nest, N.valid → N.outer.flat ⊆ v.I → ∀ G, atOpening N p.q (Word.adjacent l r) G →
    ∀ᵐ x ∂J, a.join ((G (restrictField N.middle.inside (v.field p φ L α x.2))).map v.f) ∈ x.1.initial

/-- The heights of the mean `M` along the banks of the view. -/
def bankHeights {C : Window} (v : SlitView) (p : Seed) (φ l r : ℝ) (L : ℂ → ℂ) (α : ℂ → ℝ) (M : Fld C) : Prop :=
  v.lifts L α ∧ RootData.valid ⟨p.q, l, r, v.I⟩ (hvalue (v.field p φ L α M))

/-- A chart of the view with valid heights in which the path is traced. -/
def charted {C : Window} (v : SlitView) (p : Seed) (φ l r : ℝ) (a : Curve) (M : Fld C) (J : Measure (Reply C)) : Prop :=
  ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p φ l r L α M ∧ traced v p φ l r L α a J

/-- The left and the right weight on the banks of a face. -/
def wl (p : Seed) (θ : Fin 2 → ℝ) : ℝ := (p.r - (θ 1 - θ 0) * p.σ) / lam p.q - 2
def wr (p : Seed) (θ : Fin 2 → ℝ) : ℝ := (θ 1 - θ 0) * p.σ / lam p.q - 2

/-! ### The pieces -/

/-- **From a chart to the boundary graph with inherited data.** -/
def InheritStep : Prop := ∀ {C : Window} (B : Window) (v : SlitView) (p : Seed) (φ l r : ℝ) (a : Curve) (M : Fld C) (J : Measure (Reply C)),
  IsProbabilityMeasure J → LQGMetric.ZBAdmissible C → B ≤ C → Greenian B → v.valid B → a.finish = v.f (pt 0) → HarmonicDist M (points B) →
    GreenGiven J ⊥ Prod.snd (fun _ => M) (fun _ => points B) → charted v p φ l r a M J → v.inherited B p φ l r a M J

/-- **The heights along the banks of a face.** -/
def BankMean : Prop := AeLaw fun p U θ a J => ∀ d : SlitFace, d.valid p U a → ¬ insideCompactly d.C U → ∀ M : Fld d.C, MeanIn d.C J M →
  ∀ v : SlitView, v.followsBanks d U a → ∃ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p (θ 1) (wl p θ) (wr p θ) L α M

/-- **The path from the opening of a face.** -/
def BankPath : Prop := AeLaw fun p U θ a J => ∀ d : SlitFace, d.valid p U a → ¬ insideCompactly d.C U →
  J {y | Enters U y.1 d.C} ≠ 0 → ∀ M : Fld d.C, MeanIn d.C J M → ∀ v : SlitView, v.followsBanks d U a →
    ∀ (L : ℂ → ℂ) (α : ℂ → ℝ), bankHeights v p (θ 1) (wl p θ) (wr p θ) L α M →
      traced v p (θ 1) (wl p θ) (wr p θ) L α (Curve.const (v.f (pt 0))) (arrival d.C J)

/-- The part of the ray in a face, stopped by `S`, and the law restricted to a free tip. -/
def tipPart {C : Window} (S : PrefixStop) (x : Reply C) : Curve := x.1.cut S
def tipLaw {C : Window} (S : PrefixStop) (J : Measure (Reply C)) : Measure (Reply C) := J.restrict {x | x.1.reaches S ∧ atFreeTip C (tipPart S x)}

/-- A property of the conditional law of the part and the field in a face, given a stopped part with a free tip. -/
def TipFib (R : (p : Seed) → (θ : Fin 2 → ℝ) → (C : Window) → Curve → Measure (Reply C) → Prop) : Prop :=
  AeLaw fun p U θ a J => ∀ d : SlitFace, d.valid p U a → ¬ insideCompactly d.C U → J {y | Enters U y.1 d.C} ≠ 0 →
    ∀ S : PrefixStop, S.Valid → ∀ K : Curve → Measure (Reply d.C), Given (tipLaw S (arrival d.C J)) (tipPart S) id K →
      ∀ᵐ c ∂(tipLaw S (arrival d.C J)).map (tipPart S), R p θ d.C c (K c)

/-- **The field given a stopped part, and the view at its tip.** -/
def TipKernel : Prop := TipFib fun _ _ C c J => Greenian (win (points C \ c.finiteTrace)) ∧
  (∃ M : Fld C, GreenGiven J ⊥ Prod.snd (fun _ => M) (fun _ => points (win (points C \ c.finiteTrace))) ∧
    HarmonicDist M (points (win (points C \ c.finiteTrace)))) ∧ ∃ v : SlitView, v.atTip (win (points C \ c.finiteTrace)) c

/-- **Heights and path in each view at the tip.** -/
def TipPath : Prop := TipFib fun p θ C c J => ∀ M : Fld C, GreenGiven J ⊥ Prod.snd (fun _ => M) (fun _ => points (win (points C \ c.finiteTrace))) →
  HarmonicDist M (points (win (points C \ c.finiteTrace))) → ∀ v : SlitView, v.atTip (win (points C \ c.finiteTrace)) c →
    charted v p (θ 1) 0 0 c M J

/-! ### The steps from the pieces -/

section Tools

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω] {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω}

/-- The fibre of the steps of the first group, for almost every first ray. -/
theorem ae_fibre (hFace : FaceStep) (hPass : PassStep) (hMeas : MeasStep) (hField : FieldStep) (hLocal : LocalStep) (hd : d.valid P m)
    {K : Ray → Measure (MaxPair U)} (hK : Given P d.first (fun x => (d.second x, d.h x)) K) :
    ∀ᵐ a ∂P.map d.first, ∃ (D₀ : Window → SlitFace) (G : (C : Window) → Fld C → Response), Fibre p U a D₀ (K a) G := by
  filter_upwards [ae_prob hK, hFace.fibre hd hK, hPass.fibre hd hK, hMeas d m P hd K hK, hField d m P hd K hK, hLocal d m P hd K hK]
    with a hprob h1 h2 k1 k2 k4
  obtain ⟨⟨D₀, hD⟩, -⟩ := h1.exists.choose_spec
  choose! G hG1 hG2 using k4
  exact ⟨D₀, G, hprob, hD, h2.mono fun y hy => hy D₀ hD, fun C hC => (k1 C hC).2, hG1, hG2, k2.2⟩

/-- The law of the part and the field, given a visit, is a probability. -/
theorem Fibre.prob_arrival {a : Ray} {D₀ : Window → SlitFace} {J : Measure (MaxPair U)} {G : (C : Window) → Fld C → Response}
    (F : Fibre p U a D₀ J G) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) {C : Window} (hC : Face U a C)
    (h0 : J {y | Enters U y.1 C} ≠ 0) : IsProbabilityMeasure (arrival C J) := by
  have := F.prob
  rw [F.law hr hC h0]
  have hX : Measurable fun y : MaxPair U => restrictField C y.2 := (hr C hC).comp measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff (((F.readG C hC).comp hX).prodMk hX).aemeasurable).2 inferInstance

/-- The first index in a sequence of measurable sets. -/
theorem measurable_index {X : Type} [MeasurableSpace X] {E : ℕ → Set X} (hE : ∀ i, MeasurableSet (E i)) :
    Measurable fun x => sInf {i | x ∈ E i} := by
  refine measurable_to_countable' fun n => ?_
  have e : (fun x => sInf {i | x ∈ E i}) ⁻¹' {n} =
      ((E n ∩ ⋂ i < n, (E i)ᶜ) ∪ {x | n = 0 ∧ ∀ i, x ∉ E i}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h
      by_cases hne : {i | x ∈ E i}.Nonempty
      · left
        have h1 := Nat.sInf_mem hne
        rw [h] at h1
        exact ⟨h1, fun i hi hx => absurd (Nat.sInf_le (s := {i | x ∈ E i}) hx) (by rw [h]; exact not_le.2 hi)⟩
      · right
        rw [not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty] at h
        exact ⟨h.symm, fun i hi => hne ⟨i, hi⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) ?_
        by_contra h3
        exact h2 _ (not_le.1 h3) (Nat.sInf_mem (s := {i | x ∈ E i}) ⟨n, h1⟩)
      · rw [show {i | x ∈ E i} = ∅ from eq_empty_of_forall_notMem h2, Nat.sInf_empty]
  rw [e]
  refine ((hE n).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hE i).compl)).union ?_
  by_cases hn : n = 0
  · simp only [hn, true_and]
    have : {x | ∀ i, x ∉ E i} = ⋂ i, (E i)ᶜ := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i => (hE i).compl
  · simp [hn]

theorem measurable_tipPart {C : Window} {S : PrefixStop} (hS : S.Valid) : Measurable (tipPart S : Reply C → Curve) := by
  have h1 : Measurable fun x : Reply C => x.1.pieces := measurable_pieces.comp measurable_fst
  have h2 : Measurable fun x : Reply C => sInf {i | x.1.pieces i ∈ S.live} :=
    measurable_index (E := fun i => {x : Reply C | x.1.pieces i ∈ S.live}) fun i => (measurable_pi_iff.1 h1 i) (StrongMarkov.measurableSet_live hS)
  have h3 : Measurable fun q : (ℕ → Curve) × ℕ => q.1 q.2 := measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact hS.2.1.comp (h3.comp (h1.prodMk h2))

/-- Conditional laws on a standard Borel space exist for a finite measure. -/
theorem exists_given {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (Q : Measure Y) [IsFiniteMeasure Q]
    {F : Y → X} (hF : AEMeasurable F Q) : ∃ κ : X → Measure Y, Given Q F id κ := by
  refine ⟨condDistrib id F Q, given_of_joint hF aemeasurable_id (condDistrib id F Q).measurable (fun x => inferInstance) fun A B hA hB => ?_⟩
  rw [← compProd_map_condDistrib hF aemeasurable_id, Measure.compProd_apply_prod hA hB]

theorem win_sub (C : Window) {S : Set ℂ} : win (points C \ S) ≤ C := fun _ hz => (interior_subset hz).1

end Tools

/-- The Green form of a field with a harmonic mean. -/
theorem green_of_mean {C : Window} (hC : LQGMetric.ZBAdmissible C) {J : Measure (Reply C)} [IsProbabilityMeasure J] {M : Fld C}
    (hM : HarmonicDist M (points C)) (hJ : J.map Prod.snd = gffLaw C (hvalue M)) :
    GreenGiven J ⊥ Prod.snd (fun _ => M) (fun _ => points C) := by
  obtain ⟨g, hg1, hg2⟩ := hM
  have hv : EqOn (hvalue M) g (points C) := fun z hz => N26_2.hvalue_eq C.isOpen subset_rfl hg1 hg2 hz
  have hcont : ContinuousOn (hvalue M) (points C) :=
    (show ContinuousOn g (points C) from fun z hz => (hg1 z hz).1.continuousAt.continuousWithinAt).congr hv
  have hloc : LocallyIntegrableOn (hvalue M) (points C) := hcont.locallyIntegrableOn C.isOpen.measurableSet
  have h1 : GFF J Prod.snd (hvalue M) := gff_map hloc (N25_2.gff_gffLaw hC hloc) inferInstance measurable_snd (by rw [hJ, Measure.map_id])
  have h2 : regular C (hvalue M) = M := N25_2Pin.fld_ext fun φ => by
    rw [N25_2.regular_apply hloc, hg2 φ φ.tsupport_subset]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show hvalue M z * φ z = g z * φ z
    by_cases hz : z ∈ points C
    · rw [hv hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]
  have h3 := N26_1Fin.gff_green hC hloc h1
  rwa [h2] at h3

/-- **BankStep from its pieces.** -/
theorem bankStep_from (hInh : InheritStep) (hMean : BankMean) (hPath : BankPath) (hFace : FaceStep) (hPass : PassStep) (hMeas : MeasStep)
    (hField : FieldStep) (hLocal : LocalStep) : BankStep := by
  intro p U Ω _ d m P hd K hK
  have hU : LQGMetric.ZBAdmissible U := hd.2.2.1.1.2
  filter_upwards [ae_fibre hFace hPass hMeas hField hLocal hd hK, hMean d m P hd K hK, hPath d m P hd K hK]
    with a ⟨D₀, G, F⟩ k1 k2 f hf hi h0 M hM v hv
  have hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h := fun C hC => N2_3R.measurable_restrictField hC.le
  have hC : Face U a f.C := hf.1
  have hadm : LQGMetric.ZBAdmissible f.C := InteractingSLE.GFF.zbAdmissible_mono hC.le hU
  have hpr : IsProbabilityMeasure (arrival f.C (K a)) := F.prob_arrival hr hC h0
  obtain ⟨L, α, hL⟩ := k1 f hf hi M hM v hv
  exact hInh f.C v p (d.θ 1) (wl p d.θ) (wr p d.θ) _ M _ hpr hadm le_rfl ⟨hC.nonempty, hadm⟩ hv.1 (N42_1Fin.finish_const _) hM.1
    (green_of_mean hadm hM.1 ((F.arrival_snd hr hC h0).trans hM.2)) ⟨L, α, hL, k2 f hf hi h0 M hM v hv L α hL⟩

/-- **TipStep from its pieces.** -/
theorem tipStep_from (hInh : InheritStep) (hKer : TipKernel) (hPath : TipPath) (hFace : FaceStep) (hPass : PassStep) (hMeas : MeasStep)
    (hField : FieldStep) (hLocal : LocalStep) : TipStep := by
  intro p U Ω _ d m P hd K hK
  filter_upwards [ae_fibre hFace hPass hMeas hField hLocal hd hK, hKer d m P hd K hK, hPath d m P hd K hK]
    with a ⟨D₀, G, F⟩ k1 k2 f hf hi h0 S hS
  have hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h := fun C hC => N2_3R.measurable_restrictField hC.le
  have hC : Face U a f.C := hf.1
  have hpr : IsProbabilityMeasure (arrival f.C (K a)) := F.prob_arrival hr hC h0
  have : IsFiniteMeasure (tipLaw S (arrival f.C (K a))) := by unfold tipLaw; infer_instance
  obtain ⟨κ, hκ⟩ := exists_given (tipLaw S (arrival f.C (K a))) (measurable_tipPart hS).aemeasurable
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [k1 f hf hi h0 S hS κ hκ, k2 f hf hi h0 S hS κ hκ, hκ.2.2.2.1] with c ⟨h1, ⟨M, h2, h3⟩, h4⟩ h5 h6
  exact ⟨M, h2, h3, h4, fun v hv => hInh _ v p (d.θ 1) 0 0 c M (κ c) h6
    (InteractingSLE.GFF.zbAdmissible_mono hC.le hd.2.2.1.1.2) (win_sub f.C) h1 hv.1 hv.2.1.symm h3 h2 (h5 M h2 h3 v hv)⟩

end IGBlueprint.Lib.N37_4Fin
