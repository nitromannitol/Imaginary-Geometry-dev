import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1Dkr01
import IGBlueprint.Lib.N79_1Dkr02

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 4613 to 5291. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_FullFromStopped

section RemainderPart
set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical
set_option autoImplicit false

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section CutWords
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ## The reference coupling route to `Remainder` of 79.1: the words shared by `CutStop` and `CutJ` (x2) -/
/-! ### copied word for word from s4, `QLinesRoot.lean` (cef98db4dcf6; unchanged in d02d1c0fe705) -/
/-! ### new words -/
namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines

/-- `A` is the tip of the radial path `r` up to the time `t`, read back in the strip of `I` (s4's `RefPath` up to a
time instead of up to a level) -/
def RadialArc (I : AnnularCut) (r : Radial) (t : ℝ≥0) (A : Curve) : Prop :=
  0 < t ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 t) ∧ InjOn Pt (Icc 0 t) ∧
    (∀ u ≤ t, (Pt u).re ∈ Ico 0 I.modulus ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ t, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ A = Curve.ofFun fun s => pt (Pt (s.toNNReal * t))

/-- `J` is the cut of modulus `s` obtained from `I` by growing along the radial path `r` up to the time `t` -/
def CutAt (I : AnnularCut) (s : ℝ) (r : Radial) (t : ℝ≥0) (J : AnnularCut) : Prop :=
  ∃ A : Curve, RadialArc I r t A ∧ J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
    I.stub.StrictPrefix J.stub ∧ J.stub = I.stub.join (A.map (I.logPoint ∘ value)) ∧ I.grownAlong A J

/-- `τ` is a stopping time of the radial reference of `I` at which the grown cut has modulus `s` -/
def CutTime (p : PairParameters) (I : AnnularCut) (s : ℝ) (τ : Radial → ℝ≥0) : Prop :=
  RecordStop (radial p.q 0 (refWord p I)) Radial.past τ ∧
    ∀ᵐ r ∂radial p.q 0 (refWord p I), (τ r : ℝ≥0∞) < r.life ∧ ∃ J : AnnularCut, CutAt I s r (τ r) J

/-- **CutStop.** The radial reference reaches every smaller modulus, at a stopping time. -/
def CutStop (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∃ τ : Radial → ℝ≥0, CutTime p I s τ

/-- the value of `Radial.record`: the time, the past, the word at that time -/
abbrev StateRec : Type := ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord

/-- the same word with all lifts moved by `n` turns -/
def shiftWord (n : ℤ) (a : CircleWord) : CircleWord :=
  ⟨a.w + n * (2 * π), a.data.map fun x => (x.1 + n * (2 * π), x.2)⟩

/-- **CutJ.** The grown cut is a measurable function of the stopped record of the radial path, and its reference word
is, up to whole turns, a measurable function of the cut. (`refRay` is a choice, so `refWord` itself need not be
measurable.) -/
def CutJ (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ (G : StateRec → AnnularCut) (W : AnnularCut → CircleWord), Measurable G ∧ Measurable W ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (G (r.record (refWord p I) (τ r))) ∧
        ((G (r.record (refWord p I) (τ r))).separated →
          ∃ n : ℤ, refWord p (G (r.record (refWord p I) (τ r))) =
            shiftWord n (W (G (r.record (refWord p I) (τ r)))))

end IGBlueprint.CutRoute

end CutWords

noncomputable section Generic

/-! ## Generic measure lemmas of the root (x2) -/
namespace IGBlueprint.RefRoot
open MeasureTheory ProbabilityTheory Set

/-- gluing: if the law of `f` is absolutely continuous to the law of `c`, the two can be realised together with
`f x = c z` -/
theorem couple {X C Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace C]
    [StandardBorelSpace C] [MeasurableSpace Z] (γ : Measure X) [IsProbabilityMeasure γ] (f : X → C)
    (hf : Measurable f) (ρ : Measure Z) [IsProbabilityMeasure ρ] (c : Z → C) (hc : Measurable c)
    (h : γ.map f ≪ ρ.map c) :
    ∃ P : Measure (X × Z), IsProbabilityMeasure P ∧ P.map Prod.fst = γ ∧ P.map Prod.snd ≪ ρ ∧
      ∀ᵐ x ∂P, f x.1 = c x.2 := by
  set J : Measure (C × X) := γ.map (fun x => (f x, x)) with hJ
  have hfm : Measurable fun x => (f x, x) := hf.prodMk measurable_id
  have : IsProbabilityMeasure J := by rw [hJ]; infer_instance
  have : IsProbabilityMeasure (γ.map f) := inferInstance
  have : IsProbabilityMeasure (ρ.map c) := inferInstance
  set α : Measure C := γ.map f with hα
  have hfst : J.fst = α := by
    rw [hJ, Measure.fst, Measure.map_map measurable_fst hfm]; rfl
  set η := J.condKernel with hη
  have hdis : α ⊗ₘ η = J := by rw [← hfst]; exact J.disintegrate J.condKernel
  set D := α.rnDeriv (ρ.map c) with hD
  have hDm : Measurable D := Measure.measurable_rnDeriv _ _
  set ρ' := ρ.withDensity (D ∘ c) with hρ'
  have hρ'c : ρ'.map c = α := by
    have : ρ'.map c = (ρ.map c).withDensity D := by
      ext s hs
      rw [Measure.map_apply hc hs, hρ', withDensity_apply _ (hc hs), withDensity_apply _ hs,
        setLIntegral_map hs hDm hc]
      rfl
    rw [this, hD, Measure.withDensity_rnDeriv_eq _ _ h]
  have hρ'p : IsProbabilityMeasure ρ' := by
    constructor
    have := congrArg (fun m : Measure C => m univ) hρ'c
    simp only [Measure.map_apply hc MeasurableSet.univ, preimage_univ] at this
    rw [this]; exact measure_univ
  set P0 : Measure (Z × X) := ρ' ⊗ₘ η.comap c hc with hP0
  have : IsMarkovKernel (η.comap c hc) := Kernel.IsMarkovKernel.comap _ hc
  have : IsProbabilityMeasure P0 := by rw [hP0]; infer_instance
  have hP0J : P0.map (fun q => (c q.1, q.2)) = J := by
    have hm : Measurable fun q : Z × X => (c q.1, q.2) := (hc.comp measurable_fst).prodMk measurable_snd
    ext s hs
    rw [Measure.map_apply hm hs, hP0, Measure.compProd_apply (hm hs), ← hdis, Measure.compProd_apply hs,
      ← hρ'c, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hc]
    rfl
  refine ⟨P0.map Prod.swap, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    have h2 : (P0.map fun q => (c q.1, q.2)).snd = J.snd := by rw [hP0J]
    have hm : Measurable fun q : Z × X => (c q.1, q.2) := (hc.comp measurable_fst).prodMk measurable_snd
    rw [Measure.snd, Measure.map_map measurable_snd hm, hJ, Measure.snd,
      Measure.map_map measurable_snd hfm] at h2
    exact h2.trans Measure.map_id
  · rw [Measure.map_map measurable_snd measurable_swap]
    have : P0.map (Prod.snd ∘ Prod.swap) = ρ' := by
      change P0.fst = ρ'
      rw [hP0, Measure.fst_compProd]
    rw [this]; exact withDensity_absolutelyContinuous _ _
  · have hJe : ∀ᵐ q ∂J, f q.2 = q.1 := by
      have hm : MeasurableSet {q : C × X | f q.2 = q.1} :=
        measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
      rw [hJ, ae_map_iff hfm.aemeasurable hm]
      exact Filter.Eventually.of_forall fun _ => rfl
    have hm : Measurable fun q : Z × X => (c q.1, q.2) := (hc.comp measurable_fst).prodMk measurable_snd
    rw [← hP0J] at hJe
    have h3 := ae_of_ae_map hm.aemeasurable hJe
    have hm' : MeasurableSet {x : X × Z | f x.1 = c x.2} :=
      measurableSet_eq_fun (hf.comp measurable_fst) (hc.comp measurable_snd)
    rw [ae_map_iff measurable_swap.aemeasurable hm']
    exact h3

/-- an a.e. property passes to a code of the space, read through a decoder -/
theorem ae_code {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq Z] {μ : Measure Y}
    (e : Y → Z) (d : Z → Y) (he : Measurable e) (hd : Measurable d) (h : ∀ᵐ y ∂μ, d (e y) = y) {Q : Y → Prop}
    (hQ : ∀ᵐ y ∂μ, Q y) : ∀ᵐ z ∂μ.map e, Q (d z) := by
  set N := toMeasurable μ {y | ¬Q y} with hN
  have Nm : MeasurableSet N := measurableSet_toMeasurable _ _
  have N0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hQ
  have hE : MeasurableSet {z | e (d z) = z} := measurableSet_eq_fun (he.comp hd) measurable_id
  have h1 : ∀ᵐ z ∂μ.map e, e (d z) = z := by
    rw [ae_map_iff he.aemeasurable hE]
    filter_upwards [h] with y hy
    rw [hy]
  have h2 : ∀ᵐ z ∂μ.map e, d z ∉ N := by
    have hm : MeasurableSet {z | d z ∉ N} := (hd Nm).compl
    rw [ae_map_iff he.aemeasurable hm]
    have : ∀ᵐ y ∂μ, y ∉ N := measure_eq_zero_iff_ae_notMem.1 N0
    filter_upwards [h, this] with y hy hy'
    rwa [hy]
  filter_upwards [h2] with z hz
  by_contra hq
  exact hz (subset_toMeasurable μ _ hq)

/-- **the transfer to a fibre.** `K` is the law of `ω` given `F ω`; `P` realises `ω` together with `z`; on the set
`D` of `ω` and on `S` the pair `(F ω, g z)` is absolutely continuous to the reference pair `τ ⊗ₘ κ`. A relation
`R ω z` that holds `P`-a.e. and a set `E a` of full reference measure then meet on the fibre. -/
theorem fibre_pick {Ω Z Z1 A : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Z1]
    [MeasurableSpace A] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace.CountablyGenerated Z1] (γ : Measure Ω) [IsFiniteMeasure γ] (F : Ω → A)
    (hF : Measurable F) (K : Kernel A Ω) [IsMarkovKernel K]
    (hjoint : γ.map (fun ω => (F ω, ω)) = (γ.map F) ⊗ₘ K)
    (P : Measure (Ω × Z)) [IsFiniteMeasure P] (hP : P.map Prod.fst = γ) (g : Z → Z1) (hg : Measurable g)
    (D : Set Ω) (hD : MeasurableSet D) (τ : Measure A) [IsFiniteMeasure τ]
    (κ : Kernel A Z1) [IsMarkovKernel κ] (S : Set A) (hS : MeasurableSet S)
    (hac : ∀ s : Set (A × Z1), MeasurableSet s → (τ ⊗ₘ κ) s = 0 →
      P {x | x.1 ∈ D ∧ F x.1 ∈ S ∧ (F x.1, g x.2) ∈ s} = 0)
    (R : Ω → Z → Prop) (hR : ∀ᵐ x ∂P, R x.1 x.2) (hfib : ∀ᵐ a ∂γ.map F, ∀ᵐ ω ∂K a, F ω = a) (E : A → Set Z1)
    (hE : ∀ᵐ a ∂γ.map F, a ∈ S → ∀ᵐ z ∂κ a, z ∈ E a) :
    ∀ᵐ a ∂γ.map F, a ∈ S → ∀ᵐ ω ∂K a, ω ∈ D → ∃ z, g z ∈ E a ∧ F ω = a ∧ R ω z := by
  classical
  set ψ := P.condKernel with hψ
  have hdis : γ ⊗ₘ ψ = P := by
    have h1 : P.fst = γ := hP
    rw [← h1]; exact P.disintegrate P.condKernel
  set ψ' : Kernel Ω Z := Kernel.piecewise hD ψ 0 with hψ'
  set θ : Kernel A Z1 := (ψ'.map g) ∘ₖ K with hθ
  set lam := γ.map F with hlam
  have hGm : Measurable fun x : Ω × Z => (F x.1, g x.2) := (hF.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hψ'app : ∀ ω, ψ' ω = if ω ∈ D then ψ ω else 0 := fun ω => by
    rw [hψ', Kernel.piecewise_apply]; rfl
  have hmain : lam ⊗ₘ θ = (P.restrict (D ×ˢ univ)).map (fun x => (F x.1, g x.2)) := by
    ext s hs
    have hm2 : Measurable fun q : A × Ω => ψ' q.2 (g ⁻¹' (Prod.mk q.1 ⁻¹' s)) := by
      have h2 : MeasurableSet {x : (A × Ω) × Z | (x.1.1, g x.2) ∈ s} :=
        ((measurable_fst.comp measurable_fst).prodMk (hg.comp measurable_snd)) hs
      exact Kernel.measurable_kernel_prodMk_left (κ := ψ'.comap Prod.snd measurable_snd) h2
    have h3 : (lam ⊗ₘ θ) s = ∫⁻ q, ψ' q.2 (g ⁻¹' (Prod.mk q.1 ⁻¹' s)) ∂(lam ⊗ₘ K) := by
      rw [Measure.compProd_apply hs, Measure.lintegral_compProd hm2]
      refine lintegral_congr fun a => ?_
      rw [hθ, Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
      refine lintegral_congr fun ω => ?_
      rw [Kernel.map_apply' _ hg _ (measurable_prodMk_left hs)]
    have hFm : Measurable fun ω => (F ω, ω) := hF.prodMk measurable_id
    have hDZ : MeasurableSet (D ×ˢ (univ : Set Z)) := hD.prod MeasurableSet.univ
    rw [h3, ← hjoint, lintegral_map hm2 hFm, Measure.map_apply hGm hs, Measure.restrict_apply (hGm hs), ← hdis,
      Measure.compProd_apply ((hGm hs).inter hDZ)]
    refine lintegral_congr fun ω => ?_
    rw [hψ'app]
    by_cases h : ω ∈ D
    · rw [if_pos h]; congr 1; ext z; simp [h]
    · rw [if_neg h]
      have : Prod.mk ω ⁻¹' ((fun x : Ω × Z => (F x.1, g x.2)) ⁻¹' s ∩ D ×ˢ univ) = ∅ := by ext z; simp [h]
      rw [this]; simp
  have hψ'f : IsFiniteKernel ψ' := by rw [hψ']; infer_instance
  have hmapf : IsFiniteKernel (ψ'.map g) := inferInstance
  have hθm : IsFiniteKernel θ := by rw [hθ]; infer_instance
  have hrestr : (lam.restrict S) ⊗ₘ θ ≪ τ ⊗ₘ κ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have h1 : ((lam.restrict S) ⊗ₘ θ) s = (lam ⊗ₘ θ) (s ∩ S ×ˢ univ) := by
      rw [Measure.compProd_apply hs, Measure.compProd_apply (hs.inter (hS.prod MeasurableSet.univ)),
        ← lintegral_indicator hS]
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ S
      · rw [indicator_of_mem ha]; congr 1; ext z; simp [ha]
      · rw [indicator_of_notMem ha]
        have : Prod.mk a ⁻¹' (s ∩ S ×ˢ univ) = ∅ := by ext z; simp [ha]
        rw [this, measure_empty]
    rw [h1, hmain, Measure.map_apply hGm (hs.inter (hS.prod MeasurableSet.univ)),
      Measure.restrict_apply (hGm (hs.inter (hS.prod MeasurableSet.univ)))]
    refine measure_mono_null (fun x hx => ?_) (hac s hs h0)
    exact ⟨hx.2.1, hx.1.2.1, hx.1.1⟩
  have hker : ∀ᵐ a ∂lam, a ∈ S → θ a ≪ κ a :=
    (ae_restrict_iff' hS).1 (Measure.AbsolutelyContinuous.kernel_of_compProd hrestr)
  set N := toMeasurable γ {ω | ¬∀ᵐ z ∂ψ ω, R ω z} with hN
  have Nm : MeasurableSet N := measurableSet_toMeasurable _ _
  have N0 : γ N = 0 := by
    rw [hN, measure_toMeasurable]
    have h1 : ∀ᵐ x ∂γ ⊗ₘ ψ, R x.1 x.2 := by rw [hdis]; exact hR
    exact ae_iff.1 (Measure.ae_ae_of_ae_compProd h1)
  have hKN : ∀ᵐ a ∂lam, K a N = 0 := by
    have h1 : (lam ⊗ₘ K) (univ ×ˢ N) = 0 := by
      have hFm : Measurable fun ω => (F ω, ω) := hF.prodMk measurable_id
      rw [← hjoint, Measure.map_apply hFm (MeasurableSet.univ.prod Nm)]
      refine measure_mono_null (fun ω hω => ?_) N0
      exact hω.2
    rw [Measure.compProd_apply_prod MeasurableSet.univ Nm, setLIntegral_univ,
      lintegral_eq_zero_iff (K.measurable_coe Nm)] at h1
    exact h1
  filter_upwards [hker, hKN, hE, hfib] with a h1 h2 h3 h4 ha
  set B := toMeasurable (κ a) (E a)ᶜ with hB
  have Bm : MeasurableSet B := measurableSet_toMeasurable _ _
  have B0 : κ a B = 0 := by rw [hB, measure_toMeasurable]; exact mem_ae_iff.1 (h3 ha)
  have θB : θ a B = 0 := h1 ha B0
  rw [hθ, Kernel.comp_apply' _ _ _ Bm, lintegral_eq_zero_iff ((ψ'.map g).measurable_coe Bm)] at θB
  have hψR : ∀ᵐ ω ∂K a, ∀ᵐ z ∂ψ ω, R ω z := by
    have : ∀ᵐ ω ∂K a, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 h2
    filter_upwards [this] with ω hω
    by_contra hcon
    exact hω (subset_toMeasurable γ _ hcon)
  filter_upwards [θB, hψR, h4] with ω hB0 hRω hFω hωD
  have hB1 : ψ ω (g ⁻¹' B) = 0 := by
    have : (ψ'.map g) ω B = 0 := hB0
    rwa [Kernel.map_apply' _ hg _ Bm, hψ'app, if_pos hωD] at this
  have hz : ∀ᵐ z ∂ψ ω, g z ∈ E a ∧ R ω z := by
    have : ∀ᵐ z ∂ψ ω, z ∉ g ⁻¹' B := measure_eq_zero_iff_ae_notMem.1 hB1
    filter_upwards [this, hRω] with z hzB hzR
    refine ⟨?_, hzR⟩
    by_contra hcon
    exact hzB (subset_toMeasurable (κ a) _ hcon)
  obtain ⟨z, hzE, hzR⟩ := hz.exists
  exact ⟨z, hzE, hFω, hzR⟩

/-- `Given` as an identity of joint laws, with a Markov kernel -/
theorem given_joint {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Ω → X) (G : Ω → Y) (K : X → Measure Y) (h : IGBlueprint.Given P F G K) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ := by
  classical
  obtain ⟨hF, hG, hK, hprob, hrect⟩ := h
  obtain ⟨y0⟩ := ‹Nonempty Y›
  have hm : Measurable (hK.mk K) := hK.measurable_mk
  have hm' : Measurable fun x => if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac y0 :=
    Measurable.ite (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const)
      hm measurable_const
  let κ : Kernel X Y := ⟨fun x => if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac y0, hm'⟩
  have hκapp : ∀ x, κ x = if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac y0 := fun _ => rfl
  have hκ : IsMarkovKernel κ := ⟨fun x => by
    rw [hκapp]
    split_ifs with hx
    · exact ⟨hx⟩
    · infer_instance⟩
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hK.ae_eq_mk, hprob] with x hx hpx
    rw [hκapp, ← hx, if_pos hpx.measure_univ]
  refine ⟨κ, hκ, hae, Measure.ext_prod fun {A B} hA hB => ?_⟩
  have hkm : Measurable fun x => κ x B := κ.measurable_coe hB
  rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB,
    show (fun ω => (F ω, G ω)) ⁻¹' A ×ˢ B = {ω | F ω ∈ A ∧ G ω ∈ B} from rfl, hrect A B hA hB,
    ← lintegral_indicator hA, lintegral_map' (hkm.indicator hA).aemeasurable hF,
    ← lintegral_indicator₀ (hF.nullMeasurableSet_preimage hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map hF hae] with ω hω
  by_cases ha : F ω ∈ A
  · rw [indicator_of_mem ha, indicator_of_mem (show ω ∈ F ⁻¹' A from ha), hω]
  · rw [indicator_of_notMem ha, indicator_of_notMem (show ω ∉ F ⁻¹' A from ha)]

end IGBlueprint.RefRoot

end Generic

noncomputable section RootPart
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ## `Remainder` of 79.1 from the reference coupling: the pieces and the theorem (x2) -/
namespace IGBlueprint.RefRoot
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.QLines IGBlueprint.CutRoute
  IGBlueprint.Root79Transport IGBlueprint.Root79Remainder
open scoped NNReal ENNReal Real Classical

/-! ### whole turns -/
def turn (n : ℤ) : ℝ := n * (2 * π)

def shiftRadial (n : ℤ) (r : Radial) : Radial :=
  ⟨fun t => r.W t + turn n, fun i t => if i = 0 then r.V i t + turn n else r.V i t, r.life⟩

/-- the whole disk pair moved by `n` turns: the two lifts and the constant of the field -/
def shiftPair (p : PairParameters) (n : ℤ) (y : DiskPair) : DiskPair :=
  (shiftRadial n y.1, shift y.2 (-(turn n * (1 + p.ρ / 2) / Real.sqrt p.q)))

def cutOf (p : PairParameters) (I : AnnularCut) (G : StateRec → AnnularCut) (τ : Radial → ℝ≥0) (r : Radial) :
    AnnularCut := G (r.record (refWord p I) (τ r))

/-- the disk pair after the time `t`, read through the map at that time -/
def afterT (p : PairParameters) (I : AnnularCut) (t : ℝ≥0) (r : Radial) (φ : DiskField) : DiskPair :=
  (r.rest t, r.rechart ((refWord p I).strength p.q) (chi p.q) 0 t φ)

def xl (m : ℝ) (M : ℕ) : ℝ := m - 1 / ((M : ℝ) + 1)

/-! ### the pieces -/
/-- supplier x2, open: the disk coupling can be chosen covariant under whole turns -/
def KernelShift (p : PairParameters) : Prop :=
  ∃ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L ∧
    ∀ w v : ℝ, (CircleWord.reciprocal w v p.ρ).ordered → ∀ n : ℤ,
      L (CircleWord.reciprocal (w + turn n) (v + turn n) p.ρ) =
        (L (CircleWord.reciprocal w v p.ρ)).map (shiftPair p n)

/-- CutRef (1): the word of the grown cut is the word of the radial state, up to whole turns -/
def RefWordAt (p : PairParameters) (I : AnnularCut) (G : StateRec → AnnularCut) (τ : Radial → ℝ≥0) : Prop :=
  ∀ᵐ r ∂radial p.q 0 (refWord p I), (cutOf p I G τ r).separated →
    ∃ m : ℤ, refWord p (cutOf p I G τ r) = shiftWord m (r.atCut (refWord p I) (τ r))

/-- CutRef (2): a late enough line of the reference passes through the grown cut -/
def RefStub (p : PairParameters) (I : AnnularCut) (G : StateRec → AnnularCut) (τ : Radial → ℝ≥0) : Prop :=
  ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ C : Curve, RefLine I (xl I.modulus M) r C →
    ∃ σ ∈ Ioo (0 : ℝ) 1, (cutOf p I G τ r).stub = I.stub.join (phys I (C.part 0 σ)) ∧
      I.grownAlong (C.part 0 σ) (cutOf p I G τ r)

/-- the field `h` of the cut `J` is, on the collar left of `x`, the disk field `z` -/
abbrev OnCollar (p : PairParameters) (J : AnnularCut) (x : ℝ) (h : Fld J.window) (z : DiskField) : Prop :=
  restrictField (collar J x) h = toCollar p J x z

/-- the field `h` of the cut `I`, restricted to the window of the cut `J`, is on the collar of `J` the disk field `z` -/
abbrev OnCut (p : PairParameters) (I J : AnnularCut) (x : ℝ) (h : Fld I.window) (z : DiskField) : Prop :=
  restrictField (collar J x) (restrictField J.window h) = toCollar p J x z

/-- CutRef (3): the field and the line of the rest, read in the grown cut -/
def RefRest (p : PairParameters) (I : AnnularCut) (s : ℝ) (G : StateRec → AnnularCut) (τ : Radial → ℝ≥0) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) < s → ∃ M₀ : ℕ, ∀ M ≥ M₀,
    (∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
      ∀ᵐ y ∂L (refWord p I), (cutOf p I G τ y.1).separated → ∀ m : ℤ,
        refWord p (cutOf p I G τ y.1) = shiftWord m (y.1.atCut (refWord p I) (τ y.1)) → ∀ h : Fld I.window,
        OnCollar p I (mid I (xl I.modulus M)) h y.2 →
        OnCut p I (cutOf p I G τ y.1) (mid (cutOf p I G τ y.1) (xl s n)) h
          (shiftPair p m (afterT p I (τ y.1) y.1 y.2)).2) ∧
    (∀ᵐ r ∂radial p.q 0 (refWord p I), (cutOf p I G τ r).separated → ∀ m : ℤ,
      refWord p (cutOf p I G τ r) = shiftWord m (r.atCut (refWord p I) (τ r)) → ∀ C B : Curve,
      RefLine I (xl I.modulus M) r C → RefLine (cutOf p I G τ r) (xl s n) (shiftRadial m (r.rest (τ r))) B →
      ∀ σ ∈ Ioo (0 : ℝ) 1, (cutOf p I G τ r).stub = I.stub.join (phys I (C.part 0 σ)) →
        (phys (cutOf p I G τ r) B).Prefix (phys I (C.part σ 1)))

/-- **CutRef** (x2, open) -/
def CutRef (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∀ (G : StateRec → AnnularCut) (W : AnnularCut → CircleWord), Measurable G → Measurable W →
      (∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (cutOf p I G τ r) ∧
        ((cutOf p I G τ r).separated →
          ∃ n : ℤ, refWord p (cutOf p I G τ r) = shiftWord n (W (cutOf p I G τ r)))) →
      RefWordAt p I G τ ∧ RefStub p I G τ ∧ RefRest p I s G τ

/-- s4 `ref_ordered` -/
def RefOrdered (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → (refWord p I).ordered

/-- s4 `ref_line` -/
def RefLineS (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r)

/-- s4 `ref_follows` -/
def RefFollowsS (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
      ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
        restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → I.follows p h false A

/-- s4 `collar_equivalent` -/
def CollarEq (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → ∀ x' ∈ Ioo 0 I.modulus,
    IsProbabilityMeasure (I.gaussian p) ∧ collar I x' ≤ I.window ∧
      (I.gaussian p).map (restrictField (collar I x')) ≪ (refLaw p I).map (toCollar p I x')

/-- s4 `ref_chart` -/
def RefChartS (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → ∀ x' ∈ Ioo 0 I.modulus,
    DifferentiableOn ℂ (diskPoint I) (points (collar I x')) ∧ InjOn (diskPoint I) (points (collar I x')) ∧
      MapsTo (diskPoint I) (points (collar I x')) (points dWin) ∧
      ContinuousOn (diskShift p I) (points (collar I x'))

/-! ### algebra of the turns -/
theorem shiftWord_add (a b : ℤ) (c : CircleWord) : shiftWord a (shiftWord b c) = shiftWord (a + b) c := by
  unfold shiftWord
  congr 1
  · push_cast; ring
  · rw [List.map_map]; congr 1; funext x
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    show x.1 + b * (2 * π) + a * (2 * π) = x.1 + ((a + b : ℤ) : ℝ) * (2 * π)
    push_cast; ring

theorem shiftWord_zero (c : CircleWord) : shiftWord 0 c = c := by
  unfold shiftWord
  simp

theorem shiftWord_reciprocal (n : ℤ) (w v ρ : ℝ) :
    shiftWord n (CircleWord.reciprocal w v ρ) = CircleWord.reciprocal (w + turn n) (v + turn n) ρ := rfl

theorem atCut_reciprocal (r : Radial) (w v ρ : ℝ) (t : ℝ≥0) :
    r.atCut (CircleWord.reciprocal w v ρ) t = CircleWord.reciprocal (r.W t) (r.V 0 t) ρ := rfl

theorem ordered_turn (w v ρ : ℝ) (n : ℤ) (h : (CircleWord.reciprocal w v ρ).ordered) :
    (CircleWord.reciprocal (w + turn n) (v + turn n) ρ).ordered := by
  have e : ∀ i : Fin 1, (CircleWord.reciprocal (w + turn n) (v + turn n) ρ).gap i =
      (CircleWord.reciprocal w v ρ).gap i := fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    show v + turn n + 2 * π * ((1 : ℤ) : ℝ) - (w + turn n) = v + 2 * π * ((1 : ℤ) : ℝ) - w
    ring
  have e' : (CircleWord.reciprocal (w + turn n) (v + turn n) ρ).gap = (CircleWord.reciprocal w v ρ).gap := funext e
  unfold CircleWord.ordered
  rw [e']
  exact h

theorem not_killed_reciprocal (w v ρ : ℝ) (hρ : -2 < ρ) : ¬(CircleWord.reciprocal w v ρ).killed := by
  have h : ∀ x, -2 < (CircleWord.reciprocal w v ρ).atGap x := fun x => by
    have e : (CircleWord.reciprocal w v ρ).atGap x =
        if (CircleWord.reciprocal w v ρ).gap (0 : Fin 1) = x then ρ else 0 := Fin.sum_univ_one _
    rw [e]; split_ifs
    · exact hρ
    · norm_num
  rintro (h0 | h0)
  · exact absurd h0 (not_le.2 (h 0))
  · exact absurd h0 (not_le.2 (h _))

theorem minus_two (p : PairParameters) (hp : p.good) : -2 < p.ρ := by
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have e : p.ρ = p.r / lam p.q - 2 := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
  rw [e]; linarith [div_pos hr hl]

theorem shiftPair_add (p : PairParameters) (a b : ℤ) (y : DiskPair) :
    shiftPair p a (shiftPair p b y) = shiftPair p (a + b) y := by
  refine Prod.ext ?_ ?_
  · show shiftRadial a (shiftRadial b y.1) = shiftRadial (a + b) y.1
    unfold shiftRadial
    congr 1
    · funext t; simp only [turn]; push_cast; ring
    · funext i t
      by_cases h : i = 0
      · simp only [h, if_true, turn]; push_cast; ring
      · simp only [h, if_false]
  · show shift (shift y.2 _) _ = shift y.2 _
    rw [IGBlueprint.Lib.N21_2.shift_shift_window]
    congr 1
    simp only [turn]; push_cast; ring

theorem shiftPair_zero (p : PairParameters) (y : DiskPair) : shiftPair p 0 y = y := by
  refine Prod.ext ?_ ?_
  · show shiftRadial 0 y.1 = y.1
    unfold shiftRadial
    simp [turn]
  · show shift y.2 _ = y.2
    have e : -(turn 0 * (1 + p.ρ / 2) / Real.sqrt p.q) = 0 := by simp [turn]
    rw [e, IGBlueprint.Lib.N21_2.shift_zero_window]

/-! ### paths and measurability -/
def Paths (r : Radial) : Prop := Continuous r.W ∧ ∀ i, Continuous (r.V i)

theorem paths_shift (n : ℤ) {r : Radial} (h : Paths r) : Paths (shiftRadial n r) := by
  refine ⟨h.1.add continuous_const, fun i => ?_⟩
  by_cases hi : i = 0
  · have e : (shiftRadial n r).V i = fun t => r.V i t + turn n := by
      funext t; show (if i = 0 then _ else _) = _; rw [if_pos hi]
    rw [e]; exact (h.2 i).add continuous_const
  · have e : (shiftRadial n r).V i = r.V i := by
      funext t; show (if i = 0 then _ else _) = _; rw [if_neg hi]
    rw [e]; exact h.2 i

theorem paths_rest {r : Radial} (h : Paths r) (t : ℝ≥0) : Paths (r.rest t) :=
  ⟨h.1.comp (continuous_const.add continuous_id), fun i => (h.2 i).comp (continuous_const.add continuous_id)⟩

theorem paths_shift_iff (n : ℤ) (r : Radial) : Paths (shiftRadial n r) ↔ Paths r := by
  refine ⟨fun h => ?_, paths_shift n⟩
  have h' := paths_shift (-n) h
  have e : shiftRadial (-n) (shiftRadial n r) = r := by
    unfold shiftRadial
    have t0 : ∀ x : ℝ, x + turn n + turn (-n) = x := fun x => by unfold turn; push_cast; ring
    obtain ⟨W, V, life⟩ := r
    congr 1
    · funext t; exact t0 _
    · funext i t
      by_cases hi : i = 0
      · simp only [hi, if_true]; exact t0 _
      · simp only [hi, if_false]
  rwa [e] at h'

theorem radial_obs :
    Measurable fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
  Measurable.of_comap_le le_rfl

theorem measurable_shiftRadial (n : ℤ) : Measurable (shiftRadial n) := by
  refine measurable_comap_iff.2 ?_
  have hW : Measurable fun r : Radial => r.W := radial_obs.fst
  have hV : Measurable fun r : Radial => r.V := radial_obs.snd.fst
  have hl : Measurable fun r : Radial => r.life := radial_obs.snd.snd.fst
  have hb := radial_obs.snd.snd.snd
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk hl ?_))
  · exact measurable_pi_iff.2 fun t => ((measurable_pi_apply t).comp hW).add_const _
  · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => ?_
    have hi : Measurable fun r : Radial => r.V i t := (measurable_pi_apply t).comp ((measurable_pi_apply i).comp hV)
    by_cases h : i = 0
    · have e : (fun r : Radial => (shiftRadial n r).V i t) = fun r => r.V i t + turn n := by
        funext r; show (if i = 0 then _ else _) = _; rw [if_pos h]
      change Measurable fun r : Radial => (shiftRadial n r).V i t
      rw [e]; exact hi.add_const _
    · have e : (fun r : Radial => (shiftRadial n r).V i t) = fun r => r.V i t := by
        funext r; show (if i = 0 then _ else _) = _; rw [if_neg h]
      change Measurable fun r : Radial => (shiftRadial n r).V i t
      rw [e]; exact hi
  · have e : (fun r : Radial => decide (Continuous (shiftRadial n r).W ∧ ∀ i, Continuous ((shiftRadial n r).V i))) =
        fun r => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) := by
      funext r
      exact decide_eq_decide.2 (paths_shift_iff n r)
    change Measurable fun r : Radial =>
      decide (Continuous (shiftRadial n r).W ∧ ∀ i, Continuous ((shiftRadial n r).V i))
    rw [e]; exact hb

theorem measurable_shiftPair (p : PairParameters) (n : ℤ) : Measurable (shiftPair p n) :=
  ((measurable_shiftRadial n).comp measurable_fst).prodMk
    ((IGBlueprint.Lib.N25_1Fin.measurable_shift (U := dWin)).comp (measurable_snd.prodMk measurable_const))

theorem measurable_shiftPairZ (p : PairParameters) : Measurable fun q : ℤ × DiskPair => shiftPair p q.1 q.2 :=
  measurable_from_prod_countable_right fun n => measurable_shiftPair p n

theorem measurable_w : Measurable fun c : CircleWord => c.w :=
  measurable_fst.comp (Measurable.of_comap_le le_rfl : Measurable fun a : CircleWord => (a.w, a.data))

theorem measurableSet_separated : MeasurableSet {J : AnnularCut | J.separated} := by
  have h0 : Measurable fun J : AnnularCut => (J.outer, J.stub, J.time, J.modulus, J.driver, J.force) :=
    Measurable.of_comap_le le_rfl
  have h : Measurable fun J : AnnularCut => J.force - J.driver :=
    h0.snd.snd.snd.snd.snd.sub h0.snd.snd.snd.snd.fst
  exact h measurableSet_Ioo

/-! ### the code of a disk pair -/
abbrev Code : Type := IGBlueprint.Lib.N21_1Pair.RadialCode × DiskField

def enc (y : DiskPair) : Code := (IGBlueprint.Lib.N21_1Pair.encodeRadial y.1, y.2)

def dec (z : Code) : DiskPair := (IGBlueprint.Lib.N21_1Pair.decodeRadial z.1, z.2)

theorem measurable_enc : Measurable enc :=
  (IGBlueprint.Lib.N21_1Pair.measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd

theorem measurable_dec : Measurable dec :=
  (IGBlueprint.Lib.N21_1Pair.measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd

theorem dec_enc {y : DiskPair} (h : Paths y.1) : dec (enc y) = y :=
  Prod.ext (IGBlueprint.Lib.N21_1Pair.decodeRadial_encode h) rfl

def pair0 : DiskPair := (⟨fun _ => 0, fun _ _ => 0, 0⟩, 0)

instance : Nonempty DiskPair := ⟨pair0⟩

/-! ### the theorem -/
theorem ofFun_finish {H : ℝ → Sph} (hH : ContinuousOn H (Icc 0 1)) : (Curve.ofFun H).finish = H 1 := by
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hH
  have h := hφ.run 1 ⟨zero_le_one, le_rfl⟩
  rw [hφ.toClk.one] at h
  exact h

theorem ofFun_part_zero {H : ℝ → Sph} (hH : ContinuousOn H (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ y ∈ Icc (0 : ℝ) 1, (Curve.ofFun H).part 0 t = Curve.ofFun (fun s => H (y * s)) := by
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hH
  obtain ⟨y, hy, rfl⟩ := hφ.surj ht
  have hs : Icc (0 : ℝ) y ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hy.2
  have e := IGBlueprint.Lib.N47_2Fin.part_of (d := Curve.ofFun H) (G := H) (σ := φ) hy.1 (hφ.toClk.cont.mono hs)
    (hφ.mono.mono hs) (fun t ht => hφ.run t (hs ht))
  rw [hφ.toClk.zero] at e
  refine ⟨y, hy, e.trans ?_⟩
  refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
  show H _ = H _
  congr 1; ring

theorem phys_run_cont (J : AnnularCut) (hJ : J.marked) (B : Curve) (htr : B.trace ⊆ J.strip ∪ J.base) :
    ContinuousOn (fun x => J.logPoint (value (B.run x))) (Icc 0 1) :=
  chart_run J hJ B htr id continuous_id (mapsTo_id _)

theorem phys_start (J : AnnularCut) (hJ : J.marked) (B : Curve) (htr : B.trace ⊆ J.strip ∪ J.base) :
    (phys J B).start = J.logPoint (value B.start) := by
  have e : phys J B = Curve.ofFun fun x => J.logPoint (value (B.run x)) := rfl
  rw [e, IGBlueprint.Lib.N4_3Rep.start_ofFun (phys_run_cont J hJ B htr)]
  rfl

theorem phys_finish (J : AnnularCut) (hJ : J.marked) (B : Curve) (htr : B.trace ⊆ J.strip ∪ J.base) :
    (phys J B).finish = J.logPoint (value B.finish) := by
  have e : phys J B = Curve.ofFun fun x => J.logPoint (value (B.run x)) := rfl
  rw [e, ofFun_finish (phys_run_cont J hJ B htr)]
  rfl

theorem region_off_stub (J : AnnularCut) (hJ : J.marked) (w : ℂ) (hw : w.re ∈ Ioo 0 J.modulus) :
    J.logPoint w ∉ J.stub.trace := by
  have h6 : J.logPoint w ∈ J.region := (IGBlueprint.QGrow.strip_facts J hJ).mem w hw
  intro h5
  refine h6.2 ?_
  show _ ∈ (connectedComponentIn J.stub.traceᶜ pole)ᶜ
  exact fun hc => (connectedComponentIn_subset _ _ hc) h5

/-- the image of a line of `J` that ends off the stub is not one point, so a time of another line that cuts it
off is positive -/
theorem prefix_ofFun (J : AnnularCut) (hJ : J.marked) (B : Curve) (hstart : B.start = J.start false)
    (htr : B.trace ⊆ J.strip ∪ J.base) (w : ℂ) (hw : B.finish = pt w) (hwre : w.re ∈ Ioo 0 J.modulus)
    {H : ℝ → Sph} (hH : ContinuousOn H (Icc 0 1)) (hpre : (phys J B).Prefix (Curve.ofFun H)) :
    ∃ y ∈ Ioc (0 : ℝ) 1, phys J B = Curve.ofFun (fun s => H (y * s)) := by
  obtain ⟨t, ht, he⟩ := hpre
  obtain ⟨y, hy, e⟩ := ofFun_part_zero hH ht
  have he' : phys J B = Curve.ofFun (fun s => H (y * s)) := he.symm.trans e
  refine ⟨y, ⟨hy.1.lt_of_ne fun h0 => ?_, hy.2⟩, he'⟩
  have hc : ContinuousOn (fun s => H (y * s)) (Icc 0 1) := by
    rw [← h0]; simp only [zero_mul]; exact continuousOn_const
  have h4 : (phys J B).start = (phys J B).finish := by
    rw [he', IGBlueprint.Lib.N4_3Rep.start_ofFun hc, ofFun_finish hc, ← h0]
    simp only [zero_mul]
  rw [phys_start J hJ B htr, phys_finish J hJ B htr, hw] at h4
  have h5 : J.logPoint (value B.start) ∈ J.stub.trace := by
    have e : B.start = pt ((J.driver : ℂ) * Complex.I) := hstart
    rw [e]
    exact (IGBlueprint.QGrow.strip_facts J hJ).edge _ (by simp)
  rw [h4] at h5
  exact region_off_stub J hJ w hwre h5

end IGBlueprint.RefRoot

end RootPart

end

end

end

end RemainderPart

end Part_FullFromStopped

end
