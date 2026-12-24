import IGBlueprint.QScratch.E4Obs
import Mathlib.Probability.Kernel.Representation

/-! Root of `Domination` (lem:annobserver, IG.tex 35486) with the coupling clause, in two open pieces. By w1.

`DominationC` is `Domination` of board2/w15/DL/Root.lean word for word with `FlowClause` added. The two pieces:

* `moving_law`: "Given these data and one of the full paths the following rule gives the conditional law of the other"
  (second assertion). A member: `ρ` = the law of (cut data, held path, held crossing) in the local observation, `κ` = the
  moving crossing drawn chamber by chamber from the fields of `(I.word p _ A D)`, a success = the tests. Also the two
  bookkeeping facts it needs: the trial apart from its field is a measurable function of paths and rays, and the crossing
  is one of the cut and the full paths.
* `chamber_glue`: the Gaussian Markov property of the flow lines in the chambers. A member: `lam` = the field of the cut
  region given both crossings (independent GFFs in the complementary components, flow line boundary values), `N` = the GFF of
  the region cut by the held path only (`N j`: held path `j`). Drawing the moving crossing and then `lam` gives `N`.

From these, `domination_of_pieces`: the field sampler of the decoration is a sampler of `lam`, and the success law of
(held datum, field) is below the law with the Gaussian conditional law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The observed datum: observation, cut data and the held path. -/
abbrev Held := OuterObservation × AnnularCut × Curve

/-- The same before the observation is separated: cut data, held path, held crossing. -/
abbrev Seen := AnnularCut × Curve × Curve

def heldOf (s : Bool) (x : OuterTrial) : Held := (x.observation, x.data, if s then x.full.2 else x.full.1)

def heldDomain (z : Held) : Set ℂ := pt ⁻¹' (z.2.1.region \ z.2.2.trace)

def HeldGood (z : Held) (m : ℂ → ℝ) (κ : Measure PlaneField) : Prop :=
  z.1 = z.2.1.outer ∧ z.2.1.marked ∧ Harmonic (heldDomain z) m ∧
    z.2.1.takesRight p {w | z.2.1.logPoint w ∈ z.2.1.region \ z.2.2.trace}
      (fun w => m (value (z.2.1.logPoint w)) - AnnularCut.γ p * (z.2.1.diskLift w).im -
        chi p.q * z.2.1.diskTurn w) ∧
    ∀ φ : PlaneTest, ∫ h, cis (h φ) ∂κ = charGaussian (regular ⊤ m φ) (greenCov (heldDomain z) φ φ)

/-- `Domination` with the coupling clause. -/
def DominationC (u : ℝ) : Prop :=
  ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ GoodOn p P δ ∧
    ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ) (s : Bool),
      AEMeasurable (S.trial δ u D) S.μ →
      FlowClause p (onSuccess (S.R δ u D)) s ∧
      ∃ (ν : Measure Held) (m : Held → ℂ → ℝ) (N : Kernel Held PlaneField),
        IsFiniteMeasure ν ∧ IsMarkovKernel N ∧ Measurable (fun z => regular ⊤ (m z)) ∧
        (∀ᵐ z ∂ν, HeldGood p z (m z) (N z)) ∧
        (onSuccess (S.R δ u D)).map (fun x => (heldOf s x, x.field)) ≤ ν ⊗ₘ N

/-! ### The two pieces -/

/-- The pair with the held path at `j` and the moving path at `!j`. -/
def pairAt (j : Bool) (A B : Curve) : DirectedPair := if j then (B, A) else (A, B)

/-- Cut data, held path in full and held crossing of a trial. -/
def seenOf (j : Bool) (x : OuterTrial) : Seen := (x.data, pr x.full j, pr x.crossing j)

/-- The trial with another field. -/
def withField (h : PlaneField) (x : OuterTrial) : OuterTrial :=
  ⟨x.observation, x.data, x.auxiliary, x.crossing, x.full, h, x.test⟩

/-- The success part of the trial law `R` with `j` held: the held side has a finite law `ρ`, the moving crossing is drawn by
`κ`, which depends on the cut data and the held crossing only (lem:singlestub), and the tests are imposed. Where success has
positive probability, `κ` is the chamber by chamber flow line law. -/
def MovingLaw (R : Measure OuterTrial) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) : Prop :=
  IsFiniteMeasure ρ ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧
  AEMeasurable (fun w : AnnularCut × Curve => (κ w).restrict (Tests w.1 w.2 (!j)))
    (ρ.map fun z => (z.1, z.2.2)) ∧
  (∀ (A : Set Seen) (B : Set Curve), MeasurableSet A → MeasurableSet B →
    R {x | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
      ∫⁻ z in A, κ (z.1, z.2.2) (B ∩ Tests z.1 z.2.2 (!j)) ∂ρ) ∧
  ∀ᵐ w ∂ρ.map (fun z => (z.1, z.2.2)), 0 < κ w (Tests w.1 w.2 (!j)) → FlowPart w.1 p w.2 (!j) (κ w)

/-- lem:annobserver, the moving path. -/
theorem moving_law (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ GoodOn p P δ ∧
      ∃ g : AnnularCut × DirectedPair → DirectedPair, Measurable g ∧
        ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
          AEMeasurable (S.trial δ u D) S.μ →
          (∀ᵐ x ∂onSuccess (S.R δ u D), x.observation = x.data.outer ∧ x.crossing = g (x.data, x.full)) ∧
          (∃ d : DirectedPair × (Ray × Ray) → OuterTrial, Measurable d ∧
            ∀ᵐ ω ∂S.μ, withField 0 (S.trial δ u D ω) = d (S.X ω, S.Γ ω)) ∧
          ∀ j : Bool, ∃ ρ κ, MovingLaw p (S.R δ u D) j ρ κ := by
  sorry

/-- The Gaussian part: the field given both crossings, and the field given the held one. -/
theorem chamber_glue (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hg : GoodOn p P δ) :
    ∃ (lam : Kernel (AnnularCut × DirectedPair) PlaneField) (m : Bool → Held → ℂ → ℝ)
      (N : Bool → Kernel Held PlaneField),
      IsMarkovKernel lam ∧ (∀ j, IsMarkovKernel (N j)) ∧ (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), HeldGood p y (m j y) (N j y)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (κ (z.1, z.2.2)).bind (fun B => lam (z.1, pairAt j z.2.2 B)) = N j (z.1.outer, z.1, z.2.1) := by
  sorry

/-! ### Measurability -/

lemma measurable_trial_coords : Measurable fun T : OuterTrial =>
    (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _

lemma measurable_trial_data : Measurable fun T : OuterTrial => T.data := measurable_trial_coords.snd.fst

lemma measurable_trial_crossing : Measurable fun T : OuterTrial => T.crossing :=
  measurable_trial_coords.snd.snd.snd.fst

lemma measurable_trial_full : Measurable fun T : OuterTrial => T.full := measurable_trial_coords.snd.snd.snd.snd.fst

lemma measurable_trial_field : Measurable fun T : OuterTrial => T.field :=
  measurable_trial_coords.snd.snd.snd.snd.snd.fst

lemma measurableSet_trial_test : MeasurableSet {x : OuterTrial | x.test = true} :=
  measurable_trial_coords.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)

lemma measurable_pr (j : Bool) : Measurable fun x : DirectedPair => pr x j := by
  cases j
  · exact measurable_fst
  · exact measurable_snd

lemma measurable_heldOf (s : Bool) : Measurable (heldOf s) := by
  have h : Measurable fun T : OuterTrial => (T.observation, T.data, pr T.full s) :=
    measurable_trial_coords.fst.prodMk (measurable_trial_data.prodMk ((measurable_pr s).comp measurable_trial_full))
  exact h

lemma measurable_seenOf (j : Bool) : Measurable (seenOf j) :=
  measurable_trial_data.prodMk (((measurable_pr j).comp measurable_trial_full).prodMk
    ((measurable_pr j).comp measurable_trial_crossing))

lemma measurable_pairAt (j : Bool) : Measurable fun w : Curve × Curve => pairAt j w.1 w.2 := by
  cases j
  · exact measurable_id
  · exact measurable_swap

lemma pairAt_pr (j : Bool) (c : DirectedPair) : pairAt j (pr c j) (pr c (!j)) = c := by
  cases j <;> rfl

lemma measurable_outer : Measurable fun I : AnnularCut => I.outer := by
  have h : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) := comap_measurable _
  exact h.fst

lemma measurable_withField {α : Type} [MeasurableSpace α] {f : α → PlaneField} {g : α → OuterTrial}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => withField (f a) (g a) := by
  have h := measurable_trial_coords.comp hg
  refine measurable_comap_iff.2 ?_
  exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk
    (h.snd.snd.snd.snd.fst.prodMk (hf.prodMk h.snd.snd.snd.snd.snd.snd)))))

/-! ### The clause from the moving law -/

/-- The clause only sees the success part. -/
lemma flowClause_of_restrict {p : PairParameters} {Q Q' : Measure OuterTrial} {j : Bool}
    (h : Q.restrict {x | x.test = true} = Q'.restrict {x | x.test = true}) (hQ : FlowClause p Q j) :
    FlowClause p Q' j := by
  obtain ⟨ρ, κ, hκ, hae, heq, hfl⟩ := hQ
  refine ⟨ρ, κ, hκ, hae, fun A B hA hB => ?_, hfl⟩
  rw [← heq A B hA hB]
  have key : ∀ R : Measure OuterTrial,
      R {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
        R.restrict {x | x.test = true} {x | (x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B} :=
    fun R => (Measure.restrict_apply' measurableSet_trial_test).symm
  rw [key, key, h]

lemma flowClause_of_movingLaw {p : PairParameters} {R : Measure OuterTrial} {j : Bool} {ρ : Measure Seen}
    {κ : AnnularCut × Curve → Measure Curve} (h : MovingLaw p R j ρ κ) : FlowClause p (onSuccess R) j := by
  obtain ⟨-, hκ, hae, heq, hfl⟩ := h
  have hf : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  refine ⟨ρ.map (fun z => (z.1, z.2.2)), κ, hκ, hae, fun A B hA hB => ?_, hfl⟩
  have h1 : onSuccess R {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
      R {x | (seenOf j x ∈ (fun z : Seen => (z.1, z.2.2)) ⁻¹' A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} := by
    unfold onSuccess
    rw [Measure.restrict_apply' measurableSet_trial_test]
    congr 1
    ext x
    simp [seenOf, and_assoc]
  have h2 : AEMeasurable (fun w : AnnularCut × Curve => κ w (B ∩ Tests w.1 w.2 (!j)))
      (ρ.map fun z => (z.1, z.2.2)) := by
    refine ((Measure.measurable_coe hB).comp_aemeasurable hae).congr (Eventually.of_forall fun w => ?_)
    simp [Measure.restrict_apply hB]
  rw [h1, heq _ _ (hf hA) hB, Measure.restrict_map hf hA, lintegral_map' (h2.mono_measure ?_) hf.aemeasurable]
  rw [← Measure.restrict_map hf hA]
  exact Measure.restrict_le_self

/-! ### `DominationC` -/

/-- The statement of `DominationC` from the two pieces. -/
theorem domination_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    DominationC p P u := by
  obtain ⟨δ, hmδ, hfδ, hgood, g, hg, hmov⟩ := moving_law p P hp hP u hu
  obtain ⟨lam, m, N, hlam, hN, hmm, hglue⟩ := chamber_glue p P hp hP u hu δ hmδ hgood
  -- the sampler of `lam`
  set κ' : Kernel (AnnularCut × DirectedPair) PlaneField :=
    lam.comap (fun a => (a.1, g a)) (measurable_fst.prodMk hg) with hκ'
  have : StandardBorelSpace PlaneField := inferInstanceAs (StandardBorelSpace (LQGMetric.DistOn ⊤))
  have : Nonempty PlaneField := ⟨0⟩
  obtain ⟨f, hf, hfmap⟩ := Kernel.exists_measurable_map_eq_unitInterval κ'
  set δ' : Decor := ⟨δ.dec, fun a => f (a.1, a.2.1) (projIcc 0 1 zero_le_one a.2.2)⟩ with hδ'
  have hfield : Measurable δ'.field := by
    have h : Measurable fun a : AnnularCut × DirectedPair × ℝ =>
        ((a.1, a.2.1), projIcc (0 : ℝ) 1 zero_le_one a.2.2) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk
        (continuous_projIcc.measurable.comp measurable_snd.snd)
    exact hf.comp h
  refine ⟨δ', hmδ, hfield, hgood, fun J hJ e S D s hT' => ?_⟩
  -- the two trials differ in the field only
  have hsame : ∀ ω, withField 0 (S.trial δ u D ω) = withField 0 (S.trial δ' u D ω) ∧
      ((S.trial δ' u D ω).test = true → (S.trial δ' u D ω).field =
        δ'.field ((S.trial δ' u D ω).data, (S.trial δ' u D ω).full, S.U ω)) ∧
      S.trial δ u D ω = (if (S.trial δ' u D ω).test = true then
        withField (δ.field ((S.trial δ' u D ω).data, (S.trial δ' u D ω).full, S.U ω)) (S.trial δ' u D ω)
        else S.trial δ' u D ω) := by
    intro ω
    unfold Source.trial trialMap
    by_cases h : Succeeds e δ u D (S.X ω) (S.Γ ω)
    · have h' : Succeeds e δ' u D (S.X ω) (S.Γ ω) := h
      rw [dif_pos h, dif_pos h']
      exact ⟨rfl, fun _ => rfl, rfl⟩
    · have h' : ¬ Succeeds e δ' u D (S.X ω) (S.Γ ω) := h
      rw [dif_neg h, dif_neg h']
      exact ⟨rfl, fun hc => (Bool.false_ne_true hc).elim, rfl⟩
  have hT : AEMeasurable (S.trial δ u D) S.μ := by
    set F : OuterTrial × ℝ → OuterTrial := fun a =>
      if a.1.test = true then withField (δ.field (a.1.data, a.1.full, a.2)) a.1 else a.1 with hF
    have hFm : Measurable F := by
      refine Measurable.ite (measurable_fst measurableSet_trial_test) (measurable_withField ?_ measurable_fst)
        measurable_fst
      exact hfδ.comp ((measurable_trial_data.comp measurable_fst).prodMk
        ((measurable_trial_full.comp measurable_fst).prodMk measurable_snd))
    refine (hFm.comp_aemeasurable (hT'.prodMk S.hU)).congr (Eventually.of_forall fun ω => ?_)
    exact (hsame ω).2.2.symm
  obtain ⟨hsucc, ⟨d, hd, hdae⟩, hml⟩ := hmov J hJ e S D hT
  obtain ⟨hheld, hbind⟩ := hglue J hJ e S D hT s
  obtain ⟨ρ, κ, hρκ⟩ := hml s
  have hfin : IsFiniteMeasure (S.R δ u D) := by unfold Source.R; infer_instance
  have hfin' : IsFiniteMeasure (S.R δ' u D) := by unfold Source.R; infer_instance
  -- the success parts agree off the field
  have hw : Measurable (withField 0) := measurable_withField measurable_const measurable_id
  have hRR : (S.R δ' u D).map (withField 0) = (S.R δ u D).map (withField 0) := by
    unfold Source.R
    rw [AEMeasurable.map_map_of_aemeasurable hw.aemeasurable hT',
      AEMeasurable.map_map_of_aemeasurable hw.aemeasurable hT]
    exact Measure.map_congr (Eventually.of_forall fun ω => (hsame ω).1.symm)
  refine ⟨?_, ?_⟩
  · -- the clause
    have h0 : FlowClause p (onSuccess (S.R δ u D)) s := flowClause_of_movingLaw hρκ
    have h1 : FlowClause p ((S.R δ u D).map (withField 0)) s := by
      obtain ⟨ρ1, κ1, a, b, c, d1⟩ := h0
      refine ⟨ρ1, κ1, a, b, fun A B hA hB => ?_, d1⟩
      have hE : MeasurableSet {x : OuterTrial | ((x.data, pr x.crossing s) ∈ A ∧ pr x.crossing (!s) ∈ B) ∧
          x.test = true} := by
        refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) measurableSet_trial_test
        · exact (measurable_trial_data.prodMk ((measurable_pr s).comp measurable_trial_crossing)) hA
        · exact ((measurable_pr (!s)).comp measurable_trial_crossing) hB
      rw [← c A B hA hB, Measure.map_apply hw hE]
      unfold onSuccess
      rw [Measure.restrict_apply' measurableSet_trial_test]
      congr 1
      ext x
      simp [withField]
    have h2 : FlowClause p (S.R δ' u D) s := by
      rw [← hRR] at h1
      obtain ⟨ρ1, κ1, a, b, c, d1⟩ := h1
      refine ⟨ρ1, κ1, a, b, fun A B hA hB => ?_, d1⟩
      have hE : MeasurableSet {x : OuterTrial | ((x.data, pr x.crossing s) ∈ A ∧ pr x.crossing (!s) ∈ B) ∧
          x.test = true} := by
        refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) measurableSet_trial_test
        · exact (measurable_trial_data.prodMk ((measurable_pr s).comp measurable_trial_crossing)) hA
        · exact ((measurable_pr (!s)).comp measurable_trial_crossing) hB
      rw [← c A B hA hB, Measure.map_apply hw hE]
      rfl
    refine flowClause_of_restrict ?_ h2
    unfold onSuccess
    rw [Measure.restrict_restrict measurableSet_trial_test, inter_self]
  -- the domination
  obtain ⟨hρfin, hκp, hae, heq, hfl⟩ := hρκ
  have hfmz : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  set y : Seen → Held := fun z => (z.1.outer, z.1, z.2.1) with hy
  have hym : Measurable y := (measurable_outer.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd.fst)
  -- the restricted moving kernel
  set r0 : Seen → Measure Curve := fun z => (κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!s)) with hr0
  have hr0ae : AEMeasurable r0 ρ := hae.comp_measurable hfmz
  set r1 : Seen → Measure Curve := hr0ae.mk r0 with hr1
  have hr1m : Measurable r1 := hr0ae.measurable_mk
  set r : Kernel Seen Curve :=
    ⟨fun z => if r1 z univ ≤ 1 then r1 z else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hr1m) measurable_const)
        hr1m measurable_const⟩ with hr
  have : IsFiniteKernel r := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun z => ?_⟩⟩
    change (if r1 z univ ≤ 1 then r1 z else 0) univ ≤ 1
    split_ifs with h
    · exact h
    · simp
  have hr_eq : ∀ᵐ z ∂ρ, r z = r0 z := by
    filter_upwards [hr0ae.ae_eq_mk] with z hz
    have h1 : r0 z univ ≤ 1 := by
      have := hκp (z.1, z.2.2)
      rw [hr0]
      exact (Measure.restrict_le_self univ).trans prob_le_one
    change (if r1 z univ ≤ 1 then r1 z else 0) = r0 z
    rw [hr1, ← hz, if_pos h1]
  set R0 := onSuccess (S.R δ u D) with hR0
  have hfin0 : IsFiniteMeasure R0 := by rw [hR0]; unfold onSuccess; infer_instance
  set G : OuterTrial → Seen × Curve := fun x => (seenOf s x, pr x.crossing (!s)) with hG
  have hGm : Measurable G := (measurable_seenOf s).prodMk ((measurable_pr (!s)).comp measurable_trial_crossing)
  have hσ : R0.map G = ρ ⊗ₘ r := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hGm (hA.prod hB), Measure.compProd_apply_prod hA hB, hR0]
    unfold onSuccess
    rw [Measure.restrict_apply' measurableSet_trial_test]
    have h1 : G ⁻¹' (A ×ˢ B) ∩ {x | x.test = true} =
        {x | (seenOf s x ∈ A ∧ pr x.crossing (!s) ∈ B) ∧ x.test = true} := rfl
    rw [h1, heq A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae (hr_eq.mono fun z hz => ?_))
    change _ = r z B
    rw [hz, hr0]
    exact (Measure.restrict_apply hB).symm
  set Pos : Set Seen := {z | 0 < r z univ} with hPos
  have hPosm : MeasurableSet Pos :=
    measurableSet_lt measurable_const (r.measurable_coe MeasurableSet.univ)
  set ν : Measure Held := (ρ.restrict Pos).map y with hν
  have hνfin : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have := hN s
  refine ⟨ν, m s, N s, hνfin, hN s, hmm s, ?_, ?_⟩
  · -- the held datum is good: `ν` has no more null sets than the success law
    have habs : ν ≪ R0.map (heldOf s) := by
      refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
      have hhe : R0.map (heldOf s) = (ρ ⊗ₘ r).map (fun w => y w.1) := by
        rw [← hσ, Measure.map_map (show Measurable (fun w : Seen × Curve => y w.1) from hym.comp measurable_fst) hGm]
        refine Measure.map_congr ?_
        filter_upwards [hsucc] with x hx
        change (x.observation, x.data, pr x.full s) = (x.data.outer, x.data, pr x.full s)
        rw [hx.1]
      rw [hhe, Measure.map_apply (by exact hym.comp measurable_fst) hE] at h0
      have h1 : (fun w : Seen × Curve => y w.1) ⁻¹' E = (y ⁻¹' E) ×ˢ univ := by
        ext w; simp
      rw [h1, Measure.compProd_apply_prod (hym hE) MeasurableSet.univ,
        setLIntegral_eq_zero_iff (hym hE) (r.measurable_coe MeasurableSet.univ)] at h0
      rw [hν, Measure.map_apply hym hE, Measure.restrict_apply (hym hE)]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h0] with z hz
      rintro ⟨hzE, hzP⟩
      exact hzP.ne' (hz hzE)
    exact habs.ae_le hheld
  · refine Measure.le_iff.2 fun T hTm => ?_
    -- the field is sampled from `lam` independently of the rest
    have hΦ1 : Measurable fun x : OuterTrial =>
        κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T) := by
      have hset : MeasurableSet {a : OuterTrial × PlaneField | (heldOf s a.1, a.2) ∈ T} :=
        (((measurable_heldOf s).comp measurable_fst).prodMk measurable_snd) hTm
      exact Kernel.measurable_kernel_prodMk_left
        (κ := κ'.comap (fun x : OuterTrial => (x.data, x.full))
          (measurable_trial_data.prodMk measurable_trial_full)) hset
    have hLHS' : (onSuccess (S.R δ' u D)).map (fun x => (heldOf s x, x.field)) T =
        ∫⁻ x in {x | x.test = true}, κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T) ∂(S.R δ u D) := by
      have hpm : Measurable fun x : OuterTrial => (heldOf s x, x.field) :=
        (measurable_heldOf s).prodMk measurable_trial_field
      have hY : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
      set W : Set ((DirectedPair × (Ray × Ray)) × ℝ) :=
        {a | (d a.1).test = true ∧
          (heldOf s (d a.1), f ((d a.1).data, (d a.1).full) (projIcc 0 1 zero_le_one a.2)) ∈ T} with hW
      have hWm : MeasurableSet W := by
        have hproj : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
        have h1 : Measurable fun a : (DirectedPair × (Ray × Ray)) × ℝ => d a.1 := hd.comp measurable_fst
        refine MeasurableSet.inter (h1 measurableSet_trial_test) ?_
        refine (((measurable_heldOf s).comp h1).prodMk (hf.comp (((measurable_trial_data.comp h1).prodMk
          (measurable_trial_full.comp h1)).prodMk (hproj.comp measurable_snd)))) hTm
      have h1 : (onSuccess (S.R δ' u D)).map (fun x => (heldOf s x, x.field)) T =
          S.μ.map (fun ω => ((S.X ω, S.Γ ω), S.U ω)) W := by
        rw [Measure.map_apply hpm hTm]
        unfold onSuccess Source.R
        rw [Measure.restrict_apply' measurableSet_trial_test,
          Measure.map_apply_of_aemeasurable hT' ((hpm hTm).inter measurableSet_trial_test),
          Measure.map_apply_of_aemeasurable (hY.prodMk S.hU) hWm]
        refine measure_congr (eventuallyEqSet_iff.2 ?_)
        filter_upwards [hdae] with ω hω
        have h2 : d (S.X ω, S.Γ ω) = withField 0 (S.trial δ' u D ω) := hω.symm.trans (hsame ω).1
        simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, hW, h2]
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨hb, ?_⟩
          rw [(hsame ω).2.1 hb] at ha
          exact ha
        · rintro ⟨hb, ha⟩
          refine ⟨?_, hb⟩
          rw [(hsame ω).2.1 hb]
          exact ha
      have h3 : (S.μ.map (fun ω => ((S.X ω, S.Γ ω), S.U ω))) W =
          ∫⁻ a, {a | (d a).test = true}.indicator
            (fun a => κ' ((d a).data, (d a).full) (Prod.mk (heldOf s (d a)) ⁻¹' T)) a
              ∂(S.μ.map (fun ω => (S.X ω, S.Γ ω))) := by
        rw [S.noise, Measure.prod_apply hWm]
        refine lintegral_congr fun a => ?_
        by_cases ha : (d a).test = true
        · rw [indicator_of_mem (show a ∈ {a | (d a).test = true} from ha), ← hfmap]
          have hfa : Measurable (f ((d a).data, (d a).full)) := hf.comp (measurable_const.prodMk measurable_id)
          have hE : MeasurableSet (Prod.mk (heldOf s (d a)) ⁻¹' T) := measurable_prodMk_left hTm
          have hproj : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
          have hvol : (volume.restrict (Ioo (0 : ℝ) 1)).map (projIcc (0 : ℝ) 1 zero_le_one) =
              (volume : Measure unitInterval) := by
            have h01 : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict unitInterval :=
              Measure.restrict_congr_set Ioo_ae_eq_Icc
            have hcoe : (volume : Measure unitInterval).map Subtype.val = volume.restrict unitInterval :=
              (measurePreserving_subtype_coe measurableSet_Icc).map_eq
            rw [h01, ← hcoe, Measure.map_map hproj measurable_subtype_coe]
            have hid : projIcc (0 : ℝ) 1 zero_le_one ∘ Subtype.val = id := by
              funext t
              exact projIcc_val zero_le_one t
            rw [hid, Measure.map_id]
          rw [← hvol, Measure.map_apply hfa hE, Measure.map_apply hproj (hfa hE)]
          congr 1
          ext v
          simp [hW, ha]
        · rw [indicator_of_notMem (show a ∉ {a | (d a).test = true} from ha)]
          have : Prod.mk a ⁻¹' W = ∅ := eq_empty_of_forall_notMem fun v hv => ha hv.1
          rw [this, measure_empty]
      have hΨ : Measurable fun x : OuterTrial => {x : OuterTrial | x.test = true}.indicator
          (fun x => κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T)) x :=
        hΦ1.indicator measurableSet_trial_test
      rw [h1, h3, ← lintegral_indicator measurableSet_trial_test]
      have h4 : (S.μ.map (fun ω => (S.X ω, S.Γ ω))).map d = (S.R δ u D).map (withField 0) := by
        rw [AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hY]
        unfold Source.R
        rw [AEMeasurable.map_map_of_aemeasurable hw.aemeasurable hT]
        exact Measure.map_congr (hdae.mono fun ω h => h.symm)
      have h5 : ∫⁻ x, {x : OuterTrial | x.test = true}.indicator
          (fun x => κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T)) x ∂((S.R δ u D).map (withField 0)) =
          ∫⁻ x, {x : OuterTrial | x.test = true}.indicator
            (fun x => κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T)) x ∂(S.R δ u D) := by
        rw [lintegral_map hΨ hw]
        rfl
      rw [← h5, ← h4, lintegral_map hΨ hd]
      rfl
    -- the success law is read through the moving law and then bounded by the Gaussian law
    set Φ : Seen × Curve → ℝ≥0∞ := fun w =>
      lam (w.1.1, pairAt s w.1.2.2 w.2) (Prod.mk (y w.1) ⁻¹' T) with hΦ
    have hΦm : Measurable Φ := by
      have hq : Measurable fun w : Seen × Curve => (w.1.1, pairAt s w.1.2.2 w.2) :=
        measurable_fst.fst.prodMk ((measurable_pairAt s).comp (measurable_fst.snd.snd.prodMk measurable_snd))
      have hset : MeasurableSet {a : (Seen × Curve) × PlaneField | (y a.1.1, a.2) ∈ T} :=
        ((hym.comp measurable_fst.fst).prodMk measurable_snd) hTm
      exact Kernel.measurable_kernel_prodMk_left (κ := lam.comap _ hq) hset
    have h1 : ∫⁻ x in {x | x.test = true}, κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T) ∂(S.R δ u D) =
        ∫⁻ w, Φ w ∂(ρ ⊗ₘ r) := by
      rw [← hσ, lintegral_map hΦm hGm]
      change ∫⁻ x, κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T) ∂R0 = _
      refine lintegral_congr_ae ?_
      filter_upwards [hsucc] with x hx
      have h2 : y (seenOf s x) = heldOf s x := by
        change (x.data.outer, x.data, pr x.full s) = (x.observation, x.data, pr x.full s)
        rw [hx.1]
      change lam (x.data, g (x.data, x.full)) _ = lam (x.data, pairAt s (pr x.crossing s) (pr x.crossing (!s))) _
      rw [pairAt_pr, ← hx.2]
      change _ = lam (x.data, x.crossing) (Prod.mk (y (seenOf s x)) ⁻¹' T)
      rw [h2]
    have h3 : ∀ᵐ z ∂ρ, ∫⁻ B, Φ (z, B) ∂r z ≤ Pos.indicator (fun z => N s (y z) (Prod.mk (y z) ⁻¹' T)) z := by
      filter_upwards [hr_eq, hbind ρ κ ⟨hρfin, hκp, hae, heq, hfl⟩] with z hz hb
      by_cases hP0 : z ∈ Pos
      · rw [indicator_of_mem hP0]
        have hpos : 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!s)) := by
          have h : 0 < r z univ := hP0
          rwa [hz, hr0, Measure.restrict_apply_univ] at h
        have hfm : Measurable fun B => lam (z.1, pairAt s z.2.2 B) :=
          lam.measurable.comp (measurable_const.prodMk
            ((measurable_pairAt s).comp (measurable_const.prodMk measurable_id)))
        have hE : MeasurableSet (Prod.mk (y z) ⁻¹' T) := measurable_prodMk_left hTm
        rw [← show (κ (z.1, z.2.2)).bind (fun B => lam (z.1, pairAt s z.2.2 B)) = N s (y z) from hb hpos,
          Measure.bind_apply hE hfm.aemeasurable, hz]
        exact setLIntegral_le_lintegral _ _
      · rw [indicator_of_notMem hP0]
        have h0 : r z = 0 := Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1 (not_lt.1 hP0))
        rw [h0, lintegral_zero_measure]
    have hNT : Measurable fun q : Held => N s q (Prod.mk q ⁻¹' T) := Kernel.measurable_kernel_prodMk_left hTm
    rw [hLHS', h1, Measure.lintegral_compProd hΦm]
    refine (lintegral_mono_ae h3).trans (le_of_eq ?_)
    rw [lintegral_indicator hPosm, Measure.compProd_apply hTm, hν, lintegral_map hNT hym]

#print axioms flowClause_of_restrict
#print axioms flowClause_of_movingLaw
#print axioms domination_of_pieces

end IGBlueprint.E3
