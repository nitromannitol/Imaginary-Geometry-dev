import IGBlueprint.Lib.N80_4FinBse
import IGBlueprint.Lib.N80_4FinCde
import IGBlueprint.Lib.N80_4FinTrj
import IGBlueprint.Lib.N80_4FinStp
import IGBlueprint.Lib.N80_4FinGlu
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N4_6Transfer
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import IGBlueprint.Lib.N2_3Patch

/-! # Node 80.5: `CoupledExtension`: a chain of cuts carries one field, coupled along its whole tail

Taken over from the other group, `80.4/P40_coupledExtension.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

/-- `GrowthCode` (it follows from `joint_law_measurable` of 79.1, c3): the joint law of the field
code and of the grown cut depends measurably on the cut and the level. -/
def GrowthCode (p : PairParameters) : Prop :=
  ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
    (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
      (fun h => (IGBlueprint.Lib.N79_1Field.code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ

/-- Given the whole tail of cuts from `n + 1` on, the cut `n` and the field off the cut `n + 1` are the growth of a field
with the law of the cut `n + 1`, and that field. -/
def TailCoupled (p : PairParameters) (M : OuterObservation) (s : ℕ → ℝ)
    (R : Measure (markedHistory M)) : Prop :=
  ∀ n, Conditional R (fun x => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
    (fun T Q => HasLawOn Q (fun y => (y.1, restrictField (T 0).window y.2))
      (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h))))

/-- PIECE `CoupledExtension`: `FieldExtension` with a stronger conclusion. The hypotheses are those of `FieldExtension`, word
for word. The field has the law of each cut given the WHOLE tail of cuts from it on, and each cut is the growth, in this same
field, of the next larger one. -/
def CoupledExtension (p : PairParameters) : Prop :=
  N79_1 → ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → StrictMono s →
    Tendsto s atTop atTop → ∀ Q : Measure (ℕ → AnnularCut), SigmaFinite Q →
    (∀ n, SigmaFinite (Q.map fun I => I n)) →
    (∀ᵐ I ∂Q, (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) ∧
      (⋃ n, (I n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) →
    (∀ i n, i < n → Given Q (fun I => I n) (fun I => I i) (fun J => J.growthLaw p (s i))) →
    (∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) →
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      (∀ n, Conditional R (fun x => fun k => x.1 (n + k)) id
        (fun T P => HasLawOn P (fun x => restrictField (T 0).window x.2) ((T 0).gaussian p))) ∧
      TailCoupled p M s R

namespace Piece

open IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Cross

/-- The same disintegration gives the conditional law of any measurable function of the point: it is the image of
the disintegrating kernel. -/
theorem given_map {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (R : Measure Ω)
    (F : Ω → X) (hF : Measurable F) (G : Ω → Y) (hG : Measurable G) (K : Kernel X Ω) [IsMarkovKernel K]
    (hKR : ∀ G : X × Ω → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (F ω, ω) ∂ R = ∫⁻ x, ∫⁻ ω, G (x, ω) ∂K x ∂(R.map F)) :
    Given R F G ⇑(kmap K (fun z : X × Ω => G z.2) (hG.comp measurable_snd)) := by
  obtain ⟨h1, -, -, -, hrect⟩ := given_of_disint R F hF K hKR
  refine ⟨h1, hG.aemeasurable, (kmap K (fun z : X × Ω => G z.2) (hG.comp measurable_snd)).measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  have e2 : ∀ x, kmap K (fun z : X × Ω => G z.2) (hG.comp measurable_snd) x B = K x (G ⁻¹' B) := fun x => by
    rw [kmap_apply]
    exact Measure.map_apply hG hB
  exact (hrect A (G ⁻¹' B) hA (hG hB)).trans (lintegral_congr fun ω => (e2 (F ω)).symm)

/-! ### Codes and windows -/

section Link

variable {A : Type} [MeasurableSpace A]

/-- Ionescu-Tulcea's theorem for a chain of codes linked by masks: given the code laws of the cuts and the joint
laws of each code with the masked code of the next smaller cut, there is one joint law of all cuts and codes. Under
it, the code of each cut has its code law given the whole tail of cuts from it on, and each cut with the code of the
next larger cut has the joint law given the tail of cuts from the larger one on. -/
theorem chain_exists_tail [StandardBorelSpace A] (m : A × Code → Code) (hm : Measurable m)
    (κC : ℕ → Kernel A Code) [∀ n, IsMarkovKernel (κC n)] (Γ : ℕ → Kernel A (Code × A))
    [∀ n, IsMarkovKernel (Γ n)] (Q : Measure (ℕ → A)) [SFinite Q]
    (hstep : ∀ n (φ : (ℕ → A) × (A × Code) → ℝ≥0∞), Measurable φ →
      ∫⁻ I, ∫⁻ c, φ (fun k => I (n + 1 + k), (I n, c)) ∂κC n (I n) ∂Q =
        ∫⁻ I, ∫⁻ z, φ (fun k => I (n + 1 + k), (linkMap m z).1) ∂Γ n (I (n + 1)) ∂Q)
    (hmarg : ∀ n (ψ : (ℕ → A) × Code → ℝ≥0∞), Measurable ψ →
      ∫⁻ I, ∫⁻ z, ψ (fun k => I (n + 1 + k), z.1) ∂Γ n (I (n + 1)) ∂Q =
        ∫⁻ I, ∫⁻ c, ψ (fun k => I (n + 1 + k), c) ∂κC (n + 1) (I (n + 1)) ∂Q) :
    ∃ P : Measure ((ℕ → A) × (ℕ → Code)), P.map Prod.fst = Q ∧
      (∀ n (f : A × Code → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂κC n (I n) ∂Q) ∧
      (∀ᵐ x ∂P, ∀ n, x.2 n = m (x.1 n, x.2 (n + 1))) ∧
      (∀ n (g : (ℕ → A) × Code → ℝ≥0∞), Measurable g →
        ∫⁻ x, g (fun k => x.1 (n + k), x.2 n) ∂P = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κC n (I n) ∂Q) ∧
      ∀ n (F : (ℕ → A) × (A × Code) → ℝ≥0∞), Measurable F →
        ∫⁻ x, F (fun k => x.1 (n + 1 + k), (x.1 n, x.2 (n + 1))) ∂P =
          ∫⁻ I, ∫⁻ z, F (fun k => I (n + 1 + k), (z.2, z.1)) ∂Γ n (I (n + 1)) ∂Q := by
  have hconst : Measurable fun z : (ℕ → A) × Code => fun _ : Finset.Iic 0 => z :=
    Measurable.of_eval fun _ => measurable_id
  obtain ⟨κ0, hκ0⟩ : ∃ κ0 : Kernel (ℕ → A) Code, κ0 = (κC 0).comap (fun I => I 0) (measurable_pi_apply 0) :=
    ⟨_, rfl⟩
  have : IsMarkovKernel κ0 := by rw [hκ0]; infer_instance
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Measure (Π _ : Finset.Iic 0, (ℕ → A) × Code),
      μ₀ = (Q ⊗ₘ κ0).map fun z _ => z := ⟨_, rfl⟩
  have : SFinite μ₀ := by rw [hμ₀]; infer_instance
  obtain ⟨P', hP'⟩ : ∃ P' : Measure (ℕ → (ℕ → A) × Code), P' = trajOf (chainK fun n => lamK m (Γ n)) μ₀ :=
    ⟨_, rfl⟩
  have h0 : P'.map (fun x => x 0) = Q ⊗ₘ κ0 := by
    rw [hP', map_trajOf_zero, hμ₀, Measure.map_map (measurable_pi_apply _) hconst]
    exact Measure.map_id
  have hstepP : ∀ n (G : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) → ℝ≥0∞), Measurable G →
      ∫⁻ x, G (x 0, x n, x (n + 1)) ∂P' =
        ∫⁻ x, ∫⁻ c, G (x 0, x n, ((x 0).1, c)) ∂lamK m (Γ n) ((x 0).1 (n + 1), ((x 0).1 n, (x n).2)) ∂P' := by
    intro n G hG
    rw [hP']
    exact lintegral_chain_step (fun n => lamK m (Γ n)) μ₀ n G hG
  have H : ∀ n (g : (ℕ → A) × Code → ℝ≥0∞), Measurable g →
      ∫⁻ x, g (fun k => (x 0).1 (n + k), (x n).2) ∂P' = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κC n (I n) ∂Q := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have hG : Measurable fun y : (ℕ → A) × Code => g (fun k => y.1 (0 + k), y.2) :=
        hg.comp ((Measurable.of_eval (f := fun y : (ℕ → A) × Code => fun k => y.1 (0 + k))
          fun k => (measurable_pi_apply (0 + k)).comp measurable_fst).prodMk measurable_snd)
      calc ∫⁻ x, g (fun k => (x 0).1 (0 + k), (x 0).2) ∂P'
          = ∫⁻ y, g (fun k => y.1 (0 + k), y.2) ∂P'.map (fun x => x 0) :=
            (lintegral_map hG (measurable_pi_apply 0)).symm
        _ = ∫⁻ y, g (fun k => y.1 (0 + k), y.2) ∂(Q ⊗ₘ κ0) := by rw [h0]
        _ = ∫⁻ I, ∫⁻ c, g (fun k => I (0 + k), c) ∂κ0 I ∂Q := Measure.lintegral_compProd hG
        _ = _ := by rw [hκ0]; rfl
    | succ n ih =>
      intro g hg
      exact (chain_J m hm (Γ n) (κC n) Q P' n (hstepP n) ih (hstep n) (fun u => g (u.1, u.2.2))
        (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).trans (hmarg n g hg)
  have hmask : ∀ n, ∀ᵐ x ∂P', (x n).2 = m ((x 0).1 n, (x (n + 1)).2) := by
    intro n
    have hB : MeasurableSet {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)} :=
      measurableSet_code_eq (measurable_snd.comp measurable_fst)
        (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hz : ∀ z : Code × A,
        {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞) (linkMap m z) = 0 :=
      fun z => by
        have hmem : linkMap m z ∈ {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)} := rfl
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem) _
    have hJ := chain_J m hm (Γ n) (κC n) Q P' n (hstepP n) (H n) (hstep n)
      (fun u => {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞) u.2)
      ((measurable_one.indicator hB.compl).comp measurable_snd)
    have hmx : Measurable fun x : ℕ → (ℕ → A) × Code => (((x 0).1 n, (x n).2), (x (n + 1)).2) :=
      (((measurable_pi_apply n).comp (measurable_fst.comp (measurable_pi_apply 0))).prodMk
        (measurable_snd.comp (measurable_pi_apply n))).prodMk (measurable_snd.comp (measurable_pi_apply (n + 1)))
    have h1 : ∫⁻ x, {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞)
        (((x 0).1 n, (x n).2), (x (n + 1)).2) ∂P' = 0 :=
      hJ.trans ((lintegral_congr fun I => (lintegral_congr fun z => hz z).trans lintegral_zero).trans
        lintegral_zero)
    have h2 := (lintegral_eq_zero_iff ((measurable_one.indicator hB.compl).comp hmx)).1 h1
    filter_upwards [h2] with x hx
    by_contra hne
    have hmem : (((x 0).1 n, (x n).2), (x (n + 1)).2) ∈ {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ := hne
    have hx' : {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞)
        (((x 0).1 n, (x n).2), (x (n + 1)).2) = 0 := hx
    rw [Set.indicator_of_mem hmem] at hx'
    simp at hx'
  have hΦ : Measurable fun x : ℕ → (ℕ → A) × Code => ((x 0).1, fun n => (x n).2) :=
    (measurable_fst.comp (measurable_pi_apply 0)).prodMk
      (Measurable.of_eval (f := fun x : ℕ → (ℕ → A) × Code => fun n => (x n).2)
        fun n => measurable_snd.comp (measurable_pi_apply n))
  refine ⟨P'.map fun x => ((x 0).1, fun n => (x n).2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    have e : (Prod.fst ∘ fun x : ℕ → (ℕ → A) × Code => ((x 0).1, fun n => (x n).2)) =
        Prod.fst ∘ fun x => x 0 := rfl
    rw [e, ← Measure.map_map measurable_fst (measurable_pi_apply 0), h0]
    exact Measure.fst_compProd Q κ0
  · intro n f hf
    have hf' : Measurable fun y : (ℕ → A) × (ℕ → Code) => f (y.1 n, y.2 n) :=
      hf.comp (((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd))
    exact (lintegral_map hf' hΦ).trans
      (H n (fun w => f (w.1 0, w.2)) (hf.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)))
  · have hS : MeasurableSet {y : (ℕ → A) × (ℕ → Code) | ∀ n, y.2 n = m (y.1 n, y.2 (n + 1))} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_code_eq ((measurable_pi_apply n).comp measurable_snd)
        (hm.comp (((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply (n + 1)).comp measurable_snd)))
    rw [ae_map_iff hΦ.aemeasurable hS]
    filter_upwards [ae_all_iff.2 hmask] with x hx
    exact hx
  · intro n g hg
    have ht : Measurable fun y : (ℕ → A) × (ℕ → Code) => fun k => y.1 (n + k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (n + k)).comp measurable_fst
    have hg' : Measurable fun y : (ℕ → A) × (ℕ → Code) => g (fun k => y.1 (n + k), y.2 n) :=
      hg.comp (ht.prodMk ((measurable_pi_apply n).comp measurable_snd))
    exact (lintegral_map hg' hΦ).trans (H n g hg)
  · intro n F hF
    have ht : Measurable fun y : (ℕ → A) × (ℕ → Code) => fun k => y.1 (n + 1 + k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (n + 1 + k)).comp measurable_fst
    have hF' : Measurable fun y : (ℕ → A) × (ℕ → Code) => F (fun k => y.1 (n + 1 + k), (y.1 n, y.2 (n + 1))) :=
      hF.comp (ht.prodMk
        (((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply (n + 1)).comp measurable_snd)))
    have hF2 : Measurable fun u : (ℕ → A) × ((A × Code) × Code) => F (u.1, (u.2.1.1, u.2.2)) :=
      hF.comp (measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
    exact (lintegral_map hF' hΦ).trans (chain_J m hm (Γ n) (κC n) Q P' n (hstepP n) (H n) (hstep n) _ hF2)

end Link

/-- A Markov kernel version of the joint law of the code and the grown cut. -/
theorem exists_growthKernel (p : PairParameters) (hLaw : LawCode p)
    (hGrow : ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
      (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
      AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
        (fun h => (code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ)
    [Nonempty AnnularCut] (ν : Measure AnnularCut) [SigmaFinite ν] (s' : ℝ)
    (hgood : ∀ᵐ J ∂ν, GoodCut p J ∧ s' ∈ Ioo 0 J.modulus) :
    ∃ Γ : Kernel AnnularCut (Code × AnnularCut), IsMarkovKernel Γ ∧
      ∀ᵐ J ∂ν, Γ J = (J.gaussian p).map (fun h => (code J.window h, J.unselectedGrowth p s' h)) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hg : Measurable fun J : AnnularCut => (J, s') := measurable_id.prodMk measurable_const
  have hae2 : ∀ᵐ z ∂(ν.toFinite.map fun J : AnnularCut => (J, s')),
      GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus :=
    ae_map_of_ae _ hg (by rw [ae_toFinite]; exact hgood)
  have hmeas := (hGrow _ inferInstance hae2).comp_measurable hg
  have hprob := prob_of_good p hLaw ν (hgood.mono fun J h => h.1)
  exact exists_version ν (fun J => (J.gaussian p).map (fun h => (code J.window h, J.unselectedGrowth p s' h)))
    (hmeas.mono_ac (absolutelyContinuous_toFinite ν)) (hprob.mono fun J _ => inferInstance)

/-- The chain of codes: Ionescu-Tulcea's theorem, started from the law of the cuts and the code law of the first
cut, with the step that extends the code of a cut to the code of the next larger cut. The code of each cut has
its code law given the whole tail of cuts from it on, and each cut with the code of the next larger cut has the
joint law of the growth and the code given the tail of cuts from the larger one on. -/
theorem exists_chain (p : PairParameters) (hp : p.good) (hLaw : LawCode p)
    (hGrow : ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
      (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
      AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
        (fun h => (code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ)
    (hN : N79_1) (M : OuterObservation) (hM : M.good) (hm : M.matched p) (s : ℕ → ℝ)
    (hs0 : ∀ n, 0 < s n) (hsm : StrictMono s) (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q]
    (hQn : ∀ n, SigmaFinite (Q.map fun I => I n)) (hae : ∀ᵐ I ∂Q, ChainAE M s I)
    (hmk : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) :
    ∃ P : Measure ((ℕ → AnnularCut) × (ℕ → Code)), P.map Prod.fst = Q ∧
      (∀ n (f : AnnularCut × Code → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) ∧
      (∀ᵐ x ∂P, ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) ∧ GoodF M (x.1 n) (x.2 n)) ∧
      (∀ n (g : (ℕ → AnnularCut) × Code → ℝ≥0∞), Measurable g →
        ∫⁻ x, g (fun k => x.1 (n + k), x.2 n) ∂P =
          ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) ∧
      ∃ Γ' : ℕ → Kernel AnnularCut (AnnularCut × Code), (∀ n, IsMarkovKernel (Γ' n)) ∧
        (∀ n, ∀ᵐ I ∂Q, AEMeasurable ((I (n + 1)).unselectedGrowth p (s n)) ((I (n + 1)).gaussian p) ∧
          Γ' n (I (n + 1)) = ((I (n + 1)).gaussian p).map
            (fun h => ((I (n + 1)).unselectedGrowth p (s n) h, code (I (n + 1)).window h))) ∧
        ∀ n (F : (ℕ → AnnularCut) × (AnnularCut × Code) → ℝ≥0∞), Measurable F →
          ∫⁻ x, F (fun k => x.1 (n + 1 + k), (x.1 n, x.2 (n + 1))) ∂P =
            ∫⁻ I, ∫⁻ z, F (fun k => I (n + 1 + k), z) ∂Γ' n (I (n + 1)) ∂Q := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hneC : Nonempty AnnularCut := ⟨AnnularCut.mk M M.paths.1 0 0 0 0⟩
  have hn : ∀ k, Measurable fun I : ℕ → AnnularCut => I k := fun k => measurable_pi_apply k
  have hgood := good_of_chain p M hm s Q hae
  choose κC hκCM hκC using fun k => @exists_codeKernel p hLaw _ (hQn k) ((hgood k).mono fun J hJ => hJ.1)
  have hgrowAE : ∀ n, ∀ᵐ J ∂(Q.map fun I => I (n + 1)), GoodCut p J ∧ s n ∈ Ioo 0 J.modulus := by
    intro n
    refine ae_map_of_ae Q (hn (n + 1)) ?_
    filter_upwards [hae] with I hI
    obtain ⟨hmk1, hsep, hout, hmod⟩ := hI.1 (n + 1)
    refine ⟨⟨hmk1, hsep, by rw [hout]; exact hm⟩, ⟨hs0 n, ?_⟩⟩
    rw [hmod]; exact hsm (Nat.lt_succ_self n)
  choose Γ hΓM hΓ using fun n => @exists_growthKernel p hLaw hGrow hneC _ (hQn (n + 1)) (s n) (hgrowAE n)
  have hprob : ∀ n, ∀ᵐ J ∂(Q.map fun I => I n), IsProbabilityMeasure (J.gaussian p) := fun n =>
    @prob_of_good p hLaw _ (hQn n) ((hgood n).mono fun J hJ => hJ.1)
  have hI : ∀ n, ∀ᵐ I ∂Q, GoodCut p (I (n + 1)) ∧ (I (n + 1)).outer = M ∧ s n ∈ Ioo 0 (I (n + 1)).modulus ∧
      IsProbabilityMeasure ((I (n + 1)).gaussian p) ∧
      Γ n (I (n + 1)) = ((I (n + 1)).gaussian p).map
        (fun h => (code (I (n + 1)).window h, (I (n + 1)).unselectedGrowth p (s n) h)) ∧
      κC (n + 1) (I (n + 1)) = ((I (n + 1)).gaussian p).map (code (I (n + 1)).window) := by
    intro n
    filter_upwards [ae_of_ae_map (hn (n + 1)).aemeasurable (hgood (n + 1)),
      ae_of_ae_map (hn (n + 1)).aemeasurable (hgrowAE n), ae_of_ae_map (hn (n + 1)).aemeasurable (hprob (n + 1)),
      ae_of_ae_map (hn (n + 1)).aemeasurable (hΓ n), ae_of_ae_map (hn (n + 1)).aemeasurable (hκC (n + 1))]
      with I h1 h2 h3 h4 h5
    exact ⟨h1.1, h1.2.1, h2.2, h3, h4, h5⟩
  have hmk' : ∀ n (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (n + 1 + k), I n) ∂Q =
        ∫⁻ I, ∫⁻ z, f (fun k => I (n + 1 + k), z.2) ∂Γ n (I (n + 1)) ∂Q := by
    intro n f hf
    refine (hmk n f hf).trans (lintegral_congr_ae ?_)
    filter_upwards [hI n] with I hI'
    obtain ⟨hg, -, hs', -, hΓI, -⟩ := hI'
    rw [hΓI]
    exact (lintegral_growth p hp hN hg hs' (fun J => f (fun k => I (n + 1 + k), J))
      (hf.comp measurable_prodMk_left)).symm
  have hNex : ∀ k, ∃ N : Set AnnularCut, MeasurableSet N ∧ (Q.map fun I => I k) N = 0 ∧
      ∀ J ∉ N, κC k J = (J.gaussian p).map (code J.window) := by
    intro k
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hκC k))
    exact ⟨N, hNm, hN0, fun J hJ => Classical.byContradiction fun hne => hJ (hsub hne)⟩
  choose Nn hNm hN0 hκN using hNex
  have hnull : ∀ n, ∀ᵐ I ∂Q, ∀ᵐ h ∂(I (n + 1)).gaussian p, (I (n + 1)).unselectedGrowth p (s n) h ∉ Nn n := by
    intro n
    have hind : Measurable ((Nn n).indicator (1 : AnnularCut → ℝ≥0∞)) := measurable_one.indicator (hNm n)
    have h0 : ∫⁻ I, (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) (I n) ∂Q = 0 :=
      (lintegral_map hind (hn n)).symm.trans (by rw [lintegral_indicator_one (hNm n)]; exact hN0 n)
    have h1 : ∫⁻ I, ∫⁻ z, (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) z.2 ∂Γ n (I (n + 1)) ∂Q = 0 :=
      (hmk' n (fun u => (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) u.2) (hind.comp measurable_snd)).symm.trans h0
    have hmeasK : Measurable fun I : ℕ → AnnularCut =>
        ∫⁻ z, (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) z.2 ∂Γ n (I (n + 1)) :=
      (Measurable.lintegral_kernel (κ := Γ n) (hind.comp measurable_snd)).comp (hn (n + 1))
    have h2 := (lintegral_eq_zero_iff hmeasK).1 h1
    filter_upwards [h2, hI n] with I hI1 hI2
    obtain ⟨hg, -, hs', -, hΓI, -⟩ := hI2
    have hpair := aemeasurable_pair p hp hN hg hs'
    have e1 : ∫⁻ z, (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) z.2 ∂Γ n (I (n + 1)) = 0 := hI1
    have e2 := (lintegral_eq_zero_iff (hind.comp measurable_snd)).1 e1
    rw [hΓI] at e2
    filter_upwards [ae_of_ae_map hpair e2] with h hh hmem
    have hh' : (Nn n).indicator (1 : AnnularCut → ℝ≥0∞) ((I (n + 1)).unselectedGrowth p (s n) h) = 0 := hh
    rw [Set.indicator_of_mem hmem] at hh'
    simp at hh'
  have hstep : ∀ n (φ : (ℕ → AnnularCut) × (AnnularCut × Code) → ℝ≥0∞), Measurable φ →
      ∫⁻ I, ∫⁻ c, φ (fun k => I (n + 1 + k), (I n, c)) ∂κC n (I n) ∂Q =
        ∫⁻ I, ∫⁻ z, φ (fun k => I (n + 1 + k), (linkMap (fun z : AnnularCut × Code => maskF M z.1 z.2) z).1)
          ∂Γ n (I (n + 1)) ∂Q := by
    intro n φ hφ
    have hΦ1 : Measurable fun w : (ℕ → AnnularCut) × AnnularCut => ∫⁻ c, φ (w.1, (w.2, c)) ∂κC n w.2 :=
      Measurable.lintegral_kernel_prod_right' (κ := (κC n).comap Prod.snd measurable_snd)
        (f := fun q : ((ℕ → AnnularCut) × AnnularCut) × Code => φ (q.1.1, (q.1.2, q.2)))
        (hφ.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    refine (hmk' n _ hΦ1).trans (lintegral_congr_ae ?_)
    filter_upwards [hI n, hnull n] with I hI' hGN
    obtain ⟨hg, hout, hs', hpr, hΓI, -⟩ := hI'
    rw [hΓI]
    have hpair := aemeasurable_pair p hp hN hg hs'
    have hpr1 : Measurable fun z : Code × AnnularCut =>
        ((fun k => I (n + 1 + k), z.2) : (ℕ → AnnularCut) × AnnularCut) :=
      measurable_const.prodMk measurable_snd
    have h1m : Measurable fun z : Code × AnnularCut => ∫⁻ c, φ (fun k => I (n + 1 + k), (z.2, c)) ∂κC n z.2 :=
      Measurable.comp (g := fun w : (ℕ → AnnularCut) × AnnularCut => ∫⁻ c, φ (w.1, (w.2, c)) ∂κC n w.2)
        (f := fun z : Code × AnnularCut => ((fun k => I (n + 1 + k), z.2) : (ℕ → AnnularCut) × AnnularCut))
        hΦ1 hpr1
    have hsw : Measurable fun z : Code × AnnularCut => maskF M z.2 z.1 :=
      Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
        (f := fun z : Code × AnnularCut => (z.2, z.1)) (measurable_maskF M) measurable_swap
    have hpr2 : Measurable fun z : Code × AnnularCut =>
        ((fun k => I (n + 1 + k), (z.2, maskF M z.2 z.1)) : (ℕ → AnnularCut) × (AnnularCut × Code)) :=
      measurable_const.prodMk (measurable_snd.prodMk hsw)
    have h2m : Measurable fun z : Code × AnnularCut =>
        φ (fun k => I (n + 1 + k), (z.2, maskF M z.2 z.1)) :=
      Measurable.comp (g := φ) (f := fun z : Code × AnnularCut =>
        ((fun k => I (n + 1 + k), (z.2, maskF M z.2 z.1)) : (ℕ → AnnularCut) × (AnnularCut × Code))) hφ hpr2
    have k1 : ∫⁻ z, ∫⁻ c, φ (fun k => I (n + 1 + k), (z.2, c)) ∂κC n z.2
          ∂((I (n + 1)).gaussian p).map
            (fun h => (code (I (n + 1)).window h, (I (n + 1)).unselectedGrowth p (s n) h)) =
        ∫⁻ h, ∫⁻ c, φ (fun k => I (n + 1 + k), ((I (n + 1)).unselectedGrowth p (s n) h, c))
          ∂κC n ((I (n + 1)).unselectedGrowth p (s n) h) ∂(I (n + 1)).gaussian p :=
      lintegral_map' h1m.aemeasurable hpair
    have hφw : Measurable fun w : AnnularCut × Code => φ (fun k => I (n + 1 + k), w) :=
      Measurable.comp (g := φ) (f := fun w : AnnularCut × Code =>
        ((fun k => I (n + 1 + k), w) : (ℕ → AnnularCut) × (AnnularCut × Code))) hφ measurable_prodMk_left
    have k2 := growth_step p hp hN M hg hout hs' hpr (κC n) (hκCM n) (hκN n) hGN
      (fun w => φ (fun k => I (n + 1 + k), w)) hφw
    have k3 : ∫⁻ h, φ (fun k => I (n + 1 + k), ((I (n + 1)).unselectedGrowth p (s n) h,
          maskF M ((I (n + 1)).unselectedGrowth p (s n) h) (code (I (n + 1)).window h))) ∂(I (n + 1)).gaussian p =
        ∫⁻ z, φ (fun k => I (n + 1 + k), (z.2, maskF M z.2 z.1))
          ∂((I (n + 1)).gaussian p).map
            (fun h => (code (I (n + 1)).window h, (I (n + 1)).unselectedGrowth p (s n) h)) :=
      (lintegral_map' h2m.aemeasurable hpair).symm
    exact k1.trans (k2.trans k3)
  have hmarg : ∀ n (ψ : (ℕ → AnnularCut) × Code → ℝ≥0∞), Measurable ψ →
      ∫⁻ I, ∫⁻ z, ψ (fun k => I (n + 1 + k), z.1) ∂Γ n (I (n + 1)) ∂Q =
        ∫⁻ I, ∫⁻ c, ψ (fun k => I (n + 1 + k), c) ∂κC (n + 1) (I (n + 1)) ∂Q := by
    intro n ψ hψ
    refine lintegral_congr_ae ?_
    filter_upwards [hI n] with I hI'
    obtain ⟨hg, -, hs', -, hΓI, hκI⟩ := hI'
    rw [hΓI, hκI]
    have hm2 : Measurable fun c : Code => ψ (fun k => I (n + 1 + k), c) :=
      Measurable.comp (g := ψ) (f := fun c : Code => ((fun k => I (n + 1 + k), c) : (ℕ → AnnularCut) × Code))
        hψ measurable_prodMk_left
    have hm1 : Measurable fun z : Code × AnnularCut => ψ (fun k => I (n + 1 + k), z.1) :=
      Measurable.comp (g := fun c : Code => ψ (fun k => I (n + 1 + k), c)) (f := fun z : Code × AnnularCut => z.1)
        hm2 measurable_fst
    exact (lintegral_map' hm1.aemeasurable (aemeasurable_pair p hp hN hg hs')).trans
      (lintegral_map hm2 (measurable_code _)).symm
  obtain ⟨P, hP1, hP2, hP3, hPA, hPB⟩ := chain_exists_tail (fun z : AnnularCut × Code => maskF M z.1 z.2)
    (measurable_maskF M) κC Γ Q hstep hmarg
  have hP2' : ∀ n (f : AnnularCut × Code → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q :=
    fun n f hf => (hP2 n f hf).trans (lintegral_congr_ae ((ae_of_ae_map (hn n).aemeasurable (hκC n)).mono
      fun I h => congrArg (fun μ => ∫⁻ c, f (I n, c) ∂μ) h))
  have hPA' : ∀ n (g : (ℕ → AnnularCut) × Code → ℝ≥0∞), Measurable g →
      ∫⁻ x, g (fun k => x.1 (n + k), x.2 n) ∂P =
        ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂((I n).gaussian p).map (code (I n).window) ∂Q :=
    fun n g hg => (hPA n g hg).trans (lintegral_congr_ae ((ae_of_ae_map (hn n).aemeasurable (hκC n)).mono
      fun I h => congrArg (fun μ => ∫⁻ c, g (fun k => I (n + k), c) ∂μ) h))
  set S : Set (AnnularCut × Code) := {z | GoodF M z.1 z.2} with hSd
  have hS : MeasurableSet S := measurableSet_goodF M
  have hind : Measurable (Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞)) := measurable_one.indicator hS.compl
  have hGoodF : ∀ n, ∀ᵐ x ∂P, GoodF M (x.1 n) (x.2 n) := by
    intro n
    have h0 : ∫⁻ x, Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (x.1 n, x.2 n) ∂P = 0 := by
      refine (hP2' n _ hind).trans ?_
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hae] with I hI'
      have hout : (I n).outer = M := (hI'.1 n).2.2.1
      have e : ∀ h, Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (I n, code (I n).window h) = 0 := fun h => by
        have hmem : (I n, code (I n).window h) ∈ S := goodF_code hout h
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem) _
      calc _ = ∫⁻ h, Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (I n, code (I n).window h) ∂(I n).gaussian p :=
            lintegral_map (f := fun c : Code => Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (I n, c))
              (g := code (I n).window)
              (Measurable.comp (g := Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞))
                (f := fun c : Code => ((I n, c) : AnnularCut × Code)) hind measurable_prodMk_left)
              (measurable_code _)
        _ = ∫⁻ _, 0 ∂(I n).gaussian p := lintegral_congr e
        _ = 0 := lintegral_zero
    have hpm : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => (x.1 n, x.2 n) :=
      ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
    have h2 := (lintegral_eq_zero_iff (hind.comp hpm)).1 h0
    filter_upwards [h2] with x hx
    by_contra hne
    have hmem : (x.1 n, x.2 n) ∈ Sᶜ := hne
    have hx' : Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (x.1 n, x.2 n) = 0 := hx
    rw [Set.indicator_of_mem hmem] at hx'
    simp at hx'
  have hsw2 : Measurable fun z : AnnularCut × (Code × AnnularCut) => (z.2.2, z.2.1) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  refine ⟨P, hP1, hP2', ?_, hPA', fun n => kmap (Γ n) _ hsw2, fun n => inferInstance, fun n => ?_,
    fun n F hF => ?_⟩
  · filter_upwards [hP3, ae_all_iff.2 hGoodF] with x h1 h2 n
    exact ⟨h1 n, h2 n⟩
  · filter_upwards [hI n] with I hI'
    obtain ⟨hg, -, hs', -, hΓI, -⟩ := hI'
    have hsw : Measurable fun z : Code × AnnularCut => (z.2, z.1) := measurable_snd.prodMk measurable_fst
    refine ⟨((hN p (I (n + 1)) hp hg.1 hg.2.1 hg.2.2).2.2.2.2.2.2.2 (s n) hs').1.1, ?_⟩
    rw [kmap_apply, hΓI]
    exact AEMeasurable.map_map_of_aemeasurable hsw.aemeasurable (aemeasurable_pair p hp hN hg hs')
  · exact (hPB n F hF).trans (lintegral_congr fun I => (lintegral_kmap (Γ n) _ hsw2 (I (n + 1))
      (fun z => F (fun k => I (n + 1 + k), z)) (hF.comp measurable_prodMk_left)).symm)

/-! ### Gluing the chain of codes -/

/-- The chain of codes glues to one field on the punctured domain, whose codes on the windows of the cuts are the
codes of the chain. -/
theorem exists_field2 (M : OuterObservation) (s : ℕ → ℝ) (Q : Measure (ℕ → AnnularCut))
    (hae : ∀ᵐ I ∂Q, ChainAE M s I) (P : Measure ((ℕ → AnnularCut) × (ℕ → Code))) (hP1 : P.map Prod.fst = Q)
    (hP3 : ∀ᵐ x ∂P, ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) ∧ GoodF M (x.1 n) (x.2 n)) :
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      ∀ f : (ℕ → AnnularCut) × (ℕ → Code) → ℝ≥0∞, Measurable f →
        ∫⁻ y, f (y.1, fun n => maskF M (y.1 n) (code (Uinf M) y.2)) ∂ R = ∫⁻ x, f x ∂P := by
  have hae' : ∀ᵐ x ∂P, ChainAE M s x.1 := by
    rw [← hP1] at hae
    exact ae_of_ae_map measurable_fst.aemeasurable hae
  have hkey : ∀ᵐ x ∂P, ∀ n, maskF M (x.1 n) (code (Uinf M) (decode (Uinf M) (tot M x))) = x.2 n := by
    filter_upwards [hae', hP3] with x hC hx n
    have h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) := fun n => (hx n).1
    have h3' : ∀ n, GoodF M (x.1 n) (x.2 n) := fun n => (hx n).2
    obtain ⟨g, hg⟩ := tot_mem_range hC h3 h3'
    rw [← hg, decode_code, hg]
    exact maskF_tot hC h3 h3' n
  have hΦ : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) =>
      ((x.1, decode (Uinf M) (tot M x)) : markedHistory M) :=
    measurable_fst.prodMk ((measurable_decode _).comp (measurable_tot M))
  have hrc : Measurable fun y : markedHistory M =>
      ((y.1, fun n => maskF M (y.1 n) (code (Uinf M) y.2)) : (ℕ → AnnularCut) × (ℕ → Code)) := by
    have hc : Measurable fun y : markedHistory M => code (Uinf M) y.2 :=
      Measurable.comp (g := code (Uinf M)) (f := fun y : markedHistory M => y.2) (measurable_code _)
        measurable_snd
    have hrcn : ∀ n, Measurable fun y : markedHistory M => maskF M (y.1 n) (code (Uinf M) y.2) := fun n =>
      Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
        (f := fun y : markedHistory M => ((y.1 n, code (Uinf M) y.2) : AnnularCut × Code))
        (measurable_maskF M) (((measurable_pi_apply n).comp measurable_fst).prodMk hc)
    have hpi : Measurable fun y : markedHistory M => fun n => maskF M (y.1 n) (code (Uinf M) y.2) :=
      measurable_pi_iff.2 hrcn
    exact measurable_fst.prodMk hpi
  refine ⟨P.map fun x => ((x.1, decode (Uinf M) (tot M x)) : markedHistory M), ?_, fun f hf => ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact hP1
  · have hg : Measurable fun y : markedHistory M => f (y.1, fun n => maskF M (y.1 n) (code (Uinf M) y.2)) :=
      hf.comp hrc
    refine (lintegral_map hg hΦ).trans (lintegral_congr_ae ?_)
    filter_upwards [hkey] with x hx
    have e : (fun n => maskF M (x.1 n) (code (Uinf M) (decode (Uinf M) (tot M x)))) = x.2 := funext hx
    show f (x.1, fun n => maskF M (x.1 n) (code (Uinf M) (decode (Uinf M) (tot M x)))) = f x
    rw [e]

/-- If the law of the `n`-th cut is σ-finite, so is the law of the tail of cuts from it on. -/
theorem sigmaFinite_tail (Q : Measure (ℕ → AnnularCut)) (n : ℕ) (h : SigmaFinite (Q.map fun I => I n)) :
    SigmaFinite (Q.map fun I => fun k => I (n + k)) := by
  have htl : Measurable fun I : ℕ → AnnularCut => fun k => I (n + k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (n + k)
  refine SigmaFinite.of_map _ (measurable_pi_apply 0).aemeasurable ?_
  rw [Measure.map_map (measurable_pi_apply 0) htl]
  exact h

/-- The history disintegrates along its tail of cuts from the `m`-th on. -/
theorem disint_tail (M : OuterObservation) (R : Measure (markedHistory M)) (m : ℕ)
    [SigmaFinite (R.map fun x : markedHistory M => fun k => x.1 (m + k))] :
    ∃ K : Kernel (ℕ → AnnularCut) (markedHistory M), IsMarkovKernel K ∧
      ∀ G : (ℕ → AnnularCut) × markedHistory M → ℝ≥0∞, Measurable G →
        ∫⁻ ω, G (fun k => ω.1 (m + k), ω) ∂ R =
          ∫⁻ T, ∫⁻ ω, G (T, ω) ∂K T ∂(R.map fun x : markedHistory M => fun k => x.1 (m + k)) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hstF : StandardBorelSpace (Fld (Uinf M)) := LQGMetric.standardBorelSpace_distOn _
  have hneC : Nonempty AnnularCut := ⟨AnnularCut.mk M M.paths.1 0 0 0 0⟩
  have hneF : Nonempty (Fld (Uinf M)) := ⟨0⟩
  exact exists_disint R (fun x : markedHistory M => fun k => x.1 (m + k))
    (measurable_pi_iff.2 fun k => (measurable_pi_apply (m + k)).comp measurable_fst)

/-- If a cut and the code read on the window of a cut `J` have the joint law of a growth of a field and its code,
then the cut and the field restricted to the window of `J` have the joint law of that growth and the field. -/
theorem hasLawOn_pair (M : OuterObservation) {J : AnnularCut} (hJ : J.outer = M) (hJw : J.window ≤ Uinf M)
    (n : ℕ) (ν : Measure (markedHistory M)) (μ : Measure (Fld J.window)) (Gr : Fld J.window → AnnularCut)
    (hGr : AEMeasurable Gr μ)
    (hν : ν.map (fun x : markedHistory M => (x.1 n, readCode M (J, x))) =
      μ.map (fun h => (Gr h, code J.window h))) :
    HasLawOn (ν.map fun x : markedHistory M => (x.1 n, x.2))
      (fun y : AnnularCut × Fld (Uinf M) => (y.1, restrictField J.window y.2)) (μ.map fun h => (Gr h, h)) := by
  have hd : Measurable fun z : AnnularCut × Code => (z.1, decode J.window z.2) :=
    measurable_fst.prodMk ((measurable_decode _).comp measurable_snd)
  have hΦ : Measurable fun x : markedHistory M => (x.1 n, readCode M (J, x)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_readCode M).comp measurable_prodMk_left)
  have hp : Measurable fun x : markedHistory M => (x.1 n, x.2) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have er : (fun y : AnnularCut × Fld (Uinf M) => (y.1, restrictField J.window y.2)) =
      fun y => (y.1, decode J.window (maskF M J (code (Uinf M) y.2))) := by
    funext y
    rw [maskF_eq hJ, ← code_restrict hJw, decode_code]
  have hc : Measurable fun y : AnnularCut × Fld (Uinf M) => code (Uinf M) y.2 :=
    Measurable.comp (g := code (Uinf M)) (f := fun y : AnnularCut × Fld (Uinf M) => y.2)
      (measurable_code _) measurable_snd
  have hmk : Measurable fun y : AnnularCut × Fld (Uinf M) => maskF M J (code (Uinf M) y.2) :=
    Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
      (f := fun y : AnnularCut × Fld (Uinf M) => ((J, code (Uinf M) y.2) : AnnularCut × Code))
      (measurable_maskF M) (measurable_const.prodMk hc)
  have hm : Measurable fun y : AnnularCut × Fld (Uinf M) => (y.1, decode J.window (maskF M J (code (Uinf M) y.2))) :=
    measurable_fst.prodMk ((measurable_decode _).comp hmk)
  have e : (fun y : AnnularCut × Fld (Uinf M) => (y.1, decode J.window (maskF M J (code (Uinf M) y.2)))) ∘
      (fun x : markedHistory M => (x.1 n, x.2)) =
      (fun z : AnnularCut × Code => (z.1, decode J.window z.2)) ∘
        fun x : markedHistory M => (x.1 n, readCode M (J, x)) := rfl
  have e2 : (fun z : AnnularCut × Code => (z.1, decode J.window z.2)) ∘
      (fun h : Fld J.window => (Gr h, code J.window h)) = fun h => (Gr h, h) := by
    funext h
    show (Gr h, decode J.window (code J.window h)) = (Gr h, h)
    rw [decode_code]
  refine ⟨?_, ?_⟩
  · rw [er]; exact hm.aemeasurable
  · rw [er, Measure.map_map hm hp, e, ← Measure.map_map hd hΦ, hν,
      AEMeasurable.map_map_of_aemeasurable hd.aemeasurable (hGr.prodMk (measurable_code _).aemeasurable), e2]

/-- If the code of the field on the window of the `n`-th cut has, jointly with the tail of cuts from the `n`-th on,
the law of the tail times the code law of its first cut, then the field restricted to that window has the law of
the cut given the whole tail. -/
theorem conditional_tail (p : PairParameters) (hLaw : LawCode p) (M : OuterObservation) (hm : M.matched p)
    (s : ℕ → ℝ) (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q] (n : ℕ)
    (hQn : SigmaFinite (Q.map fun I => I n)) (hae : ∀ᵐ I ∂Q, ChainAE M s I) (R : Measure (markedHistory M))
    (hR1 : R.map Prod.fst = Q)
    (hR : ∀ g : (ℕ → AnnularCut) × Code → ℝ≥0∞, Measurable g →
      ∫⁻ x, g (fun k => x.1 (n + k), maskF M (x.1 n) (code (Uinf M) x.2)) ∂ R =
        ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) :
    Conditional R (fun x : markedHistory M => fun k => x.1 (n + k)) id
      (fun T P => HasLawOn P (fun x : markedHistory M => restrictField (T 0).window x.2) ((T 0).gaussian p)) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hn : Measurable fun I : ℕ → AnnularCut => I n := measurable_pi_apply n
  have htl : Measurable fun I : ℕ → AnnularCut => fun k => I (n + k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (n + k)
  have hF : Measurable fun x : markedHistory M => fun k => x.1 (n + k) := htl.comp measurable_fst
  have hmapF : R.map (fun x : markedHistory M => fun k => x.1 (n + k)) = Q.map fun I => fun k => I (n + k) := by
    rw [← hR1, Measure.map_map htl measurable_fst]; rfl
  have hQt : SigmaFinite (Q.map fun I => fun k => I (n + k)) := sigmaFinite_tail Q n hQn
  have : SigmaFinite (R.map fun x : markedHistory M => fun k => x.1 (n + k)) := by rw [hmapF]; exact hQt
  obtain ⟨K, hK, hKR⟩ := disint_tail M R n
  have hgood := good_of_chain p M hm s Q hae n
  obtain ⟨κ, hκ, hκe⟩ := exists_codeKernel p hLaw _ (hgood.mono fun J hJ => hJ.1)
  have hκQ : ∀ᵐ I ∂Q, κ (I n) = ((I n).gaussian p).map (code (I n).window) :=
    ae_of_ae_map hn.aemeasurable hκe
  have hΨ : Measurable fun z : (ℕ → AnnularCut) × markedHistory M => readCode M (z.1 0, z.2) :=
    (measurable_readCode M).comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
  have hfin : ∀ᵐ T ∂(Q.map fun I => fun k => I (n + k)),
      kmap K (fun z : (ℕ → AnnularCut) × markedHistory M => readCode M (z.1 0, z.2)) hΨ T =
        κ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0) T := by
    refine ae_eq_of_lintegral _ _ _ fun G hG => ?_
    have hG1 : Measurable fun z : (ℕ → AnnularCut) × markedHistory M => G (z.1, readCode M (z.1 0, z.2)) :=
      hG.comp (measurable_fst.prodMk hΨ)
    have hG2 : Measurable fun T : ℕ → AnnularCut => ∫⁻ c, G (T, c) ∂κ (T 0) :=
      Measurable.lintegral_kernel_prod_right'
        (κ := κ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0)) hG
    have h1 := hKR _ hG1
    rw [hmapF] at h1
    calc ∫⁻ T, ∫⁻ c, G (T, c) ∂kmap K _ hΨ T ∂(Q.map fun I => fun k => I (n + k))
        = ∫⁻ T, ∫⁻ ω, G (T, readCode M (T 0, ω)) ∂K T ∂(Q.map fun I => fun k => I (n + k)) :=
          lintegral_congr fun T => lintegral_kmap K _ hΨ T (fun c => G (T, c)) (hG.comp measurable_prodMk_left)
      _ = ∫⁻ x, G (fun k => x.1 (n + k), maskF M (x.1 n) (code (Uinf M) x.2)) ∂ R := h1.symm
      _ = ∫⁻ I, ∫⁻ c, G (fun k => I (n + k), c) ∂((I n).gaussian p).map (code (I n).window) ∂Q := hR G hG
      _ = ∫⁻ I, ∫⁻ c, G (fun k => I (n + k), c) ∂κ (I n) ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hκQ] with I hI
          rw [hI]
      _ = ∫⁻ T, ∫⁻ c, G (T, c) ∂κ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0) T
            ∂(Q.map fun I => fun k => I (n + k)) := (lintegral_map hG2 htl).symm
  refine ⟨⇑K, given_of_disint R _ hF K hKR, ?_⟩
  rw [hmapF]
  have hT : ∀ᵐ T ∂(Q.map fun I => fun k => I (n + k)), (T 0).outer = M ∧ (T 0).window ≤ Uinf M ∧
      κ (T 0) = ((T 0).gaussian p).map (code (T 0).window) := by
    refine ae_map_of_ae Q htl ?_
    filter_upwards [ae_of_ae_map hn.aemeasurable hgood, hκQ] with I h1 h2
    exact ⟨h1.2.1, h1.2.2, h2⟩
  filter_upwards [hT, hfin] with T hT' hTK
  exact hasLawOn_restrict p M hT'.1 hT'.2.1 (K T)
    ((kmap_apply K _ hΨ T).symm.trans (hTK.trans hT'.2.2))

/-- If the cut `n` and the code of the field on the window of the cut `n + 1` have, jointly with the tail of cuts
from the `n + 1`-th on, the law of the tail times the joint law of the growth and the code of its first cut, then
the cut `n` and the field have, given the tail, the joint law of the growth of a field and that field. -/
theorem tail_coupled (p : PairParameters) (M : OuterObservation) (hm : M.matched p) (s : ℕ → ℝ)
    (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q] (n : ℕ) (hQn : SigmaFinite (Q.map fun I => I (n + 1)))
    (hae : ∀ᵐ I ∂Q, ChainAE M s I) (R : Measure (markedHistory M)) (hR1 : R.map Prod.fst = Q)
    (Γ : Kernel AnnularCut (AnnularCut × Code)) [IsMarkovKernel Γ]
    (hΓ : ∀ᵐ I ∂Q, AEMeasurable ((I (n + 1)).unselectedGrowth p (s n)) ((I (n + 1)).gaussian p) ∧
      Γ (I (n + 1)) = ((I (n + 1)).gaussian p).map
        (fun h => ((I (n + 1)).unselectedGrowth p (s n) h, code (I (n + 1)).window h)))
    (hR : ∀ F : (ℕ → AnnularCut) × (AnnularCut × Code) → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (fun k => x.1 (n + 1 + k), (x.1 n, maskF M (x.1 (n + 1)) (code (Uinf M) x.2))) ∂ R =
        ∫⁻ I, ∫⁻ z, F (fun k => I (n + 1 + k), z) ∂Γ (I (n + 1)) ∂Q) :
    Conditional R (fun x : markedHistory M => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
      (fun T P => HasLawOn P (fun y : AnnularCut × Fld (Uinf M) => (y.1, restrictField (T 0).window y.2))
        (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h)))) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hn : Measurable fun I : ℕ → AnnularCut => I (n + 1) := measurable_pi_apply (n + 1)
  have htl : Measurable fun I : ℕ → AnnularCut => fun k => I (n + 1 + k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (n + 1 + k)
  have hF : Measurable fun x : markedHistory M => fun k => x.1 (n + 1 + k) := htl.comp measurable_fst
  have hGm : Measurable fun x : markedHistory M => (x.1 n, x.2) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hmapF : R.map (fun x : markedHistory M => fun k => x.1 (n + 1 + k)) =
      Q.map fun I => fun k => I (n + 1 + k) := by
    rw [← hR1, Measure.map_map htl measurable_fst]; rfl
  have hQt : SigmaFinite (Q.map fun I => fun k => I (n + 1 + k)) := sigmaFinite_tail Q (n + 1) hQn
  have : SigmaFinite (R.map fun x : markedHistory M => fun k => x.1 (n + 1 + k)) := by rw [hmapF]; exact hQt
  obtain ⟨K, hK, hKR⟩ := disint_tail M R (n + 1)
  have hΨ : Measurable fun z : (ℕ → AnnularCut) × markedHistory M => (z.2.1 n, readCode M (z.1 0, z.2)) :=
    ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_readCode M).comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  have hfin : ∀ᵐ T ∂(Q.map fun I => fun k => I (n + 1 + k)),
      kmap K (fun z : (ℕ → AnnularCut) × markedHistory M => (z.2.1 n, readCode M (z.1 0, z.2))) hΨ T =
        Γ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0) T := by
    refine ae_eq_of_lintegral _ _ _ fun G hG => ?_
    have hG1 : Measurable fun z : (ℕ → AnnularCut) × markedHistory M =>
        G (z.1, (z.2.1 n, readCode M (z.1 0, z.2))) :=
      hG.comp (measurable_fst.prodMk hΨ)
    have hG2 : Measurable fun T : ℕ → AnnularCut => ∫⁻ z, G (T, z) ∂Γ (T 0) :=
      Measurable.lintegral_kernel_prod_right'
        (κ := Γ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0)) hG
    have h1 := hKR _ hG1
    rw [hmapF] at h1
    calc ∫⁻ T, ∫⁻ z, G (T, z) ∂kmap K _ hΨ T ∂(Q.map fun I => fun k => I (n + 1 + k))
        = ∫⁻ T, ∫⁻ ω, G (T, (ω.1 n, readCode M (T 0, ω))) ∂K T ∂(Q.map fun I => fun k => I (n + 1 + k)) :=
          lintegral_congr fun T => lintegral_kmap K _ hΨ T (fun z => G (T, z)) (hG.comp measurable_prodMk_left)
      _ = ∫⁻ x, G (fun k => x.1 (n + 1 + k), (x.1 n, maskF M (x.1 (n + 1)) (code (Uinf M) x.2))) ∂ R :=
          h1.symm
      _ = ∫⁻ I, ∫⁻ z, G (fun k => I (n + 1 + k), z) ∂Γ (I (n + 1)) ∂Q := hR G hG
      _ = ∫⁻ T, ∫⁻ z, G (T, z) ∂Γ.comap (fun T : ℕ → AnnularCut => T 0) (measurable_pi_apply 0) T
            ∂(Q.map fun I => fun k => I (n + 1 + k)) := (lintegral_map hG2 htl).symm
  refine ⟨_, given_map R _ hF (fun x : markedHistory M => (x.1 n, x.2)) hGm K hKR, ?_⟩
  rw [hmapF]
  have hgood := good_of_chain p M hm s Q hae (n + 1)
  have hT : ∀ᵐ T ∂(Q.map fun I => fun k => I (n + 1 + k)), (T 0).outer = M ∧ (T 0).window ≤ Uinf M ∧
      AEMeasurable ((T 0).unselectedGrowth p (s n)) ((T 0).gaussian p) ∧
      Γ (T 0) = ((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, code (T 0).window h)) := by
    refine ae_map_of_ae Q htl ?_
    filter_upwards [ae_of_ae_map hn.aemeasurable hgood, hΓ] with I h1 h2
    exact ⟨h1.2.1, h1.2.2, h2.1, h2.2⟩
  filter_upwards [hT, hfin] with T hT' hTK
  exact hasLawOn_pair M hT'.1 hT'.2.1 n (K T) _ _ hT'.2.2.1
    ((kmap_apply K _ hΨ T).symm.trans (hTK.trans hT'.2.2.2))

/-- The field with the law of each cut given the whole tail of cuts from it on, in which each cut is the growth of
the next larger one. -/
theorem coupled_main (p : PairParameters) (hp : p.good) (hLaw : LawCode p)
    (hGrow : ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
      (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
      AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
        (fun h => (code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ)
    (hN : N79_1) (M : OuterObservation) (hM : M.good) (hm : M.matched p) (s : ℕ → ℝ)
    (hs0 : ∀ n, 0 < s n) (hsm : StrictMono s) (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q]
    (hQn : ∀ n, SigmaFinite (Q.map fun I => I n)) (hae : ∀ᵐ I ∂Q, ChainAE M s I)
    (hmk : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) :
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      (∀ n, Conditional R (fun x : markedHistory M => fun k => x.1 (n + k)) id
        (fun T P => HasLawOn P (fun x : markedHistory M => restrictField (T 0).window x.2) ((T 0).gaussian p))) ∧
      ∀ n, Conditional R (fun x : markedHistory M => fun k => x.1 (n + 1 + k)) (fun x => (x.1 n, x.2))
        (fun T P => HasLawOn P (fun y : AnnularCut × Fld (Uinf M) => (y.1, restrictField (T 0).window y.2))
          (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h)))) := by
  obtain ⟨P, hP1, -, hP3, hPA, Γ, hΓM, hΓ, hPB⟩ :=
    exists_chain p hp hLaw hGrow hN M hM hm s hs0 hsm Q hQn hae hmk
  obtain ⟨R, hR1, hR2⟩ := exists_field2 M s Q hae P hP1 hP3
  refine ⟨R, hR1, fun n => ?_, fun n => ?_⟩
  · refine conditional_tail p hLaw M hm s Q n (hQn n) hae R hR1 fun g hg => ?_
    have h1 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => fun k => x.1 (n + k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (n + k)).comp measurable_fst
    have h2 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => x.2 n :=
      (measurable_pi_apply n).comp measurable_snd
    have h3 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => g (fun k => x.1 (n + k), x.2 n) :=
      hg.comp (h1.prodMk h2)
    exact (hR2 _ h3).trans (hPA n g hg)
  · have := hΓM n
    refine tail_coupled p M hm s Q n (hQn (n + 1)) hae R hR1 (Γ n) (hΓ n) fun F hF => ?_
    have h1 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => fun k => x.1 (n + 1 + k) :=
      measurable_pi_iff.2 fun k => (measurable_pi_apply (n + 1 + k)).comp measurable_fst
    have h2 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => (x.1 n, x.2 (n + 1)) :=
      ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply (n + 1)).comp measurable_snd)
    have h3 : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) =>
        F (fun k => x.1 (n + 1 + k), (x.1 n, x.2 (n + 1))) :=
      hF.comp (h1.prodMk h2)
    exact (hR2 _ h3).trans (hPB n F hF)

end Piece

theorem coupledExtension (p : PairParameters) (hp : p.good) (hLaw : LawCode p) (hGrow : GrowthCode p) :
    CoupledExtension p := by
  intro hN M hM hm s hs0 hsm _ Q hQ hQn hae _ hmk
  exact Piece.coupled_main p hp hLaw hGrow hN M hM hm s hs0 hsm Q hQn hae hmk

end IGBlueprint.Root80_4

