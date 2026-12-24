import IGBlueprint.Lib.N78_MzjLan
import IGBlueprint.Lib.N78_MhdWrd
import IGBlueprint.Lib.N78_KmeEnd

/-! Node 78.1: `chamber_glue` with `TrueData`, from `means_exist` and `chambers_exist` (`PiecesLanding.lean` of the other group, l. 536 to 691, proofs unchanged;
the two pieces are hypotheses). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzj

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

/-- The words of `means_exist`, as in `N78_Mye.MeansExist` (repeated, since that file loads the whole proof). -/
def MeansExist : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ),
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (Mf : Word → Set Sph → Curve → ℂ → ℝ),
        (∀ w S, w.ready → IsClosed S → StoppedMean p.q w S (Mf w S)) →
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1))
                  (fun B => pairDomain (z.1, pairAt j z.2.2 B)) (κ (z.1, z.2.2))) (ch : C.ι → Chamber),
                Canon z.1 p z.2.2 (!j) C ch →
                  (∀ᵐ B ∂κ (z.1, z.2.2), (∀ i, ∀ᵐ x ∂volume.restrict (C.U i),
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x +
                        (Mf (C.w i) (C.S i) (C.X i B) (C.g i x) - (C.w i).mean p.q (C.g i x))) ∧
                    ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i →
                      mP (z.1, pairAt j z.2.2 B) x = m j (z.1.outer, z.1, z.2.1) x) ∧
                  LocallyIntegrable (m j (z.1.outer, z.1, z.2.1)) ∧
                  ∀ᵐ B ∂κ (z.1, z.2.2), LocallyIntegrable (mP (z.1, pairAt j z.2.2 B))

/-- The stopped form of `whole_given`. -/
theorem stopped_given (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ready) (S : Set Sph)
    (hS : IsClosed S) : ∃ M : Curve → ℂ → ℝ, StoppedMean k w S M :=
  ⟨_, IGBlueprint.Lib.N78_Kme.flowMean_stopped k hk hk4 w hw S hS⟩

section
variable (means_exist : MeansExist) (chambers_exist : N78_Mhd.ChambersExist)
include means_exist chambers_exist
variable (p : PairParameters) (P : Measure DirectedPair)

/-- The curve part, from the means (D), their identity (E) and the chambers (F). -/
theorem glue_means (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (m : Bool → Held → ℂ → ℝ) (mP : AnnularCut × DirectedPair → ℂ → ℝ) (G : Bool → Set Held)
      (GP : Set (AnnularCut × DirectedPair)),
      (∀ j, MeasurableSet (G j)) ∧ MeasurableSet GP ∧
      (∀ j, ∀ z ∈ G j, FieldData (heldDomain z) (m j z)) ∧ (∀ w ∈ GP, FieldData (pairDomain w) (mP w)) ∧
      (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧ Measurable (fun w => regular ⊤ (mP w)) ∧
      (∀ φ : PlaneTest, Measurable fun z => greenCov (heldDomain z) φ φ) ∧
      (∀ φ : PlaneTest, Measurable fun w => greenCov (if w ∈ GP then pairDomain w else ∅) φ φ) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), y ∈ G j ∧ y.1 = y.2.1.outer ∧ y.2.1.marked ∧
            y.2.1.takesRight p {w | y.2.1.logPoint w ∈ y.2.1.region \ y.2.2.trace}
              (fun w => m j y (value (y.2.1.logPoint w)) - AnnularCut.γ p * (y.2.1.diskLift w).im -
                chi p.q * y.2.1.diskTurn w)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (z.1.outer, z.1, z.2.1) ∈ G j ∧
              (∀ᵐ B ∂κ (z.1, z.2.2), (z.1, pairAt j z.2.2 B) ∈ GP) ∧
              ∀ φ : PlaneTest,
                ∫ B, charGaussian (regular ⊤ (mP (z.1, pairAt j z.2.2 B)) φ)
                    (greenCov (pairDomain (z.1, pairAt j z.2.2 B)) φ φ) ∂κ (z.1, z.2.2) =
                  charGaussian (regular ⊤ (m j (z.1.outer, z.1, z.2.1)) φ)
                    (greenCov (heldDomain (z.1.outer, z.1, z.2.1)) φ φ) := by
  classical
  have hq : p.q ∈ Ioo (0 : ℝ) 4 := hp.1
  have hex : ∀ (w : Word) (S : Set Sph), ∃ M : Curve → ℂ → ℝ,
      w.ready → IsClosed S → StoppedMean p.q w S M := by
    intro w S
    by_cases h : w.ready ∧ IsClosed S
    · obtain ⟨M, hM⟩ := stopped_given p.q hq.1 hq.2 w h.1 S h.2
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨0, fun hw hS => absurd ⟨hw, hS⟩ h⟩
  choose Mf hMf using hex
  obtain ⟨m, mP, G, GP, h1, h2, h3, h4, h5, h6, h7, h8, H⟩ := means_exist p P hp hP u hu δ hm ht
  refine ⟨m, mP, G, GP, h1, h2, h3, h4, h5, h6, h7, h8, fun J hJ e S D hae j => ?_⟩
  obtain ⟨ha, hb⟩ := H Mf hMf J hJ e S D hae j
  refine ⟨ha, fun ρ κ hML => ?_⟩
  filter_upwards [hb ρ κ hML, chambers_exist p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hz' hpos
  obtain ⟨hzG, hzP, hmeans⟩ := hz hpos
  obtain ⟨C, ch, hC⟩ := hz' hpos
  obtain ⟨hmn, hint, hint'⟩ := hmeans C ch hC
  have := hML.2.1 (z.1, z.2.2)
  exact ⟨hzG, hzP, fun φ => cells_identity hq Mf hMf (κ (z.1, z.2.2)) C _ (fun B => mP (z.1, pairAt j z.2.2 B))
    (h3 j _ hzG) hmn hint hint' φ⟩

/-- `chamber_glue` of PiecesDom, with `TrueData` for `GoodOn`. -/
theorem chamber_glue_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) :
    ∃ (lam : Kernel (AnnularCut × DirectedPair) PlaneField) (m : Bool → Held → ℂ → ℝ)
      (N : Bool → Kernel Held PlaneField),
      IsMarkovKernel lam ∧ (∀ j, IsMarkovKernel (N j)) ∧ (∀ j, Measurable fun z => regular ⊤ (m j z)) ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          (∀ᵐ y ∂(onSuccess (S.R δ u D)).map (heldOf j), HeldGood p y (m j y) (N j y)) ∧
          ∀ (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve), MovingLaw p (S.R δ u D) j ρ κ →
            ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
              (κ (z.1, z.2.2)).bind (fun B => lam (z.1, pairAt j z.2.2 B)) = N j (z.1.outer, z.1, z.2.1) := by
  obtain ⟨m, mP, G, GP, hG, hGP, hd, hdP, hmm, hmP, hv, hvP, H⟩ := glue_means means_exist chambers_exist p P hp hP u hu δ hm ht
  obtain ⟨lam, hlam, hlamc'⟩ := gauss_kernel (fun w => if w ∈ GP then pairDomain w else ∅) mP GP hGP
    (fun w hw => by rw [if_pos hw]; exact hdP w hw) hmP hvP
  have hlamc : ∀ t ∈ GP, ∀ φ : PlaneTest, ∫ h, cis (h φ) ∂lam t =
      charGaussian (regular ⊤ (mP t) φ) (greenCov (pairDomain t) φ φ) := fun t ht φ => by
    have h := hlamc' t ht φ
    rwa [if_pos ht] at h
  have hN := fun j => gauss_kernel heldDomain (m j) (G j) (hG j) (hd j) (hmm j) hv
  choose N hN hNc using hN
  refine ⟨lam, m, N, hlam, hN, hmm, fun J hJ e S D hae j => ?_⟩
  obtain ⟨h1, h2⟩ := H J hJ e S D hae j
  refine ⟨h1.mono fun y hy => ⟨hy.2.1, hy.2.2.1, (hd j y hy.1).2, hy.2.2.2, fun φ => hNc j y hy.1 φ⟩,
    fun ρ κ hML => ?_⟩
  filter_upwards [h2 ρ κ hML] with z hz hpos
  obtain ⟨hzG, hae', hav⟩ := hz hpos
  have hprob := hML.2.1 (z.1, z.2.2)
  have hN' := hN j
  have hf : Measurable fun B : Curve => (z.1, pairAt j z.2.2 B) := by
    refine measurable_const.prodMk ?_
    cases j
    · exact measurable_const.prodMk measurable_id
    · exact measurable_id.prodMk measurable_const
  have hk : Measurable fun B : Curve => lam (z.1, pairAt j z.2.2 B) := lam.measurable.comp hf
  have : IsProbabilityMeasure ((κ (z.1, z.2.2)).bind fun B => lam (z.1, pairAt j z.2.2 B)) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hk.aemeasurable]
    simp
  refine field_ext _ _ fun φ => ?_
  have hev : Measurable fun h : PlaneField => cis (h φ) := by
    have h0 : Measurable fun h : PlaneField => h φ :=
      (measurable_pi_apply φ).comp (comap_measurable fun (h : PlaneField) (ψ : PlaneTest) => h ψ)
    exact (h0.complex_ofReal.mul_const _).cexp
  have hb : ∀ h : PlaneField, ‖cis (h φ)‖ ≤ 1 := fun h => by
    rw [cis, Complex.norm_exp_ofReal_mul_I]
  have hbind : ∫ h, cis (h φ) ∂(κ (z.1, z.2.2)).bind (fun B => lam (z.1, pairAt j z.2.2 B)) =
      ∫ B, ∫ h, cis (h φ) ∂lam (z.1, pairAt j z.2.2 B) ∂κ (z.1, z.2.2) :=
    Kernel.integral_comp (κ := Kernel.const Unit (κ (z.1, z.2.2))) (η := lam.comap _ hf) (a := ())
      (Integrable.of_bound hev.aestronglyMeasurable 1 (Eventually.of_forall hb))
  rw [hNc j _ hzG φ, ← hav φ, hbind]
  exact integral_congr_ae (hae'.mono fun B hB => hlamc _ hB φ)

end

end IGBlueprint.Lib.N78_Mzj
