import IGBlueprint.Lib.N78_McoTwo
import IGBlueprint.Lib.N43_5FinJoi

/-!
# Node 78.1, `ContinueStep`: the parts, and the assembly

Open: `SeedThinStep` (in `N78_McoTwo`), `OneContinueStep` (one seed line and its continuation, without the other seed line) and `JoinReadStep` (the mean off
the union of two thin removed sets, both attached to the outside of the half-plane, is known from the two records).
`continueStep_of`: these three give `ContinueStep`. The union of the two local sets is `N43_5Fin.joinStep`, the second seed line is `rays_kernel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mco

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- The set drawn by a seed line from `z` and a continuation, read from both. -/
def contSet (z : ℂ) (k : Ray × Curve) : Set ℂ := (N62_2Fin.curveOf z k.1).finiteTrace ∪ k.2.finiteTrace

/-- The removed set is attached to the outside of the half-plane. -/
def Attached (S : Set ℂ) : Prop := IsConnected ((pt '' (H \ S))ᶜ)

/-- `Cn h` continues the seed line from `z` after its wall hit, and with it the seed line is a thin local set. The other seed line does not occur. -/
def OneContinued (p : PairParameters) (j : Bool) (z : ℂ) (Cn : HField → Curve) : Prop :=
  let w := movingWord p j
  let F := fun h : HField => (seedLine p.q w z 0 h, Cn h)
  Measurable Cn ∧
  (∀ᵐ h ∂w.field p.q, Merged (graphPath p.q w h) (seedCurve p.q w z 0 h) → Cn h = afterEnd (graphPath p.q w h) (seedCurve p.q w z 0 h)) ∧
  (∃ T : HField → HField, Kern (w.field p.q) F (contSet z) T) ∧
  ∀ᵐ h ∂w.field p.q, ThinIn (Cn h).finiteTrace ∧ Attached (contSet z (F h))

/-- **Open.** One seed line has a continuation. -/
def OneContinueStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (z : ℂ), z ∈ H → ∃ Cn : HField → Curve, OneContinued p j z Cn

/-- **Open.** The mean given two records and itself is known from the two records, when the removed sets are thin and attached to the outside. -/
def JoinReadStep : Prop :=
  ∀ (q : ℝ) (w : Word) {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] (F₁ : HField → Y₁) (F₂ : HField → Y₂) (S₁ : Y₁ → Set ℂ)
    (S₂ : Y₂ → Set ℂ) (T₁ T₂ M : HField → HField), flowing q → Measurable F₁ → Measurable F₂ →
    Kern (w.field q) F₁ S₁ T₁ → Kern (w.field q) F₂ S₂ T₂ →
    (∀ᵐ h ∂w.field q, (ThinIn (S₁ (F₁ h)) ∧ Attached (S₁ (F₁ h))) ∧ ThinIn (S₂ (F₂ h)) ∧ Attached (S₂ (F₂ h))) →
    Kern (w.field q) (fun h => ((F₁ h, F₂ h), M h)) (fun y => S₁ y.1.1 ∪ S₂ y.1.2) M →
    ∀ B : Set HField, MeasurableSet B → Known (w.field q) (readSigma (w.field q) fun h => (F₁ h, F₂ h)) (M ⁻¹' B)

variable {q θ : ℝ} {w : Word} {z : ℂ}

theorem trace_meas (z : ℂ) {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {g : Ray | Disjoint (N62_2Fin.curveOf z g).finiteTrace O} := by
  have h := (N62_2Fin.measurable_curveOf z) (N4_5ZR.measurableSet_meet hO).compl
  convert h using 1
  ext g
  simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]

/-- The seed line ends outside the half-plane (43.2). -/
theorem seed_finish (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, (seedCurve q w z θ h).finish ∉ half := by
  obtain ⟨hv, hc, -⟩ := n43_2 q θ (N7_1H.stepsOf q w) z hq (N7_1H.stepsOf_valid _ _) hz
  have hl : (N7_1H.stepsOf q w).law = w.field q := N43_2Fin.law_stepsOf w
  have hs : SeedLine q w z θ (halfRay q θ (N7_1H.stepsOf q w) z) := by
    refine ⟨hv.1, ?_⟩
    have hm : (N7_1H.stepsOf q w).mean = w.mean q := by
      show Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w.heights q) (N7_1H.marksF w : Set ℝ)) = _
      rw [N7_1H.coe_marksF]
      rfl
    have h1 := Eq.mp (ite_eq_right (c := (Background.proper hWin (N7_1H.stepsOf q w).mean).U = ⊤) N25_6Fin.hWin_ne_top) hv.2.2.2
    rw [hl, hm] at h1
    exact h1
  rw [hl] at hc
  filter_upwards [hc, seedLine_unique hq hz hs (N78_Msp.seedLine_all hq w hz θ)] with h h1 h2
  have h3 := h1.2.2.2
  unfold halfPath at h3
  rw [h2] at h3
  exact N43_4Fin.frontier_not h3

/-- **One complete seed line as a record** with its kernel. -/
theorem seed_kern (hq : flowing q) (hz : z ∈ H) : ∃ T : HField → HField,
    Kern (w.field q) (seedLine q w z θ) (fun g => (N62_2Fin.curveOf z g).finiteTrace) T := by
  have hz' : ∀ i : Fin 1, (fun _ => z) i ∈ H := fun _ => hz
  obtain ⟨M, hG, hH⟩ := rays_kernel (w := w) (z := fun _ : Fin 1 => z) (θ := fun _ => θ) hq hz'
  have hsig : readSigma (w.field q) (rays q w (fun _ : Fin 1 => z) fun _ => θ) = readSigma (w.field q) (seedLine q w z θ) :=
    le_antisymm (N26_1Fin.readSigma_mono (f := fun (g : Ray) (_ : Fin 1) => g) (measurable_pi_iff.2 fun _ => measurable_id) (ae_of_all _ fun _ => rfl))
      (N26_1Fin.readSigma_mono (f := fun g : Fin 1 → Ray => g 0) (measurable_pi_apply 0) (ae_of_all _ fun _ => rfl))
  have hD : ∀ᵐ h ∂w.field q, H \ drawn (fun _ : Fin 1 => z) (rays q w (fun _ => z) (fun _ => θ) h) =
      H \ (N62_2Fin.curveOf z (seedLine q w z θ h)).finiteTrace := by
    filter_upwards [seedCurve_eq (w := w) (θ := θ) hq hz, seed_trace (w := w) (θ := θ) hq hz] with h a b
    rw [a]
    ext y
    refine and_congr_right fun hy => not_congr ?_
    have := Set.ext_iff.1 b y
    rw [drawn, mem_iUnion]
    exact ⟨fun ⟨_, h1⟩ => (this.2 ⟨h1, hy⟩).1, fun h1 => ⟨0, (this.1 ⟨h1, hy⟩).1⟩⟩
  rw [hsig] at hG
  exact ⟨M, (N78_Msp.seedLine_all hq w hz θ).1.aemeasurable, fun O hO _ => trace_meas z hO,
    .of_forall fun h => QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _),
    ⟨hG.1, hG.2.1, fun φ => (hG.2.2 φ).trans (by filter_upwards [hD] with h a; rw [a])⟩,
    by filter_upwards [hH, hD] with h a b; rw [← b]; exact a.1⟩

theorem contSet_meas (z : ℂ) {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {k | Disjoint (contSet z k) O} := by
  have h1 : MeasurableSet {c : Curve | Disjoint c.finiteTrace O} := by
    convert (N4_5ZR.measurableSet_meet hO).compl using 1
    ext g
    simp only [mem_ofPred_eq, mem_compl_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  convert (measurable_fst (trace_meas z hO)).inter (measurable_snd (α := Ray) h1) using 1
  ext k
  simp only [contSet, mem_ofPred_eq, disjoint_union_left, mem_inter_iff, mem_preimage]

/-- The set of the three lines, read from the record. -/
def threeSet (zm zh : ℂ) (k : Ray × Curve × Ray) : Set ℂ := contSet zm (k.1, k.2.1) ∪ (N62_2Fin.curveOf zh k.2.2).finiteTrace

/-- **`ContinueStep`** from its three parts. -/
theorem continueStep_of (hT : SeedThinStep) (hC : OneContinueStep) (hJ : JoinReadStep) : ContinueStep := by
  intro p hp j σ zm zh hm hh
  obtain ⟨Cn, hCn, hmer, ⟨T₁, k₁⟩, hreg⟩ := hC p hp j zm hm
  refine ⟨Cn, hCn, hmer, ?_⟩
  set w := movingWord p j
  have hq := hp.1
  set P := w.field p.q
  obtain ⟨T₂, k₂⟩ := seed_kern (w := w) (θ := turn p j σ) hq hh
  have m₁ := (N78_Msp.seedLine_all hq w hm 0).1
  have m₂ := (N78_Msp.seedLine_all hq w hh (turn p j σ)).1
  have hfin := seed_finish (w := w) (θ := turn p j σ) hq hh
  have e₁ := seedCurve_eq (w := w) (θ := 0) hq hm
  have e₂ := seedCurve_eq (w := w) (θ := turn p j σ) hq hh
  have t₁ := hT p.q hq w zm hm 0
  have t₂ := hT p.q hq w zh hh (turn p j σ)
  obtain ⟨M, hM, k⟩ := N43_5Fin.joinStep P (w.mean p.q) _ _ _ _ T₁ T₂ (N43_5Fin.mean_word _ w) (gff_word _ w) k₁ k₂
  have hrd := hJ p.q w _ _ _ _ T₁ T₂ M hq (m₁.prodMk hCn) m₂ k₁ k₂ (by
    filter_upwards [hreg, hfin, e₁, e₂, t₁, t₂] with h a b c d e f
    refine ⟨⟨?_, a.2⟩, by rw [d]; exact f, by rw [d]; exact N43_5Fin.connected_off b⟩
    show ThinIn ((N62_2Fin.curveOf zm (seedLine p.q w zm 0 h)).finiteTrace ∪ (Cn h).finiteTrace)
    rw [c]
    exact e.union a.1) k
  let K := fun h : HField => (seedLine p.q w zm 0 h, Cn h, seedLine p.q w zh (turn p j σ) h)
  have hK : Measurable K := m₁.prodMk (hCn.prodMk m₂)
  obtain ⟨N, hN, hNe⟩ := exists_factor ((m₁.prodMk hCn).prodMk m₂) k.green.1 hrd
  have hsig : readSigma P (fun h => (((seedLine p.q w zm 0 h, Cn h), seedLine p.q w zh (turn p j σ) h), M h)) = readSigma P K := by
    refine le_antisymm (N26_1Fin.readSigma_mono (f := fun y : Ray × Curve × Ray => (((y.1, y.2.1), y.2.2), N ((y.1, y.2.1), y.2.2))) ?_ ?_)
      (N26_1Fin.readSigma_mono (f := fun y : ((Ray × Curve) × Ray) × HField => (y.1.1.1, y.1.1.2, y.1.2)) (by fun_prop) (ae_of_all _ fun _ => rfl))
    · have h1 : Measurable fun y : Ray × Curve × Ray => ((y.1, y.2.1), y.2.2) := by fun_prop
      exact h1.prodMk (hN.comp h1)
    · filter_upwards [hNe] with h a
      exact Prod.ext rfl a.symm
  have hTS : ∀ᵐ h ∂P, lineSet zm zh (K h) = threeSet zm zh (K h) := by
    filter_upwards [e₁, e₂] with h a b
    show _ = ((N62_2Fin.curveOf zm (seedLine p.q w zm 0 h)).finiteTrace ∪ _) ∪ (N62_2Fin.curveOf zh (seedLine p.q w zh (turn p j σ) h)).finiteTrace
    rw [a, b]
    rfl
  have hG := k.green
  rw [hsig] at hG
  obtain ⟨g, ⟨h1, L', h2, h3, h4⟩, h5⟩ := local_of_kernel (M := M) (S := threeSet zm zh) hK (fun O hO => by
      have h1 : Measurable fun y : Ray × Curve × Ray => ((y.1, y.2.1), y.2.2) := by fun_prop
      convert h1 ((measurable_fst (contSet_meas zm hO)).inter (measurable_snd (α := Ray × Curve) (trace_meas zh hO))) using 1
      ext y
      simp only [threeSet, mem_ofPred_eq, disjoint_union_left, mem_inter_iff, mem_preimage])
    (fun y => QuantumZipper.isOpen_H.sdiff (((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _)).union
      (ChartChoice.isClosed_finiteTrace _))) hG k.harm (by
      filter_upwards [hreg, e₁, e₂, t₁, t₂] with h a c d e f
      show ThinIn (((N62_2Fin.curveOf zm (seedLine p.q w zm 0 h)).finiteTrace ∪ (Cn h).finiteTrace) ∪
        (N62_2Fin.curveOf zh (seedLine p.q w zh (turn p j σ) h)).finiteTrace)
      rw [c, d]
      exact (e.union a.1).union f)
  refine ⟨g, ⟨?_, L', h2, h3, h4.1, h4.2.1, fun φ => (h4.2.2 φ).trans ?_⟩, ?_⟩
  · filter_upwards [h1, hTS] with h a b
    rw [b]; exact a
  · filter_upwards [h3, hTS] with h a b
    rw [a, b]
  · filter_upwards [h5, hTS] with h a b
    rw [b]; exact a

end IGBlueprint.Lib.N78_Mco
