import IGBlueprint.Lib.N62_6FinWrd
import IGBlueprint.Lib.N62_6FinHld
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N63_3FinEvo

/-!
# Node 62.6: the lines of the sampled field, as functions of the record and of the sample

`xi`: the point of the frame which belongs to the real number `v`. `wrd`, `fldU`, `crv`: the word, the field and the path of the line from it. `fiber_ae`: for a fixed
record these agree almost surely with the line of the field and with the path of the sampled stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

variable {k φ l c₀ : ℝ} {p : Side → Rec → ℝ} {T : Rec × ℝ → ℝ} {E : Set (Word × (Stage × HField))}

/-- The shift of a field carries the law of the data to the law of the word. -/
theorem mvf_law (hk : flowing k) {b : Steps} (hb : b.valid) (x : ℝ) : b.law.map (mvf k x φ) = (b.word k x φ).field k := by
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := φ) (N27_4Fin.gff_law hb)
  obtain ⟨h', hT, mh, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  rw [← N37_3.paired_snd hk.1 (N5_2.word_ordered b k x φ), ← hA.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hA.1]
  exact congrArg (fun f => b.law.map f) (funext fun h => N27_4Fin.translate_eq (hT h))

/-- What holds for the stage of a field. -/
theorem stage_ae (hk : flowing k) {w : Word} (hw : w.legal) (hE : ∀ᵐ p ∂coupled k w, (w, p) ∈ E) :
    ∀ᵐ g ∂w.field k, N47_2Fin.jointGraph ((k, w), g) = graphPath k w g ∧ (sampleStage (k, w, g)).path = graphPath k w g ∧
      (w, (sampleStage (k, w, g), g)) ∈ E ∧ (sampleStage (k, w, g)).life = ⊤ := by
  have hr := N5_2.ready_of_legal hw
  have a1 : ∀ᵐ q ∂coupled k w, q.1.path = graphPath k w q.2 := by
    have h1 := (N15_6.fieldGraph_graphPath hk.1 hw.1).2
    exact (ae_of_ae_map (N37_3.aemeasurable_pathPair hk.1 hw.1) h1).mono fun q h => h.symm
  have a2 : ∀ᵐ g ∂w.field k, N47_2Fin.jointGraph ((k, w), g) = graphPath k w g := by
    have m1 := (N47_2Fin.Wal.jointGraph_spec.2 k w hk.1 hw.1)
    have m2 := N15_6.fieldGraph_graphPath hk.1 hw.1
    rw [← N37_3.paired_snd hk.1 hw.1]
    refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun m1.1 m2.1)).2 ?_
    filter_upwards [m1.2, m2.2] with q h1 h2
    exact h1.trans h2.symm
  have a3 := (N63_3Fin.ae_seeds hk.1 hw).mono fun q h => h.2
  have hG : Measurable fun g : HField => (sampleStage (k, w, g), g) :=
    (N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have a4 : ∀ᵐ q ∂coupled k w, q.1.path = graphPath k w q.2 ∧ (w, q) ∈ E ∧ q.1.life = ⊤ := by filter_upwards [a1, hE, a3] with q h1 h2 h3 using ⟨h1, h2, h3⟩
  rw [← N40_1Fin.sample_law hk hr] at a4
  filter_upwards [a2, ae_of_ae_map hG.aemeasurable a4] with g h1 h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩

/-- The point of the frame which belongs to the number `v`. -/
def xi (p : Side → Rec → ℝ) (T : Rec × ℝ → ℝ) (v : ℝ) (r : Rec) : ℝ := if 0 < p .left r - T (r, v) then (p .left r - T (r, v))⁻¹ else 1

theorem xi_pos (v : ℝ) (r : Rec) : 0 < xi p T v r := by
  unfold xi; split_ifs with h
  · exact inv_pos.2 h
  · exact one_pos

theorem meas_xi (hp : ∀ s, Measurable (p s)) (hT : Measurable T) (v : ℝ) : Measurable (xi p T v) := by
  have h1 : Measurable fun r : Rec => p .left r - T (r, v) := (hp .left).sub (hT.comp (measurable_id.prodMk measurable_const))
  exact Measurable.ite (measurableSet_lt measurable_const h1) h1.inv measurable_const

/-- The word of the line. -/
def wrd (k φ l c₀ : ℝ) (p : Side → Rec → ℝ) (T : Rec × ℝ → ℝ) (v : ℝ) (r : Rec) : Word := (two l c₀).word k (xi p T v r) φ

theorem meas_wrd (hp : ∀ s, Measurable (p s)) (hT : Measurable T) (v : ℝ) : Measurable (wrd k φ l c₀ p T v) := meas_word l c₀ (meas_xi hp hT v) (xi_pos v)

/-- The field of the line. -/
def fldU (k φ : ℝ) (p : Side → Rec → ℝ) (T : Rec × ℝ → ℝ) (v : ℝ) : Rec × HField → HField :=
  (fun q : ℝ × HField => crnF k (-φ) q.1 q.2) ∘ fun q : Rec × HField => ((xi p T v q.1, invM k q.2) : ℝ × HField)

theorem fldU_eq (v : ℝ) (r : Rec) (g : HField) : fldU k φ p T v (r, g) = mvf k (xi p T v r) φ (invM k g) := (mvf_crnF k φ _ _).symm

theorem meas_fldU (hp : ∀ s, Measurable (p s)) (hT : Measurable T) (v : ℝ) : Measurable (fldU k φ p T v) := by
  have h1 : Measurable fun q : Rec × HField => ((xi p T v q.1, invM k q.2) : ℝ × HField) :=
    ((meas_xi hp hT v).comp measurable_fst).prodMk ((inv_two k 0 0).1.comp measurable_snd)
  exact (meas_crnF k (-φ)).comp h1

/-- The path of the line. -/
def crv (k φ l c₀ : ℝ) (p : Side → Rec → ℝ) (T : Rec × ℝ → ℝ) (v : ℝ) : Rec × HField → Curve :=
  N47_2Fin.jointGraph ∘ fun q : Rec × HField => ((k, wrd k φ l c₀ p T v q.1), fldU k φ p T v q)

theorem meas_crv (hp : ∀ s, Measurable (p s)) (hT : Measurable T) (v : ℝ) : Measurable (crv k φ l c₀ p T v) :=
  N47_2Fin.Wal.jointGraph_spec.1.comp ((measurable_const.prodMk ((meas_wrd hp hT v).comp measurable_fst)).prodMk (meas_fldU hp hT v))

theorem meas_mvf (k φ x : ℝ) : Measurable (mvf k x φ) := by
  rw [show mvf k x φ = fun h => crnF k (-φ) x h from funext fun h => mvf_crnF k φ x h]
  exact meas_crn1 k (-φ) x

theorem fib_comp (v : ℝ) (r : Rec) : (fun g => fldU k φ p T v (r, g)) = mvf k (xi p T v r) φ ∘ invM k := funext fun g => fldU_eq v r g

theorem meas_fib (v : ℝ) (r : Rec) : Measurable fun g => fldU k φ p T v (r, g) := by
  rw [fib_comp]; exact (meas_mvf k φ _).comp (inv_two k 0 0).1

/-- The law of the field for a fixed record. -/
theorem fldU_law (hk : flowing k) {w : ℝ} (hl : l = w + period k) (v : ℝ) (r : Rec) :
    (two c₀ w).law.map (fun g => fldU k φ p T v (r, g)) = (wrd k φ l c₀ p T v r).field k := by
  obtain ⟨h1, h2⟩ := inv_two k c₀ w
  rw [fib_comp, ← Measure.map_map (meas_mvf k φ _) h1, h2, ← hl]
  exact mvf_law hk (two_valid _ _) _

/-- **The line of a fixed record.** -/
theorem fiber_ae (hk : flowing k) {w : ℝ} (hl : l = w + period k) (h1 : l + φ * chi k < lam k) (h2 : |c₀ + φ * chi k| < lam k)
    (hE : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) (v : ℝ) (r : Rec) :
    ∀ᵐ g ∂(two c₀ w).law, let X := sampleStage (k, wrd k φ l c₀ p T v r, fldU k φ p T v (r, g))
      crv k φ l c₀ p T v (r, g) = chd (two l c₀) k (xi p T v r) φ (invM k g) ∧ X.path = chd (two l c₀) k (xi p T v r) φ (invM k g) ∧
        ((two l c₀).word k (xi p T v r) φ, (X, mvf k (xi p T v r) φ (invM k g))) ∈ E ∧ X.life = ⊤ := by
  have hw : (wrd k φ l c₀ p T v r).legal := by
    have h0 : 0 < xi p T v r := xi_pos v r
    exact two_legal hk.1 h1 (fun _ => (abs_lt.1 h2).2) (fun h => absurd h (not_lt.2 h0.le)) (abs_lt.1 h2).1
  have h3 := stage_ae hk hw (hE _ (N5_2.ready_of_legal hw))
  rw [← fldU_law (c₀ := c₀) (p := p) (T := T) hk hl v r] at h3
  filter_upwards [ae_of_ae_map (meas_fib v r).aemeasurable h3] with g h4
  rw [fldU_eq] at h4
  show N47_2Fin.jointGraph ((k, wrd k φ l c₀ p T v r), fldU k φ p T v (r, g)) = _ ∧ _
  rw [fldU_eq]
  exact h4

end IGBlueprint.Lib.N62_6Fin
