import IGBlueprint.Lib.N27_4FinTwo
import IGBlueprint.Lib.N6_3FinLines
import IGBlueprint.Lib.ExtMillerWuGi
import IGBlueprint.Lib.N56_7FinChord

/-!
# Node 52.1: the common points of two lines from one root

`ae_thick`: for the two lines behind their first contact, read in the half-plane, the set of common points has almost surely the
dimension of Miller and Wu, also near the origin. `ae_strand_null`: the strand of a pocket visits a null set of real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N27_4Fin InteractingSLE

/-- The common points of two curves have dimension `d`, also near the origin. -/
structure Thick (A B : Curve) (d : ℝ) : Prop where
  up : dimH (A.finiteTrace ∩ B.finiteTrace ∩ QuantumZipper.H) ≤ ENNReal.ofReal d
  low : ∀ r > 0, ENNReal.ofReal d ≤ dimH (A.finiteTrace ∩ B.finiteTrace ∩ (QuantumZipper.H ∩ ball 0 r))
  missA : ∀ x : ℝ, x ≠ 0 → realPt x ∉ A.trace
  missB : ∀ x : ℝ, x ≠ 0 → realPt x ∉ B.trace
  halfA : halfChord A
  halfB : halfChord B

theorem common_two (k θ₁ θ₂ : ℝ) : commonSteps k θ₁ θ₂ =
    ExtMillerWu.two (lam k - θ₁ * chi k) (-lam k - θ₂ * chi k) (lam k - θ₁ * chi k) := by
  unfold commonSteps ExtMillerWu.two
  congr 1
  funext y
  unfold twoSided
  split_ifs <;> rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_thick {k : ℝ} (hk : flowing k) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    (hc : (θ₂ - θ₁) * chi k / lam k - 2 < k / 2 - 2) {F : Ω → HField} {A B : Ω → Curve}
    (hA : PathOf k ((commonSteps k θ₁ θ₂).word k 0 θ₁) P (fun ω => shift (F ω) (θ₁ * chi k)) A)
    (hB : PathOf k ((commonSteps k θ₁ θ₂).word k 0 θ₂) P (fun ω => shift (F ω) (θ₂ * chi k)) B) :
    ∀ᵐ ω ∂P, Thick (A ω) (B ω) (ExtMillerWu.dI k ((θ₂ - θ₁) * chi k / lam k - 2)) := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  obtain ⟨l1, p1⟩ := common_legal hk (le_refl θ₁) hθ.le
  obtain ⟨l2, p2⟩ := common_legal hk hθ.le (le_refl θ₂)
  set ρ := (θ₂ - θ₁) * chi k / lam k - 2 with hρ
  have h0 : 0 < (θ₂ - θ₁) * chi k / lam k := div_pos (mul_pos (sub_pos.2 hθ) hχ) hl
  have L : ExtMillerWu.Leg k (ExtMillerWu.two (lam k - θ₁ * chi k) (-lam k - θ₂ * chi k) (lam k - θ₁ * chi k)) θ₁ θ₂ ρ :=
    { fl := hk, val := ExtMillerWu.two_valid _ _ _, lo := by linarith, hi := hc
      ang := by
        show (θ₂ - θ₁) * chi k = _
        rw [hρ]; field_simp; ring
      l1 := common_two k θ₁ θ₂ ▸ l1, l2 := common_two k θ₁ θ₂ ▸ l2 }
  rw [← common_two] at L
  -- the law of the field
  have hF1 : AEMeasurable (fun ω => shift (F ω) (θ₁ * chi k)) P := measurable_snd.comp_aemeasurable hA.1
  have hs : ∀ c : ℝ, Measurable fun g : HField => shift g c := fun c => N7_4Fin.measurable_shift c
  have hFm : AEMeasurable F P := by
    have h1 := (hs (-(θ₁ * chi k))).comp_aemeasurable hF1
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    exact ExtMillerWu.shift_back (F ω) (θ₁ * chi k)
  have hlaw : P.map F = (commonSteps k θ₁ θ₂).law := by
    have h1 : P.map (fun ω => shift (F ω) (θ₁ * chi k)) = ((commonSteps k θ₁ θ₂).word k 0 θ₁).field k := by
      have h2 : (P.map fun ω => (A ω, shift (F ω) (θ₁ * chi k))).map Prod.snd =
          ((commonSteps k θ₁ θ₂).word k 0 θ₁).field k := by
        rw [hA.2, N37_3.paired_snd hk.1 l1.1]
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hA.1] at h2
    have h3 := ExtMillerWu.law_shift hk L.val θ₁
    rw [← h1] at h3
    have h4 : ∀ (μ : Measure HField), (μ.map fun g => shift g (θ₁ * chi k)).map (fun g => shift g (-(θ₁ * chi k))) = μ := by
      intro μ
      rw [Measure.map_map (hs _) (hs _)]
      have : ((fun g : HField => shift g (-(θ₁ * chi k))) ∘ fun g => shift g (θ₁ * chi k)) = id :=
        funext fun g => ExtMillerWu.shift_back g _
      rw [this, Measure.map_id]
    have h5 : P.map (fun ω => shift (F ω) (θ₁ * chi k)) = (P.map F).map fun g => shift g (θ₁ * chi k) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hs _).aemeasurable hFm]; rfl
    rw [h5] at h3
    rw [← h4 (P.map F), ← h3, h4]
  have g1 := N6_3Fin.ae_graph hk.1 l1.1 hA
  have g2 := N6_3Fin.ae_graph hk.1 l2.1 hB
  have hup := L.up
  rw [← hlaw] at hup
  have hgm : ∀ᵐ g ∂(commonSteps k θ₁ θ₂).law, ∀ q : ℚ, (q : ℝ) < ExtMillerWu.dI k ρ → g ∈ ExtMillerWu.Gm k (commonSteps k θ₁ θ₂) θ₁ θ₂ q := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) < ExtMillerWu.dI k ρ
    · have := N42_1Fin.prob_law L.fl L.val
      have L' := L
      rw [common_two] at L'
      have h1 := ExtMillerWu.Gm_one L' hq
      rw [← common_two] at h1
      have h2 : ExtMillerWu.Gm k (commonSteps k θ₁ θ₂) θ₁ θ₂ q ∈ ae (commonSteps k θ₁ θ₂).law :=
        mem_ae_iff.2 ((prob_compl_eq_zero_iff (ExtMillerWu.meas_Gm hk _ _ _ _)).2 h1)
      filter_upwards [h2] with g hg _ using hg
    · exact Eventually.of_forall fun g h => absurd h hq
  rw [← hlaw] at hgm
  have law : ∀ {w : Word} {F : Ω → HField} {X : Ω → Curve}, w.ready → PathOf k w P F X →
      ∀ {p : Curve → Prop}, (∀ᵐ c ∂chordal k w, p c) → ∀ᵐ ω ∂P, p (X ω) := by
    intro w F X hw hX p hp
    rw [← N15_6.paired_fst hk.1 hw.1, ← hX.2] at hp
    exact ae_of_ae_map hX.1 (ae_of_ae_map measurable_fst.aemeasurable hp)
  filter_upwards [g1, g2, ae_of_ae_map hFm hup, ae_of_ae_map hFm hgm,
    law (N5_2.ready_of_legal l1) hA (ae_miss hk l1 p1), law (N5_2.ready_of_legal l2) hB (ae_miss hk l2 p2)]
    with ω h1 h2 h3 h4 h5 h6
  have e1 : (commonSteps k θ₁ θ₂).line k 0 θ₁ (F ω) = A ω := by rw [ExtMillerWu.line_shift, h1]
  have e2 : (commonSteps k θ₁ θ₂).line k 0 θ₂ (F ω) = B ω := by rw [ExtMillerWu.line_shift, h2]
  refine ⟨?_, fun r hr => ?_, h5.2, h6.2, h5.1.2, h6.1.2⟩
  · rw [inter_comm (A ω).finiteTrace, ← e1, ← e2]; exact h3
  · by_contra h7
    obtain ⟨q, hq, h8, h9⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 h7)
    have hq' : (q : ℝ) < ExtMillerWu.dI k ρ := by
      by_contra h10
      exact absurd h9 (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 h10)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have h10 := mem_iInter.1 (h4 q hq') n
    refine ExtMillerWu.Dn_mono hn.le h10 ?_
    rw [e1, e2, inter_comm (B ω).finiteTrace]
    exact h8.le

/-- The strand of a pocket visits a null set of real points. -/
theorem ae_strand_null {k m : ℝ} (hk : flowing k) (hm : -2 < m) (e : Side) :
    ∀ᵐ a ∂stageLaw k (Word.one e 0 m), volume {x : ℝ | ∃ s : ℝ≥0, a.η s = (x : ℂ)} = 0 := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hl : (Word.one e 0 m).legal := one_legal hm
  have hr := N5_2.ready_of_legal hl
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hl.1
  have h1 : ∀ᵐ c ∂chordal k (Word.one e 0 m), volume {x : ℝ | realPt x ∈ c.trace} = 0 :=
    N56_7Fin.trace_null fun x hx => N14_2.ordinary_polar hko hl hx
  have hp : AEMeasurable Stage.path (stageLaw k (Word.one e 0 m)) := PathMeasurable.aemeasurable_path hk.1 hl.1
  filter_upwards [ae_of_ae_map hp h1, N7_2Fin.ae_facts hko hr] with a h2 h3
  refine measure_mono_null (fun x ⟨s, hs⟩ => ?_) h2
  have := N42_1Fin.mem_path h3.2.1 s
  rw [hs] at this
  exact this

end IGBlueprint.Lib.N52_1Fin
