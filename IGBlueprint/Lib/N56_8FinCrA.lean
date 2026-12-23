import IGBlueprint.Lib.N52_1FinDims
import IGBlueprint.Lib.N27_4FinWindow

/-!
# Node 56.8: two crossing lines behind their first contact

`ae_miss'`: a chord whose partial sums are at least `k/2 - 2` meets the real line only at the origin. `ae_thick'`: for two lines
from one root in the order after a crossing the common points have the dimension of Miller and Wu, also near the origin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin InteractingSLE

theorem ae_miss' {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hc : ∀ s r, 0 ≤ r → avoid k ≤ w.cum s r) :
    ∀ᵐ c ∂chordal k w, N5_3Fin.Good c ∧ ∀ x : ℝ, x ≠ 0 → realPt x ∉ c.trace := by
  have hr := N5_2.ready_of_legal hw
  have hs := N42_1Fin.ae_strand hk hr fun s x hx => by
    have := hc s _ (abs_nonneg x)
    unfold avoid at this; unfold crit; linarith [hk.2]
  obtain ⟨G, hG, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader ⟨hk.1, hk.2.le⟩ hr
  have h1 : ∀ᵐ c ∂chordal k w, N42_1Fin.StrandOK k w (G c) :=
    ae_of_ae_map hG.aemeasurable (by rw [hmap]; exact hs)
  filter_upwards [N5_3Fin.ae_ready ⟨hk.1, hk.2.le⟩ hw .left, hae, h1] with c h0 h2 h3
  refine ⟨h0.1, fun x hx hmem => ?_⟩
  rw [← h2.1, N9_2Path.trace_path h3.reg.gen] at hmem
  obtain ⟨u, hu, h4⟩ := hmem
  unfold Stage.fromTime at h4
  split_ifs at h4 with h5
  · have h6 : (G c).η (u / (1 - u)).toNNReal = (x : ℂ) := OnePoint.coe_injective h4
    obtain ⟨s, hs'⟩ := N42_1Fin.exists_side hx
    have h7 := h3.visit _ (pos_iff_ne_zero.2 fun h8 => by
      rw [h8, h3.reg.gen.1.1] at h6
      exact hx (by exact_mod_cast h6.symm)) (by rw [h2.2.2.2.2.2.2 hw]; exact le_top) s x hs' h6
    exact absurd h7.2 (not_lt.2 (hc s _ (abs_nonneg x)))
  · rw [Stage.endPoint, ite_eq_left (h2.2.2.2.2.2.2 hw)] at h4
    exact OnePoint.infty_ne_coe _ h4

/-- The range of a crossing in units of `lam`. -/
theorem range_lam {k : ℝ} (hk : flowing k) : Real.pi * chi k = (2 - k / 2) * lam k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  unfold lam chi InteractingSLE.sleLambda QuantumZipper.chiC
  field_simp
  nlinarith

/-- The words after a crossing. -/
theorem cross_legal {k : ℝ} (hk : flowing k) {θ₁ θ₂ θ : ℝ} (h0 : θ₁ - θ₂ < Real.pi) (h1 : θ₂ ≤ θ) (h2 : θ ≤ θ₁) :
    ((commonSteps k θ₁ θ₂).word k 0 θ).legal ∧
      ∀ s r, 0 ≤ r → avoid k ≤ ((commonSteps k θ₁ θ₂).word k 0 θ).cum s r := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have hR := range_lam hk
  have key : ∀ s r, 0 ≤ r → avoid k ≤ ((commonSteps k θ₁ θ₂).word k 0 θ).cum s r := fun s r hr => by
    obtain ⟨a, b⟩ := common_cum hk.1 θ₁ θ₂ θ hr
    have h3 : (θ₁ - θ₂) * chi k < (2 - k / 2) * lam k := by
      rw [← hR]; exact mul_lt_mul_of_pos_right h0 hχ
    refine le_of_mul_le_mul_left (a := lam k) ?_ hl
    unfold avoid
    cases s
    · rw [a]; nlinarith [mul_nonneg (sub_nonneg.2 h2) hχ.le]
    · rw [b]; nlinarith [mul_nonneg (sub_nonneg.2 h1) hχ.le]
  refine ⟨⟨word_ordered _ _ _ _, fun s r hr => ?_⟩, key⟩
  have := key s r hr
  unfold avoid at this
  linarith [hk.1]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- **The common points of two lines from one root**, in any order. -/
theorem thick_of_leg {k : ℝ} (hk : flowing k) {θ₁ θ₂ α β ρ : ℝ} (L : ExtMillerWu.Leg k (commonSteps k θ₁ θ₂) α β ρ)
    (p1 : ∀ s r, 0 ≤ r → avoid k ≤ ((commonSteps k θ₁ θ₂).word k 0 α).cum s r)
    (p2 : ∀ s r, 0 ≤ r → avoid k ≤ ((commonSteps k θ₁ θ₂).word k 0 β).cum s r) {F : Ω → HField} {A B : Ω → Curve}
    (hA : PathOf k ((commonSteps k θ₁ θ₂).word k 0 α) P (fun ω => shift (F ω) (α * chi k)) A)
    (hB : PathOf k ((commonSteps k θ₁ θ₂).word k 0 β) P (fun ω => shift (F ω) (β * chi k)) B) :
    ∀ᵐ ω ∂P, Thick (A ω) (B ω) (ExtMillerWu.dI k ρ) := by
  have l1 := L.l1
  have l2 := L.l2
  -- the law of the field
  have hF1 : AEMeasurable (fun ω => shift (F ω) (α * chi k)) P := measurable_snd.comp_aemeasurable hA.1
  have hs : ∀ c : ℝ, Measurable fun g : HField => shift g c := fun c => N7_4Fin.measurable_shift c
  have hFm : AEMeasurable F P := by
    have h1 := (hs (-(α * chi k))).comp_aemeasurable hF1
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    exact ExtMillerWu.shift_back (F ω) (α * chi k)
  have hlaw : P.map F = (commonSteps k θ₁ θ₂).law := by
    have h1 : P.map (fun ω => shift (F ω) (α * chi k)) = ((commonSteps k θ₁ θ₂).word k 0 α).field k := by
      have h2 : (P.map fun ω => (A ω, shift (F ω) (α * chi k))).map Prod.snd =
          ((commonSteps k θ₁ θ₂).word k 0 α).field k := by
        rw [hA.2, N37_3.paired_snd hk.1 l1.1]
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hA.1] at h2
    have h3 := ExtMillerWu.law_shift hk L.val α
    rw [← h1] at h3
    have h4 : ∀ (μ : Measure HField), (μ.map fun g => shift g (α * chi k)).map (fun g => shift g (-(α * chi k))) = μ := by
      intro μ
      rw [Measure.map_map (hs _) (hs _)]
      have : ((fun g : HField => shift g (-(α * chi k))) ∘ fun g => shift g (α * chi k)) = id :=
        funext fun g => ExtMillerWu.shift_back g _
      rw [this, Measure.map_id]
    have h5 : P.map (fun ω => shift (F ω) (α * chi k)) = (P.map F).map fun g => shift g (α * chi k) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hs _).aemeasurable hFm]; rfl
    rw [h5] at h3
    rw [← h4 (P.map F), ← h3, h4]
  have g1 := N6_3Fin.ae_graph hk.1 l1.1 hA
  have g2 := N6_3Fin.ae_graph hk.1 l2.1 hB
  have hup := L.up
  rw [← hlaw] at hup
  have hgm : ∀ᵐ g ∂(commonSteps k θ₁ θ₂).law, ∀ q : ℚ, (q : ℝ) < ExtMillerWu.dI k ρ → g ∈ ExtMillerWu.Gm k (commonSteps k θ₁ θ₂) α β q := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) < ExtMillerWu.dI k ρ
    · have := N42_1Fin.prob_law L.fl L.val
      have L' := L
      rw [common_two] at L'
      have h1 := ExtMillerWu.Gm_one L' hq
      rw [← common_two] at h1
      have h2 : ExtMillerWu.Gm k (commonSteps k θ₁ θ₂) α β q ∈ ae (commonSteps k θ₁ θ₂).law :=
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
    law (N5_2.ready_of_legal l1) hA (ae_miss' hk l1 p1), law (N5_2.ready_of_legal l2) hB (ae_miss' hk l2 p2)]
    with ω h1 h2 h3 h4 h5 h6
  have e1 : (commonSteps k θ₁ θ₂).line k 0 α (F ω) = A ω := by rw [ExtMillerWu.line_shift, h1]
  have e2 : (commonSteps k θ₁ θ₂).line k 0 β (F ω) = B ω := by rw [ExtMillerWu.line_shift, h2]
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

theorem Thick.symm' {A B : Curve} {d : ℝ} (h : Thick A B d) : Thick B A d := by
  refine ⟨?_, fun r hr => ?_, h.missB, h.missA, h.halfB, h.halfA⟩
  · rw [inter_comm B.finiteTrace]; exact h.up
  · rw [inter_comm B.finiteTrace]; exact h.low r hr

/-- **Two lines from one root whose angles differ**, in both orders. -/
theorem ae_thick' {k : ℝ} (hk : flowing k) {θ₁ θ₂ : ℝ} (h0 : θ₁ ≠ θ₂) (h1 : θ₁ - θ₂ < Real.pi)
    (hc : |θ₁ - θ₂| * chi k / lam k - 2 < k / 2 - 2) {F : Ω → HField} {A B : Ω → Curve}
    (hA : PathOf k ((commonSteps k θ₁ θ₂).word k 0 θ₁) P (fun ω => shift (F ω) (θ₁ * chi k)) A)
    (hB : PathOf k ((commonSteps k θ₁ θ₂).word k 0 θ₂) P (fun ω => shift (F ω) (θ₂ * chi k)) B) :
    ∀ᵐ ω ∂P, Thick (A ω) (B ω) (ExtMillerWu.dI k (|θ₁ - θ₂| * chi k / lam k - 2)) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have e : |θ₁ - θ₂| = θ₂ - θ₁ := by rw [abs_sub_comm]; exact abs_of_pos (sub_pos.2 h)
    rw [e] at hc ⊢
    exact ae_thick hk h hc hA hB
  · have e : |θ₁ - θ₂| = θ₁ - θ₂ := abs_of_pos (sub_pos.2 h)
    rw [e] at hc ⊢
    have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
    have hl : 0 < lam k := N4_3.lam_pos hk.1
    obtain ⟨l1, p1⟩ := cross_legal hk h1 h.le le_rfl
    obtain ⟨l2, p2⟩ := cross_legal hk h1 le_rfl h.le
    have h2 : 0 < (θ₁ - θ₂) * chi k / lam k := div_pos (mul_pos (sub_pos.2 h) hχ) hl
    have L : ExtMillerWu.Leg k (commonSteps k θ₁ θ₂) θ₂ θ₁ ((θ₁ - θ₂) * chi k / lam k - 2) :=
      { fl := hk, val := common_valid _ _ _, lo := by linarith, hi := hc
        ang := by
          show (θ₁ - θ₂) * chi k = _
          field_simp; ring
        l1 := l2, l2 := l1 }
    exact (thick_of_leg hk L p2 p1 hB hA).mono fun ω h3 => Thick.symm' h3

end IGBlueprint.Lib.N56_8Fin
