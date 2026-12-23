import IGBlueprint.Lib.N27_4FinCover
import IGBlueprint.Lib.N27_4FinLaw
import IGBlueprint.Lib.N7_3FinEnd

/-!
# Node 27.4: the second line as a strand of the pocket

Behind the first contact both lines are the lines of one field with the data `commonSteps`.
`common_cum` computes their words, `ae_miss` says that both avoid the real line off the origin.
`pocket_strand` reads the second line in the pocket of the first as a coupled strand.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N42_1Fin

theorem common_valid (k θ₁ θ₂ : ℝ) : (commonSteps k θ₁ θ₂).valid := twoSided_valid _ _

theorem common_cum {k : ℝ} (hk : 0 < k) (θ₁ θ₂ θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    lam k * ((commonSteps k θ₁ θ₂).word k 0 θ).cum .left r = (θ₂ - θ) * chi k ∧
      lam k * ((commonSteps k θ₁ θ₂).word k 0 θ).cum .right r = (θ - θ₁) * chi k := by
  have h1 := cum_out hk (common_valid k θ₁ θ₂) 0 θ .left hr
  have h2 := cum_out hk (common_valid k θ₁ θ₂) 0 θ .right hr
  have e1 : outL (commonSteps k θ₁ θ₂).value .left (Side.left.sign * r + 0) = -lam k - θ₂ * chi k := by
    refine limL_eq ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z < Side.left.sign * r + 0 := hz
    rw [show Side.left.sign = -1 from rfl] at hz'
    exact ite_eq_left (by linarith)
  have e2 : outL (commonSteps k θ₁ θ₂).value .right (Side.right.sign * r + 0) = lam k - θ₁ * chi k := by
    refine limR_eq ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : Side.right.sign * r + 0 < z := hz
    rw [show Side.right.sign = 1 from rfl] at hz'
    exact ite_eq_right (by linarith)
  rw [e1, show Side.left.sign = -1 from rfl] at h1
  rw [e2, show Side.right.sign = 1 from rfl] at h2
  exact ⟨by linarith, by linarith⟩

/-- A chord whose partial sums are nonnegative meets the real line only at the origin. -/
theorem ae_miss {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hc : ∀ s r, 0 ≤ r → 0 ≤ w.cum s r) :
    ∀ᵐ c ∂chordal k w, N5_3Fin.Good c ∧ ∀ x : ℝ, x ≠ 0 → realPt x ∉ c.trace := by
  have hr := N5_2.ready_of_legal hw
  have hs := ae_strand hk hr fun s x hx => by
    have := hc s _ (abs_nonneg x)
    unfold crit; linarith [hk.2]
  obtain ⟨G, hG, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader ⟨hk.1, hk.2.le⟩ hr
  have h1 : ∀ᵐ c ∂chordal k w, StrandOK k w (G c) :=
    ae_of_ae_map hG.aemeasurable (by rw [hmap]; exact hs)
  filter_upwards [ae_ready ⟨hk.1, hk.2.le⟩ hw .left, hae, h1] with c h0 h2 h3
  refine ⟨h0.1, fun x hx hmem => ?_⟩
  rw [← h2.1, N9_2Path.trace_path h3.reg.gen] at hmem
  obtain ⟨u, hu, h4⟩ := hmem
  unfold Stage.fromTime at h4
  split_ifs at h4 with h5
  · have h6 : (G c).η (u / (1 - u)).toNNReal = (x : ℂ) := OnePoint.coe_injective h4
    obtain ⟨s, hs'⟩ := exists_side hx
    have h7 := h3.visit _ (pos_iff_ne_zero.2 fun h8 => by
      rw [h8, h3.reg.gen.1.1] at h6
      exact hx (by exact_mod_cast h6.symm)) (by rw [h2.2.2.2.2.2.2 hw]; exact le_top) s x hs' h6
    have h8 := hc s _ (abs_nonneg x)
    have h9 : avoid k < 0 := by unfold avoid; linarith [hk.2]
    linarith [h7.2]
  · rw [Stage.endPoint, ite_eq_left (h2.2.2.2.2.2.2 hw)] at h4
    exact OnePoint.infty_ne_coe _ h4

/-- **The second line in the pocket of the first is a strand.** -/
theorem pocket_strand {k m : ℝ} (hk : flowing k) (hm : -2 < m) {e : Side} {wa wb : Word}
    (hla : wa.legal) (hlb : wb.legal) (hca : ∀ s r, 0 ≤ r → 0 ≤ wa.cum s r)
    (hcb : ∀ s r, 0 ≤ r → 0 ≤ wb.cum s r) (hb0 : ∀ r, 0 ≤ r → wb.cum e r = 0)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Ω → Curve} {Fa Fb : Ω → HField} (hA : PathOf k wa P Fa A) (hB : PathOf k wb P Fb B)
    (hC : Conditional P A (fun ω => (B ω, Fb ω)) (ReadsSecond k e wb m)) :
    ∃ a : Ω → Stage,
      HasLawOn P (fun ω => (a ω, markField k e (A ω, Fb ω))) (coupled k (Word.one e.opp 0 m)) ∧
      ∀ᵐ ω ∂P, A ω ∈ Clear e ∧ (∀ x : ℝ, x ≠ 0 → realPt x ∉ (A ω).trace) ∧
        (∀ x : ℝ, x ≠ 0 → realPt x ∉ (B ω).trace) ∧ Pasted (A ω) (B ω) e ∧
        (a ω).path = markPath e (A ω, B ω) ∧ (a ω).life = ⊤ ∧
        StrandOK k (Word.one e.opp 0 m) (a ω) ∧
        (∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, (a ω).η t ≠ ((x : ℝ) : ℂ)) ∧
        ∀ t, ∀ x ∈ e.ray, (a ω).η t ≠ (x : ℂ) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hra := N5_2.ready_of_legal hla
  have hrb := N5_2.ready_of_legal hlb
  have hl1 : (Word.one e.opp 0 m).legal := one_legal hm
  have hr1 := N5_2.ready_of_legal hl1
  have law : ∀ {w : Word} {F : Ω → HField} {X : Ω → Curve}, w.ready → PathOf k w P F X →
      ∀ {p : Curve → Prop}, (∀ᵐ c ∂chordal k w, p c) → ∀ᵐ ω ∂P, p (X ω) := by
    intro w F X hw hX p hp
    rw [← N15_6.paired_fst hk.1 hw.1, ← hX.2] at hp
    exact ae_of_ae_map hX.1 (ae_of_ae_map measurable_fst.aemeasurable hp)
  have fA := law hra hA (ae_miss hk hla hca)
  have fA' := law hra hA (ae_ready hk' hla e)
  have fB := law hrb hB (ae_miss hk hlb hcb)
  have hclear : ∀ᵐ ω ∂P, A ω ∈ Clear e := fA'
  obtain ⟨hP, hpaste⟩ := pocket_pair hk' hm hb0 hC hclear (fB.mono fun _ h => h.1)
  obtain ⟨G, K, hG, -, hmap, hae⟩ := N7_3Fin.region_law hk' hr1
  have hGm : Measurable fun p : Curve × HField => (G p.1, p.2) :=
    (hG.comp measurable_fst).prodMk measurable_snd
  have hL : HasLawOn P (fun ω => (G (markPath e (A ω, B ω)), markField k e (A ω, Fb ω)))
      (coupled k (Word.one e.opp 0 m)) := by
    refine ⟨hGm.comp_aemeasurable hP.1, ?_⟩
    rw [← hmap, ← hP.2, AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hP.1]
    rfl
  have hst : ∀ {p : Stage → Prop}, (∀ᵐ a ∂stageLaw k (Word.one e.opp 0 m), p a) →
      ∀ᵐ ω ∂P, p (G (markPath e (A ω, B ω))) := by
    intro p hp
    rw [← N15_6.coupled_fst hk.1 hr1.1, ← hL.2] at hp
    exact ae_of_ae_map hL.1 (ae_of_ae_map measurable_fst.aemeasurable hp)
  have hpath : ∀ᵐ ω ∂P, (G (markPath e (A ω, B ω))).path = markPath e (A ω, B ω) := by
    rw [← hP.2] at hae
    exact (ae_of_ae_map hP.1 (ae_of_ae_map measurable_fst.aemeasurable hae)).mono fun _ h => h.1
  have hthin : ∀ s : Side, ∀ᵐ ω ∂P, N5_3Fin.Thin s ∅ (markPath e (A ω, B ω)) := fun s =>
    (law hr1 hP (ae_ready hk' hl1 s)).mono fun _ h => h.2
  have hsok := hst (ae_strand hk hr1 fun s x hx => by
    have := hl1.2 s _ (abs_nonneg x)
    unfold crit; linarith [hk.2])
  refine ⟨_, hL, ?_⟩
  filter_upwards [hclear, fA, fB, hpaste, hpath, hst (N7_2Fin.ae_facts hk' hr1), hsok, hthin .left,
    hthin .right] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hlife := h6.2.2.2.2.2 hl1
  have hne0 : ∀ t : ℝ≥0, 0 < t → (G (markPath e (A ω, B ω))).η t ≠ 0 := fun t ht h => by
    have h10 := h7.reg.inj (show ((t : ℝ≥0) : ℝ≥0∞) ≤ _ by rw [hlife]; exact le_top)
      (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ _ by rw [hlife]; exact le_top) (h.trans h7.reg.gen.1.1.symm)
    exact ht.ne' h10
  refine ⟨h1, h2.2, h3.2, h4, h5, hlife, h7, fun t ht x hx => ?_, fun t x hx h => ?_⟩
  · have hmem := N42_1Fin.mem_path h7.reg.gen t
    rw [h5, hx] at hmem
    rcases lt_trichotomy x 0 with h10 | h10 | h10
    · refine h8 (-x) (by exact_mod_cast neg_pos.2 h10) (by simp) ?_
      have : Side.left.sign * ((-x : ℚ) : ℝ) = x := by simp [Side.sign]
      rw [this]; exact hmem
    · exact hne0 t ht (by rw [hx, h10]; simp)
    · refine h9 x (by exact_mod_cast h10) (by simp) ?_
      have : Side.right.sign * (x : ℝ) = x := by simp [Side.sign]
      rw [this]; exact hmem
  · rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with h10 | h10
    · subst h10
      rw [show (G (markPath e (A ω, B ω))).η ⊥ = 0 from h7.reg.gen.1.1] at h
      have h11 : x = 0 := by exact_mod_cast h.symm
      rw [h11] at hx
      simp [Side.ray] at hx
    · have h11 := (h7.visit t h10 (by rw [hlife]; exact le_top) e x hx h).2
      have h12 : (Word.one e.opp 0 m).cum e |x| = 0 := by
        have := one_cum_opp (s := e.opp) (m := m) (r := |x|)
        rwa [N1_1.opp_opp] at this
      rw [h12] at h11
      unfold avoid at h11
      linarith [hk.2]

end IGBlueprint.Lib.N27_4Fin
