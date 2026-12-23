import IGBlueprint.Lib.N28_2P9Def
import IGBlueprint.Lib.N28_2P2World
import IGBlueprint.Lib.N14_1Pair

/-!
# Node 28.2, piece P9c: the field beside a line

`field_flat`: the field of a word with constant partial sums on both sides is the field with two constant boundary
values. `ae_clear`: a chord whose partial sums are at least `avoid k` meets the real line only at its root.
`pocket_flat`: from the conditional law of 5.3, the field in the pocket on the side `e` of a line is a flat field,
independent of the line.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N28_2P2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin
open InteractingSLE

namespace IGBlueprint.Lib.N28_2P9Low

/-- **The field of a word with constant partial sums.** -/
theorem field_flat {k a b : ℝ} (hk : flowing k) {v : Word} (hv : v.ordered) (hl : ∀ r, 0 ≤ r → v.cum .left r = a)
    (hr : ∀ r, 0 ≤ r → v.cum .right r = b) :
    v.field k = N28_2P9.flat (-(lam k * (1 + a))) (lam k * (1 + b)) := by
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hlam : 0 < lam k := N4_3.lam_pos hk.1
  set θ₂ := lam k * a / chi k with h2
  set θ₁ := -(lam k * b) / chi k with h1
  have e2 : θ₂ * chi k = lam k * a := div_mul_cancel₀ _ hχ.ne'
  have e1 : θ₁ * chi k = -(lam k * b) := div_mul_cancel₀ _ hχ.ne'
  set c := commonSteps k θ₁ θ₂ with hc
  have hcv : c.valid := common_valid k θ₁ θ₂
  have hcum : ∀ s r, 0 ≤ r → v.cum s r = (c.word k 0 0).cum s r := fun s r hr0 => by
    obtain ⟨g1, g2⟩ := common_cum hk.1 θ₁ θ₂ 0 hr0
    cases s
    · rw [hl r hr0]
      refine mul_left_cancel₀ hlam.ne' ?_
      rw [g1, sub_zero, e2]
    · rw [hr r hr0]
      refine mul_left_cancel₀ hlam.ne' ?_
      rw [g2, sub_mul, e1]; ring
  have hh := N14_1.heights_eq_of_cum (k := k) hv (N5_2.word_ordered c k 0 0) hcum
  have hval : c = ⟨twoSided (-(lam k * (1 + a))) (lam k * (1 + b)), {0}⟩ := by
    show (⟨twoSided (-lam k - θ₂ * chi k) (lam k - θ₁ * chi k), {0}⟩ : Steps) = _
    rw [e1, e2]
    congr 2 <;> ring
  have m1 := N4_1.mean_spec' k v
  have m2 := N25_6Fin.mean_spec hcv
  have hfin : (v.marks ∪ (c.word k 0 0).marks ∪ {0} : Set ℝ).Finite :=
    ((N4_1.marks_finite v).union (N4_1.marks_finite _)).union (finite_singleton 0)
  have he : EqOn (v.mean k) c.mean QuantumZipper.H := by
    refine Impl.eqOn_of_isBoundedHarmonicExtension hfin (g := v.heights k) ?_ ?_
    · refine ⟨m2.1, m2.2.1, fun x hx => ?_⟩
      have hx0 : x ≠ 0 := fun h => hx (Or.inr h)
      have h3 : v.heights k x = c.value x := by
        rw [hh, word_heights hk.1 hcv 0 0 fun h => hx (Or.inl (Or.inr h)), zero_mul, add_zero, add_zero]
        refine limR_eq ?_
        rcases lt_or_gt_of_ne hx0 with h4 | h4
        · filter_upwards [Ioo_mem_nhdsGT h4] with y hy
          show twoSided _ _ y = twoSided _ _ x
          rw [twoSided, twoSided, ite_eq_left hy.2, ite_eq_left h4]
        · filter_upwards [self_mem_nhdsWithin] with y hy
          have hy' : x < y := hy
          show twoSided _ _ y = twoSided _ _ x
          rw [twoSided, twoSided, ite_eq_right (not_lt.2 (h4.trans hy').le), ite_eq_right (not_lt.2 h4.le)]
      rw [h3]
      exact m2.2.2 x fun h => hx0 (Finset.mem_singleton.1 (Finset.mem_coe.1 h))
    · exact ⟨m1.1, m1.2.1, fun x hx => m1.2.2 x fun h => hx (Or.inl (Or.inl h))⟩
  show gffLaw hWin (v.mean k) = (⟨twoSided (-(lam k * (1 + a))) (lam k * (1 + b)), {0}⟩ : Steps).law
  rw [← hval]
  exact N15_6.gffLaw_congr he

/-- **A chord with partial sums at least `avoid k` meets the real line only at its root.** -/
theorem ae_clear {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) (hc : ∀ s r, 0 ≤ r → avoid k ≤ w.cum s r) (e : Side) :
    ∀ᵐ c ∂chordal k w, c ∈ Clear e ∧ ∀ x : ℝ, x ≠ 0 → realPt x ∉ c.trace := by
  have hr := N5_2.ready_of_legal hw
  have hs := ae_strand hk hr fun s x hx => by
    have := hc s _ (abs_nonneg x)
    unfold crit; unfold avoid at this; linarith [hk.2]
  obtain ⟨G, hG, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader ⟨hk.1, hk.2.le⟩ hr
  have h1 : ∀ᵐ c ∂chordal k w, StrandOK k w (G c) :=
    ae_of_ae_map hG.aemeasurable (by rw [hmap]; exact hs)
  filter_upwards [N5_3Fin.ae_ready ⟨hk.1, hk.2.le⟩ hw e, hae, h1] with c h0 h2 h3
  refine ⟨h0, fun x hx hmem => ?_⟩
  rw [← h2.1, N9_2Path.trace_path h3.reg.gen] at hmem
  obtain ⟨u, hu, h4⟩ := hmem
  unfold Stage.fromTime at h4
  split_ifs at h4 with h5
  · have h6 : (G c).η (u / (1 - u)).toNNReal = (x : ℂ) := OnePoint.coe_injective h4
    obtain ⟨s, hs'⟩ := exists_side hx
    have h7 := h3.visit _ (pos_iff_ne_zero.2 fun h8 => by
      rw [h8, h3.reg.gen.1.1] at h6
      exact hx (by exact_mod_cast h6.symm)) (by rw [h2.2.2.2.2.2.2 hw]; exact le_top) s x hs' h6
    linarith [h7.2, hc s _ (abs_nonneg x)]
  · rw [Stage.endPoint, ite_eq_left (h2.2.2.2.2.2.2 hw)] at h4
    exact OnePoint.infty_ne_coe _ h4

/-- The two boundary values beside a line: the sums `m` on the side of the line, `ρ` on the side `e`. -/
def lowL (k : ℝ) (e : Side) (m ρ : ℝ) : ℝ := -(lam k * (1 + e.select ρ m))
def lowR (k : ℝ) (e : Side) (m ρ : ℝ) : ℝ := lam k * (1 + e.select m ρ)

/-- **The field in the pocket beside a line is flat and independent of this line.** -/
theorem pocket_flat {k m ρ : ℝ} (hk : flowing k) {e : Side} {w : Word} (hw : ∀ r, 0 ≤ r → w.cum e r = ρ)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Curve}
    {F : Ω → HField} (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k e w m)) (hA : ∀ᵐ ω ∂P, A ω ∈ Clear e) :
    AEMeasurable (fun ω => markField k e (A ω, F ω)) P ∧
      P.map (fun ω => (A ω, markField k e (A ω, F ω))) = (P.map A).prod (N28_2P9.flat (lowL k e m ρ) (lowR k e m ρ)) := by
  obtain ⟨K, hG, hR⟩ := hC
  have hAm : AEMeasurable A P := hG.1
  have hBF : AEMeasurable (fun ω => (B ω, F ω)) P := hG.2.1
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_markField k e
  let T : Curve × (Curve × HField) → HField := fun x => Φ (x.1, x.2.2)
  have hT : Measurable T := hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have heq : (fun ω => markField k e (A ω, F ω)) =ᵐ[P] fun ω => T (A ω, (B ω, F ω)) := by
    filter_upwards [hA] with ω h
    show _ = Φ (A ω, F ω)
    rw [hΦe _ h]
  have hTm : AEMeasurable (fun ω => T (A ω, (B ω, F ω))) P := hT.comp_aemeasurable (hAm.prodMk hBF)
  have hR' := ae_of_ae_map hAm hR
  set μ := N28_2P9.flat (lowL k e m ρ) (lowR k e m ρ) with hμ
  have hμp : IsProbabilityMeasure μ :=
    N42_1Fin.prob_law hk (b := ⟨twoSided (lowL k e m ρ) (lowR k e m ρ), {0}⟩) (twoSided_valid _ _)
  have hfib : ∀ᵐ ω ∂P, (K (A ω)).map (fun y => T (A ω, y)) = μ := by
    filter_upwards [hR', hA] with ω h1 h3
    obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket h3
    obtain ⟨v, hv, hP, -⟩ := h1.2.1 p hp hs
    have h5 : (fun y : Curve × HField => T (A ω, y)) = fun y => p.inPocket k y.2 := by
      funext y
      show Φ (A ω, y.2) = _
      rw [hΦe _ h3, markField_eq hp hs hF]
    have h6 : (K (A ω)).map (fun y => p.inPocket k y.2) = v.field k := by
      rw [← N37_3.paired_snd hk.1 hv.1, ← hP.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
      rfl
    have c1 : ∀ r, 0 ≤ r → v.cum e.opp r = m := by rw [← hs]; exact hv.2.1
    have c2 : ∀ r, 0 ≤ r → v.cum e r = ρ := by
      have h7 : ∀ r, 0 < r → v.cum e r = ρ := fun r hr => by
        have h1 : p.side.sign * r ∈ p.side.ray := by
          show 0 < p.side.sign * (p.side.sign * r)
          cases p.side <;> simpa [Side.sign] using hr
        have h2 := hv.2.2 _ h1
        have h3 : |p.side.sign * r| = r := by cases p.side <;> simp [Side.sign, abs_of_pos hr]
        rw [h3, Pocket.read, hs, hw _ (abs_nonneg _)] at h2
        exact h2
      intro r hr
      rcases hr.lt_or_eq with h8 | h8
      · exact h7 r h8
      · subst h8
        obtain ⟨r, e1, e3⟩ := ((N5_3.eventually_cum v e 0).and self_mem_nhdsWithin).exists
        rw [← e1, h7 r e3]
    rw [h5, h6, hμ]
    cases e
    · exact field_flat hk hv.1 c2 c1
    · exact field_flat hk hv.1 c1 c2
  refine ⟨hTm.congr heq.symm, ?_⟩
  have heq' : (fun ω => (A ω, markField k e (A ω, F ω))) =ᵐ[P] fun ω => (A ω, T (A ω, (B ω, F ω))) := by
    filter_upwards [heq] with ω h
    exact Prod.ext rfl h
  rw [Measure.map_congr heq']
  refine Measure.ext fun S hS => ?_
  let U : Curve × (Curve × HField) → Curve × HField := fun x => (x.1, T x)
  have hU : Measurable U := measurable_fst.prodMk hT
  have hUm : AEMeasurable (fun ω => U (A ω, (B ω, F ω))) P := hU.comp_aemeasurable (hAm.prodMk hBF)
  show P.map (fun ω => U (A ω, (B ω, F ω))) S = _
  rw [Measure.map_apply_of_aemeasurable hUm hS, Measure.prod_apply hS,
    lintegral_map' (measurable_measure_prodMk_left hS).aemeasurable hAm]
  have h7 := (N8_1Fin.given_lint hG (Λ := (U ⁻¹' S).indicator 1)
    ((measurable_one.indicator (hU hS)).comp_aemeasurable (hAm.prodMk hBF))).2.2
  have h8 : ∫⁻ ω, (U ⁻¹' S).indicator 1 (A ω, (B ω, F ω)) ∂P = P ((fun ω => U (A ω, (B ω, F ω))) ⁻¹' S) := by
    have hn : NullMeasurableSet ((fun ω => U (A ω, (B ω, F ω))) ⁻¹' S) P := hUm.nullMeasurableSet_preimage hS
    rw [← lintegral_indicator_one₀ hn]
    rfl
  rw [← h8, ← h7]
  refine lintegral_congr_ae (hfib.mono fun ω h => ?_)
  have hTA : Measurable fun y => T (A ω, y) := hT.comp measurable_prodMk_left
  have hSA : MeasurableSet (Prod.mk (A ω) ⁻¹' S) := measurable_prodMk_left hS
  show ∫⁻ y, (U ⁻¹' S).indicator 1 (A ω, y) ∂K (A ω) = μ (Prod.mk (A ω) ⁻¹' S)
  rw [← h, Measure.map_apply hTA hSA, ← lintegral_indicator_one (hTA hSA)]
  rfl

end IGBlueprint.Lib.N28_2P9Low
