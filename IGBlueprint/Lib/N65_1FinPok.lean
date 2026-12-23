import IGBlueprint.Lib.N27_4FinPairing
import IGBlueprint.Lib.N5_3Closed

/-!
# Node 65.1: the turned line in the pocket of the first

`sideWord σ q m`: weight `q` at the origin on the side `σ` and `m` on the other side. `pocket_two` generalises `N27_4Fin.pocket_pair` to a second word
which is flat, with any value `q`, on the side of the pocket. `turned_pocket`: two lines of one field, the second turned by `b/χ` to the side `σ`,
the first flat on the side `σ`: in the marked chart of the side `σ` of the first line the second one is the line of `sideWord σ (-b/λ) (b/λ-2)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N4_5J
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N27_4Fin

/-- Weight `q` at the origin on the side `s`, weight `m` on the other side. -/
def sideWord (s : Side) (q m : ℝ) : Word := .adjacent (s.select q m) (s.select m q)

theorem side_self {s : Side} {q m r : ℝ} (hr : 0 ≤ r) : (sideWord s q m).cum s r = q := by
  rw [N14_1.cum_list']
  cases s <;> simp [sideWord, Word.adjacent, Word.atSide, Side.select, hr]

theorem side_opp {s : Side} {q m r : ℝ} (hr : 0 ≤ r) : (sideWord s q m).cum s.opp r = m := by
  rw [N14_1.cum_list']
  cases s <;> simp [sideWord, Word.adjacent, Word.atSide, Side.select, Side.opp, hr]

theorem side_legal {s : Side} {q m : ℝ} (hq : -2 < q) (hm : -2 < m) : (sideWord s q m).legal := by
  cases s
  · exact N7_1.legal_adj hq hm
  · exact N7_1.legal_adj hm hq

theorem side_ready {s : Side} {q m : ℝ} (hq : -2 < q) (hm : -2 < m) : (sideWord s q m).ready := N5_2.ready_of_legal (side_legal hq hm)

/-- A flat reading is the word with two weights. -/
theorem read_two {k q m : ℝ} (hk : ordinary k) (hq : -2 < q) (hm : -2 < m) {p : Pocket} {w v : Word}
    (hw : ∀ r, 0 ≤ r → w.cum p.side r = q) (hv : p.readsWord w v m) : paired k v = paired k (sideWord p.side q m) := by
  have hc : ∀ s r, 0 ≤ r → v.cum s r = (sideWord p.side q m).cum s r := by
    intro s r hr
    rcases N6_5Fin.side_or s p.side with rfl | rfl
    · refine N6_5Fin.cum_eq_of_pos (fun r hr => ?_) hr
      have h1 : p.side.sign * r ∈ p.side.ray := by
        show 0 < p.side.sign * (p.side.sign * r)
        cases p.side <;> simpa [Side.sign] using hr
      have h2 := hv.2.2 _ h1
      have h3 : |p.side.sign * r| = r := by
        cases p.side <;> simp [Side.sign, abs_of_pos hr]
      rw [h3] at h2
      rw [h2, Pocket.read, hw _ (abs_nonneg _), side_self hr.le]
    · rw [hv.2.1 r hr, side_opp hr]
  have hl := side_legal (s := p.side) hq hm
  exact paired_eq_of_cum hk ⟨hv.1, fun s r hr => (hc s r hr).symm ▸ hl.2 s r hr⟩ hl hc

/-- **The second line in the pocket of the first**, for a second word which is flat on the side of the pocket. -/
theorem pocket_two {k q m : ℝ} (hk : ordinary k) (hq : -2 < q) (hm : -2 < m) {e : Side} {w : Word}
    (hw : ∀ r, 0 ≤ r → w.cum e r = q) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Curve} {F : Ω → HField}
    (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k e w m))
    (hA : ∀ᵐ ω ∂P, A ω ∈ Clear e) (hB : ∀ᵐ ω ∂P, Good (B ω)) :
    PathOf k (sideWord e q m) P (fun ω => markField k e (A ω, F ω)) (fun ω => markPath e (A ω, B ω)) := by
  obtain ⟨K, hG, hR⟩ := hC
  have hAm : AEMeasurable A P := hG.1
  have hBF : AEMeasurable (fun ω => (B ω, F ω)) P := hG.2.1
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_markField k e
  let T : Curve × (Curve × HField) → Curve × HField := fun x => (markPath e (x.1, x.2.1), Φ (x.1, x.2.2))
  have hT : Measurable T :=
    ((measurable_obsBranch e 1).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have heq : (fun ω => (markPath e (A ω, B ω), markField k e (A ω, F ω))) =ᵐ[P] fun ω => T (A ω, (B ω, F ω)) := by
    filter_upwards [hA] with ω h
    show _ = (markPath e (A ω, B ω), Φ (A ω, F ω))
    rw [hΦe _ h]
  have hTm : AEMeasurable (fun ω => T (A ω, (B ω, F ω))) P := hT.comp_aemeasurable (hAm.prodMk hBF)
  have hR' := ae_of_ae_map hAm hR
  have hBK : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), Good y.1 := N8_1Fin.given_ae hG (p := fun x => Good x.2.1) hB
  have hfib : ∀ᵐ ω ∂P, ∀ S : Set (Curve × HField), MeasurableSet S →
      ∫⁻ y, (T ⁻¹' S).indicator 1 (A ω, y) ∂K (A ω) = paired k (sideWord e q m) S := by
    filter_upwards [hR', hBK, hA] with ω h1 h2 h3 S hS
    obtain ⟨p, hp, hs, -, hF⟩ := clear_pocket h3
    obtain ⟨v, hv, hP, -⟩ := h1.2.1 p hp hs
    have hp1 : AEMeasurable (Prod.fst : Curve × HField → Curve) (K (A ω)) := measurable_fst.aemeasurable
    have h4 : ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 e := ae_of_ae_map hp1 h1.1.2.1
    have h5 : ∀ᵐ y ∂K (A ω), T (A ω, y) = (p.branch y.1, p.inPocket k y.2) := by
      filter_upwards [h2, h4] with y a1 a2
      show (markPath e (A ω, y.1), Φ (A ω, y.2)) = _
      rw [hΦe _ h3, markField_eq hp hs hF, markPath_eq a1 hp hs hF a2]
    have h6 : (K (A ω)).map (fun y => T (A ω, y)) = paired k (sideWord e q m) := by
      rw [Measure.map_congr h5, hP.2]
      subst hs
      exact read_two hk hq hm hw hv
    have hTA : Measurable fun y => T (A ω, y) := hT.comp measurable_prodMk_left
    rw [← h6, Measure.map_apply hTA hS, ← lintegral_indicator_one (hTA hS)]
    rfl
  refine ⟨hTm.congr heq.symm, ?_⟩
  rw [Measure.map_congr heq]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply_of_aemeasurable hTm hS]
  have h7 := (N8_1Fin.given_lint hG (Λ := (T ⁻¹' S).indicator 1)
    ((measurable_one.indicator (hT hS)).comp_aemeasurable (hAm.prodMk hBF))).2.2
  have h8 : ∫⁻ ω, (T ⁻¹' S).indicator 1 (A ω, (B ω, F ω)) ∂P = P ((fun ω => T (A ω, (B ω, F ω))) ⁻¹' S) := by
    have hn : NullMeasurableSet ((fun ω => T (A ω, (B ω, F ω))) ⁻¹' S) P := hTm.nullMeasurableSet_preimage hS
    rw [← lintegral_indicator_one₀ hn]
    rfl
  rw [← h8, ← h7, lintegral_congr_ae (hfib.mono fun ω h => h S hS), lintegral_const, measure_univ, mul_one]

/-- The pasting of the second line along the first, for almost every sample. -/
theorem pasted_ae {k m : ℝ} {e : Side} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Curve} {F : Ω → HField}
    (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k e w m)) (hA : ∀ᵐ ω ∂P, A ω ∈ Clear e) :
    ∀ᵐ ω ∂P, Pasted (A ω) (B ω) e := by
  obtain ⟨K, hG, hR⟩ := hC
  have hAm : AEMeasurable A P := hG.1
  have hBF : AEMeasurable (fun ω => (B ω, F ω)) P := hG.2.1
  have hR' := ae_of_ae_map hAm hR
  have hRd : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (A ω), (A ω, y.1) ∈ Reads e := by
    filter_upwards [hR', hA] with ω h1 a2
    have a1 : ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 e := ae_of_ae_map measurable_fst.aemeasurable h1.1.2.1
    filter_upwards [a1] with y hy using reads_of_pasted a2.1 a2.2 hy
  let N : Set (Curve × (Curve × HField)) := {x | (x.1, x.2.1) ∉ Reads e}
  have hN : MeasurableSet N := ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (measurableSet_reads e)).compl
  have h7 := (N8_1Fin.given_lint hG (Λ := N.indicator 1) ((measurable_one.indicator hN).comp_aemeasurable (hAm.prodMk hBF))).2.2
  have h9 : ∫⁻ ω, ∫⁻ y, N.indicator 1 (A ω, y) ∂K (A ω) ∂P = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hRd] with ω h
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [h] with y hy
    exact indicator_of_notMem (fun hh : (A ω, y) ∈ N => hh hy) _
  rw [h9] at h7
  have h10 := (lintegral_eq_zero_iff' ((measurable_one.indicator hN).comp_aemeasurable (hAm.prodMk hBF))).1 h7.symm
  filter_upwards [h10] with ω h
  have : (A ω, (B ω, F ω)) ∉ N := fun hh => by
    have h' : N.indicator (1 : Curve × (Curve × HField) → ℝ≥0∞) (A ω, (B ω, F ω)) = 0 := h
    rw [indicator_of_mem hh] at h'
    exact one_ne_zero h'
  exact pasted_of_reads (not_not.1 this)

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- **Two lines of one field**, the second turned by `b/χ` to the side `σ`; the first word is flat on the side `σ`. -/
theorem turned_pocket {k b : ℝ} (hk : flowing k) (hb : 0 < b) (hb2 : b < 2 * lam k) {σ : Side} {w v : Word} (hw : w.legal) (hv : v.legal)
    (h0 : ∀ r, 0 ≤ r → w.cum σ r = 0) (hc : ∀ s r, 0 ≤ r → v.cum s r = w.cum s r - σ.sign * s.sign * (b / lam k))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Curve} {F : Ω → HField}
    (hA : PathOf k w P F A) (hB : PathOf k v P (fun ω => shift (F ω) (-(σ.sign * b))) B) :
    PathOf k (sideWord σ (-(b / lam k)) (b / lam k - 2)) P (fun ω => markField k σ (A ω, shift (F ω) (-(σ.sign * b))))
      (fun ω => markPath σ (A ω, B ω)) ∧ ∀ᵐ ω ∂P, A ω ∈ Clear σ ∧ Pasted (A ω) (B ω) σ := by
  have hl := lam_pos hk.1
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have h1 : 0 < b / lam k := div_pos hb hl
  have h2 : b / lam k < 2 := by rwa [div_lt_iff₀ hl]
  have law : ∀ {w : Word} {G : Ω → HField} {X : Ω → Curve}, w.legal → PathOf k w P G X → ∀ᵐ ω ∂P, Good (X ω) ∧ Thin σ ∅ (X ω) := by
    intro w G X hw hX
    have hp := ae_ready hk' hw σ
    rw [← N15_6.paired_fst hk.1 hw.1, ← hX.2] at hp
    exact ae_of_ae_map hX.1 (ae_of_ae_map measurable_fst.aemeasurable hp)
  have fA := law hw hA
  have fB := law hv hB
  have hclear : ∀ᵐ ω ∂P, A ω ∈ Clear σ := fA
  have hd : ∀ x, x ∉ w.marks ∪ v.marks → w.heights k x = v.heights k x + σ.sign * b := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx (Or.inl (by rw [h]; exact mem_insert _ _))
    obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · exact ⟨.left, by simpa [Side.ray, Side.sign] using h⟩
      · exact ⟨.right, by simpa [Side.ray, Side.sign] using h⟩
    rw [N42_1Fin.heights_cum hw.1 hs fun h => hx (Or.inl h), N42_1Fin.heights_cum hv.1 hs fun h => hx (Or.inr h), hc s _ (abs_nonneg x)]
    have h3 : s.sign * s.sign = 1 := N7_3Fin.sign_sq s
    have h4 : lam k * (b / lam k) = b := by field_simp
    calc s.sign * lam k * (1 + w.cum s |x|) = s.sign * lam k * (1 + (w.cum s |x| - σ.sign * s.sign * (b / lam k))) +
          s.sign * s.sign * σ.sign * (lam k * (b / lam k)) := by ring
      _ = _ := by rw [h3, h4]; ring
  have hq : ∀ r, 0 ≤ r → v.cum σ r = -(b / lam k) := fun r hr => by
    rw [hc σ r hr, h0 r hr, N7_3Fin.sign_sq]; ring
  have hC : Conditional P A (fun ω => (B ω, shift (F ω) (-(σ.sign * b)))) (ReadsSecond k σ v (b / lam k - 2)) := by
    cases σ with
    | right =>
      have e : ∀ x : ℝ, Side.right.sign * x = x := fun x => one_mul x
      simp only [e] at hB hd ⊢
      exact (N5_3Fin.n5_3 P inferInstance k b hk' hb w v hw hv hd (fun h => absurd h hk.2.ne) F A B hA hB).1
    | left =>
      have e : ∀ x : ℝ, Side.left.sign * x = -x := fun x => by show (-1 : ℝ) * x = -x; ring
      simp only [e, neg_neg] at hB hd ⊢
      have hd' : DiffBy k b v w := fun x hx => by
        rw [hd x (by rwa [union_comm])]; ring
      have hF : ∀ ω, shift (shift (F ω) b) (-b) = F ω := fun ω => by
        rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
      exact (N5_3Fin.n5_3 P inferInstance k b hk' hb v w hv hw hd' (fun h => absurd h hk.2.ne) (fun ω => shift (F ω) b) B A hB
        (by simpa only [hF] using hA)).2
  refine ⟨pocket_two hk' (by linarith) (by linarith) hq hC hclear (fB.mono fun _ h => h.1), ?_⟩
  filter_upwards [hclear, pasted_ae hC hclear] with ω a b using ⟨a, b⟩

end IGBlueprint.Lib.N65_1Fin
