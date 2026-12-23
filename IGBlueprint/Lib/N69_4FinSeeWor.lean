import IGBlueprint.Lib.N69_4FinSeeCov
import IGBlueprint.Lib.N65_1FinPok
import IGBlueprint.Lib.N65_1FinPar

/-!
# Node 69.4, `SeedStep`: two lines of one flat field

`Wo k G E A B f`: in the pocket of the line `A` which contains the mark `1`, the line `B` is read by `G` from the field of the pocket.
`flat_world`: this holds almost surely for two lines from `0` of one field with constant heights on each side, for all rational dilations at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N27_4Fin
open IGBlueprint.Lib.N65_1Fin (sideWord side_self side_opp side_legal pocket_two pasted_ae lam_pos)
open IGBlueprint.Lib.ExtWangWuLevel (paired_dil wdil_adjacent)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)
open IGBlueprint.Lib.N61_1 (wdil)

variable {k : ℝ} {w v : Word} {G : HField → Curve} {E : Set HField}

/-- **The line `B` in the pocket of `A` at the mark `1`.** -/
structure Wo (k : ℝ) (G : HField → Curve) (E : Set HField) (A B : Curve) (f : HField) : Prop where
  gA : Good A
  gB : Good B
  past : Pasted A B .right
  poc : ∃ p : Pocket, p.ofChord A ∧ p.side = .right ∧ realPt 1 ∈ p.base ∧ p.inPocket k f ∈ E ∧ p.branch B = G (p.inPocket k f)

/-- The graph of a field with its law. -/
theorem path_graph (hk : 0 < k) (hw : w.ordered) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → HField} (hF : HasLawOn P F (w.field k)) :
    PathOf k w P F fun ω => graphPath k w (F ω) := by
  obtain ⟨h1, h2⟩ := N15_6.fieldGraph_graphPath hk hw
  have hm : Measurable fun f : HField => (graphPath k w f, f) := h1.prodMk measurable_id
  refine ⟨hm.comp_aemeasurable hF.1, ?_⟩
  show P.map ((fun f : HField => (graphPath k w f, f)) ∘ F) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hF.1, hF.2, ← N37_3.paired_snd hk hw, Measure.map_map hm measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := paired k w)]
  refine Measure.map_congr ?_
  filter_upwards [h2] with p hp
  exact Prod.ext hp rfl

/-- The graph of a dilated field. -/
theorem graph_dil (hk : 0 < k) (hw : w.ordered) (hwd : ∀ c, wdil c w = w) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ f ∂w.field k, graphPath k w (dilField hc f) = (graphPath k w f).map (dilation c) := by
  obtain ⟨h1, h2⟩ := N15_6.fieldGraph_graphPath hk hw
  have h3 := ExtWangWuLevel.ae_dilRead_aux h2 c hc (by rw [paired_dil hk hw hc, hwd])
  have h4 : ∀ᵐ p ∂paired k w, graphPath k w (dilField hc p.2) = (graphPath k w p.2).map (dilation c) := by
    filter_upwards [h2, h3] with p a b
    rw [b, a]
  rw [← N37_3.paired_snd hk hw]
  refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun (h1.comp (measurable_dilField _))
    ((N61_1.measurable_cmap (N17_2Rev.continuous_dilation hc)).comp h1))).2 h4

theorem side_dil (q m c : ℝ) : wdil c (sideWord .right q m) = sideWord .right q m := wdil_adjacent _ _ _

theorem side_heights {q m x : ℝ} (hx : x ≠ 0) (hq : -2 < q) (hm : -2 < m) :
    (sideWord .right q m).heights k x = if x < 0 then -(lam k * (1 + m)) else lam k * (1 + q) := by
  have hw := (side_legal (s := .right) hq hm).1
  have hmk : x ∉ (sideWord .right q m).marks := by
    rw [N6_4Fin.mem_marks]
    rintro (h | ⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact hx h
    · have : p = (0, m) := List.mem_singleton.1 hp
      exact hx (by rw [← h, this])
    · have : p = (0, q) := List.mem_singleton.1 hp
      exact hx (by rw [← h, this])
  rcases lt_or_gt_of_ne hx with h | h
  · have hs : x ∈ Side.left.ray := by simpa [Side.ray, Side.sign] using h
    rw [N42_1Fin.heights_cum hw hs hmk, ite_eq_left h]
    have := side_opp (s := .right) (q := q) (m := m) (abs_nonneg x)
    rw [show Side.right.opp = Side.left from rfl] at this
    rw [this]; show -1 * lam k * _ = _; ring
  · have hs : x ∈ Side.right.ray := by simpa [Side.ray, Side.sign] using h
    rw [N42_1Fin.heights_cum hw hs hmk, ite_eq_right (not_lt.2 h.le), side_self (s := .right) (abs_nonneg x)]
    show 1 * lam k * _ = _; ring

variable {a b δ : ℝ}

/-- The second field has the second word. -/
theorem side_shift (hk : flowing k) (ha : -2 < a) (hb : -2 < b - δ) (hδ : 0 < δ) :
    HasLawOn ((sideWord .right b a).field k) (fun f => shift f (-(δ * lam k))) ((sideWord .right (b - δ) (a + δ)).field k) := by
  have hl := lam_pos hk.1
  have h1 := N65_1Fin.tw_law hk .right (δ * lam k) (sideWord .right b a)
  have e : N65_1Fin.tf .right (δ * lam k) = fun f : HField => shift f (-(δ * lam k)) := by
    funext f; show shift f (-(1 * (δ * lam k))) = _; rw [one_mul]
  rw [e] at h1
  have hw : (sideWord .right (b - δ) (a + δ)).legal := side_legal hb (by linarith)
  have hc : ∀ s r, 0 ≤ r → (N65_1Fin.tw k .right (δ * lam k) (sideWord .right b a)).cum s r = (sideWord .right (b - δ) (a + δ)).cum s r := by
    intro s r hr
    rw [N65_1Fin.tw_cum hk _ _ _ _ hr, mul_div_cancel_right₀ _ hl.ne']
    cases s
    · have h2 := side_opp (s := .right) (q := b) (m := a) hr
      have h3 := side_opp (s := .right) (q := b - δ) (m := a + δ) hr
      rw [show Side.right.opp = Side.left from rfl] at h2 h3
      rw [h2, h3]; show a - 1 * -1 * δ = _; ring
    · rw [side_self (s := .right) hr, side_self (s := .right) hr]; show b - 1 * 1 * δ = _; ring
  have ho : (N65_1Fin.tw k .right (δ * lam k) (sideWord .right b a)).ordered :=
    N65_1Fin.tw_ordered (side_legal (s := .right) (by linarith) ha).1
  have h2 := N37_3.paired_snd hk.1 ho
  rw [paired_eq_of_cum ⟨hk.1, hk.2.le⟩ ⟨ho, fun s r hr => (hc s r hr).symm ▸ hw.2 s r hr⟩ hw hc, N37_3.paired_snd hk.1 hw.1] at h2
  exact ⟨(N25_2.measurable_add_fld _).aemeasurable, h1.trans h2.symm⟩

/-- **Two lines of one flat field**, at the mark `1`. -/
theorem one_world (hk : flowing k) (ha : -2 < a) (hb : -2 < b - δ) (hδ : 0 < δ) (hG : Eqv k (sideWord .right (b - δ) (δ - 2)) G E) :
    ∀ᵐ f ∂(sideWord .right b a).field k, Wo k G E (graphPath k (sideWord .right b a) f)
      (graphPath k (sideWord .right (b - δ) (a + δ)) (shift f (-(δ * lam k)))) (shift f (-(δ * lam k))) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hl := lam_pos hk.1
  set P := (sideWord .right b a).field k with hP
  have hPp : IsProbabilityMeasure P := N7_1F.isProb_word k _
  have w1 : (sideWord .right b a).legal := side_legal (by linarith) ha
  have w2 : (sideWord .right (b - δ) (a + δ)).legal := side_legal hb (by linarith)
  have hA := path_graph hk.1 w1.1 (P := P) (F := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hB := path_graph hk.1 w2.1 (side_shift hk ha hb hδ)
  have law : ∀ {w : Word} {F : HField → HField} {X : HField → Curve}, w.legal → PathOf k w P F X → ∀ᵐ ω ∂P, Good (X ω) ∧ Thin .right ∅ (X ω) := by
    intro w F X hw hX
    have hp := ae_ready hk' hw .right
    rw [← N15_6.paired_fst hk.1 hw.1, ← hX.2] at hp
    exact ae_of_ae_map hX.1 (ae_of_ae_map measurable_fst.aemeasurable hp)
  have fA := law w1 hA
  have fB := law w2 hB
  have hd : DiffBy k (δ * lam k) (sideWord .right b a) (sideWord .right (b - δ) (a + δ)) := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx (Or.inl (by rw [h]; exact mem_insert _ _))
    rw [side_heights hx0 (by linarith) ha, side_heights hx0 hb (by linarith)]
    split_ifs <;> ring
  have hC := (N5_3Fin.n5_3 P hPp k (δ * lam k) hk' (mul_pos hδ hl) _ _ w1 w2 hd (fun h => absurd h hk.2.ne) id _ _ hA hB).1
  rw [mul_div_cancel_right₀ _ hl.ne'] at hC
  have hm : -2 < δ - 2 := by linarith
  have hpath := pocket_two hk' hb hm (fun r hr => side_self hr) hC fA (fB.mono fun _ h => h.1)
  have hv : (sideWord .right (b - δ) (δ - 2)).ordered := (side_legal hb hm).1
  have h5 : ∀ᵐ f ∂P, markField k .right (graphPath k (sideWord .right b a) f, shift f (-(δ * lam k))) ∈ E ∧
      markPath .right (graphPath k (sideWord .right b a) f, graphPath k (sideWord .right (b - δ) (a + δ)) (shift f (-(δ * lam k)))) =
        G (markField k .right (graphPath k (sideWord .right b a) f, shift f (-(δ * lam k)))) := by
    have h6 := N6_3Fin.ae_graph hk.1 hv hpath
    have h7 := hG.ae
    rw [← N37_3.paired_snd hk.1 hv, ← hpath.2] at h7
    filter_upwards [h6, ae_of_ae_map hpath.1 (ae_of_ae_map measurable_snd.aemeasurable h7)] with f h8 h9
    exact ⟨h9.1, h8.symm.trans h9.2.symm⟩
  filter_upwards [fA, fB, pasted_ae hC fA, h5] with f a1 a2 a3 ⟨a4, a5⟩
  obtain ⟨p, p1, p2, p3, p4⟩ := clear_pocket (e := .right) (c := graphPath k (sideWord .right b a) f) a1
  refine ⟨a1.1, a2.1, a3, p, p1, p2, p3, ?_, ?_⟩
  · rw [← markField_eq p1 p2 p4]; exact a4
  · rw [← markField_eq p1 p2 p4, ← markPath_eq a2.1 p1 p2 p4 a3]; exact a5

/-- **Two lines of one flat field**, at all rational marks. -/
theorem flat_world (hk : flowing k) (ha : -2 < a) (hb : -2 < b - δ) (hδ : 0 < δ) (hG : Eqv k (sideWord .right (b - δ) (δ - 2)) G E) :
    ∀ᵐ f ∂(sideWord .right b a).field k, ∀ c : ℚ, ∀ hc : (0:ℝ) < c, Wo k G E ((graphPath k (sideWord .right b a) f).map (dilation c))
      ((graphPath k (sideWord .right (b - δ) (a + δ)) (shift f (-(δ * lam k)))).map (dilation c)) (dilField hc (shift f (-(δ * lam k)))) := by
  have w1 : (sideWord .right b a).legal := side_legal (by linarith) ha
  have w2 : (sideWord .right (b - δ) (a + δ)).legal := side_legal hb (by linarith)
  refine ae_all_iff.2 fun c => ?_
  by_cases hc : (0:ℝ) < c
  swap
  · exact Eventually.of_forall fun f h => absurd h hc
  have h1 := one_world hk ha hb hδ hG
  rw [← field_dil hk.1 w1.1 (side_dil _ _) hc] at h1
  have h2 := graph_dil hk.1 w1.1 (side_dil _ _) hc
  have h3 := graph_dil hk.1 w2.1 (side_dil _ _) hc
  have hs := side_shift hk ha hb hδ
  rw [← hs.2] at h3
  filter_upwards [ae_of_ae_map (measurable_dilField _).aemeasurable h1, h2, ae_of_ae_map hs.1 h3] with f a1 a2 a3 _
  rw [← ExtMillerWu.dil_shift, a2, a3] at a1
  exact a1

end IGBlueprint.Lib.N69_4Fin
