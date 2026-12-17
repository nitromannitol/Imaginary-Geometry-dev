import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Bichords

/-!
# Node 14.1: the word arithmetic of the two marginals

The two marginal words of 14.1 are `w.more 0 2` (left path) and `w.more 2 0` (right path):
* `cum_more'`: `w.more a b` adds `a` (left) or `b` (right) to every cumulative;
* `ordered_more'`, `legal_more'`: they are ordered, and legal for `a, b ≥ 0` when `w` is legal;
* `heights_more_left`, `heights_more_right`: the boundary heights of `w.more a b` are those of `w`
  shifted by `-a λ` on the left and `+b λ` on the right;
* `diffBy_more`: the two marginal words differ by `2λ`
  (`DiffBy k (2 λ) (w.more 0 2) (w.more 2 0)`), the separating height of the printed proof, which
  gives the intervening weight `2λ/λ - 2 = 0` in Lemma twoanglefield (node 5.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

theorem atSide_more' (w : Word) (a b : ℝ) (s : Side) :
    (w.more a b).atSide s = (0, s.select a b) :: w.atSide s := by
  cases s <;> simp [Word.atSide, Side.select, Word.more]

theorem cum_more' (w : Word) (a b : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (w.more a b).cum s r = s.select a b + w.cum s r := by
  rw [N6_3.cum_eq', N6_3.cum_eq', atSide_more', List.map_cons, List.sum_cons]
  simp [abs_zero, hr]

/-- Adding constant outside weights preserves and reflects the raywise condition. -/
theorem raywise_more_iff (w : Word) (a b : ℝ) : Raywise (w.more a b) ↔ Raywise w := by
  unfold Raywise
  constructor
  · intro h s r hr
    have hsr := h s r hr
    rw [cum_more' w a b s hr, cum_more' w a b s le_rfl] at hsr
    exact add_left_cancel hsr
  · intro h s r hr
    rw [cum_more' w a b s hr, cum_more' w a b s le_rfl, h s r hr]

theorem ordered_more' {w : Word} (hw : w.ordered) (a b : ℝ) : (w.more a b).ordered := by
  have h := N6_3.ordered_more hw
  have hL : (w.more a b).xL = (N6_3.seeded w).xL := by
    funext i
    obtain ⟨i, hi⟩ := i
    cases i <;> rfl
  have hR : (w.more a b).xR = (N6_3.seeded w).xR := by
    funext i
    obtain ⟨i, hi⟩ := i
    cases i <;> rfl
  unfold Word.ordered at h ⊢
  rw [hL, hR]
  exact h

theorem legal_more' {w : Word} (hw : w.legal) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (w.more a b).legal := by
  refine ⟨ordered_more' hw.1 a b, fun s r hr => ?_⟩
  rw [cum_more' w a b s hr]
  have h := hw.2 s r hr
  cases s
  · show -2 < a + w.cum .left r
    linarith
  · show -2 < b + w.cum .right r
    linarith

theorem sumL (w : Word) (x : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i => x < w.xL i), w.ρL i) =
      (w.left.map fun p => if x < p.1 then p.2 else 0).sum := by
  rw [Finset.sum_filter]
  unfold Word.xL Word.ρL
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem w.left (fun p => if x < p.1 then p.2 else 0)

theorem sumR (w : Word) (x : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ x), w.ρR i) =
      (w.right.map fun p => if p.1 ≤ x then p.2 else 0).sum := by
  rw [Finset.sum_filter]
  unfold Word.xR Word.ρR
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem w.right (fun p => if p.1 ≤ x then p.2 else 0)

/-- **The heights of `w.more a b`.** -/
theorem heights_more (w : Word) (a b k x : ℝ) :
    (w.more a b).heights k x =
      if x < 0 then w.heights k x - lam k * a else w.heights k x + lam k * b := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  simp only [sumL, sumR]
  simp only [Word.more, List.map_cons, List.sum_cons]
  show _ = if x < 0 then _ - Real.pi / Real.sqrt k * a else _ + Real.pi / Real.sqrt k * b
  split_ifs <;> first | (exfalso; linarith) | ring

/-- **The two marginal words differ by `2λ`.** -/
theorem diffBy_more (k : ℝ) (w : Word) : DiffBy k (2 * lam k) (w.more 0 2) (w.more 2 0) := by
  intro x _
  rw [heights_more, heights_more]
  split_ifs <;> ring

/-! ### The chart transfer -/

/-- Reading a chordal law in a chart continuous on the closed half-plane is a.e. measurable. -/
theorem aemeasurable_map_chordal {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) :
    AEMeasurable (fun c : Curve => c.map f) (chordal k v) :=
  N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf (N3_2.ae_trace hk hv)

/-- **14.1 from existence and uniqueness of the half-plane pair.** `BichordIn` is the image of
`Bichord` under the chart, so existence, uniqueness and the marginals transfer. -/
theorem n14_1_of {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {f : SphereMap}
    (hf : ContinuousOn f (closure half))
    (hE : ∃ ν, Bichord k w ν ∧ ν.map Prod.fst = chordal k (w.more 0 2) ∧
      ν.map Prod.snd = chordal k (w.more 2 0))
    (hU : ∀ ν ν', Bichord k w ν → Bichord k w ν' → ν = ν') :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
      μ.map Prod.snd = chordIn f k (w.more 2 0) := by
  obtain ⟨ν, hν, h1, h2⟩ := hE
  set Φ : Curve × Curve → Curve × Curve := fun xy => (xy.1.map f, xy.2.map f) with hΦ
  have hg1 : AEMeasurable (fun c : Curve => c.map f) (ν.map Prod.fst) := by
    rw [h1]; exact aemeasurable_map_chordal hk (ordered_more' hw 0 2) hf
  have hg2 : AEMeasurable (fun c : Curve => c.map f) (ν.map Prod.snd) := by
    rw [h2]; exact aemeasurable_map_chordal hk (ordered_more' hw 2 0) hf
  have hc1 : AEMeasurable (fun xy : Curve × Curve => xy.1.map f) ν :=
    hg1.comp_aemeasurable measurable_fst.aemeasurable
  have hc2 : AEMeasurable (fun xy : Curve × Curve => xy.2.map f) ν :=
    hg2.comp_aemeasurable measurable_snd.aemeasurable
  have hΦm : AEMeasurable Φ ν := hc1.prodMk hc2
  have marg : ∀ μ, BichordIn f k w μ → μ = ν.map Φ := by
    rintro μ ⟨ν', hν', hlaw⟩
    rw [← hlaw.2, hU ν' ν hν' hν]
  refine ⟨⟨ν.map Φ, ⟨ν, hν, hΦm, rfl⟩, fun μ hμ => marg μ hμ⟩, fun μ hμ => ?_⟩
  rw [marg μ hμ]
  constructor
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hΦm]
    show ν.map ((fun c : Curve => c.map f) ∘ Prod.fst) = inChart f (chordal k (w.more 0 2))
    rw [← AEMeasurable.map_map_of_aemeasurable hg1 measurable_fst.aemeasurable, h1]
    rfl
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hΦm]
    show ν.map ((fun c : Curve => c.map f) ∘ Prod.snd) = inChart f (chordal k (w.more 2 0))
    rw [← AEMeasurable.map_map_of_aemeasurable hg2 measurable_snd.aemeasurable, h2]
    rfl

end IGBlueprint.Lib.N14_1
