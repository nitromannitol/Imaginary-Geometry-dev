import IGBlueprint.Lib.N28_4FinIso
import IGBlueprint.Lib.N28_2FinTrackC
import IGBlueprint.Lib.N27_3_Extend

/-! Equal pieces of two paths without constant stretches correspond by an increasing change of
time. No global injectivity is used, so the paths may hit themselves. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- Two paths without constant stretches have equal pieces only through an increasing change of
time. -/
theorem fol_of_moves {α β : ℝ → ℂ} {r t u w : ℝ} (hrt : r < t) (huw : u < w)
    (ca : ContinuousOn α (Icc r t)) (cb : ContinuousOn β (Icc u w))
    (ma : ∀ q q' : ℝ, r ≤ q → q < q' → q' ≤ t → ∃ m ∈ Icc q q', α m ≠ α q)
    (mb : ∀ q q' : ℝ, u ≤ q → q < q' → q' ≤ w → ∃ m ∈ Icc q q', β m ≠ β q)
    (h : arc α r t = arc β u w) : ∃ ς, ς r = u ∧ ς t = w ∧ Fol α β r t ς := by
  have hmv : ∀ {δ : ℝ → ℂ} {A B : ℝ} (hAB : A < B) (cd : ContinuousOn δ (Icc A B)),
      (∀ q q' : ℝ, A ≤ q → q < q' → q' ≤ B → ∃ m ∈ Icc q q', δ m ≠ δ q) → ∀ a b : I, a < b →
        ∃ q ∈ Icc a b, IGBlueprint.Lib.N27_3Fin.arcRaw δ A B hAB.le cd q ≠ IGBlueprint.Lib.N27_3Fin.arcRaw δ A B hAB.le cd a := by
    intro δ A B hAB cd hd a b hab
    have hab' : (a : ℝ) < b := hab
    have hBA : 0 < B - A := by linarith
    obtain ⟨q, hq, hne⟩ := hd (A + (B - A) * a) (A + (B - A) * b) (by nlinarith [a.2.1])
      (by nlinarith) (by nlinarith [b.2.2])
    have h1 : (a : ℝ) ≤ (q - A) / (B - A) := by rw [le_div_iff₀ hBA]; linarith [hq.1]
    have h2 : (q - A) / (B - A) ≤ b := by rw [div_le_iff₀ hBA]; linarith [hq.2]
    refine ⟨⟨(q - A) / (B - A), a.2.1.trans h1, h2.trans b.2.2⟩, ⟨h1, h2⟩, fun he => hne ?_⟩
    have he' : pt (δ (A + (B - A) * ((q - A) / (B - A)))) = pt (δ (A + (B - A) * a)) := he
    rw [mul_div_cancel₀ _ hBA.ne', add_sub_cancel] at he'
    exact OnePoint.coe_injective he'
  rw [arc_eq hrt.le ca, arc_eq huw.le cb] at h
  obtain ⟨G, hG⟩ := iso_of_ofRaw (hmv hrt ca ma) (hmv huw cb mb) h
  have h0 : 0 < t - r := by linarith
  have h1 : 0 < w - u := by linarith
  let ψ : ℝ → I := fun q => projIcc 0 1 zero_le_one ((q - r) / (t - r))
  have hmem : ∀ q ∈ Icc r t, (q - r) / (t - r) ∈ Icc (0 : ℝ) 1 := fun q hq =>
    ⟨div_nonneg (by linarith [hq.1]) h0.le, (div_le_one h0).2 (by linarith [hq.2])⟩
  have hψ : ∀ q ∈ Icc r t, ((ψ q : I) : ℝ) = (q - r) / (t - r) := fun q hq => by
    simp only [ψ]; rw [projIcc_of_mem _ (hmem q hq)]
  refine ⟨fun q => u + (w - u) * (G (ψ q) : I), ?_, ?_, ?_, fun a hA b hB hab => ?_, fun q hq => ?_⟩
  · have : ψ r = 0 := Subtype.ext (by rw [hψ r ⟨le_rfl, hrt.le⟩]; simp)
    simp only [this, N1_2.orderIso_zero]; simp
  · have : ψ t = 1 := Subtype.ext (by rw [hψ t ⟨hrt.le, le_rfl⟩]; simp [h0.ne'])
    simp only [this, N1_2.orderIso_one]; simp
  · refine Continuous.continuousOn ?_
    exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
      (G.continuous.comp (continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)))))
  · have h2 : ψ a < ψ b := by
      show ((ψ a : I) : ℝ) < ψ b
      rw [hψ a hA, hψ b hB]
      exact div_lt_div_of_pos_right (by linarith) h0
    have h3 : ((G (ψ a) : I) : ℝ) < G (ψ b) := G.strictMono h2
    show u + (w - u) * _ < u + (w - u) * _
    nlinarith
  · have h2 := hG (ψ q)
    have h3 : pt (β (u + (w - u) * (G (ψ q) : I))) = pt (α (r + (t - r) * (ψ q : I))) := h2
    rw [hψ q hq, mul_div_cancel₀ _ h0.ne', add_sub_cancel] at h3
    exact OnePoint.coe_injective h3

theorem corr_of_piece_moves {a b : Passage} {s u t w : ℝ} (hsu : s < u) (htw : t < w)
    (ha : ContinuousOn a.pos (Icc s u))
    (ma : ∀ q q' : ℝ, s ≤ q → q < q' → q' ≤ u → ∃ m ∈ Icc q q', a.pos m ≠ a.pos q)
    (hb : ContinuousOn b.pos (Icc t w))
    (mb : ∀ q q' : ℝ, t ≤ q → q < q' → q' ≤ w → ∃ m ∈ Icc q q', b.pos m ≠ b.pos q)
    (h : a.piece s u = b.piece t w) : ∃ φ, IGBlueprint.Lib.N27_3.Corr a b s u t w φ := by
  obtain ⟨φ, h1, h2, h3⟩ := fol_of_moves hsu htw ha hb ma mb h
  refine ⟨φ, h3.mono, h3.cont, h1, h2, ?_, fun x hx => (h3.pos x hx).symm⟩
  have := h3.cont.surjOn_Icc (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le)
  rwa [h1, h2] at this

theorem path_moves {a : Passage} (pa : IsPath a) {p q : ℝ} (hp : p ∈ a.I) (hq : q ∈ a.I) :
    ∀ x x' : ℝ, p ≤ x → x < x' → x' ≤ q → ∃ m ∈ Icc x x', a.pos m ≠ a.pos x := fun x _ h1 h2 h3 =>
  LocArc.moves (locArc_of (pa.arc x (pa.ord.out hp hq ⟨h1, h2.le.trans h3⟩))) h2

end IGBlueprint.Lib.N28_4Fin
