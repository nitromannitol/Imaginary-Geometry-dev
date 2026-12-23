import IGBlueprint.Lib.N62_6FinTwo
import IGBlueprint.Lib.N62_6FinPkt
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N6_3FinReach

/-!
# Node 62.6, the corner of a pocket: the rescaled pocket and constant data

* `exists_sca`: the chart of a pocket may be read in a coordinate scaled by `a > 0`.
* `fla`: constant data on the base of a pocket, the flank value on the other side. `pst_fla`: for a word with constant data the boundary data of the field of a
  pocket are `fla`; so the word read from the base point `side.sign * ρ` does not depend on the pocket.
* `exists_scale`: a scale `a`, as small as we like, for which the base point `side.sign * a` is a rational point seen from `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin.Qk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (pst pword limL limR atReal_mono base_atReal atReal_deriv)
open IGBlueprint.Lib.PocketExist (dilChart dilChart_of)

variable {p : Pocket} {c : Curve} {k : ℝ}

/-- **The pocket in a scaled coordinate.** -/
theorem exists_sca (hp : p.ofChord c) {a : ℝ} (ha : 0 < a) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = p.side ∧ q.last = p.last ∧ ∀ z ∈ closure half, q.chart z = p.chart (dilation a z) := by
  have hg := PocketExist.stripChart_dil hp.2.2.2.2.1 ha
  have hbank : ∀ side, bank (dilChart p.chart a) side = bank p.chart side := PocketExist.bank_dilChart ha
  have hreal : ∀ t ∈ p.side.ray, ∃ r : ℝ, dilChart p.chart a (realPt t) = realPt r := by
    intro t ht
    have hm : dilChart p.chart a (realPt t) ∈ p.base := by
      show _ ∈ bank p.chart p.side
      rw [← hbank]
      exact ⟨realPt t, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨r, -, hr⟩ := hp.2.2.2.2.2.1 hm
    exact ⟨r, hr.symm⟩
  have hU : onSphere p.dom ⊆ half := by
    rintro _ ⟨w, hw, rfl⟩; exact N4_5.pt_mem_half (PocketExist.dom_subset_H hp hw)
  obtain ⟨α, hα, hlim⟩ := N4_5.exists_calibrated hg hU hreal
  refine ⟨⟨p.side, p.first, p.last, p.dom, dilChart p.chart a, α⟩, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hg, ?_, ?_, ?_, hp.2.2.2.2.2.2.2.2.1, hα, hlim⟩,
    rfl, rfl, fun z hz => dilChart_of hz⟩
  · show bank (dilChart p.chart a) p.side ⊆ _
    rw [hbank]; exact hp.2.2.2.2.2.1
  · show Disjoint (bank (dilChart p.chart a) p.side) _
    rw [hbank]; exact hp.2.2.2.2.2.2.1
  · show bank (dilChart p.chart a) p.side.opp = _
    rw [hbank]; exact hp.2.2.2.2.2.2.2.1

/-! ### Constant data -/

open scoped Classical in
/-- Constant data on the ray of the side `s`, the flank value off it. -/
def fla (s : Side) (C L : ℝ) : Steps := ⟨fun x => if x ∈ s.ray then C else s.sign * L, {0}⟩

theorem atReal_ne (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.ray) : p.atReal x ≠ 0 := by
  obtain ⟨y, hy, he⟩ := hp.2.2.2.2.2.1 (base_atReal hp hx)
  have h1 : y = p.atReal x := by exact_mod_cast OnePoint.coe_injective he
  rintro h
  rw [h1, h] at hy
  have h2 : 0 < p.side.sign * 0 := hy
  rw [mul_zero] at h2
  exact lt_irrefl _ h2

/-- **The data of the field of a pocket, for a word with constant data.** -/
theorem pst_fla (hp : p.ofChord c) {w : Word} {C : ℝ} (hm : ∀ y ∈ w.marks, y = 0) (hC : ∀ y, y ≠ 0 → w.heights k y = C) :
    pst hp w k = fla p.side C (lam k) := by
  have h1 : p.pocketHeights w k = (fla p.side C (lam k)).value := by
    funext x
    by_cases hx : x ∈ p.side.ray
    · exact (ite_eq_left hx).trans ((hC _ (atReal_ne hp hx)).trans (ite_eq_left hx).symm)
    · exact (ite_eq_right hx).trans (ite_eq_right hx).symm
  have h2 : (N4_5J.changes_finite hp w).toFinset = {0} := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact h
      · exact absurd (hm _ h') (atReal_ne hp h)
    · rintro rfl; exact mem_insert _ _
  show Steps.mk _ _ = Steps.mk _ _
  rw [h1, h2]; rfl

theorem two_marks (c₀ v φ : ℝ) : ∀ y ∈ ((two c₀ c₀).word k v φ).marks, y = 0 := by
  intro y hy
  rcases (N5_2Fin.word_marks (two_valid c₀ c₀) k v φ y).1 hy with h | h
  · exact h
  · rw [two_limL, two_limR, ite_self, ite_self] at h
    exact absurd rfl h

theorem two_heights (hk : 0 < k) (c₀ v φ : ℝ) {y : ℝ} (hy : y ≠ 0) : ((two c₀ c₀).word k v φ).heights k y = c₀ + φ * chi k := by
  rw [N5_2Fin.word_heights hk (two_valid c₀ c₀) v φ fun h => hy (two_marks c₀ v φ y h), two_limR, ite_self]

/-- **The word of the field of a pocket read from a base point**, for constant data. -/
theorem pword_two (hp : p.ofChord c) (hk : 0 < k) (c₀ v φ ρ : ℝ) :
    pword hp ((two c₀ c₀).word k v φ) k ρ = (fla p.side (c₀ + φ * chi k) (lam k)).word k (p.side.sign * ρ) 0 := by
  unfold pword
  rw [pst_fla hp (two_marks c₀ v φ) fun y hy => two_heights hk c₀ v φ hy]

theorem legal_two (hk : 0 < k) {c₀ φ : ℝ} (hc : |c₀ + φ * chi k| < lam k) (v : ℝ) : ((two c₀ c₀).word k v φ).legal := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  exact two_legal hk h2 (fun _ => h2) (fun _ => h1) h1

/-! ### A small scale with a rational base point -/

theorem sign_mem (s : Side) {a : ℝ} (ha : 0 < a) : s.sign * a ∈ s.ray := by
  show 0 < s.sign * (s.sign * a)
  rw [← mul_assoc, N5_2Fin.sign_sq', one_mul]; exact ha

theorem exists_scale (hp : p.ofChord c) (v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a, 0 < a ∧ a < δ ∧ ∃ v' : ℚ, p.atReal (p.side.sign * a) = v' - v := by
  have hc : ContinuousOn (fun a : ℝ => p.atReal (p.side.sign * a) + v) (Ioo 0 δ) := by
    intro a ha
    obtain ⟨d, -, hd⟩ := atReal_deriv hp (sign_mem p.side ha.1)
    have h1 : ContinuousAt (fun a : ℝ => p.side.sign * a) a := by fun_prop
    exact ((ContinuousAt.comp (g := p.atReal) hd.continuousAt h1).add continuousAt_const).continuousWithinAt
  have ho := (isPreconnected_Ioo.image _ hc).ordConnected
  have m1 : δ/3 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have m2 : δ/2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hne : p.atReal (p.side.sign * (δ/3)) + v ≠ p.atReal (p.side.sign * (δ/2)) + v := by
    intro h
    have h1 := (atReal_mono hp).injOn (sign_mem p.side m1.1) (sign_mem p.side m2.1) (add_right_cancel h)
    have h2 : p.side.sign * (p.side.sign * (δ/3)) = p.side.sign * (p.side.sign * (δ/2)) := by rw [h1]
    rw [← mul_assoc, ← mul_assoc, N5_2Fin.sign_sq', one_mul, one_mul] at h2
    linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (min_lt_max.2 hne)
  obtain ⟨a, ha, he⟩ := ho.uIcc_subset (mem_image_of_mem _ m1) (mem_image_of_mem _ m2) ⟨hr1.le, hr2.le⟩
  exact ⟨a, ha.1, ha.2, r, by linarith [show p.atReal (p.side.sign * a) + v = r from he]⟩

end IGBlueprint.Lib.N62_6Fin.Qk
