import IGBlueprint.Lib.N4_5B
import IGBlueprint.Windows
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N37_3Mush
import IGBlueprint.Lib.N27_4MushroomNest

/-!
# Node 27.4, part 33: valid 7-segment `Cap` and `Nest` from `MushroomSpec`

Completes the concrete `Cap.valid` and `Nest.valid` proofs for the rational mushroom family
`MushroomSpec` (`N27_4MushroomNest.lean`):
* `MushroomSpec.edgeFun`: 7-segment piecewise-linear path `γ : ℝ → ℂ` on `[0, 1]` tracing the
  boundary of `m.insideSet` in `H` from `(-δ, 0)` to `(δ, 0)` with vertical entry/exit legs.
* `MushroomSpec.toCap`: the `Cap` `⟨-m.δ, m.δ, Curve.ofFun (pt ∘ m.edgeFun), m.insideWin⟩`.
* `MushroomSpec.toCap_valid`: proves `m.toCap.valid` (all 8 clauses: `-δ < 0 < δ`,
  `PieceSmoothCrosscut` with `n = 7`, `start = realPt (-δ)`, `finish = realPt δ`,
  `IsComp (half \ edge.trace) (onSphere m.insideWin)`, `frontier = edge.trace ∪ realPt '' flat`,
  `pole ∉ closure (onSphere m.insideWin)`).
* `MushroomSpec.toCap_within`: `m₁.strictlyWithin m₂ → m₁.toCap.within m₂.toCap`.
* `exists_valid_mushroomNest_covering`: for ANY compact `K ⊆ H ∪ {0}` and ANY `r_free > 0`,
  produces a valid `Nest N` with `N.outer.flat ⊆ Ioo (-r_free) r_free` and `K ∩ H ⊆ points N.inner.inside`!
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

namespace MushroomSpec

/-- The 8 vertices of the 7-segment mushroom crosscut from `(-δ, 0)` to `(δ, 0)`. -/
def vtx (m : MushroomSpec) : Fin 8 → ℂ
  | ⟨0, _⟩ => ⟨-(m.δ : ℝ), 0⟩
  | ⟨1, _⟩ => ⟨-(m.δ : ℝ), (m.hNeck : ℝ)⟩
  | ⟨2, _⟩ => ⟨(m.L : ℝ), (m.hNeck : ℝ)⟩
  | ⟨3, _⟩ => ⟨(m.L : ℝ), (m.hTop : ℝ)⟩
  | ⟨4, _⟩ => ⟨(m.R : ℝ), (m.hTop : ℝ)⟩
  | ⟨5, _⟩ => ⟨(m.R : ℝ), (m.hNeck : ℝ)⟩
  | ⟨6, _⟩ => ⟨(m.δ : ℝ), (m.hNeck : ℝ)⟩
  | ⟨7, _⟩ => ⟨(m.δ : ℝ), 0⟩

/-- Linear interpolation along segment `i` (`0 ≤ i < 7`) parameterized on `[i/7, (i+1)/7]`. -/
def seg (m : MushroomSpec) (i : Fin 7) (t : ℝ) : ℂ :=
  m.vtx ⟨i.1, by omega⟩ + (((7 * t - (i.1 : ℝ) : ℝ) : ℂ)) *
    (m.vtx ⟨i.1 + 1, by omega⟩ - m.vtx ⟨i.1, by omega⟩)

/-- Piecewise-linear 7-segment boundary parameterization on `[0, 1]`. -/
def edgeFun (m : MushroomSpec) (t : ℝ) : ℂ :=
  if t ≤ 1 / 7 then m.seg ⟨0, by omega⟩ t
  else if t ≤ 2 / 7 then m.seg ⟨1, by omega⟩ t
  else if t ≤ 3 / 7 then m.seg ⟨2, by omega⟩ t
  else if t ≤ 4 / 7 then m.seg ⟨3, by omega⟩ t
  else if t ≤ 5 / 7 then m.seg ⟨4, by omega⟩ t
  else if t ≤ 6 / 7 then m.seg ⟨5, by omega⟩ t
  else m.seg ⟨6, by omega⟩ t

theorem edgeFun_zero (m : MushroomSpec) : m.edgeFun 0 = (-(m.δ : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [edgeFun, seg, vtx]

theorem edgeFun_one (m : MushroomSpec) : m.edgeFun 1 = ((m.δ : ℝ) : ℂ) := by
  apply Complex.ext <;> norm_num [edgeFun, seg, vtx]

theorem seg_eq_on_Icc (m : MushroomSpec) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc ((i.1 : ℝ) / 7) (((i.1 : ℝ) + 1) / 7)) :
    m.edgeFun t = m.seg i t := by
  fin_cases i
  · unfold edgeFun; simp only [Fin.val_mk, Nat.cast_zero, zero_add] at ht; rw [if_pos ht.2]
  · unfold edgeFun
    by_cases h1 : t ≤ 1 / 7
    · have ht1 : t = 1 / 7 := le_antisymm h1 (by simpa using ht.1)
      subst ht1; rw [if_pos le_rfl]; apply Complex.ext <;> norm_num [seg, vtx]
    · rw [if_neg h1, if_pos (by linarith [ht.2])]
  · unfold edgeFun
    have h1 : ¬ t ≤ 1 / 7 := by linarith [ht.1]
    rw [if_neg h1]
    by_cases h2 : t ≤ 2 / 7
    · have ht2 : t = 2 / 7 := le_antisymm h2 (by linarith [ht.1])
      subst ht2; rw [if_pos le_rfl]; apply Complex.ext <;> norm_num [seg, vtx]
    · rw [if_neg h2, if_pos (by linarith [ht.2])]
  · unfold edgeFun
    have h1 : ¬ t ≤ 1 / 7 := by linarith [ht.1]
    have h2 : ¬ t ≤ 2 / 7 := by linarith [ht.1]
    rw [if_neg h1, if_neg h2]
    by_cases h3 : t ≤ 3 / 7
    · have ht3 : t = 3 / 7 := le_antisymm h3 (by linarith [ht.1])
      subst ht3; rw [if_pos le_rfl]; apply Complex.ext <;> norm_num [seg, vtx]
    · rw [if_neg h3, if_pos (by linarith [ht.2])]
  · unfold edgeFun
    have h1 : ¬ t ≤ 1 / 7 := by linarith [ht.1]
    have h2 : ¬ t ≤ 2 / 7 := by linarith [ht.1]
    have h3 : ¬ t ≤ 3 / 7 := by linarith [ht.1]
    rw [if_neg h1, if_neg h2, if_neg h3]
    by_cases h4 : t ≤ 4 / 7
    · have ht4 : t = 4 / 7 := le_antisymm h4 (by linarith [ht.1])
      subst ht4; rw [if_pos le_rfl]; apply Complex.ext <;> norm_num [seg, vtx]
    · rw [if_neg h4, if_pos (by linarith [ht.2])]
  · unfold edgeFun
    have h1 : ¬ t ≤ 1 / 7 := by linarith [ht.1]
    have h2 : ¬ t ≤ 2 / 7 := by linarith [ht.1]
    have h3 : ¬ t ≤ 3 / 7 := by linarith [ht.1]
    have h4 : ¬ t ≤ 4 / 7 := by linarith [ht.1]
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    by_cases h5 : t ≤ 5 / 7
    · have ht5 : t = 5 / 7 := le_antisymm h5 (by linarith [ht.1])
      subst ht5; rw [if_pos le_rfl]; apply Complex.ext <;> norm_num [seg, vtx]
    · rw [if_neg h5, if_pos (by linarith [ht.2])]
  · unfold edgeFun
    have h1 : ¬ t ≤ 1 / 7 := by linarith [ht.1]
    have h2 : ¬ t ≤ 2 / 7 := by linarith [ht.1]
    have h3 : ¬ t ≤ 3 / 7 := by linarith [ht.1]
    have h4 : ¬ t ≤ 4 / 7 := by linarith [ht.1]
    have h5 : ¬ t ≤ 5 / 7 := by linarith [ht.1]
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    by_cases h6 : t ≤ 6 / 7
    · have ht6 : t = 6 / 7 := le_antisymm h6 (by linarith [ht.1])
      subst ht6; rw [if_pos le_rfl]; apply Complex.ext <;> norm_num [seg, vtx]
    · rw [if_neg h6]

theorem contDiffOn_edgeFun_piece (m : MushroomSpec) (i : Fin 7) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m.edgeFun (Icc ((i.1 : ℝ) / 7) (((i.1 : ℝ) + 1) / 7)) := by
  have hseg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (m.seg i) := by
    unfold seg
    exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)
  exact hseg.contDiffOn.congr fun t ht => m.seg_eq_on_Icc i ht

theorem continuousOn_edgeFun (m : MushroomSpec) : ContinuousOn m.edgeFun unitInterval := by
  have hunion : unitInterval = ⋃ i : Fin 7, Icc ((i.1 : ℝ) / 7) (((i.1 : ℝ) + 1) / 7) := by
    ext t
    simp only [unitInterval, mem_Icc, mem_iUnion]
    constructor
    · intro ⟨h0, h1⟩
      by_cases c1 : t ≤ 1 / 7
      · exact ⟨⟨0, by omega⟩, by norm_num; linarith, by norm_num; linarith⟩
      · by_cases c2 : t ≤ 2 / 7
        · exact ⟨⟨1, by omega⟩, by norm_num; linarith, by norm_num; linarith⟩
        · by_cases c3 : t ≤ 3 / 7
          · exact ⟨⟨2, by omega⟩, by norm_num; linarith, by norm_num; linarith⟩
          · by_cases c4 : t ≤ 4 / 7
            · exact ⟨⟨3, by omega⟩, by norm_num; linarith, by norm_num; linarith⟩
            · by_cases c5 : t ≤ 5 / 7
              · exact ⟨⟨4, by omega⟩, by norm_num; linarith, by norm_num; linarith⟩
              · by_cases c6 : t ≤ 6 / 7
                · exact ⟨⟨5, by omega⟩, by norm_num; linarith, by norm_num; linarith⟩
                · exact ⟨⟨6, by omega⟩, by norm_num; linarith, by norm_num; linarith⟩
    · rintro ⟨i, h1, h2⟩
      fin_cases i <;> constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  rw [hunion]
  refine continuousOn_iff_isClosed.2 fun F hF => ?_
  refine ⟨⋃ i : Fin 7, Icc ((i.1 : ℝ) / 7) (((i.1 : ℝ) + 1) / 7) ∩ m.edgeFun ⁻¹' F,
    isClosed_iUnion_of_finite fun i => by
      obtain ⟨C, hC, hCeq⟩ := continuousOn_iff_isClosed.1 (m.contDiffOn_edgeFun_piece i).continuousOn F hF
      rw [inter_comm, hCeq]; exact hC.inter isClosed_Icc, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨h, i, hi⟩
    exact ⟨⟨i, hi, h⟩, i, hi⟩
  · rintro ⟨⟨i, hi, h⟩, -⟩
    exact ⟨h, i, hi⟩

/-- Characterization of `m.edgeFun '' unitInterval`: explicit union of the 7 closed segments. -/
def edgeSet (m : MushroomSpec) : Set ℂ :=
  {z : ℂ |
    (z.re = -(m.δ : ℝ) ∧ z.im ∈ Icc 0 (m.hNeck : ℝ)) ∨
    (z.im = (m.hNeck : ℝ) ∧ z.re ∈ Icc (m.L : ℝ) (-(m.δ : ℝ))) ∨
    (z.re = (m.L : ℝ) ∧ z.im ∈ Icc (m.hNeck : ℝ) (m.hTop : ℝ)) ∨
    (z.im = (m.hTop : ℝ) ∧ z.re ∈ Icc (m.L : ℝ) (m.R : ℝ)) ∨
    (z.re = (m.R : ℝ) ∧ z.im ∈ Icc (m.hNeck : ℝ) (m.hTop : ℝ)) ∨
    (z.im = (m.hNeck : ℝ) ∧ z.re ∈ Icc (m.δ : ℝ) (m.R : ℝ)) ∨
    (z.re = (m.δ : ℝ) ∧ z.im ∈ Icc 0 (m.hNeck : ℝ))}

theorem edgeFun_image_eq_edgeSet {m : MushroomSpec} (hv : m.valid) :
    m.edgeFun '' unitInterval = m.edgeSet := by
  ext z
  simp only [mem_image, unitInterval, mem_Icc, edgeSet, mem_setOf_eq]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    by_cases c1 : t ≤ 1 / 7
    · left
      rw [m.seg_eq_on_Icc ⟨0, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
      simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
      exact ⟨by ring, by nlinarith [hv.2.1], by nlinarith [hv.2.1]⟩
    · by_cases c2 : t ≤ 2 / 7
      · right; left
        rw [m.seg_eq_on_Icc ⟨1, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
        simp only [seg, vtx, Fin.val_mk, Nat.cast_one, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
        exact ⟨by ring, by nlinarith [hv.2.2.2.1], by nlinarith [hv.2.2.2.1]⟩
      · by_cases c3 : t ≤ 3 / 7
        · right; right; left
          rw [m.seg_eq_on_Icc ⟨2, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
          simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
          exact ⟨by ring, by nlinarith [hv.2.2.1], by nlinarith [hv.2.2.1]⟩
        · by_cases c4 : t ≤ 4 / 7
          · right; right; right; left
            rw [m.seg_eq_on_Icc ⟨3, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
            simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
            exact ⟨by ring, by nlinarith [hv.1, hv.2.2.2.1, hv.2.2.2.2], by nlinarith [hv.1, hv.2.2.2.1, hv.2.2.2.2]⟩
          · by_cases c5 : t ≤ 5 / 7
            · right; right; right; right; left
              rw [m.seg_eq_on_Icc ⟨4, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
              simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
              exact ⟨by ring, by nlinarith [hv.2.2.1], by nlinarith [hv.2.2.1]⟩
            · by_cases c6 : t ≤ 6 / 7
              · right; right; right; right; right; left
                rw [m.seg_eq_on_Icc ⟨5, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
                simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
                exact ⟨by ring, by nlinarith [hv.2.2.2.2], by nlinarith [hv.2.2.2.2]⟩
              · right; right; right; right; right; right
                rw [m.seg_eq_on_Icc ⟨6, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
                simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
                exact ⟨by ring, by nlinarith [hv.2.1], by nlinarith [hv.2.1]⟩
  · rintro (⟨hre, hi1, hi2⟩ | ⟨him, hr1, hr2⟩ | ⟨hre, hi1, hi2⟩ | ⟨him, hr1, hr2⟩ |
        ⟨hre, hi1, hi2⟩ | ⟨him, hr1, hr2⟩ | ⟨hre, hi1, hi2⟩)
    · let t := z.im / (7 * (m.hNeck : ℝ))
      have ht_in : t ∈ Icc (0 : ℝ) (1 / 7) := ⟨div_nonneg hi1 (by linarith [hv.2.1]),
        (div_le_iff₀ (by linarith [hv.2.1])).2 (by linarith)⟩
      refine ⟨t, ⟨ht_in.1, ht_in.2.trans (by norm_num)⟩, ?_⟩
      rw [m.seg_eq_on_Icc ⟨0, by omega⟩ (by simpa using ht_in)]
      apply Complex.ext <;> simp only [seg, vtx, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
        ofReal_re, ofReal_im, t]
      · linarith
      · have hne : (m.hNeck : ℝ) ≠ 0 := hv.2.1.ne'; field_simp [hne]; ring
    · let t := (1 + (-(m.δ : ℝ) - z.re) / (-(m.δ : ℝ) - (m.L : ℝ))) / 7
      have hd : 0 < -(m.δ : ℝ) - (m.L : ℝ) := by linarith [hv.2.2.2.1]
      have ht_in : t ∈ Icc (1 / 7 : ℝ) (2 / 7) :=
        ⟨by dsimp [t]; have := div_nonneg (sub_nonneg.2 hr2) hd.le; linarith,
         by dsimp [t]; have := (div_le_one hd).2 (by linarith : -(m.δ : ℝ) - z.re ≤ -(m.δ : ℝ) - (m.L : ℝ)); linarith⟩
      refine ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 1 / 7).trans ht_in.1, ht_in.2.trans (by norm_num)⟩, ?_⟩
      rw [m.seg_eq_on_Icc ⟨1, by omega⟩ (by norm_num; exact ht_in)]
      apply Complex.ext <;> simp only [seg, vtx, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
        ofReal_re, ofReal_im, t]
      · have hne : -(m.δ : ℝ) - (m.L : ℝ) ≠ 0 := hd.ne'; field_simp [hne]; ring
      · linarith
    · let t := (2 + (z.im - (m.hNeck : ℝ)) / ((m.hTop : ℝ) - (m.hNeck : ℝ))) / 7
      have hd : 0 < (m.hTop : ℝ) - (m.hNeck : ℝ) := by linarith [hv.2.2.1]
      have ht_in : t ∈ Icc (2 / 7 : ℝ) (3 / 7) :=
        ⟨by dsimp [t]; have := div_nonneg (sub_nonneg.2 hi1) hd.le; linarith,
         by dsimp [t]; have := (div_le_one hd).2 (by linarith : z.im - (m.hNeck : ℝ) ≤ (m.hTop : ℝ) - (m.hNeck : ℝ)); linarith⟩
      refine ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 2 / 7).trans ht_in.1, ht_in.2.trans (by norm_num)⟩, ?_⟩
      rw [m.seg_eq_on_Icc ⟨2, by omega⟩ (by norm_num; exact ht_in)]
      apply Complex.ext <;> simp only [seg, vtx, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
        ofReal_re, ofReal_im, t]
      · linarith
      · have hne : (m.hTop : ℝ) - (m.hNeck : ℝ) ≠ 0 := hd.ne'; field_simp [hne]; ring
    · let t := (3 + (z.re - (m.L : ℝ)) / ((m.R : ℝ) - (m.L : ℝ))) / 7
      have hd : 0 < (m.R : ℝ) - (m.L : ℝ) := by linarith [hv.1, hv.2.2.2.1, hv.2.2.2.2]
      have ht_in : t ∈ Icc (3 / 7 : ℝ) (4 / 7) :=
        ⟨by dsimp [t]; have := div_nonneg (sub_nonneg.2 hr1) hd.le; linarith,
         by dsimp [t]; have := (div_le_one hd).2 (by linarith : z.re - (m.L : ℝ) ≤ (m.R : ℝ) - (m.L : ℝ)); linarith⟩
      refine ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 3 / 7).trans ht_in.1, ht_in.2.trans (by norm_num)⟩, ?_⟩
      rw [m.seg_eq_on_Icc ⟨3, by omega⟩ (by norm_num; exact ht_in)]
      apply Complex.ext <;> simp only [seg, vtx, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
        ofReal_re, ofReal_im, t]
      · have hne : (m.R : ℝ) - (m.L : ℝ) ≠ 0 := hd.ne'; field_simp [hne]; ring
      · linarith
    · let t := (4 + ((m.hTop : ℝ) - z.im) / ((m.hTop : ℝ) - (m.hNeck : ℝ))) / 7
      have hd : 0 < (m.hTop : ℝ) - (m.hNeck : ℝ) := by linarith [hv.2.2.1]
      have ht_in : t ∈ Icc (4 / 7 : ℝ) (5 / 7) :=
        ⟨by dsimp [t]; have := div_nonneg (sub_nonneg.2 hi2) hd.le; linarith,
         by dsimp [t]; have := (div_le_one hd).2 (by linarith : (m.hTop : ℝ) - z.im ≤ (m.hTop : ℝ) - (m.hNeck : ℝ)); linarith⟩
      refine ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 4 / 7).trans ht_in.1, ht_in.2.trans (by norm_num)⟩, ?_⟩
      rw [m.seg_eq_on_Icc ⟨4, by omega⟩ (by norm_num; exact ht_in)]
      apply Complex.ext <;> simp only [seg, vtx, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
        ofReal_re, ofReal_im, t]
      · linarith
      · have hne : (m.hTop : ℝ) - (m.hNeck : ℝ) ≠ 0 := hd.ne'; field_simp [hne]; ring
    · let t := (5 + ((m.R : ℝ) - z.re) / ((m.R : ℝ) - (m.δ : ℝ))) / 7
      have hd : 0 < (m.R : ℝ) - (m.δ : ℝ) := by linarith [hv.2.2.2.2]
      have ht_in : t ∈ Icc (5 / 7 : ℝ) (6 / 7) :=
        ⟨by dsimp [t]; have := div_nonneg (sub_nonneg.2 hr2) hd.le; linarith,
         by dsimp [t]; have := (div_le_one hd).2 (by linarith : (m.R : ℝ) - z.re ≤ (m.R : ℝ) - (m.δ : ℝ)); linarith⟩
      refine ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 5 / 7).trans ht_in.1, ht_in.2.trans (by norm_num)⟩, ?_⟩
      rw [m.seg_eq_on_Icc ⟨5, by omega⟩ (by norm_num; exact ht_in)]
      apply Complex.ext <;> simp only [seg, vtx, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
        ofReal_re, ofReal_im, t]
      · have hne : (m.R : ℝ) - (m.δ : ℝ) ≠ 0 := hd.ne'; field_simp [hne]; ring
      · linarith
    · let t := (6 + ((m.hNeck : ℝ) - z.im) / (m.hNeck : ℝ)) / 7
      have hd : 0 < (m.hNeck : ℝ) := hv.2.1
      have ht_in : t ∈ Icc (6 / 7 : ℝ) 1 :=
        ⟨by dsimp [t]; have := div_nonneg (sub_nonneg.2 hi2) hd.le; linarith,
         by dsimp [t]; have := (div_le_one hd).2 (by linarith : (m.hNeck : ℝ) - z.im ≤ (m.hNeck : ℝ)); linarith⟩
      refine ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 6 / 7).trans ht_in.1, ht_in.2⟩, ?_⟩
      rw [m.seg_eq_on_Icc ⟨6, by omega⟩ (by norm_num; exact ht_in)]
      apply Complex.ext <;> simp only [seg, vtx, add_re, add_im, mul_re, mul_im, sub_re, sub_im,
        ofReal_re, ofReal_im, t]
      · linarith
      · have hne : (m.hNeck : ℝ) ≠ 0 := hd.ne'; field_simp [hne]; ring

theorem injOn_edgeFun {m : MushroomSpec} (hv : m.valid) : InjOn m.edgeFun unitInterval := by
  obtain ⟨hδ, hN, hNT, hL, hR⟩ := hv
  have d1 : 0 < -(m.δ : ℝ) - (m.L : ℝ) := by linarith
  have d2 : 0 < (m.hTop : ℝ) - (m.hNeck : ℝ) := by linarith
  have d3 : 0 < (m.R : ℝ) - (m.L : ℝ) := by linarith
  have d5 : 0 < (m.R : ℝ) - (m.δ : ℝ) := by linarith
  -- The half-open pieces of the edge are pairwise disjoint.
  have hcls : ∀ t ∈ unitInterval,
      ((m.edgeFun t).re = -(m.δ : ℝ) ∧ 0 ≤ (m.edgeFun t).im ∧ (m.edgeFun t).im ≤ (m.hNeck : ℝ) ∧
        (m.edgeFun t).im = 7 * t * (m.hNeck : ℝ)) ∨
      ((m.edgeFun t).im = (m.hNeck : ℝ) ∧ (m.L : ℝ) ≤ (m.edgeFun t).re ∧
        (m.edgeFun t).re < -(m.δ : ℝ) ∧
        (m.edgeFun t).re = -(m.δ : ℝ) - (7 * t - 1) * (-(m.δ : ℝ) - (m.L : ℝ))) ∨
      ((m.edgeFun t).re = (m.L : ℝ) ∧ (m.hNeck : ℝ) < (m.edgeFun t).im ∧
        (m.edgeFun t).im ≤ (m.hTop : ℝ) ∧
        (m.edgeFun t).im = (m.hNeck : ℝ) + (7 * t - 2) * ((m.hTop : ℝ) - (m.hNeck : ℝ))) ∨
      ((m.edgeFun t).im = (m.hTop : ℝ) ∧ (m.L : ℝ) < (m.edgeFun t).re ∧
        (m.edgeFun t).re ≤ (m.R : ℝ) ∧
        (m.edgeFun t).re = (m.L : ℝ) + (7 * t - 3) * ((m.R : ℝ) - (m.L : ℝ))) ∨
      ((m.edgeFun t).re = (m.R : ℝ) ∧ (m.hNeck : ℝ) ≤ (m.edgeFun t).im ∧
        (m.edgeFun t).im < (m.hTop : ℝ) ∧
        (m.edgeFun t).im = (m.hTop : ℝ) - (7 * t - 4) * ((m.hTop : ℝ) - (m.hNeck : ℝ))) ∨
      ((m.edgeFun t).im = (m.hNeck : ℝ) ∧ (m.δ : ℝ) ≤ (m.edgeFun t).re ∧
        (m.edgeFun t).re < (m.R : ℝ) ∧
        (m.edgeFun t).re = (m.R : ℝ) - (7 * t - 5) * ((m.R : ℝ) - (m.δ : ℝ))) ∨
      ((m.edgeFun t).re = (m.δ : ℝ) ∧ 0 ≤ (m.edgeFun t).im ∧ (m.edgeFun t).im < (m.hNeck : ℝ) ∧
        (m.edgeFun t).im = (m.hNeck : ℝ) - (7 * t - 6) * (m.hNeck : ℝ)) := by
    rintro t ⟨h0, h1⟩
    by_cases c1 : t ≤ 1 / 7
    · left
      rw [m.seg_eq_on_Icc ⟨0, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
      have p := mul_nonneg (by linarith [h0] : (0 : ℝ) ≤ 7 * t - 0) hN.le
      have q := mul_nonneg (by linarith [c1] : (0 : ℝ) ≤ 1 - (7 * t - 0)) hN.le
      simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_re, add_im,
        mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
      exact ⟨by first | trivial | ring, by nlinarith, by nlinarith, by first | trivial | ring⟩
    · by_cases c2 : t ≤ 2 / 7
      · right; left
        rw [m.seg_eq_on_Icc ⟨1, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
        have p := mul_pos (by linarith [(not_le.1 c1)] : (0 : ℝ) < 7 * t - 1) d1
        have q := mul_nonneg (by linarith [c2] : (0 : ℝ) ≤ 1 - (7 * t - 1)) d1.le
        simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_re, add_im,
          mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
        exact ⟨by first | trivial | ring, by nlinarith, by nlinarith, by first | trivial | ring⟩
      · by_cases c3 : t ≤ 3 / 7
        · right; right; left
          rw [m.seg_eq_on_Icc ⟨2, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
          have p := mul_pos (by linarith [(not_le.1 c2)] : (0 : ℝ) < 7 * t - 2) d2
          have q := mul_nonneg (by linarith [c3] : (0 : ℝ) ≤ 1 - (7 * t - 2)) d2.le
          simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_re, add_im,
            mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
          exact ⟨by first | trivial | ring, by nlinarith, by nlinarith, by first | trivial | ring⟩
        · by_cases c4 : t ≤ 4 / 7
          · right; right; right; left
            rw [m.seg_eq_on_Icc ⟨3, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
            have p := mul_pos (by linarith [(not_le.1 c3)] : (0 : ℝ) < 7 * t - 3) d3
            have q := mul_nonneg (by linarith [c4] : (0 : ℝ) ≤ 1 - (7 * t - 3)) d3.le
            simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_re, add_im,
              mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
            exact ⟨by first | trivial | ring, by nlinarith, by nlinarith, by first | trivial | ring⟩
          · by_cases c5 : t ≤ 5 / 7
            · right; right; right; right; left
              rw [m.seg_eq_on_Icc ⟨4, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
              have p := mul_pos (by linarith [(not_le.1 c4)] : (0 : ℝ) < 7 * t - 4) d2
              have q := mul_nonneg (by linarith [c5] : (0 : ℝ) ≤ 1 - (7 * t - 4)) d2.le
              simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_re, add_im,
                mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
              exact ⟨by first | trivial | ring, by nlinarith, by nlinarith, by first | trivial | ring⟩
            · by_cases c6 : t ≤ 6 / 7
              · right; right; right; right; right; left
                rw [m.seg_eq_on_Icc ⟨5, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
                have p := mul_pos (by linarith [(not_le.1 c5)] : (0 : ℝ) < 7 * t - 5) d5
                have q := mul_nonneg (by linarith [c6] : (0 : ℝ) ≤ 1 - (7 * t - 5)) d5.le
                simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_re, add_im,
                  mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
                exact ⟨by first | trivial | ring, by nlinarith, by nlinarith, by first | trivial | ring⟩
              · right; right; right; right; right; right
                rw [m.seg_eq_on_Icc ⟨6, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
                have p := mul_pos (by linarith [(not_le.1 c6)] : (0 : ℝ) < 7 * t - 6) hN
                have q := mul_nonneg (by linarith [h1] : (0 : ℝ) ≤ 1 - (7 * t - 6)) hN.le
                simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_re, add_im,
                  mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_zero]
                exact ⟨by first | trivial | ring, by nlinarith, by nlinarith, by first | trivial | ring⟩
  intro a ha b hb heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rcases hcls a ha with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases hcls b hb with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
      ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · have h : (a - b) * (m.hNeck : ℝ) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hN.ne')
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have h : (a - b) * (-(m.δ : ℝ) - (m.L : ℝ)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right d1.ne')
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have h : (a - b) * ((m.hTop : ℝ) - (m.hNeck : ℝ)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right d2.ne')
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have h : (a - b) * ((m.R : ℝ) - (m.L : ℝ)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right d3.ne')
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have h : (a - b) * ((m.hTop : ℝ) - (m.hNeck : ℝ)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right d2.ne')
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have h : (a - b) * ((m.R : ℝ) - (m.δ : ℝ)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right d5.ne')
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have h : (a - b) * (m.hNeck : ℝ) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hN.ne')

theorem edgeFun_im_pos {m : MushroomSpec} (hv : m.valid) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (m.edgeFun t).im := by
  obtain ⟨hδ, hN, hNT, hL, hR⟩ := hv
  by_cases c1 : t ≤ 1 / 7
  · rw [m.seg_eq_on_Icc ⟨0, by omega⟩ ⟨by norm_num; linarith [ht.1], by norm_num; linarith⟩]
    simp only [seg, vtx, Fin.val_mk, Nat.cast_zero, add_im, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; nlinarith [ht.1]
  · by_cases c2 : t ≤ 2 / 7
    · rw [m.seg_eq_on_Icc ⟨1, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
      simp only [seg, vtx, Fin.val_mk, Nat.cast_one, add_im, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; linarith
    · by_cases c3 : t ≤ 3 / 7
      · rw [m.seg_eq_on_Icc ⟨2, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
        simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_im, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; nlinarith
      · by_cases c4 : t ≤ 4 / 7
        · rw [m.seg_eq_on_Icc ⟨3, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
          simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_im, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; linarith
        · by_cases c5 : t ≤ 5 / 7
          · rw [m.seg_eq_on_Icc ⟨4, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
            simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_im, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; nlinarith
          · by_cases c6 : t ≤ 6 / 7
            · rw [m.seg_eq_on_Icc ⟨5, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩]
              simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_im, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; linarith
            · rw [m.seg_eq_on_Icc ⟨6, by omega⟩ ⟨by norm_num; linarith, by norm_num; linarith [ht.2]⟩]
              simp only [seg, vtx, Fin.val_mk, Nat.cast_ofNat, add_im, mul_im, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; nlinarith [ht.2]

def edgeCurve (m : MushroomSpec) : Curve := Curve.ofFun (pt ∘ m.edgeFun)

def toCap (m : MushroomSpec) : Cap := ⟨-(m.δ : ℝ), (m.δ : ℝ), m.edgeCurve, m.insideWin⟩

theorem toCap_valid {m : MushroomSpec} (hv : m.valid) : m.toCap.valid := by
  -- Extend `m.edgeFun` continuously to all of `ℝ` by clamping to `unitInterval`, so `N37_3Mu.gArc_*` applies directly!
  let F : ℝ → ℂ := fun t => m.edgeFun (projIcc 0 1 zero_le_one t)
  have hF_eq : ∀ t ∈ unitInterval, F t = m.edgeFun t := fun t ht => by
    simp only [F, projIcc_of_mem zero_le_one ht]
  have hF_cont : Continuous F :=
    (continuousOn_iff_continuous_restrict.1 m.continuousOn_edgeFun).comp continuous_projIcc
  have hF_inj : InjOn F unitInterval := fun a ha b hb heq =>
    injOn_edgeFun hv ha hb (by rwa [hF_eq a ha, hF_eq b hb] at heq)
  have hcurve_eq : m.edgeCurve = Curve.ofFun (pt ∘ F) :=
    N1_2.ofFun_congr fun t ht => congrArg pt (hF_eq t ht).symm
  have htrace : m.edgeCurve.trace = pt '' m.edgeSet := by
    rw [hcurve_eq, N37_3Mu.gArc_trace hF_cont, ← edgeFun_image_eq_edgeSet hv]
    ext p
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨m.edgeFun t.1, ⟨t.1, t.2, rfl⟩, congrArg pt (hF_eq t.1 t.2).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, congrArg pt (hF_eq t ht)⟩
  have hstart : m.edgeCurve.start = realPt (-(m.δ : ℝ)) := by
    rw [hcurve_eq, N37_3Mu.gArc_start hF_cont, hF_eq 0 unitInterval.zero_mem, m.edgeFun_zero]; simp [realPt]
  have hfin : m.edgeCurve.finish = realPt (m.δ : ℝ) := by
    rw [hcurve_eq, N37_3Mu.gArc_finish hF_cont, hF_eq 1 unitInterval.one_mem, m.edgeFun_one]; simp [realPt]
  have hsimp : m.edgeCurve.Simple := by
    rw [hcurve_eq]; exact N37_3Mu.gArc_simple hF_cont hF_inj
  have hreal_fr : ∀ x : ℝ, realPt x ∈ frontier half := fun x => by
    rw [frontier, show interior half = half from (N6_3Nest.isOpen_pt_image N1_1.isOpen_H).interior_eq]
    exact N4_5B.realPt_mem_frontier x
  have hcross : Crosscut half m.edgeCurve := by
    refine ⟨hsimp, ?_, ?_, ?_⟩
    · intro p hp
      rw [hcurve_eq] at hp
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := N37_3Mu.gArc_openTrace hF_cont hF_inj hp
      rw [hF_eq t ⟨ht.1.le, ht.2.le⟩]
      exact ⟨m.edgeFun t, edgeFun_im_pos hv ht, rfl⟩
    · rw [hstart]; exact hreal_fr _
    · rw [hfin]; exact hreal_fr _
  have hps : PieceSmoothCrosscut m.edgeCurve := by
    refine ⟨hcross, m.edgeFun, m.continuousOn_edgeFun, injOn_edgeFun hv, rfl, ?_, ?_, ?_⟩
    · refine ⟨7, fun i => (i : ℝ) / 7, fun a b hab => by
          exact div_lt_div_of_pos_right (Nat.cast_lt.2 hab) (by norm_num),
        by norm_num, by norm_num, fun i hi => ?_⟩
      simpa [Nat.cast_add, Nat.cast_one] using m.contDiffOn_edgeFun_piece ⟨i, hi⟩
    · -- `derivWithin m.edgeFun unitInterval 0 = 7 * hNeck * I`, so `.im = 7 * hNeck ≠ 0`!
      have hd0 : HasDerivWithinAt (m.seg ⟨0, by omega⟩) (((7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I)
          unitInterval 0 := by
        have h1 : HasDerivAt (m.seg ⟨0, by omega⟩) (((7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I) 0 := by
          have heq : m.seg ⟨0, by omega⟩ = fun t : ℝ => (⟨-(m.δ : ℝ), 0⟩ : ℂ) + ((t : ℂ) * (((7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I)) := by
            funext t; apply Complex.ext <;> simp [seg, vtx] <;> ring
          rw [heq]
          have h2 : HasDerivAt (fun t : ℝ => (⟨-(m.δ : ℝ), 0⟩ : ℂ) +
              ((t : ℂ) * (((7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I)))
              (((1 : ℝ) : ℂ) * (((7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I)) 0 :=
            ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const _).const_add _
          rwa [Complex.ofReal_one, one_mul] at h2
        exact h1.hasDerivWithinAt
      have hev : m.edgeFun =ᶠ[𝓝[unitInterval] 0] m.seg ⟨0, by omega⟩ := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 7)),
          self_mem_nhdsWithin] with t ht1 ht2
        exact m.seg_eq_on_Icc ⟨0, by omega⟩ ⟨by norm_num; exact ht2.1, by norm_num; exact ht1.le⟩
      have hd0' := hd0.congr_of_eventuallyEq hev (m.seg_eq_on_Icc ⟨0, by omega⟩ (by norm_num))
      rw [hd0'.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 unitInterval.zero_mem)]
      simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      linarith [hv.2.1]
    · -- `derivWithin m.edgeFun unitInterval 1 = -7 * hNeck * I`, so `.im = -7 * hNeck ≠ 0`!
      have hd1 : HasDerivWithinAt (m.seg ⟨6, by omega⟩) (((-7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I)
          unitInterval 1 := by
        have h1 : HasDerivAt (m.seg ⟨6, by omega⟩) (((-7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I) 1 := by
          have heq : m.seg ⟨6, by omega⟩ = fun t : ℝ => (⟨(m.δ : ℝ), 7 * (m.hNeck : ℝ)⟩ : ℂ) +
              ((t : ℂ) * (((-7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I)) := by
            funext t; apply Complex.ext <;> simp [seg, vtx] <;> ring
          rw [heq]
          have h2 : HasDerivAt (fun t : ℝ => (⟨(m.δ : ℝ), 7 * (m.hNeck : ℝ)⟩ : ℂ) +
              ((t : ℂ) * (((-7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I)))
              (((1 : ℝ) : ℂ) * (((-7 * (m.hNeck : ℝ) : ℝ) : ℂ) * Complex.I)) 1 :=
            ((hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const _).const_add _
          rwa [Complex.ofReal_one, one_mul] at h2
        exact h1.hasDerivWithinAt
      have hev : m.edgeFun =ᶠ[𝓝[unitInterval] 1] m.seg ⟨6, by omega⟩ := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (6 / 7 : ℝ) < 1)),
          self_mem_nhdsWithin] with t ht1 ht2
        exact m.seg_eq_on_Icc ⟨6, by omega⟩ ⟨by norm_num; exact ht1.le, by norm_num; exact ht2.2⟩
      have hd1' := hd1.congr_of_eventuallyEq hev (m.seg_eq_on_Icc ⟨6, by omega⟩ (by norm_num))
      rw [hd1'.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 unitInterval.one_mem)]
      simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      linarith [hv.2.1]
  -- Complement `(H \ m.edgeSet) \ m.insideSet` is open in `ℂ`, hence `onSphere m.insideWin` is a connected component!
  let extSet : Set ℂ := {z : ℂ |
    (m.hTop : ℝ) < z.im ∨ z.re < (m.L : ℝ) ∨ (m.R : ℝ) < z.re ∨
    (z.im < (m.hNeck : ℝ) ∧ (z.re < -(m.δ : ℝ) ∨ (m.δ : ℝ) < z.re))}
  have hext_open : IsOpen extSet :=
    ((isOpen_lt continuous_const Complex.continuous_im).union
      ((isOpen_lt Complex.continuous_re continuous_const).union
        ((isOpen_lt continuous_const Complex.continuous_re).union
          ((isOpen_lt Complex.continuous_im continuous_const).inter
            ((isOpen_lt Complex.continuous_re continuous_const).union
              (isOpen_lt continuous_const Complex.continuous_re))))))
  have hpart : ∀ z ∈ H, z ∉ m.edgeSet → (z ∈ m.insideSet ↔ z ∉ extSet) := by
    intro z hzH hzE
    obtain ⟨hδ, hN, hNT, hL, hR⟩ := hv
    have hzH' : 0 < z.im := hzH
    have E1 : z.re = -(m.δ : ℝ) → z.im ∈ Icc 0 (m.hNeck : ℝ) → False :=
      fun a b => hzE (Or.inl ⟨a, b⟩)
    have E2 : z.im = (m.hNeck : ℝ) → z.re ∈ Icc (m.L : ℝ) (-(m.δ : ℝ)) → False :=
      fun a b => hzE (Or.inr (Or.inl ⟨a, b⟩))
    have E3 : z.re = (m.L : ℝ) → z.im ∈ Icc (m.hNeck : ℝ) (m.hTop : ℝ) → False :=
      fun a b => hzE (Or.inr (Or.inr (Or.inl ⟨a, b⟩)))
    have E4 : z.im = (m.hTop : ℝ) → z.re ∈ Icc (m.L : ℝ) (m.R : ℝ) → False :=
      fun a b => hzE (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b⟩))))
    have E5 : z.re = (m.R : ℝ) → z.im ∈ Icc (m.hNeck : ℝ) (m.hTop : ℝ) → False :=
      fun a b => hzE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b⟩)))))
    have E6 : z.im = (m.hNeck : ℝ) → z.re ∈ Icc (m.δ : ℝ) (m.R : ℝ) → False :=
      fun a b => hzE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b⟩))))))
    have E7 : z.re = (m.δ : ℝ) → z.im ∈ Icc 0 (m.hNeck : ℝ) → False :=
      fun a b => hzE (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b⟩))))))
    simp only [insideSet, stem, crown, extSet, mem_setOf_eq, mem_union]
    push_neg
    constructor
    · rintro (⟨h1, h2, _, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨by linarith, by linarith, by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
      · exact ⟨by linarith, by linarith, by linarith, fun hlt => by linarith⟩
    · rintro ⟨hT, hL', hR', hlow⟩
      have hT_lt : z.im < (m.hTop : ℝ) := lt_of_le_of_ne hT fun heq => E4 heq ⟨hL', hR'⟩
      by_cases hhi : (m.hNeck : ℝ) < z.im
      · right
        have hL_lt : (m.L : ℝ) < z.re := lt_of_le_of_ne hL' fun heq => E3 heq.symm ⟨hhi.le, hT_lt.le⟩
        have hR_lt : z.re < (m.R : ℝ) := lt_of_le_of_ne hR' fun heq => E5 heq ⟨hhi.le, hT_lt.le⟩
        exact ⟨hL_lt, hR_lt, hhi, hT_lt⟩
      · left
        have hleN : z.im ≤ (m.hNeck : ℝ) := not_lt.1 hhi
        by_cases heqN : z.im = (m.hNeck : ℝ)
        · have hre_gt : -(m.δ : ℝ) < z.re := by
            by_contra hle; exact E2 heqN ⟨hL', not_lt.1 hle⟩
          have hre_lt : z.re < (m.δ : ℝ) := by
            by_contra hge; exact E6 heqN ⟨not_lt.1 hge, hR'⟩
          exact ⟨hre_gt, hre_lt, hzH', hT_lt⟩
        · have hltN : z.im < (m.hNeck : ℝ) := lt_of_le_of_ne hleN heqN
          obtain ⟨h1, h2⟩ := hlow hltN
          have h1' : -(m.δ : ℝ) < z.re := lt_of_le_of_ne h1 fun heq => E1 heq.symm ⟨hzH'.le, hltN.le⟩
          have h2' : z.re < (m.δ : ℝ) := lt_of_le_of_ne h2 fun heq => E7 heq ⟨hzH'.le, hltN.le⟩
          exact ⟨h1', h2', hzH', hT_lt⟩
  have hcomp : IsComp (half \ m.edgeCurve.trace) (onSphere m.insideWin) := by
    let z₀ : ℂ := ⟨0, ((m.hNeck : ℝ) + (m.hTop : ℝ)) / 2⟩
    have hz₀_in : z₀ ∈ m.insideSet := Or.inl
      ⟨show -(m.δ : ℝ) < 0 by linarith [hv.1], show (0 : ℝ) < m.δ from hv.1,
        show 0 < ((m.hNeck : ℝ) + (m.hTop : ℝ)) / 2 by linarith [hv.2.1, hv.2.2.1],
        show ((m.hNeck : ℝ) + (m.hTop : ℝ)) / 2 < m.hTop by linarith [hv.2.2.1]⟩
    have hz₀_H : z₀ ∈ H := insideSet_subset_H hv hz₀_in
    have hsub_A : onSphere m.insideWin ⊆ half \ m.edgeCurve.trace := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨z, insideSet_subset_H hv hz, rfl⟩, ?_⟩
      rw [htrace]; rintro ⟨w, hwE, hweq⟩
      have hzw : w = z := OnePoint.coe_injective hweq
      subst hzw
      -- `m.insideSet` is disjoint from `m.edgeSet`!
      obtain ⟨hδ, hN, hNT, hL, hR⟩ := hv
      simp only [edgeSet, insideSet, stem, crown, mem_setOf_eq, mem_union, mem_Icc] at hz hwE
      rcases hz with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
        rcases hwE with ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ <;>
        linarith
    refine ⟨pt z₀, hsub_A ⟨z₀, hz₀_in, rfl⟩, ?_⟩
    apply subset_antisymm
    · exact (isPreconnected_insideSet hv |>.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        ⟨z₀, hz₀_in, rfl⟩ hsub_A
    · -- Connected component of `pt z₀` in `half \ m.edgeCurve.trace` cannot leave the clopen set `onSphere m.insideWin`!
      have hU_open : IsOpen (onSphere m.insideWin) :=
        OnePoint.isOpenMap_coe _ m.isOpen_insideSet
      have hV_open : IsOpen (pt '' extSet) := OnePoint.isOpenMap_coe _ hext_open
      have hdisj : Disjoint (onSphere m.insideWin) (pt '' extSet) := by
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
        have hzw : w = z := OnePoint.coe_injective heq
        rw [hzw] at hw
        have hzH : z ∈ H := insideSet_subset_H hv hz
        have hnotE : z ∉ m.edgeSet := fun hE => (hsub_A ⟨z, hz, rfl⟩).2 (htrace ▸ ⟨z, hE, rfl⟩)
        exact ((hpart z hzH hnotE).1 hz) hw
      have hcov : half \ m.edgeCurve.trace ⊆ onSphere m.insideWin ∪ pt '' extSet := by
        rintro _ ⟨⟨z, hzH, rfl⟩, hnotT⟩
        have hnotE : z ∉ m.edgeSet := fun hE => hnotT (htrace ▸ ⟨z, hE, rfl⟩)
        by_cases h : z ∈ m.insideSet
        · exact Or.inl ⟨z, h, rfl⟩
        · exact Or.inr ⟨z, not_not.1 ((hpart z hzH hnotE).not.1 h), rfl⟩
      intro p hp
      by_contra hnot
      have hp_ext : p ∈ pt '' extSet := (hcov (connectedComponentIn_subset _ _ hp)).resolve_left hnot
      obtain ⟨q, hq, hqU, hqV⟩ := isPreconnected_connectedComponentIn
        (onSphere m.insideWin) (pt '' extSet) hU_open hV_open
        (connectedComponentIn_subset _ _ |>.trans hcov)
        ⟨pt z₀, mem_connectedComponentIn (hsub_A ⟨z₀, hz₀_in, rfl⟩), ⟨z₀, hz₀_in, rfl⟩⟩
        ⟨p, hp, hp_ext⟩
      exact Set.disjoint_left.1 hdisj hqU hqV
  -- Frontier and `pole ∉ closure`.
  have hpole : pole ∉ closure (onSphere m.insideWin) := by
    obtain ⟨R, hR⟩ := (isBounded_insideSet hv).subset_closedBall (0 : ℂ)
    have hcl_sub : closure (onSphere m.insideWin) ⊆ pt '' Metric.closedBall (0 : ℂ) R :=
      closure_minimal (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hR hz, rfl⟩)
        ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed
    intro hp
    obtain ⟨z, -, hz⟩ := hcl_sub hp
    exact OnePoint.coe_ne_infty z hz
  have hfront : frontier (onSphere m.insideWin) = m.edgeCurve.trace ∪ realPt '' Icc (-(m.δ : ℝ)) (m.δ : ℝ) := by
    -- Compute `closure m.insideSet` in `ℂ` directly: `closure m.stem ∪ closure m.crown`!
    have hcl_in : closure m.insideSet =
        {z : ℂ | -(m.δ : ℝ) ≤ z.re ∧ z.re ≤ (m.δ : ℝ) ∧ 0 ≤ z.im ∧ z.im ≤ (m.hTop : ℝ)} ∪
        {z : ℂ | (m.L : ℝ) ≤ z.re ∧ z.re ≤ (m.R : ℝ) ∧ (m.hNeck : ℝ) ≤ z.im ∧ z.im ≤ (m.hTop : ℝ)} := by
      have hbox_cl : ∀ a b c d : ℝ, a < b → c < d →
          closure {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} =
            {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} := fun a b c d hab hcd => by
        have e1 : {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} = Ioo a b ×ℂ Ioo c d := by
          ext z; simp [Complex.mem_reProdIm, and_assoc]
        have e2 : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} = Icc a b ×ℂ Icc c d := by
          ext z; simp [Complex.mem_reProdIm, and_assoc]
        rw [e1, e2, Complex.closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hcd.ne]
      rw [insideSet, closure_union, stem, crown, hbox_cl _ _ _ _ (by linarith [hv.1]) (by linarith [hv.2.1, hv.2.2.1]),
        hbox_cl _ _ _ _ (by linarith [hv.1, hv.2.2.2.1, hv.2.2.2.2]) hv.2.2.1]
    have hfront_C : frontier m.insideSet = m.edgeSet ∪ Complex.ofReal '' Icc (-(m.δ : ℝ)) (m.δ : ℝ) := by
      rw [frontier, m.isOpen_insideSet.interior_eq, hcl_in]
      obtain ⟨hδ, hN, hNT, hL, hR⟩ := hv
      ext z
      simp only [mem_diff, mem_union, mem_setOf_eq, edgeSet, insideSet, stem, crown, mem_image, mem_Icc]
      constructor
      · rintro ⟨(⟨a, b, c, d⟩ | ⟨a, b, c, d⟩), hnot⟩
        · obtain ⟨hn1, hn2⟩ := not_or.1 hnot
          by_cases hc0 : z.im = 0
          · exact Or.inr ⟨z.re, ⟨a, b⟩, Complex.ext rfl (by simpa using hc0.symm)⟩
          · have hcpos : 0 < z.im := lt_of_le_of_ne c (Ne.symm hc0)
            by_cases hdT : z.im = (m.hTop : ℝ)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdT, by linarith, by linarith⟩))))
            · have hdlt : z.im < (m.hTop : ℝ) := lt_of_le_of_ne d hdT
              by_cases ha : z.re = -(m.δ : ℝ)
              · by_cases hleN : z.im ≤ (m.hNeck : ℝ)
                · exact Or.inl (Or.inl ⟨ha, c, hleN⟩)
                · exact (hn2 ⟨by linarith, by linarith, not_le.1 hleN, hdlt⟩).elim
              · by_cases hb : z.re = (m.δ : ℝ)
                · by_cases hleN : z.im ≤ (m.hNeck : ℝ)
                  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, c, hleN⟩))))))
                  · exact (hn2 ⟨by linarith, by linarith, not_le.1 hleN, hdlt⟩).elim
                · exact (hn1 ⟨lt_of_le_of_ne a (Ne.symm ha), lt_of_le_of_ne b hb, hcpos, hdlt⟩).elim
        · obtain ⟨hn1, hn2⟩ := not_or.1 hnot
          by_cases hdT : z.im = (m.hTop : ℝ)
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdT, a, b⟩))))
          · have hdlt : z.im < (m.hTop : ℝ) := lt_of_le_of_ne d hdT
            by_cases haL : z.re = (m.L : ℝ)
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨haL, c, d⟩)))
            · by_cases hbR : z.re = (m.R : ℝ)
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbR, c, d⟩)))))
              · by_cases hcN : z.im = (m.hNeck : ℝ)
                · by_cases hl : z.re ≤ -(m.δ : ℝ)
                  · exact Or.inl (Or.inr (Or.inl ⟨hcN, a, hl⟩))
                  · by_cases hr : (m.δ : ℝ) ≤ z.re
                    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcN, hr, b⟩))))))
                    · exact (hn1 ⟨not_le.1 hl, not_le.1 hr, by linarith, hdlt⟩).elim
                · exact (hn2 ⟨lt_of_le_of_ne a (Ne.symm haL), lt_of_le_of_ne b hbR,
                    lt_of_le_of_ne c (Ne.symm hcN), hdlt⟩).elim
      · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨x, ⟨hx1, hx2⟩, rfl⟩)
        · exact ⟨Or.inl ⟨by linarith, by linarith, h2, by linarith⟩, by rintro (h | h) <;> linarith⟩
        · exact ⟨Or.inr ⟨h2, by linarith, by linarith, by linarith⟩, by rintro (h | h) <;> linarith⟩
        · exact ⟨Or.inr ⟨by linarith, by linarith, h2, h3⟩, by rintro (h | h) <;> linarith⟩
        · exact ⟨Or.inr ⟨h2, h3, by linarith, by linarith⟩, by rintro (h | h) <;> linarith⟩
        · exact ⟨Or.inr ⟨by linarith, by linarith, h2, h3⟩, by rintro (h | h) <;> linarith⟩
        · exact ⟨Or.inr ⟨by linarith, h3, by linarith, by linarith⟩, by rintro (h | h) <;> linarith⟩
        · exact ⟨Or.inl ⟨by linarith, by linarith, h2, by linarith⟩, by rintro (h | h) <;> linarith⟩
        · refine ⟨Or.inl ⟨hx1, hx2, le_refl (0 : ℝ), show (0 : ℝ) ≤ m.hTop by linarith⟩, ?_⟩
          rintro (h | h)
          · exact lt_irrefl (0 : ℝ) h.2.2.1
          · exact lt_asymm hN h.2.2.1
    -- Push `hfront_C` through `OnePoint.coe` (since `pole ∉ closure (onSphere m.insideWin)`!).
    have hcl_sph : closure (onSphere m.insideWin) = pt '' closure m.insideSet := by
      apply subset_antisymm
      · intro p hp
        have hp_ne : p ≠ pole := fun h => hpole (h ▸ hp)
        induction p using OnePoint.rec with
        | infty => exact (hp_ne rfl).elim
        | coe z =>
          refine ⟨z, ?_, rfl⟩
          rw [_root_.mem_closure_iff] at hp ⊢
          intro U hUo hzU
          obtain ⟨q, hqU, hqS⟩ := hp (pt '' U) (OnePoint.isOpenMap_coe _ hUo) ⟨z, hzU, rfl⟩
          obtain ⟨w, hwU, rfl⟩ := hqU
          obtain ⟨w', hw'S, heq⟩ := hqS
          exact ⟨w, hwU, OnePoint.coe_injective heq ▸ hw'S⟩
      · exact image_closure_subset_closure_image OnePoint.continuous_coe
    have hio : IsOpen (onSphere m.insideWin) := OnePoint.isOpenMap_coe _ m.isOpen_insideSet
    rw [frontier, hio.interior_eq, hcl_sph, htrace]
    ext p
    simp only [mem_diff, mem_image, mem_union, onSphere, insideWin]
    constructor
    · rintro ⟨⟨z, hzcl, rfl⟩, hnot⟩
      have hznot : z ∉ m.insideSet := fun h => hnot ⟨z, h, rfl⟩
      have hzf : z ∈ frontier m.insideSet := ⟨hzcl, by rwa [m.isOpen_insideSet.interior_eq]⟩
      rw [hfront_C] at hzf
      rcases hzf with hE | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨z, hE, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (⟨z, hE, rfl⟩ | ⟨x, hx, rfl⟩)
      · have hzf : z ∈ frontier m.insideSet := hfront_C ▸ Or.inl hE
        refine ⟨⟨z, hzf.1, rfl⟩, ?_⟩
        rintro ⟨w, hw, heq⟩
        exact hzf.2 (by rw [m.isOpen_insideSet.interior_eq]; exact OnePoint.coe_injective heq ▸ hw)
      · have hzf : (x : ℂ) ∈ frontier m.insideSet := hfront_C ▸ Or.inr ⟨x, hx, rfl⟩
        refine ⟨⟨(x : ℂ), hzf.1, rfl⟩, ?_⟩
        rintro ⟨w, hw, heq⟩
        exact hzf.2 (by rw [m.isOpen_insideSet.interior_eq]; exact OnePoint.coe_injective heq ▸ hw)
  exact ⟨show -(m.δ : ℝ) < 0 by linarith [hv.1], hv.1, hps, hstart, hfin, hcomp, hfront, hpole⟩

theorem toCap_within {m₁ m₂ : MushroomSpec} (hv₁ : m₁.valid) (hv₂ : m₂.valid)
    (hsw : m₁.strictlyWithin m₂) : m₁.toCap.within m₂.toCap := by
  refine ⟨show -(m₂.δ : ℝ) < -(m₁.δ : ℝ) by linarith [hsw.1], hsw.1, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    exact closure_insideSet_subset_flat_union hv₁ hv₂ hsw ⟨subset_closure hz, insideSet_subset_H hv₁ hz⟩
  · -- `Disjoint (closure (onSphere m₁.insideWin)) m₂.edgeCurve.trace`!
    let F₂ : ℝ → ℂ := fun t => m₂.edgeFun (projIcc 0 1 zero_le_one t)
    have hF₂_eq : ∀ t ∈ unitInterval, F₂ t = m₂.edgeFun t := fun t ht => by
      simp only [F₂, projIcc_of_mem zero_le_one ht]
    have hF₂_cont : Continuous F₂ :=
      (continuousOn_iff_continuous_restrict.1 m₂.continuousOn_edgeFun).comp continuous_projIcc
    have hcurve₂ : m₂.edgeCurve = Curve.ofFun (pt ∘ F₂) :=
      N1_2.ofFun_congr fun t ht => congrArg pt (hF₂_eq t ht).symm
    have htrace₂ : m₂.edgeCurve.trace = pt '' m₂.edgeSet := by
      rw [hcurve₂, N37_3Mu.gArc_trace hF₂_cont, ← edgeFun_image_eq_edgeSet hv₂]
      ext p; simp only [mem_range, mem_image]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨m₂.edgeFun t.1, ⟨t.1, t.2, rfl⟩, congrArg pt (hF₂_eq t.1 t.2).symm⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨⟨t, ht⟩, congrArg pt (hF₂_eq t ht)⟩
    change Disjoint (closure (onSphere m₁.insideWin)) m₂.edgeCurve.trace
    rw [htrace₂, Set.disjoint_left]
    rintro p hp_cl ⟨z, hzE, rfl⟩
    have hz_cl : z ∈ closure m₁.insideSet := by
      rw [_root_.mem_closure_iff] at hp_cl ⊢
      intro U hUo hzU
      obtain ⟨q, hqU, hqS⟩ := hp_cl (pt '' U) (OnePoint.isOpenMap_coe _ hUo) ⟨z, hzU, rfl⟩
      obtain ⟨w, hwU, rfl⟩ := hqU
      obtain ⟨w', hw'S, heq⟩ := hqS
      exact ⟨w, hwU, OnePoint.coe_injective heq ▸ hw'S⟩
    have hcl_sub : closure m₁.insideSet ⊆
        {w : ℂ | -(m₁.δ : ℝ) ≤ w.re ∧ w.re ≤ (m₁.δ : ℝ) ∧ 0 ≤ w.im ∧ w.im ≤ (m₁.hTop : ℝ)} ∪
        {w : ℂ | (m₁.L : ℝ) ≤ w.re ∧ w.re ≤ (m₁.R : ℝ) ∧ (m₁.hNeck : ℝ) ≤ w.im ∧ w.im ≤ (m₁.hTop : ℝ)} := by
      rw [insideSet, closure_union]
      refine union_subset_union ?_ ?_
      all_goals
        refine closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩) ?_
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            ((isClosed_le continuous_const Complex.continuous_im).inter
              (isClosed_le Complex.continuous_im continuous_const)))
    obtain ⟨hδ₁, hN₁, hNT₁, hL₁, hR₁⟩ := hv₁
    obtain ⟨hδ₂, hN₂, hNT₂, hL₂, hR₂⟩ := hv₂
    obtain ⟨sδ, sN, sL, sR, sT⟩ := hsw
    rcases hcl_sub hz_cl with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      rcases hzE with ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ <;>
      linarith

end MushroomSpec

end IGBlueprint.Lib.N27_4
