import MoT.S06P9F
import MoT.S06P9D

/-!
# 6.P9, part G: the counts of the components give the clock (09-marks 324 to 331). No probability.

`Placed`: a good path, a good chain and the positions of the components in it, as in 6.P9b.
`Placed.fam`: the gaps with the labels are a family as in part D; `Placed.count`: its clock is the limit of the normalized counts for each size.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P9

open Anc6 Sk06 S06P2

variable {γ w : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}
  {r : RawChain HField} {e : Gap D S ω → ℕ}

variable (γ D S H pos ω w r e) in
structure Placed : Prop where
  p : Path γ D S H pos ω
  good : Good γ w r
  sits : SitsIn Gap.before (Gap.bead γ H) r e
  init : ∃ Λ : ℝ≥0∞, Initial r Λ (range e)
  block : ∀ j, ∃ Λj : ℝ≥0, Initial r Λj (e '' {g | g.1.2 ≤ S j ω})

variable (S r e) in
/-- The clock read from the positions in the sample. -/
def clock₀ : ℝ≥0 → ℝ≥0 := clk (fun g : Gap D S ω => g.1.2) fun g => (lab r (e g)).toNNReal

namespace Placed

variable (P : Placed γ w D S H pos ω r e)
include P

theorem lab_lt {i j : ℕ} (hj : (r j).isSome) : (lab r i).toNNReal < (lab r j).toNNReal ↔ lab r i < lab r j :=
  Real.toNNReal_lt_toNNReal_iff (P.good.pos j hj)

theorem fam : Fam (fun g : Gap D S ω => g.1.1) (fun g => g.1.2) (fun g => (lab r (e g)).toNNReal)
    {x | ∃ i, (r i).isSome ∧ x = (lab r i).toNNReal} where
  lt g := g.2.1.lt
  sep _ _ h := gap_sep h
  lab g g' := (P.sits.order g g').trans (P.lab_lt (P.sits.some g')).symm
  dense x y h := by
    obtain ⟨i, hi, h1, h2⟩ := P.good.dense x y x.2 (NNReal.coe_lt_coe.2 h)
    exact ⟨_, ⟨i, hi, rfl⟩, Real.lt_toNNReal_iff_coe_lt.2 h1, (Real.toNNReal_lt_iff_lt_coe (P.good.pos i hi).le).2 h2⟩
  mem g := ⟨_, P.sits.some g, rfl⟩
  low g z := by
    rintro ⟨i, hi, rfl⟩ h
    have hl : ENNReal.ofReal (lab r i) < ENNReal.ofReal (lab r (e g)) := ENNReal.coe_lt_coe.2 h
    obtain ⟨Λ, hΛ⟩ := P.init
    have : i ∈ range e := by
      rcases hΛ with h1 | h1
      · have h2 : e g ∈ range e := ⟨g, rfl⟩
        rw [h1] at h2 ⊢
        exact ⟨hi, hl.trans h2.2⟩
      · have h2 : e g ∈ range e := ⟨g, rfl⟩
        rw [h1] at h2 ⊢
        exact ⟨hi, hl.le.trans h2.2⟩
    obtain ⟨g', rfl⟩ := this
    exact ⟨g', rfl⟩
  bdd t := by
    obtain ⟨j, hj⟩ := P.p.exhaust t
    obtain ⟨Λ, hΛ⟩ := P.block j
    refine ⟨Λ, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have h2 : e g ∈ e '' {g | g.1.2 ≤ S j ω} := ⟨g, le_trans hg hj, rfl⟩
    refine ENNReal.coe_le_coe.1 (show ENNReal.ofReal (lab r (e g)) ≤ Λ from ?_)
    rcases hΛ with h1 | h1 <;> rw [h1] at h2
    · exact h2.2.le
    · exact h2.2

theorem size_eq (g : Gap D S ω) (m : Size) : m.of γ (ofStrip γ (H g.mid ω)) = m.of γ (fieldAt r (e g)) :=
  gap_size (P.good.area _ (P.sits.some g)) (P.good.length _ (P.sits.some g)) (P.sits.mark_eq g) m

theorem area_eq (g : Gap D S ω) : Size.area.of γ (ofStrip γ (H g.mid ω)) = g.area γ H := by
  rw [P.size_eq]
  exact (gap_area (P.good.area _ (P.sits.some g)) (P.sits.mark_eq g)).symm

/-- The entries of the large components which have ended by the time `t`, between the entries with label `< clk t` and those with label `≤ clk t`. -/
theorem counts (m : Size) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    (largeBy D S ω γ H m ε t).Finite ∧
    {i | (r i).isSome ∧ lab r i < clock₀ S r e t ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)}.ncard ≤ (largeBy D S ω γ H m ε t).ncard ∧
    (largeBy D S ω γ H m ε t).ncard ≤ {i | (r i).isSome ∧ lab r i < clock₀ S r e t ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)}.ncard + 1 := by
  set v := clock₀ S r e t with hv
  have hF := P.good.large m ε hε v
  have h1 : e '' largeBy D S ω γ H m ε t ⊆ {i | (r i).isSome ∧ lab r i ≤ v ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)} := by
    rintro _ ⟨g, ⟨h1, h2⟩, rfl⟩
    refine ⟨P.sits.some g, ?_, by rwa [← P.size_eq]⟩
    exact Real.toNNReal_le_iff_le_coe.1 (P.fam.le_clk h1)
  have h2 : {i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)} ⊆ e '' largeBy D S ω γ H m ε t := by
    rintro i ⟨h1, h2, h3⟩
    have h4 : (lab r i).toNNReal < v := (Real.toNNReal_lt_iff_lt_coe (P.good.pos i h1).le).2 h2
    obtain ⟨g, hg, hig⟩ := P.fam.lt_clk h4
    obtain ⟨g', hg'⟩ := P.fam.low g _ ⟨i, h1, rfl⟩ hig
    have hi : e g' = i := P.good.inj _ _ (P.sits.some g') h1
      ((Real.toNNReal_eq_toNNReal_iff (P.good.pos _ (P.sits.some g')).le (P.good.pos i h1).le).1 hg')
    exact ⟨g', ⟨P.fam.ended (by rw [hg']; exact h4), by rw [P.size_eq, hi]; exact h3⟩, hi⟩
  have hfin : (e '' largeBy D S ω γ H m ε t).Finite := hF.subset h1
  have hcard : (e '' largeBy D S ω γ H m ε t).ncard = (largeBy D S ω γ H m ε t).ncard := ncard_image_of_injective _ P.sits.inj
  refine ⟨hfin.of_finite_image P.sits.inj.injOn, ?_, ?_⟩
  · rw [← hcard]; exact ncard_le_ncard h2 hfin
  · rw [← hcard]
    by_cases hv : ∃ i₀, (r i₀).isSome ∧ lab r i₀ = v
    · obtain ⟨i₀, h3, h4⟩ := hv
      refine (ncard_le_ncard (t := insert i₀ {i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)}) (fun i hi => ?_) ?_).trans
        (ncard_insert_le _ _)
      · obtain ⟨h5, h6, h7⟩ := h1 hi
        rcases h6.lt_or_eq with h | h
        · exact Or.inr ⟨h5, h, h7⟩
        · exact Or.inl (P.good.inj _ _ h5 h3 (h.trans h4.symm))
      · exact (hfin.subset h2).insert _
    · refine (ncard_le_ncard (fun i hi => ?_) (hfin.subset h2)).trans (Nat.le_succ _)
      obtain ⟨h5, h6, h7⟩ := h1 hi
      exact ⟨h5, lt_of_le_of_ne h6 fun h => hv ⟨i, h5, h⟩, h7⟩

/-- **The clock is recovered from the counts**, for each of the four sizes. -/
theorem count (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (m : Size) : CountClock D S ω γ w H m (clock₀ S r e) := by
  refine ⟨fun ε hε t => (P.counts m hε t).1, Metric.tendstoLocallyUniformly_iff.2 fun δ hδ t₀ => ?_⟩
  refine ⟨Iio (t₀ + 1), Iio_mem_nhds (lt_add_one t₀), ?_⟩
  have h1 := Metric.tendstoUniformlyOn_iff.1 (P.good.law m (clock₀ S r e (t₀ + 1))) (δ / 2) (half_pos hδ)
  filter_upwards [h1, (tailOf_inv hγ hw hw' m).eventually (gt_mem_nhds (half_pos hδ)), self_mem_nhdsWithin] with ε h2 h3 hε t ht
  have hε : 0 < ε := hε
  have hT := tailOf_pos hγ hw hw' m hε
  obtain ⟨-, h4, h5⟩ := P.counts m hε t
  have h6 := h2 _ ⟨(clock₀ S r e t).2, NNReal.coe_le_coe.2 (P.fam.mono (le_of_lt ht))⟩
  set T := (tailOf γ w m ε).toReal
  set a := {i | (r i).isSome ∧ lab r i < clock₀ S r e t ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)}.ncard
  set b := (largeBy D S ω γ H m ε t).ncard
  have h7 : (a : ℝ) / T ≤ b / T := div_le_div_of_nonneg_right (by exact_mod_cast h4) hT.le
  have h8 : (b : ℝ) / T ≤ a / T + T⁻¹ := by
    rw [← one_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h5) hT.le
  change |(clock₀ S r e t : ℝ) - (a : ℝ) / T| < δ / 2 at h6
  change |(clock₀ S r e t : ℝ) - (b : ℝ) / T| < δ
  rw [abs_lt] at h6 ⊢
  constructor <;> linarith [h6.1, h6.2]

end Placed

end MoT.S06P9
