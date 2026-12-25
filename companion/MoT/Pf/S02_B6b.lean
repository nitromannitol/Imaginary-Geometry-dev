import MoT.Pf.S02_B3bK

/-!
# 2.B6b: facts on the local time of Lemma 2.1

`T_v = invR ℓ v` is the stable subordinator of the local time `ℓ`, and `F` is its closed range.

* `Pf.S02_B6b.localTime_stop`: `T_{v-}` is a stopping time, `T_{v-} = T_v` almost surely, `ℓ(T_v) = v` and `T_v ∈ F`.
* `Pf.S02_B6b.localTime_shift`: seen from any point `s` of `F`, the count of gaps gives the increments of `ℓ`.
* `Pf.S02_B6b.localTime_one`: for `β = 1`, `F` is the half line and `ℓ_t = t`.
* `Pf.S02_B6b.localTime_law`: the law of `(F, ℓ)` is that of the closed range of a stable subordinator with its inverse.
* `Pf.S02_B6b.localTime_perfect`: `F` has no isolated point.
* `Pf.S02_B6b.localTime_unique`: the index and the local time are determined by `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B3b
open scoped NNReal ENNReal

namespace MoT.Pf.S02_B6b

/-! ## Deterministic facts on a clock and its inverse -/

section Clock

variable {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0}

lemma l_invL (h : IsClock F l) (v : ℝ≥0) : l (invL l v) = v := by
  have hc : IsClosed {t | v ≤ l t} := isClosed_le continuous_const h.cont
  have hm : v ≤ l (invL l v) := hc.csInf_mem (h.top.eventually_ge_atTop v).exists (OrderBot.bddBelow _)
  refine le_antisymm ?_ hm
  obtain ⟨t, -, e⟩ := intermediate_value_Icc (zero_le : 0 ≤ invL l v) h.cont.continuousOn
    (show v ∈ Icc (l 0) (l (invL l v)) from ⟨h.zero.symm ▸ zero_le, hm⟩)
  have : invL l v ≤ t := csInf_le (OrderBot.bddBelow {t | v ≤ l t}) e.ge
  exact (h.mono this).trans e.le

lemma invL_le_iff (h : IsClock F l) (v t : ℝ≥0) : invL l v ≤ t ↔ v ≤ l t :=
  ⟨fun hv => (l_invL h v).ge.trans (h.mono hv), fun hv => csInf_le (OrderBot.bddBelow {t | v ≤ l t}) hv⟩

lemma invL_le_invR (h : IsClock F l) (v : ℝ≥0) : invL l v ≤ invR l v :=
  le_csInf (h.top.eventually_gt_atTop v).exists fun _ ht => (invL_le_iff h _ _).2 (le_of_lt ht)

lemma l_invR (h : IsClock F l) (v : ℝ≥0) : l (invR l v) = v := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) ((invL_le_iff h _ _).1 (invL_le_invR h v))
  obtain ⟨w, hvw, hw⟩ := exists_between hlt
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (zero_le : 0 ≤ invR l v) h.cont.continuousOn
    (show w ∈ Icc (l 0) (l (invR l v)) from ⟨h.zero.symm ▸ zero_le, hw.le⟩)
  have h1 : invR l v ≤ t := csInf_le (OrderBot.bddBelow {t | v < l t}) (show v < l t from e.symm ▸ hvw)
  rw [le_antisymm ht.2 h1] at e
  exact hw.ne' e

lemma strictMono_invR (h : IsClock F l) : StrictMono (invR l) := fun v w hvw =>
  h.mono.reflect_lt (by rwa [l_invR h, l_invR h])

lemma le_of_lt_invR' {t v : ℝ≥0} (ht : t < invR l v) : l t ≤ v :=
  not_lt.1 fun hv => absurd (csInf_le (OrderBot.bddBelow {t | v < l t}) hv) (not_le.2 ht)

lemma invR_invR (h : IsClock F l) (t : ℝ≥0) : invR (invR l) t = l t := by
  have hmem : ∀ v, l t < v → t < invR l v := fun v hv =>
    not_le.1 fun hle => not_lt.2 ((l_invR h v).ge.trans (h.mono hle)) hv
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun v hv => ?_) (le_csInf ?_ fun v hv => le_of_lt_invR' hv)
  · exact csInf_le (OrderBot.bddBelow {v | t < invR l v}) (hmem v hv)
  · obtain ⟨v, hv⟩ := exists_gt (l t)
    exact ⟨v, hmem v hv⟩

lemma path_invR (h : IsClock F l) (h0 : invR l 0 = 0) : Path (invR l) := by
  refine ⟨strictMono_invR h, ?_, fun v => ?_, h0⟩
  · refine tendsto_atTop_atTop.2 fun b => ⟨l b + 1, fun a ha => not_lt.1 fun hlt => ?_⟩
    have := (l_invR h a).ge.trans (h.mono hlt.le)
    exact not_lt.2 (ha.trans this) (lt_add_of_pos_right _ one_pos)
  · refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun u hu =>
      ha.trans_le ((strictMono_invR h).monotone hu), fun b hb => ?_⟩
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt (h.top.eventually_gt_atTop v).exists hb
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show v < l t from ht))] with u hu
    exact (csInf_le (OrderBot.bddBelow {t | u < l t}) hu).trans_lt htb

lemma perfect_range (h : IsClock F l) (h0 : invR l 0 = 0) : Perfect (closure (range (invR l))) := by
  have hx := path_invR h h0
  refine Preperfect.perfect_closure ?_
  rintro _ ⟨v, rfl⟩
  refine accPt_iff_nhds.2 fun U hU => ?_
  have h1 : ∀ᶠ u in 𝓝[>] v, invR l u ∈ U :=
    ((hx.rc v).mono Ioi_subset_Ici_self).tendsto.eventually_mem hU
  obtain ⟨u, hu, huv⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨invR l u, ⟨hu, u, rfl⟩, (hx.mono huv).ne'⟩

end Clock

/-! ## Gaps seen from a point of the set -/

section Gaps

variable {F : Set ℝ≥0} {δ : ℝ}

lemma finite_gaps (F : Set ℝ≥0) (hδ : 0 < δ) (t : ℝ≥0) :
    {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1}.Finite := by
  refine Set.Finite.of_finite_image (f := fun g => ⌊(g.1 : ℝ) / δ⌋₊) ?_ ?_
  · refine (finite_Iic ⌊(t : ℝ) / δ⌋₊).subset ?_
    rintro _ ⟨g, ⟨hg, hgt, -⟩, rfl⟩
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 (hg.lt.le.trans hgt)) hδ.le)
  · have key : ∀ g g' : ℝ≥0 × ℝ≥0, IsGap F g.1 g.2 → IsGap F g'.1 g'.2 → δ < (g.2 : ℝ) - g.1 →
        ⌊(g.1 : ℝ) / δ⌋₊ = ⌊(g'.1 : ℝ) / δ⌋₊ → ¬ g.1 < g'.1 := by
      intro g g' hg hg' hl e hlt
      have h2 : g.2 ≤ g'.1 := not_lt.1 fun h => hg.empty _ ⟨hlt, h⟩ hg'.left
      have a1 := Nat.lt_floor_add_one ((g'.1 : ℝ) / δ)
      have a2 := Nat.floor_le (div_nonneg g.1.coe_nonneg hδ.le)
      rw [e] at a2
      have a3 : (g'.1 : ℝ) / δ < (g.1 : ℝ) / δ + 1 := by linarith
      rw [div_add_one hδ.ne', div_lt_div_iff_of_pos_right hδ] at a3
      have := NNReal.coe_le_coe.2 h2
      linarith
    rintro g ⟨hg, -, hl⟩ g' ⟨hg', -, hl'⟩ e
    have e1 : g.1 = g'.1 := le_antisymm (not_lt.1 (key g' g hg' hg hl' e.symm)) (not_lt.1 (key g g' hg hg' hl e))
    have e2 : g.2 = g'.2 := by
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · exact hg.empty _ ⟨e1 ▸ hg'.lt, h⟩ hg'.right
      · exact hg'.empty _ ⟨e1 ▸ hg.lt, h⟩ hg.right
    exact Prod.ext e1 e2

lemma gapCount_add {s : ℝ≥0} (hs : s ∈ F) (hδ : 0 < δ) (t : ℝ≥0) :
    gapCount F δ (s + t) = gapCount F δ s + gapCount (shiftSet F s) δ t := by
  set A : ℝ≥0 → Set (ℝ≥0 × ℝ≥0) := fun u => {g | IsGap F g.1 g.2 ∧ g.2 ≤ u ∧ δ < (g.2 : ℝ) - g.1} with hA
  set B : Set (ℝ≥0 × ℝ≥0) := {g | IsGap (shiftSet F s) g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1} with hB
  set m : ℝ≥0 × ℝ≥0 → ℝ≥0 × ℝ≥0 := fun g => (s + g.1, s + g.2) with hm
  have inj : Function.Injective m := fun g g' e => by
    simp only [hm, Prod.mk.injEq, add_right_inj] at e
    exact Prod.ext e.1 e.2
  have len : ∀ a b : ℝ≥0, ((s + b : ℝ≥0) : ℝ) - (s + a : ℝ≥0) = (b : ℝ) - a := fun a b => by
    push_cast; ring
  have eq : A (s + t) = A s ∪ m '' B := by
    ext g
    constructor
    · rintro ⟨hg, hgt, hl⟩
      rcases le_or_gt g.2 s with h | h
      · exact Or.inl ⟨hg, h, hl⟩
      have h1 : s ≤ g.1 := not_lt.1 fun h1 => hg.empty s ⟨h1, h⟩ hs
      have e1 : s + (g.1 - s) = g.1 := add_tsub_cancel_of_le h1
      have e2 : s + (g.2 - s) = g.2 := add_tsub_cancel_of_le h.le
      refine Or.inr ⟨(g.1 - s, g.2 - s), ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, Prod.ext e1 e2⟩
      · exact lt_of_add_lt_add_left (a := s) (by rw [e1, e2]; exact hg.lt)
      · show s + (g.1 - s) ∈ F
        rw [e1]; exact hg.left
      · show s + (g.2 - s) ∈ F
        rw [e2]; exact hg.right
      · intro u hu hmem
        refine hg.empty (s + u) ⟨?_, ?_⟩ hmem
        · rw [← e1]; exact add_lt_add_right hu.1 s
        · rw [← e2]; exact add_lt_add_right hu.2 s
      · exact tsub_le_iff_left.2 hgt
      · rw [← len, e1, e2]; exact hl
    · rintro (⟨hg, hgs, hl⟩ | ⟨g', ⟨hg, hgt, hl⟩, rfl⟩)
      · exact ⟨hg, hgs.trans le_self_add, hl⟩
      refine ⟨⟨add_lt_add_right hg.lt s, hg.left, hg.right, fun u hu hmem => ?_⟩, add_le_add le_rfl hgt, ?_⟩
      · have hsu : s ≤ u := le_self_add.trans hu.1.le
        have e : s + (u - s) = u := add_tsub_cancel_of_le hsu
        refine hg.empty (u - s) ⟨?_, ?_⟩ (show s + (u - s) ∈ F by rwa [e])
        · exact lt_of_add_lt_add_left (a := s) (by rw [e]; exact hu.1)
        · exact lt_of_add_lt_add_left (a := s) (by rw [e]; exact hu.2)
      · show δ < ((s + g'.2 : ℝ≥0) : ℝ) - (s + g'.1 : ℝ≥0)
        rw [len]; exact hl
  have disj : Disjoint (A s) (m '' B) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨-, h2, -⟩ ⟨g, ⟨hg, -, -⟩, rfl⟩
    have : 0 < g.2 := lt_of_le_of_lt zero_le hg.lt
    exact not_lt.2 h2 (lt_add_of_pos_right s this)
  have fB : (m '' B).Finite := (finite_gaps F hδ (s + t)).subset (show m '' B ⊆ A (s + t) by rw [eq]; exact subset_union_right)
  show (A (s + t)).ncard = (A s).ncard + B.ncard
  rw [eq, ncard_union_eq disj (finite_gaps F hδ s) fB, ncard_image_of_injective _ inj]

lemma GapClock.at {β : ℝ} {l : ℝ≥0 → ℝ≥0} (h : GapClock β F l) (t : ℝ≥0) :
    Tendsto (fun δ : ℝ => Real.Gamma (1 - β) * δ ^ β * gapCount F δ t) (𝓝[>] 0) (𝓝 (l t : ℝ)) :=
  (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ t)

lemma gapClock_shift {β : ℝ} {l : ℝ≥0 → ℝ≥0} (h : GapClock β F l) (hl : Monotone l) {s : ℝ≥0} (hs : s ∈ F) :
    GapClock β (shiftSet F s) fun t => l (s + t) - l s := by
  unfold GapClock at h ⊢
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_
  obtain ⟨U, hU, hev⟩ := Metric.tendstoLocallyUniformly_iff.1 h (ε / 2) (half_pos hε) (s + x)
  have hs' := Metric.tendsto_nhds.1 (GapClock.at h s) (ε / 2) (half_pos hε)
  refine ⟨(fun t => s + t) ⁻¹' U, (continuous_const_add s).continuousAt.preimage_mem_nhds hU, ?_⟩
  filter_upwards [hev, hs', self_mem_nhdsWithin] with δ h1 h2 hδ y hy
  have a1 := h1 _ hy
  rw [gapCount_add hs hδ, Nat.cast_add, mul_add] at a1
  rw [NNReal.coe_sub (hl le_self_add)]
  rw [Real.dist_eq, abs_lt] at a1 h2 ⊢
  constructor <;> linarith [a1.1, a1.2, h2.1, h2.2]

lemma gapClock_zero_of_lt {β β' : ℝ} {l l' : ℝ≥0 → ℝ≥0} (h : GapClock β F l) (h' : GapClock β' F l')
    (h1 : β < 1) (h1' : β' < 1) (hlt : β < β') (t : ℝ≥0) : l' t = 0 := by
  have G : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.2 h1)
  have G' : 0 < Real.Gamma (1 - β') := Real.Gamma_pos_of_pos (sub_pos.2 h1')
  have a : Tendsto (fun δ : ℝ => δ ^ (β' - β)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (β' - β) (Or.inr (sub_pos.2 hlt).le)).tendsto
    rw [Real.zero_rpow (sub_pos.2 hlt).ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have b := (a.const_mul (Real.Gamma (1 - β') / Real.Gamma (1 - β))).mul (GapClock.at h t)
  rw [mul_zero, zero_mul] at b
  have c : Tendsto (fun δ : ℝ => Real.Gamma (1 - β') * δ ^ β' * gapCount F δ t) (𝓝[>] 0) (𝓝 0) := by
    refine b.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
    have e : δ ^ β' = δ ^ (β' - β) * δ ^ β := by rw [← Real.rpow_add hδ, sub_add_cancel]
    show _ = Real.Gamma (1 - β') * δ ^ β' * gapCount F δ t
    rw [e]
    field_simp
  exact NNReal.coe_eq_zero.1 (tendsto_nhds_unique (GapClock.at h' t) c)

lemma gapCount_univ (δ : ℝ) (t : ℝ≥0) : gapCount univ δ t = 0 := by
  have : {g : ℝ≥0 × ℝ≥0 | IsGap univ g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1} = ∅ := by
    refine eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨u, hu⟩ := exists_between hg.1.lt
    exact hg.1.empty u hu (mem_univ u)
  rw [gapCount, this, ncard_empty]

end Gaps

/-! ## Facts that hold almost surely -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

section AE

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E}
  {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

omit [IsProbabilityMeasure P] in
lemma ae_invR_zero (hℓ : IsLocalTime 𝓕 F X β ℓ P) : ∀ᵐ ω ∂P, invR (path ℓ ω) 0 = 0 := by
  filter_upwards [hℓ.sub.zero] with ω h
  exact NNReal.coe_eq_zero.1 h

omit [IsProbabilityMeasure P] in
lemma ae_pathR (hℓ : IsLocalTime 𝓕 F X β ℓ P) : ∀ᵐ ω ∂P, Path (invR (path ℓ ω)) := by
  filter_upwards [hℓ.clock, ae_invR_zero hℓ] with ω h h0
  exact path_invR h h0

omit [IsProbabilityMeasure P] in
lemma aemeasurable_invR (hℓ : IsLocalTime 𝓕 F X β ℓ P) (v : ℝ≥0) : AEMeasurable (fun ω => invR (path ℓ ω) v) P := by
  have := (hℓ.sub.meas v).real_toNNReal
  simpa only [Real.toNNReal_coe] using this

lemma integrable_expneg {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsFiniteMeasure Q] {f : Ω' → ℝ≥0}
    (hf : AEMeasurable f Q) {q : ℝ} (hq : 0 ≤ q) : Integrable (fun ω => Real.exp (-q * f ω)) Q := by
  refine Integrable.of_bound (Real.measurable_exp.comp_aemeasurable
    (hf.coe_nnreal_real.const_mul (-q))).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
  exact mul_nonneg hq (NNReal.coe_nonneg _)

/-- For index one the subordinator is the identity. -/
lemma ae_invR_one (hℓ : IsLocalTime 𝓕 F X 1 ℓ P) (v : ℝ≥0) : ∀ᵐ ω ∂P, invR (path ℓ ω) v = v := by
  set R : Ω → ℝ≥0 := fun ω => invR (path ℓ ω) v with hR
  have mR : AEMeasurable R P := aemeasurable_invR hℓ v
  have lap : ∀ q : ℝ, 0 ≤ q → ∫ ω, Real.exp (-q * R ω) ∂P = Real.exp (-(v * q)) := fun q hq => by
    have := hℓ.sub.laplace v q hq
    rwa [one_mul, Real.rpow_one] at this
  set c := Real.exp (-v) with hc
  have i1 := integrable_expneg mR (zero_le_one (α := ℝ))
  have i2 := integrable_expneg mR (zero_le_two (α := ℝ))
  have hsq : ∀ ω, (Real.exp (-1 * R ω) - c) ^ 2
      = Real.exp (-2 * R ω) - 2 * c * Real.exp (-1 * R ω) + c ^ 2 := fun ω => by
    have : Real.exp (-2 * R ω) = Real.exp (-1 * R ω) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have i3 : Integrable (fun ω => (Real.exp (-1 * R ω) - c) ^ 2) P := by
    simp only [hsq]
    exact (i2.sub (i1.const_mul _)).add (integrable_const _)
  have z : ∫ ω, (Real.exp (-1 * R ω) - c) ^ 2 ∂P = 0 := by
    simp only [hsq]
    have i4 : Integrable (fun ω => Real.exp (-2 * R ω) - 2 * c * Real.exp (-1 * R ω)) P := i2.sub (i1.const_mul _)
    rw [integral_add i4 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul,
      lap 1 zero_le_one, lap 2 zero_le_two, integral_const, probReal_univ, one_smul, mul_one]
    have : Real.exp (-(v * 2)) = c ^ 2 := by
      rw [hc, sq, ← Real.exp_add]; congr 1; ring
    rw [this, ← hc]; ring
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) i3).1 z
  filter_upwards [this] with ω h
  have h' : Real.exp (-1 * R ω) = c := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  rw [hc, Real.exp_eq_exp, neg_one_mul, neg_inj] at h'
  exact NNReal.coe_injective h'

end AE

/-! ## Index one -/

theorem localTime_one {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X 1 ℓ P) :
    ∀ᵐ ω ∂P, F ω = univ ∧ ∀ t, ℓ t ω = t := by
  have hd : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, invR (path ℓ ω) (dd p) = dd p :=
    ae_all_iff.2 fun p => ae_invR_one hℓ (dd p)
  filter_upwards [hℓ.clock, ae_pathR hℓ, hℓ.range, hd] with ω hc hx hr hd
  have e : invR (path ℓ ω) = fun v => v := by
    funext v
    have h1 := hx.tendsto (u := fun n => up n v) (fun n => (lt_up n v).le)
      (tendsto_of_between (fun n => (lt_up n v).le) (fun n => up_le n v))
    have h2 : Tendsto (fun n => invR (path ℓ ω) (up n v)) atTop (𝓝 v) := by
      have : (fun n => invR (path ℓ ω) (up n v)) = fun n => up n v := by
        funext n
        rw [up_eq, hd]
      rw [this]
      exact tendsto_of_between (fun n => (lt_up n v).le) (fun n => up_le n v)
    exact tendsto_nhds_unique h1 h2
  refine ⟨?_, fun t => ?_⟩
  · rw [hr, e, range_id', closure_univ]
  · have := invR_invR hc t
    rw [e] at this
    show path ℓ ω t = t
    rw [← this]
    exact csInf_Ioi

/-! ## The hitting time of a level -/

theorem localTime_stop {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P) {β : ℝ} (_h0 : 0 < β) (_h1 : β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 F X β ℓ P) (v : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0)) ∧
      ∀ᵐ ω ∂P, S ω = invL (path ℓ ω) v ∧ invL (path ℓ ω) v = invR (path ℓ ω) v ∧
        ℓ (invR (path ℓ ω) v) ω = v ∧ S ω ∈ F ω := by
  classical
  set N := toMeasurable P {ω | ¬ IsClock (F ω) (path ℓ ω)} with hN
  have N0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hℓ.clock
  have good : ∀ ω ∉ N, IsClock (F ω) (path ℓ ω) := fun ω hω =>
    by_contra fun hc => hω (subset_toMeasurable _ _ hc)
  set S : Ω → ℝ≥0 := fun ω => if ω ∈ N then 0 else invL (path ℓ ω) v with hS
  have level : ∀ t, {ω | S ω ≤ t} = N ∪ {ω | v ≤ ℓ t ω} := fun t => by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hS, hω]
    · simp only [hS, hω, ↓reduceIte, mem_ofPred_eq, mem_union, false_or]
      exact invL_le_iff (good ω hω) v t
  have st : ∀ t, MeasurableSet[𝓕 t] {ω | S ω ≤ t} := fun t => by
    rw [level]
    refine MeasurableSet.union (𝓕.mono zero_le _ (h.null N (measurableSet_toMeasurable _ _) N0)) ?_
    exact measurableSet_le measurable_const (hℓ.adapted t)
  have mS : Measurable S := measurable_of_Iic fun t => 𝓕.le t _ (st t)
  refine ⟨S, fun t => ?_, ?_⟩
  · simpa only [WithTop.coe_le_coe] using st t
  have nN : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 N0
  have eS : ∀ᵐ ω ∂P, S ω = invL (path ℓ ω) v := by
    filter_upwards [nN] with ω hω
    simp only [hS, hω, ↓reduceIte]
  have LR : ∀ᵐ ω ∂P, invL (path ℓ ω) v = invR (path ℓ ω) v := by
    rcases eq_zero_or_pos v with hv | hv
    · filter_upwards [ae_invR_zero hℓ] with ω h0
      subst hv
      rw [h0]
      exact le_antisymm (csInf_le (OrderBot.bddBelow {t | 0 ≤ path ℓ ω t}) (show 0 ≤ path ℓ ω 0 from zero_le)) zero_le
    set u : ℕ → ℝ≥0 := fun n => v * (n / (n + 1)) with hu
    have ult : ∀ n, u n < v := fun n => by
      refine mul_lt_of_lt_one_right hv ?_
      rw [div_lt_one (by positivity)]
      exact lt_add_of_pos_right _ one_pos
    have ulim : Tendsto u atTop (𝓝 v) := by
      have := (tendsto_natCast_div_add_atTop (1 : ℝ≥0)).const_mul v
      rwa [mul_one] at this
    have mR : AEMeasurable (fun ω => invR (path ℓ ω) v) P := aemeasurable_invR hℓ v
    have iS : Integrable (fun ω => Real.exp (-1 * S ω)) P := integrable_expneg mS.aemeasurable zero_le_one
    have iR : ∀ w, Integrable (fun ω => Real.exp (-1 * invR (path ℓ ω) w)) P := fun w =>
      integrable_expneg (aemeasurable_invR hℓ w) zero_le_one
    have lap : ∀ w, ∫ ω, Real.exp (-1 * invR (path ℓ ω) w) ∂P = Real.exp (-w) := fun w => by
      have := hℓ.sub.laplace w 1 zero_le_one
      rwa [Real.one_rpow, mul_one, one_mul] at this
    have le1 : ∀ n, ∫ ω, Real.exp (-1 * S ω) ∂P ≤ Real.exp (-u n) := fun n => by
      rw [← lap]
      refine integral_mono_ae iS (iR _) ?_
      filter_upwards [eS, hℓ.clock] with ω h1 hc
      have : invR (path ℓ ω) (u n) ≤ S ω := by
        rw [h1]
        refine csInf_le (OrderBot.bddBelow {t | u n < path ℓ ω t}) ?_
        exact (ult n).trans_eq (l_invL hc v).symm
      rw [Real.exp_le_exp, neg_one_mul, neg_one_mul, neg_le_neg_iff]
      exact NNReal.coe_le_coe.2 this
    have le2 : ∫ ω, Real.exp (-1 * S ω) ∂P ≤ Real.exp (-v) := by
      have : Tendsto (fun n => Real.exp (-u n)) atTop (𝓝 (Real.exp (-v))) :=
        (Real.continuous_exp.tendsto _).comp (NNReal.tendsto_coe.2 ulim).neg
      exact ge_of_tendsto' this le1
    have nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (-1 * S ω) - Real.exp (-1 * invR (path ℓ ω) v) := by
      filter_upwards [eS, hℓ.clock] with ω h1 hc
      rw [sub_nonneg, Real.exp_le_exp, neg_one_mul, neg_one_mul, neg_le_neg_iff, h1]
      exact NNReal.coe_le_coe.2 (invL_le_invR hc v)
    have i3 : Integrable (fun ω => Real.exp (-1 * S ω) - Real.exp (-1 * invR (path ℓ ω) v)) P := iS.sub (iR v)
    have z : ∫ ω, Real.exp (-1 * S ω) - Real.exp (-1 * invR (path ℓ ω) v) ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae nn)
      rw [integral_sub iS (iR v), lap, sub_nonpos]
      exact le2
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn i3).1 z, eS] with ω h2 h1
    have := Real.exp_injective (sub_eq_zero.1 h2)
    rw [neg_one_mul, neg_one_mul, neg_inj] at this
    rw [← h1]
    exact NNReal.coe_injective this
  filter_upwards [eS, LR, hℓ.clock, hℓ.range] with ω h1 h2 hc hr
  refine ⟨h1, h2, l_invR hc v, ?_⟩
  rw [h1, h2, hr]
  exact subset_closure ⟨v, rfl⟩

/-! ## The clock seen from a point of the set, and isolated points -/

theorem localTime_shift {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} {β : ℝ} (_h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∀ᵐ ω ∂P, ∀ s ∈ F ω, GapClock β (shiftSet (F ω) s) (fun t => ℓ (s + t) ω - ℓ s ω) := by
  filter_upwards [hℓ.clock, hℓ.gaps h1] with ω hc hg s hs
  exact gapClock_shift hg hc.mono hs

theorem localTime_perfect {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} {β : ℝ} (_h0 : 0 < β) (_h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∀ᵐ ω ∂P, Perfect (F ω) := by
  filter_upwards [hℓ.clock, ae_invR_zero hℓ, hℓ.range] with ω hc h0 hr
  rw [hr]
  exact perfect_range hc h0

/-! ## Uniqueness -/

theorem localTime_unique {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {𝓕 𝓖 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {β β' : ℝ} (hβ : 0 < β ∧ β ≤ 1) (hβ' : 0 < β' ∧ β' ≤ 1)
    {ℓ ℓ' : ℝ≥0 → Ω → ℝ≥0} (h : IsLocalTime 𝓕 F X β ℓ P) (h' : IsLocalTime 𝓖 F X β' ℓ' P) :
    β = β' ∧ ∀ᵐ ω ∂P, path ℓ ω = path ℓ' ω := by
  -- index one against an index below one is impossible
  have mixed : ∀ {𝓐 𝓑 : Filtration ℝ≥0 mΩ} {m m' : ℝ≥0 → Ω → ℝ≥0} {γ : ℝ}, IsLocalTime 𝓐 F X 1 m P →
      IsLocalTime 𝓑 F X γ m' P → γ < 1 → False := by
    intro 𝓐 𝓑 m m' γ a b hγ
    obtain ⟨ω, ⟨hF, -⟩, hc, hg⟩ := ((localTime_one a).and (b.clock.and (b.gaps hγ))).exists
    have z : ∀ t, path m' ω t = 0 := fun t => by
      have := GapClock.at hg t
      rw [hF] at this
      simp only [gapCount_univ, Nat.cast_zero, mul_zero] at this
      exact NNReal.coe_eq_zero.1 (tendsto_nhds_unique this tendsto_const_nhds)
    obtain ⟨t, ht⟩ := (hc.top.eventually_gt_atTop 0).exists
    rw [z] at ht
    exact lt_irrefl _ ht
  have below : ∀ {𝓐 𝓑 : Filtration ℝ≥0 mΩ} {m m' : ℝ≥0 → Ω → ℝ≥0} {γ γ' : ℝ}, IsLocalTime 𝓐 F X γ m P →
      IsLocalTime 𝓑 F X γ' m' P → γ < 1 → γ' < 1 → ¬ γ < γ' := by
    intro 𝓐 𝓑 m m' γ γ' a b hγ hγ' hlt
    obtain ⟨ω, hg, hc, hg'⟩ := ((a.gaps hγ).and (b.clock.and (b.gaps hγ'))).exists
    obtain ⟨t, ht⟩ := (hc.top.eventually_gt_atTop 0).exists
    rw [gapClock_zero_of_lt hg hg' hγ hγ' hlt t] at ht
    exact lt_irrefl _ ht
  rcases hβ.2.eq_or_lt with e | e <;> rcases hβ'.2.eq_or_lt with e' | e'
  · subst e e'
    refine ⟨rfl, ?_⟩
    filter_upwards [localTime_one h, localTime_one h'] with ω a b
    funext t
    exact (a.2 t).trans (b.2 t).symm
  · subst e
    exact (mixed h h' e').elim
  · subst e'
    exact (mixed h' h e).elim
  have eq : β = β' := le_antisymm (not_lt.1 (below h' h e' e)) (not_lt.1 (below h h' e e'))
  subst eq
  refine ⟨rfl, ?_⟩
  filter_upwards [h.gaps e, h'.gaps e] with ω a b
  funext t
  exact NNReal.coe_injective (tendsto_nhds_unique (GapClock.at a t) (GapClock.at b t))

/-! ## The law -/

/-- The pair (next point of the closed range, inverse), read off the values at the dyadic points. -/
def Psi (y : ℝ≥0 → ℝ) : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ≥0) := by
  classical
  exact (fun t => if y ∈ ev t then t else
      (⨅ p : ℕ × ℕ, if t < (y (dd p)).toNNReal then ((y (dd p)).toNNReal : ℝ≥0∞) else ⊤).toNNReal,
    fun t => (⨅ p : ℕ × ℕ, if t < (y (dd p)).toNNReal then (dd p : ℝ≥0∞) else ⊤).toNNReal)

lemma measurable_Psi : Measurable Psi := by
  classical
  have mz : ∀ p : ℕ × ℕ, Measurable fun y : ℝ≥0 → ℝ => (y (dd p)).toNNReal := fun p =>
    (measurable_pi_apply _).real_toNNReal
  refine Measurable.prodMk (Measurable.of_eval fun t => ?_) (Measurable.of_eval fun t => ?_)
  · refine Measurable.ite (measurableSet_ev t) measurable_const (Measurable.ennreal_toNNReal ?_)
    exact Measurable.iInf fun p => Measurable.ite (measurableSet_lt measurable_const (mz p))
      (mz p).coe_nnreal_ennreal measurable_const
  · refine Measurable.ennreal_toNNReal (Measurable.iInf fun p => ?_)
    exact Measurable.ite (measurableSet_lt measurable_const (mz p)) measurable_const measurable_const

lemma Psi_congr {y y' : ℝ≥0 → ℝ} (h : ∀ p, y (dd p) = y' (dd p)) : Psi y = Psi y' := by
  classical
  have e : ∀ t, y ∈ ev t ↔ y' ∈ ev t := fun t => by
    simp only [ev, mem_ofPred_eq, h]
  simp only [Psi, h]
  exact Prod.ext (funext fun t => if_congr (e t) rfl rfl) rfl

lemma Psi_path {x : ℝ≥0 → ℝ≥0} (hx : Path x) : Psi (fun v => (x v : ℝ)) = (next (closure (range x)), invR x) := by
  classical
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
  swap
  · have := Lm_eq (T := fun v (_ : Unit) => x v) (ω := ()) hx t
    simpa only [Psi, Real.toNNReal_coe, Lm] using this
  simp only [Psi, Real.toNNReal_coe, mem_ev_iff hx]
  split_ifs with ht
  · exact le_antisymm (le_csInf ⟨t, ht, self_mem_Ici⟩ fun y hy => hy.2)
      (csInf_le (OrderBot.bddBelow _) ⟨ht, self_mem_Ici⟩)
  rw [next_eq hx (Or.inl ht)]
  set L := invR x t with hL
  have : (⨅ p : ℕ × ℕ, if t < x (dd p) then (x (dd p) : ℝ≥0∞) else ⊤) = (x L : ℝ≥0∞) := by
    refine le_antisymm ?_ (le_iInf fun p => ?_)
    · have hlim : Tendsto (fun n => (x (up n L) : ℝ≥0∞)) atTop (𝓝 (x L : ℝ≥0∞)) :=
        ENNReal.tendsto_coe.2 (hx.tendsto (fun n => (lt_up n L).le)
          (tendsto_of_between (fun n => (lt_up n L).le) (fun n => up_le n L)))
      refine ge_of_tendsto' hlim fun n => ?_
      refine (iInf_le _ (⌊L * 2 ^ n⌋₊ + 1, n)).trans ?_
      have : t < x (up n L) := (le_at_invR hx t).trans_lt (hx.mono (lt_up n L))
      rw [← up_eq, ite_eq_left this]
    · split_ifs with h
      · exact ENNReal.coe_le_coe.2 (hx.mono.monotone (csInf_le (OrderBot.bddBelow {u | t < x u}) h))
      · exact le_top
  rw [this, ENNReal.toNNReal_coe]

lemma exists_dyadic {u v : ℝ≥0} (huv : u < v) : ∃ p q : ℕ × ℕ, u < dd p ∧ dd p < dd q ∧ dd q < v := by
  have h2 : Tendsto (fun n => u + 2 * hh n) atTop (𝓝 (u + 2 * 0)) := tendsto_const_nhds.add (tendsto_hh.const_mul 2)
  rw [mul_zero, add_zero] at h2
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const huv).exists
  refine ⟨(⌊u * 2 ^ n⌋₊ + 1, n), (⌊up n u * 2 ^ n⌋₊ + 1, n), ?_⟩
  rw [← up_eq, ← up_eq]
  refine ⟨lt_up n u, lt_up n _, lt_of_le_of_lt ((up_le n _).trans ?_) hn⟩
  rw [two_mul, ← add_assoc]
  exact add_le_add (up_le n u) le_rfl

lemma indep_congr {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {Y Z : ℝ≥0 → Ω' → ℝ} (h : HasIndepIncrements Y Q)
    (e : ∀ v, Y v =ᵐ[Q] Z v) : HasIndepIncrements Z Q := by
  intro n t ht
  refine (h n t ht).congr fun i => ?_
  filter_upwards [e (t i.succ), e (t i.castSucc)] with ω h1 h2
  rw [h1, h2]

theorem localTime_law {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E}
    {β : ℝ} (_h0 : 0 < β) (_h1 : β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P)
    {T : ℝ≥0 → Ω' → ℝ≥0} (hT : IsStableSub β 1 (fun v ω => (T v ω : ℝ)) P') :
    IdentDistrib (fun ω => (next (F ω), path ℓ ω))
      (fun ω => (next (closure (Set.range fun v => T v ω)), fun t => invR (fun v => T v ω) t)) P P' := by
  set R : ℝ≥0 → Ω → ℝ := fun v ω => (invR (path ℓ ω) v : ℝ) with hR
  set U : ℝ≥0 → Ω' → ℝ := fun v ω => (T v ω : ℝ) with hU
  set Rm : ℝ≥0 → Ω → ℝ := fun v => (hℓ.sub.meas v).mk (R v) with hRm
  set Um : ℝ≥0 → Ω' → ℝ := fun v => (hT.meas v).mk (U v) with hUm
  have eR : ∀ v, R v =ᵐ[P] Rm v := fun v => (hℓ.sub.meas v).ae_eq_mk
  have eU : ∀ v, U v =ᵐ[P'] Um v := fun v => (hT.meas v).ae_eq_mk
  -- the law of one value
  have one : ∀ w, IdentDistrib (R w) (U w) P P' := fun w => by
    have mR := aemeasurable_invR hℓ w
    have mT : AEMeasurable (T w) P' := by
      have := (hT.meas w).real_toNNReal
      simpa only [hU, Real.toNNReal_coe] using this
    have key : IdentDistrib (fun ω => invR (path ℓ ω) w) (T w) P P' := by
      refine ⟨mR, mT, ?_⟩
      have := (Measure.isProbabilityMeasure_map_iff (μ := P) mR).2 inferInstance
      have := (Measure.isProbabilityMeasure_map_iff (μ := P') mT).2 inferInstance
      refine MoT.Pf.S02_Lap.ext_of_laplace fun s hs => ?_
      have mf : ∀ μ : Measure ℝ≥0, AEStronglyMeasurable (fun x : ℝ≥0 => Real.exp (-(s * x))) μ := fun μ =>
        (by fun_prop : Continuous fun x : ℝ≥0 => Real.exp (-(s * x))).aestronglyMeasurable
      rw [integral_map mR (mf _), integral_map mT (mf _)]
      have a := hℓ.sub.laplace w s hs.le
      have b := hT.laplace w s hs.le
      simp only [neg_mul] at a b
      rw [a, b]
    exact key.comp measurable_coe_nnreal_real
  have law : IdentDistrib (fun ω v => Rm v ω) (fun ω v => Um v ω) P P' := by
    refine MoT.Pf.S02_B3bL.identDistrib_of_increments (X := Rm) (Y := Um)
      (fun v => (hℓ.sub.meas v).measurable_mk) (fun v => (hT.meas v).measurable_mk)
      (indep_congr hℓ.sub.indep eR) (indep_congr hT.indep eU) ?_ ?_ fun a b hab => ?_
    · filter_upwards [eR 0, hℓ.sub.zero] with ω h1 h2
      rw [← h1]; exact h2
    · filter_upwards [eU 0, hT.zero] with ω h1 h2
      rw [← h1]; exact h2
    have x : IdentDistrib (fun ω => R b ω - R a ω) (fun ω => U b ω - U a ω) P P' :=
      ((hℓ.sub.stat a b hab).trans (one (b - a))).trans (hT.stat a b hab).symm
    have l : (fun ω => R b ω - R a ω) =ᵐ[P] fun ω => Rm b ω - Rm a ω := (eR b).sub (eR a)
    have r : (fun ω => U b ω - U a ω) =ᵐ[P'] fun ω => Um b ω - Um a ω := (eU b).sub (eU a)
    exact ((IdentDistrib.of_ae_eq x.aemeasurable_fst l).symm.trans x).trans
      (IdentDistrib.of_ae_eq x.aemeasurable_snd r)
  have eRd : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, R (dd p) ω = Rm (dd p) ω := ae_all_iff.2 fun p => eR (dd p)
  have eUd : ∀ᵐ ω ∂P', ∀ p : ℕ × ℕ, U (dd p) ω = Um (dd p) ω := ae_all_iff.2 fun p => eU (dd p)
  -- strictly increasing and unbounded, on the dyadic points
  set G : Set (ℝ≥0 → ℝ) := {y | (∀ p q : ℕ × ℕ, dd p < dd q → y (dd p) < y (dd q)) ∧
    ∀ n : ℕ, ∃ p : ℕ × ℕ, (n : ℝ) < y (dd p)} with hG
  have mG : MeasurableSet G := by
    have : G = (⋂ (p : ℕ × ℕ) (q : ℕ × ℕ) (_ : dd p < dd q), {y : ℝ≥0 → ℝ | y (dd p) < y (dd q)}) ∩
        ⋂ n : ℕ, ⋃ p : ℕ × ℕ, {y : ℝ≥0 → ℝ | (n : ℝ) < y (dd p)} := by
      ext y
      simp [hG]
    rw [this]
    refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun p =>
        measurableSet_lt measurable_const (measurable_pi_apply _)
  have inG : ∀ᵐ ω ∂P, (fun v => Rm v ω) ∈ G := by
    filter_upwards [ae_pathR hℓ, eRd] with ω hx he
    refine ⟨fun p q hpq => ?_, fun n => ?_⟩
    · show Rm (dd p) ω < Rm (dd q) ω
      rw [← he, ← he]
      exact NNReal.coe_lt_coe.2 (hx.mono hpq)
    obtain ⟨v, hv⟩ := (hx.unbdd.eventually_gt_atTop (n : ℝ≥0)).exists
    refine ⟨(⌊v * 2 ^ 0⌋₊ + 1, 0), ?_⟩
    show (n : ℝ) < Rm (dd (⌊v * 2 ^ 0⌋₊ + 1, 0)) ω
    rw [← he, ← up_eq]
    exact_mod_cast hv.trans (hx.mono (lt_up 0 v))
  have pathT : ∀ᵐ ω ∂P', Path fun v => T v ω := by
    filter_upwards [law.ae_mem_snd mG inG, eUd, hT.mono, hT.cadlag, hT.zero] with ω hg he hm hcad h0
    have mono : Monotone fun v => T v ω := fun a b hab => NNReal.coe_le_coe.1 (hm hab)
    refine ⟨fun u v huv => ?_, ?_, fun v => ?_, NNReal.coe_eq_zero.1 h0⟩
    · obtain ⟨p, q, a, b, c⟩ := exists_dyadic huv
      have : (T (dd p) ω : ℝ) < T (dd q) ω := by
        show U (dd p) ω < U (dd q) ω
        rw [he, he]
        exact hg.1 p q b
      exact (mono a.le).trans_lt ((NNReal.coe_lt_coe.1 this).trans_le (mono c.le))
    · refine tendsto_atTop_atTop_of_monotone mono fun b => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge b
      obtain ⟨p, hp⟩ := hg.2 n
      refine ⟨dd p, hn.trans (le_of_lt ?_)⟩
      have : (n : ℝ) < U (dd p) ω := by rwa [he]
      exact_mod_cast this
    · exact NNReal.tendsto_coe.1 (continuousWithinAt_Ioi_iff_Ici.1 (hcad.isRightContinuous v))
  have left : (fun ω => Psi fun v => Rm v ω) =ᵐ[P] fun ω => (next (F ω), path ℓ ω) := by
    filter_upwards [ae_pathR hℓ, eRd, hℓ.clock, hℓ.range] with ω hx he hc hr
    rw [Psi_congr (y' := fun v => R v ω) fun p => (he p).symm]
    refine (Psi_path hx).trans (Prod.ext ?_ (funext fun t => invR_invR hc t))
    show next (closure (range (invR (path ℓ ω)))) = next (F ω)
    rw [← hr]
  have right : (fun ω => Psi fun v => Um v ω) =ᵐ[P']
      fun ω => (next (closure (Set.range fun v => T v ω)), fun t => invR (fun v => T v ω) t) := by
    filter_upwards [pathT, eUd] with ω hx he
    rw [Psi_congr (y' := fun v => U v ω) fun p => (he p).symm]
    exact Psi_path hx
  have c := law.comp measurable_Psi
  exact ((IdentDistrib.of_ae_eq c.aemeasurable_fst left).symm.trans c).trans
    (IdentDistrib.of_ae_eq c.aemeasurable_snd right)

end MoT.Pf.S02_B6b
