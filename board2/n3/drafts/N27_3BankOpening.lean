import IGBlueprint.Lib.N27_3GateAllRegimes
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N4_6ClosedHit

/-!
# Node 27.3 — `Curve.through` Preservation of `BankView.agreesPast` & Opening Field Compatibility (`N27_3BankOpening`)

Strict standard-only helper module (zero `sorry`s) discharging the remaining
localization hypotheses of `N27_3CorridorChart`:

1. `part_part_sub`: `(c.part 0 τ).part u v = c.part (τ * u) (τ * v)` for `τ ∈ unitInterval`,
   `u, v ∈ unitInterval` (via `N1_1.part_run`).
2. `agreesPast_through_of_disjoint`: for ANY closed exit targets `E₁, E₂ : Set Sph`
   disjoint from `A.neighborhood C` and `B.neighborhood C` (in particular `outerCircle o_i.R`),
   `BankView.agreesPast C A B c₁ c₂ → BankView.agreesPast C A B (c₁.through E₁) (c₂.through E₂)`.
3. `ae_agreesPast_of_localReference_ac_uncond`: eliminates the `hthru_transfer` hypothesis from
   `N27_3CorridorChart.ae_agreesPast_of_localReference_ac`.
4. `coordField_pullAdd_eq_of_chart_match`: exact equality of two `BankView` `coordField` reads
   on `C.inside` when their composite charts and additive corrections agree on `points C.inside`
   (via `N4_6FieldCompose.pullAdd_comp` and `pullAdd_congrOn'`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 1: Exact `Curve.part` scaling and `BankView.agreesPast` through `Curve.through` -/

/-- Scaling formula for a sub-segment of a prefix `c.part 0 τ`:
`(c.part 0 τ).part u v = c.part (τ * u) (τ * v)` whenever `τ, u, v ∈ unitInterval`. -/
theorem part_part_sub' (c : Curve) {τ u v : ℝ}
    (hτ : τ ∈ unitInterval) (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) :
    (c.part 0 τ).part u v = c.part (τ * u) (τ * v) := by
  unfold Curve.part Curve.ofFun
  congr 1
  have hconv : ∀ s : unitInterval, u + (v - u) * (s : ℝ) ∈ unitInterval := fun s =>
    ⟨by nlinarith [hu.1, hv.1, s.2.1, s.2.2], by nlinarith [hu.2, hv.2, s.2.1, s.2.2]⟩
  have heq : ∀ s : unitInterval,
      (c.part 0 τ).run (u + (v - u) * (s : ℝ)) = c.run (τ * u + (τ * v - τ * u) * (s : ℝ)) := fun s => by
    rw [N1_1.part_run c hτ (hconv s)]
    congr 1; ring
  split_ifs with h1 h2
  · congr 1; ext s; exact heq s
  · exfalso; apply h2
    exact h1.congr fun s => (heq s).symm
  · exfalso; apply h1
    exact h2.congr fun s => heq s
  · rfl

/-- If `c.firstTime E = 0`, then `c.through E` is constant, hence `(c.through E).part u v`
cannot be `Simple` for `u < v` in `unitInterval`. -/
theorem firstTime_pos_of_through_simple {c : Curve} {E : Set Sph} {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hsimp : ((c.through E).part u v).Simple) :
    0 < c.firstTime E := by
  have hτ : c.firstTime E ∈ unitInterval := N15_3G1Cut.firstTime_mem c E
  refine lt_of_le_of_ne hτ.1 fun h0 => ?_
  have hconst : ∀ s ∈ unitInterval, (c.through E).run s = c.run 0 := fun s hs => by
    unfold Curve.through
    rw [N1_1.part_run c hτ hs, ← h0, zero_mul]
  have hp_eq : (c.through E).part u v = Curve.ofFun (fun _ => c.run 0) := by
    unfold Curve.part Curve.ofFun
    have hconv : ∀ s : unitInterval, u + (v - u) * (s : ℝ) ∈ unitInterval := fun s =>
      ⟨by nlinarith [hu, hv, huv, s.2.1, s.2.2], by nlinarith [hu, hv, huv, s.2.1, s.2.2]⟩
    have heq : ∀ s : unitInterval, (c.through E).run (u + (v - u) * (s : ℝ)) = c.run 0 := fun s =>
      hconst _ (hconv s)
    split_ifs with h1 h2
    · congr 1; ext s; exact heq s
    · exact absurd continuous_const h2
    · exfalso; apply h1; exact continuous_const.congr fun s => (heq s).symm
    · rfl
  have hstart : ((c.through E).part u v).run 0 = ((c.through E).part u v).run 1 := by
    change ((c.through E).part u v).start = ((c.through E).part u v).finish
    rw [N1_1J.part_start, N1_1J.part_finish, hconst u ⟨hu, huv.le.trans hv⟩, hconst v ⟨hu.trans huv.le, hv⟩]
  exact zero_ne_one (hsimp ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hstart)

/-- If `E : Set Sph` is closed and `c.run '' Icc a b` is disjoint from `E` with `a < c.firstTime E`,
then `b ≤ c.firstTime E`! (Because if `c.firstTime E < b`, then `c.firstTime E ∈ Icc a b`
gives `c.run (c.firstTime E) ∉ E`, so by `N4_6ClosedHit.first_hits`, `c` never hits `E`,
forcing `c.firstTime E = 1 ≥ b`!) -/
theorem le_firstTime_of_disjoint_Icc {c : Curve} {E : Set Sph} (hE : IsClosed E)
    {a b : ℝ} (hb1 : b ≤ 1) (ha : a ≤ c.firstTime E)
    (hdisj : Disjoint (c.run '' Icc a b) E) :
    b ≤ c.firstTime E := by
  by_contra hlt; push_neg at hlt
  have hτ_mem : c.firstTime E ∈ Icc a b := ⟨ha, hlt.le⟩
  have hnot_E : c.run (c.firstTime E) ∉ E :=
    fun hmem => Set.disjoint_left.1 hdisj ⟨c.firstTime E, hτ_mem, rfl⟩ hmem
  have hdisj_all : Disjoint c.trace E := by
    by_contra hnot
    exact hnot_E (N4_6ClosedHit.first_hits hE hnot)
  have hτ1 : c.firstTime E = 1 := by
    unfold Curve.firstTime
    have hempty : {t ∈ unitInterval | c.run t ∈ E} = ∅ := by
      ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro ht hE'; exact Set.disjoint_left.1 hdisj_all ⟨t, ht, rfl⟩ hE'
    rw [hempty, insert_empty_eq, csInf_singleton]
  linarith

/-- **Exact `Curve.through` preservation of `BankView.agreesPast`**:
For any closed exit sets `E₁, E₂ : Set Sph` disjoint from `A.neighborhood C` and
`B.neighborhood C` (in particular `outerCircle o₁.R` and `outerCircle o₂.R`),
`BankView.agreesPast C A B c₁ c₂` implies
`BankView.agreesPast C A B (c₁.through E₁) (c₂.through E₂)`! -/
theorem agreesPast_through_of_disjoint {C : Cap} {A B : BankView}
    {E₁ E₂ : Set Sph} (hE₁ : IsClosed E₁) (hE₂ : IsClosed E₂)
    (hdisj₁ : Disjoint (A.neighborhood C) E₁) (hdisj₂ : Disjoint (B.neighborhood C) E₂)
    {c₁ c₂ : Curve} (hag : BankView.agreesPast C A B c₁ c₂) :
    BankView.agreesPast C A B (c₁.through E₁) (c₂.through E₂) := by
  set τ₁ := c₁.firstTime E₁
  set τ₂ := c₂.firstTime E₂
  have hτ₁ : τ₁ ∈ unitInterval := N15_3G1Cut.firstTime_mem c₁ E₁
  have hτ₂ : τ₂ ∈ unitInterval := N15_3G1Cut.firstTime_mem c₂ E₂
  intro x hx u t r s hcl₁ hcl₂ hpeq
  have hτ₁_pos : 0 < τ₁ := firstTime_pos_of_through_simple hcl₁.1 hcl₁.2.1 hcl₁.2.2.1.le hcl₁.2.2.2.2.2.2
  have hτ₂_pos : 0 < τ₂ := firstTime_pos_of_through_simple hcl₂.1 hcl₂.2.1 hcl₂.2.2.1.le hcl₂.2.2.2.2.2.2
  have hu_I : u ∈ unitInterval := ⟨hcl₁.1, hcl₁.2.1.le.trans hcl₁.2.2.1.le⟩
  have ht_I : t ∈ unitInterval := ⟨hcl₁.1.trans hcl₁.2.1.le, hcl₁.2.2.1.le⟩
  have hr_I : r ∈ unitInterval := ⟨hcl₂.1, hcl₂.2.1.le.trans hcl₂.2.2.1.le⟩
  have hs_I : s ∈ unitInterval := ⟨hcl₂.1.trans hcl₂.2.1.le, hcl₂.2.2.1.le⟩
  -- Pull back `clear` and `piece` from `c₁.through E₁, c₂.through E₂` to `c₁, c₂`!
  have hcl₁' : A.clear C c₁ (τ₁ * u) (τ₁ * t) x := by
    refine ⟨mul_nonneg hτ₁.1 hcl₁.1, mul_lt_mul_of_pos_left hcl₁.2.1 hτ₁_pos,
      (mul_lt_mul_of_pos_left hcl₁.2.2.1 hτ₁_pos).trans_le (by linarith [hτ₁.2]), ?_, ?_, ?_, ?_⟩
    · rw [← N1_1.part_run c₁ hτ₁ ht_I]; exact hcl₁.2.2.2.1
    · rintro _ ⟨w, hw, rfl⟩
      have hw_div : w / τ₁ ∈ Icc u t := ⟨(le_div_iff₀' hτ₁_pos).2 hw.1, (div_le_iff₀' hτ₁_pos).2 hw.2⟩
      have hw_I : w / τ₁ ∈ unitInterval := ⟨hcl₁.1.trans hw_div.1, hw_div.2.trans hcl₁.2.2.1.le⟩
      have hrun : c₁.run w = (c₁.through E₁).run (w / τ₁) := by
        unfold Curve.through; rw [N1_1.part_run c₁ hτ₁ hw_I, mul_div_cancel₀ _ hτ₁_pos.ne']
      rw [hrun]; exact hcl₁.2.2.2.2.1 ⟨w / τ₁, hw_div, rfl⟩
    · rintro ⟨w, hw, hweq⟩
      have hw_div : w / τ₁ ∈ Icc 0 u := ⟨div_nonneg hw.1 hτ₁_pos.le, (div_le_iff₀' hτ₁_pos).2 hw.2⟩
      have hw_I : w / τ₁ ∈ unitInterval := ⟨hw_div.1, hw_div.2.trans hu_I.2⟩
      have hrun : c₁.run w = (c₁.through E₁).run (w / τ₁) := by
        unfold Curve.through; rw [N1_1.part_run c₁ hτ₁ hw_I, mul_div_cancel₀ _ hτ₁_pos.ne']
      exact hcl₁.2.2.2.2.2.1 ⟨w / τ₁, hw_div, hrun.symm.trans hweq⟩
    · rw [← part_part_sub' c₁ hτ₁ hu_I ht_I]; exact hcl₁.2.2.2.2.2.2
  have hcl₂' : B.clear C c₂ (τ₂ * r) (τ₂ * s) x := by
    refine ⟨mul_nonneg hτ₂.1 hcl₂.1, mul_lt_mul_of_pos_left hcl₂.2.1 hτ₂_pos,
      (mul_lt_mul_of_pos_left hcl₂.2.2.1 hτ₂_pos).trans_le (by linarith [hτ₂.2]), ?_, ?_, ?_, ?_⟩
    · rw [← N1_1.part_run c₂ hτ₂ hs_I]; exact hcl₂.2.2.2.1
    · rintro _ ⟨w, hw, rfl⟩
      have hw_div : w / τ₂ ∈ Icc r s := ⟨(le_div_iff₀' hτ₂_pos).2 hw.1, (div_le_iff₀' hτ₂_pos).2 hw.2⟩
      have hw_I : w / τ₂ ∈ unitInterval := ⟨hcl₂.1.trans hw_div.1, hw_div.2.trans hcl₂.2.2.1.le⟩
      have hrun : c₂.run w = (c₂.through E₂).run (w / τ₂) := by
        unfold Curve.through; rw [N1_1.part_run c₂ hτ₂ hw_I, mul_div_cancel₀ _ hτ₂_pos.ne']
      rw [hrun]; exact hcl₂.2.2.2.2.1 ⟨w / τ₂, hw_div, rfl⟩
    · rintro ⟨w, hw, hweq⟩
      have hw_div : w / τ₂ ∈ Icc 0 r := ⟨div_nonneg hw.1 hτ₂_pos.le, (div_le_iff₀' hτ₂_pos).2 hw.2⟩
      have hw_I : w / τ₂ ∈ unitInterval := ⟨hw_div.1, hw_div.2.trans hr_I.2⟩
      have hrun : c₂.run w = (c₂.through E₂).run (w / τ₂) := by
        unfold Curve.through; rw [N1_1.part_run c₂ hτ₂ hw_I, mul_div_cancel₀ _ hτ₂_pos.ne']
      exact hcl₂.2.2.2.2.2.1 ⟨w / τ₂, hw_div, hrun.symm.trans hweq⟩
    · rw [← part_part_sub' c₂ hτ₂ hr_I hs_I]; exact hcl₂.2.2.2.2.2.2
  have hpeq' : A.piece C c₁ (τ₁ * u) (τ₁ * t) = B.piece C c₂ (τ₂ * r) (τ₂ * s) := by
    unfold BankView.piece at hpeq ⊢
    rw [← part_part_sub' c₁ hτ₁ hu_I ht_I, ← part_part_sub' c₂ hτ₂ hr_I hs_I]
    exact hpeq
  obtain ⟨b₁, b₂, htb₁, hb₁1, hsb₂, hb₂1, hsub₁, hsub₂, hpiece_out, hnontriv⟩ :=
    hag x hx (τ₁ * u) (τ₁ * t) (τ₂ * r) (τ₂ * s) hcl₁' hcl₂' hpeq'
  -- Automatic bound `b₁ ≤ τ₁` and `b₂ ≤ τ₂` because `A.neighborhood C` / `B.neighborhood C` miss `E₁` / `E₂`!
  have hb₁_le : b₁ ≤ τ₁ :=
    le_firstTime_of_disjoint_Icc hE₁ hb₁1 (by nlinarith [hτ₁.1, hcl₁.2.2.1]) (hdisj₁.mono_left hsub₁)
  have hb₂_le : b₂ ≤ τ₂ :=
    le_firstTime_of_disjoint_Icc hE₂ hb₂1 (by nlinarith [hτ₂.1, hcl₂.2.2.1]) (hdisj₂.mono_left hsub₂)
  let b' : ℝ := b₁ / τ₁
  let e' : ℝ := b₂ / τ₂
  have htb' : t < b' := (lt_div_iff₀' hτ₁_pos).2 htb₁
  have hb'1 : b' ≤ 1 := (div_le_one hτ₁_pos).2 hb₁_le
  have hse' : s < e' := (lt_div_iff₀' hτ₂_pos).2 hsb₂
  have he'1 : e' ≤ 1 := (div_le_one hτ₂_pos).2 hb₂_le
  have hb'_I : b' ∈ unitInterval := ⟨ht_I.1.trans htb'.le, hb'1⟩
  have he'_I : e' ∈ unitInterval := ⟨hs_I.1.trans hse'.le, he'1⟩
  have hpiece₁ : A.piece C (c₁.through E₁) t b' = A.piece C c₁ (τ₁ * t) b₁ := by
    unfold BankView.piece Curve.through
    rw [part_part_sub' c₁ hτ₁ ht_I hb'_I, mul_div_cancel₀ _ hτ₁_pos.ne']
  have hpiece₂ : B.piece C (c₂.through E₂) s e' = B.piece C c₂ (τ₂ * s) b₂ := by
    unfold BankView.piece Curve.through
    rw [part_part_sub' c₂ hτ₂ hs_I he'_I, mul_div_cancel₀ _ hτ₂_pos.ne']
  refine ⟨b', e', htb', hb'1, hse', he'1, ?_, ?_, hpiece₁.trans (hpiece_out.trans hpiece₂.symm),
    hpiece₁.symm ▸ hnontriv⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hw_I : w ∈ unitInterval := ⟨ht_I.1.trans hw.1, hw.2.trans hb'1⟩
    unfold Curve.through; rw [N1_1.part_run c₁ hτ₁ hw_I]
    exact hsub₁ ⟨τ₁ * w, ⟨mul_le_mul_of_nonneg_left hw.1 hτ₁.1,
      (mul_le_mul_of_nonneg_left hw.2 hτ₁.1).trans (by rw [mul_div_cancel₀ _ hτ₁_pos.ne'])⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hw_I : w ∈ unitInterval := ⟨hs_I.1.trans hw.1, hw.2.trans he'1⟩
    unfold Curve.through; rw [N1_1.part_run c₂ hτ₂ hw_I]
    exact hsub₂ ⟨τ₂ * w, ⟨mul_le_mul_of_nonneg_left hw.1 hτ₂.1,
      (mul_le_mul_of_nonneg_left hw.2 hτ₂.1).trans (by rw [mul_div_cancel₀ _ hτ₂_pos.ne'])⟩, rfl⟩

/-- `outerCircle R = (pt '' Metric.ball (0 : ℂ) R)ᶜ` is closed in `Sph`. -/
theorem isClosed_outerCircle (R : ℝ) : IsClosed (outerCircle R) := by
  unfold outerCircle
  exact (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl

/-- Unconditional version of `N27_3CorridorChart.ae_agreesPast_of_localReference_ac`
with `hthru_transfer` discharged automatically via `agreesPast_through_of_disjoint`! -/
theorem ae_agreesPast_of_localReference_ac_uncond {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k)
    {C : Cap} {A B : BankView} {e : Side} {o₁ o₂ : Opening}
    (hC : C.valid) (hA : A.good C 0 e) (hB : B.good C 0 e)
    (hw₁ : A.w = o₁.word) (hw₂ : B.w = o₂.word)
    (hlift : ∀ x ∈ Ioo C.l C.r, ∃ l,
      Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l))
    (hmaps₁ : MapsTo (localCoord A.f) (points C.inside) (points (hCap (2 * o₁.R))))
    (hmaps₂ : MapsTo (localCoord B.f) (points C.inside) (points (hCap (2 * o₂.R))))
    (hnbhd₁ : A.neighborhood C ⊆ pt '' Metric.ball (0 : ℂ) o₁.R)
    (hnbhd₂ : B.neighborhood C ⊆ pt '' Metric.ball (0 : ℂ) o₂.R)
    (hX₁ : Ω → Curve × Fld (hCap (2 * o₁.R)))
    (hX₂ : Ω → Curve × Fld (hCap (2 * o₂.R)))
    (hX₁_m : AEMeasurable hX₁ P) (hX₂_m : AEMeasurable hX₂ P)
    (hac₁ : P.map hX₁ ≪ o₁.reference k) (hac₂ : P.map hX₂ ≪ o₂.reference k)
    (hπ₁_m : Measurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o₁.R), restrictField (hCap (2 * o₁.R)) x.2)))
    (hπ₂_m : Measurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o₂.R), restrictField (hCap (2 * o₂.R)) x.2)))
    [MeasurableSingletonClass (Curve × Fld (hCap (2 * o₁.R)))]
    [MeasurableSingletonClass (Curve × Fld (hCap (2 * o₂.R)))]
    [IsProbabilityMeasure (paired k o₁.word)]
    [IsProbabilityMeasure (paired k o₂.word)] :
    ∀ᵐ ω ∂P,
      coordField C.inside (localCoord A.f) A.a (chi k) (hX₁ ω).2 =
        coordField C.inside (localCoord B.f) B.a (chi k) (hX₂ ω).2 →
      BankView.agreesPast C A B (hX₁ ω).1 (hX₂ ω).1 :=
  ae_agreesPast_of_localReference_ac hk hC hA hB hw₁ hw₂ hlift hmaps₁ hmaps₂
    hX₁ hX₂ hX₁_m hX₂_m hac₁ hac₂ hπ₁_m hπ₂_m fun _ _ hag =>
    agreesPast_through_of_disjoint (isClosed_outerCircle o₁.R) (isClosed_outerCircle o₂.R)
      (Set.disjoint_compl_right.mono_left hnbhd₁)
      (Set.disjoint_compl_right.mono_left hnbhd₂) hag

/-! ## Section 2: Exact `BankView` `coordField` compatibility on a shared ambient field -/

/-- When two `BankView`s `A, B` on `C` pull back two `pullAdd` local fields of the SAME
ambient field `h : Fld U`, and their composite conformal maps and total additive drifts
agree on `points C.inside`, their `coordField` reads on `C.inside` are IDENTICAL! -/
theorem coordField_pullAdd_eq_of_chart_match {U V₁ V₂ W : Window}
    {f₁ f₂ g₁ g₂ : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℂ → ℝ} {σ : ℝ}
    (hf₁ : DifferentiableOn ℂ f₁ (points V₁)) (hfi₁ : InjOn f₁ (points V₁))
    (hfm₁ : MapsTo f₁ (points V₁) (points U)) (ha₁ : ContinuousOn a₁ (points V₁))
    (hg₁ : DifferentiableOn ℂ g₁ (points W)) (hgi₁ : InjOn g₁ (points W))
    (hgm₁ : MapsTo g₁ (points W) (points V₁)) (hb₁ : ContinuousOn b₁ (points W))
    (hf₂ : DifferentiableOn ℂ f₂ (points V₂)) (hfi₂ : InjOn f₂ (points V₂))
    (hfm₂ : MapsTo f₂ (points V₂) (points U)) (ha₂ : ContinuousOn a₂ (points V₂))
    (hg₂ : DifferentiableOn ℂ g₂ (points W)) (hgi₂ : InjOn g₂ (points W))
    (hgm₂ : MapsTo g₂ (points W) (points V₂)) (hb₂ : ContinuousOn b₂ (points W))
    (hcomp : EqOn (f₁ ∘ g₁) (f₂ ∘ g₂) (points W))
    (hdrift : EqOn (fun z => a₁ (g₁ z) - σ * b₁ z) (fun z => a₂ (g₂ z) - σ * b₂ z) (points W))
    (h : Fld U) :
    coordField W g₁ b₁ σ (pullAdd V₁ f₁ a₁ h) = coordField W g₂ b₂ σ (pullAdd V₂ f₂ a₂ h) := by
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp hf₁ hfi₁ hfm₁ ha₁ hg₁ hgi₁ hgm₁ (continuousOn_const.mul hb₁),
    N4_6FieldCompose.pullAdd_comp hf₂ hfi₂ hfm₂ ha₂ hg₂ hgi₂ hgm₂ (continuousOn_const.mul hb₂)]
  exact pullAdd_congrOn' hcomp (fun z hz => by
    have := hdrift hz; dsimp only [Function.comp_apply]; linarith) h

/-! ## Section 3: `oddAcross` (`n25_5`) → `Corridor.matched` (`n4_1`) boundary transfer -/

/-- If `oddAcross r g` holds (`r > 0`), then for every real point `t ∈ Ioo (-r) r`,
`g` tends to `0` along `𝓝[H] (t : ℂ)`! -/
theorem tendsto_zero_of_oddAcross {r : ℝ} {g : ℂ → ℝ} (hodd : oddAcross r g)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) :
    Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨u, hu_harm, hu_eq, hu_odd⟩ := hodd
  have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hu_t0 : u (t : ℂ) = 0 := by
    have h1 := hu_odd (t : ℂ) ht_ball
    simp only [Complex.star_def, Complex.conj_ofReal] at h1
    linarith
  have hu_cont : ContinuousAt u (t : ℂ) := (hu_harm (t : ℂ) ht_ball).1.continuousAt
  have hu_lim : Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0) :=
    hu_t0 ▸ hu_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hu_lim.congr' ?_
  have hev_ball : ∀ᶠ w in 𝓝[H] (t : ℂ), w ∈ halfDisk r := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball)] with w hwH hwB
    exact ⟨hwH, hwB⟩
  exact hev_ball.mono fun w hw => hu_eq hw

/-- **Transferring `Corridor.matched` from a 1-cut mean `M₁` to a 2-cut mean `M` via `n25_5` (`oddAcross`)**:
If on every collar `Ioo (x - r) (x + r)` around `x ∈ C.contacts`:
- the 1-cut mean `m₁` matches `w.mean k` along `C.f` with lift `C.a`,
- `m = m₁ + d` on `C.f '' (H ∩ ball x r)`, and
- `oddAcross r (fun w => d (C.f (x + w)))` holds (as supplied by `N27_3Realization.twoCut_oddAcross_bank`),
then `C.matched k w m` holds! -/
theorem corridor_matched_of_oddAcross {C : Corridor} {k : ℝ} {w : Word}
    {m m₁ d : ℂ → ℝ}
    (hcollar : ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧
      (∀ z ∈ Metric.ball (x : ℂ) r ∩ H, m (C.f z) = m₁ (C.f z) + d (C.f z)) ∧
      oddAcross r (fun u => d (C.f ((x : ℂ) + u))) ∧
      ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => m₁ (C.f z) - chi k * C.a z - w.mean k z) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    C.matched k w m := by
  intro x hx
  obtain ⟨r, hr, hadd, hodd, hlim₁⟩ := hcollar x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  have hshift_in : t - x ∈ Ioo (-r) r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlim_d0 : Tendsto (fun u => d (C.f ((x : ℂ) + u))) (𝓝[H] ((t - x : ℝ) : ℂ)) (𝓝 0) :=
    tendsto_zero_of_oddAcross hodd hshift_in
  have hmap_sub : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝[H] (t : ℂ)) (𝓝[H] ((t - x : ℝ) : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝 (t : ℂ)) (𝓝 ((t : ℂ) - (x : ℂ))) :=
        continuousAt_id.sub continuousAt_const
      simpa [Complex.ofReal_sub] using h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0 < (z - (x : ℂ)).im
      simpa using hz
  have hlim_d : Tendsto (fun z => d (C.f z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    have hcomp := hlim_d0.comp hmap_sub
    simpa [Function.comp_def, add_sub_cancel] using hcomp
  have hsum : Tendsto (fun z => (m₁ (C.f z) - chi k * C.a z - w.mean k z) + d (C.f z))
      (𝓝[H] (t : ℂ)) (𝓝 (0 + 0)) := (hlim₁ t ht).add hlim_d
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  have ht_ball : (t : ℂ) ∈ Metric.ball (x : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hshift_in
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball)] with z hzH hzB
  rw [hadd z ⟨hzB, hzH⟩]; ring

end IGBlueprint.Lib.N27_3
