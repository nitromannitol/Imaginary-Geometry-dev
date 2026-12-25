import MoT.Pf.S02_B7b
import MoT.Pf.S02_B7c
import MoT.POIH

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S02_B7

/-! ## The inverse clock -/

section Inverse

variable {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0}

lemma invR_mono (h : IsClock F ℓ) : Monotone (invR ℓ) := fun v w hvw =>
  (le_invR_iff h w _).2 ((clock_invR h v).le.trans hvw)

lemma invR_rcont (h : IsClock F ℓ) (v : ℝ≥0) : ContinuousWithinAt (invR ℓ) (Ici v) v := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw using ha.trans_le (invR_mono h hw)
  · obtain ⟨t, ht, htb⟩ := exists_between hb
    have hv : v < ℓ t := not_le.1 fun hc => absurd ((le_invR_iff h v t).2 hc) (not_le.2 ht)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hv)] with w hw
    exact (not_le.1 fun hc => absurd ((le_invR_iff h w t).1 hc) (not_le.2 hw)).trans htb

lemma tendsto_invR_left (h : IsClock F ℓ) (v : ℝ≥0) : Tendsto (invR ℓ) (𝓝[<] v) (𝓝 (invL ℓ v)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', haa, ha'⟩ := exists_between ha
    have hv : ℓ a' < v := not_le.1 fun hc => absurd ((invL_le_iff h v a').2 hc) (not_le.2 ha')
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hv)] with w hw
    exact haa.trans_le ((le_invR_iff h w a').2 (le_of_lt hw))
  · filter_upwards [self_mem_nhdsWithin] with w (hw : w < v)
    refine lt_trans (not_le.1 fun hc => ?_) hb
    have := (le_invR_iff h w _).1 hc
    rw [clock_invL h] at this
    exact absurd this (not_le.2 hw)

lemma leftLim_invR (h : IsClock F ℓ) {v : ℝ≥0} (hv : 0 < v) : Function.leftLim (invR ℓ) v = invL ℓ v := by
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  exact leftLim_eq_of_tendsto (tendsto_invR_left h v)

lemma invL_zero (h : IsClock F ℓ) : invL ℓ 0 = 0 :=
  le_antisymm ((invL_le_iff h 0 0).2 zero_le) zero_le

end Inverse

/-! ## Counts of marks as sums over gaps -/

section Count

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} {x : ℝ≥0 → E}

lemma apply_gaps (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (x : ℝ≥0 → E) {A : Set (ℝ≥0 × CadPath E × ℝ≥0)}
    (hA : MeasurableSet A) : markMeasure (gapLabels ℓ) (gapMarkC ℓ x) A =
      ∑' g : ℝ≥0 × ℝ≥0, {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧
        (ℓ g.2, (toD (piece x g.1 g.2), g.2 - g.1)) ∈ A}.indicator 1 g := by
  rw [markMeasure_apply_gaps h h0 _ hA]
  refine tsum_congr fun g => congrArg (fun s : Set (ℝ≥0 × ℝ≥0) => s.indicator (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞) g)
    (Set.ext fun g => and_congr_right fun hg => ?_)
  have h1 := (gap_iff h h0 _ _).1 hg
  have e : gapMarkC ℓ x (ℓ g.2) = (toD (piece x g.1 g.2), g.2 - g.1) := by
    rw [gapMarkC, ← h1.2.1, ← h1.2.2]
  rw [e]

lemma apply_gaps_prod (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (hx : IsCadlag x) {I : Set ℝ≥0} (hI : MeasurableSet I)
    {B : Set ((ℝ≥0 → E) × ℝ≥0)} (hB : MeasurableSet B) :
    markMeasure (gapLabels ℓ) (gapMarkC ℓ x) (I ×ˢ (Prod.map Subtype.val id ⁻¹' B)) =
      ∑' g : ℝ≥0 × ℝ≥0, {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ ℓ g.2 ∈ I ∧
        (piece x g.1 g.2, g.2 - g.1) ∈ B}.indicator 1 g := by
  rw [apply_gaps h h0 x (hI.prod ((measurable_subtype_coe.prodMap measurable_id) hB))]
  refine tsum_congr fun g => congrArg (fun s : Set (ℝ≥0 × ℝ≥0) => s.indicator (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞) g)
    (Set.ext fun g => and_congr_right fun _ => ?_)
  show _ ∧ Prod.map Subtype.val id (toD (piece x g.1 g.2), g.2 - g.1) ∈ B ↔ _
  rw [Prod.map_apply, toD_piece hx]
  rfl

variable [BorelSpace E] [CompleteSpace E]

lemma code_gaps (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F)
    (hx : ∀ t, ContinuousWithinAt x (Ioi t) t) (β : ℝ) (I : Set ℝ≥0) (B : Set ((ℝ≥0 → E) × ℝ≥0)) :
    code β I B (next F, x) = ∑' g : ℝ≥0 × ℝ≥0, {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ clk β (next F) g.2 ∈ I ∧
      (piece x g.1 g.2, g.2 - g.1) ∈ B}.indicator 1 g := by
  have hxt : ∀ t, xt x t = x t := fun t => xt_eq (hx t)
  have hmk : ∀ a b : ℝ≥0, mk x a b = piece x a b := fun a b => by
    funext u; simp only [mk, piece, hxt]
  have e : code β I B (next F, x) = ∑' n, {n | Gnew (next F) n ∧
      (clk β (next F) (next F (rr n)) ∈ I ∧ (mk x (gL (next F) n) (next F (rr n)),
        next F (rr n) - gL (next F) n) ∈ B)}.indicator (1 : ℕ → ℝ≥0∞) n := by
    simp only [code, mrk]
  rw [e, tsum_Gnew hc hu h0 fun a b => clk β (next F) b ∈ I ∧ (mk x a b, b - a) ∈ B]
  simp only [hmk]

lemma code_congr {d d' : ℝ≥0 → ℝ≥0} (h : ∀ n, d (rr n) = d' (rr n)) (β : ℝ) (I : Set ℝ≥0)
    (B : Set ((ℝ≥0 → E) × ℝ≥0)) (x : ℝ≥0 → E) : code β I B (d, x) = code β I B (d', x) := by
  simp only [code, clk, cnt, Gnew, gL, mrk, h]

/-- The counts of the data shifted to `invR ℓ s` are the counts with labels after `s`. -/
lemma count_shift {β : ℝ} (hβ : β < 1) (h : IsClock F ℓ) (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F)
    (hP : PtClock β F ℓ) (hx : IsCadlag x) {s S : ℝ≥0} (hS : S = invR ℓ s) (t : ℝ≥0)
    {B : Set ((ℝ≥0 → E) × ℝ≥0)} (hB : MeasurableSet B) :
    code β (Ioc 0 t) B (next (shiftSet F S), fun r => x (S + r) - x S) =
      markMeasure (gapLabels ℓ) (gapMarkC ℓ x) (Ioc s (s + t) ×ˢ (Prod.map Subtype.val id ⁻¹' B)) := by
  have hSF : S ∈ F := hS ▸ invR_mem h s
  have hv : ℓ S = s := by rw [hS, clock_invR h]
  have hc' : IsClosed (shiftSet F S) := hc.preimage (continuous_const.add continuous_id)
  have hu' : ¬ BddAbove (shiftSet F S) := by
    rw [not_bddAbove_iff]
    intro c
    obtain ⟨y, hy, hcy⟩ := not_bddAbove_iff.1 hu (S + c)
    have hSy : S ≤ y := le_self_add.trans hcy.le
    refine ⟨y - S, ?_, lt_tsub_iff_left.2 hcy⟩
    show S + (y - S) ∈ F
    rwa [add_tsub_cancel_of_le hSy]
  have h0' : (0 : ℝ≥0) ∈ shiftSet F S := by show S + 0 ∈ F; rwa [add_zero]
  have hx' : ∀ r, ContinuousWithinAt (fun r => x (S + r) - x S) (Ioi r) r := fun r => by
    refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    exact ContinuousWithinAt.comp (f := fun r => S + r) (hx.isRightContinuous (S + r))
      (continuous_const.add continuous_id).continuousWithinAt fun y (hy : r < y) => add_lt_add_right hy S
  have hP' := ptClock_shift hSF hP h.mono
  have hC' := isClock_shift h hS
  have hclk : ∀ b, clk β (next (shiftSet F S)) b = ℓ (S + b) - s := fun b => by
    rw [clk_next hc' hu' h0' hβ hP', hv]
  rw [code_gaps hc' hu' h0' hx', apply_gaps_prod h h0 hx measurableSet_Ioc hB]
  have hinj : Function.Injective fun g : ℝ≥0 × ℝ≥0 => (S + g.1, S + g.2) := fun a b hab => by
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (add_left_cancel hab.1) (add_left_cancel hab.2)
  symm
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun g => ?_
    have key : (S + g.1, S + g.2) ∈ {g : ℝ≥0 × ℝ≥0 | IsGap F g.1 g.2 ∧ ℓ g.2 ∈ Ioc s (s + t) ∧
          (piece x g.1 g.2, g.2 - g.1) ∈ B} ↔
        g ∈ {g : ℝ≥0 × ℝ≥0 | IsGap (shiftSet F S) g.1 g.2 ∧ clk β (next (shiftSet F S)) g.2 ∈ Ioc 0 t ∧
          (piece (fun r => x (S + r) - x S) g.1 g.2, g.2 - g.1) ∈ B} := by
      have e1 : piece (fun r => x (S + r) - x S) g.1 g.2 = piece x (S + g.1) (S + g.2) := by
        funext u
        simp only [piece, add_tsub_add_eq_tsub_left, add_assoc]
        abel
      simp only [mem_setOf_eq, shift_gap_iff, hclk, e1, add_tsub_add_eq_tsub_left, mem_Ioc, tsub_pos_iff_lt,
        tsub_le_iff_left]
    simp only [indicator_apply, key, Pi.one_apply]
  · intro g hg
    obtain ⟨hg1, hg2, -⟩ := mem_of_indicator_ne_zero hg
    have h1 := (gap_iff h h0 _ _).1 hg1
    have hS1 : S ≤ g.1 := by
      by_contra hc1
      have h2 := h.mono (not_le.1 hc1).le
      rw [hv] at h2
      have h3 : ℓ g.1 = ℓ g.2 := clock_gap_eq h hg1
      exact absurd (h3 ▸ h2) (not_le.2 hg2.1)
    have hS2 : S ≤ g.2 := hS1.trans hg1.lt.le
    exact ⟨(g.1 - S, g.2 - S), Prod.ext (add_tsub_cancel_of_le hS1) (add_tsub_cancel_of_le hS2)⟩

/-- The counts with labels up to `s` are read from the data stopped at `invR ℓ s`. -/
lemma count_stop {β : ℝ} (hβ : β < 1) (h : IsClock F ℓ) (hc : IsClosed F) (hu : ¬ BddAbove F) (h0 : (0 : ℝ≥0) ∈ F)
    (hP : PtClock β F ℓ) (hx : IsCadlag x) {s S : ℝ≥0} (hS : S = invR ℓ s) {I : Set ℝ≥0} (hI : MeasurableSet I)
    (hIs : I ⊆ Iic s) {B : Set ((ℝ≥0 → E) × ℝ≥0)} (hB : MeasurableSet B) :
    code β I B (next (F ∪ Ici S), fun r => x (min r S)) =
      markMeasure (gapLabels ℓ) (gapMarkC ℓ x) (I ×ˢ (Prod.map Subtype.val id ⁻¹' B)) := by
  have hSF : S ∈ F := hS ▸ invR_mem h s
  have hc' : IsClosed (F ∪ Ici S) := hc.union isClosed_Ici
  have hu' : ¬ BddAbove (F ∪ Ici S) := fun hb => hu (hb.mono subset_union_left)
  have h0' : (0 : ℝ≥0) ∈ F ∪ Ici S := Or.inl h0
  have hx' : ∀ r, ContinuousWithinAt (fun r => x (min r S)) (Ioi r) r := fun r => by
    rcases lt_or_ge r S with hr | hr
    · refine (hx.isRightContinuous r).congr_of_eventuallyEq ?_ (by rw [min_eq_left hr.le])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with y hy using by rw [min_eq_left (le_of_lt hy)]
    · have h0 : ContinuousWithinAt (fun _ : ℝ≥0 => x S) (Ioi r) r := continuousWithinAt_const
      exact h0.congr (fun y (hy : r < y) => congrArg x (min_eq_right (hr.trans hy.le))) (congrArg x (min_eq_right hr))
  have hgap : ∀ a b : ℝ≥0, IsGap (F ∪ Ici S) a b ↔ IsGap F a b ∧ b ≤ S := by
    intro a b
    constructor
    · intro hg
      have hbS : b ≤ S := by
        by_contra hb
        have hb' := not_le.1 hb
        rcases lt_or_ge a S with ha | ha
        · exact hg.empty S ⟨ha, hb'⟩ (Or.inl hSF)
        · obtain ⟨m, hm1, hm2⟩ := exists_between hg.lt
          exact hg.empty m ⟨hm1, hm2⟩ (Or.inr (ha.trans hm1.le))
      have hmem : ∀ y, y ≤ S → y ∈ F ∪ Ici S → y ∈ F := fun y hy h' => by
        rcases h' with h' | h'
        · exact h'
        · rwa [le_antisymm hy h']
      exact ⟨⟨hg.lt, hmem a (hg.lt.le.trans hbS) hg.left, hmem b hbS hg.right,
        fun y hy hyF => hg.empty y hy (Or.inl hyF)⟩, hbS⟩
    · rintro ⟨hg, hbS⟩
      refine ⟨hg.lt, Or.inl hg.left, Or.inl hg.right, fun y hy hyF => ?_⟩
      rcases hyF with hyF | hyF
      · exact hg.empty y hy hyF
      · exact absurd (lt_of_lt_of_le hy.2 hbS) (not_lt.2 hyF)
  have hclk : ∀ b ≤ S, clk β (next (F ∪ Ici S)) b = ℓ b := by
    intro b hb
    have hcnt : ∀ δ : ℝ, 0 < δ → cnt (next (F ∪ Ici S)) δ b = cnt (next F) δ b := by
      intro δ hδ
      rw [cnt_next hc' hu' h0' hδ, cnt_next hc hu h0 hδ]
      have : gapCount (F ∪ Ici S) δ b = gapCount F δ b := by
        unfold gapCount
        congr 1
        ext g
        simp only [mem_setOf_eq, hgap]
        exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, h'.2.1.trans hb⟩, h'.2⟩⟩
      rw [this]
    rw [← clk_next hc hu h0 hβ hP b]
    unfold clk
    congr 2
    funext k
    rw [hcnt _ (by positivity)]
  rw [code_gaps hc' hu' h0' hx', apply_gaps_prod h h0 hx hI hB]
  refine tsum_congr fun g => congrArg (fun s : Set (ℝ≥0 × ℝ≥0) => s.indicator (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞) g)
    (Set.ext fun g => ?_)
  have epc : g.1 < g.2 → g.2 ≤ S → piece (fun r => x (min r S)) g.1 g.2 = piece x g.1 g.2 := by
    intro h1 h2
    funext u
    have h3 : g.1 + min u (g.2 - g.1) ≤ S :=
      (add_le_add_right (min_le_right _ _) _).trans ((add_tsub_cancel_of_le h1.le).le.trans h2)
    simp only [piece, min_eq_left h3, min_eq_left (h1.le.trans h2)]
  simp only [mem_setOf_eq, hgap]
  constructor
  · rintro ⟨⟨hg, hbS⟩, hI', hm⟩
    rw [hclk _ hbS] at hI'
    rw [epc hg.lt hbS] at hm
    exact ⟨hg, hI', hm⟩
  · rintro ⟨hg, hI', hm⟩
    have hbS : g.2 ≤ S := hS ▸ (le_invR_iff h s _).2 (hIs hI')
    refine ⟨⟨hg, hbS⟩, ?_, ?_⟩
    · rwa [hclk _ hbS]
    · rwa [epc hg.lt hbS]

end Count

/-! ## The inverse clock at a fixed label -/

section Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
variable {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

lemma integral_exp_inv [NormedSpace ℝ E] (hℓ : IsLocalTime 𝓕 F X β ℓ P) (v : ℝ≥0) :
    ∫ ω, Real.exp (-(invR (path ℓ ω) v : ℝ)) ∂P = Real.exp (-(v : ℝ)) := by
  have h := hℓ.sub.laplace v 1 zero_le_one
  simpa using h

/-- No jump of the subordinator at a fixed label. -/
lemma ae_invL_eq_invR [IsProbabilityMeasure P] [NormedSpace ℝ E] (hℓ : IsLocalTime 𝓕 F X β ℓ P) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, invL (path ℓ ω) s = invR (path ℓ ω) s := by
  have hclock : ∀ᵐ ω ∂P, IsClock (F ω) (path ℓ ω) := hℓ.clock
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs
  · filter_upwards [hclock, hℓ.sub.zero] with ω h1 h2
    rw [invL_zero h1]
    exact (NNReal.coe_eq_zero.1 h2).symm
  set v : ℕ → ℝ≥0 := fun n => s - s / (n + 2) with hv
  have hvlt : ∀ n, v n < s := fun n => by
    refine tsub_lt_self hs (div_pos hs ?_)
    positivity
  have hvlim : Tendsto v atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ => s / ((n : ℝ≥0) + 2)) atTop (𝓝 0) := by
      have h2 := (tendsto_const_div_atTop_nhds_zero_nat s).comp (tendsto_add_atTop_nat 2)
      refine h2.congr fun n => ?_
      simp
    have h3 := (tendsto_const_nhds (x := s)).sub h1
    rwa [tsub_zero] at h3
  have hvlim' : Tendsto v atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hvlim, Eventually.of_forall hvlt⟩
  have hR : ∀ w, AEMeasurable (fun ω => (invR (path ℓ ω) w : ℝ)) P := fun w => hℓ.sub.meas w
  have hexp : ∀ w, AEStronglyMeasurable (fun ω => Real.exp (-(invR (path ℓ ω) w : ℝ))) P := fun w =>
    (Real.measurable_exp.comp_aemeasurable (hR w).neg).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Real.exp (-(invR (path ℓ ω) (v n) : ℝ))) atTop
      (𝓝 (Real.exp (-(invL (path ℓ ω) s : ℝ)))) := by
    filter_upwards [hclock] with ω h1
    exact (Real.continuous_exp.tendsto _).comp
      ((NNReal.tendsto_coe.2 ((tendsto_invR_left h1 s).comp hvlim')).neg)
  have hbound : ∀ (w : ℝ≥0) (ω : Ω), ‖Real.exp (-(invR (path ℓ ω) w : ℝ))‖ ≤ 1 := fun w ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (NNReal.coe_nonneg _))
  have hLm : AEStronglyMeasurable (fun ω => Real.exp (-(invL (path ℓ ω) s : ℝ))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => hexp (v n)) hlim
  have hL : ∫ ω, Real.exp (-(invL (path ℓ ω) s : ℝ)) ∂P = Real.exp (-(s : ℝ)) := by
    have h1 : Tendsto (fun n => ∫ ω, Real.exp (-(invR (path ℓ ω) (v n) : ℝ)) ∂P) atTop
        (𝓝 (∫ ω, Real.exp (-(invL (path ℓ ω) s : ℝ)) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => hexp (v n)) (integrable_const _)
        (fun n => Eventually.of_forall (hbound (v n))) hlim
    have h2 : Tendsto (fun n => ∫ ω, Real.exp (-(invR (path ℓ ω) (v n) : ℝ)) ∂P) atTop
        (𝓝 (Real.exp (-(s : ℝ)))) := by
      simp only [integral_exp_inv hℓ]
      exact (Real.continuous_exp.tendsto _).comp ((NNReal.tendsto_coe.2 hvlim).neg)
    exact tendsto_nhds_unique h1 h2
  have iL : Integrable (fun ω => Real.exp (-(invL (path ℓ ω) s : ℝ))) P := by
    refine Integrable.of_bound hLm 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (NNReal.coe_nonneg _))
  have iR : Integrable (fun ω => Real.exp (-(invR (path ℓ ω) s : ℝ))) P :=
    Integrable.of_bound (hexp s) 1 (Eventually.of_forall (hbound s))
  have hnn : 0 ≤ᵐ[P] fun ω => Real.exp (-(invL (path ℓ ω) s : ℝ)) - Real.exp (-(invR (path ℓ ω) s : ℝ)) := by
    filter_upwards [hclock] with ω h1
    exact sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 (invL_le_invR h1 s))))
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn (iL.sub iR)).1
    (by rw [integral_sub iL iR, hL, integral_exp_inv hℓ, sub_self])
  filter_upwards [h0] with ω h1
  have h2 := Real.exp_injective (sub_eq_zero.1 h1)
  exact NNReal.coe_injective (neg_injective h2)

/-- A good realisation, for the label `s`. -/
structure Good (F : Ω → Set ℝ≥0) (X : ℝ≥0 → Ω → E) (β : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : Prop where
  clock : IsClock (F ω) (path ℓ ω)
  closed : IsClosed (F ω)
  zero : (0 : ℝ≥0) ∈ F ω
  unbdd : ¬ BddAbove (F ω)
  pt : PtClock β (F ω) (path ℓ ω)
  cadlag : IsCadlag (path X ω)
  eq : invL (path ℓ ω) s = invR (path ℓ ω) s

lemma ae_good [IsProbabilityMeasure P] [NormedSpace ℝ E] (h : IsRegen 𝓕 F X P) (h1 : β < 1)
    (hℓ : IsLocalTime 𝓕 F X β ℓ P) (s : ℝ≥0) : ∀ᵐ ω ∂P, Good F X β ℓ s ω := by
  filter_upwards [hℓ.clock, h.closed, h.zero_mem, h.unbdd, hℓ.gaps h1, h.cadlag, ae_invL_eq_invR hℓ s]
    with ω a b c d e f g
  exact ⟨a, b, c, d, ptClock_of_gapClock e, f, g⟩

variable (P F X β ℓ) in
def bad (s : ℝ≥0) : Set Ω := toMeasurable P {ω | ¬ Good F X β ℓ s ω}

variable (P F X β ℓ) in
open Classical in
/-- The inverse clock at `s`, put to `0` on a null set to be a stopping time. -/
def stp (s : ℝ≥0) (ω : Ω) : ℝ≥0 := if ω ∈ bad P F X β ℓ s then 0 else invL (path ℓ ω) s

lemma good_of_not_mem {s : ℝ≥0} {ω : Ω} (h : ω ∉ bad P F X β ℓ s) : Good F X β ℓ s ω :=
  by_contra fun hc => h (subset_toMeasurable _ _ hc)

lemma stp_eq {s : ℝ≥0} {ω : Ω} (h : ω ∉ bad P F X β ℓ s) : stp P F X β ℓ s ω = invR (path ℓ ω) s := by
  rw [stp, if_neg h, (good_of_not_mem h).eq]

lemma ae_not_bad [IsProbabilityMeasure P] [NormedSpace ℝ E] (h : IsRegen 𝓕 F X P) (h1 : β < 1)
    (hℓ : IsLocalTime 𝓕 F X β ℓ P) (s : ℝ≥0) : P (bad P F X β ℓ s) = 0 := by
  rw [bad, measure_toMeasurable]
  exact ae_iff.1 (ae_good h h1 hℓ s)

lemma isStopping [IsProbabilityMeasure P] [NormedSpace ℝ E] (h : IsRegen 𝓕 F X P) (h1 : β < 1)
    (hℓ : IsLocalTime 𝓕 F X β ℓ P) (s : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => (stp P F X β ℓ s ω : WithTop ℝ≥0) := by
  intro t
  have h0 : MeasurableSet[𝓕 t] (bad P F X β ℓ s) :=
    𝓕.mono zero_le _ (h.null _ (measurableSet_toMeasurable _ _) (ae_not_bad h h1 hℓ s))
  have e : {ω | (stp P F X β ℓ s ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
      bad P F X β ℓ s ∪ ((bad P F X β ℓ s)ᶜ ∩ {ω | s ≤ ℓ t ω}) := by
    ext ω
    simp only [mem_setOf_eq, WithTop.coe_le_coe, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hω : ω ∈ bad P F X β ℓ s
    · simp [stp, hω]
    · rw [stp, if_neg hω]
      simp only [hω, false_or, not_false_eq_true, true_and]
      exact invL_le_iff (good_of_not_mem hω).clock s t
  rw [e]
  exact h0.union (h0.compl.inter (measurableSet_le measurable_const (hℓ.adapted t)))

/-- An event which is almost surely an event of `𝓕 i` is one. -/
lemma meas_of_ae (h : IsRegen 𝓕 F X P) {i : ℝ≥0} {S A : Set Ω} (hS : MeasurableSet S) (hA : MeasurableSet[𝓕 i] A)
    (e : S =ᵐ[P] A) : MeasurableSet[𝓕 i] S := by
  have hA' : MeasurableSet A := 𝓕.le i _ hA
  have h1 : MeasurableSet[𝓕 i] (S \ A) :=
    𝓕.mono zero_le _ (h.null _ (hS.diff hA') (ae_le_set.1 e.le))
  have h2 : MeasurableSet[𝓕 i] (A \ S) :=
    𝓕.mono zero_le _ (h.null _ (hA'.diff hS) (ae_le_set.1 e.symm.le))
  have e' : S = (A ∪ (S \ A)) \ (A \ S) := by
    ext ω; simp only [Set.mem_sdiff, mem_union]; tauto
  rw [e']
  exact (hA.union h1).diff h2

lemma measurable_of_le (m : MeasurableSpace Ω) {f : Ω → ℝ≥0} (h : ∀ c, MeasurableSet[m] (f ⁻¹' Iic c)) :
    Measurable[m] f := by
  letI := m
  exact measurable_of_Iic h

/-- A process evaluated at countably many times up to `i` is jointly measurable. -/
lemma measurable_nat_eval {Ω' : Type*} [MeasurableSpace Ω'] {E' : Type*} [MeasurableSpace E'] {u : ℝ≥0 → Ω' → E'}
    (i : ℝ≥0) (hu : ∀ t ≤ i, Measurable (u t)) (g : ℕ → ℝ≥0) (hg : ∀ j, g j ≤ i) :
    Measurable fun q : ℕ × Ω' => u (g q.1) q.2 :=
  measurable_from_prod_countable_right fun j => hu (g j) (hg j)

/-- A right continuous process whose values up to `i` are measurable is jointly measurable up to `i`. -/
lemma measurable_prod_Iic {Ω' : Type*} [MeasurableSpace Ω'] {E' : Type*} [TopologicalSpace E']
    [TopologicalSpace.PseudoMetrizableSpace E'] [MeasurableSpace E'] [BorelSpace E'] {u : ℝ≥0 → Ω' → E'} (i : ℝ≥0)
    (hu : ∀ t ≤ i, Measurable (u t)) (hr : ∀ ω t, ContinuousWithinAt (fun s => u s ω) (Ici t) t) :
    Measurable fun p : Iic i × Ω' => u p.1 p.2 := by
  have hstep : ∀ k : ℕ, Measurable fun p : Iic i × Ω' => u (min (upd k p.1) i) p.2 := by
    intro k
    have h2 : Measurable fun p : Iic i × Ω' => (⌊(p.1 : ℝ≥0) * 2 ^ k⌋₊, p.2) :=
      (Nat.measurable_floor.comp ((measurable_subtype_coe.comp measurable_fst).mul_const _)).prodMk measurable_snd
    have h3 := (measurable_nat_eval i hu (fun j => min (((j : ℝ≥0) + 1) / 2 ^ k) i) fun j => min_le_right _ _).comp h2
    have e : (fun p : Iic i × Ω' => u (min (upd k p.1) i) p.2) =
        fun p => u (min (((⌊(p.1 : ℝ≥0) * 2 ^ k⌋₊ : ℝ≥0) + 1) / 2 ^ k) i) p.2 := by
      simp only [upd]
    rw [e]
    exact h3
  refine measurable_of_tendsto_metrizable hstep (tendsto_pi_nhds.2 fun p => ?_)
  have hp : (p.1 : ℝ≥0) ≤ i := p.1.2
  have h1 : Tendsto (fun k => min (upd k p.1) i) atTop (𝓝[≥] (p.1 : ℝ≥0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => le_min (lt_upd k _).le hp⟩
    have h2 := (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_upd (p.1 : ℝ≥0))).min (tendsto_const_nhds (x := i))
    rwa [min_eq_left hp] at h2
  exact (hr p.2 p.1).tendsto.comp h1

/-- A right continuous adapted process is progressive. -/
lemma progressive {E' : Type*} [TopologicalSpace E'] [TopologicalSpace.PseudoMetrizableSpace E']
    [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E'] {u : ℝ≥0 → Ω → E'}
    (hu : ∀ t, Measurable[𝓕 t] (u t)) (hr : ∀ ω t, ContinuousWithinAt (fun s => u s ω) (Ici t) t) :
    IsStronglyProgressive 𝓕 u := by
  intro i
  refine Measurable.stronglyMeasurable ?_
  letI : MeasurableSpace Ω := 𝓕 i
  exact measurable_prod_Iic i (fun t ht => (hu t).mono (𝓕.mono ht) le_rfl) hr

lemma next_union {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F) {S : ℝ≥0} (hS : S ∈ F) (r : ℝ≥0) :
    next (F ∪ Ici S) r = if r < S then next F r else r := by
  have hu' : ¬ BddAbove (F ∪ Ici S) := fun hb => hu (hb.mono subset_union_left)
  have hc' : IsClosed (F ∪ Ici S) := hc.union isClosed_Ici
  split_ifs with h
  · have h1 := next_spec hc hu r
    have h2 := next_spec hc' hu' r
    refine le_antisymm (next_le (Or.inl h1.1) h1.2) ?_
    rcases h2.1 with h3 | h3
    · exact next_le h3 h2.2
    · exact (next_le hS h.le).trans h3
  · exact le_antisymm (next_le (Or.inr (not_lt.1 h)) le_rfl) (next_spec hc' hu' r).2

/-- The data up to the inverse clock at `s` are measurable for the σ-algebra of that stopping time. -/
lemma stopped_data [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (h : IsRegen 𝓕 F X P) (h1 : β < 1) (hℓ : IsLocalTime 𝓕 F X β ℓ P) (s : ℝ≥0) :
    ∃ D : Ω → (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E), Measurable[(isStopping h h1 hℓ s).measurableSpace] D ∧
      ∀ᵐ ω ∂P, (∀ n, (D ω).1 (rr n) = next (F ω ∪ Ici (stp P F X β ℓ s ω)) (rr n)) ∧
        (D ω).2 = fun r => X (min r (stp P F X β ℓ s ω)) ω := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set hS := isStopping h h1 hℓ s with hhS
  set S := stp P F X β ℓ s with hSdef
  have hSle : ∀ t, MeasurableSet[𝓕 t] {ω | S ω ≤ t} := fun t => by
    simpa only [WithTop.coe_le_coe] using hS t
  have hmS : ∀ A : Set Ω, (∀ i, MeasurableSet[𝓕 i] (A ∩ {ω | S ω ≤ i})) →
      MeasurableSet[hS.measurableSpace] A := by
    intro A hA
    refine (hS.measurableSet A).2 ⟨?_, fun i => by simpa only [WithTop.coe_le_coe] using hA i⟩
    have e : A = ⋃ n : ℕ, A ∩ {ω | S ω ≤ (n : ℝ≥0)} := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, exists_and_left, iff_self_and]
      exact fun _ => exists_nat_ge (S ω)
    rw [e]
    exact .iUnion fun n => (le_iSup (fun t => 𝓕 t) (n : ℝ≥0)) _ (hA _)
  have hSm : Measurable[hS.measurableSpace] S := by
    refine measurable_of_le hS.measurableSpace fun c => hmS _ fun i => ?_
    have e : S ⁻¹' Iic c ∩ {ω | S ω ≤ i} = {ω | S ω ≤ min c i} := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_setOf_eq, le_min_iff]
    rw [e]
    exact 𝓕.mono (min_le_right _ _) _ (hSle _)
  -- observation of the set
  have hobs : ∀ r z : ℝ≥0, ∃ A, MeasurableSet[𝓕 z] A ∧
      ∀ᵐ ω ∂P, (ω ∈ A ↔ r ≤ z ∧ (F ω ∩ Icc r z).Nonempty) := by
    intro r z
    by_cases hrz : r ≤ z
    · obtain ⟨A, hA, e⟩ := h.observed r z hrz
      refine ⟨A, hA, ?_⟩
      filter_upwards [e.mem_iff] with ω hω
      simp only [hrz, true_and, hω]
    · exact ⟨∅, @MeasurableSet.empty _ (𝓕 z), Eventually.of_forall fun ω => by simp [hrz]⟩
  choose A hAm hAe using hobs
  set dt : ℝ≥0 → Ω → ℝ≥0 := fun r ω =>
    (⨅ n : ℕ, (A r (rr n)).indicator (fun _ => (rr n : ℝ≥0∞)) ω + (A r (rr n))ᶜ.indicator (fun _ => ∞) ω).toNNReal
    with hdt
  have hdtm : ∀ r, Measurable (dt r) := fun r => by
    refine Measurable.ennreal_toNNReal (Measurable.iInf fun n => ?_)
    have hA : MeasurableSet (A r (rr n)) := 𝓕.le _ _ (hAm r (rr n))
    exact (measurable_const.indicator hA).add (measurable_const.indicator hA.compl)
  have hgood : ∀ᵐ ω ∂P, ω ∉ bad P F X β ℓ s := measure_eq_zero_iff_ae_notMem.1 (ae_not_bad h h1 hℓ s)
  have hdt_eq : ∀ r, ∀ᵐ ω ∂P, dt r ω = next (F ω) r := by
    intro r
    filter_upwards [ae_all_iff.2 fun n => hAe r (rr n), hgood] with ω hA hω
    have G := good_of_not_mem hω
    have hn := next_spec G.closed G.unbdd r
    have hiff : ∀ z, r ≤ z → ((F ω ∩ Icc r z).Nonempty ↔ next (F ω) r ≤ z) := fun z _ =>
      ⟨fun ⟨y, hy, hy1, hy2⟩ => (next_le hy hy1).trans hy2, fun hz => ⟨_, hn.1, hn.2, hz⟩⟩
    have e : (⨅ n : ℕ, (A r (rr n)).indicator (fun _ => (rr n : ℝ≥0∞)) ω +
        (A r (rr n))ᶜ.indicator (fun _ => ∞) ω) = (next (F ω) r : ℝ≥0∞) := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => ?_) (le_iInf fun n => ?_)
      · obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
        obtain ⟨n, hn1, hn2⟩ := exists_rr (ENNReal.coe_lt_coe.1 hc1)
        have hr : r ≤ rr n := hn.2.trans hn1.le
        have hm : ω ∈ A r (rr n) := (hA n).2 ⟨hr, (hiff _ hr).2 hn1.le⟩
        refine iInf_le_of_le n ?_
        rw [indicator_of_mem hm, indicator_of_notMem (by simpa using hm), add_zero]
        exact (ENNReal.coe_le_coe.2 hn2.le).trans hc2.le
      · by_cases hm : ω ∈ A r (rr n)
        · obtain ⟨hr, hne⟩ := (hA n).1 hm
          rw [indicator_of_mem hm, indicator_of_notMem (by simpa using hm), add_zero]
          exact ENNReal.coe_le_coe.2 ((hiff _ hr).1 hne)
        · rw [indicator_of_mem (show ω ∈ (A r (rr n))ᶜ from hm), add_top]
          exact le_top
    simp only [hdt, e, ENNReal.toNNReal_coe]
  set d : Ω → ℝ≥0 → ℝ≥0 := fun ω r => if r ∈ range rr then (if r < S ω then dt r ω else r) else 0 with hd
  have hdm : ∀ r, Measurable[hS.measurableSpace] fun ω => d ω r := by
    intro r
    by_cases hr : r ∈ range rr
    swap
    · simp only [hd, hr, if_false]; exact measurable_const
    refine measurable_of_le hS.measurableSpace fun c => ?_
    have e : (fun ω => d ω r) ⁻¹' Iic c =
        (S ⁻¹' Ioi r ∩ {ω | dt r ω ≤ c}) ∪ (S ⁻¹' Iic r ∩ {_ω | r ≤ c}) := by
      ext ω
      simp only [hd, hr, if_true, mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ioi, mem_setOf_eq]
      split_ifs with hlt
      · simp [hlt, not_le.2 hlt]
      · simp [hlt, not_lt.1 hlt]
    rw [e]
    refine MeasurableSet.union (hmS _ fun i => ?_) ((hSm measurableSet_Iic).inter (MeasurableSet.const _))
    have hSm' : Measurable S := hSm.mono (fun B hB => by
      have := ((hS.measurableSet B).1 hB).1
      exact (iSup_le fun t => 𝓕.le t : (⨆ t, 𝓕 t) ≤ mΩ) _ this) le_rfl
    have hW : MeasurableSet[𝓕 i] (S ⁻¹' Ioi r ∩ {ω | S ω ≤ i}) := by
      rcases le_or_gt r i with hri | hri
      · have e2 : S ⁻¹' Ioi r ∩ {ω | S ω ≤ i} = {ω | S ω ≤ r}ᶜ ∩ {ω | S ω ≤ i} := by
          ext ω; simp
        rw [e2]
        exact (𝓕.mono hri _ (hSle r)).compl.inter (hSle i)
      · have e2 : S ⁻¹' Ioi r ∩ {ω | S ω ≤ i} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
          exact absurd (lt_of_lt_of_le hω.1 hω.2) (not_lt.2 hri.le)
        rw [e2]; exact @MeasurableSet.empty _ (𝓕 i)
    have e3 : S ⁻¹' Ioi r ∩ {ω | dt r ω ≤ c} ∩ {ω | S ω ≤ i} =
        (S ⁻¹' Ioi r ∩ {ω | S ω ≤ i}) ∩ {ω | dt r ω ≤ c} := inter_right_comm _ _ _
    rw [e3]
    refine meas_of_ae h (A := (S ⁻¹' Ioi r ∩ {ω | S ω ≤ i}) ∩ A r (min c i))
      (((hSm' measurableSet_Ioi).inter (hSm' measurableSet_Iic)).inter
        (measurableSet_le (hdtm r) measurable_const))
      (hW.inter (𝓕.mono (min_le_right _ _) _ (hAm r _))) ?_
    refine eventuallyEq_set.2 ?_
    filter_upwards [hdt_eq r, hAe r (min c i), hgood] with ω e1 e2 hω
    have G := good_of_not_mem hω
    have hSF : S ω ∈ F ω := by rw [hSdef, stp_eq hω]; exact invR_mem G.clock s
    refine and_congr_right fun hW' => ?_
    have hrS : r < S ω := hW'.1
    have hSi : S ω ≤ i := hW'.2
    have hn := next_spec G.closed G.unbdd r
    have hnS : next (F ω) r ≤ S ω := next_le hSF hrS.le
    show dt r ω ≤ c ↔ ω ∈ A r (min c i)
    rw [e1, e2]
    constructor
    · intro hc
      have hm : next (F ω) r ≤ min c i := le_min hc (hnS.trans hSi)
      exact ⟨hn.2.trans hm, _, hn.1, hn.2, hm⟩
    · rintro ⟨-, y, hy, hy1, hy2⟩
      exact (next_le hy hy1).trans (hy2.trans (min_le_left _ _))
  -- the stopped path
  classical
  set Y : ℝ≥0 → Ω → E := fun t ω => if ω ∈ bad P F X β ℓ s then 0 else X t ω with hY
  have hYm : ∀ t, Measurable[𝓕 t] (Y t) := fun t =>
    Measurable.ite (𝓕.mono zero_le _ (h.null _ (measurableSet_toMeasurable _ _) (ae_not_bad h h1 hℓ s)))
      measurable_const (h.adapted t)
  have hYr : ∀ ω t, ContinuousWithinAt (fun r => Y r ω) (Ici t) t := by
    intro ω t
    by_cases hω : ω ∈ bad P F X β ℓ s
    · simp only [hY, hω, if_true]; exact continuousWithinAt_const
    · simp only [hY, hω, if_false]
      exact continuousWithinAt_Ioi_iff_Ici.1 ((good_of_not_mem hω).cadlag.isRightContinuous t)
  have hYp := progressive hYm hYr
  have hxm : ∀ t, Measurable[hS.measurableSpace] fun ω => Y (min t (S ω)) ω := by
    intro t
    have hτ := hS.min_const t
    have h2 := (measurable_stoppedValue hYp hτ).mono
      (hτ.measurableSpace_mono hS fun ω => min_le_left _ _) le_rfl
    have e : stoppedValue Y (fun ω => min (S ω : WithTop ℝ≥0) t) = fun ω => Y (min t (S ω)) ω := by
      funext ω
      rw [stoppedValue, ← WithTop.coe_min, min_comm]
      rfl
    rwa [e] at h2
  refine ⟨fun ω => (d ω, fun t => Y (min t (S ω)) ω),
    (@measurable_pi_lambda _ _ _ hS.measurableSpace _ _ hdm).prodMk
      (@measurable_pi_lambda _ _ _ hS.measurableSpace _ _ hxm), ?_⟩
  filter_upwards [ae_all_iff.2 fun n => hdt_eq (rr n), hgood] with ω e hω
  have G := good_of_not_mem hω
  have hSF : S ω ∈ F ω := by rw [hSdef, stp_eq hω]; exact invR_mem G.clock s
  refine ⟨fun n => ?_, funext fun t => ?_⟩
  · show _ = next (F ω ∪ Ici (S ω)) (rr n)
    simp only [hd, mem_range_self, if_true, next_union G.closed G.unbdd hSF, e n]
  · show _ = X (min t (S ω)) ω
    simp only [hY, hω, if_false]

end Probability

/-! ## Lemma 2.2 -/

section Main

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The evaluation of a càdlàg path is jointly measurable. -/
theorem measurable_cadEval [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] :
    Measurable fun q : CadPath E × ℝ≥0 => q.1.1 q.2 := by
  have hm : ∀ k, Measurable fun q : CadPath E × ℝ≥0 => q.1.1 (upd k q.2) := by
    intro k
    have h1 : Measurable fun p : ℕ × CadPath E => p.2.1 (((p.1 : ℝ≥0) + 1) / 2 ^ k) :=
      measurable_from_prod_countable_right fun j =>
        (measurable_pi_apply (((j : ℝ≥0) + 1) / 2 ^ k)).comp measurable_subtype_coe
    exact h1.comp ((Nat.measurable_floor.comp (measurable_snd.mul_const _)).prodMk measurable_fst)
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun q => ?_)
  exact (q.1.2.isRightContinuous q.2).tendsto.comp (tendsto_upd q.2)

/-- The marks which are kept in the `j`-th finiteness class. -/
def bigB (E : Type*) [NormedAddCommGroup E] (j : ℕ) : Set (CadPath E × ℝ≥0) :=
  {q | q.2 = 0 ∨ ((j : ℝ≥0) + 1)⁻¹ < q.2 ∨ ∃ u, (((j : ℝ≥0) + 1)⁻¹ : ℝ) < ‖q.1.1 u‖}

lemma measurableSet_bigB [BorelSpace E] (j : ℕ) : MeasurableSet (bigB E j) := by
  have e : bigB E j = {q : CadPath E × ℝ≥0 | q.2 = 0} ∪ ({q | ((j : ℝ≥0) + 1)⁻¹ < q.2} ∪
      ⋃ n, {q : CadPath E × ℝ≥0 | (((j : ℝ≥0) + 1)⁻¹ : ℝ) < ‖q.1.1 (rr n)‖}) := by
    ext q
    simp only [bigB, mem_setOf_eq, mem_union, mem_iUnion]
    refine or_congr_right (or_congr_right ⟨fun ⟨u, hu⟩ => ?_, fun ⟨n, hn⟩ => ⟨_, hn⟩⟩)
    have h1 := (q.1.2.isRightContinuous u).norm.tendsto.eventually (lt_mem_nhds hu)
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    obtain ⟨n, hn1, hn2⟩ := exists_rr hb
    exact ⟨n, hsub ⟨hn1, hn2⟩⟩
  rw [e]
  refine (measurableSet_eq_fun measurable_snd measurable_const).union
    ((measurableSet_lt measurable_const measurable_snd).union (.iUnion fun n => ?_))
  exact measurableSet_lt measurable_const
    (((measurable_pi_apply (rr n)).comp measurable_subtype_coe).comp measurable_fst).norm

lemma monotone_bigB : Monotone (bigB E) := by
  intro j k hjk q hq
  have h1 : ((k : ℝ≥0) + 1)⁻¹ ≤ ((j : ℝ≥0) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (add_le_add (Nat.cast_le.2 hjk) le_rfl)
  rcases hq with h | h | ⟨u, hu⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (h1.trans_lt h))
  · refine Or.inr (Or.inr ⟨u, lt_of_le_of_lt ?_ hu⟩)
    exact_mod_cast h1

lemma iUnion_bigB : ⋃ j, bigB E j = univ := by
  refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ q.2) with h | h
  · exact ⟨0, Or.inl h.symm⟩
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (K := ℝ≥0) h
    exact ⟨j, Or.inr (Or.inl (by rwa [one_div] at hj))⟩

/-- A measurable set of marks is the trace of a measurable set of pairs of a function and a time. -/
lemma exists_trace {A : Set (CadPath E × ℝ≥0)} (hA : MeasurableSet A) :
    ∃ B : Set ((ℝ≥0 → E) × ℝ≥0), MeasurableSet B ∧ A = Prod.map Subtype.val id ⁻¹' B := by
  have e : (Prod.instMeasurableSpace : MeasurableSpace (CadPath E × ℝ≥0)) = MeasurableSpace.comap
      (Prod.map Subtype.val id) (Prod.instMeasurableSpace : MeasurableSpace ((ℝ≥0 → E) × ℝ≥0)) := by
    simp only [Prod.instMeasurableSpace, MeasurableSpace.prod, Subtype.instMeasurableSpace, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp]
    rfl
  obtain ⟨B, hB, h⟩ : MeasurableSet[MeasurableSpace.comap (Prod.map Subtype.val id)
      (Prod.instMeasurableSpace : MeasurableSpace ((ℝ≥0 → E) × ℝ≥0))] A := by
    rw [← e]; exact hA
  exact ⟨B, hB, h.symm⟩

/-- **2.B7, Lemma 2.2 with jumps.** For `β < 1` the points `(label, increment path with its end value, lifetime)` of the gaps
form a Poisson process with intensity `dv n(de, dζ)`; `n(ζ > t) = t^{-β}/Γ(1-β)`; `n`-almost every path starts at `0` and is
constant from `ζ` on; only finitely much mass has a path leaving a ball. -/
theorem lemma_2_2_cadlagPath {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P)
    {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∃ n : Measure (CadPath E × ℝ≥0), SigmaFinite n ∧ n {q | q.2 = 0} = 0 ∧
      (∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))) ∧
      (∀ᵐ q ∂n, q.1.1 0 = 0 ∧ ∀ u, q.2 ≤ u → q.1.1 u = q.1.1 q.2) ∧
      (∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1.1 u‖} < ⊤) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMarkC (path ℓ ω) (path X ω))) (leb.prod n) P := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set N : Ω → Measure (ℝ≥0 × CadPath E × ℝ≥0) :=
    fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMarkC (path ℓ ω) (path X ω)) with hN
  have hG0 : ∀ᵐ ω ∂P, Good F X β ℓ 0 ω := ae_good h h1 hℓ 0
  have hnb : ∀ s, ∀ᵐ ω ∂P, ω ∉ bad P F X β ℓ s := fun s => measure_eq_zero_iff_ae_notMem.1 (ae_not_bad h h1 hℓ s)
  have hmem : ∀ s, ∀ᵐ ω ∂P, stp P F X β ℓ s ω ∈ F ω := fun s => by
    filter_upwards [hnb s] with ω hω
    rw [stp_eq hω]
    exact invR_mem (good_of_not_mem hω).clock s
  have hpts : ∀ᵐ ω ∂P, ∃ (J : Set ℝ≥0) (m : ℝ≥0 → CadPath E × ℝ≥0), 0 ∉ J ∧ N ω = markMeasure J m := by
    filter_upwards [hG0, hℓ.sub.zero] with ω G hz
    refine ⟨_, _, fun h0mem => ?_, rfl⟩
    have h2 : invR (path ℓ ω) 0 = 0 := NNReal.coe_eq_zero.1 hz
    have h3 : invL (path ℓ ω) 0 < invR (path ℓ ω) 0 := h0mem
    rw [h2] at h3
    exact not_lt_zero h3
  have hfin : ∀ (t : ℝ≥0) (j : ℕ), ∀ᵐ ω ∂P, N ω (Ioc 0 t ×ˢ bigB E j) ≠ ⊤ := by
    intro t j
    filter_upwards [hG0] with ω G
    have hδ : (0 : ℝ) < (((j : ℝ≥0) + 1)⁻¹ : ℝ) := by positivity
    have hfin := (finite_long_gaps (F ω) hδ (invR (path ℓ ω) t)).union
      (finite_big_gaps G.cadlag (F ω) hδ (invR (path ℓ ω) t))
    rw [hN]
    dsimp only
    rw [apply_gaps G.clock G.zero _ (measurableSet_Ioc.prod (measurableSet_bigB j))]
    have h0 : ∀ g ∉ hfin.toFinset, g ∉ {g : ℝ≥0 × ℝ≥0 | IsGap (F ω) g.1 g.2 ∧
        (path ℓ ω g.2, (toD (piece (path X ω) g.1 g.2), g.2 - g.1)) ∈ Ioc 0 t ×ˢ bigB E j} := by
      intro g hg hc
      refine hg (hfin.mem_toFinset.2 ?_)
      obtain ⟨hgap, hlab, hm⟩ := hc
      have hle : g.2 ≤ invR (path ℓ ω) t := (le_invR_iff G.clock t _).2 hlab.2
      rcases hm with hm | hm | ⟨u, hu⟩
      · exact absurd (tsub_eq_zero_iff_le.1 hm) (not_le.2 hgap.lt)
      · refine Or.inl ⟨hgap, hle, ?_⟩
        have h2 := NNReal.coe_lt_coe.2 hm
        rw [NNReal.coe_sub hgap.lt.le] at h2
        exact_mod_cast h2
      · refine Or.inr ⟨hgap, hle, g.1 + min u (g.2 - g.1), ⟨le_self_add, ?_⟩, ?_⟩
        · exact (add_le_add_right (min_le_right _ _) _).trans (add_tsub_cancel_of_le hgap.lt.le).le
        · rw [toD_piece G.cadlag] at hu
          exact hu
    rw [_root_.tsum_eq_sum (s := hfin.toFinset) fun (g : ℝ≥0 × ℝ≥0) (hg : g ∉ hfin.toFinset) => indicator_of_notMem (h0 g hg) _]
    refine ENNReal.sum_ne_top.2 fun g _ => ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_le_self' (fun _ _ => zero_le) g)
  have hstat : ∀ (j r : ℕ) (A : Fin r → Set (CadPath E × ℝ≥0)), (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ bigB E j) →
      Pairwise (Function.onFun Disjoint A) → ∀ s t, s ≤ t →
        IdentDistrib (fun ω i => N ω (Ioc s t ×ˢ A i)) (fun ω i => N ω (Ioc 0 (t - s) ×ˢ A i)) P P := by
    intro j r A hA _ _ s t hst
    choose B hB hAB using fun i => exists_trace (hA i)
    have R := (h.restart (stp P F X β ℓ s) (isStopping h h1 hℓ s) (hmem s)).1
    have hCd : Measurable fun (q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E)) (i : Fin r) => code β (Ioc 0 (t - s)) (B i) q :=
      measurable_pi_lambda fun i => measurable_code β measurableSet_Ioc (hB i)
    have h2 := R.comp hCd
    refine (IdentDistrib.of_ae_eq h2.aemeasurable_fst ?_).symm.trans
      (h2.trans (IdentDistrib.of_ae_eq h2.aemeasurable_snd ?_))
    · filter_upwards [hnb s] with ω hω
      have G := good_of_not_mem hω
      funext i
      refine (count_shift h1 G.clock G.closed G.unbdd G.zero G.pt G.cadlag (stp_eq hω) (t - s) (hB i)).trans ?_
      rw [add_tsub_cancel_of_le hst, ← hAB i]
    · filter_upwards [hG0] with ω G
      funext i
      refine (code_next h1 G.clock G.closed G.unbdd G.zero G.pt G.cadlag measurableSet_Ioc (hB i)).trans ?_
      rw [← hAB i]
  have hindep : ∀ (j r : ℕ) (A : Fin r → Set (CadPath E × ℝ≥0)), (∀ i, MeasurableSet (A i)) → (∀ i, A i ⊆ bigB E j) →
      Pairwise (Function.onFun Disjoint A) → ∀ u : ℕ → ℝ≥0, Monotone u →
        iIndepFun (fun (k : ℕ) ω (i : Fin r) => N ω (Ioc (u k) (u (k + 1)) ×ˢ A i)) P := by
    intro j r A hA _ _ u hu
    choose B hB hAB using fun i => exists_trace (hA i)
    have hCd : ∀ I : Set ℝ≥0, MeasurableSet I →
        Measurable fun (q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E)) (i : Fin r) => code β I (B i) q :=
      fun I hI => measurable_pi_lambda fun i => measurable_code β hI (hB i)
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hsets => ?_
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a S hlt ih =>
      have ha : a ∉ S := fun hc => lt_irrefl a (hlt a hc)
      rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih fun i hi => hsets i (Finset.mem_insert_of_mem hi)]
      obtain ⟨D, hDm, hD⟩ := stopped_data h h1 hℓ (u a)
      set G : Set Ω := ⋂ k ∈ S, (fun ω (i : Fin r) => code β (Ioc (u k) (u (k + 1))) (B i) (D ω)) ⁻¹' sets k with hGdef
      have hGm : MeasurableSet[(isStopping h h1 hℓ (u a)).measurableSpace] G :=
        Finset.measurableSet_biInter S fun k hk =>
          (hCd _ measurableSet_Ioc).comp hDm (hsets k (Finset.mem_insert_of_mem hk))
      have hGE : (⋂ k ∈ S, (fun ω (i : Fin r) => N ω (Ioc (u k) (u (k + 1)) ×ˢ A i)) ⁻¹' sets k : Set Ω)
          =ᵐ[P] G := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [hnb (u a), hD] with ω hω hDω
        have Gd := good_of_not_mem hω
        have key : ∀ k ∈ S, (fun i : Fin r => N ω (Ioc (u k) (u (k + 1)) ×ˢ A i)) =
            fun i : Fin r => code β (Ioc (u k) (u (k + 1))) (B i) (D ω) := by
          intro k hk
          have hIs : Ioc (u k) (u (k + 1)) ⊆ Iic (u a) := fun y hy => hy.2.trans (hu (Nat.succ_le_of_lt (hlt k hk)))
          funext i
          have e1 : code β (Ioc (u k) (u (k + 1))) (B i) (D ω) = code β (Ioc (u k) (u (k + 1))) (B i)
              (next (F ω ∪ Ici (stp P F X β ℓ (u a) ω)), fun y => X (min y (stp P F X β ℓ (u a) ω)) ω) := by
            rw [← Prod.mk.eta (p := D ω), hDω.2]
            exact code_congr hDω.1 _ _ _ _
          rw [e1, hAB i]
          exact (count_stop h1 Gd.clock Gd.closed Gd.unbdd Gd.zero Gd.pt Gd.cadlag (stp_eq hω) measurableSet_Ioc
            hIs (hB i)).symm
        simp only [hGdef, mem_iInter, mem_preimage]
        exact forall₂_congr fun k hk => by rw [key k hk]
      have R := (h.restart (stp P F X β ℓ (u a)) (isStopping h h1 hℓ (u a)) (hmem (u a))).2
      set C := (fun (q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E)) (i : Fin r) => code β (Ioc 0 (u (a + 1) - u a)) (B i) q) ⁻¹'
        sets a with hCdef
      have hCm : MeasurableSet C := (hCd _ measurableSet_Ioc) (hsets a (Finset.mem_insert_self _ _))
      have hVa : ((fun ω (i : Fin r) => N ω (Ioc (u a) (u (a + 1)) ×ˢ A i)) ⁻¹' sets a : Set Ω) =ᵐ[P]
          {ω | (next (shiftSet (F ω) (stp P F X β ℓ (u a) ω)),
            fun y => X (stp P F X β ℓ (u a) ω + y) ω - X (stp P F X β ℓ (u a) ω) ω) ∈ C} := by
        refine eventuallyEq_set.2 ?_
        filter_upwards [hnb (u a)] with ω hω
        have Gd := good_of_not_mem hω
        have e : (fun i : Fin r => N ω (Ioc (u a) (u (a + 1)) ×ˢ A i)) = fun i : Fin r =>
            code β (Ioc 0 (u (a + 1) - u a)) (B i) (next (shiftSet (F ω) (stp P F X β ℓ (u a) ω)),
              fun y => X (stp P F X β ℓ (u a) ω + y) ω - X (stp P F X β ℓ (u a) ω) ω) := by
          funext i
          refine Eq.symm ((count_shift h1 Gd.clock Gd.closed Gd.unbdd Gd.zero Gd.pt Gd.cadlag (stp_eq hω)
            (u (a + 1) - u a) (hB i)).trans ?_)
          rw [add_tsub_cancel_of_le (hu (Nat.le_succ a)), ← hAB i]
        simp only [mem_preimage, mem_setOf_eq, hCdef, e]
      rw [measure_congr (hVa.inter hGE), inter_comm, R G hGm C hCm, measure_congr hVa, measure_congr hGE, mul_comm]
  obtain ⟨n, hnσ, hnB, hnA, hP⟩ := MoT.POIH.isPoisson_of_increments (measurableSet_bigB (E := E)) monotone_bigB
    iUnion_bigB hpts hfin hstat hindep
  refine ⟨n, hnσ, ?_, ?_, ?_, ?_, hP⟩
  · have hm : MeasurableSet {q : CadPath E × ℝ≥0 | q.2 = 0} := measurableSet_eq_fun measurable_snd measurable_const
    rw [hnA _ hm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hG0] with ω G
    rw [hN]
    dsimp only
    rw [apply_gaps G.clock G.zero _ (measurableSet_Ioc.prod hm)]
    refine ENNReal.tsum_eq_zero.2 fun g => indicator_of_notMem (fun hc => ?_) _
    exact absurd (tsub_eq_zero_iff_le.1 hc.2.2) (not_le.2 hc.1.lt)
  · intro t ht
    set t' : ℝ≥0 := t.toNNReal with ht'
    have htt : (t' : ℝ) = t := Real.coe_toNNReal t ht.le
    have e : {q : CadPath E × ℝ≥0 | t < (q.2 : ℝ)} = {q | t' < q.2} := by
      ext q; simp only [mem_setOf_eq, ← NNReal.coe_lt_coe, htt]
    have hm : MeasurableSet {q : CadPath E × ℝ≥0 | t' < q.2} := measurableSet_lt measurable_const measurable_snd
    rw [e, hnA _ hm, ← htt]
    have hrc : ∀ᵐ ω ∂P, Monotone (path (fun v ω => invR (path ℓ ω) v) ω) ∧
        ∀ v, ContinuousWithinAt (path (fun v ω => invR (path ℓ ω) v) ω) (Ici v) v := by
      filter_upwards [hG0] with ω G
      exact ⟨invR_mono G.clock, invR_rcont G.clock⟩
    refine (lintegral_congr_ae ?_).trans (lintegral_bigJumps (P := P) (T := fun v ω => invR (path ℓ ω) v)
      ⟨h0, h1⟩ hℓ.sub hrc (Real.toNNReal_pos.2 ht))
    filter_upwards [hG0] with ω G
    rw [hN]
    dsimp only
    have hI := (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := 1)).prod hm
    rw [markMeasure, Measure.sum_apply _ hI]
    simp only [Measure.dirac_apply' _ hI]
    rw [tsum_subtype (gapLabels (path ℓ ω)) fun v => (Ioc (0 : ℝ≥0) 1 ×ˢ {q : CadPath E × ℝ≥0 | t' < q.2}).indicator
      (1 : ℝ≥0 × CadPath E × ℝ≥0 → ℝ≥0∞) (v, gapMarkC (path ℓ ω) (path X ω) v)]
    refine tsum_congr fun v => ?_
    have hj : 0 < v → jumpAt (path (fun v ω => invR (path ℓ ω) v) ω) v = invR (path ℓ ω) v - invL (path ℓ ω) v :=
      fun hv => by
        show invR (path ℓ ω) v - Function.leftLim (invR (path ℓ ω)) v = _
        rw [leftLim_invR G.clock hv]
    have hmem : (v, gapMarkC (path ℓ ω) (path X ω) v) ∈ Ioc (0 : ℝ≥0) 1 ×ˢ {q : CadPath E × ℝ≥0 | t' < q.2} ↔
        v ∈ {v : ℝ≥0 | v ∈ Ioc (0 : ℝ≥0) 1 ∧ t' < jumpAt (path (fun v ω => invR (path ℓ ω) v) ω) v} := by
      refine and_congr_right fun hv => ?_
      rw [hj hv.1]
      exact Iff.rfl
    by_cases hv : v ∈ gapLabels (path ℓ ω)
    · rw [indicator_of_mem hv]
      simp only [indicator_apply, hmem, Pi.one_apply]
    · rw [indicator_of_notMem hv, indicator_of_notMem]
      rintro ⟨hv1, hv2⟩
      rw [hj hv1.1, tsub_eq_zero_of_le (not_lt.1 hv)] at hv2
      exact not_lt_zero hv2
  · set Gq : Set (CadPath E × ℝ≥0) := {q | q.1.1 0 = 0 ∧ ∀ m, q.2 ≤ rr m → q.1.1 (rr m) = q.1.1 q.2} with hGq
    have hev : ∀ y : ℝ≥0, Measurable fun q : CadPath E × ℝ≥0 => q.1.1 y := fun y =>
      ((measurable_pi_apply y).comp measurable_subtype_coe).comp measurable_fst
    have hm : MeasurableSet Gq := by
      have e : Gq = {q : CadPath E × ℝ≥0 | q.1.1 0 = 0} ∩
          ⋂ m, ({q : CadPath E × ℝ≥0 | q.2 ≤ rr m}ᶜ ∪ {q | q.1.1 (rr m) = q.1.1 q.2}) := by
        ext q
        simp only [hGq, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [e]
      refine (measurableSet_eq_fun (hev 0) measurable_const).inter (.iInter fun m => ?_)
      exact (measurableSet_le measurable_snd measurable_const).compl.union
        (measurableSet_eq_fun (hev (rr m)) measurable_cadEval)
    have h0' : n Gqᶜ = 0 := by
      rw [hnA _ hm.compl]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hG0] with ω G
      rw [hN]
      dsimp only
      rw [apply_gaps G.clock G.zero _ (measurableSet_Ioc.prod hm.compl)]
      refine ENNReal.tsum_eq_zero.2 fun g => indicator_of_notMem (fun hc => hc.2.2 ?_) _
      refine ⟨?_, fun m hm' => ?_⟩
      · show (toD (piece (path X ω) g.1 g.2)).1 0 = 0
        rw [toD_piece G.cadlag, piece, min_eq_left zero_le, add_zero, sub_self]
      · show (toD (piece (path X ω) g.1 g.2)).1 (rr m) = (toD (piece (path X ω) g.1 g.2)).1 (g.2 - g.1)
        rw [toD_piece G.cadlag, piece, piece, min_eq_right hm', min_self]
    filter_upwards [(measure_eq_zero_iff_ae_notMem.1 h0')] with q hq
    have hq' : q ∈ Gq := not_not.1 hq
    refine ⟨hq'.1, fun u hu => by_contra fun hne => ?_⟩
    have h2 : ∀ᶠ y in 𝓝[>] u, q.1.1 y ≠ q.1.1 q.2 :=
      (q.1.2.isRightContinuous u).tendsto.eventually (isOpen_ne.mem_nhds hne)
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    obtain ⟨m, hm1, hm2⟩ := exists_rr hb
    exact hsub ⟨hm1, hm2⟩ (hq'.2 m (hu.trans hm1.le))
  · intro r hr
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
    refine lt_of_le_of_lt (measure_mono fun q hq => ?_) (hnB j)
    obtain ⟨u, hu⟩ := hq
    refine Or.inr (Or.inr ⟨u, lt_trans ?_ hu⟩)
    rw [one_div] at hj
    exact_mod_cast hj

end Main

end MoT.Pf.S02_B7
