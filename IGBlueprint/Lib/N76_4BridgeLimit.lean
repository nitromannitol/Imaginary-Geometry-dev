import IGBlueprint.Lib.N76_4BridgeExists

/-! Node 76.4: the windows are glued into one bead sequence, whose configuration before each
time has the required law and whose side lengths before the final time are exactly `ℓ`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Preorder
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_4Poisson

variable {γ : ℝ} {P : Measure BeadSequence} [IsProbabilityMeasure P]
  {N : Measure (Fld quantumStrip)} {q : ℝ → ℝ × ℝ → ℝ} {T : ℝ} {tgt : ℝ × ℝ} {Z : ℝ}

/-- The configuration before `t`, read from windows reaching past `t`. -/
theorem Wedge.lintegral_marginal (hw : Wedge γ P N q) (hT : 0 < T) (hZ : Z = q T tgt)
    (hZ0 : 0 < Z) (htgt : tgt ∈ quadrant) [∀ n, IsMarkovKernel (stepKernel γ P q T tgt n)]
    (n : ℕ) {t : ℝ} (ht : 0 < t) (hts : t < cut T (n + 1))
    {F : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F ((comb T n x).restrict (Ioo 0 t ×ˢ univ)) ∂chain γ P q T tgt =
      ∫⁻ D, rest γ q tgt Z (T - t) (part (Ioo 0 t) D) * F (part (Ioo 0 t) D) ∂P := by
  set s := cut T (n + 1) with hs
  have hsT : s < T := cut_lt hT _
  have hb : 0 < T - s := sub_pos.2 hsT
  have hA : MeasurableSet (Ioo 0 t ×ˢ (univ : Set (Fld quantumStrip))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hFr : Measurable fun c : Measure (ℝ × Fld quantumStrip) =>
      F (c.restrict (Ioo 0 t ×ˢ univ)) := hF.comp (measurable_restrict hA)
  rw [hw.lintegral_comb hT hZ hZ0 htgt n hFr, ← hs]
  set G : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun c =>
    rest γ q tgt Z (T - s) c * F (c.restrict (Ioo 0 t ×ˢ univ)) with hG
  have hGm : Measurable G := (hw.measurable_rest tgt Z hb).mul hFr
  set K := Ico t s with hK
  have hKm : MeasurableSet K := measurableSet_Ico
  have hKs : K ⊆ Ioi 0 := fun u hu => ht.trans_le hu.1
  have hd : Disjoint (Ioo 0 t) K := disjoint_left.2 fun _ h1 h2 => h1.2.not_ge h2.1
  have hu : Ioo 0 t ∪ K = Ioo 0 s := Ioo_union_Ico_eq_Ioo ht hts.le
  have h1 : ∫⁻ D, G (part (Ioo 0 s) D) ∂P =
      ∫⁻ D₁, ∫⁻ D₂, G (part (Ioo 0 t) D₁ + part K D₂) ∂P ∂P := by
    rw [← hu]
    exact hw.merge measurableSet_Ioo hKm hd hGm
  refine h1.trans (lintegral_congr_ae ?_)
  have hKae : ∀ᵐ D ∂P, ∀ σ, mass γ σ (part K D) ≠ ⊤ := by
    filter_upwards [hw.ae_mass_Ioo (ht.trans hts)] with D h σ
    refine ne_top_of_le_ne_top (h σ) (lintegral_mono' ?_ le_rfl)
    exact Measure.restrict_mono (prod_mono (hu ▸ subset_union_right) Subset.rfl) le_rfl
  filter_upwards [hw.ae_mass_Ioo ht] with D₁ h4
  have hr : ∀ D₂, (part (Ioo 0 t) D₁ + part K D₂).restrict (Ioo 0 t ×ˢ univ) =
      part (Ioo 0 t) D₁ := by
    intro D₂
    unfold part
    rw [Measure.restrict_add, Measure.restrict_restrict hA, Measure.restrict_restrict hA,
      inter_self, (hd.set_prod_left _ _).inter_eq, Measure.restrict_empty, add_zero]
  obtain ⟨c, hc⟩ : ∃ c, c = part (Ioo 0 t) D₁ := ⟨_, rfl⟩
  rw [← hc] at h4 hr ⊢
  simp only [hG, hr]
  have hm : Measurable fun D₂ => rest γ q tgt Z (T - s) (c + part K D₂) :=
    (hw.measurable_rest tgt Z hb).comp ((measurable_part hKm).const_add c)
  rw [lintegral_mul_const _ hm]
  congr 1
  have hae : K =ᵐ[volume] Ioo t (t + (s - t)) := by
    rw [add_sub_cancel]
    exact Ioo_ae_eq_Ico.symm
  have h2 : ∫⁻ D₂, rest γ q tgt Z (T - s) (c + part K D₂) ∂P =
      ∫⁻ D₂, ENNReal.ofReal (q (T - s) (tgt - totals γ c - totals γ (part K D₂))) *
        ENNReal.ofReal Z⁻¹ ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hKae] with D₂ h6
    rw [rest, totals_add γ h4 h6, sub_add_eq_sub_sub, div_eq_mul_inv,
      ENNReal.ofReal_mul (hw.nonneg hb _)]
  have hm2 : Measurable fun D₂ =>
      ENNReal.ofReal (q (T - s) (tgt - totals γ c - totals γ (part K D₂))) :=
    (hw.measurable_ofReal hb).comp
      (measurable_const.sub ((measurable_totals γ).comp (measurable_part hKm)))
  rw [h2, lintegral_mul_const _ hm2, hw.step hKm hKs ht.le (sub_pos.2 hts) hae hb, rest,
    div_eq_mul_inv, ENNReal.ofReal_mul (hw.nonneg (show 0 < T - t by linarith) _),
    show s - t + (T - s) = T - t by ring]

/-- One bead sequence holding all windows; unused entries are put after the final time. -/
def glue (T : ℝ) (x : ℕ → BeadSequence) : BeadSequence := fun n =>
  if (x n.unpair.1 n.unpair.2).1 ∈ win T n.unpair.1 then x n.unpair.1 n.unpair.2
  else (T + 1, (x n.unpair.1 n.unpair.2).2)

theorem measurable_glue (T : ℝ) : Measurable (glue T) := by
  refine measurable_pi_iff.2 fun n => ?_
  have h : Measurable fun x : ℕ → BeadSequence => x n.unpair.1 n.unpair.2 :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  exact Measurable.ite (h.fst (measurableSet_win T _)) h (measurable_const.prodMk h.snd)

theorem part_apply {J : Set ℝ} (hJ : MeasurableSet J) (D : BeadSequence)
    {A : Set (ℝ × Fld quantumStrip)} (hA : MeasurableSet A) :
    part J D A = ∑' n, (A ∩ J ×ˢ univ).indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞)
      ((D n).1, (D n).2.field) := by
  rw [part, Measure.restrict_apply hA,
    beadMeasure_apply D (hA.inter (hJ.prod MeasurableSet.univ))]

theorem win_subset_Ioo {T : ℝ} (hT : 0 < T) {i m : ℕ} (h : i ≤ m) :
    win T i ⊆ Ioo 0 (cut T (m + 1)) := fun _ ht =>
  ⟨ht.2, ht.1.2.trans_le ((cut_strictMono hT).monotone (Nat.succ_le_succ h))⟩

theorem part_glue (hT : 0 < T) (m : ℕ) (x : ℕ → BeadSequence) :
    part (Ioo 0 (cut T (m + 1))) (glue T x) = comb T m x := by
  refine Measure.ext fun A hA => ?_
  set f : ℕ × ℕ → ℝ≥0∞ := fun p =>
    (A ∩ Ioo 0 (cut T (m + 1)) ×ˢ univ).indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞)
      (if (x p.1 p.2).1 ∈ win T p.1 then ((x p.1 p.2).1, (x p.1 p.2).2.field)
        else (T + 1, (x p.1 p.2).2.field)) with hf
  have h1 : part (Ioo 0 (cut T (m + 1))) (glue T x) A = ∑' n, f (Nat.pairEquiv.symm n) := by
    rw [part_apply measurableSet_Ioo _ hA]
    refine tsum_congr fun n => ?_
    simp only [hf, glue, Nat.pairEquiv_symm_apply]
    split_ifs <;> rfl
  have hout : ∀ p : ℕ × ℕ, (x p.1 p.2).1 ∉ win T p.1 → f p = 0 := by
    intro p h
    simp only [hf, if_neg h]
    refine indicator_of_notMem (fun h' => ?_) _
    have h3 : T + 1 < cut T (m + 1) := h'.2.1.2
    linarith [cut_lt hT (m + 1)]
  have h2 : ∀ i k, f (i, k) = if i ≤ m then
      (A ∩ win T i ×ˢ univ).indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞)
        ((x i k).1, (x i k).2.field) else 0 := by
    intro i k
    by_cases h : (x i k).1 ∈ win T i
    swap
    · rw [hout (i, k) h]
      split_ifs
      · rw [indicator_of_notMem fun h' => h h'.2.1]
      · rfl
    simp only [hf, if_pos h]
    split_ifs with hi
    · have h3 : (x i k).1 ∈ Ioo 0 (cut T (m + 1)) := win_subset_Ioo hT hi h
      by_cases hm : ((x i k).1, (x i k).2.field) ∈ A
      · rw [indicator_of_mem (show ((x i k).1, (x i k).2.field) ∈
            A ∩ Ioo 0 (cut T (m + 1)) ×ˢ univ from ⟨hm, h3, mem_univ _⟩),
          indicator_of_mem (show ((x i k).1, (x i k).2.field) ∈ A ∩ win T i ×ˢ univ from
            ⟨hm, h, mem_univ _⟩)]
      · rw [indicator_of_notMem fun h' => hm h'.1, indicator_of_notMem fun h' => hm h'.1]
    · refine indicator_of_notMem (fun h' => ?_) _
      have h3 : cut T (m + 1) ≤ cut T i := (cut_strictMono hT).monotone (not_le.1 hi)
      have h4 : (x i k).1 < cut T (m + 1) := h'.2.1.2
      have h5 : cut T i ≤ (x i k).1 := h.1.1
      linarith
  rw [h1, Nat.pairEquiv.symm.tsum_eq f, ENNReal.tsum_prod',
    tsum_eq_sum (s := Finset.range (m + 1)), comb, Measure.coe_finset_sum, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [part_apply (measurableSet_win T i) _ hA]
    refine tsum_congr fun k => ?_
    rw [h2, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  · intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    simp only [h2, if_neg hi, tsum_zero]

/-- The side lengths as a measure on the times. -/
def lenMeasure (γ : ℝ) (σ : Side) (D : BeadSequence) : Measure ℝ :=
  Measure.sum fun n => (D n).2.length γ σ univ • Measure.dirac (D n).1

theorem lenMeasure_apply (γ : ℝ) (σ : Side) (D : BeadSequence) {J : Set ℝ}
    (hJ : MeasurableSet J) : lenMeasure γ σ D J = mass γ σ (part J D) := by
  rw [mass_part γ σ D hJ, lenMeasure, Measure.sum_apply _ hJ, sideMass]
  refine tsum_congr fun n => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hJ, smul_eq_mul]
  by_cases h : (D n).1 ∈ J
  · rw [indicator_of_mem h, if_pos h, Pi.one_apply, mul_one]
  · rw [indicator_of_notMem h, if_neg h, mul_zero]

def side (σ : Side) (y : ℝ × ℝ) : ℝ :=
  match σ with
  | .left => y.1
  | .right => y.2

theorem measurable_side (σ : Side) : Measurable (side σ) := by
  cases σ
  · exact measurable_fst
  · exact measurable_snd

theorem side_totals (γ : ℝ) (σ : Side) (c : Measure (ℝ × Fld quantumStrip)) :
    side σ (totals γ c) = (mass γ σ c).toReal := by
  cases σ <;> rfl

theorem countable_side : Countable Side :=
  Function.Injective.countable
    (f := fun σ => match σ with | Side.left => true | Side.right => false) fun a b h => by
      cases a <;> cases b <;> first | rfl | cases h

/-- A property of the weighted wedge holds for the windows sampled one after another. -/
theorem Wedge.ae_comb (hw : Wedge γ P N q) (hT : 0 < T) (hZ : Z = q T tgt) (hZ0 : 0 < Z)
    (htgt : tgt ∈ quadrant) [∀ n, IsMarkovKernel (stepKernel γ P q T tgt n)] (n : ℕ)
    {B : Set (Measure (ℝ × Fld quantumStrip))} (hB : MeasurableSet B)
    (h : ∀ᵐ D ∂P, rest γ q tgt Z (T - cut T (n + 1)) (part (Ioo 0 (cut T (n + 1))) D) ≠ 0 →
      part (Ioo 0 (cut T (n + 1))) D ∈ B) :
    ∀ᵐ x ∂chain γ P q T tgt, comb T n x ∈ B := by
  have hF : Measurable (Bᶜ.indicator (1 : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞)) :=
    measurable_one.indicator hB.compl
  have h1 := hw.lintegral_comb hT hZ hZ0 htgt n hF
  have h2 : ∫⁻ D, rest γ q tgt Z (T - cut T (n + 1)) (part (Ioo 0 (cut T (n + 1))) D) *
      Bᶜ.indicator (1 : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞)
        (part (Ioo 0 (cut T (n + 1))) D) ∂P = 0 := by
    rw [← lintegral_zero (μ := P)]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with D hD
    by_cases h0 : rest γ q tgt Z (T - cut T (n + 1)) (part (Ioo 0 (cut T (n + 1))) D) = 0
    · rw [h0, zero_mul]
    · rw [indicator_of_notMem (show _ ∉ Bᶜ from not_not_intro (hD h0)), mul_zero]
  have hm : Measurable fun x => Bᶜ.indicator
      (1 : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞) (comb T n x) := hF.comp (measurable_comb T n)
  rw [h2, lintegral_eq_zero_iff hm] at h1
  filter_upwards [h1] with x hx
  by_contra hc
  rw [indicator_of_mem (show comb T n x ∈ Bᶜ from hc)] at hx
  exact one_ne_zero hx

/-- The chance that the windows have not yet come near `ℓ` vanishes. -/
theorem Wedge.tendsto_short (hw : Wedge γ P N q) (hT : 0 < T) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hZ : Z = q T (ℓ, ℓ)) (hZ0 : 0 < Z)
    [∀ n, IsMarkovKernel (stepKernel γ P q T (ℓ, ℓ) n)] (σ : Side) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => chain γ P q T (ℓ, ℓ) {x | side σ (totals γ (comb T n x)) ≤ ℓ - ε})
      atTop (𝓝 0) := by
  have htgt : (ℓ, ℓ) ∈ quadrant := ⟨hℓ, hℓ⟩
  have hb : ∀ n, 0 < T - cut T (n + 1) := fun n => sub_pos.2 (cut_lt hT _)
  have hbe : ∀ n, T - cut T (n + 1) = T / 2 ^ (n + 1) := fun n => by
    unfold cut
    ring
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact
    (Icc (T / 2) T ×ˢ (Icc (0 : ℝ) ℓ ×ˢ Icc (0 : ℝ) ℓ))).exists_bound_of_continuousOn
    (hw.dens.1.mono fun p hp => ⟨lt_of_lt_of_le (by positivity) hp.1.1, mem_univ _⟩)
  set A : ℕ → Set BeadSequence := fun n =>
    {D | ε ≤ side σ (totals γ (part (Ioo 0 (T - cut T (n + 1))) D))} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const (((measurable_side σ).comp (measurable_totals γ)).comp
      (measurable_part measurableSet_Ioo))
  have hbound : ∀ n, chain γ P q T (ℓ, ℓ) {x | side σ (totals γ (comb T n x)) ≤ ℓ - ε} ≤
      ENNReal.ofReal (M / Z) * P (A n) := by
    intro n
    set s := cut T (n + 1) with hs
    have hs0 : 0 < s := cut_succ_pos hT n
    have hsT : T / 2 ≤ s := by
      have h := (cut_strictMono hT).monotone (Nat.succ_le_succ (Nat.zero_le n))
      have e : cut T 1 = T / 2 := by
        unfold cut
        ring
      rwa [e] at h
    set C : Set (ℝ × ℝ) := {y | side σ y ≤ ℓ - ε} with hC
    have hCm : MeasurableSet C := measurableSet_le (measurable_side σ) measurable_const
    set B : Set (Measure (ℝ × Fld quantumStrip)) := totals γ ⁻¹' C with hBdef
    have hBm : MeasurableSet B := measurable_totals γ hCm
    have h1 := hw.lintegral_comb hT hZ hZ0 htgt n
      (F := B.indicator 1) (measurable_one.indicator hBm)
    have h2 : ∫⁻ x, B.indicator (1 : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞) (comb T n x)
        ∂chain γ P q T (ℓ, ℓ) =
          chain γ P q T (ℓ, ℓ) {x | side σ (totals γ (comb T n x)) ≤ ℓ - ε} := by
      rw [← lintegral_indicator_one (show MeasurableSet
        {x | side σ (totals γ (comb T n x)) ≤ ℓ - ε} from measurable_comb T n hBm)]
      rfl
    set g : ℝ × ℝ → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (q (T - s) ((ℓ, ℓ) - y) / Z) * C.indicator 1 y with hg
    have hgm : Measurable g := by
      refine Measurable.mul (Measurable.ennreal_ofReal (Measurable.div_const ?_ _))
        (measurable_one.indicator hCm)
      exact (hw.continuous (hb n)).measurable.comp (measurable_const.sub measurable_id)
    have h3 : ∫⁻ D, rest γ q (ℓ, ℓ) Z (T - s) (part (Ioo 0 s) D) *
        B.indicator (1 : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞) (part (Ioo 0 s) D) ∂P =
          ∫⁻ y, ENNReal.ofReal (q s y) * g y := by
      have h4 := lintegral_map (μ := P) hgm (show Measurable fun D =>
        totals γ (part (Ioo 0 s) D) from
          (measurable_totals γ).comp (measurable_part measurableSet_Ioo))
      rw [hw.law_totals measurableSet_Ioo Ioo_subset_Ioi_self le_rfl hs0 (by rw [zero_add]),
        lintegral_withDensity_eq_lintegral_mul _ (hw.measurable_ofReal hs0) hgm] at h4
      exact h4.symm
    set g' : ℝ × ℝ → ℝ≥0∞ := {z : ℝ × ℝ | ε ≤ side σ z}.indicator 1 with hg'
    have hg'm : Measurable g' :=
      measurable_one.indicator (measurableSet_le measurable_const (measurable_side σ))
    have h5 : ∫⁻ y, ENNReal.ofReal (q s y) * g y ≤
        ∫⁻ z, ENNReal.ofReal (M / Z) * (ENNReal.ofReal (q (T - s) z) * g' z) := by
      rw [← lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (q s y) * g y) (ℓ, ℓ)]
      refine lintegral_mono fun z => ?_
      simp only [hg, sub_sub_cancel]
      by_cases hz : (ℓ, ℓ) - z ∈ C
      swap
      · rw [indicator_of_notMem hz, mul_zero, mul_zero]
        exact zero_le
      have hz' : ε ≤ side σ z := by
        rw [hC, mem_setOf_eq] at hz
        cases σ
        · simp only [side, Prod.fst_sub] at hz ⊢
          linarith
        · simp only [side, Prod.snd_sub] at hz ⊢
          linarith
      rw [indicator_of_mem hz, hg', indicator_of_mem (show z ∈ {z | ε ≤ side σ z} from hz'),
        Pi.one_apply, Pi.one_apply, mul_one, mul_one]
      by_cases hz0 : q (T - s) z = 0
      · rw [hz0, zero_div, ENNReal.ofReal_zero, mul_zero]
        exact zero_le
      by_cases hz1 : q s ((ℓ, ℓ) - z) = 0
      · rw [hz1, ENNReal.ofReal_zero, zero_mul]
        exact zero_le
      have hp : 0 < z.1 ∧ 0 < z.2 :=
        ⟨lt_of_not_ge fun h => hz0 (hw.zero (hb n) (Or.inl h)),
          lt_of_not_ge fun h => hz0 (hw.zero (hb n) (Or.inr h))⟩
      have hp' : 0 < ℓ - z.1 ∧ 0 < ℓ - z.2 :=
        ⟨lt_of_not_ge fun h => hz1 (hw.zero hs0 (Or.inl h)),
          lt_of_not_ge fun h => hz1 (hw.zero hs0 (Or.inr h))⟩
      have hMs : q s ((ℓ, ℓ) - z) ≤ M := by
        refine (le_abs_self _).trans (hM (s, (ℓ, ℓ) - z) ⟨⟨hsT, (cut_lt hT _).le⟩, ?_, ?_⟩)
        · exact ⟨hp'.1.le, sub_le_self _ hp.1.le⟩
        · exact ⟨hp'.2.le, sub_le_self _ hp.2.le⟩
      have hM0 : 0 ≤ M := (hw.nonneg hs0 _).trans hMs
      rw [← ENNReal.ofReal_mul (hw.nonneg hs0 _), ← ENNReal.ofReal_mul (div_nonneg hM0 hZ0.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMs (hw.nonneg (hb n) _)) hZ0.le
    have h6 : ∫⁻ z, ENNReal.ofReal (q (T - s) z) * g' z = P (A n) := by
      have h4 := lintegral_map (μ := P) hg'm (show Measurable fun D =>
        totals γ (part (Ioo 0 (T - s)) D) from
          (measurable_totals γ).comp (measurable_part measurableSet_Ioo))
      rw [hw.law_totals measurableSet_Ioo Ioo_subset_Ioi_self le_rfl (hb n) (by rw [zero_add]),
        lintegral_withDensity_eq_lintegral_mul _ (hw.measurable_ofReal (hb n)) hg'm] at h4
      refine h4.trans ?_
      rw [← lintegral_indicator_one (hAm n)]
      rfl
    rw [← h2, h1, h3]
    refine h5.trans (le_of_eq ?_)
    rw [lintegral_const_mul _ (show Measurable fun z => ENNReal.ofReal (q (T - s) z) * g' z from
      (hw.measurable_ofReal (hb n)).mul hg'm), h6]
  have hlim : Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
    have h1 : ∀ᵐ D ∂P, ∀ᶠ n in atTop, D ∉ A n := by
      filter_upwards [hw.ae_mass_Ioo (hb 0)] with D hD
      set J : ℕ → Set ℝ := fun n => Ioo 0 (T - cut T (n + 1)) with hJ
      have hanti : Antitone J := fun a b hab => by
        refine Ioo_subset_Ioo_right ?_
        have := (cut_strictMono hT).monotone (Nat.succ_le_succ hab)
        linarith
      have hI : ⋂ n, J n = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu => ?_
        rw [mem_iInter] at hu
        have hu0 : 0 < u := (hu 0).1
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hu0 hT) (show (1 / 2 : ℝ) < 1 by norm_num)
        have h2 : u < T / 2 ^ (n + 1) := by
          rw [← hbe]
          exact (hu n).2
        have h3 : T / 2 ^ (n + 1) ≤ T * (1 / 2) ^ n := by
          rw [one_div, inv_pow, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hT.le (by positivity)
            (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
        rw [lt_div_iff₀ hT, mul_comm] at hn
        linarith
      have ht := tendsto_measure_iInter_atTop (μ := lenMeasure γ σ D) (s := J)
        (fun n => measurableSet_Ioo.nullMeasurableSet) hanti
        ⟨0, by rw [lenMeasure_apply γ σ D (measurableSet_Ioo)]; exact hD σ⟩
      rw [hI, measure_empty] at ht
      filter_upwards [ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn hDn
      simp only [Function.comp_apply, hJ] at hn
      rw [lenMeasure_apply γ σ D measurableSet_Ioo] at hn
      rw [hA, mem_setOf_eq, side_totals] at hDn
      exact (ENNReal.toReal_lt_of_lt_ofReal hn).not_ge hDn
    have h2 := tendsto_lintegral_of_dominated_convergence (μ := P)
      (F := fun n => (A n).indicator (1 : BeadSequence → ℝ≥0∞)) (f := fun _ => 0) (fun _ => 1)
      (fun n => measurable_one.indicator (hAm n))
      (fun n => ae_of_all _ fun D => indicator_le_self' (fun _ _ => zero_le) D)
      (by simp)
      (by
        filter_upwards [h1] with D hD
        exact tendsto_const_nhds.congr' (hD.mono fun n hn => (indicator_of_notMem hn _).symm))
    rw [lintegral_zero] at h2
    exact h2.congr fun n => lintegral_indicator_one (hAm n)
  have h7 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M / Z)) hlim
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h7
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => zero_le) hbound

end IGBlueprint.Lib.N76_4Poisson
