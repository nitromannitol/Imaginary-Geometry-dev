import IGBlueprint.Lib.N62_6FinTwo
import IGBlueprint.Lib.N62_6FinSte
import IGBlueprint.Lib.N62_6FinExt
import IGBlueprint.Lib.ExtWangWuLevelDil
import IGBlueprint.Lib.N5_4FinDil
import IGBlueprint.Lib.N11_1RepRec

/-!
# Node 62.6: lines from far points stay far

`reach`: for the two-step data and points `ξ n` which tend to infinity, almost surely some line from `ξ n` stays outside a given disk at `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_1 (wdil)

variable {k φ : ℝ}

/-- The curve, moved by `ξ`, stays outside the disk of radius `M`. -/
def Far (ξ M : ℝ) : Set Curve := {c | c.trace ⊆ {p | p = pole ∨ M ≤ ‖value p + ξ‖}}

theorem far_closed (ξ M : ℝ) : IsClosed {p : Sph | p = pole ∨ M ≤ ‖value p + ξ‖} := by
  have h1 : {p : Sph | p = pole ∨ M ≤ ‖value p + ξ‖}ᶜ = pt '' ball (-(ξ:ℂ)) M := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp only [mem_compl_iff, mem_ofPred_eq, not_or]; exact ⟨fun h => absurd rfl h.1, fun ⟨z, _, h⟩ => absurd h (OnePoint.coe_ne_infty z)⟩
    | coe z =>
      simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_le]
      constructor
      · intro h
        exact ⟨z, by rw [mem_ball, dist_eq_norm, sub_neg_eq_add]; exact h.2, rfl⟩
      · rintro ⟨z', h, h2⟩
        obtain rfl : z' = z := OnePoint.coe_injective h2
        rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at h
        exact ⟨OnePoint.coe_ne_infty _, h⟩
  exact isOpen_compl_iff.1 (h1 ▸ OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)

theorem meas_far (ξ M : ℝ) : MeasurableSet (Far ξ M) := N11_1Rep.meas_sub (far_closed ξ M)

/-- The law of a line. -/
theorem line_law {b : Steps} (hk : flowing k) (hb : b.valid) (x : ℝ) {S : Set Curve} (hS : MeasurableSet S) :
    b.law {h | chd b k x φ h ∈ S} = paired k (b.word k x φ) (Prod.fst ⁻¹' S) := by
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := φ) (N27_4Fin.gff_law hb)
  obtain ⟨h', hT, -, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have h1 := N6_3Fin.ae_graph hk.1 (N5_2.word_ordered b k x φ) hA
  rw [← hA.2, Measure.map_apply_of_aemeasurable hA.1 (measurable_fst hS)]
  refine measure_congr ?_
  filter_upwards [h1] with h h1
  have h3 : mvf k x φ h = h' h := N27_4Fin.translate_eq (hT h)
  apply propext
  show chd b k x φ h ∈ S ↔ _
  unfold chd
  rw [h3, h1]; rfl

/-- **The laws of the lines from `x` and from `a * x` differ by a dilation.** -/
theorem far_dil (hk : flowing k) {l r x a M : ℝ} (ha : 0 < a) (hx : ((two l r).word k x φ).legal) (hax : ((two l r).word k (a*x) φ).legal) :
    (two l r).law {h | chd (two l r) k (a*x) φ h ∈ Far (a*x) (a*M)} = (two l r).law {h | chd (two l r) k x φ h ∈ Far x M} := by
  rw [line_law hk (two_valid _ _) _ (meas_far _ _), line_law hk (two_valid _ _) _ (meas_far _ _)]
  have hla := N9_5Fin.lam_pos hk.1
  have h1 : ∀ s y, 0 ≤ y → (wdil a ((two l r).word k x φ)).cum s y = ((two l r).word k (a*x) φ).cum s y := fun s y hy => by
    rw [N5_4Fin.cum_dil ha]
    have hy' : 0 ≤ y / a := div_nonneg hy ha.le
    cases s with
    | right =>
      have e1 := N5_2Fin.cum_right_lim hk.1 (two_valid l r) x φ hy'
      have e2 := N5_2Fin.cum_right_lim hk.1 (two_valid l r) (a*x) φ hy
      rw [two_limR] at e1 e2
      have e3 : y / a + x < 0 ↔ y + a * x < 0 := by
        rw [show y + a * x = a * (y / a + x) by field_simp]
        constructor <;> intro h <;> nlinarith
      rw [if_congr e3 rfl rfl, ← e2] at e1
      have := mul_left_cancel₀ hla.ne' e1; linarith
    | left =>
      have e1 := N5_2Fin.cum_left_lim hk.1 (two_valid l r) x φ hy'
      have e2 := N5_2Fin.cum_left_lim hk.1 (two_valid l r) (a*x) φ hy
      rw [two_limL] at e1 e2
      have e3 : -(y / a) + x ≤ 0 ↔ -y + a * x ≤ 0 := by
        rw [show -y + a * x = a * (-(y / a) + x) by field_simp]
        constructor <;> intro h <;> nlinarith
      rw [if_congr e3 rfl rfl, ← e2] at e1
      have := mul_left_cancel₀ (neg_ne_zero.2 hla.ne') e1; linarith
  have h2 : (wdil a ((two l r).word k x φ)).legal := ⟨N61_1.ordered_wdil ha hx.1, fun s y hy => by rw [h1 s y hy]; exact hax.2 s y hy⟩
  have hD : Measurable fun p : Curve × HField => (p.1.map (dilation a), InteractingSLE.Sec7.Lemma725RefFull.dilField ha p.2) :=
    ((N61_1.measurable_cmap (N61_1.continuous_dilation ha.ne')).comp measurable_fst).prodMk
      ((InteractingSLE.Sec7.Lemma725RefFull.measurable_dilField ha).comp measurable_snd)
  rw [← N27_4Fin.paired_eq_of_cum ⟨hk.1, hk.2.le⟩ h2 hax h1, ← ExtWangWuLevel.paired_dil hk.1 hx.1 ha,
    Measure.map_apply hD (measurable_fst (meas_far _ _))]
  congr 1
  ext p
  show (p.1.map (dilation a)).trace ⊆ _ ↔ p.1.trace ⊆ _
  rw [trace_map' (N61_1.continuous_dilation ha.ne').continuousOn, image_subset_iff]
  refine forall₂_congr fun q _ => ?_
  induction q using OnePoint.rec with
  | infty => exact ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
  | coe z =>
    have e1 : dilation a (z : Sph) = pt ((a:ℂ) * z) := rfl
    show (dilation a (z : Sph) = pole ∨ _) ↔ ((z:Sph) = pole ∨ _)
    rw [e1]
    have e2 : ‖value (pt ((a:ℂ) * z)) + ((a*x : ℝ) : ℂ)‖ = a * ‖value (z:Sph) + (x:ℂ)‖ := by
      show ‖(a:ℂ) * z + ((a*x : ℝ) : ℂ)‖ = a * ‖z + (x:ℂ)‖
      rw [Complex.ofReal_mul, ← mul_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    rw [e2, mul_le_mul_iff_right₀ ha]
    simp only [show (pt ((a:ℂ) * z) = pole) = False from eq_false (OnePoint.coe_ne_infty _), show ((z:Sph) = pole) = False from eq_false (OnePoint.coe_ne_infty _)]

/-- The shifted field is read measurably, also in the point. -/
theorem mvf_crnF (k φ x : ℝ) (h : HField) : mvf k x φ h = crnF k (-φ) x h := by
  unfold mvf crnF moveField
  have h1 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := fun w : ℂ => w + ((x:ℝ):ℂ)) (g := fun _ => φ * chi k) (g' := fun _ => 0) (by fun_prop)
    (fun _ _ _ _ e => add_right_cancel e) (fun w hw => (N27_3K4.add_mem x).2 hw) continuousOn_const (-(-φ * chi k)) (φ * chi k) (fun _ _ => by simp) h
  have h2 := N21_2Fin.pullAdd_shift (U := hWin) (V := hWin) (f := fun w : ℂ => w + ((x:ℝ):ℂ)) (g := fun _ => 0) (g' := fun _ => 0) (by fun_prop)
    (fun _ _ _ _ e => add_right_cancel e) (fun w hw => (N27_3K4.add_mem x).2 hw) continuousOn_const (-(-φ * chi k)) 0 (fun _ _ => by simp) h
  rw [show -(-φ * chi k) - φ * chi k = 0 by ring, N25_2Pin.shift_zero] at h1
  rw [sub_zero] at h2
  exact h1.symm.trans h2

theorem meas_chd (hk : flowing k) {b : Steps} {x : ℝ} : Measurable (chd b k x φ) := by
  have h1 : Measurable fun h : HField => crnF k (-φ) x h := meas_crn1 k (-φ) x
  have h2 : Measurable (mvf k x φ) := by rwa [show mvf k x φ = fun h => crnF k (-φ) x h from funext fun h => mvf_crnF k φ x h]
  exact (N15_6.fieldGraph_graphPath hk.1 (N5_2.word_ordered b k x φ)).1.comp h2

/-- **Some line stays far away.** -/
theorem reach (hk : flowing k) {l r : ℝ} (hl : l + φ * chi k < lam k) (hr : |r + φ * chi k| < lam k) {ξ : ℕ → ℝ} (h0 : ∀ n, 0 < ξ n) (ht : Tendsto ξ atTop atTop) :
    ∀ᵐ g ∂(two l r).law, ∀ M : ℕ, ∃ n, chd (two l r) k (ξ n) φ g ∈ Far (ξ n) M := by
  have hP : IsProbabilityMeasure (two l r).law := N42_1Fin.prob_law hk (two_valid l r)
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  have hleg : ∀ x : ℝ, 0 < x → ((two l r).word k x φ).legal := fun x hx => two_legal hk.1 hl (fun _ => hr2) (fun h => absurd h (not_lt.2 hx.le)) hr1
  refine ae_all_iff.2 fun M => ?_
  let B : ℕ → Set HField := fun m => {g | chd (two l r) k 1 φ g ∉ Far 1 (1 / ((m:ℝ) + 1))}
  have mB : ∀ m, MeasurableSet (B m) := fun m => (meas_chd hk (meas_far _ _)).compl
  have hBa : Antitone B := fun m n hmn g hg h => hg fun p hp => (h hp).imp id fun h2 => le_trans (one_div_le_one_div_of_le (by positivity) (by gcongr)) h2
  have hB0 : (two l r).law (⋂ m, B m) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_miss hk (two_valid l r) (hleg 1 one_pos) (y := -1) (by norm_num)] with g hg h
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 ((N12_1Fin.closed_trace (chd (two l r) k 1 φ g)).isOpen_compl.preimage OnePoint.continuous_coe) (-1:ℂ)
      (by show ((-1:ℂ):Sph) ∉ _; have e : realPt (-1) = ((-1:ℂ):Sph) := by show pt _ = _; push_cast; rfl
          rwa [← e])
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine mem_iInter.1 h m fun p hp => ?_
    induction p using OnePoint.rec with
    | infty => exact .inl rfl
    | coe z =>
      refine .inr (not_lt.1 fun h2 => h1 (a := z) ?_ hp)
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
      have h3 : ‖z + ((1:ℝ):ℂ)‖ < 1 / ((m:ℝ) + 1) := h2
      rw [Complex.ofReal_one] at h3; exact h3.trans hm
  have hlim := tendsto_measure_iInter_atTop (μ := (two l r).law) (fun m => (mB m).nullMeasurableSet) hBa ⟨0, measure_ne_top _ _⟩
  rw [hB0] at hlim
  show (two l r).law {g | ¬ ∃ n, chd (two l r) k (ξ n) φ g ∈ Far (ξ n) M} = 0
  refine le_antisymm (ge_of_tendsto' hlim fun m => ?_) bot_le
  obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop (M * ((m:ℝ) + 1))).exists
  have hn0 := h0 n
  have hq : (M:ℝ) / ξ n ≤ 1 / ((m:ℝ) + 1) := by
    rw [div_le_div_iff₀ hn0 (by positivity), one_mul]; exact hn
  have e := far_dil hk (l := l) (r := r) (x := 1) (M := M / ξ n) hn0 (hleg 1 one_pos) (hleg _ (by rw [mul_one]; exact hn0))
  rw [mul_one, mul_div_cancel₀ _ hn0.ne'] at e
  calc (two l r).law {g | ¬ ∃ n, chd (two l r) k (ξ n) φ g ∈ Far (ξ n) M}
      ≤ (two l r).law {g | chd (two l r) k (ξ n) φ g ∈ Far (ξ n) M}ᶜ := measure_mono fun g hg h => hg ⟨n, h⟩
    _ = (two l r).law {g | chd (two l r) k 1 φ g ∈ Far 1 (M / ξ n)}ᶜ := by
        have a1 : MeasurableSet {g | chd (two l r) k (ξ n) φ g ∈ Far (ξ n) M} := meas_chd hk (meas_far _ _)
        have a2 : MeasurableSet {g | chd (two l r) k 1 φ g ∈ Far 1 (M / ξ n)} := meas_chd hk (meas_far _ _)
        rw [prob_compl_eq_one_sub a1, prob_compl_eq_one_sub a2, e]
    _ ≤ (two l r).law (B m) := measure_mono fun g hg h => hg fun p hp => (h hp).imp id fun h2 => hq.trans h2

end IGBlueprint.Lib.N62_6Fin
