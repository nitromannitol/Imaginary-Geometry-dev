import IGBlueprint.Lib.N76_4Totals
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Node 76.4: the bridge of the bead process ending at `(ℓ,ℓ)` exists. The windows
`[T - T/2^m, T - T/2^(m+1))` are sampled one after another, each with the weight given by the
density of what remains. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Preorder
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_4Poisson

variable {γ : ℝ} {P : Measure BeadSequence} [IsProbabilityMeasure P]
  {N : Measure (Fld quantumStrip)} {q : ℝ → ℝ × ℝ → ℝ}

def cut (T : ℝ) (m : ℕ) : ℝ := T - T / 2 ^ m

def win (T : ℝ) (m : ℕ) : Set ℝ := Ico (cut T m) (cut T (m + 1)) ∩ Ioi 0

theorem cut_zero (T : ℝ) : cut T 0 = 0 := by simp [cut]

theorem cut_strictMono {T : ℝ} (hT : 0 < T) : StrictMono (cut T) := fun a b h => by
  have h2 : (2 : ℝ) ^ a < 2 ^ b := pow_lt_pow_right₀ one_lt_two h
  have := div_lt_div_of_pos_left hT (by positivity) h2
  unfold cut
  linarith

theorem cut_lt {T : ℝ} (hT : 0 < T) (m : ℕ) : cut T m < T :=
  sub_lt_self T (by positivity)

theorem cut_nonneg {T : ℝ} (hT : 0 < T) (m : ℕ) : 0 ≤ cut T m := by
  have := (cut_strictMono hT).monotone (Nat.zero_le m)
  rwa [cut_zero] at this

theorem cut_succ_pos {T : ℝ} (hT : 0 < T) (m : ℕ) : 0 < cut T (m + 1) :=
  (cut_nonneg hT m).trans_lt (cut_strictMono hT (Nat.lt_succ_self m))

theorem win_subset_Ioi (T : ℝ) (m : ℕ) : win T m ⊆ Ioi 0 := inter_subset_right

theorem measurableSet_win (T : ℝ) (m : ℕ) : MeasurableSet (win T m) :=
  measurableSet_Ico.inter measurableSet_Ioi

theorem union_win {T : ℝ} (hT : 0 < T) (m : ℕ) :
    Ioo 0 (cut T m) ∪ win T m = Ioo 0 (cut T (m + 1)) := by
  have h1 := cut_strictMono hT (Nat.lt_succ_self m)
  have h0 := cut_nonneg hT m
  ext t
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨h.1, h.2.trans h1⟩
    · exact ⟨h', h.2⟩
  · intro h
    by_cases hc : t < cut T m
    · exact Or.inl ⟨h.1, hc⟩
    · exact Or.inr ⟨⟨not_lt.1 hc, h.2⟩, h.1⟩

theorem disjoint_win (T : ℝ) (m : ℕ) : Disjoint (Ioo 0 (cut T m)) (win T m) :=
  disjoint_left.2 fun _ h1 h2 => h1.2.not_ge h2.1.1

theorem win_disjoint_of_lt {T : ℝ} (hT : 0 < T) {i j : ℕ} (h : i < j) {t : ℝ}
    (hi : t ∈ win T i) (hj : t ∈ win T j) : False :=
  absurd (hi.1.2.trans_le (((cut_strictMono hT).monotone (Nat.succ_le_of_lt h)).trans hj.1.1))
    (lt_irrefl t)

theorem win_index {T : ℝ} (hT : 0 < T) {i j : ℕ} {t : ℝ}
    (hi : t ∈ win T i) (hj : t ∈ win T j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (win_disjoint_of_lt hT h hi hj).elim
  · exact h
  · exact (win_disjoint_of_lt hT h hj hi).elim

/-- Two disjoint windows are filled by two independent samples. -/
theorem Wedge.merge (hw : Wedge γ P N q) {S K : Set ℝ} (hS : MeasurableSet S)
    (hK : MeasurableSet K) (hd : Disjoint S K)
    {G : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ D, G (part (S ∪ K) D) ∂P = ∫⁻ D₁, ∫⁻ D₂, G (part S D₁ + part K D₂) ∂P ∂P := by
  haveI := hw.prob
  haveI := hw.sigma
  have h : P.map (fun D => (part S D, part K D)) =
      (P.map fun D => part S D).prod (P.map fun D => part K D) :=
    split measurable_beadMeasure hw.counts (hS.prod MeasurableSet.univ)
      (hK.prod MeasurableSet.univ) (hd.set_prod_left _ _)
  have hadd : Measurable fun p : Measure (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) =>
      G (p.1 + p.2) := hG.comp (measurable_fst.add measurable_snd)
  have h1 : ∫⁻ D, G (part (S ∪ K) D) ∂P =
      ∫⁻ p, G (p.1 + p.2) ∂P.map (fun D => (part S D, part K D)) := by
    rw [lintegral_map hadd (show Measurable fun D => (part S D, part K D) from
      (measurable_part hS).prodMk (measurable_part hK))]
    exact lintegral_congr fun D => by rw [part_union hK hd]
  rw [h1, h, lintegral_prod _ hadd.aemeasurable, lintegral_map hadd.lintegral_prod_right'
    (measurable_part hS)]
  exact lintegral_congr fun D₁ => lintegral_map (hG.comp (measurable_const_add _))
    (measurable_part hK)

/-- Averaging the density over a window of length `d` adds `d` to the time. -/
theorem Wedge.step (hw : Wedge γ P N q) {K : Set ℝ} (hKm : MeasurableSet K) (hK : K ⊆ Ioi 0)
    {a d τ : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hae : K =ᵐ[volume] Ioo a (a + d)) (hτ : 0 < τ)
    (r : ℝ × ℝ) :
    ∫⁻ D, ENNReal.ofReal (q τ (r - totals γ (part K D))) ∂P = ENNReal.ofReal (q (d + τ) r) := by
  have hm : Measurable fun y : ℝ × ℝ => ENNReal.ofReal (q τ (r - y)) :=
    (hw.measurable_ofReal hτ).comp (measurable_const.sub measurable_id)
  have h1 := lintegral_map (μ := P) hm (show Measurable fun D => totals γ (part K D) from
    (measurable_totals γ).comp (measurable_part hKm))
  rw [hw.law_totals hKm hK ha hd hae, lintegral_withDensity_eq_lintegral_mul _
    (hw.measurable_ofReal hd) hm] at h1
  rw [← h1, hw.chapman hd hτ, ofReal_integral_eq_lintegral_ofReal (hw.integrable_conv hd hτ r)
    (ae_of_all _ fun x => mul_nonneg (hw.nonneg hd _) (hw.nonneg hτ _))]
  exact lintegral_congr fun x => (ENNReal.ofReal_mul (hw.nonneg hd _)).symm

/-- The weight of a configuration when time `τ` remains to reach `tgt`. -/
def rest (γ : ℝ) (q : ℝ → ℝ × ℝ → ℝ) (tgt : ℝ × ℝ) (Z τ : ℝ)
    (c : Measure (ℝ × Fld quantumStrip)) : ℝ≥0∞ :=
  ENNReal.ofReal (q τ (tgt - totals γ c) / Z)

theorem Wedge.measurable_rest (hw : Wedge γ P N q) (tgt : ℝ × ℝ) (Z : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Measurable (rest γ q tgt Z τ) :=
  (((hw.continuous hτ).measurable.comp
    (measurable_const.sub (measurable_totals γ))).div_const Z).ennreal_ofReal

def quadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- The density of the sample of window `m`, when `r` remains. -/
def winDens (γ : ℝ) (q : ℝ → ℝ × ℝ → ℝ) (T : ℝ) (m : ℕ) (r : ℝ × ℝ) (D : BeadSequence) : ℝ≥0∞ :=
  if r ∈ quadrant then
    ENNReal.ofReal (q (T - cut T (m + 1)) (r - totals γ (part (win T m) D)) / q (T - cut T m) r)
  else 1

theorem Wedge.measurable_winDens (hw : Wedge γ P N q) {T : ℝ} (hT : 0 < T) (m : ℕ) :
    Measurable fun p : (ℝ × ℝ) × BeadSequence => winDens γ q T m p.1 p.2 := by
  have ha : 0 < T - cut T m := sub_pos.2 (cut_lt hT m)
  have hb : 0 < T - cut T (m + 1) := sub_pos.2 (cut_lt hT _)
  refine Measurable.ite (measurable_fst (measurableSet_Ioi.prod measurableSet_Ioi)) ?_
    measurable_const
  refine Measurable.ennreal_ofReal (Measurable.div ?_ ?_)
  · exact (hw.continuous hb).measurable.comp (measurable_fst.sub
      (((measurable_totals γ).comp (measurable_part (measurableSet_win T m))).comp measurable_snd))
  · exact (hw.continuous ha).measurable.comp measurable_fst

theorem Wedge.lintegral_winDens (hw : Wedge γ P N q) {T : ℝ} (hT : 0 < T) (m : ℕ) (r : ℝ × ℝ) :
    ∫⁻ D, winDens γ q T m r D ∂P = 1 := by
  haveI := hw.prob
  unfold winDens
  split_ifs with hr
  swap
  · simp
  have h1 := cut_strictMono hT (Nat.lt_succ_self m)
  have ha : 0 < T - cut T m := sub_pos.2 (cut_lt hT m)
  have hb : 0 < T - cut T (m + 1) := sub_pos.2 (cut_lt hT _)
  have hZ : 0 < q (T - cut T m) r := hw.dens.2.2.2 _ r.1 r.2 ha hr.1 hr.2
  have hae : win T m =ᵐ[volume] Ioo (cut T m) (cut T m + (cut T (m + 1) - cut T m)) := by
    rw [add_sub_cancel]
    have e : win T m = Ioo 0 (cut T (m + 1)) \ Ioo 0 (cut T m) := by
      rw [← union_win hT m, union_diff_left, (disjoint_win T m).symm.sdiff_eq_left]
    have e2 : Ioo (cut T m) (cut T (m + 1)) ⊆ win T m := fun t ht =>
      ⟨⟨ht.1.le, ht.2⟩, (cut_nonneg hT m).trans_lt ht.1⟩
    have e3 : win T m ⊆ Ico (cut T m) (cut T (m + 1)) := inter_subset_left
    exact (ae_eq_of_subset_of_measure_ge e2 ((measure_mono e3).trans
      (by rw [Real.volume_Ico, Real.volume_Ioo])) measurableSet_Ioo.nullMeasurableSet
      ((measure_mono e3).trans_lt measure_Ico_lt_top).ne).symm
  simp only [div_eq_mul_inv, ENNReal.ofReal_mul (hw.nonneg hb _)]
  rw [lintegral_mul_const _ (show Measurable fun D =>
      ENNReal.ofReal (q (T - cut T (m + 1)) (r - totals γ (part (win T m) D))) from
      (hw.measurable_ofReal hb).comp (measurable_const.sub
        ((measurable_totals γ).comp (measurable_part (measurableSet_win T m))))),
    hw.step (measurableSet_win T m) (win_subset_Ioi T m) (cut_nonneg hT m) (sub_pos.2 h1) hae hb]
  have e : cut T (m + 1) - cut T m + (T - cut T (m + 1)) = T - cut T m := by ring
  rw [e, ← ENNReal.ofReal_mul (hw.nonneg ha _), mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- The configuration of the first `n+1` windows. -/
def comb (T : ℝ) (n : ℕ) (x : ℕ → BeadSequence) : Measure (ℝ × Fld quantumStrip) :=
  ∑ i ∈ Finset.range (n + 1), part (win T i) (x i)

def pastSum (T : ℝ) (n : ℕ) (p : Π _ : Finset.Iic n, BeadSequence) :
    Measure (ℝ × Fld quantumStrip) :=
  ∑ i : Finset.Iic n, part (win T i) (p i)

theorem pastSum_frestrictLe (T : ℝ) (n : ℕ) (x : ℕ → BeadSequence) :
    pastSum T n (frestrictLe (π := fun _ : ℕ => BeadSequence) n x) = comb T n x := by
  unfold pastSum comb
  rw [Nat.range_succ_eq_Iic]
  exact Finset.sum_coe_sort (Finset.Iic n) fun i => part (win T i) (x i)

theorem comb_succ (T : ℝ) (n : ℕ) (x : ℕ → BeadSequence) :
    comb T (n + 1) x = comb T n x + part (win T (n + 1)) (x (n + 1)) :=
  Finset.sum_range_succ _ _

theorem measurable_pastSum (T : ℝ) (n : ℕ) : Measurable (pastSum T n) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_part (measurableSet_win T i)).comp (measurable_pi_apply i)

theorem measurable_comb (T : ℝ) (n : ℕ) : Measurable (comb T n) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_part (measurableSet_win T i)).comp (measurable_pi_apply i)

/-- The kernel sampling window `n+1` after the first `n+1` windows. -/
def stepKernel (γ : ℝ) (P : Measure BeadSequence) [IsProbabilityMeasure P] (q : ℝ → ℝ × ℝ → ℝ) (T : ℝ) (tgt : ℝ × ℝ)
    (n : ℕ) : Kernel (Π _ : Finset.Iic n, BeadSequence) BeadSequence :=
  (Kernel.const _ P).withDensity fun p D => winDens γ q T (n + 1) (tgt - totals γ (pastSum T n p)) D

theorem Wedge.measurable_stepDens (hw : Wedge γ P N q) {T : ℝ} (hT : 0 < T) (tgt : ℝ × ℝ)
    (n : ℕ) : Measurable (Function.uncurry fun p D =>
      winDens γ q T (n + 1) (tgt - totals γ (pastSum T n p)) D) :=
  (hw.measurable_winDens hT (n + 1)).comp
    ((measurable_const.sub (((measurable_totals γ).comp (measurable_pastSum T n)).comp
      measurable_fst)).prodMk measurable_snd)

theorem Wedge.stepKernel_apply (hw : Wedge γ P N q) {T : ℝ} (hT : 0 < T) (tgt : ℝ × ℝ) (n : ℕ)
    (p : Π _ : Finset.Iic n, BeadSequence) :
    stepKernel γ P q T tgt n p =
      P.withDensity (winDens γ q T (n + 1) (tgt - totals γ (pastSum T n p))) := by
  haveI := hw.prob
  rw [stepKernel, Kernel.withDensity_apply _ (hw.measurable_stepDens hT tgt n),
    Kernel.const_apply]

theorem Wedge.markov (hw : Wedge γ P N q) {T : ℝ} (hT : 0 < T) (tgt : ℝ × ℝ) (n : ℕ) :
    IsMarkovKernel (stepKernel γ P q T tgt n) := by
  refine ⟨fun p => ⟨?_⟩⟩
  rw [hw.stepKernel_apply hT, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    hw.lintegral_winDens hT]

/-- The product of the weight and the density of the next window is the next weight. -/
theorem Wedge.rest_mul_winDens (hw : Wedge γ P N q) {T : ℝ} (hT : 0 < T) {tgt : ℝ × ℝ} {Z : ℝ}
    (hZ : 0 < Z) (m : ℕ) (c : Measure (ℝ × Fld quantumStrip)) (D : BeadSequence)
    (hc : ∀ s, mass γ s c ≠ ⊤) (he : ∀ s, mass γ s (part (win T m) D) ≠ ⊤) :
    rest γ q tgt Z (T - cut T m) c * winDens γ q T m (tgt - totals γ c) D =
      rest γ q tgt Z (T - cut T (m + 1)) (c + part (win T m) D) := by
  have ha : 0 < T - cut T m := sub_pos.2 (cut_lt hT m)
  have hb : 0 < T - cut T (m + 1) := sub_pos.2 (cut_lt hT _)
  have hadd : tgt - totals γ (c + part (win T m) D) =
      tgt - totals γ c - totals γ (part (win T m) D) := by
    rw [totals_add γ hc he, sub_sub]
  unfold rest
  rw [hadd]
  set r := tgt - totals γ c with hr
  by_cases h : r ∈ quadrant
  · have hpos : 0 < q (T - cut T m) r := hw.dens.2.2.2 _ r.1 r.2 ha h.1 h.2
    rw [winDens, if_pos h, ← ENNReal.ofReal_mul (div_nonneg hpos.le hZ.le)]
    congr 1
    field_simp
  · have h' : r.1 ≤ 0 ∨ r.2 ≤ 0 := by
      rw [quadrant, mem_prod, mem_Ioi, mem_Ioi, not_and_or, not_lt, not_lt] at h
      exact h
    have h'' : (r - totals γ (part (win T m) D)).1 ≤ 0 ∨
        (r - totals γ (part (win T m) D)).2 ≤ 0 := by
      refine h'.imp (fun h1 => ?_) fun h2 => ?_
      · exact (sub_le_self _ ENNReal.toReal_nonneg).trans h1
      · exact (sub_le_self _ ENNReal.toReal_nonneg).trans h2
    rw [hw.zero ha h', hw.zero hb h'', zero_div, ENNReal.ofReal_zero, zero_mul]

theorem Wedge.ae_mass_Ioo (hw : Wedge γ P N q) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ D ∂P, ∀ s, mass γ s (part (Ioo 0 t) D) ≠ ⊤ :=
  hw.ae_mass_ne_top measurableSet_Ioo Ioo_subset_Ioi_self le_rfl ht (by rw [zero_add])

theorem Wedge.ae_mass_win (hw : Wedge γ P N q) {T : ℝ} (hT : 0 < T) (m : ℕ) :
    ∀ᵐ D ∂P, ∀ s, mass γ s (part (win T m) D) ≠ ⊤ := by
  filter_upwards [hw.ae_mass_Ioo (cut_succ_pos hT m)] with D h s
  refine ne_top_of_le_ne_top (h s) (lintegral_mono' ?_ le_rfl)
  exact Measure.restrict_mono (prod_mono (union_win hT m ▸ subset_union_right) Subset.rfl) le_rfl

/-- The law of the windows sampled one after another. -/
def chain (γ : ℝ) (P : Measure BeadSequence) [IsProbabilityMeasure P] (q : ℝ → ℝ × ℝ → ℝ) (T : ℝ) (tgt : ℝ × ℝ)
    [∀ n, IsMarkovKernel (stepKernel γ P q T tgt n)] : Measure (ℕ → BeadSequence) :=
  Kernel.trajMeasure (X := fun _ => BeadSequence) (P.withDensity (winDens γ q T 0 tgt))
    (stepKernel γ P q T tgt)

theorem Wedge.start_prob (hw : Wedge γ P N q) {T : ℝ} (hT : 0 < T) (tgt : ℝ × ℝ) :
    IsProbabilityMeasure (P.withDensity (winDens γ q T 0 tgt)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hw.lintegral_winDens hT]⟩

theorem map_zero_trajMeasure (μ₀ : Measure BeadSequence)
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, BeadSequence) BeadSequence)
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => BeadSequence) μ₀ κ).map (fun x => x 0) = μ₀ := by
  set e := MeasurableEquiv.piUnique fun _ : Finset.Iic 0 => BeadSequence with he
  have h1 : (Kernel.trajMeasure (X := fun _ => BeadSequence) μ₀ κ).map
      (frestrictLe (π := fun _ => BeadSequence) 0) = μ₀.map e.symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have h2 : (fun x : ℕ → BeadSequence => x 0) =
      e ∘ frestrictLe (π := fun _ => BeadSequence) 0 := by
    funext x
    have : (default : Finset.Iic 0) = ⟨0, Finset.mem_Iic.2 le_rfl⟩ := Subsingleton.elim _ _
    simp [he, this]
  rw [h2, ← Measure.map_map e.measurable (by fun_prop), h1,
    Measure.map_map e.measurable e.symm.measurable]
  simp

variable {T : ℝ} {tgt : ℝ × ℝ} {Z : ℝ}

/-- The law of the first `n+1` windows is the weighted law of the wedge up to that time. -/
theorem Wedge.lintegral_comb (hw : Wedge γ P N q) (hT : 0 < T) (hZ : Z = q T tgt) (hZ0 : 0 < Z)
    (htgt : tgt ∈ quadrant) [∀ n, IsMarkovKernel (stepKernel γ P q T tgt n)] (n : ℕ)
    {F : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (comb T n x) ∂chain γ P q T tgt =
      ∫⁻ D, rest γ q tgt Z (T - cut T (n + 1)) (part (Ioo 0 (cut T (n + 1))) D) *
        F (part (Ioo 0 (cut T (n + 1))) D) ∂P := by
  haveI := hw.prob
  haveI := hw.start_prob hT tgt
  induction n generalizing F with
  | zero =>
    have e1 : win T 0 = Ioo 0 (cut T 1) := by
      rw [← union_win hT 0, cut_zero, Ioo_self, empty_union]
    have hm : Measurable fun D => F (part (win T 0) D) :=
      hF.comp (measurable_part (measurableSet_win T 0))
    have hc : ∀ x : ℕ → BeadSequence, comb T 0 x = part (win T 0) (x 0) := fun x => by
      rw [comb, Finset.sum_range_one]
    have h1 : ∫⁻ x, F (comb T 0 x) ∂chain γ P q T tgt =
        ∫⁻ D, F (part (win T 0) D) ∂(P.withDensity (winDens γ q T 0 tgt)) := by
      conv_rhs => rw [← map_zero_trajMeasure (P.withDensity (winDens γ q T 0 tgt))
        (stepKernel γ P q T tgt), lintegral_map hm (measurable_pi_apply 0)]
      simp only [hc]
      rfl
    have hd : Measurable (winDens γ q T 0 tgt) :=
      (hw.measurable_winDens hT 0).comp (measurable_const.prodMk measurable_id)
    rw [h1, lintegral_withDensity_eq_lintegral_mul _ hd hm, zero_add]
    refine lintegral_congr fun D => ?_
    have h2 : winDens γ q T 0 tgt D =
        rest γ q tgt Z (T - cut T 1) (part (Ioo 0 (cut T 1)) D) := by
      rw [winDens, if_pos htgt, zero_add, cut_zero, sub_zero, ← hZ, e1, rest]
    rw [Pi.mul_apply, h2, e1]
  | succ n ih =>
    set s := cut T (n + 1) with hs
    have hs0 : 0 < s := cut_succ_pos hT n
    have hb : 0 < T - cut T (n + 2) := sub_pos.2 (cut_lt hT _)
    have ha : 0 < T - s := sub_pos.2 (cut_lt hT _)
    set w := win T (n + 1) with hwin
    have hwm : MeasurableSet w := measurableSet_win T _
    have hFa : Measurable fun p : (Π _ : Finset.Iic n, BeadSequence) × BeadSequence =>
        F (pastSum T n p.1 + part w p.2) :=
      hF.comp (((measurable_pastSum T n).comp measurable_fst).add
        ((measurable_part hwm).comp measurable_snd))
    have hpair : Measurable fun x : ℕ → BeadSequence =>
        (frestrictLe (π := fun _ => BeadSequence) n x, x (n + 1)) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have h1 : ∫⁻ x, F (comb T (n + 1) x) ∂chain γ P q T tgt =
        ∫⁻ p, ∫⁻ D, F (pastSum T n p + part w D) ∂(stepKernel γ P q T tgt n p)
          ∂((chain γ P q T tgt).map (frestrictLe (π := fun _ => BeadSequence) n)) := by
      haveI : IsProbabilityMeasure (chain γ P q T tgt) := by
        unfold chain
        infer_instance
      rw [← Measure.lintegral_compProd hFa]
      unfold chain
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        lintegral_map hFa hpair]
      exact lintegral_congr fun x => by rw [comb_succ, pastSum_frestrictLe, ← hwin]
    set H : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun c =>
      ∫⁻ D, winDens γ q T (n + 1) (tgt - totals γ c) D * F (c + part w D) ∂P with hH
    have hunc : Measurable fun p : Measure (ℝ × Fld quantumStrip) × BeadSequence =>
        winDens γ q T (n + 1) (tgt - totals γ p.1) p.2 * F (p.1 + part w p.2) :=
      ((hw.measurable_winDens hT (n + 1)).comp ((measurable_const.sub
        ((measurable_totals γ).comp measurable_fst)).prodMk measurable_snd)).mul
        (hF.comp (measurable_fst.add ((measurable_part hwm).comp measurable_snd)))
    have hHm : Measurable H := hunc.lintegral_prod_right'
    have h2 : ∀ p, ∫⁻ D, F (pastSum T n p + part w D) ∂(stepKernel γ P q T tgt n p) =
        H (pastSum T n p) := by
      intro p
      rw [hw.stepKernel_apply hT, lintegral_withDensity_eq_lintegral_mul]
      · rfl
      · exact (hw.measurable_winDens hT (n + 1)).comp (measurable_const.prodMk measurable_id)
      · exact hF.comp ((measurable_part hwm).const_add _)
    rw [h1]
    simp only [h2]
    rw [lintegral_map (show Measurable fun p => H (pastSum T n p) from
      hHm.comp (measurable_pastSum T n)) (measurable_frestrictLe n)]
    simp only [pastSum_frestrictLe]
    rw [ih hHm]
    set G : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun c =>
      rest γ q tgt Z (T - cut T (n + 2)) c * F c with hG
    have hGm : Measurable G := (hw.measurable_rest tgt Z hb).mul hF
    have h3 : ∫⁻ D, G (part (Ioo 0 (cut T (n + 2))) D) ∂P =
        ∫⁻ D₁, ∫⁻ D₂, G (part (Ioo 0 s) D₁ + part w D₂) ∂P ∂P := by
      rw [← union_win hT (n + 1)]
      exact hw.merge measurableSet_Ioo hwm (disjoint_win T _) hGm
    refine Eq.trans ?_ h3.symm
    refine lintegral_congr_ae ?_
    filter_upwards [hw.ae_mass_Ioo hs0] with D₁ h4
    obtain ⟨c, hc⟩ : ∃ c, c = part (Ioo 0 s) D₁ := ⟨_, rfl⟩
    rw [← hc] at h4 ⊢
    have h5 : Measurable fun D₂ => winDens γ q T (n + 1) (tgt - totals γ c) D₂ * F (c + part w D₂) :=
      ((hw.measurable_winDens hT (n + 1)).comp (measurable_prodMk_left (x := tgt - totals γ c))).mul
        (hF.comp ((measurable_part hwm).const_add c))
    simp only [hH]
    rw [← lintegral_const_mul (μ := P) (rest γ q tgt Z (T - s) c) h5]
    refine lintegral_congr_ae ?_
    filter_upwards [hw.ae_mass_win hT (n + 1)] with D₂ h6
    have h7 := hw.rest_mul_winDens hT hZ0 (tgt := tgt) (n + 1) c D₂ h4 h6
    rw [← mul_assoc]
    exact congrArg (· * F (c + part w D₂)) h7

end IGBlueprint.Lib.N76_4Poisson
