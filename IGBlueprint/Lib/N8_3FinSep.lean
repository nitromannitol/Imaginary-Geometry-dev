import IGBlueprint.Lib.N8_3FinSub
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N61_1U
import InteractingSLE.Spec.Zhan.WordsSublinear
import InteractingSLE.Spec.Supplement.GW2NvMeas

/-!
# Node 8.3: a time at which the driver is far from both images

`exists_sep`: for a word whose totals exceed `-2` on both sides, and for every `K`, there are
arbitrarily large times at which, outside an event of small probability, either the lifetime is
finite or the driver is at distance at least `K` from the images of `0+` and of `0-`. The total time
spent with a gap below `K` up to `T` is `o(T)` by `occupation` and `image_sublinear`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.N6_3 InteractingSLE.Theorem14.GW2Nv

/-- The driver and the force values are continuous. -/
def Cts (a : Drive) : Prop := Continuous a.W ∧ ∀ s i, Continuous (a.V s i)

open Classical in
theorem measurableSet_cts : MeasurableSet {a : Drive | Cts a} := by
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  have h1 : Measurable fun d : Drive => decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hD))
  convert h1 (measurableSet_singleton true) using 1
  ext d
  simp [Cts]

theorem measurable_drive_W (t : ℝ≥0) : Measurable fun d : Drive => d.W t := by
  classical
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp hD)

theorem measurable_drive_life : Measurable fun d : Drive => d.life := by
  classical
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hD))

/-- Infinite lifetime, and one of the two gaps is less than `K`. -/
def Tight (K : ℝ) (t : ℝ≥0) : Set Drive :=
  {a | a.life = ⊤ ∧ Cts a ∧ (gapR a.realDriver t < K ∨ gapL a.realDriver t < K)}

theorem measurableSet_tight (K : ℝ) :
    MeasurableSet {p : ℝ≥0 × Drive | p.2 ∈ Tight K p.1} := by
  classical
  set cW : ℝ≥0 → ℝ≥0 × Drive → ℝ := fun t p => if Cts p.2 then p.2.W t else 0 with hcW
  have hCm : MeasurableSet {p : ℝ≥0 × Drive | Cts p.2} := measurable_snd measurableSet_cts
  have hm : ∀ t, Measurable (cW t) := fun t =>
    Measurable.ite hCm ((measurable_drive_W t).comp measurable_snd) measurable_const
  have hc : ∀ p, Continuous (cW · p) := fun p => by
    by_cases h : Cts p.2
    · simpa only [hcW, ite_eq_left h] using h.1
    · simpa only [hcW, ite_eq_right h] using continuous_const
  have h1 := measurable_rightImg_at hm hc (measurable_const (a := (0 : ℝ))) measurable_fst
  have h2 := measurable_rightImg_at (W := fun t p => -cW t p) (fun t => (hm t).neg)
    (fun p => (hc p).neg) (measurable_const (a := (0 : ℝ))) measurable_fst
  have h3 := measurable_path_at hm hc measurable_fst
  have e : {p : ℝ≥0 × Drive | p.2 ∈ Tight K p.1} = {p | p.2.life = ⊤} ∩ ({p | Cts p.2} ∩
      ({p | rightImg (fun v : ℝ => cW v.toNNReal p) 0 p.1 - cW p.1 p < K} ∪
        {p | rightImg (fun v : ℝ => -cW v.toNNReal p) 0 p.1 + cW p.1 p < K})) := by
    ext p
    simp only [Tight, mem_ofPred_eq, mem_inter_iff, mem_union]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    simp only [hcW, ite_eq_left h, gapR, gapL]
    have : p.2.realDriver p.1 = p.2.W p.1 := congrArg p.2.W (Real.toNNReal_coe)
    rw [this]
    rfl
  rw [e]
  exact ((measurable_drive_life.comp measurable_snd) (measurableSet_singleton _)).inter
    (hCm.inter ((measurableSet_lt (h1.sub h3) measurable_const).union
      (measurableSet_lt (h2.add h3) measurable_const)))

theorem measurableSet_tight_at (K : ℝ) (t : ℝ≥0) : MeasurableSet (Tight K t) :=
  measurable_prodMk_left (measurableSet_tight K)

/-- The time spent in `Tight K` during `(0, T]`. -/
def occ (K T : ℝ) (a : Drive) : ℝ≥0∞ := volume {s : ℝ | s ∈ Ioc 0 T ∧ a ∈ Tight K s.toNNReal}

theorem sum_total_left (w : Word) : ∑ i, w.ρL i = w.total .left := rfl
theorem sum_total_right (w : Word) : ∑ i, w.ρR i = w.total .right := rfl

theorem total_more (w : Word) (s : Side) : (seeded w).total s = w.total s := by
  have h : ∀ (v : Word), v.total s = ((v.atSide s).map Prod.snd).sum := fun v => by
    unfold Word.total
    simp only [List.get_eq_getElem]
    exact Fin.sum_univ_fun_getElem (v.atSide s) Prod.snd
  rw [h, h, atSide_more]
  simp

theorem occ_le {k : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ} {K : ℝ} (hK : 0 < K)
    (hp : IsIntegratedSLEPath k (seeded w).xL (seeded w).xR (seeded w).ρL (seeded w).ρR a.W
      (fun i t => a.left (seeded w) i t) (fun j t => a.right (seeded w) j t) b a.life)
    (hl : a.life = ⊤) (hc : Continuous a.W) {T : ℝ} (hT : 0 ≤ T) :
    occ K T a ≤ ENNReal.ofReal (K / 2 * rightImg (Ito.rpath a.W) 0 T) +
      ENNReal.ofReal (K / 2 * rightImg (fun s => -Ito.rpath a.W s) 0 T) := by
  rw [hl] at hp
  have h1 := occupation hp hc (j := ⟨0, Nat.succ_pos _⟩) rfl hK hT
  have h2 := occupation hp.reflect hc.neg (j := ⟨0, Nat.succ_pos _⟩)
    (by show -(0 : ℝ) = 0; exact neg_zero) hK hT
  refine le_trans (measure_mono fun s hs => ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  obtain ⟨hs, -, -, h | h⟩ := hs <;> rw [Real.coe_toNNReal _ hs.1.le] at h
  · exact .inl ⟨hs, h⟩
  · refine .inr ⟨hs, ?_⟩
    show rightImg (Ito.rpath (-a.W)) 0 s - Ito.rpath (-a.W) s < K
    have : Ito.rpath (-a.W) s = -a.realDriver s := rfl
    rw [this, sub_neg_eq_add]
    exact h

theorem exists_sep {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (ht : ∀ s, -2 < w.total s)
    {K : ℝ} (hK : 0 < K) {ε : ℝ≥0∞} (hε : 0 < ε) (T₀ : ℝ≥0) :
    ∃ t : ℝ≥0, T₀ < t ∧ stageLaw k (seeded w) (Stage.toDrive ⁻¹' Tight K t) ≤ ε := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hEv⟩, hae⟩, -, hlaw⟩ :
      IsStageLaw k (seeded w) (stageLaw k (seeded w)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk (ordered_more hw))
  have := hEv.1
  have hdm : Measurable (Stage.toDrive ∘ X) :=
    (measurable_fst.comp (comap_measurable (fun a : Stage =>
      (a.toDrive, a.η, @decide (Continuous a.η) (Classical.propDecidable _))))).comp hXm
  have htm : Measurable Stage.toDrive := measurable_fst.comp (comap_measurable (fun a : Stage =>
      (a.toDrive, a.η, @decide (Continuous a.η) (Classical.propDecidable _))))
  have hval : ∀ t, stageLaw k (seeded w) (Stage.toDrive ⁻¹' Tight K t) =
      e.law ((Stage.toDrive ∘ X) ⁻¹' Tight K t) := fun t => by
    rw [← hlaw, Measure.map_apply hXm (htm (measurableSet_tight_at K t))]
    rfl
  set G : ℕ → e.space → ℝ≥0∞ := fun n ω =>
    occ K (n + 1) ((Stage.toDrive ∘ X) ω) / ENNReal.ofReal (n + 1) with hG
  have hjm : MeasurableSet {p : ℝ × e.space | (Stage.toDrive ∘ X) p.2 ∈ Tight K p.1.toNNReal} :=
    ((measurable_real_toNNReal.comp measurable_fst).prodMk (hdm.comp measurable_snd))
      (measurableSet_tight K)
  have hocc : ∀ T : ℝ, ∀ ω, occ K T ((Stage.toDrive ∘ X) ω) = ∫⁻ s in Ioc 0 T,
      {p : ℝ × e.space | (Stage.toDrive ∘ X) p.2 ∈ Tight K p.1.toNNReal}.indicator 1 (s, ω) := by
    intro T ω
    have h1 : MeasurableSet {s : ℝ | (Stage.toDrive ∘ X) ω ∈ Tight K s.toNNReal} :=
      measurable_prodMk_right hjm
    have h2 : (fun s : ℝ => {p : ℝ × e.space |
        (Stage.toDrive ∘ X) p.2 ∈ Tight K p.1.toNNReal}.indicator (1 : ℝ × e.space → ℝ≥0∞) (s, ω)) =
        {s : ℝ | (Stage.toDrive ∘ X) ω ∈ Tight K s.toNNReal}.indicator 1 := rfl
    rw [h2, lintegral_indicator_one h1, Measure.restrict_apply h1, inter_comm]
    rfl
  have hind : Measurable ({p : ℝ × e.space |
      (Stage.toDrive ∘ X) p.2 ∈ Tight K p.1.toNNReal}.indicator (1 : ℝ × e.space → ℝ≥0∞)) :=
    measurable_one.indicator hjm
  have hoccm : ∀ T : ℝ, Measurable fun ω => occ K T ((Stage.toDrive ∘ X) ω) := fun T => by
    simp only [hocc]
    exact hind.lintegral_prod_left'
  have hswap : ∀ T : ℝ, ∫⁻ ω, occ K T ((Stage.toDrive ∘ X) ω) ∂e.law =
      ∫⁻ s in Ioc 0 T, e.law ((Stage.toDrive ∘ X) ⁻¹' Tight K s.toNNReal) := by
    intro T
    simp only [hocc]
    rw [lintegral_lintegral_swap (f := fun ω s => {p : ℝ × e.space |
      (Stage.toDrive ∘ X) p.2 ∈ Tight K p.1.toNNReal}.indicator (1 : ℝ × e.space → ℝ≥0∞) (s, ω))
      (hind.comp measurable_swap).aemeasurable]
    refine lintegral_congr fun s => ?_
    have h2 : (fun ω : e.space => {p : ℝ × e.space |
        (Stage.toDrive ∘ X) p.2 ∈ Tight K p.1.toNNReal}.indicator (1 : ℝ × e.space → ℝ≥0∞) (s, ω)) =
        ((Stage.toDrive ∘ X) ⁻¹' Tight K s.toNNReal).indicator 1 := rfl
    rw [h2, lintegral_indicator_one (hdm (measurableSet_tight_at K _))]
  have hlim : ∀ᵐ ω ∂e.law, Tendsto (fun n => G n ω) atTop (𝓝 0) := by
    filter_upwards [hEv.2.2.2.2.2, hae, Zhan.ae_abs_le_add_mul hEv.2.1] with ω hp hf hb
    by_cases hl : (X ω).life = ⊤
    · have hp' := hp
      rw [show (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ from hl] at hp'
      have hs := image_sublinear hp' hf.1.1 (by
          rw [sum_total_left, total_more]; exact ht .left) (by
          rw [sum_total_right, total_more]; exact ht .right) hb
      have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h1 := ENNReal.tendsto_ofReal ((hs.1.comp hn).const_mul (K / 2))
      have h2 := ENNReal.tendsto_ofReal ((hs.2.comp hn).const_mul (K / 2))
      have h3 := h1.add h2
      rw [mul_zero, ENNReal.ofReal_zero, add_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun _ => zero_le) fun n => ?_
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      refine (ENNReal.div_le_div_right (occ_le hK hp hl hf.1.1 hn0.le) _).trans (le_of_eq ?_)
      rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hn0, ← ENNReal.ofReal_div_of_pos hn0,
        mul_div_assoc, mul_div_assoc]
      rfl
    · refine tendsto_const_nhds.congr fun n => ?_
      have : occ K (n + 1) ((Stage.toDrive ∘ X) ω) = 0 := by
        unfold occ
        convert measure_empty (μ := (volume : Measure ℝ))
        ext s
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hl h.2.1
      rw [hG]
      show 0 = _ / _
      rw [this, ENNReal.zero_div]
  have hone : ∀ n ω, G n ω ≤ 1 := by
    intro n ω
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    refine (measure_mono (fun s hs => hs.1)).trans ?_
    rw [Real.volume_Ioc, sub_zero]
  have hDCT := tendsto_lintegral_of_dominated_convergence (μ := e.law) (F := G) (f := fun _ => 0) 1
    (fun n => (hoccm _).div_const _) (fun n => ae_of_all _ (hone n))
    (by simp) hlim
  rw [lintegral_zero] at hDCT
  have hlow : ∀ᶠ n : ℕ in atTop, ε / 2 ≤ ∫⁻ ω, G n ω ∂e.law := by
    filter_upwards [eventually_ge_atTop ⌈2 * (T₀ : ℝ)⌉₊] with n hn
    have hn1 : 2 * (T₀ : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    have h1 : ε * ENNReal.ofReal (n + 1 - T₀) ≤ ∫⁻ ω, occ K (n + 1) ((Stage.toDrive ∘ X) ω) ∂e.law := by
      rw [hswap]
      calc ε * ENNReal.ofReal (n + 1 - T₀) = ∫⁻ _ in Ioc (T₀ : ℝ) (n + 1), ε := by
            rw [setLIntegral_const, Real.volume_Ioc]
        _ ≤ ∫⁻ s in Ioc (T₀ : ℝ) (n + 1), e.law ((Stage.toDrive ∘ X) ⁻¹' Tight K s.toNNReal) := by
            refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
            rw [← hval]
            refine (hcon s.toNNReal ?_).le
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (T₀.coe_nonneg.trans hs.1.le)]
            exact hs.1
        _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc_left T₀.coe_nonneg)
    show _ ≤ ∫⁻ ω, _ / _ ∂e.law
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hoccm _)]
    refine le_trans ?_ (mul_le_mul_left h1 _)
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_inv_of_pos hn0, ← ENNReal.ofReal_mul (by linarith),
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, le_div_iff₀ hn0]
    linarith
  have h1 := ge_of_tendsto hDCT hlow
  have h2 : ε / 2 = 0 := le_antisymm h1 zero_le
  exact hε.ne' ((ENNReal.div_eq_zero_iff.1 h2).resolve_right (by norm_num))

end IGBlueprint.Lib.N8_3Fin
