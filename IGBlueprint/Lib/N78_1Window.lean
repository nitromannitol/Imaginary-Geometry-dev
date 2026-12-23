import IGBlueprint.Chordal
import InteractingSLE.Spec.Sec5.ProbCutDrift
import InteractingSLE.Spec.Ito.FiltrationBasic

/-! Away from the force points, the driver of a run is Brownian under an equivalent law (for `thin_trace`,
node 78.1): Girsanov with the drift `∑ ρ x / max (x^2) c^2`, which is bounded and is the true drift where all
gaps are at least `c`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_1Window

theorem window_bm (k : ℝ) (hk : 0 < k) (w : Word) (e : Experiment) (X : e.space → Stage)
    (hR : Runs k w e.law X) (q : ℝ≥0) (m n : ℕ) :
    ∃ Q : Measure e.space, IsProbabilityMeasure Q ∧ e.law ≪ Q ∧ ∃ β : ℝ≥0 → e.space → ℝ,
      IsBrownianReal β Q ∧ ∀ᵐ ω ∂e.law, ∀ T : ℝ≥0, T ≤ n → q ≤ T → (T : ℝ≥0∞) < (X ω).life →
        (∀ u ∈ Icc q T, ∀ s : Side, ∀ i < (w.atSide s).length, 1 / ((m : ℝ) + 1) ≤ |(X ω).W u - (X ω).V s i u|) →
        ∀ s ≤ T - q, (X ω).W (q + s) - (X ω).W q = Real.sqrt k * β s ω := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, -⟩ := hR
  obtain ⟨hB, hWa, hVLa, hVRa, hpath⟩ := hE
  set c : ℝ := 1 / ((m : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  set φ : ℝ → ℝ := fun x => x / max (x ^ 2) (c ^ 2) with hφ
  have hden : ∀ x : ℝ, 0 < max (x ^ 2) (c ^ 2) := fun x => lt_max_of_lt_right (pow_pos hc0 2)
  have hφc : Continuous φ := continuous_id.div ((continuous_pow 2).max continuous_const) fun x => (hden x).ne'
  have hφb : ∀ x, |φ x| ≤ 1 / c := by
    intro x
    rw [hφ]
    simp only [abs_div, abs_of_pos (hden x)]
    rw [div_le_div_iff₀ (hden x) hc0, one_mul]
    rcases le_total |x| c with h | h
    · calc |x| * c ≤ c * c := mul_le_mul_of_nonneg_right h hc0.le
        _ = c ^ 2 := (sq c).symm
        _ ≤ _ := le_max_right _ _
    · calc |x| * c ≤ |x| * |x| := mul_le_mul_of_nonneg_left h (abs_nonneg x)
        _ = x ^ 2 := by rw [← sq, sq_abs]
        _ ≤ _ := le_max_left _ _
  have hφe : ∀ x : ℝ, c ≤ |x| → φ x = x⁻¹ := by
    intro x hx
    have hx0 : x ≠ 0 := abs_pos.1 (hc0.trans_le hx)
    have h : c ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hc0.le hx 2
    rw [hφ]
    simp only [max_eq_left h]
    field_simp
  set ρ : Fin (w.left.length + w.right.length) → ℝ := Fin.append w.ρL w.ρR with hρ
  set W : ℝ≥0 → e.space → ℝ := fun t ω => (X ω).W t with hW
  set U : Fin (w.left.length + w.right.length) → ℝ≥0 → e.space → ℝ :=
    Fin.append (fun i t ω => (X ω).toDrive.left w i t) (fun i t ω => (X ω).toDrive.right w i t) with hU
  set G : ℝ≥0 → ℝ → (Fin (w.left.length + w.right.length) → ℝ) → ℝ :=
    fun _ x u => (∑ j, ρ j * φ (x - u j)) / Real.sqrt k with hG
  have hGc : Continuous (Sec5.uncurry3 G) := by
    refine (continuous_finsetSum _ fun j _ => continuous_const.mul (hφc.comp ?_)).div_const _
    exact (continuous_fst.comp continuous_snd).sub
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have hGb : ∀ t x u, |G t x u| ≤ (∑ j, |ρ j| * (1 / c)) / Real.sqrt k := by
    intro t x u
    rw [hG]
    simp only [abs_div, abs_of_nonneg (Real.sqrt_nonneg k)]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) (Real.sqrt_nonneg k)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hφb _) (abs_nonneg _)
  set ζ : e.space → ℝ≥0∞ := fun ω => (X ω).life with hζ
  set τ : e.space → ℝ≥0∞ := fun ω => min (ζ ω) n with hτ
  have hUa : ∀ j, AdaptedBefore F ζ (U j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [hU, Fin.append_left]
      exact hVLa i
    · simp only [hU, Fin.append_right]
      exact hVRa i
  have hτm : ∀ s : ℝ≥0, MeasurableSet[F s] {ω | τ ω ≤ s} := by
    intro s
    have h1 : MeasurableSet[F s] {ω | ζ ω ≤ s} := InteractingSLE.Ito.isStoppingTime_lifetime hWa s
    have e1 : {ω | τ ω ≤ s} = {ω | ζ ω ≤ s} ∪ {_ω | ((n : ℝ≥0) : ℝ≥0∞) ≤ s} := by
      ext ω
      simp [hτ, min_le_iff]
    rw [e1]
    exact h1.union (MeasurableSet.const _)
  have hcont : ∀ᵐ ω ∂e.law, ContinuousOn (fun s => W s ω) {s | (s : ℝ≥0∞) < ζ ω} ∧
      ∀ j, ContinuousOn (fun s => U j s ω) {s | (s : ℝ≥0∞) < ζ ω} := by
    filter_upwards [hpath] with ω hp
    obtain ⟨-, -, -, hcw, hcL, hcR, -⟩ := hp
    refine ⟨hcw, fun j => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [hU, Fin.append_left]
      exact hcL i
    · simp only [hU, Fin.append_right]
      exact hcR i
  obtain ⟨hQ, hβ, hid⟩ := Sec5.girsanov_cutDriftT (P := e.law) (𝓕 := F) (W := W) (U := U) (ζ := ζ) (τ := τ)
    (F := G) hB hGc.measurable hGb hWa hUa hτm (fun ω => min_le_left _ _) (T := (n : ℝ≥0))
    (fun ω => min_le_right _ _) hcont (Eventually.of_forall fun ω => Eventually.of_forall fun u _ _ =>
      hGc.continuousAt)
  set βt := Girsanov.girsanovProcess B (Sec5.cutDriftT τ ζ G W U) with hβt
  refine ⟨_, hQ.isProb, hQ.ac', fun s ω => βt (q + s) ω - βt q ω, hβ.1.shift q, ?_⟩
  filter_upwards [hpath, hid] with ω hp hidω T hTn hqT hTl hgap s hs
  obtain ⟨-, -, -, hcw, hcL, hcR, -, -, -, -, hiL, hiR, heq, -⟩ := hp
  replace hcL : ∀ i, ContinuousOn (fun s => (X ω).toDrive.left w i s) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} := hcL
  replace hcR : ∀ i, ContinuousOn (fun s => (X ω).toDrive.right w i s) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} := hcR
  have hqs : q + s ≤ T := by
    calc q + s ≤ q + (T - q) := by gcongr
      _ = T := add_tsub_cancel_of_le hqT
  have hlt : ∀ t : ℝ≥0, t ≤ T → (t : ℝ≥0∞) < ζ ω := fun t ht => (ENNReal.coe_le_coe.2 ht).trans_lt hTl
  have hτle : ∀ t : ℝ≥0, t ≤ T → (t : ℝ≥0∞) ≤ τ ω := fun t ht =>
    le_min (hlt t ht).le (by exact_mod_cast ht.trans hTn)
  set g : ℝ → ℝ := fun r => G r.toNNReal (W r.toNNReal ω) (fun j => U j r.toNNReal ω) with hg
  have hUc : ∀ j, ContinuousOn (fun s => U j s ω) {s | (s : ℝ≥0∞) < ζ ω} := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [hU, Fin.append_left]
      exact hcL i
    · simp only [hU, Fin.append_right]
      exact hcR i
  have hgi : ∀ t : ℝ≥0, t ≤ T → IntervalIntegrable g volume 0 t := by
    intro t ht
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le t.coe_nonneg]
    have hmap : MapsTo Real.toNNReal (Icc (0 : ℝ) t) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} := fun r hr =>
      hlt _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht)
    have hcomp : ∀ f : ℝ≥0 → ℝ, ContinuousOn f {s | (s : ℝ≥0∞) < ζ ω} →
        ContinuousOn (fun r : ℝ => f r.toNNReal) (Icc (0 : ℝ) t) := fun f hf =>
      hf.comp continuous_real_toNNReal.continuousOn hmap
    refine (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hφc.comp_continuousOn ?_)).div_const _
    exact (hcomp _ hcw).sub (hcomp _ (hUc j))
  have hqle : q ≤ T := hqT
  have hqqs : (q : ℝ) ≤ ((q + s : ℝ≥0) : ℝ) := by exact_mod_cast le_self_add
  -- the drift on the window
  have hsub : uIcc (q : ℝ) ((q + s : ℝ≥0) : ℝ) ⊆ uIcc (0 : ℝ) ((q + s : ℝ≥0) : ℝ) := by
    rw [uIcc_of_le hqqs, uIcc_of_le (NNReal.coe_nonneg _)]
    exact Icc_subset_Icc q.coe_nonneg le_rfl
  have hsub' : uIcc (0 : ℝ) (q : ℝ) ⊆ uIcc (0 : ℝ) ((q + s : ℝ≥0) : ℝ) := by
    rw [uIcc_of_le q.coe_nonneg, uIcc_of_le (NNReal.coe_nonneg _)]
    exact Icc_subset_Icc le_rfl hqqs
  have hsplit : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 ((q + s : ℝ≥0) : ℝ) →
      (∫ r in (0 : ℝ)..((q + s : ℝ≥0) : ℝ), f r) - (∫ r in (0 : ℝ)..(q : ℝ), f r) =
        ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), f r := by
    intro f hf
    exact intervalIntegral.integral_interval_sub_left hf (hf.mono_set hsub')
  have hnear : ∀ r ∈ uIcc (q : ℝ) ((q + s : ℝ≥0) : ℝ), r.toNNReal ∈ Icc q T := by
    intro r hr
    rw [uIcc_of_le hqqs] at hr
    refine ⟨?_, (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hqs⟩
    exact NNReal.coe_le_coe.1 (hr.1.trans (Real.le_coe_toNNReal r))
  have hL : ∀ i, (∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρL i / (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal)) =
      ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρL i * φ (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal) := by
    intro i
    refine intervalIntegral.integral_congr fun r hr => ?_
    have h : c ≤ |W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal| := hgap _ (hnear r hr) .left i.val i.2
    simp only [div_eq_mul_inv, hφe _ h]
  have hR' : ∀ i, (∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρR i / (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal)) =
      ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρR i * φ (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal) := by
    intro i
    refine intervalIntegral.integral_congr fun r hr => ?_
    have h : c ≤ |W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal| := hgap _ (hnear r hr) .right i.val i.2
    simp only [div_eq_mul_inv, hφe _ h]
  have hiφ : ∀ (a : ℝ) (V : ℝ≥0 → ℝ), ContinuousOn V {s | (s : ℝ≥0∞) < ζ ω} →
      IntervalIntegrable (fun r : ℝ => a * φ (W r.toNNReal ω - V r.toNNReal)) volume
        q ((q + s : ℝ≥0) : ℝ) := by
    intro a V hV
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (hφc.comp_continuousOn ?_))
    have hmap : MapsTo Real.toNNReal (uIcc (q : ℝ) ((q + s : ℝ≥0) : ℝ)) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} :=
      fun r hr => hlt _ (hnear r hr).2
    exact (hcw.comp continuous_real_toNNReal.continuousOn hmap).sub
      (hV.comp continuous_real_toNNReal.continuousOn hmap)
  have hgsum : (∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), g r) =
      ((∑ i, ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ),
          w.ρL i * φ (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal)) +
        ∑ i, ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ),
          w.ρR i * φ (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal)) / Real.sqrt k := by
    have e1 : ∀ r : ℝ, g r = ((∑ i, w.ρL i * φ (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal)) +
        ∑ i, w.ρR i * φ (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal)) / Real.sqrt k := by
      intro r
      simp only [hg, hG, hρ, hU, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    simp only [e1]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
      intervalIntegral.integral_finsetSum fun i _ => hiφ _ _ (hcL i),
      intervalIntegral.integral_finsetSum fun i _ => hiφ _ _ (hcR i)]
    · refine (IntervalIntegrable.sum Finset.univ fun i _ => hiφ (w.ρL i) _ (hcL i)).congr fun r _ => ?_
      simp only [Finset.sum_apply]
    · refine (IntervalIntegrable.sum Finset.univ fun i _ => hiφ (w.ρR i) _ (hcR i)).congr fun r _ => ?_
      simp only [Finset.sum_apply]
  have hb1 := hidω (q + s) (hτle _ hqs)
  have hb2 := hidω q (hτle _ hqle)
  have hw1 := heq (q + s) (hlt _ hqs)
  have hw2 := heq q (hlt _ hqle)
  have hintL : ∀ i, IntervalIntegrable
      (fun r : ℝ => w.ρL i / (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal)) volume 0
        ((q + s : ℝ≥0) : ℝ) := by
    intro i
    simp only [div_eq_mul_inv]
    exact (hiL _ (hlt _ hqs) i).const_mul _
  have hintR : ∀ i, IntervalIntegrable
      (fun r : ℝ => w.ρR i / (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal)) volume 0
        ((q + s : ℝ≥0) : ℝ) := by
    intro i
    simp only [div_eq_mul_inv]
    exact (hiR _ (hlt _ hqs) i).const_mul _
  have hdL : ∀ i, (∫ r in (0 : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρL i / (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal)) =
      (∫ r in (0 : ℝ)..(q : ℝ), w.ρL i / (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal)) +
      ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρL i * φ (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal) := by
    intro i
    rw [← hL i, ← hsplit _ (hintL i)]
    ring
  have hdR : ∀ i, (∫ r in (0 : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρR i / (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal)) =
      (∫ r in (0 : ℝ)..(q : ℝ), w.ρR i / (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal)) +
      ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρR i * φ (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal) := by
    intro i
    rw [← hR' i, ← hsplit _ (hintR i)]
    ring
  have hgd : (∫ r in (0 : ℝ)..((q + s : ℝ≥0) : ℝ), g r) - (∫ r in (0 : ℝ)..(q : ℝ), g r) =
      ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), g r := hsplit g (hgi _ hqs)
  have hk0 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hw1' : W (q + s) ω = Real.sqrt k * B (q + s) ω
      + (∑ i, ∫ r in (0 : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρL i / (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal))
      + (∑ i, ∫ r in (0 : ℝ)..((q + s : ℝ≥0) : ℝ), w.ρR i / (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal)) :=
    hw1
  have hw2' : W q ω = Real.sqrt k * B q ω
      + (∑ i, ∫ r in (0 : ℝ)..(q : ℝ), w.ρL i / (W r.toNNReal ω - (X ω).toDrive.left w i r.toNNReal))
      + (∑ i, ∫ r in (0 : ℝ)..(q : ℝ), w.ρR i / (W r.toNNReal ω - (X ω).toDrive.right w i r.toNNReal)) := hw2
  have hb : βt (q + s) ω - βt q ω = (B (q + s) ω - B q ω) + ∫ r in (q : ℝ)..((q + s : ℝ≥0) : ℝ), g r := by
    rw [hb1, hb2, ← hgd]
    ring
  change W (q + s) ω - W q ω = Real.sqrt k * (βt (q + s) ω - βt q ω)
  rw [hb, hgsum, mul_add, mul_div_cancel₀ _ hk0, hw1', hw2']
  simp only [hdL, hdR, Finset.sum_add_distrib]
  ring

end IGBlueprint.Lib.N78_1Window
