import MoT.S03A5F
import MoT.S03A1BK
import MoT.S03A5A

/-!
# A5, part H: a field with a logarithmic kernel gives the data of `Kit.loc` on a compact set of base points

`σ = 0` with base points in the plane (area) and `σ = 1` with base points on the line (length) together; `g` is continuous up to the
base points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A5

open MoT.Anc MoT.S03F1 MoT.S03A1B

/-- A continuous function is bounded near a compact set. -/
theorem near_bdd {E : Type} [MetricSpace E] {f : E → ℝ} {S K : Set E} (hf : ContinuousOn f S) (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ x ∈ K, ∀ y ∈ S, dist y x < r → |f y| ≤ M := by
  refine hK.induction_on (p := fun L => ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ x ∈ L, ∀ y ∈ S, dist y x < r → |f y| ≤ M)
    ⟨0, 1, le_rfl, one_pos, by simp⟩ (fun L L' h ⟨M, r, h0, h1, h2⟩ => ⟨M, r, h0, h1, fun x hx => h2 x (h hx)⟩) ?_ ?_
  · rintro L L' ⟨M, r, h0, h1, h2⟩ ⟨M', r', h0', h1', h2'⟩
    refine ⟨max M M', min r r', le_max_of_le_left h0, lt_min h1 h1', fun x hx y hy hd => ?_⟩
    rcases hx with hx | hx
    · exact (h2 x hx y hy (hd.trans_le (min_le_left _ _))).trans (le_max_left _ _)
    · exact (h2' x hx y hy (hd.trans_le (min_le_right _ _))).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨e, he, h⟩ := Metric.continuousOn_iff.1 hf x (hKS hx) 1 one_pos
    refine ⟨Metric.ball x (e / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity)), |f x| + 1, e / 2,
      by positivity, by positivity, fun x' hx' y hy hd => ?_⟩
    have h1 : dist y x < e := (dist_triangle y x' x).trans_lt (by linarith [Metric.mem_ball.1 hx'])
    have h2 := h y hy h1
    rw [Real.dist_eq] at h2
    linarith [abs_sub_abs_le_abs_sub (f y) (f x)]

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Window} {g : ℂ → ℂ → ℝ} {σ lam s₀ B : ℝ}
  {ι : X → ℂ} {K : Set X} {φ : ℂ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {A : Set ℂ}

theorem small_scale {r : ℝ} (hr : 0 < r) : ∃ s₁ : ℝ, ∀ s ≥ s₁, 10 * Real.exp (-s) < r := by
  refine ⟨-Real.log (r / 20), fun s hs => ?_⟩
  have h1 : Real.exp (-s) ≤ r / 20 := by
    rw [← Real.exp_log (show 0 < r / 20 by positivity)]; exact Real.exp_le_exp.2 (by linarith)
  linarith

theorem sy_eq {z w : ℂ} (hz : z ∈ points U) (hw : w ∈ points U) : sy U g z w = (g z w + g w z) / 2 := by
  classical
  unfold sy; exact ite_eq_left ⟨hz, hw⟩

theorem loc_log (hι : Isometry ι) (hr : σ = 0 ∨ ∀ t, star (ι t) = ι t) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hUA : points U ⊆ A)
    (hg : Cont2 g A) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) (hK : IsCompact K) (hKA : ∀ t ∈ K, ι t ∈ A)
    (hφ : Adm U ι K s₀ φ) (pφ : Dns φ) :
    ∃ (Y : ℝ × X → Ω → ℝ) (m : ℝ × X → ℝ) (s₁ C : ℝ), LF P Y K s₁ (lam ^ 2 * (1 + σ)) C ∧ Measurable m ∧
      (∀ i, 0 ≤ m i ∧ m i ≤ C) ∧
      (∀ s ≥ s₁, s₀ ≤ s ∧ ∀ t ∈ K, ∀ ω, ENNReal.ofReal (nd lam σ ι K φ (h ω) s t) = ENNReal.ofReal (m (s, t)) * wk Y P (s, t) ω) ∧
      ∀ t ∈ K, Tendsto (fun s => m (s, t)) atTop (𝓝 (Real.exp (lam ^ 2 * g (ι t) (ι t) / 2))) := by
  classical
  have hc : Cts U g := hg.mono (prod_mono hUA hUA)
  obtain ⟨B, hB, pB⟩ := pφ.prof
  obtain ⟨M, r, hM, hr0, hb⟩ := near_bdd hg ((hK.image hι.continuous).prod (hK.image hι.continuous))
    (prod_mono (image_subset_iff.2 hKA) (image_subset_iff.2 hKA))
  obtain ⟨s₂, hs₂⟩ := small_scale hr0
  set s₁ := max s₀ s₂ with hs₁
  have bd : ∀ t ∈ K, ∀ u ∈ K, ∀ s ≥ s₁, ∀ s' ≥ s₁, ∀ z w, ‖z - ι t‖ ≤ 10 * Real.exp (-s') → ‖w - ι u‖ ≤ 10 * Real.exp (-s) →
      atScale φ (ι t) s' z ≠ 0 → atScale φ (ι u) s w ≠ 0 → |sy U g z w| ≤ M := by
    intro t ht u hu s hs s' hs' z w hz hw nz nw
    have zU : z ∈ points U := (hφ.good ht ((le_max_left _ _).trans hs')).2.2 (subset_tsupport _ nz)
    have wU : w ∈ points U := (hφ.good hu ((le_max_left _ _).trans hs)).2.2 (subset_tsupport _ nw)
    have dz : ‖z - ι t‖ < r := hz.trans_lt (hs₂ s' ((le_max_right _ _).trans hs'))
    have dw : ‖w - ι u‖ < r := hw.trans_lt (hs₂ s ((le_max_right _ _).trans hs))
    have b1 := hb (ι t, ι u) ⟨mem_image_of_mem _ ht, mem_image_of_mem _ hu⟩ (z, w) ⟨hUA zU, hUA wU⟩
      (by rw [Prod.dist_eq]; exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
    have b2 := hb (ι u, ι t) ⟨mem_image_of_mem _ hu, mem_image_of_mem _ ht⟩ (w, z) ⟨hUA wU, hUA zU⟩
      (by rw [Prod.dist_eq]; exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
    rw [sy_eq zU wU]
    simp only at b1 b2
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  set c := 2 * B + 82 + M with hcd
  have hc0 : 0 ≤ c := by positivity
  set E := Ici s₁ ×ˢ K with hE
  have hEm : MeasurableSet E := measurableSet_Ici.prod hK.measurableSet
  have inE : ∀ {s : ℝ} {t : X}, s₁ ≤ s → t ∈ K → (s, t) ∈ E := fun hs ht => mem_prod.2 ⟨hs, ht⟩
  set ts : ℝ × X → Test U := fun p => if p ∈ E then asTest U (atScale φ (ι p.2) p.1) else 0 with hts
  have tsE : ∀ {s t}, s₁ ≤ s → t ∈ K → ts (s, t) = tst U ι K φ s t := fun hs ht => by
    show (if _ then _ else _) = _
    unfold tst
    rw [ite_eq_left (inE hs ht), ite_eq_left ht]
  have coe : ∀ {s t}, s₁ ≤ s → t ∈ K → (ts (s, t) : ℂ → ℝ) = atScale φ (ι t) s := fun hs ht => by
    rw [tsE hs ht]; exact hφ.coe ht ((le_max_left _ _).trans hs)
  set Y : ℝ × X → Ω → ℝ := fun p => Yp lam h (ts p) with hY
  have cov : ∀ {s s' t u}, s₁ ≤ s → s₁ ≤ s' → t ∈ K → u ∈ K →
      covK Y P (s, t) (s', u) = lam ^ 2 * pair (lk σ (sy U g)) (atScale φ (ι t) s) (atScale φ (ι u) s') := fun hs hs' ht hu => by
    show covK (Yp lam h) P (ts _) (ts _) = _
    rw [covK_Yp hc H, coe hs ht, coe hs' hu]
  have hu' : ∀ u, σ = 0 ∨ star (ι u) = ι u := fun u => hr.imp_right fun h => h u
  have two : ∀ {s s' t u}, s₁ ≤ s → s₁ ≤ s' → t ∈ K → u ∈ K →
      (∀ ρ, s ≤ ρ ∨ Real.exp (-ρ) / 2 ≤ dist t u → covK Y P (s, t) (s', u) ≤ lam ^ 2 * ((1 + σ) * ρ + c)) ∧
      ∀ ρ, ρ ≤ s → ρ ≤ s' → dist t u ≤ Real.exp (-ρ) → lam ^ 2 * ((1 + σ) * ρ - c) ≤ covK Y P (s, t) (s', u) := by
    intro s s' t u hs hs' ht hu
    have hd : dist t u = ‖ι t - ι u‖ := by rw [← dist_eq_norm, hι.dist_eq]
    have hd' : dist t u = ‖ι u - ι t‖ := by rw [hd, norm_sub_rev]
    rcases le_total s s' with hss | hss
    · obtain ⟨p1, p2⟩ := pair_up h0 h1 pB (measurable_sy hc) (hu' t) hss (bd u hu t ht s hs s' hs')
      rw [covK_comm, cov hs' hs hu ht, hd']
      exact ⟨fun ρ hρ => mul_le_mul_of_nonneg_left (p1 ρ hρ) (sq_nonneg _),
        fun ρ h1 _ h3 => mul_le_mul_of_nonneg_left (p2 ρ h1 h3) (sq_nonneg _)⟩
    · obtain ⟨p1, p2⟩ := pair_up h0 h1 pB (measurable_sy hc) (hu' u) hss (bd t ht u hu s' hs' s hs)
      rw [cov hs hs' ht hu, hd]
      exact ⟨fun ρ hρ => mul_le_mul_of_nonneg_left (p1 ρ (hρ.imp_left hss.trans)) (sq_nonneg _),
        fun ρ _ h2 h3 => mul_le_mul_of_nonneg_left (p2 ρ h2 h3) (sq_nonneg _)⟩
  set eb := Real.exp (lam ^ 2 / 2 * (c + |Es σ φ|)) with heb
  have heb0 : 0 < eb := Real.exp_pos _
  set C := lam ^ 2 * c + eb with hC
  have hl := sq_nonneg lam
  have hlc : 0 ≤ lam ^ 2 * c := mul_nonneg hl hc0
  have hLF : LF P Y K s₁ (lam ^ 2 * (1 + σ)) C := by
    refine ⟨(gauss_Yp hc H).comp_right ts, fun i => cent_Yp hc H _, ?_, by positivity, ?_, ?_⟩
    · have h2 := Lib.N76_1CircleKernel.measurable_guarded_pairing (U := U) hEm (f := fun p : ℝ × X => atScale φ (ι p.2) p.1)
        (fun z => by
          unfold atScale
          exact (measurable_fst.exp.pow_const 2).mul (hφ.smooth.continuous.measurable.comp
            ((Complex.measurable_ofReal.comp measurable_fst.exp).mul (measurable_const.sub (hι.continuous.measurable.comp measurable_snd)))))
        (fun p hp => hφ.good hp.2 ((le_max_left _ _).trans hp.1))
      have h3 := (h2.comp ((hm.comp measurable_fst).prodMk (measurable_snd (α := Ω) (β := ℝ × X)))).const_mul lam
      convert h3 using 1
      funext p
      show lam * h p.1 (ts p.2) = lam * _
      simp only [hts, Function.comp]
      split_ifs <;> simp
    · intro ρ s s' t ht u hu hs hs' hρ
      refine ((two hs hs' ht hu).1 ρ hρ).trans ?_
      rw [hC]; nlinarith
    · intro ρ s s' t ht u hu _ hs hs' hρ
      refine le_trans ?_ ((two (le_trans ‹_› hs) (le_trans ‹_› hs') ht hu).2 ρ hs hs' hρ)
      rw [hC]; nlinarith
  set m : ℝ × X → ℝ := E.indicator fun p => Real.exp (covK Y P p p / 2 - lam ^ 2 / 2 * ((1 + σ) * p.1 - Es σ φ)) with hmd
  have mE : ∀ {s t}, s₁ ≤ s → t ∈ K → m (s, t) = Real.exp (covK Y P (s, t) (s, t) / 2 - lam ^ 2 / 2 * ((1 + σ) * s - Es σ φ)) :=
    fun hs ht => indicator_of_mem (inE hs ht) _
  refine ⟨Y, m, s₁, C, hLF, ?_, fun i => ?_, fun s hs => ⟨(le_max_left _ _).trans hs, fun t ht ω => ?_⟩, fun t ht => ?_⟩
  · exact (((hLF.meas_cov.div_const 2).sub (((measurable_fst.const_mul (1 + σ)).sub_const _).const_mul _)).exp).indicator hEm
  · by_cases hi : i ∈ E
    · obtain ⟨s, t⟩ := i
      rw [mE hi.1 hi.2]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      have h2 := (two hi.1 hi.1 hi.2 hi.2).1 s (Or.inl le_rfl)
      have h3 : Real.exp (covK Y P (s, t) (s, t) / 2 - lam ^ 2 / 2 * ((1 + σ) * s - Es σ φ)) ≤ eb := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (Es σ φ)) hl]
      rw [hC]; linarith
    · rw [hmd, indicator_of_notMem hi]; exact ⟨le_rfl, by positivity⟩
  · rw [mE hs ht]
    unfold wk
    rw [show ENNReal.ofReal (Real.exp _) = ex _ from rfl, ← ex_add]
    unfold nd ex
    rw [← Real.exp_add]
    congr 2
    show _ = _ + (lam * h ω (ts (s, t)) - _)
    rw [tsE hs ht]; ring
  · -- the limit
    have hp0 : ((ι t, ι t) : ℂ × ℂ) ∈ A ×ˢ A := ⟨hKA t ht, hKA t ht⟩
    have lim : Tendsto (fun s => pair (lk σ (sy U g)) (atScale φ (ι t) s) (atScale φ (ι t) s) - ((1 + σ) * s - Es σ φ)) atTop
        (𝓝 (g (ι t) (ι t))) := by
      rw [Metric.tendsto_atTop]
      intro e he
      obtain ⟨δ, hδ, hd⟩ := Metric.continuousOn_iff.1 hg _ hp0 (e / 2) (by positivity)
      obtain ⟨s₃, hs₃⟩ := small_scale hδ
      refine ⟨max s₁ s₃, fun s hs => ?_⟩
      have hs1 : s₀ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
      have hs3 := hs₃ s ((le_max_right _ _).trans hs)
      have near : ∀ z, φ z ≠ 0 → ι t + Real.exp (-s) • z ∈ points U ∧ dist (ι t + Real.exp (-s) • z) (ι t) < δ := fun z hz => by
        refine ⟨hφ.fits t ht s hs1 z (subset_tsupport _ hz), ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        nlinarith [pφ.supp z hz, Real.exp_pos (-s)]
      have key := pair_prof (σ := σ) pφ pφ (measurable_sy hc) (hu' t) (t := ι t) (s := s) (c := g (ι t) (ι t)) (e := e / 2)
        fun z w hz hw => by
          obtain ⟨zU, dz⟩ := near z hz
          obtain ⟨wU, dw⟩ := near w hw
          have b1 := hd (_, _) ⟨hUA zU, hUA wU⟩ (by rw [Prod.dist_eq]; exact max_lt dz dw)
          have b2 := hd (_, _) ⟨hUA wU, hUA zU⟩ (by rw [Prod.dist_eq]; exact max_lt dw dz)
          rw [Real.dist_eq] at b1 b2
          simp only at b1 b2
          rw [sy_eq zU wU]
          rw [abs_lt] at b1 b2; rw [abs_le]
          constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
      rw [sub_self, smul_zero] at key
      rw [Real.dist_eq]
      refine lt_of_eq_of_lt (congrArg _ ?_) (key.trans_lt (half_lt_self he))
      unfold Es; ring
    have h4 := ((lim.const_mul (lam ^ 2 / 2)).rexp)
    rw [show lam ^ 2 / 2 * g (ι t) (ι t) = lam ^ 2 * g (ι t) (ι t) / 2 by ring] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop s₁] with s hs
    rw [mE hs ht, cov hs hs ht ht]; congr 1; ring

end MoT.S03A5
