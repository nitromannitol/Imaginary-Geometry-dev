import IGBlueprint.Lib.PrintedR4AEndTheta
import Mathlib.Analysis.ODE.Gronwall

/-!
# The drifts for larger levels agree with those for smaller levels, and their integrals converge
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open QuantumZipper.RS (realDrift lipschitz_realDrift)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndSigma

/-- Two solutions of the same integral equation agree. -/
theorem solution_unique {τ c : ℝ≥0} {X u v f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hu : Continuous u) (hv : Continuous v)
    (eu : ∀ t ∈ Icc (0 : ℝ) c, u t = X t + ∫ r in (0 : ℝ)..t, if (τ : ℝ) < r then f (u r) else 0)
    (ev : ∀ t ∈ Icc (0 : ℝ) c, v t = X t + ∫ r in (0 : ℝ)..t, if (τ : ℝ) < r then f (v r) else 0) :
    ∀ t ∈ Icc (0 : ℝ) c, u t = v t := by
  have hint : ∀ w : ℝ → ℝ, Continuous w → ∀ a b : ℝ,
      IntervalIntegrable (fun r => if (τ : ℝ) < r then f (w r) else 0) volume a b := by
    intro w hw a b
    have h := ((hf.continuous.comp hw).intervalIntegrable (μ := volume) a b)
    have e : (fun r => if (τ : ℝ) < r then f (w r) else 0)
        = (Ioi (τ : ℝ)).indicator (f ∘ w) := by
      funext r
      simp [indicator_apply]
    rw [e, intervalIntegrable_iff]
    exact (intervalIntegrable_iff.1 h).indicator measurableSet_Ioi
  have hd : Continuous fun r => |u r - v r| := (hu.sub hv).abs
  set g : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, |u r - v r| with hg
  have hle : ∀ t ∈ Icc (0 : ℝ) c, |u t - v t| ≤ K * g t := by
    intro t ht
    rw [eu t ht, ev t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint u hu 0 t) (hint v hv 0 t), hg]
    dsimp only
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun r _ => ?_)
      ((hd.const_mul _).intervalIntegrable _ _)
    rw [Real.norm_eq_abs]
    split_ifs
    · simpa [Real.dist_eq] using hf.dist_le_mul (u r) (v r)
    · rw [sub_zero, abs_zero]
      positivity
  have hg0 : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht =>
    intervalIntegral.integral_nonneg ht fun _ _ => abs_nonneg _
  have hder : ∀ x : ℝ, HasDerivAt g |u x - v x| x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  have hz := norm_le_gronwallBound_of_norm_deriv_right_le (f := g)
    (f' := fun x => |u x - v x|) (δ := 0) (K := K) (ε := 0) (a := 0) (b := c)
    (continuous_iff_continuousAt.2 fun x => (hder x).continuousAt).continuousOn
    (fun x _ => (hder x).hasDerivWithinAt) (by simp [hg]) fun x hx => by
      rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 x hx.1), add_zero]
      exact hle x (Ico_subset_Icc_self hx)
  intro t ht
  have h1 := hz t ht
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at h1
  have h2 := hle t ht
  rw [h1, mul_zero] at h2
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

namespace In

open IGBlueprint.PrintedIV.EndPoint IGBlueprint.PrintedIV.DriveLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ}

/-- The second set of data extends the first one. -/
structure Ext (I J : In 𝓖) (ω : Ω) : Prop where
  hτ : J.τ ω = I.τ ω
  hρ : I.ρ ω ≤ J.ρ ω
  hL : I.L ≤ J.L
  hξ : ∀ s ≤ I.ρ ω, J.ξ s ω = I.ξ s ω
  hW : ∀ s ≤ I.ρ ω, J.Wt s ω = I.Wt s ω
  hk : ∀ s ≤ I.ρ ω, J.ck s ω = I.ck s ω

variable {I J : In 𝓖} {ω : Ω} (h : Ext I J ω)
include h

theorem side_eq : J.side ω = I.side ω := by
  unfold side
  rw [h.hτ, h.hξ _ (I.le ω)]

theorem U_eq {s : ℝ≥0} (hs : s ≤ I.σ (I.side ω) ω) : J.U (I.side ω) s ω = I.U (I.side ω) s ω := by
  set e := I.side ω with he
  set c := I.σ e ω with hc
  have hcρ : c ≤ I.ρ ω := I.σ_le e ω
  have hδ : J.δ ≤ I.δ := div_le_div_of_nonneg_left sin_eighth_pos.le (mul_pos two_pos I.hL)
    (mul_le_mul_of_nonneg_left h.hL zero_le_two)
  have hco : ∀ K : In 𝓖, Continuous fun t : ℝ => K.U e t.toNNReal ω := fun K =>
    (K.cU e ω).comp continuous_real_toNNReal
  have hX : ∀ t : ℝ≥0, t ≤ c → J.Xp e t ω = I.Xp e t ω := fun t ht => by
    have htρ : t ≤ I.ρ ω := ht.trans hcρ
    have hm : min t (I.τ ω) ≤ I.ρ ω := (min_le_left _ _).trans htρ
    unfold Xp
    rw [h.hτ, h.hξ _ hm, h.hW _ htρ, h.hW _ hm]
  have key := solution_unique (τ := I.τ ω) (c := c) (f := realDrift J.δ)
    (X := fun t => I.Xp e t.toNNReal ω) (u := fun t => J.U e t.toNNReal ω)
    (v := fun t => I.U e t.toNNReal ω) (lipschitz_realDrift J.δ_pos) (hco J) (hco I)
    (fun t ht => by
      have htc : t.toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.2 ht.2
      rw [J.eqU, hX _ htc, Real.coe_toNNReal t ht.1]
      simp only [EndPicard.gate, h.hτ])
    (fun t ht => by
      have htc : t.toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.2 ht.2
      rw [I.eqU, Real.coe_toNNReal t ht.1]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht.1] at hr
      simp only [EndPicard.gate]
      split_ifs with h1
      swap
      · rfl
      have hr0 : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr.1
      have h2 : I.τ ω ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, hr0]
        exact h1.le
      have h3 : r.toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.2 (hr.2.trans ht.2)
      have hU := (I.good_of_le h2 (by rwa [← he, ← hc])).2.2
      rw [← he] at hU
      have hδJ := J.δ_pos
      have hδI := I.δ_pos
      rw [QuantumZipper.RS.realDrift_of_le (by linarith),
        QuantumZipper.RS.realDrift_of_le (by linarith)])
  have := key s ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
  simpa using this

theorem Z_eq {s : ℝ≥0} (hs : s ≤ I.σ (I.side ω) ω) : J.Z (I.side ω) s ω = I.Z (I.side ω) s ω := by
  have hg : ∀ t ≤ I.σ (I.side ω) ω, J.gm (I.side ω) t ω = I.gm (I.side ω) t ω := fun t ht => by
    unfold gm
    rw [h.hξ _ (ht.trans (I.σ_le _ ω)), U_eq h ht]
  have hsρ : s ≤ I.ρ ω := hs.trans (I.σ_le _ ω)
  have hm : min s (I.τ ω) ≤ I.σ (I.side ω) ω := (min_le_right _ _).trans (I.tau_le_σ _ ω)
  unfold Z
  rw [h.hτ, hg _ hs, hg _ hm, h.hk _ hsρ, h.hk _ (hm.trans (I.σ_le _ ω))]

theorem σ_le_σ : I.σ (I.side ω) ω ≤ J.σ (J.side ω) ω := by
  rw [side_eq h]
  refine le_csInf ⟨J.ρ ω, Or.inr self_mem_Ici⟩ fun x hx => ?_
  by_contra hc
  have hlt : x < I.σ (I.side ω) ω := lt_of_not_ge hc
  have h1 := notMem_of_lt_csInf hlt (OrderBot.bddBelow _)
  have hZ : I.Z (I.side ω) x ω < 0 := not_le.1 fun h' => h1 (Or.inl h')
  have hρ : x < I.ρ ω := lt_of_not_ge fun h' => h1 (Or.inr h')
  rcases hx with hx | hx
  · rw [mem_setOf_eq, Z_eq h hlt.le] at hx
    exact not_lt.2 hx hZ
  · exact not_lt.2 (h.hρ.trans hx) hρ

theorem θ_agree (α β : ℝ) {s : ℝ≥0} (hs : s ≤ I.σ (I.side ω) ω) : J.θ α β s ω = I.θ α β s ω := by
  have h2 : s ≤ J.σ (J.side ω) ω := hs.trans (σ_le_σ h)
  unfold θ
  rw [h.hτ]
  by_cases h1 : I.τ ω < s
  swap
  · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1)]
  rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, hs⟩, side_eq h]
  have hU := (I.good_of_le h1.le hs).2.2
  have hδ : J.δ ≤ I.δ := div_le_div_of_nonneg_left sin_eighth_pos.le (mul_pos two_pos I.hL)
    (mul_le_mul_of_nonneg_left h.hL zero_le_two)
  have hδI := I.δ_pos
  unfold Fe
  rw [h.hξ _ (hs.trans (I.σ_le _ ω)), U_eq h hs, max_eq_left (by linarith),
    max_eq_left (by linarith)]

end In

/-- Drifts which agree on growing intervals, vanish after them and have bounded energy. -/
theorem exists_limit_drift {θ : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {C : ℕ → ℝ} {E : ℝ}
    (hm : ∀ n, StronglyMeasurable (θ n)) (hb : ∀ n r, |θ n r| ≤ C n)
    (hc : Monotone c) (hc0 : ∀ n, 0 ≤ c n) (hcB : BddAbove (range c))
    (hag : ∀ m k, m ≤ k → ∀ r ∈ Icc 0 (c m), θ k r = θ m r) (h0 : ∀ n r, c n < r → θ n r = 0)
    (hE : ∀ n t, 0 ≤ t → ∫ r in (0 : ℝ)..t, θ n r ^ 2 ≤ E) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      ∀ t, 0 ≤ t → Tendsto (fun n => ∫ r in (0 : ℝ)..t, θ n r) atTop (𝓝 (F t)) := by
  have hint : ∀ n a b, IntervalIntegrable (θ n) volume a b := fun n a b => by
    refine (intervalIntegrable_const (c := C n)).mono_fun' (hm n).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    show ‖θ n r‖ ≤ C n
    rw [Real.norm_eq_abs]
    exact hb n r
  have hint2 : ∀ n a b, IntervalIntegrable (fun r => θ n r ^ 2) volume a b := fun n a b => by
    refine (intervalIntegrable_const (c := C n ^ 2)).mono_fun'
      ((hm n).pow 2).aestronglyMeasurable (ae_of_all _ fun r => ?_)
    show ‖θ n r ^ 2‖ ≤ C n ^ 2
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb n r) 2
  have hE0 : 0 ≤ E := by simpa using hE 0 0 le_rfl
  set G : ℕ → ℝ → ℝ := fun n t => ∫ r in (0 : ℝ)..(max t 0), θ n r with hG
  -- the difference of two members
  have hdiff : ∀ lam > 0, ∀ m k, m ≤ k → ∀ t, |G k t - G m t| ≤ (lam * E + (c k - c m) / lam) / 2 := by
    intro lam hlam m k hmk t
    set s := max t 0 with hs
    have hs0 : 0 ≤ s := le_max_right _ _
    have hcm := hc hmk
    have hD : G k t - G m t = ∫ r in (min s (c m))..(min s (c k)), θ k r := by
      have h1 : ∀ n, ∫ r in (0 : ℝ)..s, θ n r = ∫ r in (0 : ℝ)..(min s (c n)), θ n r := fun n => by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint n 0 (min s (c n)))
          (hint n (min s (c n)) s), add_eq_left]
        refine intervalIntegral.integral_zero_ae (ae_of_all _ fun r hr => ?_)
        rw [uIoc_of_le (min_le_left _ _)] at hr
        refine h0 n r ?_
        rcases min_lt_iff.1 hr.1 with h | h
        · exact absurd hr.2 (not_le.2 h)
        · exact h
      have h2 : ∫ r in (0 : ℝ)..(min s (c m)), θ m r = ∫ r in (0 : ℝ)..(min s (c m)), θ k r := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le (le_min hs0 (hc0 m))] at hr
        exact (hag m k hmk r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).symm
      simp only [hG, ← hs]
      rw [h1 k, h1 m, h2, intervalIntegral.integral_interval_sub_left (hint _ _ _) (hint _ _ _)]
    have hab : min s (c m) ≤ min s (c k) := min_le_min_left _ hcm
    have ha0 : 0 ≤ min s (c m) := le_min hs0 (hc0 m)
    have hlen : min s (c k) - min s (c m) ≤ c k - c m := by
      rcases le_total s (c m) with h | h
      · rw [min_eq_left h, min_eq_left (h.trans hcm)]
        linarith
      · rw [min_eq_right h]
        linarith [min_le_right s (c k)]
    have hsq : ∫ r in (min s (c m))..(min s (c k)), θ k r ^ 2 ≤ E := by
      refine le_trans ?_ (hE k (min s (c k)) (le_min hs0 (hc0 k)))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint2 k 0 (min s (c m)))
        (hint2 k _ _)]
      exact le_add_of_nonneg_left
        (intervalIntegral.integral_nonneg ha0 fun _ _ => sq_nonneg _)
    rw [hD]
    have hpt : ∀ r, |θ k r| ≤ (lam * θ k r ^ 2 + 1 / lam) / 2 := fun r => by
      have : 0 ≤ (lam * |θ k r| - 1) ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
      have e : (lam * |θ k r| - 1) ^ 2 / lam = lam * θ k r ^ 2 - 2 * |θ k r| + 1 / lam := by
        rw [← sq_abs (θ k r)]
        field_simp
        ring
      linarith
    have hI : IntervalIntegrable (fun r => (lam * θ k r ^ 2 + 1 / lam) / 2) volume
        (min s (c m)) (min s (c k)) :=
      (((hint2 k _ _).const_mul lam).add intervalIntegrable_const).div_const 2
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab (hint k _ _).abs hI fun r _ => hpt r).trans ?_)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((hint2 k _ _).const_mul lam) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hsq hlam.le) ?_)
      zero_le_two
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hlen hlam.le
  have hcl : Tendsto c atTop (𝓝 (⨆ n, c n)) := tendsto_atTop_ciSup hc hcB
  have hU : UniformCauchySeqOn G atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set lam := ε / (E + 1) with hlam
    have hl : 0 < lam := div_pos hε (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcl.cauchySeq (ε * lam / 2) (by positivity)
    have key : ∀ m ≥ N, ∀ k ≥ N, m ≤ k → ∀ t, dist (G m t) (G k t) < ε := by
      intro m hmN k hkN hmk t
      rw [dist_comm, Real.dist_eq]
      refine (hdiff lam hl m k hmk t).trans_lt ?_
      have h1 : c k - c m < ε * lam / 2 := by
        have := hN k hkN m hmN
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans_lt this
      have h2 : (c k - c m) / lam < ε / 2 := by
        rw [div_lt_iff₀ hl]
        linarith
      have h3 : lam * E ≤ ε := by
        rw [hlam, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    refine ⟨N, fun m hmN k hkN t _ => ?_⟩
    rcases le_total m k with hmk | hmk
    · exact key m hmN k hkN hmk t
    · rw [dist_comm]
      exact key k hkN m hmN hmk t
  have hlim : ∀ t, ∃ y, Tendsto (fun n => G n t) atTop (𝓝 y) := fun t =>
    cauchySeq_tendsto_of_complete (hU.cauchySeq (mem_univ t))
  choose F hF using hlim
  refine ⟨F, ?_, fun t ht => ?_⟩
  · have hu : TendstoUniformlyOn G F atTop univ :=
      hU.tendstoUniformlyOn_of_tendsto fun t _ => hF t
    rw [tendstoUniformlyOn_univ] at hu
    refine hu.continuous (Frequently.of_forall fun n => ?_)
    exact (intervalIntegral.continuous_primitive (hint n) 0).comp
      (continuous_id.max continuous_const)
  · have e : (fun n => ∫ r in (0 : ℝ)..t, θ n r) = fun n => G n t := by
      funext n
      simp only [hG, max_eq_left ht]
    rw [e]
    exact hF t

end IGBlueprint.PrintedIV.EndSigma
