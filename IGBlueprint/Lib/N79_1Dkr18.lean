import IGBlueprint.Lib.N79_1DkrBas

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 18616 to 19300. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_CapTime
open Set Metric Filter Topology Complex Polynomial MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Cut79
open IGBlueprint

lemma value_pt (z : ℂ) : value (pt z) = z := rfl

lemma value_pole : value pole = 0 := rfl

lemma value_invert_pt (z : ℂ) : value (invert (pt z)) = z⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp only [inv_zero]
    change value (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = 0
    rw [if_pos rfl]; rfl
  · change value (if z = 0 then pole else pt z⁻¹) = z⁻¹
    rw [if_neg hz]; rfl

/-- The chart of the complement of `K`, written as `v ↦ m v / v`. -/
structure Chart (K : Set ℂ) (s : ℝ) (f : SphereMap) (m : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ m (ball 0 1)
  zero : m 0 = (Real.exp s : ℂ)
  ne : ∀ v ∈ ball (0 : ℂ) 1, ∀ z ∈ K, m v ≠ v * z
  eq : ∀ v ∈ ball (0 : ℂ) 1, v ≠ 0 → f (pt v) = pt (m v / v)

lemma mem_disc {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : pt w ∈ disc := ⟨w, hw, rfl⟩

lemma exists_chart {K : Set ℂ} {s : ℝ} {f : SphereMap} (h0 : (0 : ℂ) ∈ K)
    (hf : reciprocalDisk K s f) : ∃ m, Chart K s f m := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, -⟩, hf0, hder⟩ := hf
  set h : ℂ → ℂ := localCoord (invert ∘ f) with hh
  have hhv : ∀ w, h w = value (invert (f (pt w))) := fun w => rfl
  have h00 : h 0 = 0 := by rw [hhv, hf0]; rfl
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpt : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ∃ F : ℂ, f (pt w) = pt F ∧ F ∉ K := by
    intro w hw hw0
    have hmem : f (pt w) ∈ unboundedComp K := hbij.mapsTo (mem_disc hw)
    have hne : f (pt w) ≠ pole := by
      intro hc
      have := hbij.injOn (mem_disc hw) (mem_disc h0mem) (hc.trans hf0.symm)
      exact hw0 (OnePoint.coe_injective this)
    obtain ⟨F, hF⟩ := OnePoint.ne_infty_iff_exists.1 hne
    refine ⟨F, hF.symm, fun hFK => ?_⟩
    exact (connectedComponentIn_subset _ _ hmem) ⟨F, hFK, hF⟩
  have hder0 : deriv h 0 ≠ 0 := by
    rw [hder]; exact ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hhd : DifferentiableOn ℂ h (ball 0 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; exact (differentiableAt_of_deriv_ne_zero hder0).differentiableWithinAt
    obtain ⟨F, hF, hFK⟩ := hpt w hw hw0
    have hF0 : F ≠ 0 := fun hc => hFK (hc ▸ h0)
    have hd : DifferentiableAt ℂ (localCoord f) w :=
      hdiff w (mem_disc hw) (by rw [hF]; exact OnePoint.coe_ne_infty F)
    have hv : localCoord f w = F := by change value (f (pt w)) = F; rw [hF]; rfl
    have heq : h =ᶠ[𝓝 w] fun u => (localCoord f u)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hw, isOpen_compl_singleton.mem_nhds hw0] with u hu hu0
      obtain ⟨G, hG, -⟩ := hpt u hu hu0
      rw [hhv, hG, value_invert_pt]
      change G⁻¹ = (value (f (pt u)))⁻¹
      rw [hG]; rfl
    exact ((hd.inv (by rw [hv]; exact hF0)).congr_of_eventuallyEq heq).differentiableWithinAt
  set k : ℂ → ℂ := dslope h 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0mem)).2 hhd
  have hk0 : k 0 = (Real.exp (-s) : ℂ) := by rw [hk, dslope_same, hder]
  have hkv : ∀ w, w ≠ 0 → k w = h w / w := by
    intro w hw0
    rw [hk, dslope_of_ne _ hw0, slope_def_field, h00, sub_zero, sub_zero]
  have hkF : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ∀ F, f (pt w) = pt F → k w = F⁻¹ / w := by
    intro w _ hw0 F hF
    rw [hkv w hw0, hhv, hF, value_invert_pt]
  have hkne : ∀ w ∈ ball (0 : ℂ) 1, k w ≠ 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0; rw [hk0]; exact ofReal_ne_zero.2 (Real.exp_pos _).ne'
    obtain ⟨F, hF, hFK⟩ := hpt w hw hw0
    have hF0 : F ≠ 0 := fun hc => hFK (hc ▸ h0)
    rw [hkF w hw hw0 F hF]
    exact div_ne_zero (inv_ne_zero hF0) hw0
  have hval : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ∀ F, f (pt w) = pt F → (k w)⁻¹ / w = F := by
    intro w hw hw0 F hF
    rw [hkF w hw hw0 F hF, inv_div, div_inv_eq_mul, mul_div_cancel_left₀ _ hw0]
  refine ⟨fun w => (k w)⁻¹, ⟨hkd.inv hkne, ?_, ?_, ?_⟩⟩
  · change (k 0)⁻¹ = _
    rw [hk0, ← ofReal_inv, Real.exp_neg, inv_inv]
  · intro v hv z hz hc
    by_cases hv0 : v = 0
    · subst hv0
      rw [zero_mul] at hc
      exact inv_ne_zero (hkne 0 hv) hc
    obtain ⟨F, hF, hFK⟩ := hpt v hv hv0
    have : F = z := by
      rw [← hval v hv hv0 F hF]
      change (k v)⁻¹ = v * z at hc
      rw [hc, mul_div_cancel_left₀ _ hv0]
    exact hFK (this ▸ hz)
  · intro v hv hv0
    obtain ⟨F, hF, -⟩ := hpt v hv hv0
    change f (pt v) = pt ((k v)⁻¹ / v)
    rw [hval v hv hv0 F hF]; exact hF

/-! ### every monic polynomial is at least `e ^ (n s)` on `K` -/
lemma boundary_bound {K : Set ℂ} {s M ε : ℝ} {f : SphereMap} {m : ℂ → ℂ} (hK : IsCompact K)
    (h0 : (0 : ℂ) ∈ K) (hf : reciprocalDisk K s f) (hm : Chart K s f m) {P : ℂ[X]}
    (hM : ∀ z ∈ K, ‖P.eval z‖ ≤ M) (hε : 0 < ε) :
    ∃ r0 < 1, ∀ w : ℂ, r0 < ‖w‖ → ‖w‖ < 1 → ‖P.eval (m w / w)‖ ≤ M + ε := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ w : ℂ, 1 - 1 / (n + 2 : ℝ) < ‖w‖ ∧ ‖w‖ < 1 ∧
      M + ε < ‖P.eval (m w / w)‖ := by
    intro n
    have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    exact hcon _ (by linarith)
  choose u hu1 hu2 hu3 using hseq
  obtain ⟨w, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := u) fun n => mem_closedBall_zero_iff.2 (hu2 n).le
  have hnorm : Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - 1 / ((φ n : ℝ) + 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (φ n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      have h2 := h1.inv_tendsto_atTop.const_sub (1 : ℝ)
      rw [sub_zero] at h2
      simpa only [one_div, Pi.inv_apply] using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hu1 (φ n)).le) fun n => (hu2 (φ n)).le
  have hw1 : ‖w‖ = 1 := tendsto_nhds_unique hlim.norm hnorm
  have hmem : ∀ n, u (φ n) ∈ ball (0 : ℂ) 1 := fun n => mem_ball_zero_iff.2 (hu2 _)
  have hpos : ∀ n, u (φ n) ≠ 0 := by
    intro n hc
    have h1 := hu1 (φ n)
    rw [hc, norm_zero] at h1
    have : (1 : ℝ) / ((φ n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (0 : ℝ) ≤ (φ n : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  have hfu : ∀ n, f (pt (u (φ n))) = pt (m (u (φ n)) / u (φ n)) := fun n =>
    hm.eq _ (hmem n) (hpos n)
  obtain ⟨⟨⟨-, -, hbij, -, -⟩, hcl⟩, hf0, -⟩ := hf
  have hwcl : pt w ∈ closure disc := by
    have h1 : w ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.2 hw1.le
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, h1, rfl⟩
  set y := f (pt w) with hy
  have hlimy : Tendsto (fun n => f (pt (u (φ n)))) atTop (𝓝 y) := by
    refine (hcl _ hwcl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto w).comp hlim
    · exact Eventually.of_forall fun n => subset_closure (mem_disc (hmem n))
  have hΩn : ∀ n, f (pt (u (φ n))) ∈ unboundedComp K := fun n => hbij.mapsTo (mem_disc (hmem n))
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpole : pole ∈ unboundedComp K := by rw [← hf0]; exact hbij.mapsTo (mem_disc h0mem)
  have hnot : ∀ z, y = pt z → Tendsto (fun n => m (u (φ n)) / u (φ n)) atTop (𝓝 z) ∧ z ∉ K := by
    intro z hz
    have ht : Tendsto (fun n => m (u (φ n)) / u (φ n)) atTop (𝓝 z) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff]
      have h2 : Tendsto (fun n => f (pt (u (φ n)))) atTop (𝓝 (pt z)) := hz ▸ hlimy
      exact h2.congr hfu
    refine ⟨ht, fun hzK => ?_⟩
    have h1 : M + ε ≤ ‖P.eval z‖ :=
      ge_of_tendsto' ((P.continuous.tendsto z).comp ht).norm fun n => (hu3 _).le
    have := hM z hzK
    linarith
  have hyΩ : y ∈ unboundedComp K := by
    by_cases hyp : y = pole
    · rw [hyp]; exact hpole
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hyp
    have hz' : y = pt z := hz.symm
    obtain ⟨-, hzK⟩ := hnot z hz'
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hzK
    have hNo : IsOpen (pt '' ball z δ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hyN : y ∈ pt '' ball z δ := ⟨z, mem_ball_self hδ, hz'.symm⟩
    obtain ⟨n, hn⟩ := (hlimy.eventually (hNo.mem_nhds hyN)).exists
    have hNp : IsPreconnected (pt '' ball z δ) :=
      (convex_ball z δ).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hΩp : IsPreconnected (unboundedComp K) := isPreconnected_connectedComponentIn
    have hun : IsPreconnected (unboundedComp K ∪ pt '' ball z δ) :=
      IsPreconnected.union _ (hΩn n) hn hΩp hNp
    have hsub : unboundedComp K ∪ pt '' ball z δ ⊆ (pt '' K)ᶜ := by
      refine union_subset (connectedComponentIn_subset _ _) ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact hball ha (OnePoint.coe_injective hab ▸ hb)
    exact hun.subset_connectedComponentIn (Or.inl hpole) hsub (Or.inr hyN)
  obtain ⟨_, ⟨v, hv, rfl⟩, hfv⟩ := hbij.surjOn hyΩ
  set h : ℂ → ℂ := fun x => value (invert (f (pt x))) with hh
  have hhm : ∀ x ∈ ball (0 : ℂ) 1, h x = x / m x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp only [hh, hf0, zero_div]; rfl
    simp only [hh, hm.eq x hx hx0, value_invert_pt, inv_div]
  have hmne : ∀ x ∈ ball (0 : ℂ) 1, m x ≠ 0 := fun x hx hc =>
    hm.ne x hx 0 h0 (by rw [hc, mul_zero])
  have hhd : DifferentiableOn ℂ h (ball 0 1) :=
    (differentiableOn_id.div hm.diff hmne).congr hhm
  have hhan : AnalyticOnNhd ℂ h (ball 0 1) := hhd.analyticOnNhd isOpen_ball
  have hhlim : Tendsto (fun n => h (u (φ n))) atTop (𝓝 (h v)) := by
    have hinv : Tendsto (fun n => (m (u (φ n)) / u (φ n))⁻¹) atTop (𝓝 (h v)) := by
      by_cases hyp : y = pole
      · have hv0 : h v = 0 := by simp only [hh, hfv, hyp]; rfl
        rw [hv0]
        have h2 : Tendsto (fun n => invert (f (pt (u (φ n))))) atTop (𝓝 (pt 0)) := by
          have := (Lib.SphereTopology.continuous_invert.tendsto y).comp hlimy
          rw [hyp] at this
          exact this
        have h3 : ∀ n, invert (f (pt (u (φ n)))) = pt (m (u (φ n)) / u (φ n))⁻¹ := by
          intro n
          have hF0 : m (u (φ n)) / u (φ n) ≠ 0 := div_ne_zero (hmne _ (hmem n)) (hpos n)
          rw [hfu n]
          change (if m (u (φ n)) / u (φ n) = 0 then pole else pt (m (u (φ n)) / u (φ n))⁻¹) = _
          rw [if_neg hF0]
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff]
        exact h2.congr h3
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hyp
      have hz' : y = pt z := hz.symm
      obtain ⟨ht, hzK⟩ := hnot z hz'
      have hz0 : z ≠ 0 := fun hc => hzK (hc ▸ h0)
      have hv0 : h v = z⁻¹ := by simp only [hh, hfv, hz', value_invert_pt]
      rw [hv0]; exact ht.inv₀ hz0
    refine hinv.congr fun n => ?_
    simp only [hh, hfu n, value_invert_pt]
  set δ : ℝ := (1 - ‖v‖) / 2 with hδ
  have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hsub : ball v δ ⊆ ball (0 : ℂ) 1 := by
    intro x hx
    rw [mem_ball_zero_iff]
    have h1 : ‖x - v‖ < δ := by rwa [← dist_eq_norm]
    have h2 := norm_le_norm_add_norm_sub' x v
    rw [hδ] at h1
    linarith
  have hopen : h '' ball v δ ∈ 𝓝 (h v) := by
    rcases hhan.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | ho
    · exfalso
      have hc0 : h =ᶠ[𝓝 0] fun _ => c := by
        filter_upwards [isOpen_ball.mem_nhds h0mem] with x hx using hc x hx
      have h1 : deriv h 0 = 0 := by rw [hc0.deriv_eq, deriv_const]
      have h2 : h =ᶠ[𝓝 0] fun x => x / m x := by
        filter_upwards [isOpen_ball.mem_nhds h0mem] with x hx using hhm x hx
      have hmd : DifferentiableAt ℂ m 0 := hm.diff.differentiableAt (isOpen_ball.mem_nhds h0mem)
      have h3 := ((hasDerivAt_id (0 : ℂ)).div hmd.hasDerivAt (hmne 0 h0mem)).deriv
      have h4 : deriv h 0 = deriv (fun x => x / m x) 0 := h2.deriv_eq
      change deriv (fun x => x / m x) 0 = _ at h3
      rw [← h4, h1] at h3
      simp only [id_eq, one_mul, zero_mul, sub_zero] at h3
      exact div_ne_zero (hmne 0 h0mem) (pow_ne_zero 2 (hmne 0 h0mem)) h3.symm
    · exact (ho _ hsub isOpen_ball).mem_nhds (mem_image_of_mem h (mem_ball_self hδ0))
  have hev : ∀ᶠ n in atTop, ‖u (φ n)‖ ≤ (1 + ‖v‖) / 2 := by
    filter_upwards [hhlim.eventually hopen] with n hn
    obtain ⟨x, hx, hxe⟩ := hn
    have hx1 := hsub hx
    rw [hhm x hx1, hhm _ (hmem n)] at hxe
    have hne : u (φ n) / m (u (φ n)) ≠ 0 := div_ne_zero (hpos n) (hmne _ (hmem n))
    have hx0 : x ≠ 0 := fun hc => hne (by rw [← hxe, hc, zero_div])
    have hF : m x / x = m (u (φ n)) / u (φ n) := by
      rw [← inv_div x, hxe, inv_div]
    have hxu : x = u (φ n) := by
      have := hbij.injOn (mem_disc hx1) (mem_disc (hmem n))
        (by rw [hm.eq x hx1 hx0, hfu n, hF])
      exact OnePoint.coe_injective this
    rw [← hxu]
    have h1 : ‖x - v‖ < δ := by rwa [← dist_eq_norm]
    have h2 := norm_le_norm_add_norm_sub' x v
    rw [hδ] at h1
    linarith
  have : (1 : ℝ) ≤ (1 + ‖v‖) / 2 := le_of_tendsto hnorm hev
  linarith

lemma exp_le_of_bound {K : Set ℂ} {s M : ℝ} {f : SphereMap} {n : ℕ} (hK : IsCompact K)
    (h0 : (0 : ℂ) ∈ K) (hf : reciprocalDisk K s f) {P : ℂ[X]} (hP : P.Monic)
    (hn : P.natDegree = n) (hM : ∀ z ∈ K, ‖P.eval z‖ ≤ M) : Real.exp s ^ n ≤ M := by
  obtain ⟨m, hm⟩ := exists_chart h0 hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r0, hr0, hb⟩ := boundary_bound hK h0 hf hm hM hε
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hr0 (one_pos : (0 : ℝ) < 1))
  have hrpos : 0 < r := (le_max_right _ _).trans_lt hr
  set g : ℂ → ℂ := fun w => ∑ k ∈ Finset.range (n + 1), P.coeff k * m w ^ k * w ^ (n - k) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    exact ((hm.diff.pow k).const_mul _).mul (differentiableOn_id.pow _)
  have hg0 : g 0 = (Real.exp s : ℂ) ^ n := by
    simp only [hg]
    rw [Finset.sum_eq_single n]
    · rw [← hn, hP.coeff_natDegree, hm.zero, Nat.sub_self, pow_zero, one_mul, mul_one]
    · intro k hk hkn
      have : n - k ≠ 0 := by
        have := Finset.mem_range.1 hk
        omega
      rw [zero_pow this, mul_zero]
    · exact fun h => absurd (Finset.self_mem_range_succ n) h
  have hgw : ∀ w : ℂ, w ≠ 0 → g w = w ^ n * P.eval (m w / w) := by
    intro w hw
    rw [eval_eq_sum_range, hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have : w ^ n = w ^ (n - k) * w ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [this, div_pow]
    field_simp
  have hmax : ‖g 0‖ ≤ M + ε := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
      ?_ ?_ (subset_closure (mem_ball_self hrpos))
    · refine ⟨hgd.mono (ball_subset_ball hr1.le), ?_⟩
      exact hgd.continuousOn.mono
        (by rw [closure_ball (0 : ℂ) hrpos.ne']; exact closedBall_subset_ball hr1)
    · intro w hw
      rw [frontier_ball (0 : ℂ) hrpos.ne', mem_sphere_zero_iff_norm] at hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hrpos)
      rw [hgw w hw0, norm_mul, norm_pow, hw]
      calc r ^ n * ‖P.eval (m w / w)‖ ≤ 1 * (M + ε) :=
            mul_le_mul (pow_le_one₀ hrpos.le hr1.le)
              (hb w (hw ▸ (le_max_left _ _).trans_lt hr) (hw ▸ hr1)) (norm_nonneg _) zero_le_one
        _ = M + ε := one_mul _
  rwa [hg0, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hmax

/-! ### Faber polynomials: monic polynomials close to `e ^ (n s)` on `K` -/
/-- The polynomials `a_n` with `∑ a_k(z) d_{n-k}(z) = γ_n`, where `d_0 = c`, `d_1 = β_1 - z`,
`d_j = β_j`. -/
noncomputable def faber (c : ℂ) (β γ : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => C (c⁻¹ * γ 0)
  | n + 1 => C c⁻¹ * (C (γ (n + 1)) + X * faber c β γ n -
      ∑ k : Fin (n + 1), faber c β γ k * C (β (n + 1 - k)))

lemma faber_deg {c : ℂ} (hc : c ≠ 0) (β γ : ℕ → ℂ) (h0 : γ 0 = c) (n : ℕ) :
    (faber c β γ n).natDegree = n ∧ (faber c β γ n).leadingCoeff = c⁻¹ ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [faber, h0, inv_mul_cancel₀ hc]; simp
    | succ n =>
      have hn := ih n (Nat.lt_succ_self n)
      have hne : faber c β γ n ≠ 0 := by
        intro h
        have := hn.2
        rw [h, leadingCoeff_zero] at this
        exact pow_ne_zero n (inv_ne_zero hc) this.symm
      have hX : (X * faber c β γ n).natDegree = n + 1 := by rw [natDegree_X_mul hne, hn.1]
      set S : ℂ[X] := ∑ k : Fin (n + 1), faber c β γ k * C (β (n + 1 - k)) with hS
      have hSd : S.natDegree ≤ n := by
        refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
        refine (natDegree_mul_C_le _ _).trans ?_
        rw [(ih k (by omega)).1]; omega
      have hlow : (C (γ (n + 1)) - S).degree < (X * faber c β γ n).degree := by
        refine degree_lt_degree ?_
        rw [hX]
        refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
        rw [natDegree_C]; omega
      have hsum : C (γ (n + 1)) + X * faber c β γ n - S =
          X * faber c β γ n + (C (γ (n + 1)) - S) := by ring
      rw [faber, ← hS, hsum]
      constructor
      · rw [natDegree_C_mul (inv_ne_zero hc), natDegree_add_eq_left_of_degree_lt hlow, hX]
      · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_add_of_degree_lt' hlow,
          leadingCoeff_mul, leadingCoeff_X, one_mul, hn.2, pow_succ']

lemma exists_monic_bound {K : Set ℂ} {s c' : ℝ} {f : SphereMap} (hK : IsCompact K)
    (h0 : (0 : ℂ) ∈ K) (hf : reciprocalDisk K s f) (hc' : Real.exp s < c') :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ K, ‖P.eval z‖ ≤ c' ^ n := by
  obtain ⟨m, hm⟩ := exists_chart h0 hf
  set c : ℂ := (Real.exp s : ℂ) with hc
  have hc0 : c ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hcpos : 0 < Real.exp s := Real.exp_pos _
  have hc'pos : 0 < c' := hcpos.trans hc'
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (show Real.exp s / c' < 1 by rwa [div_lt_one hc'pos])
  have hρ0 : 0 < ρ := (div_pos hcpos hc'pos).trans hρ
  set N : ℂ → ℂ := fun v => m v - v * deriv m v with hN
  set Dz : ℂ → ℂ → ℂ := fun z v => m v - v * z with hDz
  set H : ℂ → ℂ → ℂ := fun z v => N v / Dz z v with hH
  have hmd : DifferentiableOn ℂ (deriv m) (ball 0 1) := hm.diff.deriv isOpen_ball
  have hNd : DifferentiableOn ℂ N (ball 0 1) := hm.diff.sub (differentiableOn_id.mul hmd)
  have hDd : ∀ z, DifferentiableOn ℂ (Dz z) (ball 0 1) := fun z =>
    hm.diff.sub (differentiableOn_id.mul_const z)
  have hDne : ∀ z ∈ K, ∀ v ∈ ball (0 : ℂ) 1, Dz z v ≠ 0 := fun z hz v hv =>
    sub_ne_zero.2 (hm.ne v hv z hz)
  have hHd : ∀ z ∈ K, DifferentiableOn ℂ (H z) (ball 0 1) := fun z hz =>
    hNd.div (hDd z) (hDne z hz)
  -- Taylor coefficients
  set a : ℂ → ℕ → ℂ := fun z n => iteratedDeriv n (H z) 0 / n.factorial with ha
  set β : ℕ → ℂ := fun n => iteratedDeriv n m 0 / n.factorial with hβ
  set γ : ℕ → ℂ := fun n => iteratedDeriv n N 0 / n.factorial with hγ
  have hγ0 : γ 0 = c := by
    simp only [hγ, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hN, zero_mul,
      sub_zero, hm.zero, hc]
  have hsmooth : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (ball 0 1) → ∀ n : ℕ, ContDiffAt ℂ n g 0 :=
    fun hg n => (hg.analyticOnNhd isOpen_ball 0 h0mem).contDiffAt
  have hconv : ∀ z ∈ K, ∀ n, γ n = ∑ i ∈ Finset.range (n + 1),
      a z i * (iteratedDeriv (n - i) (Dz z) 0 / (n - i).factorial) := by
    intro z hz n
    have hprod : N =ᶠ[𝓝 0] H z * Dz z := by
      filter_upwards [isOpen_ball.mem_nhds h0mem] with v hv
      simp only [Pi.mul_apply, hH, div_mul_cancel₀ _ (hDne z hz v hv)]
    have h1 := (hprod.iteratedDeriv_eq n).trans
      (iteratedDeriv_mul (hsmooth (hHd z hz) n) (hsmooth (hDd z) n))
    simp only [hγ, h1, Finset.sum_div, ha]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hfac : (n.choose i : ℂ) * i.factorial * (n - i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    have hjf : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - i).factorial_ne_zero
    field_simp
    rw [← hfac]
    ring
  have hD0 : ∀ z, iteratedDeriv 0 (Dz z) 0 = c := fun z => by
    simp only [iteratedDeriv_zero, hDz, zero_mul, sub_zero, hm.zero, hc]
  have hDj : ∀ z j, iteratedDeriv (j + 1) (Dz z) 0 / (j + 1).factorial =
      β (j + 1) - if j = 0 then z else 0 := by
    intro z j
    have h1 : iteratedDeriv (j + 1) (Dz z) 0 =
        iteratedDeriv (j + 1) m 0 - iteratedDeriv (j + 1) (fun v : ℂ => v * z) 0 :=
      iteratedDeriv_sub (hsmooth hm.diff _) (contDiffAt_id.mul contDiffAt_const)
    have h2 : iteratedDeriv (j + 1) (fun v : ℂ => v * z) 0 = if j = 0 then z else 0 := by
      rw [iteratedDeriv_succ']
      have : deriv (fun v : ℂ => v * z) = fun _ => z := by
        funext v; exact ((hasDerivAt_id v).mul_const z).deriv.trans (one_mul z)
      rw [this, iteratedDeriv_const]
    rw [h1, h2, sub_div]
    congr 1
    split
    · next hj => subst hj; simp
    · simp
  have hfab : ∀ z ∈ K, ∀ n, a z n = (faber c β γ n).eval z := by
    intro z hz n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := hconv z hz n
      rw [Finset.sum_range_succ, Nat.sub_self, hD0, Nat.factorial_zero, Nat.cast_one, div_one] at h1
      cases n with
      | zero =>
        rw [Finset.sum_range_zero, zero_add] at h1
        rw [faber, eval_C, h1]
        field_simp
      | succ n =>
        have h2 : ∑ i ∈ Finset.range (n + 1),
              a z i * (iteratedDeriv (n + 1 - i) (Dz z) 0 / (n + 1 - i).factorial) =
            (∑ k : Fin (n + 1), (faber c β γ k).eval z * β (n + 1 - k)) -
              (faber c β γ n).eval z * z := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (faber c β γ k).eval z * β (n + 1 - k))]
          have h3 : ∀ i ∈ Finset.range (n + 1),
              a z i * (iteratedDeriv (n + 1 - i) (Dz z) 0 / (n + 1 - i).factorial) =
                (faber c β γ i).eval z * β (n + 1 - i) -
                  if i = n then (faber c β γ n).eval z * z else 0 := by
            intro i hi
            have hin : i < n + 1 := Finset.mem_range.1 hi
            have hj : n + 1 - i = (n - i) + 1 := by omega
            rw [ih i hin, hj, hDj, mul_sub]
            congr 1
            by_cases hie : i = n
            · subst hie; simp
            · have : n - i ≠ 0 := by omega
              simp [hie, this]
          rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            if_pos (Finset.self_mem_range_succ n)]
        rw [h2] at h1
        rw [faber]
        simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_finsetSum]
        rw [eq_inv_mul_iff_mul_eq₀ hc0]
        linear_combination -h1
  -- Cauchy estimate on the circle of radius ρ
  have hsph : sphere (0 : ℂ) ρ ⊆ ball 0 1 := fun v hv => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv]; exact hρ1
  have hcb : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hbound : ∃ B : ℝ, ∀ z ∈ K, ∀ v ∈ sphere (0 : ℂ) ρ, ‖H z v‖ ≤ B := by
    have hcont : ContinuousOn (fun p : ℂ × ℂ => N p.2 / (m p.2 - p.2 * p.1))
        (K ×ˢ sphere (0 : ℂ) ρ) := by
      have hsnd : MapsTo Prod.snd (K ×ˢ sphere (0 : ℂ) ρ) (ball (0 : ℂ) 1) :=
        fun p hp => hsph hp.2
      refine (hNd.continuousOn.comp continuousOn_snd hsnd).div
        ((hm.diff.continuousOn.comp continuousOn_snd hsnd).sub
          (continuousOn_snd.mul continuousOn_fst)) fun p hp => ?_
      exact hDne p.1 hp.1 p.2 (hsph hp.2)
    obtain ⟨B, hB⟩ := (hK.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun z hz v hv => hB (z, v) ⟨hz, hv⟩⟩
  obtain ⟨B, hB⟩ := hbound
  have hcoef : ∀ z ∈ K, ∀ n, ‖(faber c β γ n).eval z‖ ≤ B / ρ ^ n := by
    intro z hz n
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ0
      (f := H z) (c := 0) (C := B)
      ⟨(hHd z hz).mono (ball_subset_closedBall.trans hcb), (hHd z hz).continuousOn.mono
        (by rw [closure_ball (0 : ℂ) hρ0.ne']; exact hcb)⟩ (hB z hz)
    have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [← hfab z hz n]
    simp only [ha, norm_div, norm_natCast]
    rw [div_le_iff₀ hnf]
    refine h1.trans_eq ?_
    ring
  -- choose the degree
  have hq : 1 < c' * ρ / Real.exp s := by
    rw [one_lt_div hcpos]
    rw [div_lt_iff₀ hc'pos] at hρ
    linarith [hρ, mul_comm ρ c']
  obtain ⟨n, hnB, hn1⟩ : ∃ n : ℕ, B ≤ (c' * ρ / Real.exp s) ^ n ∧ 1 ≤ n := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop B
    exact (h1.and (eventually_ge_atTop 1)).exists
  obtain ⟨hdeg, hlead⟩ := faber_deg hc0 β γ hγ0 n
  refine ⟨n, hn1, C (c ^ n) * faber c β γ n, ?_, ?_, ?_⟩
  · unfold Monic
    rw [leadingCoeff_mul, leadingCoeff_C, hlead, ← mul_pow, mul_inv_cancel₀ hc0, one_pow]
  · rw [natDegree_C_mul (pow_ne_zero n hc0), hdeg]
  · intro z hz
    rw [eval_mul, eval_C, norm_mul, norm_pow, hc, norm_real, Real.norm_of_nonneg hcpos.le]
    calc Real.exp s ^ n * ‖(faber c β γ n).eval z‖ ≤ Real.exp s ^ n * (B / ρ ^ n) :=
          mul_le_mul_of_nonneg_left (hcoef z hz n) (by positivity)
      _ ≤ Real.exp s ^ n * ((c' * ρ / Real.exp s) ^ n / ρ ^ n) := by gcongr
      _ = c' ^ n := by
          rw [div_pow, mul_pow]
          have h1 : Real.exp s ^ n ≠ 0 := pow_ne_zero _ hcpos.ne'
          have h2 : ρ ^ n ≠ 0 := pow_ne_zero _ hρ0.ne'
          field_simp

/-! ### the Borel functional -/
/-- A monic polynomial of degree `n + 1` with coefficients from a dense sequence. -/
noncomputable def monicOf (i : Σ n : ℕ, Fin (n + 1) → ℕ) : ℂ[X] :=
  X ^ (i.1 + 1) + ∑ k : Fin (i.1 + 1), C (TopologicalSpace.denseSeq ℂ (i.2 k)) * X ^ (k : ℕ)

lemma monicOf_low (i : Σ n : ℕ, Fin (n + 1) → ℕ) :
    (∑ k : Fin (i.1 + 1), C (TopologicalSpace.denseSeq ℂ (i.2 k)) * X ^ (k : ℕ)).degree <
      ((i.1 + 1 : ℕ) : WithBot ℕ) := degree_sum_fin_lt _

lemma monicOf_monic (i) : (monicOf i).Monic := monic_X_pow_add (monicOf_low i)

lemma monicOf_natDegree (i) : (monicOf i).natDegree = i.1 + 1 := by
  refine natDegree_eq_of_degree_eq_some ?_
  have h := monicOf_low i
  rw [monicOf, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

/-- `sup ‖P‖` over the trace of the curve, `∞` if the trace passes through infinity. -/
noncomputable def supOn (P : ℂ[X]) (A : Curve) : ℝ≥0∞ :=
  ⨆ u : unitInterval, (A.rep u).elim ∞ fun z => ‖P.eval z‖ₑ

lemma continuous_elim {P : ℂ[X]} (hP : 0 < P.degree) :
    Continuous fun x : Sph => x.elim ∞ fun z => ‖P.eval z‖ₑ := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · change Tendsto (fun z : ℂ => ‖P.eval z‖ₑ) (coclosedCompact ℂ) (𝓝 ∞)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => ‖P.eval z‖) (Bornology.cobounded ℂ) atTop :=
      P.tendsto_norm_atTop hP tendsto_norm_cobounded_atTop
    have h2 := ENNReal.tendsto_ofReal_atTop.comp h1
    simpa only [Function.comp_def, ofReal_norm] using h2
  · exact continuous_enorm.comp P.continuous

lemma measurable_supOn {P : ℂ[X]} (hP : 0 < P.degree) : Measurable (supOn P) := by
  have h1 : LowerSemicontinuous fun p : RawCurve => ⨆ u, (p u).elim ∞ fun z => ‖P.eval z‖ₑ :=
    lowerSemicontinuous_iSup fun u =>
      ((continuous_elim hP).comp (continuous_eval_const u)).lowerSemicontinuous
  exact h1.measurable.comp Lib.CurveRepMeasurable.measurable_rep

noncomputable def capFun (A : Curve) : ℝ≥0∞ :=
  ⨅ i : Σ n : ℕ, Fin (n + 1) → ℕ, supOn (monicOf i) A ^ (((i.1 + 1 : ℕ) : ℝ)⁻¹)

lemma measurable_capFun : Measurable capFun := by
  refine Measurable.iInf fun i => (measurable_supOn ?_).pow_const _
  rw [degree_eq_natDegree (monicOf_monic i).ne_zero, monicOf_natDegree]
  exact_mod_cast Nat.succ_pos _

lemma rep_image (A : Curve) : A.trace = range A.rep := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (IGBlueprint.Lib.CurveMeas.run_rep A ht).symm⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u, u.2, IGBlueprint.Lib.CurveMeas.run_rep A u.2⟩

lemma capFun_eq {A : Curve} {K : Set ℂ} {s : ℝ} {f : SphereMap} (hK : IsCompact K)
    (h0 : (0 : ℂ) ∈ K) (hf : reciprocalDisk K s f) (htr : A.trace = pt '' K) :
    capFun A = ENNReal.ofReal (Real.exp s) := by
  have hsup : ∀ (P : ℂ[X]), supOn P A = ⨆ z ∈ K, ‖P.eval z‖ₑ := by
    intro P
    rw [rep_image] at htr
    refine le_antisymm (iSup_le fun u => ?_) (iSup₂_le fun z hz => ?_)
    · obtain ⟨z, hz, hzu⟩ : A.rep u ∈ pt '' K := htr ▸ mem_range_self u
      rw [← hzu]
      exact le_iSup₂ (f := fun z (_ : z ∈ K) => ‖P.eval z‖ₑ) z hz
    · obtain ⟨u, hu⟩ : pt z ∈ range A.rep := htr.symm ▸ mem_image_of_mem pt hz
      refine le_iSup_of_le u ?_
      rw [hu]; exact le_rfl
  have hroot : ∀ (x : ℝ) (n : ℕ), 0 ≤ x →
      ENNReal.ofReal (x ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) = ENNReal.ofReal x := by
    intro x n hx
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hx _) (by positivity),
      Real.pow_rpow_inv_natCast hx n.succ_ne_zero]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hc' : Real.exp s < Real.exp s + ε / 2 := by
      have : (0 : ℝ) < ε := hε
      linarith
    obtain ⟨n, hn1, P, hP, hdeg, hb⟩ := exists_monic_bound hK h0 hf hc'
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    -- approximate the coefficients
    have hε2 : (0 : ℝ) < ε / 2 := by
      have : (0 : ℝ) < ε := hε
      linarith
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
    have hR1 : ∀ z ∈ K, ‖z‖ ≤ max R 1 := fun z hz => (hR z hz).trans (le_max_left _ _)
    have happ : ∀ η > (0 : ℝ), ∃ i : Σ n : ℕ, Fin (n + 1) → ℕ, i.1 = d ∧
        ∀ z ∈ K, ‖(monicOf i).eval z‖ ≤ (Real.exp s + ε / 2) ^ (d + 1) + η := by
      intro η hη
      set T : ℝ := ∑ k : Fin (d + 1), max R 1 ^ (k : ℕ) with hT
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => pow_nonneg (zero_le_one.trans
        (le_max_right _ _)) _
      have hτ : 0 < η / (T + 1) := div_pos hη (by linarith)
      have hch : ∀ k : Fin (d + 1), ∃ j : ℕ,
          dist (P.coeff k) (TopologicalSpace.denseSeq ℂ j) < η / (T + 1) := fun k =>
        (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt _ hτ
      choose j hj using hch
      refine ⟨⟨d, j⟩, rfl, fun z hz => ?_⟩
      have hPz : P.eval z = z ^ (d + 1) + ∑ k : Fin (d + 1), P.coeff k * z ^ (k : ℕ) := by
        rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg, hP.coeff_natDegree, one_mul,
          add_comm, hdeg, Fin.sum_univ_eq_sum_range (fun k => P.coeff k * z ^ k)]
      have hQz : (monicOf ⟨d, j⟩).eval z =
          z ^ (d + 1) + ∑ k : Fin (d + 1), TopologicalSpace.denseSeq ℂ (j k) * z ^ (k : ℕ) := by
        simp only [monicOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
      have hdiff : ‖(monicOf ⟨d, j⟩).eval z - P.eval z‖ ≤ η := by
        rw [hQz, hPz, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin (d + 1), ‖TopologicalSpace.denseSeq ℂ (j k) * z ^ (k : ℕ) -
            P.coeff k * z ^ (k : ℕ)‖ ≤ η / (T + 1) * max R 1 ^ (k : ℕ) := by
          intro k
          rw [← sub_mul, norm_mul, norm_pow]
          refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (hR1 z hz) _)
            (pow_nonneg (norm_nonneg _) _) hτ.le
          rw [← dist_eq_norm, dist_comm]
          exact (hj k).le
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
        rw [← Finset.mul_sum, ← hT, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      have h2 := norm_le_norm_add_norm_sub' ((monicOf ⟨d, j⟩).eval z) (P.eval z)
      exact h2.trans (add_le_add (hb z hz) hdiff)
    obtain ⟨η, hη, hηb⟩ : ∃ η > (0 : ℝ),
        (Real.exp s + ε / 2) ^ (d + 1) + η ≤ (Real.exp s + ε) ^ (d + 1) := by
      have hlt : (Real.exp s + ε / 2) ^ (d + 1) < (Real.exp s + ε) ^ (d + 1) := by
        refine pow_lt_pow_left₀ (by linarith) ?_ d.succ_ne_zero
        have := Real.exp_pos s
        linarith
      exact ⟨_, sub_pos.2 hlt, by linarith⟩
    obtain ⟨⟨d', j⟩, hd, hQ⟩ := happ η hη
    dsimp only at hd
    subst hd
    refine (iInf_le _ ⟨d', j⟩).trans ?_
    have hsupQ : supOn (monicOf ⟨d', j⟩) A ≤
        ENNReal.ofReal ((Real.exp s + ε) ^ (d' + 1)) := by
      rw [hsup]
      refine iSup₂_le fun z hz => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hQ z hz).trans hηb)
    refine (ENNReal.rpow_le_rpow hsupQ (by positivity)).trans ?_
    have hnn : 0 ≤ Real.exp s + ε := add_nonneg (Real.exp_pos _).le ε.2
    rw [hroot _ _ hnn]
    exact le_of_eq (by rw [ENNReal.ofReal_add (Real.exp_pos s).le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])
  · refine le_iInf fun i => ?_
    have hne : supOn (monicOf i) A ≠ ∞ → ∀ z ∈ K,
        ‖(monicOf i).eval z‖ ≤ (supOn (monicOf i) A).toReal := by
      intro htop z hz
      rw [← toReal_enorm]
      refine ENNReal.toReal_mono htop ?_
      rw [hsup]
      exact le_iSup₂ (f := fun z (_ : z ∈ K) => ‖(monicOf i).eval z‖ₑ) z hz
    by_cases htop : supOn (monicOf i) A = ∞
    · rw [htop, ENNReal.top_rpow_of_pos (by positivity)]; exact le_top
    have h1 := exp_le_of_bound hK h0 hf (monicOf_monic i) (monicOf_natDegree i) (hne htop)
    rw [← hroot _ i.1 (Real.exp_pos s).le, ← ENNReal.ofReal_toReal htop]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) (by positivity)

/-- The capacity of a prefix of a generated ray is a measurable function of the prefix. -/
theorem capTimeMeas : ∃ T : Curve → ℝ, Measurable T ∧ ∀ e : PlaneRay, e.generated → ∀ t : ℝ,
    T (e.prefixTo t) = t := by
  refine ⟨fun A => Real.log (capFun A).toReal,
    Real.measurable_log.comp measurable_capFun.ennreal_toReal, fun e he t => ?_⟩
  have hg := he t
  have hfin := IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq hg
  have htr : (e.prefixTo t).trace = pt '' e.trace t := by
    rw [← hfin]
    refine (image_preimage_eq_of_subset ?_).symm
    intro x hx
    rw [IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hg,
      IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw] at hx
    rw [IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw] at hx
    obtain ⟨z, -, hz⟩ := hx
    exact ⟨z, hz⟩
  have hK : IsCompact (e.trace t) := by
    have h1 : IsCompact (e.prefixTo t).trace := by
      rw [rep_image]; exact isCompact_range (map_continuous _)
    rw [← hfin]
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff
      (fun x hx => by rw [htr] at hx; obtain ⟨z, -, hz⟩ := hx; exact ⟨z, hz⟩)).2 h1
  have h := capFun_eq (A := e.prefixTo t) hK (mem_insert 0 _) (hg.2.2.2 t le_rfl).2.1.1 htr
  change Real.log (capFun (e.prefixTo t)).toReal = t
  rw [h, ENNReal.toReal_ofReal (Real.exp_pos t).le, Real.log_exp]

end IGBlueprint.Cut79

end Part_CapTime

end
