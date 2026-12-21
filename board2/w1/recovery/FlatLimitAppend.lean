
/-- A continuous uniform limit of the predictable grid sums is constant
where the test integrand vanishes. Two mesh intervals allow the backward
averages to clear the left endpoint of the flat interval. -/
theorem predictableSum_flat_uniform {Ω : Type} {p : Ω → ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (ω : Ω) {L : ℝ≥0∞} {J : ℝ≥0 → ℝ} {f : ℕ → ℕ} (hf : StrictMono f)
    (hJ : Continuous J) (hlim : TendstoUniformly
      (fun n t => predictableSum p B (fun _ => min (t:ℝ≥0∞) L) (f n) ω) J atTop)
    {s t : ℝ≥0} (hst : s<t) (ht : (t:ℝ≥0∞)≤L)
    (hp : ∀ v,s≤v → v≤t → p ω v=0) : J s=J t := by
  let u (n : ℕ) := s+2*((f n:ℝ≥0)+1)⁻¹
  have hu : Tendsto u atTop (𝓝 s) := by
    have hδ : Tendsto (fun n => ((f n:ℝ≥0)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ≥0)) atTop atTop).comp hf.tendsto_atTop).atTop_add_const_right 1)
    simpa only [u,mul_zero,add_zero] using tendsto_const_nhds.add (hδ.const_mul (2:ℝ≥0))
  have huEvent : ∀ᶠ n in atTop,u n≤t := ((tendsto_order.1 hu).2 t hst).mono fun _ h => h.le
  let A (n : ℕ) (v : ℝ≥0) := predictableSum p B (fun _ => min (v:ℝ≥0∞) L) (f n) ω
  have hAt : Tendsto (fun n => A n t) atTop (𝓝 (J t)) := hlim.tendsto_at t
  have hDiff : Tendsto (fun n => dist (J (u n)) (A n (u n))) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun _ => hε.trans_le dist_nonneg,fun ε hε => ?_⟩
    exact ((Metric.tendstoUniformly_iff.1 hlim) ε hε).mono fun n hn => hn (u n)
  have hAu : Tendsto (fun n => A n (u n)) atTop (𝓝 (J s)) := by
    apply tendsto_of_dist_tendsto_zero (f := fun n => J (u n)) ((hJ.tendsto s).comp hu)
    simpa only [dist_comm] using hDiff
  have hEq : (fun n => A n t)=ᶠ[atTop] fun n => A n (u n) := by
    filter_upwards [huEvent] with n hn
    have hmin : min (t:ℝ≥0∞) L=(t:ℝ≥0∞) := min_eq_left ht
    have hmin' : min (u n:ℝ≥0∞) L=(u n:ℝ≥0∞) := min_eq_left ((ENNReal.coe_le_coe.2 hn).trans ht)
    dsimp only [A]
    rw [hmin,hmin']
    apply predictableSum_eq_of_zero_after ω (f n) _ hn hp
    dsimp [u]
    push_cast
    exact le_rfl
  exact tendsto_nhds_unique hAu (hAt.congr' hEq)
