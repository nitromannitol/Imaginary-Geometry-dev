import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N59_2FinTip

/-!
# Node 27.3: a new tip has one access and no pocket nearby

`New e τ`: at the time `τ` the second mark is off the tip, the points of the ray shortly before `τ` were not
visited before, and the tip has one access. This holds almost surely at a fixed time before the exit
(`ae_new`). `near_bank`: then all points close to the tip and off the past are values of the half-disc chart
close to the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N24_3Fin (F E J Hull ext)
open IGBlueprint.Lib.N22_1Fin (Leaves)
open IGBlueprint.Lib.N26_1Fin (bare)

/-- A new tip at the time `τ`. -/
structure New (e : PlaneRay) (τ : ℝ) : Prop where
  X : e.X τ ∈ Ioo 0 (2 * π)
  fresh : ∃ s < τ, ∀ t ∈ Ioc s τ, e.η t ≠ 0 ∧ ∀ u < t, e.η u ≠ e.η t
  one : ∀ z ∈ circle, e.inv τ (pt z) = pt (e.η τ) → z = cis (e.w τ)

theorem new_of_good {e : PlaneRay} (h : N28_1Fin.GoodPlane e) {τ : ℝ} (hX : e.X τ ∈ Ioo 0 (2 * π)) :
    New e τ := by
  refine ⟨hX, ?_, fun z hz he => N28_1Fin.access_unique h τ hz he⟩
  have hc : Continuous fun t : ℝ≥0 => e.X (τ - 1 + t) := (h.passive (τ - 1)).1
  have h1 : ContinuousWithinAt e.X (Ici (τ - 1)) τ := by
    have h2 : ContinuousAt (fun t : ℝ => e.X (τ - 1 + (t - (τ - 1)).toNNReal)) τ :=
      (hc.comp (by fun_prop : Continuous fun t : ℝ => (t - (τ - 1)).toNNReal)).continuousAt
    refine (h2.continuousWithinAt (s := Ici (τ - 1))).congr (fun t ht => ?_) ?_
    · rw [Real.coe_toNNReal _ (sub_nonneg.2 ht)]; congr 1; ring
    · rw [Real.coe_toNNReal _ (by linarith)]; congr 1; ring
  have h3 : ∀ᶠ t in 𝓝 τ, e.X t ∈ Ioo 0 (2 * π) := by
    have := h1 (Ioo_mem_nhds hX.1 hX.2)
    rw [mem_map, nhdsWithin_eq_nhds.2 (Ici_mem_nhds (by linarith))] at this
    exact this
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨τ - ε, by linarith, fun t ht => ⟨h.ne t, fun u hu he => ?_⟩⟩
  have h5 := h4 (show dist t τ < ε by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  rcases N28_1Fin.collision_of_repeat h hu he with h6 | h6
  · exact h5.1.ne' h6
  · exact h5.2.ne h6

theorem new_congr {e e' : PlaneRay} {T τ : ℝ} (hη : ∀ u ≤ T, e'.η u = e.η u) (hX : ∀ u ≤ T, e'.X u = e.X u)
    (hU : ∀ u ≤ T, cis (e'.U u) = cis (e.U u)) (ht : τ ≤ T) (h : New e τ) : New e' τ := by
  obtain ⟨a, ⟨s, hs, b⟩, c⟩ := h
  refine ⟨by rwa [hX τ ht], ⟨s, hs, fun t htt => ?_⟩, fun z hz he => ?_⟩
  · rw [hη t (htt.2.trans ht)]
    refine ⟨(b t htt).1, fun u hu => ?_⟩
    rw [hη u (hu.le.trans (htt.2.trans ht))]; exact (b t htt).2 u hu
  · have hi : e'.inv τ = e.inv τ := by unfold PlaneRay.inv; rw [N29_6Fin.trace_congr hη ht]
    have hw : e'.w τ = e.w τ := by unfold PlaneRay.w fracTurn; rw [hU τ ht]
    rw [hi, hη τ ht] at he
    rw [hw]; exact c z hz he

/-- **At a fixed time before the exit the tip is new.** -/
theorem ae_new {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) (σ : ℝ) :
    ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) m V U, σ ≤ x.1.exitTime V → New x.1 σ := by
  have hp : (Seed.flow k 0 0).good := good_flow hk
  refine N29_6Fin.transfer hp hU hV (N22_1Fin.uniqueExit _ hp _ _ hU V hV)
    (P := fun e => σ ≤ e.exitTime V → New e σ) ?_ ?_
  · intro e hl
    rw [N26_1Fin.bare_exit hl]
    refine imp_congr_right fun ht => ?_
    have hU : ∀ u ≤ e.exitTime V, cis ((bare V e).U u) = cis (e.U u) := fun u hu => by
      obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U (e.exitTime V))
      have h1 : (bare V e).U u = e.U u + (-n : ℤ) * (2 * π) := by
        show fracTurn (e.U (e.exitTime V)) + (e.U (min u (e.exitTime V)) - e.U (e.exitTime V)) = _
        rw [min_eq_left hu]
        unfold fullTurn at hn
        push_cast
        linarith
      rw [h1]
      unfold cis
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩
    have hX : ∀ u ≤ e.exitTime V, (bare V e).X u = e.X u := fun u hu => by
      show e.X (min (e.exitTime V) u) = _
      rw [min_eq_right hu]
    have hη : ∀ u ≤ e.exitTime V, (bare V e).η u = e.η u := fun u hu => by
      show e.η (min (e.exitTime V) u) = _
      rw [min_eq_right hu]
    exact ⟨new_congr (fun u hu => (hη u hu).symm) (fun u hu => (hX u hu).symm) (fun u hu => (hU u hu).symm) ht,
      new_congr hη hX hU ht⟩
  · filter_upwards [N28_1Fin.ae_goodPlane hp hk.2, N28_1Fin.ae_interior hp.1 hp.2 (N21_2Fin.planeLaw hp) σ]
      with e h1 h2 _ using new_of_good h1 h2

/-! ### The neighbourhood of a new tip -/

section Near

variable {e : PlaneRay} {T τ : ℝ}

/-- No pocket is near the tip. -/
theorem New.no_pocket (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) :
    ∃ ρ > 0, ball (e.η τ) ρ \ e.trace τ ⊆ ext (e.trace τ) := by
  obtain ⟨s, hs, hf⟩ := hN.fresh
  have hh := N24_3Fin.hull_trace hg hτ
  have hh' := N24_3Fin.hull_trace hg (hs.le.trans hτ)
  have hA : N59_2Fin.TipArc (e.trace τ) (e.η τ) (fun r => e.η (s + r * (τ - s))) (e.trace s) := by
    have hm : ∀ r ∈ Icc (0 : ℝ) 1, s ≤ s + r * (τ - s) ∧ s + r * (τ - s) ≤ τ := fun r hr => by
      constructor <;> nlinarith [hr.1, hr.2]
    refine ⟨hh'.comp, ?_, ?_, by simp, ?_, ?_⟩
    · exact hg.2.2.1.comp (by fun_prop) fun r hr => (hm r hr).2.trans hτ
    · have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, r < r' →
          e.η (s + r * (τ - s)) ≠ e.η (s + r' * (τ - s)) := fun r hr r' hr' hlt =>
        (hf _ ⟨by nlinarith [hr.1], (hm r' hr').2⟩).2 _ (by nlinarith)
      intro r hr r' hr' he
      rcases lt_trichotomy r r' with h | h | h
      · exact absurd he (key r hr r' hr' h)
      · exact h
      · exact absurd he.symm (key r' hr' r hr h)
    · ext w
      unfold PlaneRay.trace
      simp only [mem_insert_iff, mem_image, mem_Iic, mem_union]
      constructor
      · rintro (h | ⟨u, hu, rfl⟩)
        · exact Or.inl (Or.inl h)
        · rcases le_or_gt u s with h | h
          · exact Or.inl (Or.inr ⟨u, h, rfl⟩)
          · refine Or.inr ⟨(u - s) / (τ - s), ⟨div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
            rw [div_mul_cancel₀ _ (by linarith : τ - s ≠ 0)]; congr 1; ring
      · rintro ((h | ⟨u, hu, rfl⟩) | ⟨r, hr, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, hu.trans hs.le, rfl⟩
        · exact Or.inr ⟨_, (hm r hr).2, rfl⟩
    · rintro r hr (h | ⟨u, hu, h⟩)
      · exact (hf _ ⟨by nlinarith [hr.1], (hm r ⟨hr.1.le, hr.2⟩).2⟩).1 h
      · exact (hf _ ⟨by nlinarith [hr.1], (hm r ⟨hr.1.le, hr.2⟩).2⟩).2 u
          (lt_of_le_of_lt hu (by nlinarith [hr.1])) h
  obtain ⟨ρ, hρ, -, hc⟩ := hA.local_conn one_pos
  refine ⟨ρ, hρ, fun q hq => ?_⟩
  -- a point of the exterior near the tip
  have hw : ‖cis (e.w τ)‖ = 1 := by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
  have h0 : cis (e.w τ) ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
  have hF : F (e.trace τ) (cis (e.w τ)) = e.η τ := by
    have h1 := hh.mapOf_eq hw.le h0
    rw [N24_3Fin.mapOf_trace hg hτ] at h1
    exact OnePoint.coe_injective (h1.symm.trans (hg.2.2.2 τ hτ).2.1.2)
  obtain ⟨p, hp, hpe⟩ : ∃ p ∈ ball (e.η τ) ρ, p ∈ ext (e.trace τ) := by
    have h1 : ContinuousWithinAt (F (e.trace τ)) (N21_3.puncDisc : Set ℂ) (cis (e.w τ)) :=
      ((hh.F_cont) _ ⟨by simp [hw], h0⟩).mono fun w hw => by
        obtain ⟨h1, h2⟩ := N24_3Fin.mem_punc.1 hw
        exact ⟨by simp [h1.le], h2⟩
    have h2 : (𝓝[(N21_3.puncDisc : Set ℂ)] (cis (e.w τ))).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
      set c : ℝ := max (1 / 2) (1 - ε / 2)
      have hc1 : c < 1 := max_lt (by norm_num) (by linarith)
      have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      refine ⟨c * cis (e.w τ), N24_3Fin.mem_punc.2 ⟨?_, ?_⟩, ?_⟩
      · rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hc0.le]; exact hc1
      · exact mul_ne_zero (by exact_mod_cast hc0.ne') h0
      · rw [dist_eq_norm, show cis (e.w τ) - c * cis (e.w τ) = ((1 - c : ℝ) : ℂ) * cis (e.w τ) by push_cast; ring,
          norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith [le_max_right (1 / 2) (1 - ε / 2)]
    have h3 := h1 (by rw [hF]; exact ball_mem_nhds _ hρ)
    have h4 : ∀ᶠ w in 𝓝[(N21_3.puncDisc : Set ℂ)] (cis (e.w τ)), F (e.trace τ) w ∈ ball (e.η τ) ρ := h3
    obtain ⟨w, hw1, hw2⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨_, hw1, hh.F_mem hw2⟩
  have hpK := N24_3Fin.Hull.ext_disjoint hpe
  have h4 : q ∈ connectedComponentIn (e.trace τ)ᶜ p :=
    connectedComponentIn_mono p (fun w hw => hw.2) (hc p ⟨hp, hpK⟩ q hq)
  -- components of the plane lie in components of the sphere
  have h5 : IsPreconnected (pt '' connectedComponentIn (e.trace τ)ᶜ p) :=
    isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
  have h6 : pt '' connectedComponentIn (e.trace τ)ᶜ p ⊆ (pt '' e.trace τ)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    rw [OnePoint.coe_injective he] at hw'
    exact connectedComponentIn_subset _ _ hw hw'
  have h7 := h5.subset_connectedComponentIn (x := pt p) ⟨p, mem_connectedComponentIn hpK, rfl⟩ h6
  have h8 : pt p ∈ connectedComponentIn (pt '' e.trace τ)ᶜ pole := hpe
  show pt q ∈ connectedComponentIn (pt '' e.trace τ)ᶜ pole
  rw [connectedComponentIn_eq h8]
  exact h7 ⟨q, h4, rfl⟩

/-- **Points close to a new tip have disk coordinates close to the tip.** -/
theorem New.J_tendsto (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) :
    Tendsto (J (e.trace τ)) (𝓝[ext (e.trace τ)] (e.η τ)) (𝓝 (cis (e.w τ))) := by
  have hh := N24_3Fin.hull_trace hg hτ
  set K := e.trace τ
  refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have := (N24_3Fin.mem_punc.1 (hh.J_mem hz)).1
    simp [this.le]
  · intro ζ hζ hcl
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa using hζ
    obtain ⟨l, hl, hle, hlim⟩ : ∃ l : Filter ℂ, l.NeBot ∧ l ≤ 𝓝[ext K] (e.η τ) ∧ Tendsto (J K) l (𝓝 ζ) := by
      obtain ⟨U, hU, h1⟩ := mapClusterPt_iff_ultrafilter.1 hcl
      exact ⟨U, U.neBot, hU, h1⟩
    have hid : Tendsto (fun z : ℂ => z) l (𝓝 (e.η τ)) := tendsto_id'.2 (hle.trans nhdsWithin_le_nhds)
    have hmem : ∀ᶠ z in l, z ∈ ext K := hle self_mem_nhdsWithin
    have hFJ : ∀ᶠ z in l, F K (J K z) = z := hmem.mono fun z hz => hh.F_J hz
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      -- the exterior chart tends to infinity at the origin
      have h1 : ∀ᶠ z in l, Real.exp (N24_3Fin.capOf K) ≤ ‖J K z‖ * (‖z‖ + 5 * Real.exp (N24_3Fin.capOf K)) := by
        filter_upwards [hmem, hFJ] with z hz h2
        obtain ⟨h3, h4⟩ := N24_3Fin.mem_punc.1 (hh.J_mem hz)
        have h5 := hh.F_est h3.le h4
        rw [h2] at h5
        have h6 : ‖(Real.exp (N24_3Fin.capOf K) : ℂ) / J K z‖ ≤ ‖z‖ + 5 * Real.exp (N24_3Fin.capOf K) := by
          have := norm_sub_norm_le ((Real.exp (N24_3Fin.capOf K) : ℂ) / J K z) z
          rw [norm_sub_rev] at h5
          linarith
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          div_le_iff₀ (norm_pos_iff.2 h4)] at h6
        linarith
      have h2 : Tendsto (fun z => ‖J K z‖ * (‖z‖ + 5 * Real.exp (N24_3Fin.capOf K))) l (𝓝 0) := by
        have := hlim.norm.mul (hid.norm.add_const (5 * Real.exp (N24_3Fin.capOf K)))
        simpa using this
      have h3 := ge_of_tendsto h2 h1
      exact absurd h3 (not_le.2 (Real.exp_pos _))
    have h1 : Tendsto (fun z => F K (J K z)) l (𝓝 (F K ζ)) := by
      refine ((hh.F_cont) ζ ⟨hζ, hζ0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
      filter_upwards [hmem] with z hz
      obtain ⟨h3, h4⟩ := N24_3Fin.mem_punc.1 (hh.J_mem hz)
      exact ⟨by simp [h3.le], h4⟩
    have h2 : F K ζ = e.η τ := tendsto_nhds_unique (h1.congr' hFJ) hid
    have hK : e.η τ ∈ K := mem_insert_of_mem _ ⟨τ, mem_Iic.2 le_rfl, rfl⟩
    have h3 : ‖ζ‖ = 1 := by
      refine le_antisymm hζ1 (not_lt.1 fun h => ?_)
      exact N24_3Fin.Hull.ext_disjoint (hh.F_mem (N24_3Fin.mem_punc.2 ⟨h, hζ0⟩)) (by rw [h2]; exact hK)
    refine hN.one ζ (by simpa [circle] using h3) ?_
    have h4 := hh.mapOf_eq h3.le hζ0
    rw [N24_3Fin.mapOf_trace hg hτ, h2] at h4
    exact h4

/-- **All points close to a new tip and off the past are values of the half-disc chart near the origin.** -/
theorem New.near_bank (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ w ∈ ball (e.η τ) ρ, w ∉ e.trace τ →
      ∃ u ∈ H ∩ ball 0 r, F (e.trace τ) (E (u - (e.U τ : ℂ))) = w := by
  have hh := N24_3Fin.hull_trace hg hτ
  obtain ⟨ρ₁, hρ₁, h1⟩ := hN.no_pocket hg hτ
  set ξ := cis (e.w τ) with hξ
  have h0 : ξ ≠ 0 := by unfold ξ cis; exact Complex.exp_ne_zero _
  have hξE : ξ = E (-(e.U τ : ℂ)) := by
    rw [hξ]; unfold PlaneRay.w; rw [N24_3Fin.cis_neg_frac]; unfold cis E; congr 1; push_cast; ring
  have h2 : Tendsto (fun w => ‖Complex.log (w / ξ)‖) (𝓝 ξ) (𝓝 0) := by
    have h3 : ContinuousAt (fun w => ‖Complex.log (w / ξ)‖) ξ := by
      refine ContinuousAt.norm (ContinuousAt.clog (by fun_prop) ?_)
      rw [div_self h0]; exact Complex.one_mem_slitPlane
    have := h3.tendsto
    simpa [div_self h0] using this
  have h3 := (h2.comp (hN.J_tendsto hg hτ)).eventually (gt_mem_nhds hr)
  obtain ⟨ρ₂, hρ₂, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun w hw hwK => ?_⟩
  have hwe : w ∈ ext (e.trace τ) := h1 ⟨ball_subset_ball (min_le_left _ _) hw, hwK⟩
  have h5 : ‖Complex.log (J (e.trace τ) w / ξ)‖ < r := h4 ⟨ball_subset_ball (min_le_right _ _) hw, hwe⟩
  obtain ⟨h6, h7⟩ := N24_3Fin.mem_punc.1 (hh.J_mem hwe)
  have h8 : J (e.trace τ) w / ξ ≠ 0 := div_ne_zero h7 h0
  have hn : ‖ξ‖ = 1 := by unfold ξ cis; rw [Complex.norm_exp_ofReal_mul_I]
  refine ⟨-Complex.I * Complex.log (J (e.trace τ) w / ξ), ⟨?_, ?_⟩, ?_⟩
  · show 0 < (-Complex.I * Complex.log (J (e.trace τ) w / ξ)).im
    have : (-Complex.I * Complex.log (J (e.trace τ) w / ξ)).im = -Real.log ‖J (e.trace τ) w / ξ‖ := by
      simp [Complex.log_re]
    rw [this, norm_div, hn, div_one]
    linarith [Real.log_neg (norm_pos_iff.2 h7) h6]
  · rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact h5
  · have h9 : E (-Complex.I * Complex.log (J (e.trace τ) w / ξ) - (e.U τ : ℂ)) = J (e.trace τ) w := by
      have : (-Complex.I * Complex.log (J (e.trace τ) w / ξ) - (e.U τ : ℂ)) * Complex.I =
          Complex.log (J (e.trace τ) w / ξ) + (-(e.U τ : ℂ)) * Complex.I := by
        linear_combination (-Complex.log (J (e.trace τ) w / ξ)) * Complex.I_mul_I
      unfold E at hξE ⊢
      rw [this, Complex.exp_add, Complex.exp_log h8, ← hξE, div_mul_cancel₀ _ h0]
    rw [h9, hh.F_J hwe]

end Near

end IGBlueprint.Lib.N27_3Fin
