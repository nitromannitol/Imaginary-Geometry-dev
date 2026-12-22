import IGBlueprint.Lib.N27_1FreshLift
import IGBlueprint.Lib.N27_1SimpleLink
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1SimpleAE

/-! Node 27.1 (igc-c2), interface e2: **freshness from a sliced simple lift and clearance of
an earlier compact prefix** (better/27.1 step 2).

better step 2: "a short incoming piece is simple and fresh by 23.1 in a seed-free
neighborhood and clearance of the earlier compact prefix". In Lean:
* the ray has the 23.1 simple lift on every stage (`hsl`);
* the stretch `[s₂, end]` lies in a rotated slit plane (`hS`), so the lift gives plane
  injectivity there (`LiftInj.injOn_Icc_of_slit`);
* the points after the cut `s ≥ s₂` avoid the prefix up to `s₂` (`hclear`).

Then the ray is fresh at `s` (`fresh_of_lift_clear`). The front at `s` splits into the prefix
up to `s₂`, which `hclear` excludes, and the stretch `(s₂, s]`, which injectivity excludes.
No chordal simplicity (hsimp₂) is used, so the step holds for every `k ∈ (0, 4)`.

`exists_fresh_of_lands` discharges `hS` and `hclear` for a ray that starts at `z ∈ H`, stays in
`H` and in the closed disc of radius 2, and lands at a real point `x` with `|x| ≤ 2`. Once
`|atPoint − x| < |x − z|` the late stretch is in the slit plane rotated by `x − z`. The prefix up
to a live cut is bounded away from the real line, so the stretch after a later cut clears it.
That is the wall-trial e2, from the landing alone (with stage regularity and the 23.1 lift). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace FreshClear

/-- The 23.1 simple lift makes the tip nonzero. -/
theorem eta_ne_zero_of_simpleLift {e : PlaneRay} {T : ℝ} (hsl : e.simpleLiftTo T) {t : ℝ}
    (ht : t ≤ T) : e.η t ≠ 0 := by
  obtain ⟨l, -, -, hle⟩ := hsl
  rw [← hle t ht]
  exact Complex.exp_ne_zero _

/-- **e2.** Freshness at `s` from the simple lift on a slit-plane stretch `[s₂, end]` and
clearance of the prefix up to `s₂`. -/
theorem fresh_of_lift_clear {U : Window} {z : ℂ} {γ : Ray} {s₂ s : ℝ} (hs₂ : s₂ ≤ s)
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hs : Ray.live (around U z) γ s)
    (hgeo : ∀ i, (γ i).geometricTo (Ray.endTime (around U z) γ i))
    (hsl : ∀ i, (γ i).simpleLiftTo (Ray.endTime (around U z) γ i))
    (hηc : ∀ i, ContinuousOn (γ i).η (Icc s₂ (Ray.endTime (around U z) γ i)))
    {c : ℂ} (hc : c ≠ 0)
    (hS : ∀ i, ∀ t ∈ Icc s₂ (Ray.endTime (around U z) γ i),
      (γ i).η t / c ∈ Complex.slitPlane)
    (hclear : ∀ i, ∀ t ∈ Ioc s (Ray.endTime (around U z) γ i), ∀ r ≤ s₂,
      (γ i).η t ≠ (γ i).η r) :
    Ray.fresh U z γ s := by
  have hinj2 : ∀ i, InjOn (γ i).η (Icc s₂ (Ray.endTime (around U z) γ i)) := fun i =>
    LiftInj.injOn_Icc_of_slit (hsl i) (hηc i) hc (hS i)
  refine Fresh.fresh_of_eta_stages hmono hstep hs
    (fun i => (hinj2 i).mono (Icc_subset_Icc_left hs₂)) (fun i t ht hmem => ?_)
  set m := sInf {n | s ≤ Ray.endTime (around U z) γ n} with hm
  have hn : s ≤ Ray.endTime (around U z) γ m :=
    Nat.sInf_mem (s := {n | s ≤ Ray.endTime (around U z) γ n}) hs
  have hg' := N30_1PastGeometry.geometricTo_absolute (hgeo m) hn
  have hF : (Ray.front U z γ s).finiteTrace =
      insert z ((fun r => ((γ m).absolute s).η r + z) '' Iic s) :=
    PrefixMap.finiteTrace_prefixTo_map hg' z
  rw [hF] at hmem
  rcases hmem with h0 | ⟨r, hr, hre⟩
  · exact eta_ne_zero_of_simpleLift (hsl i) ht.2 (by linear_combination h0)
  · have hr' : r ≤ s := hr
    have hre' : (γ m).η (min s r) + z = (γ i).η t + z := hre
    rw [min_eq_right hr'] at hre'
    have hmi : (γ m).η r = (γ i).η r := by
      have h1 := atPoint_agree hmono hstep (i := m) (hr'.trans hn)
      have h2 := atPoint_agree hmono hstep (i := i) (hr'.trans (ht.1.le.trans ht.2))
      exact add_right_cancel (h1.symm.trans h2)
    rw [hmi] at hre'
    have heq : (γ i).η r = (γ i).η t := add_right_cancel hre'
    rcases le_or_gt r s₂ with hr2 | hr2
    · exact hclear i t ht r hr2 heq.symm
    · have hrt := hinj2 i ⟨hr2.le, hr'.trans (ht.1.le.trans ht.2)⟩
        ⟨hs₂.trans ht.1.le, ht.2⟩ heq
      linarith [ht.1]

/-- On the disc of radius 2 the plane distance is at most four times the sphere distance. -/
theorem norm_sub_le_sdist {q w : ℂ} (hq : ‖q‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    ‖q - w‖ ≤ 4 * sdist (pt q) (pt w) := by
  have hs : sdist (pt q) (pt w) = 2 * Real.arcsin (‖q - w‖ /
      (Real.sqrt (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))) := rfl
  have hgq0 : 0 < Real.sqrt (1 + ‖q‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hgw0 : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hgq1 : Real.sqrt (1 + ‖q‖ ^ 2) ≤ 5 / 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [norm_nonneg q]⟩
  have hgw1 : Real.sqrt (1 + ‖w‖ ^ 2) ≤ 5 / 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [norm_nonneg w]⟩
  have hg0 : 0 < Real.sqrt (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) := mul_pos hgq0 hgw0
  have hgg : Real.sqrt (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) ≤ 25 / 4 := by
    have := mul_le_mul hgq1 hgw1 hgw0.le (by norm_num)
    linarith
  rw [hs]
  set g := Real.sqrt (1 + ‖q‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) with hgdef
  set r := ‖q - w‖ / g with hr
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) hg0.le
  have hqw : ‖q - w‖ = r * g := by rw [hr, div_mul_cancel₀ _ hg0.ne']
  rcases le_or_gt r 1 with h1 | h1
  · have harc : r ≤ Real.arcsin r := by
      have := Real.sin_le (Real.arcsin_nonneg.2 hr0)
      rwa [Real.sin_arcsin (by linarith) h1] at this
    have hrg : r * g ≤ r * (25 / 4) := mul_le_mul_of_nonneg_left hgg hr0
    rw [hqw]
    linarith
  · rw [Real.arcsin_of_one_le h1.le]
    have : ‖q - w‖ ≤ 4 := (norm_sub_le q w).trans (by linarith)
    linarith [Real.pi_gt_three]

/-- Landing at `realPt x`, read in the plane for a ray in the closed disc of radius 2. -/
theorem lands_norm {U : Window} {z : ℂ} {γ : Ray} {x : ℝ}
    (hB : ∀ t, Ray.live (around U z) γ t → ‖Ray.atPoint U z γ t‖ ≤ 2) (hx : |x| ≤ 2)
    (hl : Ray.lands U z γ (realPt x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ t, Ray.live (around U z) γ t → Ray.endTime (around U z) γ i < t →
      ‖Ray.atPoint U z γ t - x‖ < ε := by
  obtain ⟨i, hi⟩ := hl (ε / 4) (by positivity)
  refine ⟨i, fun t ht hit => ?_⟩
  have h1 : sdist (pt (Ray.atPoint U z γ t)) (pt (x : ℂ)) < ε / 4 := hi t ht hit
  have hxn : ‖(x : ℂ)‖ ≤ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
  have h2 := norm_sub_le_sdist (hB t ht) hxn
  linarith

/-- The prefix up to a live time is bounded away from the real line. -/
theorem exists_im_bound {U : Window} {z : ℂ} {γ : Ray}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hηc : ∀ i, ContinuousOn (γ i).η (Iic (Ray.endTime (around U z) γ i)))
    (hz : 0 < z.im) (hbot : Tendsto (γ 0).η atBot (𝓝 0))
    (hH : ∀ t, Ray.live (around U z) γ t → 0 < (Ray.atPoint U z γ t).im)
    {S : ℝ} (hS : Ray.live (around U z) γ S) :
    ∃ d > 0, ∀ r ≤ S, d ≤ (Ray.atPoint U z γ r).im := by
  obtain ⟨n, hn⟩ := hS
  have hfa : ∀ r ≤ S, (Ray.atPoint U z γ r).im = ((γ n).η r + z).im := fun r hr => by
    rw [atPoint_agree hmono hstep (hr.trans hn)]
  have hfc : ContinuousOn (fun r => ((γ n).η r + z).im) (Iic S) :=
    Complex.continuous_im.comp_continuousOn
      (((hηc n).mono (Iic_subset_Iic.2 hn)).add continuousOn_const)
  have hlim : Tendsto (fun r => ((γ n).η r + z).im) atBot (𝓝 z.im) := by
    have h0 : Tendsto (fun r => ((γ 0).η r + z).im) atBot (𝓝 z.im) := by
      have := (Complex.continuous_im.tendsto _).comp (hbot.add_const z)
      rw [zero_add] at this
      exact this
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (Ray.endTime (around U z) γ 0)] with r hr
    show ((γ 0).η r + z).im = ((γ n).η r + z).im
    rw [eta_agree_of_step hmono hstep (Nat.zero_le n) hr]
  have hev : ∀ᶠ r in atBot, z.im / 2 < ((γ n).η r + z).im := hlim (lt_mem_nhds (half_lt_self hz))
  obtain ⟨R, hR⟩ := Filter.eventually_atBot.1 hev
  obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (min_le_right R S))
    (hfc.mono Icc_subset_Iic_self)
  have hvpos : 0 < ((γ n).η v + z).im := by
    rw [← hfa v hv.2]; exact hH v ⟨n, hv.2.trans hn⟩
  refine ⟨min (z.im / 2) ((γ n).η v + z).im, lt_min (half_pos hz) hvpos, fun r hr => ?_⟩
  rw [hfa r hr]
  rcases le_or_gt r (min R S) with h | h
  · exact (min_le_left _ _).trans (hR r (h.trans (min_le_left _ _))).le
  · exact (min_le_right _ _).trans (isMinOn_iff.1 hmin r ⟨h.le, hr⟩)

/-- A point within `‖c‖` of `c ≠ 0` lies, after division by `c`, in the slit plane. -/
theorem div_mem_slitPlane {w c : ℂ} (hc : c ≠ 0) (h : ‖w - c‖ < ‖c‖) :
    w / c ∈ Complex.slitPlane := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h1 : ‖w / c - 1‖ < 1 := by
    rw [show w / c - 1 = (w - c) / c by rw [sub_div, div_self hc], norm_div, div_lt_one hc0]
    exact h
  simpa using Complex.mem_slitPlane_of_norm_lt_one h1

/-- **e2 for the wall trial.** A ray from `z ∈ H` that stays in `H` and in the closed disc of
radius 2, with the 23.1 simple lift and continuous stages, and that lands at a real point `x`
with `|x| ≤ 2`, is fresh at some time. -/
theorem exists_fresh_of_lands {U : Window} {z : ℂ} {γ : Ray} {x : ℝ}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hgeo : ∀ i, (γ i).geometricTo (Ray.endTime (around U z) γ i))
    (hsl : ∀ i, (γ i).simpleLiftTo (Ray.endTime (around U z) γ i))
    (hηc : ∀ i, ContinuousOn (γ i).η (Iic (Ray.endTime (around U z) γ i)))
    (hz : 0 < z.im) (hbot : Tendsto (γ 0).η atBot (𝓝 0))
    (hH : ∀ t, Ray.live (around U z) γ t → 0 < (Ray.atPoint U z γ t).im)
    (hB : ∀ t, Ray.live (around U z) γ t → ‖Ray.atPoint U z γ t‖ ≤ 2) (hx : |x| ≤ 2)
    (hl : Ray.lands U z γ (realPt x)) : ∃ s, Ray.fresh U z γ s := by
  have hc : (x : ℂ) - z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  obtain ⟨i₂, hi₂⟩ := lands_norm hB hx hl (norm_pos_iff.2 hc)
  by_cases hA : ∃ t₂, Ray.live (around U z) γ t₂ ∧ Ray.endTime (around U z) γ i₂ < t₂
  · obtain ⟨s₂, hs₂, hs₂i⟩ := hA
    obtain ⟨d, hd, hdS⟩ := exists_im_bound hmono hstep hηc hz hbot hH hs₂
    obtain ⟨i₃, hi₃⟩ := lands_norm hB hx hl hd
    have hs : Ray.live (around U z) γ (max s₂ (Ray.endTime (around U z) γ i₃)) := by
      rcases le_total s₂ (Ray.endTime (around U z) γ i₃) with h | h
      · rw [max_eq_right h]; exact ⟨i₃, le_rfl⟩
      · rw [max_eq_left h]; exact hs₂
    refine ⟨_, fresh_of_lift_clear (le_max_left _ _) hmono hstep hs hgeo hsl
      (fun i => (hηc i).mono Icc_subset_Iic_self) hc (fun i t ht => ?_)
      (fun i t ht r hr => ?_)⟩
    · have hlive : Ray.live (around U z) γ t := ⟨i, ht.2⟩
      have h1 := hi₂ t hlive (hs₂i.trans_le ht.1)
      rw [atPoint_agree hmono hstep ht.2] at h1
      apply div_mem_slitPlane hc
      have he : (γ i).η t - ((x : ℂ) - z) = (γ i).η t + z - x := by ring
      rw [he]; exact h1
    · intro heq
      have hlive : Ray.live (around U z) γ t := ⟨i, ht.2⟩
      have h1 := hi₃ t hlive ((le_max_right _ _).trans_lt ht.1)
      have hrs : r ≤ Ray.endTime (around U z) γ i :=
        hr.trans ((le_max_left _ _).trans (ht.1.le.trans ht.2))
      have h2 := hdS r hr
      have hta : Ray.atPoint U z γ t = Ray.atPoint U z γ r := by
        rw [atPoint_agree hmono hstep ht.2, atPoint_agree hmono hstep hrs, heq]
      have h3 : (Ray.atPoint U z γ t).im ≤ ‖Ray.atPoint U z γ t - x‖ := by
        have := Complex.im_le_norm (Ray.atPoint U z γ t - x)
        simpa using this
      rw [hta] at h1 h3
      linarith
  · push_neg at hA
    have hs : Ray.live (around U z) γ (Ray.endTime (around U z) γ i₂) := ⟨i₂, le_rfl⟩
    refine ⟨_, Fresh.fresh_of_eta_stages hmono hstep hs (fun i => ?_) (fun i t ht => ?_)⟩
    · refine Set.Subsingleton.injOn ?_ _
      intro a ha b hb
      rw [le_antisymm (hA a ⟨i, ha.2⟩) ha.1, le_antisymm (hA b ⟨i, hb.2⟩) hb.1]
    · exact absurd (hA t ⟨i, ht.2⟩) (not_le.2 ht.1)

/-- A stopped stage stays, up to and including its exit time, in any window that holds the exit
window compactly. -/
theorem eta_mem_of_stopped {e : PlaneRay} {V W : Window} (he : e.stoppedAt V)
    (hVW : insideCompactly V W) (hc : ContinuousOn e.η (Iic (e.exitTime V))) {t : ℝ}
    (ht : t ≤ e.exitTime V) : e.η t ∈ points W := by
  apply hVW.2
  rcases ht.lt_or_eq with h | h
  · exact subset_closure (he.2.1 t h)
  · rw [h]
    have hT : Tendsto e.η (𝓝[Iio (e.exitTime V)] (e.exitTime V))
        (𝓝 (e.η (e.exitTime V))) :=
      ((hc _ self_mem_Iic).mono Iio_subset_Iic_self).tendsto
    exact mem_closure_of_tendsto hT (eventually_nhdsWithin_of_forall fun s hs => he.2.1 s hs)

/-- Along a consistent family, every live point is in the window. -/
theorem atPoint_mem {U : Window} {z : ℂ} {γ : Ray}
    (hex : Exhausts (around U z) (exhauster (around U z)))
    (hc : Ray.consistent (exhauster (around U z)) γ)
    (hgeo : ∀ i, (γ i).geometricTo (Ray.endTime (around U z) γ i)) {t : ℝ}
    (ht : Ray.live (around U z) γ t) : Ray.atPoint U z γ t - z ∈ points (around U z) := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨hmono, hstep⟩ := mono_step_of_consistent hex hc
  have h := eta_mem_of_stopped (hc i).1 (hex.1 i).1.2.2 (hgeo i).2.2.1 hi
  rw [atPoint_agree hmono hstep hi]
  simpa using h

/-- The range bound of the wall set bounds every live point. -/
theorem norm_lt_of_rangeAt {U : Window} {z : ℂ} {γ : Ray} {R : ℝ}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hgeo : ∀ i, (γ i).geometricTo (Ray.endTime (around U z) γ i))
    (hR : Ray.rangeAt U z γ ⊆ Metric.ball 0 R) {t : ℝ} (ht : Ray.live (around U z) γ t) :
    ‖Ray.atPoint U z γ t‖ < R := by
  obtain ⟨i, hi⟩ := ht
  have hF : (Ray.geometry U z γ i).finiteTrace =
      insert z ((fun t => (γ i).η t + z) '' Iic (Ray.endTime (around U z) γ i)) :=
    PrefixMap.finiteTrace_prefixTo_map (hgeo i) z
  have hmem : Ray.atPoint U z γ t ∈ (Ray.geometry U z γ i).finiteTrace := by
    rw [hF, atPoint_agree hmono hstep hi]
    exact mem_insert_of_mem _ ⟨t, hi, rfl⟩
  have h := hR (mem_iUnion.2 ⟨i, hmem⟩)
  simpa [Metric.mem_ball, dist_zero_right] using h

/-- **e2 for the wall trial, from the laws' consistency.** For the ray from `I` in `hWin`:
consistency, stage regularity and the 23.1 simple lift, the range bound and landing at a real
point `x` with `|x| < 2` give a fresh time. -/
theorem exists_fresh_wall {γ : Ray} {x : ℝ}
    (hex : Exhausts (around hWin Complex.I) (exhauster (around hWin Complex.I)))
    (hc : Ray.consistent (exhauster (around hWin Complex.I)) γ)
    (hgeo : ∀ i, (γ i).geometricTo (Ray.endTime (around hWin Complex.I) γ i))
    (hsl : ∀ i, (γ i).simpleLiftTo (Ray.endTime (around hWin Complex.I) γ i))
    (hR : Ray.rangeAt hWin Complex.I γ ⊆ Metric.ball 0 2) (hx : |x| < 2)
    (hl : Ray.lands hWin Complex.I γ (realPt x)) : ∃ s, Ray.fresh hWin Complex.I γ s := by
  obtain ⟨hmono, hstep⟩ := mono_step_of_consistent hex hc
  have hH : ∀ t, Ray.live (around hWin Complex.I) γ t →
      0 < (Ray.atPoint hWin Complex.I γ t).im := fun t ht => by
    have h := mem_aroundI.1 (atPoint_mem hex hc hgeo ht)
    simp at h
    linarith
  exact exists_fresh_of_lands hmono hstep hgeo hsl (fun i => (hgeo i).2.2.1) (by simp)
    (hgeo 0).1 hH (fun t ht => (norm_lt_of_rangeAt hmono hstep hgeo hR ht).le) hx.le hl

/-- **e2 under the wall law (23.1 route).** Almost surely, a ray in the range bound of the wall
set that lands at a real point `x` with `|x| < 2` is fresh at some time. -/
theorem ae_fresh_wall (h22 : H22) (h23 : H23) {k : ℝ} (hk : flowing k) (m : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m),
      Ray.rangeAt hWin Complex.I y.1 ⊆ Metric.ball 0 2 → ∀ x : ℝ, |x| < 2 →
      Ray.lands hWin Complex.I y.1 (realPt x) → ∃ s, Ray.fresh hWin Complex.I y.1 s := by
  have hp := flow_good' hk
  have hU := properData_aroundI m
  have hex := exhausts_exhauster h22 hp hU
  obtain ⟨-, hcons, hlaw⟩ := maximal_spec h22 hp hU
  have hgeo := SimpleLink.ae_geometricTo_of_exitLaws hlaw fun i =>
    exitJoint_spec h22 hp hU (hex.1 i).1
  have hsl := FreshLift.ae_simpleLift_stages h22 h23 hp
    (show (Seed.flow k 0 0).q < 4 from hk.2) hU
  filter_upwards [hcons, hgeo, hsl] with y hc hg hs hR x hx hl
  exact exists_fresh_wall hex hc hg hs hR hx hl

end FreshClear

end IGBlueprint.Lib.N27_1
