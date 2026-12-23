import IGBlueprint.Lib.N27_6FinFbC

/-!
# Node 27.6: the values of the mean given the whole ray at the wall and at the earlier parts of the ray

`FibL.wall`: at the wall the mean has the values of the original mean. `FibL.path`: at the banks of the past at a rational time it
has the values of the exterior mean of the past. Both hold as soon as one field `h` in the fibre has vanishing residuals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib LQGMetric IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N37_2Fin (Nice)
open IGBlueprint.Lib.N24_3Fin (F mem_punc hull_trace Hull ext)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N29_8Fin (bch bch_chart psi_F)

variable {p : Seed} {U V : Window} {m g : ℂ → ℝ} {γ : Ray} {μ : Measure (Fld U)} {M h : Fld U} {W : WallCollar}

/-- A rational disc around a real point. -/
theorem rat_ball (θ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ a r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧ θ - a ∈ Ioo (-(r : ℝ)) r ∧
    ∀ w ∈ halfDisk (r : ℝ), ((a : ℝ) : ℂ) + w ∈ H ∩ ball (θ : ℂ) ρ := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show (0 : ℝ) < min (ρ / 2) 1 from lt_min (half_pos hρ) one_pos)
  obtain ⟨a, h3, h4⟩ := exists_rat_btwn (show θ - r < θ by linarith)
  have h5 := h2.trans_le (min_le_left _ _)
  refine ⟨a, r, h1, (h2.trans_le (min_le_right _ _)).le, ⟨by linarith, by linarith⟩, fun w hw => ⟨?_, ?_⟩⟩
  · have : 0 < w.im := hw.1
    show 0 < (((a : ℝ) : ℂ) + w).im
    simpa using this
  · rw [mem_ball, dist_eq_norm, show ((a : ℝ) : ℂ) + w - θ = w - ((θ - a : ℝ) : ℂ) by push_cast; ring]
    have h6 := mem_ball_zero_iff.1 hw.2
    have h7 : ‖((θ - a : ℝ) : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, by linarith⟩
    linarith [norm_sub_le w ((θ - a : ℝ) : ℂ)]

/-- Change of the centre. -/
theorem shift_lim {θ a r : ℝ} (hy : θ - a ∈ Ioo (-r) r) {G G' : ℂ → ℝ}
    (h : Tendsto G (𝓝[halfDisk r] ((θ - a : ℝ) : ℂ)) (𝓝 0)) (he : ∀ w ∈ halfDisk r, G w = G' (a + w)) :
    Tendsto G' (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ => z - a) (𝓝[H] (θ : ℂ)) (𝓝[halfDisk r] ((θ - a : ℝ) : ℂ)) := by
    rw [halfDisk_ball hy]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => z - a) (𝓝 (θ : ℂ)) (𝓝 ((θ : ℂ) - a)) := (continuous_id.sub continuous_const).tendsto _
      rw [show ((θ - a : ℝ) : ℂ) = (θ : ℂ) - a by push_cast; rfl]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have : 0 < z.im := hz
      show 0 < (z - a).im
      simpa using this
  refine (h.comp h1).congr' ?_
  filter_upwards [h1.eventually self_mem_nhdsWithin] with z hz
  show G (z - a) = _
  rw [he _ hz]; congr 1; ring

/-- The residuals of the field `h` at the wall and at the banks of the past. -/
structure Res (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar) (γ : Ray) (V : Window) (M h : Fld U) : Prop where
  wallM : ∀ a r : ℚ, bankChart (points V) r (fun w => W.f (((a : ℝ) : ℂ) + w)) →
    Nice r (pullAdd (hCap r) (fun w => W.f (((a : ℝ) : ℂ) + w)) (fun _ => 0) (h - M))
  wallm : ∀ a r : ℚ, bankChart (points U) r (fun w => W.f (((a : ℝ) : ℂ) + w)) →
    Nice r (pullAdd (hCap r) (fun w => W.f (((a : ℝ) : ℂ) + w)) (fun _ => 0) (h - regular U m))
  pathM : ∀ (s : ℚ) (n : ℕ) (a r : ℚ), bankChart (points V) r (cc ((γ n).trace s) a) →
    Nice r (pullAdd (hCap r) (cc ((γ n).trace s) a) (fun _ => 0) (h - M))
  paths : ∀ (s : ℚ) (n : ℕ), (s : ℝ) < Ray.endTime U γ n → ∃ N : Fld U, (γ n).grounded p m s N ∧
      ∀ a r : ℚ, (r : ℝ) ≤ 1 → bankChart (points U \ (γ n).trace s) r (cc ((γ n).trace s) a) →
        Nice r (pullAdd (hCap r) (cc ((γ n).trace s) a) (fun _ => 0) (h - N))

/-- **The values at the wall.** -/
theorem FibL.wall (B : FibL U γ μ V g M) (hU : properData U m) (hW : W.good p U m) (R : Res p U m W γ V M h) {y ρ : ℝ}
    (hρ : 0 < ρ) (hb : H ∩ ball (y : ℂ) ρ ⊆ halfDisk W.r) (hmp : MapsTo W.f (H ∩ ball (y : ℂ) ρ) (points V)) :
    Tendsto (fun z => g (W.f z) - m (W.f z)) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  obtain ⟨a, r, hr, -, hy, hin⟩ := rat_ball y hρ
  have ho : IsOpen (halfDisk (r : ℝ)) := (halfDisk_simply hr).1
  have hs : MapsTo (fun w : ℂ => ((a : ℝ) : ℂ) + w) (halfDisk (r : ℝ)) (halfDisk W.r) := fun w hw => hb (hin w hw)
  -- the real points of the disc are inside the diameter
  have hre : ∀ t ∈ Ioo (-(r : ℝ)) r, (a : ℝ) + t ∈ Ioo (-W.r) W.r := by
    intro t ht
    have h1 : ∀ᶠ e : ℝ in 𝓝[>] 0, |t| + 2 * e < r := by
      have : Tendsto (fun e : ℝ => |t| + 2 * e) (𝓝[>] 0) (𝓝 (|t| + 2 * 0)) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
      exact this.eventually_lt_const (by rw [mul_zero, add_zero]; exact abs_lt.2 ht)
    obtain ⟨e, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    have h3 : 0 < e := h3
    have key : ∀ s : ℝ, |s| ≤ e → |(a : ℝ) + (t + s)| < W.r := fun s hs' => by
      have h4 : ((t + s : ℝ) : ℂ) + (e : ℂ) * Complex.I ∈ halfDisk (r : ℝ) := by
        refine ⟨by show 0 < (((t + s : ℝ) : ℂ) + (e : ℂ) * Complex.I).im; simpa using h3, mem_ball_zero_iff.2 ?_⟩
        have h5 := norm_add_le ((t + s : ℝ) : ℂ) ((e : ℂ) * Complex.I)
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos h3] at h5
        linarith [abs_add_le t s]
      have h6 := mem_ball_zero_iff.1 (hs h4).2
      have h7 := (Complex.abs_re_le_norm (((a : ℝ) : ℂ) + (((t + s : ℝ) : ℂ) + (e : ℂ) * Complex.I))).trans_lt h6
      simpa using h7
    have a1 := abs_lt.1 (key 0 (by simpa using h3.le))
    exact ⟨by linarith [a1.1], by linarith [a1.2]⟩
  have hch : ∀ {A : Set ℂ}, A ⊆ points U → MapsTo W.f (H ∩ ball (y : ℂ) ρ) A →
      bankChart A r (fun w => W.f (((a : ℝ) : ℂ) + w)) := fun {A} hA hm' => by
    refine ⟨hr, hW.1.2.1.comp (by fun_prop) hs, fun u hu v hv he => ?_, fun w hw => hm' (hin w hw), fun t ht L hL hLc => ?_⟩
    · exact add_left_cancel (hW.1.2.2.1 (hs hu) (hs hv) he)
    · have h1 : Tendsto (fun w : ℂ => ((a : ℝ) : ℂ) + w) (𝓝[halfDisk (r : ℝ)] (t : ℂ)) (𝓝[halfDisk W.r] (((a : ℝ) + t : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => hs hw⟩
        rw [show (((a : ℝ) + t : ℝ) : ℂ) = ((a : ℝ) : ℂ) + (t : ℂ) by push_cast; rfl]
        exact ((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
      exact h1.eventually (hW.1.2.2.2.2 _ (hre t ht) L (hL.trans hA) hLc)
  have hVU : points V ⊆ points U := B.sub
  have h1 := R.wallM a r (hch hVU hmp)
  have h2 := R.wallm a r (hch subset_rfl fun w hw => hVU (hmp hw))
  exact shift_lim hy (nice_diff B.sub (hch hVU hmp) B.har (fun z hz => hU.2.2.2.2 z (hVU hz)) B.rep
    (fun φ hφ => reg_rep hU φ (hφ.trans hVU)) h1 h2 hy) fun w _ => rfl

/-- **The values at the banks of the past.** -/
theorem FibL.path (B : FibL U γ μ V g M) (hU : properData U m) (hγ : N28_2Fin.Fine U γ) (R : Res p U m W γ V M h) {q : ℚ}
    {e : PlaneRay} (he : N29_7Fin.Fine e) (hq : (q : ℝ) ∈ Alive U γ) (hc : Ray.atClock U γ q = e.absolute q) {θ ρ : ℝ}
    (hρ : 0 < ρ) (hmp : MapsTo (fun y => Complex.exp (N29_7Fin.Psi e q y)) (H ∩ ball (θ : ℂ) ρ) (points V)) :
    Tendsto (fun y => g (Complex.exp (N29_7Fin.Psi e q y)) - e.extMean p q (Complex.exp (N29_7Fin.Psi e q y)))
      (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  have hw := hγ.walks
  have hVU : points V ⊆ points U := B.sub
  -- a level whose end is later than the time
  obtain ⟨n, hn⟩ : ∃ n, (q : ℝ) < Ray.endTime U γ n := hw.level hq
  have habs : (γ n).absolute q = e.absolute q := by
    rw [← hc]
    exact (N27_1Fin.past_absolute hw (Nat.sInf_le (show (q : ℝ) ≤ Ray.endTime U γ n from hn.le)) (Nat.sInf_mem hq)).symm
  have hsp : N22_1Fin.SamePast (γ n) e q := by
    have h1 := N22_1Fin.SamePast.absolute (γ n) q
    rw [habs] at h1
    exact ⟨h1.U.trans (N22_1Fin.SamePast.absolute e q).symm.U, h1.X.trans (N22_1Fin.SamePast.absolute e q).symm.X,
      h1.η.trans (N22_1Fin.SamePast.absolute e q).symm.η⟩
  have htr : (γ n).trace q = e.trace q := by rw [← N27_1Fin.trace_absolute (γ n), habs, N27_1Fin.trace_absolute]
  have hg := he.gen
  have hH := hull_trace (hg q) (le_refl (q : ℝ))
  have hgn : (γ n).geometricTo q := hsp.symm.geometricTo (hg q)
  obtain ⟨N, hN, hNn⟩ := R.paths q n hn
  rw [htr] at hNn
  have hNe : e.grounded p m q N := hsp.grounded hgn.1 hgn.2.2.1 le_rfl p hN
  have hKU : e.trace q ⊆ points U := by
    rw [← htr]
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact hU.2.2.1
    · exact hw.inside n u ((mem_Iic.1 hu).trans hn.le)
  have hKR : e.trace q ⊆ Ray.rangeAt U 0 γ := by
    have c1 : (Ray.geometry U 0 γ n).finiteTrace = (· + (0 : ℂ)) '' (γ n).trace (Ray.endTime U γ n) := by
      have := N25_1Fin.finiteTrace_prefix (hw.frozen n) (hw.continuous_η n) (hw.geo n).1 0
      unfold Ray.geometry
      rw [N25_6Fin.around_zero]
      exact this
    intro w hw'
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [c1]
    refine ⟨w, ?_, add_zero w⟩
    rw [← htr] at hw'
    rcases hw' with h | ⟨u, hu, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, (mem_Iic.1 hu).trans hn.le, h⟩
  have hVK : points V ⊆ points U \ e.trace q := fun w hw' => by
    rw [B.pts] at hw'
    exact ⟨hw'.1, fun h => hw'.2 (hKR h)⟩
  obtain ⟨g', h1, h2, h3⟩ := exists_mean_chart (hg q) le_rfl hU.1.2 hKU hU.2.2.2.2 hNe
  have hcc : ∀ (a : ℝ) (w : ℂ), w ∈ H → bch e q a w = cc (e.trace q) a w := fun a w hw' =>
    psi_F hg q (N29_8Fin.add_mem_H hw')
  have hbk : ∀ {a r : ℝ}, 0 < r → r ≤ 1 → bankChart (e.outside q) r (cc (e.trace q) a) := fun {a r} hr hr1 => by
    obtain ⟨-, b1, b2, b3, b4⟩ := bch_chart hg q a hr hr1
    have he' : EqOn (cc (e.trace q) a) (bch e q a) (halfDisk r) := fun w hw' => (hcc a w hw'.1).symm
    refine ⟨hr, b1.congr he', b2.congr he'.symm, b3.congr he'.symm, fun t ht L hL hLc => ?_⟩
    filter_upwards [b4 t ht L hL hLc, self_mem_nhdsWithin] with w c1 c2
    rwa [he' c2]
  -- the mean of the past has the values of the exterior mean
  have k1 : Tendsto (fun y => g' (Complex.exp (N29_7Fin.Psi e q y)) - e.extMean p q (Complex.exp (N29_7Fin.Psi e q y)))
      (𝓝[H] (θ : ℂ)) (𝓝 0) := by
    set r := min ρ 1 with hr
    have hr0 : 0 < r := lt_min hρ one_pos
    set K := e.trace q with hK
    have hfe : ∀ y ∈ H, Complex.exp (N29_7Fin.Psi e q y) = F K (Complex.exp (Complex.I * y)) := fun y hy => psi_F hg q hy
    obtain ⟨-, b1, b2, b3, b4⟩ := hbk (a := θ) hr0 (min_le_right _ _)
    have hsh : MapsTo (fun y : ℂ => y - θ) (H ∩ ball (θ : ℂ) r) (halfDisk r) := fun y hy =>
      ⟨by show 0 < (y - θ).im; have : 0 < y.im := hy.1; simpa using this, by
        rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hy.2⟩
    have hce : ∀ y ∈ H ∩ ball (θ : ℂ) r, Complex.exp (N29_7Fin.Psi e q y) = cc K θ (y - θ) := fun y hy => by
      rw [hfe y hy.1]; unfold cc; congr 3; ring
    have C : Loc (points U \ K) (fun y => Complex.exp (N29_7Fin.Psi e q y)) θ r := by
      refine ⟨hr0, (b1.comp (by fun_prop) hsh).congr hce, fun u hu v hv huv => ?_, fun y hy =>
        hVK (hmp ⟨hy.1, ball_subset_ball (min_le_left _ _) hy.2⟩), fun t ht L hL hLc => ?_⟩
      · change Complex.exp _ = Complex.exp _ at huv
        rw [hce u hu, hce v hv] at huv
        exact sub_left_injective (b2 (hsh hu) (hsh hv) huv)
      · have htb : (t : ℂ) ∈ ball (θ : ℂ) r := by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h5 : ∀ᶠ y in 𝓝[H] (t : ℂ), y ∈ H ∩ ball (θ : ℂ) r :=
          inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb))
        have h4 : Tendsto (fun y : ℂ => y - θ) (𝓝[H] (t : ℂ)) (𝓝[halfDisk r] ((t - θ : ℝ) : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, h5.mono fun y hy => hsh hy⟩
          rw [show ((t - θ : ℝ) : ℂ) = (t : ℂ) - θ by push_cast; rfl]
          exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
        filter_upwards [h4.eventually (b4 (t - θ) ⟨by linarith [ht.1], by linarith [ht.2]⟩ L (hL.trans fun w hw' => hw'.2) hLc), h5]
          with y c1 c2
        rwa [hce y c2]
    refine (h3 C).1 ⟨F K (Complex.exp (Complex.I * θ)), hH.F_circle (by rw [Complex.norm_exp]; simp), ?_⟩ fun u hu => ?_
    · have h4 : Tendsto (fun y : ℂ => Complex.exp (Complex.I * y)) (𝓝[H] (θ : ℂ))
          (𝓝[closedBall 0 1 \ {0}] (Complex.exp (Complex.I * θ))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => Complex.exp (Complex.I * y)).tendsto _).mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        have : 0 < y.im := hy
        refine ⟨mem_closedBall_zero_iff.2 ?_, Complex.exp_ne_zero _⟩
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simpa using this.le
      have h5 := (hH.F_cont (Complex.exp (Complex.I * θ)) ⟨by
        rw [mem_closedBall_zero_iff, Complex.norm_exp]; simp, Complex.exp_ne_zero _⟩).tendsto.comp h4
      exact h5.congr' (eventually_mem_nhdsWithin.mono fun y hy => (hfe y hy).symm)
    · show Complex.exp _ ∈ _
      rw [hfe u hu.1]
      refine hH.F_mem (mem_punc.2 ⟨?_, Complex.exp_ne_zero _⟩)
      have : 0 < u.im := hu.1
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simpa using this
  -- the difference of the two means
  obtain ⟨a, r, hr, hr1, hy, hin⟩ := rat_ball θ hρ
  have hmV : MapsTo (cc (e.trace q) a) (halfDisk (r : ℝ)) (points V) := fun w hw' => by
    rw [← hcc a w hw'.1]; exact hmp (hin w hw')
  obtain ⟨-, b1, b2, -, b4⟩ := hbk (a := a) hr hr1
  have hcV : bankChart (points V) r (cc (e.trace q) a) := ⟨hr, b1, b2, hmV, fun t ht L hL hLc =>
    b4 t ht L (hL.trans fun w hw' => (hVK hw').2) hLc⟩
  have hcU : bankChart (points U \ e.trace q) r (cc (e.trace q) a) := ⟨hr, b1, b2, hmV.mono_right hVK, fun t ht L hL hLc =>
    b4 t ht L (hL.trans fun w hw' => hw'.2) hLc⟩
  have hM := R.pathM q n a r (by rw [htr]; exact hcV)
  rw [htr] at hM
  have k2 : Tendsto (fun y => g (Complex.exp (N29_7Fin.Psi e q y)) - g' (Complex.exp (N29_7Fin.Psi e q y)))
      (𝓝[H] (θ : ℂ)) (𝓝 0) :=
    shift_lim hy (nice_diff B.sub hcV B.har (fun z hz => h1 z (hVK hz)) B.rep (fun φ hφ => h2 φ (hφ.trans hVK)) hM
      (hNn a r hr1 hcU) hy) fun w hw' => by
        show g (cc _ _ _) - g' (cc _ _ _) = _
        rw [← hcc a w hw'.1]; rfl
  have k3 := k2.add k1
  rw [add_zero] at k3
  exact k3.congr fun y => by ring

end IGBlueprint.Lib.N27_6Fin
