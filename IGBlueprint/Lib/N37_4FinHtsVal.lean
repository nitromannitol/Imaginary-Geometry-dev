import IGBlueprint.Lib.N37_4FinHtsDrp

/-!
# Node 37.4, heights at a tip: the values of the mean at the banks of the second ray

`Rel`: the residuals of a field in the face against the grounded means of the stages. `path_val`: if one field has these residuals and is
near the mean `M`, then `M` has at the banks of each stage the values of the exterior mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N37_2Fin (Nice)
open IGBlueprint.Lib.N24_3Fin (F mem_punc hull_trace Hull ext)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N29_8Fin (bch bch_chart psi_F)
open IGBlueprint.Lib.N27_6Fin (cc rat_ball shift_lim exists_mean_chart Loc)
open QuantumZipper (H)

variable {p : Seed} {U C A : Window} {m g : ℂ → ℝ} {c T : ℝ} {γ : Ray} {M h : Fld C}

/-- The residuals of the field `h` in `C` at the banks of the ray `γ` at the rational times up to `T`. -/
def Rel (p : Seed) (U C : Window) (m : ℂ → ℝ) (c T : ℝ) (γ : Ray) (h : Fld C) : Prop :=
  ∀ (s : ℚ) (n : ℕ), (s : ℝ) ≤ T → (s : ℝ) < Ray.endTime U γ n → ∃ N : Fld U, (γ n).grounded p m s N ∧
    ∀ a r : ℚ, (r : ℝ) ≤ 1 → bankChart (points U \ (γ n).trace s) r (cc ((γ n).trace s) a) →
      MapsTo (cc ((γ n).trace s) a) (halfDisk (r : ℝ)) (points C) →
        Nice r (pullAdd (hCap r) (cc ((γ n).trace s) a) (fun _ => 0) (moveField C 0 c h - restrictField C N))

/-- **The values at the banks of the past.** -/
theorem path_val (hU : properData U m) (hγ : N28_2Fin.Fine U γ) (hAC : A ≤ C) (hCU : C ≤ U) (hgA : Harmonic (points A) g)
    (hM : Represents M (points A) g) (R : Rel p U C m c T γ h)
    (RM : ∀ (s : ℚ) (n : ℕ) (a r : ℚ), bankChart (points A) r (cc ((γ n).trace s) a) →
      Nice r (pullAdd (hCap r) (cc ((γ n).trace s) a) (fun _ => 0) (h - M))) {q : ℚ} (hqT : (q : ℝ) ≤ T)
    {e : PlaneRay} (he : N29_7Fin.Fine e) (hq : (q : ℝ) ∈ Alive U γ) (hc : Ray.atClock U γ q = e.absolute q)
    (hAK : Disjoint (points A) (e.trace q)) {θ ρ : ℝ}
    (hρ : 0 < ρ) (hmp : MapsTo (fun y => Complex.exp (N29_7Fin.Psi e q y)) (H ∩ ball (θ : ℂ) ρ) (points A)) :
    Tendsto (fun y => (g (Complex.exp (N29_7Fin.Psi e q y)) + c) - e.extMean p q (Complex.exp (N29_7Fin.Psi e q y)))
      (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  have hw := hγ.walks
  have hVU : points A ⊆ points U := hAC.trans hCU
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
  obtain ⟨N, hN, hNn⟩ := R q n hqT hn
  rw [htr] at hNn
  have hNe : e.grounded p m q N := hsp.grounded hgn.1 hgn.2.2.1 le_rfl p hN
  have hKU : e.trace q ⊆ points U := by
    rw [← htr]
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact hU.2.2.1
    · exact hw.inside n u ((mem_Iic.1 hu).trans hn.le)
  have hVK : points A ⊆ points U \ e.trace q := fun w hw' => ⟨hVU hw', fun h => disjoint_left.1 hAK hw' h⟩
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
  have hmV : MapsTo (cc (e.trace q) a) (halfDisk (r : ℝ)) (points A) := fun w hw' => by
    rw [← hcc a w hw'.1]; exact hmp (hin w hw')
  obtain ⟨-, b1, b2, -, b4⟩ := hbk (a := a) hr hr1
  have hcV : bankChart (points A) r (cc (e.trace q) a) := ⟨hr, b1, b2, hmV, fun t ht L hL hLc =>
    b4 t ht L (hL.trans fun w hw' => (hVK hw').2) hLc⟩
  have hcU : bankChart (points U \ e.trace q) r (cc (e.trace q) a) := ⟨hr, b1, b2, hmV.mono_right hVK, fun t ht L hL hLc =>
    b4 t ht L (hL.trans fun w hw' => hw'.2) hLc⟩
  have hM' := RM q n a r (by rw [htr]; exact hcV)
  rw [htr] at hM'
  have hNC : Represents (restrictField C N) (points A) g' := fun φ hφ => by
    have e1 := InteractingSLE.GFF.coe_testIncl hCU φ
    rw [part_apply hCU, h2 _ (by rw [e1]; exact hφ.trans hVK), e1]
  have k2 : Tendsto (fun y => (g (Complex.exp (N29_7Fin.Psi e q y)) + c) - g' (Complex.exp (N29_7Fin.Psi e q y)))
      (𝓝[H] (θ : ℂ)) (𝓝 0) :=
    shift_lim hy (nice_two hAC hcV hgA (fun z hz => h1 z (hVK hz)) hM hNC hM'
      (hNn a r hr1 hcU fun w hw' => hAC (hmV hw')) hy) fun w hw' => by
        show (g (cc _ _ _) + c) - g' (cc _ _ _) = _
        rw [← hcc a w hw'.1]; rfl
  have k3 := k2.add k1
  rw [add_zero] at k3
  exact k3.congr fun y => by ring

/-- The residuals depend on the record up to `T`. -/
theorem Rel.trans {γ' : Ray} (hq : N28_2Fin.Fine U γ) (hq' : N28_2Fin.Fine U γ') (hs : (RayCut.cut T).sample γ = (RayCut.cut T).sample γ')
    (R : Rel p U C m c T γ h) : Rel p U C m c T γ' h := by
  intro s n hsT hn
  have h1 := sample_mono hs hsT
  have hn' := exit_lt hq' hq h1.symm hn
  have h2 : (γ n).absolute s = (γ' n).absolute s := congrFun h1 n
  have hsp : N22_1Fin.SamePast (γ n) (γ' n) s := by
    have h1 := N22_1Fin.SamePast.absolute (γ n) s
    rw [h2] at h1
    exact ⟨h1.U.trans (N22_1Fin.SamePast.absolute (γ' n) s).symm.U, h1.X.trans (N22_1Fin.SamePast.absolute (γ' n) s).symm.X,
      h1.η.trans (N22_1Fin.SamePast.absolute (γ' n) s).symm.η⟩
  have htr : (γ n).trace s = (γ' n).trace s := by rw [← N27_1Fin.trace_absolute (γ n), h2, N27_1Fin.trace_absolute]
  obtain ⟨N, hN, h3⟩ := R s n hsT hn'
  have hg := N30_1PastGeometry.geometricTo_mono (hq.walks.geo n) hn'.le
  rw [htr] at h3
  exact ⟨N, hsp.grounded hg.1 hg.2.2.1 le_rfl p hN, h3⟩

end IGBlueprint.Lib.N37_4Fin
