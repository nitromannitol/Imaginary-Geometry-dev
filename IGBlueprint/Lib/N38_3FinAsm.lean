import IGBlueprint.Lib.N38_3FinWin
import IGBlueprint.Lib.N20_1RadialConvergence
import IGBlueprint.Lib.N20_0EntranceLaw

/-!
# Node 38.3: the assembly

`n38_3_of_steps`: the frozen statement from `RadStep`, `ChordStep` and `NoHitStep`. Every first visit of the circle is seen in
a window with a rational pole and a rational time, except for at most one point, the one visited when the last point of the
circle is swallowed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-! ### Two visits of the completed path -/

theorem visits_two {r : Radial} (hc : Continuous r.tip) (hl : Tendsto r.tip atTop (𝓝 0)) {z : ℂ} {s m t : ℝ≥0}
    (hsm : s < m) (hmt : m < t) (hs : r.tip s = z) (ht : r.tip t = z) (hm : r.tip m ≠ z) : 2 ≤ r.path.visits (pt z) := by
  let F : ℝ → Sph := fun u => if u < 1 then pt (r.tip (u / (1 - u)).toNNReal) else pt 0
  have hF : Continuous fun u : unitInterval => F u := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases u.2.2.lt_or_eq with h | h
    · have h1 : ContinuousAt (fun v : unitInterval => pt (r.tip ((v : ℝ) / (1 - v)).toNNReal)) u := by
        refine OnePoint.continuous_coe.continuousAt.comp (hc.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp ?_))
        exact continuous_subtype_val.continuousAt.div (continuousAt_const.sub continuous_subtype_val.continuousAt)
          (sub_pos.2 h).ne'
      refine h1.congr ?_
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds (show (u : ℝ) < 1 from h)] with v hv
      exact (ite_eq_left hv).symm
    · have e : F u = pt 0 := ite_eq_right (by rw [h]; exact lt_irrefl _)
      show Tendsto _ _ (𝓝 (F u))
      rw [e]
      refine tendsto_def.2 fun N hN => ?_
      have h1 : Tendsto (fun t => pt (r.tip t)) atTop (𝓝 (pt 0)) := (OnePoint.continuous_coe.tendsto 0).comp hl
      obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.eventually hN)
      have hT1 : (T : ℝ) / (1 + T) < u := by rw [h, div_lt_one (by positivity)]; linarith
      filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hT1] with v hv
      show F v ∈ N
      by_cases hv1 : (v : ℝ) < 1
      · rw [show F v = pt (r.tip ((v : ℝ) / (1 - v)).toNNReal) from ite_eq_left hv1]
        refine hT _ (NNReal.le_toNNReal_of_coe_le ?_)
        have hv' : (T : ℝ) / (1 + T) < v := hv
        rw [div_lt_iff₀ (by positivity)] at hv'
        rw [le_div_iff₀ (sub_pos.2 hv1)]
        linarith
      · rw [show F v = pt 0 from ite_eq_right hv1]
        exact mem_of_mem_nhds hN
  let p : RawCurve := ⟨fun u => F u, hF⟩
  have hp : r.path = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  have hval : ∀ x : ℝ≥0, p (N15_1.tauI x) = pt (r.tip x) := fun x => by
    have hq : (N15_1.tauI x : ℝ) / (1 - N15_1.tauI x) = x := by
      have h1 : 0 < 1 + (x : ℝ) := by linarith [x.2]
      show (x : ℝ) / (1 + x) / (1 - x / (1 + x)) = x
      field_simp; ring
    show (if (N15_1.tauI x : ℝ) < 1 then pt (r.tip ((N15_1.tauI x : ℝ) / (1 - N15_1.tauI x)).toNNReal) else pt 0) = _
    rw [ite_eq_left (N15_1.tau_lt_one x), hq, Real.toNNReal_coe]
  have hmono : ∀ {x y : ℝ≥0}, x ≤ y → N15_1.tauI x ≤ N15_1.tauI y := fun {x y} hxy => by
    show (x : ℝ) / (1 + x) ≤ y / (1 + y)
    have h1 : (x : ℝ) ≤ y := hxy
    have h2 : (0 : ℝ) ≤ x := x.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine N38_1Fin.visits_of_many (k := 2) ⟨sdist (pt z) (pt (r.tip m)), N38_1Fin.sdist_pos fun h => hm
    (OnePoint.coe_injective h).symm, ?_⟩
  rw [hp, N38_1Fin.vis_ofRaw]
  refine ⟨fun n => if n = 0 then N15_1.tauI s else if n = 1 then N15_1.tauI m else N15_1.tauI t,
    monotone_nat_of_le_succ fun n => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases n with _ | _ | n
    · simpa using hmono hsm.le
    · simpa using hmono hmt.le
    · simp
  · interval_cases i
    · simp only [mul_zero, ite_true]; rw [hval, hs]
    · simp only [mul_one, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false]; rw [hval, ht]
  · obtain rfl : i = 0 := by omega
    simp only [mul_zero, zero_add, one_ne_zero, ite_false, ite_true]
    rw [hval]

/-! ### The points outside the windows -/

theorem live_zero (W : Angle) : Live W (W 0 + π) 0 := by
  refine ⟨fun _ => W 0 + π, rfl, fun s hs => ?_, fun s hs => ?_⟩
  · have h0 : s = 0 := le_antisymm hs.2 hs.1
    subst h0
    rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
    simp
  · have h0 : s = 0 := le_antisymm hs.2 hs.1
    subst h0
    rw [Real.toNNReal_zero, add_sub_cancel_left, Real.sin_pi_div_two]
    exact one_ne_zero

/-- The first visits which no window sees. -/
def rest (r : Radial) : Set ℂ :=
  {z ∈ circle | ∃ t : ℝ≥0, r.tip t = z ∧ (∀ s < t, r.tip s ≠ z) ∧ ∀ a T : ℚ, (t : ℝ) ≤ T → ¬ Live r.W a T}

theorem rest_lt {r : Radial} (hA : AllGen r.W) {z : ℂ} (hz : z ∈ circle) {s t : ℝ≥0} (hst : s < t) (ht : r.tip t = z)
    (hf : ∀ s < t, r.tip s ≠ z) (hs : ∀ a T : ℚ, (s : ℝ) ≤ T → ¬ Live r.W a T) : False := by
  have hzb : z = cis z.arg := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [show ‖z‖ = 1 from mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
    exact h.symm
  rw [hzb] at ht hf
  have hcl : cis z.arg ∈ closure (radialDomain r.W s) := by
    rw [← ht]
    exact closure_mono (N20_2.radialDomain_anti hst.le) (N20_2.radialTip_mem_closure (hA.gen0 t))
  obtain ⟨a, T, hT, hL⟩ := live_rat hA.cont s.2 (alive_of_closure hA (fun u hu => hf u (hu.trans_lt hst)) hcl)
  exact hs a T hT.le hL

theorem rest_subsingleton {r : Radial} (hA : AllGen r.W) : (rest r).Subsingleton := by
  rintro z ⟨hz, s, hs, hsf, hsn⟩ y ⟨hy, t, ht, htf, htn⟩
  rcases lt_trichotomy s t with h | h | h
  · exact (rest_lt hA hy h ht htf hsn).elim
  · rw [← hs, ← ht, h]
  · exact (rest_lt hA hz h hs hsf htn).elim

theorem forced_zero {K : ℝ} (hK : 0 < K) : forcedDim K 0 = 2 - 8 / K := by
  unfold forcedDim
  field_simp
  ring

/-- **The frozen statement from the steps.** -/
theorem n38_3_of_steps (rad : RadStep) (chord : ChordStep) (noHit : NoHitStep) (K ρ μ w : ℝ) (hK : 4 < K)
    (hr : crit K < ρ) :
    ∀ᵐ r ∂OneRadial K ρ μ w fullTurn,
      let A := r.firstCircle true
      let B := r.firstCircle false
      (avoid K ≤ ρ → A = ∅) ∧
      (ρ < avoid K → dimH A = ENNReal.ofReal (forcedDim K ρ)) ∧
      (K < 8 → dimH B = ENNReal.ofReal (2-8/K)) ∧
      (8 ≤ K → hasArc B ∧ ∃ z ∈ B, 2 ≤ r.path.visits (pt z)) := by
  have hK0 : 0 < K := by linarith
  have hr' : K / 2 - 4 < ρ := hr
  have hρ : -2 < ρ := by linarith
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  have hnh : ∀ᵐ r ∂OneRadial K ρ μ w fullTurn, avoid K ≤ ρ → ∀ t > 0, ¬ Shut r t := by
    by_cases h : avoid K ≤ ρ
    · filter_upwards [noHit K ρ μ w hK0 hρ h] with r hr _ t ht hs
      exact hs.elim (hr t ht).1 (hr t ht).2
    · exact Eventually.of_forall fun r h' => absurd h' h
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hK0 hρ hx, rad K ρ μ w hK0 hρ _ (chord K ρ hK hr), hnh,
    (N20_1.n20_1_from_planeLaw K ρ μ hK0 hρ (N20_0.exists_planeLaw hK0 hρ)).1 w fullTurn hx] with r hA hrad hnh hlim
  have hz₀ : r.tip 0 = cis (r.W 0) := tip_zero hA
  have hwin : ∀ a T : ℚ, 0 < T → Live r.W a T → ∃ θ A C c W₀ U₀, Win K ρ r a T θ A C c W₀ U₀ := by
    rintro a T hT ⟨θ, h1, h2, h3⟩
    obtain ⟨A, C, c, W₀, U₀, h4, h5, h6, h7, h8⟩ := hrad a T θ hT h1 h2 h3
    exact ⟨θ, A, C, c, W₀, U₀, by exact_mod_cast hT, h1, h4, h5, h6, h7, h8⟩
  obtain ⟨a₀, T₀, hT₀, hL₀⟩ := live_rat hA.cont le_rfl (live_zero r.W)
  have hT₀' : 0 < T₀ := by exact_mod_cast hT₀
  obtain ⟨θ₀, A₀, C₀, c₀, W₀, U₀, hW₀⟩ := hwin a₀ T₀ hT₀' hL₀
  have hsub : ∀ b T, upTo r b T ⊆ r.firstCircle b := fun b T z ⟨h1, h2, t, _, h3, h4, h5⟩ => ⟨h1, h2, t, h3, h4, h5⟩
  let P : Type := {T : ℚ // 0 < T ∧ ∃ a : ℚ, Live r.W a T}
  have hcov : ∀ b, r.firstCircle b ⊆ (⋃ T : P, upTo r b (T.1 : ℝ)) ∪ rest r := by
    rintro b z ⟨h1, h2, t, h3, h4, h5⟩
    by_cases h : ∃ a T : ℚ, (t : ℝ) ≤ T ∧ Live r.W a T
    · obtain ⟨a, T, hT, hL⟩ := h
      have ht0 : 0 < t := pos_iff_ne_zero.2 fun h0 => h2 (by rw [← h3, h0, hz₀])
      have hT0 : (0 : ℚ) < T := by exact_mod_cast (NNReal.coe_pos.2 ht0).trans_le hT
      exact Or.inl (mem_iUnion.2 ⟨⟨T, hT0, a, hL⟩, h1, h2, t, hT, h3, h4, h5⟩)
    · push Not at h
      exact Or.inr ⟨h1, t, h3, h4, h⟩
  have hup : ∀ b d, (∀ T : P, dimH (upTo r b (T.1 : ℝ)) ≤ d) → dimH (r.firstCircle b) ≤ d := fun b d h => by
    refine (dimH_mono (hcov b)).trans ?_
    rw [dimH_union, dimH_iUnion, dimH_subsingleton (rest_subsingleton hA)]
    exact max_le (iSup_le h) zero_le
  obtain ⟨η₀, hη₀, hf₀, hu₀, h1₀, h2₀, h3₀⟩ := hW₀.image hz₀
  have hcT : 0 < (c₀ T₀).toNNReal := Real.toNNReal_pos.2 hW₀.clock.2.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine eq_empty_of_forall_notMem ?_
    rintro z ⟨-, h2, t, h3, -, h5⟩
    exact hnh h t (pos_iff_ne_zero.2 fun h0 => h2 (by rw [← h3, h0, hz₀])) (h5.1 rfl)
  · refine le_antisymm (hup _ _ fun T => ?_) ?_
    · obtain ⟨T, hT, a, hL⟩ := T
      obtain ⟨θ, A, C, c, W₁, U₁, hW⟩ := hwin a T hT hL
      obtain ⟨η, -, hf, -, h1, -⟩ := hW.image hz₀
      rw [hf, dimH_bmap hW.A_pos]
      exact (h1 h).1 _
    · refine le_trans ?_ (dimH_mono (hsub true T₀))
      rw [hf₀, dimH_bmap hW₀.A_pos]
      exact (h1₀ h).2 _ hcT
  · have e : ENNReal.ofReal (2 - 8 / K) = dd K 0 := by rw [dd, forced_zero hK0]
    rw [e]
    refine le_antisymm (hup _ _ fun T => ?_) ?_
    · obtain ⟨T, hT, a, hL⟩ := T
      obtain ⟨θ, A, C, c, W₁, U₁, hW⟩ := hwin a T hT hL
      obtain ⟨η, -, -, hf, -, h1, -⟩ := hW.image hz₀
      rw [hf, dimH_bmap hW.A_pos]
      exact (h1 h).1 _
    · refine le_trans ?_ (dimH_mono (hsub false T₀))
      rw [hu₀, dimH_bmap hW₀.A_pos]
      exact (h2₀ h).2 _ hcT
  · obtain ⟨a, b, hab, hb, hseen, x, hx, s, t, hst, htT, hsx, htx⟩ := h3₀ h _ hcT
    have harc : bmap (A₀ 0) (C₀ 0) a₀ '' Icc a b ⊆ r.firstCircle false := by
      refine Subset.trans ?_ (hsub false T₀)
      rw [hu₀]
      exact image_mono fun y hy => ⟨hseen hy, hy.2.trans_lt hb⟩
    refine ⟨⟨_, _, bang_lt hW₀.A_pos hab, bang_sub _ _, (arc_subset hW₀.A_pos hab).trans harc⟩,
      bmap (A₀ 0) (C₀ 0) a₀ x, harc (mem_image_of_mem _ hx), ?_⟩
    have hWc : Continuous W₀ := hW₀.chord.choose_spec.2.1
    have hW0 := hW₀.drv_zero
    obtain ⟨m, hm, hmi⟩ := off_real hWc hW0 hη₀ hst
    have hle : ∀ {v : ℝ≥0}, v ≤ t → (v : ℝ) ≤ c₀ T₀ := fun hv => by
      have := NNReal.coe_le_coe.2 (hv.trans htT)
      rwa [Real.coe_toNNReal _ hW₀.clock.2.2.le] at this
    obtain ⟨s', hs', rfl⟩ := hW₀.clock_surj (hle hst.le)
    obtain ⟨m', hm', rfl⟩ := hW₀.clock_surj (hle hm.2.le)
    obtain ⟨t', ht', rfl⟩ := hW₀.clock_surj (hle le_rfl)
    refine visits_two hA.tip0 hlim.1 ((hW₀.clock_lt hm' hs').1 hm.1) ((hW₀.clock_lt ht' hm').1 hm.2)
      ((hW₀.tip_iff hW0 hη₀ hWc hs' x).2 hsx) ((hW₀.tip_iff hW0 hη₀ hWc ht' x).2 htx) fun he => ?_
    rw [(hW₀.tip_iff hW0 hη₀ hWc hm' x).1 he, Complex.ofReal_im] at hmi
    exact lt_irrefl _ hmi

end IGBlueprint.Lib.N38_3Fin
