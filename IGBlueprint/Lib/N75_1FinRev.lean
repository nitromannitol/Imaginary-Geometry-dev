import IGBlueprint.Lib.N75_1FinWnd
import IGBlueprint.Lib.N75_0FinDirAcc
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N75_1FinSwi

/-!
# Node 75.1: the noise between first visits and the inverted reversal

`time_rev`: when the path of `r'` is the inverted reversal of the path of `r`, then `η'(u) = 1/η(χ u)` for a continuous `χ`. `wind_rev`: the
noise of `r` and of `r'` between the first visits of the circles of radius `R` and `1/R` differ by a bounded amount, as soon as the winding of `r`
between two visits of each of these circles is bounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N73_1Fin IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N17_2Chart
open IGBlueprint.Lib.N17_2Rev (revRaw rev_ofRaw)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {b : Prop} {r r' : PlaneRay}

/-- The path of a ray is not constant on an interval. -/
theorem raw_move (hr : Good b r) {x y : I} (hxy : x < y) : ∃ z ∈ Icc x y, rawPath hr.gen hr.trans z ≠ rawPath hr.gen hr.trans x := by
  by_contra! hn
  have hxy' : (x : ℝ) < y := hxy
  obtain ⟨x',h1,h2⟩ := exists_between hxy'
  obtain ⟨y',h3,h4⟩ := exists_between h2
  have x0 : 0 < x' := x.2.1.trans_lt h1
  have y1 : y' < 1 := h4.trans_le y.2.2
  have hv (s : ℝ) (h0 : 0 < s) (hs1 : s < 1) : sig (Real.log (s/(1-s))) = s := by
    have : 0 < 1 - s := by linarith
    unfold sig
    rw [Real.exp_log (by positivity)]
    field_simp
    ring
  have hlt : Real.log (x'/(1-x')) < Real.log (y'/(1-y')) := by
    rw [← sig_strictMono.lt_iff_lt, hv _ x0 (h3.trans y1), hv _ (x0.trans h3) y1]; exact h3
  have hall (u : ℝ) (hu : u ∈ Icc (Real.log (x'/(1-x'))) (Real.log (y'/(1-y')))) : pt (r.η u) = rawPath hr.gen hr.trans x := by
    have a1 : x' ≤ sig u := by rw [← hv _ x0 (h3.trans y1)]; exact sig_strictMono.monotone hu.1
    have a2 : sig u ≤ y' := by rw [← hv _ (x0.trans h3) y1]; exact sig_strictMono.monotone hu.2
    rw [← hn ⟨sig u, sig_mem u⟩ ⟨(h1.trans_le a1).le, (a2.trans_lt h4).le⟩]
    exact (pathFun_sig r u).symm
  refine N24_5Ray.not_const_eta hr.gen hlt fun u hu => OnePoint.coe_injective ?_
  exact (hall u hu).trans (hall _ ⟨le_rfl, hlt.le⟩).symm

/-- **The inverted reversal in the time of the rays.** -/
theorem time_rev (hr : Good b r) (hr' : Good b r') (h : r'.path = invertedReverse r.path) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ ∀ u, r'.η u = (r.η (χ u))⁻¹ := by
  let p := rawPath hr.gen hr.trans
  let p' := rawPath hr'.gen hr'.trans
  have ci := SphereTopology.continuous_invert
  let q : RawCurve := comp invert (revRaw p) ci.continuousOn fun u => mem_univ _
  have hq : Curve.ofRaw q = Curve.ofRaw p' := by
    rw [← path_eq_ofRaw hr'.gen hr'.trans, h, path_eq_ofRaw hr.gen hr.trans]
    unfold invertedReverse
    rw [rev_ofRaw]
    exact (map_ofRaw isCompact_univ (fun u => mem_univ _) ci.continuousOn).symm
  have qa (u : I) : q u = invert (p (unitInterval.symm u)) := rfl
  obtain ⟨E, -, -, E0, E1, hE⟩ := N30_1RawClock.exists_raw_clock (p := p') fun x y hxy => raw_move hr' hxy
  obtain ⟨F, -, -, F0, F1, hF⟩ := N30_1RawClock.exists_raw_clock (p := q) fun x y hxy => by
    by_contra! hn
    have hs : unitInterval.symm y < unitInterval.symm x := unitInterval.symm_lt_symm.2 hxy
    obtain ⟨z, hz, hz'⟩ := raw_move hr hs
    have key (w : I) (hw : w ∈ Icc (unitInterval.symm y) (unitInterval.symm x)) : p w = p (unitInterval.symm x) := by
      have h1 := hn (unitInterval.symm w) ⟨by rw [← unitInterval.symm_symm x]; exact unitInterval.symm_le_symm.2 hw.2,
        by rw [← unitInterval.symm_symm y]; exact unitInterval.symm_le_symm.2 hw.1⟩
      rw [qa, qa, unitInterval.symm_symm] at h1
      have := congrArg invert h1
      rwa [SphereTopology.invert_invert, SphereTopology.invert_invert] at this
    exact hz' ((key z hz).trans (key _ ⟨le_rfl, hs.le⟩).symm)
  let m : I → I := fun t => unitInterval.symm (F.symm (E t))
  have hm : Continuous m := unitInterval.continuous_symm.comp (F.symm.continuous.comp E.continuous)
  have pm (t : I) : p' t = invert (p (m t)) := by
    rw [← hE t, ← hq, ← F.apply_symm_apply (E t), hF]
    exact qa _
  have m0 (t : I) (ht : t ≠ 1) : m t ≠ 0 := fun h => ht (by
    have h1 : F.symm (E t) = 1 := by rw [← unitInterval.symm_symm (F.symm (E t)), show unitInterval.symm (F.symm (E t)) = 0 from h, unitInterval.symm_zero]
    rw [F.symm_apply_eq, F1, ← E1] at h1
    exact E.injective h1)
  have m1 (t : I) (ht : t ≠ 0) : m t ≠ 1 := fun h => ht (by
    have h1 : F.symm (E t) = 0 := by rw [← unitInterval.symm_symm (F.symm (E t)), show unitInterval.symm (F.symm (E t)) = 1 from h, unitInterval.symm_one]
    rw [F.symm_apply_eq, F0, ← E0] at h1
    exact E.injective h1)
  have hsc : Continuous sig := by
    unfold sig
    exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun u => by positivity
  let s : ℝ → I := fun u => ⟨sig u, sig_mem u⟩
  have hs : Continuous s := hsc.subtype_mk _
  have s0 (u : ℝ) : s u ≠ 0 := fun h => (sig_pos u).ne' (congrArg Subtype.val h)
  have s1 (u : ℝ) : s u ≠ 1 := fun h => (sig_lt_one u).ne (congrArg Subtype.val h)
  have mo (u : ℝ) : 0 < (m (s u) : ℝ) ∧ (m (s u) : ℝ) < 1 :=
    ⟨lt_of_le_of_ne (m (s u)).2.1 fun h => m0 _ (s1 u) (Subtype.ext h.symm), lt_of_le_of_ne (m (s u)).2.2 fun h => m1 _ (s0 u) (Subtype.ext h)⟩
  refine ⟨fun u => Real.log ((m (s u) : ℝ)/(1-(m (s u) : ℝ))), ?_, fun u => ?_⟩
  · have hc : Continuous fun u => (m (s u) : ℝ) := continuous_subtype_val.comp (hm.comp hs)
    refine Continuous.log (hc.div (continuous_const.sub hc) fun u => by linarith [(mo u).2]) fun u => ?_
    have h1 := (mo u).1
    have h2 : 0 < 1 - (m (s u) : ℝ) := by linarith [(mo u).2]
    positivity
  · have h1 : p' (s u) = pt (r'.η u) := pathFun_sig r' u
    have h2 : p (m (s u)) = pt (r.η (Real.log ((m (s u) : ℝ)/(1-(m (s u) : ℝ))))) := pathFun_mid r (mo u).1 (mo u).2
    have h3 := pm (s u)
    rw [h1, h2, SphereTopology.invert_pt_of_ne (hr.ne _)] at h3
    exact OnePoint.coe_injective h3

/-! ### The noise and the argument -/

/-- The noise between the first visits of two circles. -/
def yn (q ρ R R' : ℝ) (e : PlaneRay) : ℝ := ns q ρ e (e.firstRadius R') - ns q ρ e (e.firstRadius R)

/-- The change of the argument between two visits of the circle. -/
def Osc (e : PlaneRay) (R K : ℝ) : Prop := ∀ θ, e.physicalArg θ → ∀ s t, ‖e.η s‖ = R → ‖e.η t‖ = R → |θ s - θ t| ≤ K

theorem ns_center (q ρ : ℝ) (hρ : -2 < ρ) (e : PlaneRay) (s t : ℝ) :
    ns q ρ e t - ns q ρ e s = -((ρ+2)/(2*Real.sqrt q))*(e.reciprocalCenter ρ t - e.reciprocalCenter ρ s) := by
  have hn : ρ + 2 ≠ 0 := by linarith
  simp only [ns, N20_0.readNoise, PlaneRay.reciprocalCenter, PlaneRay.reciprocalU, PlaneRay.reciprocalGap]
  field_simp
  ring

/-- The noise between first visits is the change of the argument, up to a constant. -/
theorem yn_arg (q ρ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∃ C, ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) →
    ∀ θ, e.physicalArg θ → ∀ R > 0, ∀ R' > 0,
      ‖e.η (e.firstRadius R)‖ = R ∧ |yn q ρ R R' e - (ρ+2)/(2*Real.sqrt q)*(θ (e.firstRadius R') - θ (e.firstRadius R))| ≤ C := by
  obtain ⟨C, hC, H⟩ := N75_0Fin.first_visits
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hc : 0 < (ρ+2)/(2*Real.sqrt q) := div_pos (by linarith) (by positivity)
  set c := (ρ+2)/(2*Real.sqrt q)
  refine ⟨c*(2*(C+fullTurn*|ρ|/(ρ+2))), fun e he ht θ hθ R hR R' hR' => ⟨(N75_0Fin.timeStep e he ht R hR).2.2.1, ?_⟩⟩
  obtain ⟨b₀, -, h⟩ := H e he ht (-θ) (by unfold negativeAngle; rwa [neg_neg])
  have key (S : ℝ) (hS : 0 < S) : |e.reciprocalCenter ρ (e.firstRadius S) + θ (e.firstRadius S) + b₀| ≤ C+fullTurn*|ρ|/(ρ+2) := by
    have h1 := (h S hS).2.2
    have h2 := N75_0Fin.center_le he hρ (e.firstRadius S)
    simp only [Pi.neg_apply] at h1
    have h3 : e.reciprocalCenter ρ (e.firstRadius S) + θ (e.firstRadius S) + b₀ =
        (e.reciprocalCenter ρ (e.firstRadius S) - e.reciprocalU (e.firstRadius S)) - (-θ (e.firstRadius S) - e.reciprocalU (e.firstRadius S) - b₀) := by ring
    rw [h3]
    exact (abs_sub _ _).trans (by linarith)
  unfold yn
  rw [ns_center q ρ hρ]
  have h4 : -c*(e.reciprocalCenter ρ (e.firstRadius R') - e.reciprocalCenter ρ (e.firstRadius R)) - c*(θ (e.firstRadius R') - θ (e.firstRadius R)) =
      c*((e.reciprocalCenter ρ (e.firstRadius R) + θ (e.firstRadius R) + b₀) - (e.reciprocalCenter ρ (e.firstRadius R') + θ (e.firstRadius R') + b₀)) := by ring
  rw [h4, abs_mul, abs_of_pos hc]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hc.le
  linarith [key R hR, key R' hR']

/-- **The noise between first visits is almost kept by the inverted reversal.** -/
theorem wind_rev (q ρ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∃ C, ∀ (b : Prop) (r r' : PlaneRay), Good b r → Good b r' → r'.path = invertedReverse r.path →
    ∀ R > 0, ∀ K, Osc r R K → Osc r R⁻¹ K → |yn q ρ R R⁻¹ r' - yn q ρ R R⁻¹ r| ≤ C + (ρ+2)/(2*Real.sqrt q)*(2*K) := by
  obtain ⟨C, H⟩ := yn_arg q ρ hq hρ
  refine ⟨2*C, fun b r r' hr hr' hp R hR K h1 h2 => ?_⟩
  have hR' : 0 < R⁻¹ := inv_pos.2 hR
  have hc : 0 < (ρ+2)/(2*Real.sqrt q) := div_pos (by linarith) (by have := Real.sqrt_pos.2 hq; positivity)
  obtain ⟨χ, hχ, he⟩ := time_rev hr hr' hp
  obtain ⟨θ, hθ⟩ := N76_9Fin.exists_physicalArg (N20_0.continuous_of_generated hr.gen).2 hr.ne
  have hθ' : r'.physicalArg fun u => -θ (χ u) := by
    refine ⟨(hθ.1.comp hχ).neg, fun u => ⟨hr'.ne u, ?_⟩⟩
    have hx : (‖r.η (χ u)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hr.ne _)
    rw [N73_1Fin.cis_neg', (hθ.2 (χ u)).2, he u, norm_inv, Complex.ofReal_inv, inv_div]
    have := hr.ne (χ u)
    field_simp
  obtain ⟨a1, a2⟩ := H r hr.gen hr.trans θ hθ R hR R⁻¹ hR'
  have a3 := (H r hr.gen hr.trans θ hθ R⁻¹ hR' R⁻¹ hR').1
  obtain ⟨b1, b2⟩ := H r' hr'.gen hr'.trans _ hθ' R hR R⁻¹ hR'
  have b3 := (H r' hr'.gen hr'.trans _ hθ' R⁻¹ hR' R⁻¹ hR').1
  rw [he, norm_inv] at b1 b3
  have b1' : ‖r.η (χ (r'.firstRadius R))‖ = R⁻¹ := inv_eq_iff_eq_inv.1 b1
  have b3' : ‖r.η (χ (r'.firstRadius R⁻¹))‖ = R := inv_injective b3
  have c1 := h1 θ hθ _ _ b3' a1
  have c2 := h2 θ hθ _ _ b1' a3
  set c := (ρ+2)/(2*Real.sqrt q)
  set x1 := θ (χ (r'.firstRadius R))
  set x2 := θ (χ (r'.firstRadius R⁻¹))
  set y1 := θ (r.firstRadius R)
  set y2 := θ (r.firstRadius R⁻¹)
  have h3 : yn q ρ R R⁻¹ r' - yn q ρ R R⁻¹ r = (yn q ρ R R⁻¹ r' - c*(-x2 - -x1)) - (yn q ρ R R⁻¹ r - c*(y2-y1)) + c*((x1-y2) - (x2-y1)) := by ring
  rw [h3]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith)) ?_)
  rw [abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) hc.le

/-- The bound for a rescaled curve gives the bound for the ray. -/
theorem osc_of_wnd (hr : Good b r) {s R K : ℝ} (h : Wnd (sc s r.path) (Real.exp s*R) K) : Osc r R K := by
  intro θ hθ u v hu hv
  have hd := N17_2Rev.continuous_dilation (Real.exp_pos s)
  let p := rawPath hr.gen hr.trans
  let q : RawCurve := comp (dilation (Real.exp s)) p hd.continuousOn fun u => mem_univ _
  have hq : Curve.ofRaw q = sc s r.path := by
    unfold sc
    rw [path_eq_ofRaw hr.gen hr.trans]
    exact (map_ofRaw isCompact_univ (fun u => mem_univ _) hd.continuousOn).symm
  have hmid (x : I) (h0 : x ≠ 0) (h1 : x ≠ 1) : 0 < (x : ℝ) ∧ (x : ℝ) < 1 :=
    ⟨lt_of_le_of_ne x.2.1 fun h => h0 (Subtype.ext h.symm), lt_of_le_of_ne x.2.2 fun h => h1 (Subtype.ext h)⟩
  have hE := Real.exp_pos s
  have qv (z : ℂ) : dilation (Real.exp s) (pt z) = pt ((Real.exp s : ℝ) * z) := rfl
  have qs (u : ℝ) : q ⟨sig u, sig_mem u⟩ = pt ((Real.exp s : ℝ) * r.η u) := by
    show dilation (Real.exp s) (pathFun r (sig u)) = _
    rw [pathFun_sig, qv]
  have hv' (u : ℝ) (hu : ‖r.η u‖ = R) : q ⟨sig u, sig_mem u⟩ ∈ radiusSet (Real.exp s*R) := by
    rw [qs]
    refine ⟨_, ?_, rfl⟩
    show ‖_‖ = _
    rw [norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg hE.le]
  have := h q hq (fun x => θ (Real.log ((x : ℝ)/(1-(x : ℝ))))) ⟨?_, fun x h0 h1 => ?_⟩ ⟨sig u, sig_mem u⟩ ⟨sig v, sig_mem v⟩ (hv' u hu) (hv' v hv)
  · simpa only [log_sig] using this
  · refine hθ.1.comp_continuousOn fun x hx => ?_
    obtain ⟨a1, a2⟩ := hmid x hx.1 hx.2
    have a3 : 0 < 1 - (x : ℝ) := by linarith
    have hc : Continuous fun x : I => (x : ℝ) := continuous_subtype_val
    exact ((hc.continuousAt.div (continuous_const.sub hc).continuousAt a3.ne').log (div_pos a1 a3).ne').continuousWithinAt
  · obtain ⟨a1, a2⟩ := hmid x h0 h1
    obtain ⟨b1, b2⟩ := hθ.2 (Real.log ((x : ℝ)/(1-(x : ℝ))))
    refine ⟨(Real.exp s : ℝ) * r.η (Real.log ((x : ℝ)/(1-(x : ℝ)))), ?_, mul_ne_zero (by exact_mod_cast hE.ne') b1, ?_⟩
    · exact (congrArg (dilation (Real.exp s)) (pathFun_mid r a1 a2)).trans (qv _)
    · have hx : (‖r.η (Real.log ((x : ℝ)/(1-(x : ℝ))))‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 b1
      have hy : ((Real.exp s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
      rw [b2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le, Complex.ofReal_mul, mul_div_mul_left _ _ hy]

end IGBlueprint.Lib.N75_1Fin
