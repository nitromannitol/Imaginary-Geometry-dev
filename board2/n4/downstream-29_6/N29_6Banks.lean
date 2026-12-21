import IGBlueprint.Lib.N29_6Frontier
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N23_1WholePlaneLift
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N4_2
import IGBlueprint.Lib.N4_5

/-!
# Node 29.6 (Stage 2): Deterministic Bank Identification at Every Fresh Tip

Given a generated `e : PlaneRay` with continuous `e.X`, simple logarithmic lift `l`,
`FreshTip e t`, `e.X t ∈ Ioo 0 fullTurn`, and `PeriodicFrontier` at every earlier rational cut
`a < t` (`N29_6Frontier.periodicFrontier_at_freshTip`), proves the full `BanksAt e t` conclusion:
1. **`R_empty_or_greatest`**: `R = {v | v < t ∧ ∃ u < v, e.η u = e.η v}` is either empty or has a
   greatest element `v < t`, with `{r | r < v ∧ e.η r = e.η v}` having a greatest element `u < v`.
2. **`zero_notMem_unboundedComp_loop`**: Any closed loop `e.η '' Icc u v` (`u < v`, `e.η u = e.η v`)
   with nonzero logarithmic winding (`l v - l u = 2π k i`, `k ≠ 0`) separates `0` from `∞`.
3. **`banksAt_of_R_empty`**: When `R = ∅`, `e.inv t (cpt (e.v t)) = pt 0` and
   `∀ s, outerArc e t s = e.prefixTo t`.
4. **`banksAt_of_R_nonempty`**: When `R.Nonempty`, `e.inv t (cpt (e.v t)) = pt (e.η u)` and
   `outerArc e t s = e.portion u t ∧ outerArc e t s.opp = e.portion v t` for some `s : Side`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Real Complex
open scoped NNReal Real ENNReal Classical

namespace IGBlueprint.Lib.N29_6

open IGBlueprint IGBlueprint.Lib N23_1

private theorem argOf_product {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) :
    ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  rw [norm_mul, Complex.ofReal_mul, cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h1 := hz.2; have h2 := hw.2
  dsimp [cis] at h1 h2
  calc z * w = ((‖z‖ : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) *
        ((‖w‖ : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) := by rw [← h1, ← h2]
    _ = (‖z‖ : ℂ) * (‖w‖ : ℂ) * (Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I)) := by ring

private theorem argOf_exp_im (z : ℂ) : ArgOf z.im (Complex.exp z) := by
  refine ⟨Complex.exp_ne_zero z, ?_⟩
  rw [Complex.norm_exp, cis, ← Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; exact (Complex.re_add_im z).symm

private theorem arg_lifts_sub_const {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsPreconnected A) {a b : X → ℝ} {f : X → ℂ}
    (ha : ContinuousOn a A) (hb : ContinuousOn b A)
    (h : ∀ x ∈ A, ArgOf (a x) (f x) ∧ ArgOf (b x) (f x)) :
    ∀ x ∈ A, ∀ y ∈ A, a x - b x = a y - b y := by
  have hsub : ContinuousOn (fun x => a x - b x) A := ha.sub hb
  have hint : ∀ x ∈ A, ∃ k : ℤ, a x - b x = (k : ℝ) * (2 * π) := fun x hx => by
    obtain ⟨⟨hne, h1⟩, ⟨_, h2⟩⟩ := h x hx
    have hnr : (‖f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hne).ne'
    have hcis : cis (a x) = cis (b x) := mul_left_cancel₀ hnr (h1.symm.trans h2)
    have hexp : Complex.exp ((a x : ℂ) * Complex.I) = Complex.exp ((b x : ℂ) * Complex.I) := hcis
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.ofNat_re, Complex.ofNat_im, zero_mul] at this
    linarith
  intro x hx y hy
  -- Direct proof via `IsPreconnected.image`:
  have hpre : IsPreconnected ((fun w => a w - b w) '' A) := hA.image _ hsub
  have hne : (a x - b x) ∈ (fun w => a w - b w) '' A := ⟨x, hx, rfl⟩
  have hne2 : (a y - b y) ∈ (fun w => a w - b w) '' A := ⟨y, hy, rfl⟩
  by_contra hdiff
  obtain ⟨kx, hkx⟩ := hint x hx
  obtain ⟨ky, hky⟩ := hint y hy
  have hsub_int : ∀ r ∈ (fun w => a w - b w) '' A, ∃ k : ℤ, r = (k : ℝ) * (2 * π) := by
    rintro _ ⟨w, hw, rfl⟩; exact hint w hw
  have hlt_or : a x - b x < a y - b y ∨ a y - b y < a x - b x := lt_or_gt_of_ne hdiff
  have hmid : ∃ m : ℝ, m ∈ (fun w => a w - b w) '' A ∧ ¬∃ k : ℤ, m = (k : ℝ) * (2 * π) := by
    rcases hlt_or with hlt | hlt
    · have hklt : kx < ky := by
        by_contra hle; push_neg at hle
        have : (ky : ℝ) ≤ (kx : ℝ) := by exact_mod_cast hle
        nlinarith [Real.pi_pos]
      have hm_in : ((kx : ℝ) + 1 / 2) * (2 * π) ∈ Icc (a x - b x) (a y - b y) := by
        have : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hklt
        constructor <;> nlinarith [Real.pi_pos]
      refine ⟨((kx : ℝ) + 1 / 2) * (2 * π), hpre.Icc_subset hne hne2 hm_in, ?_⟩
      rintro ⟨k, hk⟩
      have h1 : (kx : ℝ) + 1 / 2 = (k : ℝ) := mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hk
      have h2 : (2 * kx + 1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : ((2 * kx + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ))
      omega
    · have hklt : ky < kx := by
        by_contra hle; push_neg at hle
        have : (kx : ℝ) ≤ (ky : ℝ) := by exact_mod_cast hle
        nlinarith [Real.pi_pos]
      have hm_in : ((ky : ℝ) + 1 / 2) * (2 * π) ∈ Icc (a y - b y) (a x - b x) := by
        have : (ky : ℝ) + 1 ≤ (kx : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hklt
        constructor <;> nlinarith [Real.pi_pos]
      refine ⟨((ky : ℝ) + 1 / 2) * (2 * π), hpre.Icc_subset hne2 hne hm_in, ?_⟩
      rintro ⟨k, hk⟩
      have h1 : (ky : ℝ) + 1 / 2 = (k : ℝ) := mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hk
      have h2 : (2 * ky + 1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : ((2 * ky + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ))
      omega
  obtain ⟨m, hm1, hm2⟩ := hmid
  exact hm2 (hsub_int m hm1)

/-- Local mirror of `IGBlueprint.PlaneRay.outerArc` (keeps `N29_6*` strictly `S29Banks`-free). -/
def OuterArc (e : PlaneRay) (t : ℝ) (s : Side) : Curve :=
  Curve.ofFun fun u => e.inv t (cpt (e.v t + u * (e.X t - s.select 0 fullTurn)))

/-- Local mirror of `IGBlueprint.PlaneRay.banksAt` (keeps `N29_6*` strictly `S29Banks`-free). -/
def BanksAt (e : PlaneRay) (t : ℝ) : Prop :=
  let R := {v | v < t ∧ ∃ u < v, e.η u = e.η v}
  e.X t ∈ Ioo 0 fullTurn ∧
  ((R = ∅ ∧ ∀ s, OuterArc e t s = e.prefixTo t) ∨
    ∃ v u s, IsGreatest R v ∧ IsGreatest {r | r < v ∧ e.η r = e.η v} u ∧
      e.inv t (cpt (e.v t)) = pt (e.η u) ∧
      OuterArc e t s = e.portion u t ∧ OuterArc e t s.opp = e.portion v t)

/-! ### Part 1: Self-intersection set `R` and winding separation of `0` from `∞` -/

/-- Whenever `l` is a continuous injective logarithm of `e.η` on `Iic t`, any two distinct times
`u ≠ v ≤ t` with `e.η u = e.η v` satisfy `2 * π ≤ ‖l v - l u‖`. -/
theorem two_pi_le_norm_lift_of_eta_eq {e : PlaneRay} {t : ℝ} {l : ℝ → ℂ}
    (hl_inj : InjOn l (Iic t)) (hl_exp : ∀ s ≤ t, Complex.exp (l s) = e.η s)
    {u v : ℝ} (hu : u ≤ t) (hv : v ≤ t) (huv : u ≠ v) (heq : e.η u = e.η v) :
    2 * π ≤ ‖l v - l u‖ := by
  have hexp : Complex.exp (l v) = Complex.exp (l u) := by rw [hl_exp v hv, hl_exp u hu, heq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    exact huv (hl_inj hu hv hk.symm)
  have hsub : l v - l u = (k : ℂ) * (2 * ↑π * Complex.I) := by linear_combination hk
  rw [hsub, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
  nlinarith [Real.pi_pos]

/-- Under `e.generated`, simple lift `l` on `Iic t`, and `FreshTip e t`, the set
`R = {v | v < t ∧ ∃ u < v, e.η u = e.η v}` is either empty or has a greatest element `v < t`,
and `{r | r < v ∧ e.η r = e.η v}` has a greatest element `u < v`. -/
theorem R_empty_or_greatest {e : PlaneRay} {t : ℝ}
    (he : e.generated) {l : ℝ → ℂ} (hl_cont : ContinuousOn l (Iic t))
    (hl_inj : InjOn l (Iic t)) (hl_exp : ∀ s ≤ t, Complex.exp (l s) = e.η s)
    (hfresh : FreshTip e t) :
    let R := {v | v < t ∧ ∃ u < v, e.η u = e.η v}
    R = ∅ ∨ ∃ v u, IsGreatest R v ∧ IsGreatest {r | r < v ∧ e.η r = e.η v} u := by
  intro R
  by_cases hR : R = ∅
  · exact Or.inl hR
  · right
    obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.2 hR
    have hηc : ContinuousOn e.η (Iic t) := (he t).2.2.1
    -- Show `R ∩ Ici v₀` is compact (bounded away from `t` and closed in `[v₀, t]`)!
    have hR_bdd : ∃ δ > 0, ∀ v ∈ R, v ≤ t - δ := by
      -- Since `l` is continuous on `Iic t` at `t`, pick `δ > 0` so `s ∈ [t - δ, t] → ‖l s - l t‖ < π`!
      obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1 (hl_cont t le_rfl) π Real.pi_pos
      -- If `v ∈ R` is close to `t`, its earlier match `u < v` cannot be in `[t - δ₁, t]` (since `2π ≤ ‖l v - l u‖ < 2π`!),
      -- so `u < t - δ₁`, meaning `e.η v = e.η u ∈ e.η '' Iic (t - δ₁) ⊆ e.trace (t - δ₁)`!
      -- Since `e.η t ∉ e.trace (t - δ₁)` (by `hfresh`) and `e.trace (t - δ₁)` is compact, `e.η v` stays away from `e.η t`!
      have hnot_tr : e.η t ∉ e.trace (t - δ₁) := by
        rintro (h0 | ⟨u, hu, hueq⟩)
        · exact hfresh.1 h0.symm
        · exact hfresh.2 ⟨u, hu.trans_lt (by linarith), hueq⟩
      have hcomp_tr : IsCompact (e.trace (t - δ₁)) := by
        let φ : ℝ → ℂ := fun u => if u ≤ 0 then 0 else e.η (t - δ₁ + Real.log u)
        have hφc : ContinuousOn φ (Icc 0 1) := by
          intro u hu
          rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
            have hlim : Tendsto (fun x : ℝ => e.η (t - δ₁ + Real.log x)) (𝓝[>] 0) (𝓝 0) :=
              (he (t - δ₁)).1.comp (tendsto_atBot_add_const_left _ (t - δ₁) Real.tendsto_log_nhdsGT_zero)
            rw [Metric.tendsto_nhds] at hlim ⊢
            intro ε hε
            obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε hε)
            refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun x ⟨hxB, hxI⟩ => ?_⟩
            rcases eq_or_lt_of_le hxI.1 with rfl | hx0
            · simp [φ, hε]
            · rw [show φ x = e.η (t - δ₁ + Real.log x) by simp [φ, not_le.2 hx0]]
              exact hη ⟨hxB, hx0⟩
          · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu0)
            have hc_at : ContinuousWithinAt (fun x : ℝ => e.η (t - δ₁ + Real.log x)) (Icc 0 1) u :=
              ((he (t - δ₁)).2.2.1 _ (by have := Real.log_nonpos hu.1 hu.2; linarith)).comp
                (continuousAt_const.add (Real.continuousAt_log hu0.ne')).continuousWithinAt
                (fun x hx => by have := Real.log_nonpos hx.1 hx.2; linarith)
            exact hc_at.congr_of_eventuallyEq
              (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun x hx => by simp [φ, not_le.2 hx.2])
              (by simp [φ, not_le.2 hu0])
        have himg : φ '' Icc 0 1 = e.trace (t - δ₁) := by
          ext z; constructor
          · rintro ⟨u, hu, rfl⟩
            rcases eq_or_lt_of_le hu.1 with rfl | hu0
            · exact Or.inl (by simp [φ])
            · right; exact ⟨t - δ₁ + Real.log u, by have := Real.log_nonpos hu.1 hu.2; linarith, by simp [φ, not_le.2 hu0]⟩
          · rintro (rfl | ⟨r', hr', rfl⟩)
            · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
            · refine ⟨Real.exp (r' - (t - δ₁)), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
              simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
        rw [← himg]; exact isCompact_Icc.image_of_continuousOn hφc
      obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.1
        ((hηc t le_rfl).preimage_mem_nhdsWithin (hcomp_tr.isClosed.isOpen_compl.mem_nhds hnot_tr))
      let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
      refine ⟨δ, lt_min (by positivity) (by positivity), fun v ⟨hvt, u, huv, hueq⟩ => ?_⟩
      by_contra hgt; push_neg at hgt
      have hv_lt1 : |v - t| < δ₁ := by rw [abs_of_neg (sub_neg.2 hvt)]; linarith [min_le_left (δ₁ / 2) (δ₂ / 2)]
      have hv_lt2 : |v - t| < δ₂ := by rw [abs_of_neg (sub_neg.2 hvt)]; linarith [min_le_right (δ₁ / 2) (δ₂ / 2)]
      have hv_not_tr : e.η v ∉ e.trace (t - δ₁) := hδ₂ ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hv_lt2, hvt.le⟩
      have hu_gt : t - δ₁ < u := by
        by_contra hle; push_neg at hle
        exact hv_not_tr (Or.inr ⟨u, hle, hueq⟩)
      have hu_lt1 : |u - t| < δ₁ := by rw [abs_of_neg (sub_neg.2 (huv.trans hvt))]; linarith
      have h1 := hδ₁ (huv.trans hvt).le (by simpa [Real.dist_eq] using hu_lt1)
      have h2 := hδ₁ hvt.le (by simpa [Real.dist_eq] using hv_lt1)
      rw [Complex.dist_eq] at h1 h2
      have hsep := two_pi_le_norm_lift_of_eta_eq hl_inj hl_exp (huv.trans hvt).le hvt.le huv.ne hueq
      have htri : ‖l v - l u‖ ≤ ‖l v - l t‖ + ‖l u - l t‖ := by
        calc ‖l v - l u‖ = ‖(l v - l t) - (l u - l t)‖ := by ring_nf
          _ ≤ ‖l v - l t‖ + ‖l u - l t‖ := norm_sub_le _ _
      linarith
    obtain ⟨δ, hδpos, hδ⟩ := hR_bdd
    -- Show `R ∩ Icc v₀ (t - δ)` is closed, hence compact, so it attains its maximum `v`!
    have hR_closed : IsClosed (R ∩ Icc v₀ (t - δ)) := by
      rw [← isSeqClosed_iff_isClosed]
      intro vn v_lim hvn hlim
      have hv_in : v_lim ∈ Icc v₀ (t - δ) := isClosed_Icc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hvn n).2)
      refine ⟨⟨hv_in.2.trans_lt (by linarith), ?_⟩, hv_in⟩
      choose un hun_lt hun_eq using fun n => (hvn n).1.2
      -- Since `e.η (un n) = e.η (vn n) → e.η v_lim ≠ 0`, `un` is bounded below!
      have hv_ne0 : e.η v_lim ≠ 0 := by
        have := hl_exp v_lim (hv_in.2.trans (by linarith))
        rw [← this]; exact Complex.exp_ne_zero _
      have hη_lim : Tendsto (fun n => e.η (vn n)) atTop (𝓝 (e.η v_lim)) :=
        (hηc v_lim (hv_in.2.trans (by linarith))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
            (Filter.Eventually.of_forall fun n => (hvn n).1.1.le))
      obtain ⟨M, hM⟩ := eventually_atBot.1 ((he t).1.eventually (Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ‖e.η v_lim‖ / 2)))
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hη_lim.eventually (Metric.ball_mem_nhds (e.η v_lim) (by positivity : 0 < ‖e.η v_lim‖ / 2)))
      have hun_ge : ∀ n ≥ N, M ≤ un n := fun n hn => by
        by_contra hlt; push_neg at hlt
        have h1 : ‖e.η (un n)‖ < ‖e.η v_lim‖ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hM (un n) hlt.le
        have h2 : ‖e.η (vn n) - e.η v_lim‖ < ‖e.η v_lim‖ / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hN n hn
        rw [hun_eq n] at h1
        have := norm_sub_norm_le (e.η v_lim) (e.η (vn n))
        rw [norm_sub_rev] at this; linarith
      let M' : ℝ := min M v₀
      have hbox : ∀ n : ℕ, un (n + N) ∈ Icc M' (t - δ) := fun n =>
        ⟨(min_le_left _ _).trans (hun_ge (n + N) (Nat.le_add_left N n)),
          (hun_lt (n + N)).le.trans (hvn (n + N)).2.2⟩
      obtain ⟨u_lim, hu_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hbox
      have hφ_v : Tendsto (fun k => vn (φ k + N)) atTop (𝓝 v_lim) :=
        hlim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
      have hu_le_v : u_lim ≤ v_lim :=
        le_of_tendsto_of_tendsto hφ_lim hφ_v (Filter.Eventually.of_forall fun k => (hun_lt (φ k + N)).le)
      have hη_eq : e.η u_lim = e.η v_lim := by
        have h1 : Tendsto (fun k => e.η (un (φ k + N))) atTop (𝓝 (e.η u_lim)) :=
          (hηc u_lim (hu_in.2.trans (by linarith))).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
              (Filter.Eventually.of_forall fun k => (hbox (φ k)).2.trans (by linarith)))
        have h2 : Tendsto (fun k => e.η (vn (φ k + N))) atTop (𝓝 (e.η v_lim)) :=
          hη_lim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
        have heq_f : (fun k => e.η (un (φ k + N))) = (fun k => e.η (vn (φ k + N))) := funext fun k => hun_eq _
        rw [heq_f] at h1
        exact tendsto_nhds_unique h1 h2
      have hu_lt_v : u_lim < v_lim := by
        rcases eq_or_lt_of_le hu_le_v with rfl | hlt
        · exfalso
          have hl1 : Tendsto (fun k => l (un (φ k + N))) atTop (𝓝 (l u_lim)) :=
            (hl_cont u_lim (hu_in.2.trans (by linarith))).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
                (Filter.Eventually.of_forall fun k => (hbox (φ k)).2.trans (by linarith)))
          have hl2 : Tendsto (fun k => l (vn (φ k + N))) atTop (𝓝 (l u_lim)) :=
            (hl_cont u_lim (hu_in.2.trans (by linarith))).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_v
                (Filter.Eventually.of_forall fun k => (hvn (φ k + N)).1.1.le))
          have hnorm : Tendsto (fun k => ‖l (vn (φ k + N)) - l (un (φ k + N))‖) atTop (𝓝 0) := by
            simpa using (hl2.sub hl1).norm
          have hge : ∀ k, 2 * π ≤ ‖l (vn (φ k + N)) - l (un (φ k + N))‖ := fun k =>
            two_pi_le_norm_lift_of_eta_eq hl_inj hl_exp
              ((hun_lt _).le.trans (hvn _).1.1.le) (hvn _).1.1.le (hun_lt _).ne (hun_eq _)
          have := le_of_tendsto' hnorm hge
          linarith [Real.pi_pos]
        · exact hlt
      exact ⟨u_lim, hu_lt_v, hη_eq⟩
    have hcomp_R : IsCompact (R ∩ Icc v₀ (t - δ)) := isCompact_Icc.of_isClosed_subset hR_closed inter_subset_right
    obtain ⟨v, hv, hv_max⟩ := hcomp_R.exists_isGreatest ⟨v₀, hv₀, le_rfl, hδ v₀ hv₀⟩
    have hv_great : IsGreatest R v := ⟨hv.1, fun w hw => by
      by_cases hw0 : v₀ ≤ w
      · exact hv_max ⟨hw, hw0, hδ w hw⟩
      · exact (le_of_not_ge hw0).trans hv.2.1⟩
    -- Now find greatest `u ∈ {r | r < v ∧ e.η r = e.η v}`!
    let S : Set ℝ := {r | r < v ∧ e.η r = e.η v}
    obtain ⟨u₀, hu₀_lt, hu₀_eq⟩ := hv.1.2
    have hS_bdd_below : ∃ M, ∀ r ∈ S, M ≤ r := by
      have hv_ne0 : e.η v ≠ 0 := by rw [← hl_exp v hv.1.1.le]; exact Complex.exp_ne_zero _
      obtain ⟨M, hM⟩ := eventually_atBot.1 ((he t).1.eventually (Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.2 hv_ne0)))
      refine ⟨M, fun r hr => ?_⟩
      by_contra hlt; push_neg at hlt
      have h1 : ‖e.η r‖ < ‖e.η v‖ := by simpa [Metric.mem_ball, dist_zero_right] using hM r hlt.le
      rw [hr.2] at h1; exact lt_irrefl _ h1
    obtain ⟨M, hM⟩ := hS_bdd_below
    obtain ⟨δu, hδupos, hδu⟩ := Metric.continuousWithinAt_iff.1 (hl_cont v hv.1.1.le) (2 * π) (by positivity)
    have hS_sub : S ⊆ Icc M (v - δu) := fun r hr => by
      refine ⟨hM r hr, ?_⟩
      by_contra hgt; push_neg at hgt
      have hdist : dist r v < δu := by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hr.1)]; linarith
      have hlt : ‖l r - l v‖ < 2 * π := by simpa [Complex.dist_eq] using hδu (hr.1.le.trans hv.1.1.le) hdist
      have hge := two_pi_le_norm_lift_of_eta_eq hl_inj hl_exp (hr.1.le.trans hv.1.1.le) hv.1.1.le hr.1.ne hr.2
      rw [norm_sub_rev] at hlt; linarith
    have hS_cl : IsClosed S := by
      have hEq : S = Icc M (v - δu) ∩ e.η ⁻¹' {e.η v} := by
        ext r; constructor
        · intro hr; exact ⟨hS_sub hr, hr.2⟩
        · rintro ⟨hrI, hreq⟩; exact ⟨hrI.2.trans_lt (by linarith), hreq⟩
      rw [hEq]
      exact (hηc.mono (fun r hr => hr.2.trans (by linarith [hv.1.1]))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_cl hS_sub
    obtain ⟨u, hu, hu_max⟩ := hS_comp.exists_isGreatest ⟨u₀, hu₀_lt, hu₀_eq⟩
    exact ⟨v, u, hv_great, hu, hu_max⟩

/-- A closed loop `e.η '' Icc u v` (`u < v`, `e.η u = e.η v`) with nonzero logarithmic winding
separates `0` from `∞`, so `pt 0 ∉ unboundedComp (e.η '' Icc u v)`! -/
theorem zero_notMem_unboundedComp_loop {e : PlaneRay} {t u v : ℝ}
    (he : e.generated) {l : ℝ → ℂ} (hl_cont : ContinuousOn l (Iic t))
    (hl_inj : InjOn l (Iic t)) (hl_exp : ∀ s ≤ t, Complex.exp (l s) = e.η s)
    (huv : u < v) (hvt : v ≤ t) (heq : e.η u = e.η v) :
    pt 0 ∉ unboundedComp (e.η '' Icc u v) := by
  let K : Set ℂ := e.η '' Icc u v
  have hηc : ContinuousOn e.η (Icc u v) := (he t).2.2.1.mono fun s hs => hs.2.trans hvt
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hηc
  have h0K : (0 : ℂ) ∉ K := by
    rintro ⟨s, hs, hs0⟩
    have := hl_exp s (hs.2.trans hvt); rw [hs0] at this; exact Complex.exp_ne_zero _ this
  -- Define winding increment `wind z : ℝ` for any `z ∈ Kᶜ` as `a v - a u` where `a` is a continuous arg of `e.η s - z`!
  have hex_arg : ∀ z ∈ Kᶜ, ∃ a : ℝ → ℝ, ContinuousOn a (Icc u v) ∧
      ∀ s ∈ Icc u v, ArgOf (a s) (e.η s - z) := by
    intro z hz
    have hne : ∀ s ∈ Icc u v, e.η s - z ≠ 0 := fun s hs h0 => hz ⟨s, hs, sub_eq_zero.1 h0⟩
    -- Use `Circle.isCoveringMap_exp.liftPath` on `unit (e.η (u + (v - u) * r) - z)`!
    let γ : unitInterval → ℂ := fun r => e.η (u + (v - u) * (r : ℝ)) - z
    have hγc : Continuous γ := by
      have hmaps : MapsTo (fun r : unitInterval => u + (v - u) * (r : ℝ)) univ (Icc u v) := fun r _ =>
        ⟨by nlinarith [r.2.1, huv], by nlinarith [r.2.2, huv]⟩
      exact (hηc.comp_continuous (by fun_prop) fun r => hmaps (mem_univ r)).sub continuous_const
    have hγne : ∀ r : unitInterval, γ r ≠ 0 := fun r => hne _ ⟨by nlinarith [r.2.1, huv], by nlinarith [r.2.2, huv]⟩
    let cγ : C(unitInterval, Circle) := ⟨fun r => N4_2.unit (γ r),
      continuous_induced_rng.2 <|
        (hγc.div (Complex.continuous_ofReal.comp hγc.norm) fun r => by
          change (‖γ r‖ : ℂ) ≠ 0; exact_mod_cast norm_ne_zero_iff.2 (hγne r)).congr
          fun r => (N4_2.coe_unit (hγne r)).symm⟩
    obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (cγ 0)
    let lift := Circle.isCoveringMap_exp.liftPath cγ a₀ ha₀.symm
    let a : ℝ → ℝ := fun s => lift ⟨max 0 (min 1 ((s - u) / (v - u))),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have hac : ContinuousOn a (Icc u v) := by
      refine lift.continuous.comp_continuousOn ?_
      refine ContinuousOn.subtype_mk ?_ _
      fun_prop
    refine ⟨a, hac, fun s hs => ?_⟩
    have hfrac : (s - u) / (v - u) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 huv).le, (div_le_one (sub_pos.2 huv)).2 (by linarith [hs.2])⟩
    let r : unitInterval := ⟨(s - u) / (v - u), hfrac⟩
    have hcl : max 0 (min 1 ((s - u) / (v - u))) = (s - u) / (v - u) := by
      rw [min_eq_right hfrac.2, max_eq_right hfrac.1]
    have ha_eq : a s = lift r := by dsimp [a, r]; congr 1; exact Subtype.ext hcl
    have hγr : γ r = e.η s - z := by
      dsimp [γ, r]; rw [mul_div_cancel₀ _ (sub_pos.2 huv).ne']; ring_nf
    rw [ha_eq]
    have hlift_eq : Circle.exp (lift r) = N4_2.unit (γ r) :=
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts cγ a₀ ha₀.symm) r
    exact hγr ▸ N27_2.arg_of_exp_unit (hγne r) hlift_eq
  -- `wind z` is independent of the chosen continuous arg `a` (by `arg_lifts_sub_const`),
  -- and locally constant on `Kᶜ`!
  let wind : ℂ → ℝ := fun z =>
    if hz : z ∈ Kᶜ then (Classical.choose (hex_arg z hz)) v - (Classical.choose (hex_arg z hz)) u else 0
  have hwind_eq : ∀ {z : ℂ} (hz : z ∈ Kᶜ) {a : ℝ → ℝ} (hac : ContinuousOn a (Icc u v))
      (haA : ∀ s ∈ Icc u v, ArgOf (a s) (e.η s - z)), wind z = a v - a u := fun {z} hz {a} hac haA => by
    dsimp [wind]; rw [dif_pos hz]
    let b := Classical.choose (hex_arg z hz)
    have hb := Classical.choose_spec (hex_arg z hz)
    have hconst := arg_lifts_sub_const isPreconnected_Icc hb.1 hac
      (fun s hs => ⟨hb.2 s hs, haA s hs⟩) (right_mem_Icc.2 huv.le) (left_mem_Icc.2 huv.le)
    linarith
  have hwind_loc : ∀ z ∈ Kᶜ, ∀ᶠ z' in 𝓝 z, wind z' = wind z := by
    intro z hz
    obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl z hz
    -- On `ball z (δ / 2)`: for every `s ∈ [u, v]`, `δ ≤ ‖e.η s - z‖`, so `‖(z' - z) / (e.η s - z)‖ < 1/2`!
    filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < δ / 2)] with z' hz'
    have hz'K : z' ∈ Kᶜ := hδ (Metric.ball_subset_ball (by linarith) hz')
    let b := Classical.choose (hex_arg z hz)
    have hb := Classical.choose_spec (hex_arg z hz)
    let q : ℝ → ℂ := fun s => (e.η s - z') / (e.η s - z)
    have hq_re : ∀ s ∈ Icc u v, 0 < (q s).re := fun s hs => by
      have hne : e.η s - z ≠ 0 := (hb.2 s hs).1
      have hδle : δ ≤ ‖e.η s - z‖ := by
        by_contra hlt; push_neg at hlt
        exact hδ (show e.η s ∈ Metric.ball z δ by simpa [Metric.mem_ball, Complex.dist_eq] using hlt) ⟨s, hs, rfl⟩
      have h1 : q s = 1 - (z' - z) / (e.η s - z) := by dsimp [q]; field_simp [hne]; ring
      have h2 : ‖(z' - z) / (e.η s - z)‖ < 1 / 2 := by
        rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hne)]
        have hz'd : ‖z' - z‖ < δ / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz'
        linarith
      rw [h1, Complex.sub_re, Complex.one_re]
      linarith [Complex.abs_re_le_norm ((z' - z) / (e.η s - z)), le_abs_self ((z' - z) / (e.η s - z)).re]
    let a' : ℝ → ℝ := fun s => b s + (q s).arg
    have ha'c : ContinuousOn a' (Icc u v) :=
      hb.1.add (Complex.continuousOn_arg.comp
        ((hηc.sub continuousOn_const).div (hηc.sub continuousOn_const) fun s hs => (hb.2 s hs).1)
        fun s hs => Complex.mem_slitPlane_iff.2 (Or.inl (hq_re s hs)))
    have ha'A : ∀ s ∈ Icc u v, ArgOf (a' s) (e.η s - z') := fun s hs => by
      have hne : e.η s - z ≠ 0 := (hb.2 s hs).1
      have hqne : q s ≠ 0 := fun h0 => by have := hq_re s hs; rw [h0] at this; simp at this
      have hmul : (e.η s - z) * q s = e.η s - z' := by dsimp [q]; field_simp [hne]
      simpa only [hmul] using argOf_product (hb.2 s hs) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    rw [hwind_eq hz'K ha'c ha'A, hwind_eq hz hb.1 hb.2]
    have hqv : q v = q u := by dsimp [q]; rw [heq]
    dsimp [a']; rw [hqv]; ring
  -- Compute `wind 0 = (l v - l u).im ≠ 0`!
  have hwind_0 : wind 0 ≠ 0 := by
    have ha_l : ∀ s ∈ Icc u v, ArgOf (l s).im (e.η s - 0) := fun s hs => by
      rw [sub_zero, ← hl_exp s (hs.2.trans hvt)]
      exact argOf_exp_im (l s)
    rw [hwind_eq h0K (Complex.continuous_im.comp_continuousOn (hl_cont.mono fun s hs => hs.2.trans hvt)) ha_l]
    have hsep := two_pi_le_norm_lift_of_eta_eq hl_inj hl_exp (huv.le.trans hvt) hvt huv.ne heq
    have hexp : Complex.exp (l v) = Complex.exp (l u) := by rw [hl_exp v hvt, hl_exp u (huv.le.trans hvt), heq]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have hre : (l v).re = (l u).re := by have := congrArg Complex.re hk; simp at this; exact this
    intro him0
    have hl_eq : l v = l u := Complex.ext hre (sub_eq_zero.1 him0)
    rw [hl_eq, sub_self, norm_zero] at hsep; linarith [Real.pi_pos]
  -- Compute `wind R_big = 0` for `R_big` huge!
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  let z_big : ℂ := ((max R 1 + 2 : ℝ) : ℂ)
  have hz_big_norm : max R 1 + 2 = ‖z_big‖ := by
    dsimp [z_big]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz_big_compl : z_big ∈ Kᶜ := fun h => by
    have h1 := hR h; rw [mem_closedBall, dist_zero_right, ← hz_big_norm] at h1
    linarith [le_max_left R 1]
  have hwind_big : wind z_big = 0 := by
    let q : ℝ → ℂ := fun s => 1 - e.η s / z_big
    have hz0 : z_big ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_big_norm; linarith [le_max_right R 1]
    have hq_re : ∀ s ∈ Icc u v, 0 < (q s).re := fun s hs => by
      have h1 : ‖e.η s‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR ⟨s, hs, rfl⟩
      have h2 : ‖e.η s / z_big‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 hz0), ← hz_big_norm]; linarith [le_max_left R 1]
      dsimp [q]; rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.abs_re_le_norm (e.η s / z_big), le_abs_self (e.η s / z_big).re]
    let a : ℝ → ℝ := fun s => (-z_big).arg + (q s).arg
    have hac : ContinuousOn a (Icc u v) :=
      continuousOn_const.add (Complex.continuousOn_arg.comp
        (continuousOn_const.sub (hηc.div_const z_big))
        fun s hs => Complex.mem_slitPlane_iff.2 (Or.inl (hq_re s hs)))
    have haA : ∀ s ∈ Icc u v, ArgOf (a s) (e.η s - z_big) := fun s hs => by
      have hqne : q s ≠ 0 := fun h0 => by have := hq_re s hs; rw [h0] at this; simp at this
      have hmul : (-z_big) * q s = e.η s - z_big := by dsimp [q]; field_simp [hz0]; ring
      simpa only [hmul] using argOf_product ⟨neg_ne_zero.2 hz0, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    rw [hwind_eq hz_big_compl hac haA]
    dsimp [a, q]; rw [heq]; ring
  -- Now suppose `pt 0 ∈ unboundedComp K`! Extend `wind` to `Sph` by `windSph pole := 0`, `windSph (pt z) := wind z`
  -- on the ALREADY-CONNECTED set `unboundedComp K`: `windSph` is locally constant, contradicting `wind 0 ≠ 0 = windSph pole`!
  intro h0_unb
  let windSph : Sph → ℝ := fun x => x.elim 0 wind
  have hS0 : IsOpen ({x ∈ (pt '' K)ᶜ | windSph x = 0}) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxK, hx0⟩
    induction x using OnePoint.rec with
    | infty =>
      have hball_cl : IsClosed (pt '' closedBall (0 : ℂ) (max R 1 + 1)) :=
        ((isCompact_closedBall (0 : ℂ) (max R 1 + 1)).image OnePoint.continuous_coe).isClosed
      refine Filter.mem_of_superset (hball_cl.isOpen_compl.mem_nhds (fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h)) ?_
      intro y hy
      induction y using OnePoint.rec with
      | infty => exact ⟨fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h, rfl⟩
      | coe w =>
        have hwn : max R 1 + 1 < ‖w‖ := by
          by_contra hle; push_neg at hle
          exact hy ⟨w, by rw [mem_closedBall, dist_zero_right]; exact hle, rfl⟩
        have hwK : w ∈ Kᶜ := fun hw => by
          have := hR hw; rw [mem_closedBall, dist_zero_right] at this; linarith [le_max_left R 1]
        refine ⟨fun ⟨w', hw', heq'⟩ => hwK (OnePoint.coe_injective heq' ▸ hw'), ?_⟩
        -- Same 5-line `1 - e.η s / w` computation gives `wind w = 0`!
        let q : ℝ → ℂ := fun s => 1 - e.η s / w
        have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith [le_max_right R 1])
        have hq_re : ∀ s ∈ Icc u v, 0 < (q s).re := fun s hs => by
          have h1 : ‖e.η s‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR ⟨s, hs, rfl⟩
          have h2 : ‖e.η s / w‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hw0)]; linarith [le_max_left R 1]
          dsimp [q]; rw [Complex.sub_re, Complex.one_re]
          linarith [Complex.abs_re_le_norm (e.η s / w), le_abs_self (e.η s / w).re]
        let a : ℝ → ℝ := fun s => (-w).arg + (q s).arg
        have hac : ContinuousOn a (Icc u v) :=
          continuousOn_const.add (Complex.continuousOn_arg.comp
            (continuousOn_const.sub (hηc.div_const w))
            fun s hs => Complex.mem_slitPlane_iff.2 (Or.inl (hq_re s hs)))
        have haA : ∀ s ∈ Icc u v, ArgOf (a s) (e.η s - w) := fun s hs => by
          have hqne : q s ≠ 0 := fun h0 => by have := hq_re s hs; rw [h0] at this; simp at this
          have hmul : (-w) * q s = e.η s - w := by dsimp [q]; field_simp [hw0]; ring
          simpa only [hmul] using argOf_product ⟨neg_ne_zero.2 hw0, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
            ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        show wind w = 0
        rw [hwind_eq hwK hac haA]; dsimp [a, q]; rw [heq]; ring
    | coe z =>
      have hzK : z ∈ Kᶜ := fun h => hxK ⟨z, h, rfl⟩
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1
        ((hKc.isClosed.isOpen_compl.mem_nhds hzK).and (hwind_loc z hzK))
      refine Filter.mem_of_superset ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds
        ⟨z, Metric.mem_ball_self hδpos, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      have h := hδ hw
      exact ⟨fun ⟨w', hw', heq'⟩ => h.1 (OnePoint.coe_injective heq' ▸ hw'), h.2.trans hx0⟩
  have hSne : IsOpen ({x ∈ (pt '' K)ᶜ | windSph x ≠ 0}) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxK, hxne⟩
    induction x using OnePoint.rec with
    | infty => exact (hxne rfl).elim
    | coe z =>
      have hzK : z ∈ Kᶜ := fun h => hxK ⟨z, h, rfl⟩
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1
        ((hKc.isClosed.isOpen_compl.mem_nhds hzK).and (hwind_loc z hzK))
      refine Filter.mem_of_superset ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds
        ⟨z, Metric.mem_ball_self hδpos, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      have h := hδ hw
      exact ⟨fun ⟨w', hw', heq'⟩ => h.1 (OnePoint.coe_injective heq' ▸ hw'), fun h0 => hxne (h.2.symm.trans h0)⟩
  have hsub := isPreconnected_connectedComponentIn.subset_left_of_subset_union hS0 hSne
    (Set.disjoint_left.2 fun x h1 h2 => h2.2 h1.2)
    (fun x hx => by
      have hxK := connectedComponentIn_subset (pt '' K)ᶜ pole hx
      by_cases h : windSph x = 0
      · exact Or.inl ⟨hxK, h⟩
      · exact Or.inr ⟨hxK, h⟩)
    ⟨pole, mem_connectedComponentIn (fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h),
      ⟨fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h, rfl⟩⟩
  exact hwind_0 (hsub h0_unb).2

/-! ### Part 2: Covering-space reparametrization & `Curve.ofFun` equality -/

/-- Monotone continuous reparametrization lemma: if `F, G : ℝ → Sph` factor through a continuous
injective map `H : ℝ → ℂ` on `[a, b]` (`a < b`) via continuous `f, g : [0, 1] → [a, b]` with
`g` injective on `[0, 1]`, `g 0 = a`, `g 1 = b`, and `f u = a + (b - a) * u`, then
`Curve.ofFun (H_sph ∘ g) = Curve.ofFun (H_sph ∘ f)`! -/
theorem curve_ofFun_eq_of_cover_arc {H : ℝ → ℂ} {P : ℂ → Sph} {a b : ℝ} (hab : a < b)
    (hHc : ContinuousOn H (Icc a b)) (hHi : InjOn H (Icc a b))
    (hPc : ContinuousOn P (H '' Icc a b))
    {G : ℝ → ℂ} (hGc : ContinuousOn G (Icc 0 1)) (hGi : InjOn G (Icc 0 1))
    (hGmaps : MapsTo G (Icc 0 1) (H '' Icc a b)) (hG0 : G 0 = H a) (hG1 : G 1 = H b) :
    Curve.ofFun (fun u => P (G u)) = Curve.ofFun (fun u => P (H (a + (b - a) * u))) := by
  let q : ℝ → ℝ := fun u => Classical.epsilon fun s => s ∈ Icc a b ∧ H s = G u
  have hq_spec : ∀ u ∈ Icc (0 : ℝ) 1, q u ∈ Icc a b ∧ H (q u) = G u := fun u hu =>
    Classical.epsilon_spec (hGmaps hu)
  have hq0 : q 0 = a := hHi (hq_spec 0 ⟨le_rfl, zero_le_one⟩).1 (left_mem_Icc.2 hab.le)
    ((hq_spec 0 ⟨le_rfl, zero_le_one⟩).2.trans hG0)
  have hq1 : q 1 = b := hHi (hq_spec 1 ⟨zero_le_one, le_rfl⟩).1 (right_mem_Icc.2 hab.le)
    ((hq_spec 1 ⟨zero_le_one, le_rfl⟩).2.trans hG1)
  have hq_inj : InjOn q (Icc 0 1) := fun u hu v hv heq =>
    hGi hu hv ((hq_spec u hu).2.symm.trans ((congrArg H heq).trans (hq_spec v hv).2))
  -- Continuity of `q` on `Icc 0 1` by compactness of `Icc a b`!
  have hq_cont : ContinuousOn q (Icc 0 1) := by
    intro u hu
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    have hfreq : ∀ n : ℕ, ∃ v ∈ Icc (0 : ℝ) 1, dist v u < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (q v) (q u) := by
      intro n
      by_contra hall
      push_neg at hall
      apply hnot
      exact Metric.mem_nhdsWithin_iff.2 ⟨1 / ((n : ℝ) + 1), by positivity, fun v ⟨hvB, hvI⟩ => hall v hvI hvB⟩
    choose vn hvnI hvnD hvnε using hfreq
    have hvn_lim : Tendsto vn atTop (𝓝 u) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine eventually_atTop.2 ⟨N, fun n hn => (hvnD n).trans ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / η < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hn))
      have := (div_lt_iff₀ hη).1 h1; linarith
    obtain ⟨s, hsI, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => (hq_spec (vn n) (hvnI n)).1)
    have hH1 : Tendsto (fun k => H (q (vn (φ k)))) atTop (𝓝 (H s)) :=
      (hHc s hsI).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Filter.Eventually.of_forall fun k => (hq_spec _ (hvnI _)).1))
    have hH2 : Tendsto (fun k => G (vn (φ k))) atTop (𝓝 (G u)) :=
      (hGc u hu).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hvn_lim.comp hφ_mono.tendsto_atTop) (Filter.Eventually.of_forall fun k => hvnI _))
    have hEq_f : (fun k => H (q (vn (φ k)))) = (fun k => G (vn (φ k))) := funext fun k => (hq_spec _ (hvnI _)).2
    rw [hEq_f] at hH1
    have hHs : H s = H (q u) := (tendsto_nhds_unique hH1 hH2).trans (hq_spec u hu).2.symm
    have hsq : s = q u := hHi hsI (hq_spec u hu).1 hHs
    have hdist_lim : Tendsto (fun k => dist (q (vn (φ k))) (q u)) atTop (𝓝 0) := by
      simpa [hsq] using (hφ_lim.dist tendsto_const_nhds)
    have hle : ε ≤ 0 := le_of_tendsto' hdist_lim fun k => hvnε (φ k)
    linarith
  -- Strict monotonicity of continuous injection `q` on `Icc 0 1` with `q 0 = a < b = q 1`!
  have hq_mono : MonotoneOn q (Icc 0 1) := by
    have hstrict := hq_cont.strictMonoOn_of_injOn_Icc' zero_le_one hq_inj
    rcases hstrict with hm | hm
    · exact hm.monotoneOn
    · exfalso
      have := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
      rw [hq0, hq1] at this; linarith
  -- Rescale `φ u := (q u - a) / (b - a)` into `Icc 0 1` and apply `CurvePartClock.ofFun_comp`!
  let φ : ℝ → ℝ := fun u => (q u - a) / (b - a)
  have hφ_maps : ∀ u ∈ unitInterval, φ u ∈ unitInterval := fun u hu =>
    ⟨div_nonneg (sub_nonneg.2 (hq_spec u hu).1.1) (sub_pos.2 hab).le,
      (div_le_one (sub_pos.2 hab)).2 (by linarith [(hq_spec u hu).1.2])⟩
  have hφ_cont : ContinuousOn φ unitInterval := (hq_cont.sub continuousOn_const).div_const _
  have hφ_mono : MonotoneOn φ unitInterval := fun u hu v hv huv =>
    div_le_div_of_nonneg_right (sub_le_sub_right (hq_mono hu hv huv) a) (sub_pos.2 hab).le
  have hφ0 : φ 0 = 0 := by simp [φ, hq0]
  have hφ1 : φ 1 = 1 := by simp [φ, hq1, div_self (sub_pos.2 hab).ne']
  let F : ℝ → Sph := fun u => P (H (a + (b - a) * u))
  have hFc : ContinuousOn F unitInterval :=
    hPc.comp (hHc.comp (by fun_prop) fun u hu => ⟨by nlinarith [hu.1, hab], by nlinarith [hu.2, hab]⟩)
      fun u hu => ⟨a + (b - a) * u, ⟨by nlinarith [hu.1, hab], by nlinarith [hu.2, hab]⟩, rfl⟩
  have hcongr : Curve.ofFun (fun u => P (G u)) = Curve.ofFun (F ∘ φ) := by
    apply N1_2.ofFun_congr
    intro u hu
    change P (G u) = P (H (a + (b - a) * ((q u - a) / (b - a))))
    rw [mul_div_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel, (hq_spec u hu).2]
  exact hcongr.trans (N5_2.ofFun_comp hFc hφ_maps hφ_cont hφ_mono hφ0 hφ1)

/-- Helper: relation between `e.inv t`, `e.inv a`, and `radialCoverInv (e.inward a).W r`! -/
theorem inv_cpt_eq_coverInv {e : PlaneRay} (he : e.generated) {a t : ℝ} (hat : a < t) (θ : ℝ) :
    let W := (e.inward a).W
    let r : ℝ≥0 := (t - a).toNNReal
    e.inv t (cpt θ) = e.inv a (pt (Complex.exp (Complex.I * radialCoverInv W r θ))) := by
  intro W r
  have hU : Continuous e.U := N24_5.continuous_U_of_generated he
  have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hsr : a + (r : ℝ) = t := by dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; ring
  have hstep := ((he t).2.2.2 a hat.le).2.2.2 r (by rw [hsr])
  have h1 : e.inv t (cpt θ) = e.inv a (pt (radialInv W r (cis θ))) := by
    have hcl : cis θ ∈ closure D := RadSew.mem_closure_D_cis θ
    have := hstep.2.2 (cis θ) hcl
    simpa only [hsr, cpt, PlaneRay.inward] using this
  have h2 := (radialCoverInv_spec hW hstep.1).2.2.2.2.2.1 (θ : ℂ) (by simp)
  rw [show Complex.exp (Complex.I * (θ : ℂ)) = cis θ by unfold cis; rw [mul_comm]] at h2
  rw [h1, h2]

/-- Helper: `e.inv a (pt (exp (I * (radialCoverTip W q + 2π j)))) = pt (e.η (a + q))`! -/
theorem inv_coverTip_shift {e : PlaneRay} (he : e.generated) {a t : ℝ} (hat : a < t)
    {q : ℝ≥0} (hq : q ≤ (t - a).toNNReal) (j : ℤ) :
    let W := (e.inward a).W
    e.inv a (pt (Complex.exp (Complex.I * (radialCoverTip W q + (2 * π * (j : ℝ) : ℝ))))) =
      pt (e.η (a + q)) := by
  intro W
  have hU : Continuous e.U := N24_5.continuous_U_of_generated he
  have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hsr : a + (q : ℝ) ≤ t := by
    have h1 : (q : ℝ) ≤ t - a := (NNReal.coe_le_coe.2 hq).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le))
    linarith
  have hstep := ((he t).2.2.2 a hat.le).2.2.2 q hsr
  have hexp_per : Complex.exp (Complex.I * (radialCoverTip W q + (2 * π * (j : ℝ) : ℝ))) =
      Complex.exp (Complex.I * radialCoverTip W q) := by
    rw [mul_add, Complex.exp_add]
    have hper : Complex.exp (Complex.I * ((2 * π * (j : ℝ) : ℝ) : ℂ)) = 1 := by
      push_cast
      rw [show Complex.I * (2 * ↑π * (j : ℂ)) = (j : ℂ) * (2 * ↑π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [hper, mul_one]
  rw [hexp_per, radialCoverTip_exp hW hstep.1]
  exact hstep.2.1

/-- Helper: `liftedDriver W r 0` matches `e.w t` mod `2π`! -/
theorem cis_liftedDriver_eq_cis_w {e : PlaneRay} (a t : ℝ) (hat : a < t) (j : ℤ) :
    let W := (e.inward a).W
    let r : ℝ≥0 := (t - a).toNNReal
    cis (liftedDriver W r j) = cis (e.w t) := by
  intro W r
  have hsr : a + (r : ℝ) = t := by dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; ring
  have h1 : cis (liftedDriver W r j) = cis (W r) := by
    unfold liftedDriver cis; push_cast
    rw [add_mul, Complex.exp_add,
      show (2 * ↑π * (j : ℂ)) * Complex.I = (j : ℂ) * (2 * ↑π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1]
  dsimp [W, PlaneRay.inward, PlaneRay.w]
  rw [hsr]
  have hf_a : cis (fracTurn (e.U a)) = cis (e.U a) := N24_5Scale.cis_fracTurn (e.U a)
  have hf_t : cis (fracTurn (e.U t)) = cis (e.U t) := N24_5Scale.cis_fracTurn (e.U t)
  have hneg : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by unfold cis; push_cast; rw [neg_mul, Complex.exp_neg]
  have hadd : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => by unfold cis; push_cast; rw [add_mul, Complex.exp_add]
  have hsub : ∀ x y : ℝ, cis (x - y) = cis x * (cis y)⁻¹ := fun x y => by rw [sub_eq_add_neg, hadd, hneg]
  rw [hsub, hneg, hf_a, hsub, mul_inv, inv_inv, hneg, hf_t]
  have hne : cis (e.U a) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hne]

/-- Helper: `cis (liftedForce W g r j) = cis (e.v t)`! -/
theorem cis_liftedForce_eq_cis_v {e : PlaneRay} (a t : ℝ) (hat : a < t) (j : ℤ) :
    let W := (e.inward a).W
    let g : Angle := fun q => 2 * π - e.X (a + q)
    let r : ℝ≥0 := (t - a).toNNReal
    cis (liftedForce W g r j) = cis (e.v t) := by
  intro W g r
  have hsr : a + (r : ℝ) = t := by dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; ring
  unfold liftedForce PlaneRay.v
  have hadd : ∀ x y : ℝ, cis (x + y) = cis x * cis y := fun x y => by unfold cis; push_cast; rw [add_mul, Complex.exp_add]
  have hsub : ∀ x y : ℝ, cis (x - y) = cis x * (cis y)⁻¹ := fun x y => by
    rw [sub_eq_add_neg, hadd]; congr 1; unfold cis; push_cast; rw [neg_mul, Complex.exp_neg]
  rw [hadd, cis_liftedDriver_eq_cis_w a t hat j, hsub]
  dsimp [g]; rw [hsr, hsub]
  have h2pi : cis (2 * π) = 1 := by unfold cis; push_cast; exact Complex.exp_two_pi_mul_I
  rw [h2pi, one_mul]

/-- Helper: `e.inv t (cpt θ)` is NOT constant on any nondegenerate circle arc! -/
theorem not_const_inv_on_arc {e : PlaneRay} (he : e.generated) (t : ℝ)
    {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) {p : Sph}
    (hconst : ∀ θ ∈ Icc θ₁ θ₂, e.inv t (cpt θ) = p) : False := by
  have hf := (N24_5Ray.atTip_of_generated he t).1
  -- Reduce to `θ₂ - θ₁ < 2 * π` by replacing `θ₂` with `min θ₂ (θ₁ + π)`
  let θ₂' : ℝ := min θ₂ (θ₁ + π)
  have h12' : θ₁ < θ₂' := lt_min h12 (by linarith [Real.pi_pos])
  have hlt2pi : θ₂' - θ₁ < 2 * π := by linarith [min_le_right θ₂ (θ₁ + π), Real.pi_pos]
  let θ₀ : ℝ := (θ₁ + θ₂') / 2
  have hθ₀_oo : θ₀ ∈ Ioo θ₁ θ₂' := ⟨by linarith, by linarith⟩
  -- Pull back `invert ∘ e.inv t` to `H` via `m z := (-cis θ₀) * cayley z` (Wait: `e.inv t (pt 0) = pole` so `invert ∘ e.inv t` maps `0 ↦ pt 0` and stays finite on `D \ {0}`? Even better: `e.inv t` maps `D \ {0}` into `pt '' ℂ` and `invert ∘ e.inv t` maps ALL of `D` into `pt '' (ℂ \ {0} ∪ {0})` — wait: `e.inv t` omits `pt 0` since `0 ∈ e.trace t`!).
  -- Apply `QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo` to `invert ∘ e.inv t ∘ pt ∘ m` (when `p ≠ pt 0`) or `e.inv t ∘ pt ∘ m` (when `p = pt 0`)!
  let m : ℂ → ℂ := fun z => (-cis θ₀) * QuantumZipper.CA.cayley z
  have hm0 : m 0 = cis θ₀ := by simp [m, QuantumZipper.CA.cayley]
  have hm_real : ∀ s : ℝ, m s ∈ circle := fun s => by
    rw [circle, mem_sphere_zero_iff_norm]; dsimp [m]
    rw [norm_mul, norm_neg, norm_cis, N4_5.norm_cayley_ofReal, one_mul]
  -- Pick `r₀ > 0` so `s ∈ (-r₀, r₀) → m s ∈ cis '' Ioo θ₁ θ₂'`!
  have hopen_arc : IsOpen {z : ℂ | ‖z - cis θ₀‖ < ‖cis θ₁ - cis θ₀‖} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hne10 : cis θ₁ ≠ cis θ₀ := fun h => by
    have hlen : θ₀ - θ₁ ∈ Ioo (0 : ℝ) (2 * π) := ⟨by linarith [hθ₀_oo.1], by linarith⟩
    have hmul : cis (θ₀ - θ₁) = 1 := by
      unfold cis at h ⊢; push_cast; rw [sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
    have := Complex.exp_eq_one_iff.1 hmul
    obtain ⟨k, hk⟩ := this
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add, Complex.intCast_re, Complex.intCast_im] at him
    have hk0 : k = 0 := by
      by_contra hkn
      rcases lt_or_gt_of_ne hkn with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos, hlen.1]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
        nlinarith [Real.pi_pos, hlen.2]
    subst hk0; simp at him; linarith [hlen.1]
  -- Map `Ioo θ₁ θ₂'` via `cis` onto an open neighborhood of `cis θ₀` in `circle`!
  have hex_eps : ∃ ε > 0, ∀ z ∈ circle, dist z (cis θ₀) < ε → z ∈ cis '' Icc θ₁ θ₂' := by
    let K_rest : Set ℂ := cis '' Icc θ₂' (θ₁ + 2 * π)
    have hKc : IsCompact K_rest := isCompact_Icc.image (by unfold cis; fun_prop)
    have hnot : cis θ₀ ∉ K_rest := by
      rintro ⟨φ, hφ, hφeq⟩
      have hdiff : φ - θ₀ ∈ Ioo (0 : ℝ) (2 * π) := ⟨by linarith [hθ₀_oo.2, hφ.1], by linarith [hθ₀_oo.1, hφ.2]⟩
      have hmul : cis (φ - θ₀) = 1 := by
        unfold cis at hφeq ⊢; push_cast; rw [sub_mul, Complex.exp_sub, hφeq, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hmul
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_add, Complex.intCast_re, Complex.intCast_im] at him
      have : k = 0 := by
        by_contra hkn
        rcases lt_or_gt_of_ne hkn with hlt | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [Real.pi_pos, hdiff.1]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
          nlinarith [Real.pi_pos, hdiff.2]
      subst this; simp at him; linarith [hdiff.1]
    obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl (cis θ₀) hnot
    refine ⟨ε, hεpos, fun z hz hzd => ?_⟩
    -- Every `z ∈ circle` has `z = cis φ` for some `φ ∈ Ico θ₁ (θ₁ + 2*π)`!
    let φ : ℝ := θ₁ + toIcoMod Real.two_pi_pos 0 (Complex.arg z - θ₁)
    have hφ_in : φ ∈ Ico θ₁ (θ₁ + 2 * π) := by
      have h := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg z - θ₁)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hφ_cis : cis φ = z := by
      have hmod := toIcoMod_sub_self Real.two_pi_pos 0 (Complex.arg z - θ₁)
      obtain ⟨k, hk⟩ := hmod
      have hφ_eq : φ = Complex.arg z + k * (2 * π) := by dsimp [φ]; linarith
      rw [hφ_eq]; unfold cis; push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz1, ofReal_one, one_mul] at this
    by_cases hle : φ ≤ θ₂'
    · exact ⟨φ, ⟨hφ_in.1, hle⟩, hφ_cis⟩
    · exfalso; exact hε hzd ⟨φ, ⟨le_of_not_ge hle, hφ_in.2.le⟩, hφ_cis⟩
  obtain ⟨ε, hεpos, hε⟩ := hex_eps
  have hm_at0 : ContinuousAt m 0 :=
    continuousAt_const.mul (QuantumZipper.CA.differentiableAt_cayley (by simp)).continuousAt
  obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.mem_nhds_iff.1 (hm_at0.preimage_mem_nhds (Metric.ball_mem_nhds (cis θ₀) hεpos))
  -- Apply `QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo` to `F z := value (g (pt (m z)))` where `g := e.inv t` (if `p ≠ pole`)
  -- or `g := invert ∘ e.inv t` (if `p = pole`, impossible anyway since `p ∈ pt '' e.trace t`, so `p ≠ pole`!)!
  have hp_ne_pole : p ≠ pole := by
    have hmem : e.inv t (cpt θ₀) ∈ frontier (e.domain t) :=
      ArcNonconstancy.mapsTo_frontier hf.1 ⟨cis θ₀, mem_sphere_zero_iff_norm.2 (norm_cis _), rfl⟩
    rw [hconst θ₀ ⟨hθ₀_oo.1.le, hθ₀_oo.2.le.trans (min_le_left _ _)⟩] at hmem
    intro hp; rw [hp] at hmem
    exact (hf.1.1.2.1.1.frontier_eq ▸ hmem).2 (mem_connectedComponentIn (fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h))
  obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp_ne_pole
  have hcl_disc : ∀ w ∈ closedBall (0 : ℂ) 1, pt w ∈ closure disc := fun w hw => by
    have : w ∈ closure D := by rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hw
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, this, rfl⟩
  have hm_H : MapsTo m H D := fun z hz =>
    N4_5.mul_mem_ball (by rw [norm_neg, norm_cis]) (QuantumZipper.CA.cayley_mem_ball hz)
  have hm_Hbar : MapsTo m QuantumZipper.Hbar (closedBall 0 1) := fun z hz =>
    N4_5.mul_mem_closedBall (by rw [norm_neg, norm_cis]) (QuantumZipper.CA.bijOn_cayley_Hbar.mapsTo hz).1
  have hm_cont : ContinuousOn m QuantumZipper.Hbar := fun z hz =>
    (continuousAt_const.mul (QuantumZipper.CA.differentiableAt_cayley
      (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz)).continuousAt).continuousWithinAt
  have hm_diff : DifferentiableOn ℂ m H := fun z hz =>
    ((QuantumZipper.CA.differentiableAt_cayley
      (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz))).const_mul (-cis θ₀)).differentiableWithinAt
  have hgm_cont : ContinuousOn (fun z => e.inv t (pt (m z))) QuantumZipper.Hbar :=
    hf.1.2.comp (OnePoint.continuous_coe.comp_continuousOn hm_cont) fun z hz => hcl_disc _ (hm_Hbar hz)
  have hgm0 : e.inv t (pt (m 0)) = pt c := by
    rw [hm0]; exact hconst θ₀ ⟨hθ₀_oo.1.le, hθ₀_oo.2.le.trans (min_le_left _ _)⟩
  have hopen_fin : IsOpen ({y : Sph | y ≠ pole}) := isClosed_singleton.isOpen_compl
  obtain ⟨r₂, hr₂pos, hr₂⟩ := Metric.mem_nhdsWithin_iff.1
    ((hgm_cont 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)).preimage_mem_nhdsWithin
      (hopen_fin.mem_nhds (by rw [hgm0]; exact OnePoint.coe_ne_infty c)))
  let r₀ : ℝ := min r₁ r₂
  have hr₀pos : 0 < r₀ := lt_min hr₁pos hr₂pos
  let F : ℂ → ℂ := fun z => value (e.inv t (pt (m z))) - c
  have hFd : DifferentiableOn ℂ F (H ∩ Metric.ball 0 r₀) := fun z ⟨hzH, hzB⟩ => by
    have hfin : e.inv t (pt (m z)) ≠ pole := hr₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hzB, le_of_lt hzH⟩
    have hd := hf.1.1.2.2.2.2 (m z) ⟨m z, hm_H hzH, rfl⟩ hfin
    exact ((hd.comp z (hm_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH))).sub_const c).differentiableWithinAt
  have hFc : ContinuousOn F (QuantumZipper.Hbar ∩ Metric.ball 0 r₀) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    intro z ⟨hzH, hzB⟩
    have hfin : e.inv t (pt (m z)) ≠ pole := hr₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hzB, hzH⟩
    exact (N30_1Approach.continuousAt_value hfin).comp_continuousWithinAt ((hgm_cont z hzH).mono inter_subset_left)
  have hF0 : ∀ s : ℝ, (s : ℂ) ∈ Metric.ball (0 : ℂ) r₀ → F s = 0 := fun s hs => by
    have hm_b : dist (m s) (cis θ₀) < ε := Metric.mem_ball.1 (hr₁ (Metric.ball_subset_ball (min_le_left _ _) hs))
    obtain ⟨φ, hφ, hφeq⟩ := hε (m s) (hm_real s) hm_b
    dsimp [F]; rw [← hφeq, show pt (cis φ) = cpt φ from rfl, hconst φ ⟨hφ.1, hφ.2.trans (min_le_left _ _)⟩]
    change c - c = 0; ring
  have hFreal : ∀ z ∈ Metric.ball (0 : ℂ) r₀, z.im = 0 → (F z).im = 0 := fun z hz hzim => by
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    rw [hzr] at hz ⊢; rw [hF0 z.re hz, Complex.zero_im]
  have hall := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo (x := 0) (r := r₀) hFd hFc hFreal
    (a := -(r₀ / 2)) (b := r₀ / 2) (by linarith) (c := 0) (fun s hs => by
      have hsb : (s : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      exact ⟨hsb, hF0 s hsb⟩)
  let z₁ : ℂ := ((r₀ / 3 : ℝ) : ℂ) * Complex.I
  let z₂ : ℂ := ((r₀ / 4 : ℝ) : ℂ) * Complex.I
  have hz₁ : z₁ ∈ H ∩ Metric.ball 0 r₀ := ⟨by simp [z₁]; positivity, by
    rw [Metric.mem_ball, dist_zero_right]; simp [z₁, abs_of_pos hr₀pos]; linarith⟩
  have hz₂ : z₂ ∈ H ∩ Metric.ball 0 r₀ := ⟨by simp [z₂]; positivity, by
    rw [Metric.mem_ball, dist_zero_right]; simp [z₂, abs_of_pos hr₀pos]; linarith⟩
  have h1 := hall z₁ ⟨le_of_lt hz₁.1, hz₁.2⟩
  have h2 := hall z₂ ⟨le_of_lt hz₂.1, hz₂.2⟩
  have hfin1 : e.inv t (pt (m z₁)) ≠ pole := hr₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hz₁.2, le_of_lt hz₁.1⟩
  have hfin2 : e.inv t (pt (m z₂)) ≠ pole := hr₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hz₂.2, le_of_lt hz₂.1⟩
  have heq_inv : e.inv t (pt (m z₁)) = e.inv t (pt (m z₂)) := by
    obtain ⟨w₁, hw₁⟩ := OnePoint.ne_infty_iff_exists.1 hfin1
    obtain ⟨w₂, hw₂⟩ := OnePoint.ne_infty_iff_exists.1 hfin2
    rw [← hw₁, ← hw₂] at h1 h2 ⊢
    dsimp [F] at h1 h2
    exact congrArg pt (by linear_combination h1 - h2)
  have hm12 := OnePoint.coe_injective (hf.1.1.2.2.1.injOn ⟨m z₁, hm_H hz₁.1, rfl⟩ ⟨m z₂, hm_H hz₂.1, rfl⟩ heq_inv)
  have hne_c : -cis θ₀ ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hz12 := QuantumZipper.CA.bijOn_cayley_Hbar.injOn (le_of_lt hz₁.1) (le_of_lt hz₂.1) (mul_left_cancel₀ hne_c hm12)
  have := congrArg Complex.im hz12; simp [z₁, z₂] at this; linarith

/-! ### Part 3: Case 1 (`R = ∅`) and Case 2 (`R.Nonempty`) → `BanksAt e t` -/

/-- **Main Deterministic Theorem (`banksAt_of_periodicFrontiers`)**:
Any generated `e : PlaneRay` with continuous `e.X`, simple lift `l` on `Iic t`, `FreshTip e t`,
`e.X t ∈ Ioo 0 fullTurn`, and `PeriodicFrontier` at every earlier rational cut `a < t` satisfies `BanksAt e t`! -/
theorem banksAt_of_periodicFrontiers {e : PlaneRay} {t : ℝ}
    (he : e.generated) (hXc : Continuous e.X)
    {l : ℝ → ℂ} (hl_cont : ContinuousOn l (Iic t)) (hl_inj : InjOn l (Iic t))
    (hl_exp : ∀ s ≤ t, Complex.exp (l s) = e.η s)
    (hfresh : FreshTip e t) (hX : e.X t ∈ Ioo (0 : ℝ) fullTurn)
    (hPF : ∀ a : ℚ, (a : ℝ) < t →
      PeriodicFrontier (e.inward a).W (fun r => 2 * π - e.X ((a : ℝ) + r)) (t - a).toNNReal) :
    BanksAt e t := by
  have hU : Continuous e.U := N24_5.continuous_U_of_generated he
  have hηc : Continuous e.η := N24_5.continuous_η_of_generated he
  refine ⟨hX, ?_⟩
  rcases R_empty_or_greatest he hl_cont hl_inj hl_exp hfresh with hR_empty | ⟨v, u, hv_great, hu_great⟩
  · -- === CASE 1: `R = ∅` (`e.η` is injective on `Iic t`, `outerArc e t s = e.prefixTo t`) ===
    left
    refine ⟨hR_empty, ?_⟩
    have hη_inj : InjOn e.η (Iic t) := by
      intro s₁ hs₁ s₂ hs₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases eq_or_lt_of_le hs₂ with rfl | hs₂lt
        · exact hfresh.2 ⟨s₁, hlt, heq⟩
        · exact Set.eq_empty_iff_forall_notMem.1 hR_empty s₂ ⟨hs₂lt, s₁, hlt, heq⟩
      · rcases eq_or_lt_of_le hs₁ with rfl | hs₁lt
        · exact hfresh.2 ⟨s₂, hgt, heq.symm⟩
        · exact Set.eq_empty_iff_forall_notMem.1 hR_empty s₁ ⟨hs₁lt, s₂, hgt, heq.symm⟩
    -- For ANY rational `a < t`: `liftedStrand W r 0 ∩ liftedStrand W r 1 = ∅` (since `R = ∅`!),
    -- so `radialCoverInv W r (liftedForce W g r 0) ∈ liftedBase W 0`, hence `e.inv t (cpt (e.v t)) ∈ pt '' e.trace a`!
    have hforce_zero : e.inv t (cpt (e.v t)) = pt 0 := by
      have hmem_all : ∀ a : ℚ, (a : ℝ) < t → e.inv t (cpt (e.v t)) ∈ pt '' e.trace a := by
        intro a hat
        let W := (e.inward a).W
        let g : Angle := fun q => 2 * π - e.X ((a : ℝ) + q)
        let r : ℝ≥0 := (t - a).toNNReal
        have hsr : (a : ℝ) + r = t := by dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; ring
        have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
        have hgen : diskGenerated W r := (((he t).2.2.2 a hat.le).2.2.2 r (by rw [hsr])).1
        have hpf := hPF a hat
        let θ_f : ℝ := liftedForce W g r 0
        have hθ_f_in : θ_f ∈ Icc (liftedDriver W r 0) (liftedDriver W r 1) := by
          dsimp [θ_f, liftedForce, liftedDriver, g]; rw [hsr]; push_cast
          exact ⟨by linarith [hX.2], by linarith [hX.1]⟩
        -- Since `radialCoverInv W r θ_f ∈ liftedBase W 0 ∪ liftedStrand W r 0 ∪ liftedStrand W r 1`:
        -- Show it CANNOT lie in `liftedStrand W r 0 \ liftedBase W 0` or `liftedStrand W r 1 \ liftedBase W 0`!
        have hdisj_strands : Disjoint (liftedStrand W r 0) (liftedStrand W r 1) := by
          rw [Set.disjoint_left]
          rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
          have hphys : pt (e.η ((a : ℝ) + q₁)) = pt (e.η ((a : ℝ) + q₂)) := by
            rw [← inv_coverTip_shift he hat hq₁.2 0, ← inv_coverTip_shift he hat hq₂.2 1, heq]
          have hq1_le : (a : ℝ) + q₁ ≤ t := by
            have := (NNReal.coe_le_coe.2 hq₁.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith
          have hq2_le : (a : ℝ) + q₂ ≤ t := by
            have := (NNReal.coe_le_coe.2 hq₂.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith
          have hq_eq : q₁ = q₂ := by
            have := hη_inj hq1_le hq2_le (OnePoint.coe_injective hphys)
            exact NNReal.coe_injective (by linarith)
          subst hq_eq
          simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero, Int.cast_one, mul_one] at heq
          have := congrArg Complex.re heq; simp at this; linarith [Real.pi_pos]
        -- By continuity of `radialCoverInv W r` on `[liftedDriver 0, liftedDriver 1]` and `before_force`/`after_force`:
        have hcont_cov : ContinuousOn (fun θ : ℝ => radialCoverInv W r θ) (Icc (liftedDriver W r 0) (liftedDriver W r 1)) :=
          (radialCoverInv_spec hW hgen).1.comp Complex.continuous_ofReal.continuousOn fun θ _ => by simp
        have hθ_gt : liftedDriver W r 0 < θ_f := by
          dsimp [θ_f, liftedForce, liftedDriver, g]; rw [hsr]; linarith [hX.2]
        have hθ_lt : θ_f < liftedDriver W r 1 := by
          dsimp [θ_f, liftedForce, liftedDriver, g]; rw [hsr]; push_cast; linarith [hX.1]
        have hcl_S0 : IsClosed (liftedStrand W r 0 ∪ liftedBase W 0) :=
          ((isCompact_Icc.image ((continuous_inward_coverTip he a).add continuous_const)).union
            (isCompact_Icc.image Complex.continuous_ofReal)).isClosed
        have hcl_S1 : IsClosed (liftedBase W 0 ∪ liftedStrand W r 1) :=
          ((isCompact_Icc.image Complex.continuous_ofReal).union
            (isCompact_Icc.image ((continuous_inward_coverTip he a).add continuous_const))).isClosed
        have hmem_L : radialCoverInv W r θ_f ∈ liftedStrand W r 0 ∪ liftedBase W 0 := by
          have hcl_pre : θ_f ∈ closure (Ico (liftedDriver W r 0) θ_f) := by
            rw [closure_Ico hθ_gt.ne]; exact right_mem_Icc.2 hθ_gt.le
          haveI : (𝓝[Ico (liftedDriver W r 0) θ_f] θ_f).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl_pre
          have hlim := ((hcont_cov θ_f hθ_f_in).mono (fun θ hθ => ⟨hθ.1, hθ.2.le.trans hθ_f_in.2⟩)).tendsto
          refine hcl_S0.mem_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun θ hθ => ?_)
          rcases hpf.interval_image 0 ⟨hθ.1, hθ.2.le.trans hθ_f_in.2⟩ with (h0 | hb) | h1
          · exact Or.inl h0
          · exact Or.inr hb
          · exact (hpf.before_force 0 θ hθ (liftedStrand_subset_right le_rfl h1)).elim
        have hmem_R : radialCoverInv W r θ_f ∈ liftedBase W 0 ∪ liftedStrand W r 1 := by
          have hcl_pre : θ_f ∈ closure (Ioc θ_f (liftedDriver W r 1)) := by
            rw [closure_Ioc hθ_lt.ne]; exact left_mem_Icc.2 hθ_lt.le
          haveI : (𝓝[Ioc θ_f (liftedDriver W r 1)] θ_f).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl_pre
          have hlim := ((hcont_cov θ_f hθ_f_in).mono (fun θ hθ => ⟨hθ_f_in.1.trans hθ.1.le, hθ.2⟩)).tendsto
          refine hcl_S1.mem_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun θ hθ => ?_)
          rcases hpf.interval_image 0 ⟨hθ_f_in.1.trans hθ.1.le, hθ.2⟩ with (h0 | hb) | h1
          · exact (hpf.after_force 0 θ hθ (liftedStrand_subset_left le_rfl h0)).elim
          · exact Or.inl hb
          · exact Or.inr h1
        have hmem_base : radialCoverInv W r θ_f ∈ liftedBase W 0 := by
          rcases hmem_L with h0 | hb
          · rcases hmem_R with hb' | h1
            · exact hb'
            · exact (Set.disjoint_left.1 hdisj_strands h0 h1).elim
          · exact hb
        obtain ⟨x, _, hxeq⟩ := hmem_base
        -- `exp (I * x) ∈ circle`, so `e.inv a (pt (exp (I * x))) ∈ frontier (e.domain a) ⊆ pt '' e.trace a`!
        have heq_v : e.inv t (cpt (e.v t)) = e.inv a (pt (Complex.exp (Complex.I * radialCoverInv W r θ_f))) := by
          have hcis := cis_liftedForce_eq_cis_v a t hat 0
          change cis θ_f = cis (e.v t) at hcis
          have : cpt (e.v t) = cpt θ_f := congrArg pt hcis.symm
          rw [this]
          exact inv_cpt_eq_coverInv he hat θ_f
        rw [heq_v, ← hxeq]
        have hcirc : Complex.exp (Complex.I * (x : ℂ)) ∈ circle := by
          rw [circle, mem_sphere_zero_iff_norm, mul_comm]; exact norm_cis x
        have hf_a := (N24_5Ray.atTip_of_generated he a).1
        have hfr := ArcNonconstancy.mapsTo_frontier hf_a.1 ⟨_, hcirc, rfl⟩
        -- Reuse `frontier (e.domain a) ⊆ pt '' e.trace a`!
        by_contra hnot
        have hcomp_tr : IsCompact (e.trace a) := by
          let φ : ℝ → ℂ := fun u => if u ≤ 0 then 0 else e.η ((a : ℝ) + Real.log u)
          have hφc : ContinuousOn φ (Icc 0 1) := by
            intro u hu
            rcases eq_or_lt_of_le hu.1 with rfl | hu0
            · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
              have hlim : Tendsto (fun x : ℝ => e.η ((a : ℝ) + Real.log x)) (𝓝[>] 0) (𝓝 0) :=
                (he a).1.comp (tendsto_atBot_add_const_left _ (a : ℝ) Real.tendsto_log_nhdsGT_zero)
              rw [Metric.tendsto_nhds] at hlim ⊢
              intro ε hε
              obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε hε)
              refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun x ⟨hxB, hxI⟩ => ?_⟩
              rcases eq_or_lt_of_le hxI.1 with rfl | hx0
              · simp [φ, hε]
              · rw [show φ x = e.η ((a : ℝ) + Real.log x) by simp [φ, not_le.2 hx0]]; exact hη ⟨hxB, hx0⟩
            · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu0)
              have hc_at : ContinuousWithinAt (fun x : ℝ => e.η ((a : ℝ) + Real.log x)) (Icc 0 1) u :=
                ((he a).2.2.1 _ (by have := Real.log_nonpos hu.1 hu.2; linarith)).comp
                  (continuousAt_const.add (Real.continuousAt_log hu0.ne')).continuousWithinAt
                  (fun x hx => by have := Real.log_nonpos hx.1 hx.2; linarith)
              exact hc_at.congr_of_eventuallyEq
                (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun x hx => by simp [φ, not_le.2 hx.2])
                (by simp [φ, not_le.2 hu0])
          have himg : φ '' Icc 0 1 = e.trace a := by
            ext z; constructor
            · rintro ⟨u, hu, rfl⟩
              rcases eq_or_lt_of_le hu.1 with rfl | hu0
              · exact Or.inl (by simp [φ])
              · right; exact ⟨(a : ℝ) + Real.log u, by have := Real.log_nonpos hu.1 hu.2; linarith, by simp [φ, not_le.2 hu0]⟩
            · rintro (rfl | ⟨r', hr', rfl⟩)
              · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
              · refine ⟨Real.exp (r' - a), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
                simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
          rw [← himg]; exact isCompact_Icc.image_of_continuousOn hφc
        have hopen : IsOpen (pt '' e.trace a)ᶜ := (hcomp_tr.image OnePoint.continuous_coe).isClosed.isOpen_compl
        have hcc : IsOpen (connectedComponentIn (pt '' e.trace a)ᶜ (e.inv a (pt (Complex.exp (Complex.I * (x : ℂ)))))) :=
          hopen.connectedComponentIn
        obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hfr) _
          (hcc.mem_nhds (mem_connectedComponentIn hnot))
        have heq1 := connectedComponentIn_eq hz2
        have heq2 := connectedComponentIn_eq hz1
        have hmem_dom : e.inv a (pt (Complex.exp (Complex.I * (x : ℂ)))) ∈ e.domain a := by
          show _ ∈ connectedComponentIn (pt '' e.trace a)ᶜ pole
          rw [← heq1, heq2]; exact mem_connectedComponentIn hnot
        exact (hf_a.1.1.2.1.1.frontier_eq ▸ hfr).2 hmem_dom
      -- Intersect `pt '' e.trace a` over all `a → -∞` → `{pt 0}`!
      obtain ⟨a₀, ha₀⟩ := exists_rat_lt t
      obtain ⟨z, _, hzeq⟩ := hmem_all a₀ ha₀
      rw [← hzeq]
      congr 1
      by_contra hz0
      obtain ⟨M, hM⟩ := eventually_atBot.1 ((he t).1.eventually (Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.2 hz0)))
      obtain ⟨a, ha⟩ := exists_rat_lt (min M t)
      have hat : (a : ℝ) < t := ha.trans_le (min_le_right _ _)
      have haM : (a : ℝ) ≤ M := ha.le.trans (min_le_left _ _)
      obtain ⟨w, hw, hweq⟩ := hmem_all a hat
      have hzw : z = w := OnePoint.coe_injective (hzeq.trans hweq.symm)
      rw [← hzw] at hw
      rcases hw with rfl | ⟨s, hs, rfl⟩
      · exact hz0 rfl
      · have h1 : ‖e.η s‖ < ‖e.η s‖ := by simpa [Metric.mem_ball, dist_zero_right] using hM s (hs.trans haM)
        exact lt_irrefl _ h1
    -- Now prove `OuterArc e t s = e.prefixTo t` for BOTH `s = .left` and `s = .right`!
    intro side
    -- Show `G u := e.inv t (cpt (e.v t + u * (e.X t - side.select 0 fullTurn)))` is continuous & injective on `Icc 0 1`,
    -- with `G 0 = pt 0`, `G 1 = pt (e.η t)`, and `G '' Icc 0 1 ⊆ (e.prefixTo t).trace`!
    let α : ℝ → ℝ := fun u => e.v t + u * (e.X t - side.select 0 fullTurn)
    let G : ℝ → Sph := fun u => e.inv t (cpt (α u))
    have hft := (N24_5Ray.atTip_of_generated he t).1
    have hGc : ContinuousOn G (Icc 0 1) := by
      have hcl : ∀ u ∈ Icc (0 : ℝ) 1, cpt (α u) ∈ closure disc := fun u _ => by
        have : cis (α u) ∈ closure D := RadSew.mem_closure_D_cis _
        exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨cis (α u), this, rfl⟩
      exact hft.1.2.comp (OnePoint.continuous_coe.comp_continuousOn (by unfold cis α; fun_prop)) hcl
    have hG0 : G 0 = pt 0 := by simp [G, α, hforce_zero]
    have hG1 : G 1 = pt (e.η t) := by
      have hcis : cpt (α 1) = cpt (e.w t) := by
        unfold α cpt PlaneRay.v; cases side <;> simp [Side.select, cis, fullTurn]
        rw [show (e.w t - 2 * π : ℝ) * Complex.I = (e.w t : ℂ) * Complex.I + (-1 : ℤ) * (2 * ↑π * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      dsimp [G]; rw [hcis]; exact (N24_5Ray.atTip_of_generated he t).2
    have hG_maps : MapsTo G (Icc 0 1) (pt '' e.trace t) := fun u _ => by
      have hfr := ArcNonconstancy.mapsTo_frontier hft.1 ⟨cis (α u), mem_sphere_zero_iff_norm.2 (norm_cis _), rfl⟩
      -- `frontier (e.domain t) ⊆ pt '' e.trace t`
      by_contra hnot
      have hcomp_tr : IsCompact (e.trace t) := by
        let φ : ℝ → ℂ := fun u => if u ≤ 0 then 0 else e.η (t + Real.log u)
        have hφc : ContinuousOn φ (Icc 0 1) := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hx0
          · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
            have hlim : Tendsto (fun y : ℝ => e.η (t + Real.log y)) (𝓝[>] 0) (𝓝 0) :=
              (he t).1.comp (tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero)
            rw [Metric.tendsto_nhds] at hlim ⊢
            intro ε hε
            obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε hε)
            refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun y ⟨hyB, hyI⟩ => ?_⟩
            rcases eq_or_lt_of_le hyI.1 with rfl | hy0
            · simp [φ, hε]
            · rw [show φ y = e.η (t + Real.log y) by simp [φ, not_le.2 hy0]]; exact hη ⟨hyB, hy0⟩
          · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] x := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx0)
            have hc_at : ContinuousWithinAt (fun y : ℝ => e.η (t + Real.log y)) (Icc 0 1) x :=
              ((he t).2.2.1 _ (by have := Real.log_nonpos hx.1 hx.2; linarith)).comp
                (continuousAt_const.add (Real.continuousAt_log hx0.ne')).continuousWithinAt
                (fun y hy => by have := Real.log_nonpos hy.1 hy.2; linarith)
            exact hc_at.congr_of_eventuallyEq
              (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun y hy => by simp [φ, not_le.2 hy.2])
              (by simp [φ, not_le.2 hx0])
        have himg : φ '' Icc 0 1 = e.trace t := by
          ext z; constructor
          · rintro ⟨x, hx, rfl⟩
            rcases eq_or_lt_of_le hx.1 with rfl | hx0
            · exact Or.inl (by simp [φ])
            · right; exact ⟨t + Real.log x, by have := Real.log_nonpos hx.1 hx.2; linarith, by simp [φ, not_le.2 hx0]⟩
          · rintro (rfl | ⟨r', hr', rfl⟩)
            · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
            · refine ⟨Real.exp (r' - t), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
              simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
        rw [← himg]; exact isCompact_Icc.image_of_continuousOn hφc
      have hopen : IsOpen (pt '' e.trace t)ᶜ := (hcomp_tr.image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hcc : IsOpen (connectedComponentIn (pt '' e.trace t)ᶜ (G u)) := hopen.connectedComponentIn
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hfr) _
        (hcc.mem_nhds (mem_connectedComponentIn hnot))
      have hmem_dom : G u ∈ e.domain t := by
        show G u ∈ connectedComponentIn (pt '' e.trace t)ᶜ pole
        rw [← connectedComponentIn_eq hz2, connectedComponentIn_eq hz1]; exact mem_connectedComponentIn hnot
      exact (hft.1.1.2.1.1.frontier_eq ▸ hfr).2 hmem_dom
    -- Injectivity of `G` on `Icc 0 1`!
    have hG_inj : InjOn G (Icc 0 1) := by
      intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      wlog hlt : u₁ < u₂ generalizing u₁ u₂
      · exact this hu₂ hu₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
      obtain ⟨z, hz_tr, hzeq⟩ := hG_maps hu₁
      rcases hz_tr with rfl | ⟨s₀, hs₀, rfl⟩
      · -- `G u₁ = G u₂ = pt 0`! For every rational `a < t`, `[u₁, u₂]` stays in `liftedBase W 0`,
        -- forcing `G` constant `= pt 0` on `[u₁, u₂]`, contradicting `not_const_inv_on_arc`!
        have hconst : ∀ u ∈ Icc u₁ u₂, G u = pt 0 := by
          intro u hu
          have hmem_a : ∀ a : ℚ, (a : ℝ) < t → G u ∈ pt '' e.trace a := by
            intro a hat
            let W := (e.inward a).W
            let g : Angle := fun q => 2 * π - e.X ((a : ℝ) + q)
            let r : ℝ≥0 := (t - a).toNNReal
            have hsr : (a : ℝ) + r = t := by dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; ring
            have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
            have hgen : diskGenerated W r := (((he t).2.2.2 a hat.le).2.2.2 r (by rw [hsr])).1
            have hpf := hPF a hat
            -- Parameterize `θ(x)` linearly inside `[liftedDriver 0, liftedDriver 1]` matching `α(x)` mod `2π`!
            let θ : ℝ → ℝ := fun x => liftedForce W g r 0 + x * (e.X t - side.select 0 fullTurn)
            have hθ_in : ∀ x ∈ Icc (0 : ℝ) 1, θ x ∈ Icc (liftedDriver W r 0) (liftedDriver W r 1) := fun x hx => by
              cases side <;> dsimp [θ, Side.select, liftedForce, liftedDriver, g, fullTurn] <;> rw [hsr] <;> push_cast
              · exact ⟨by nlinarith [hx.1, hx.2, hX.1, hX.2], by nlinarith [hx.1, hx.2, hX.1, hX.2]⟩
              · exact ⟨by nlinarith [hx.1, hx.2, hX.1, hX.2], by nlinarith [hx.1, hx.2, hX.1, hX.2]⟩
            have hG_eq_θ : ∀ x, G x = e.inv a (pt (Complex.exp (Complex.I * radialCoverInv W r (θ x)))) := fun x => by
              have hcis : cis (θ x) = cis (α x) := by
                dsimp [θ, α]
                have hadd : ∀ y₁ y₂ : ℝ, cis (y₁ + y₂) = cis y₁ * cis y₂ := fun y₁ y₂ => by
                  unfold cis; push_cast; rw [add_mul, Complex.exp_add]
                rw [hadd, hadd, cis_liftedForce_eq_cis_v a t hat 0]
              have : cpt (α x) = cpt (θ x) := congrArg pt hcis.symm
              dsimp [G]; rw [this]; exact inv_cpt_eq_coverInv he hat (θ x)
            -- Both `radialCoverInv W r (θ u₁)` and `radialCoverInv W r (θ u₂)` lie in `liftedBase W 0` (since `G uᵢ = pt 0 ∉ e.η '' Icc a t`!),
            -- and `θ` on `[u₁, u₂]` lies strictly on one side (`before_force` or `after_force`), so it CANNOT enter the single
            -- strand without passing through its unique basepoint TWICE, contradicting `hpf.interval_inj`!
            have hnot_strand : ∀ x ∈ Icc (0 : ℝ) 1, G x = pt 0 →
                ∀ j : ℤ, radialCoverInv W r (θ x) ∉ liftedStrand W r j := fun x _ hx0 j ⟨q, hq, hqeq⟩ => by
              have h1 := hG_eq_θ x
              rw [hx0, ← hqeq, inv_coverTip_shift he hat hq.2 j] at h1
              have hη0 : e.η ((a : ℝ) + q) = 0 := OnePoint.coe_injective h1.symm
              have hq_le : (a : ℝ) + q ≤ t := by
                have := (NNReal.coe_le_coe.2 hq.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith
              rw [← hl_exp _ hq_le] at hη0
              exact Complex.exp_ne_zero _ hη0
            -- Since `radialCoverInv W r (θ u) ∈ liftedBase W 0 ∪ liftedStrand W r j_side`:
            -- If `radialCoverInv W r (θ u) ∈ liftedStrand W r j_side`, pick `q` and split `Icc u₁ u₂` at `u`;
            -- on both `[u₁, u]` and `[u, u₂]`, the connected image must cross the unique basepoint `W 0 + 2π j_side`
            -- (`radialCoverTip W 0 + 2π j_side`), giving TWO distinct preimages `x₁ ∈ (u₁, u]` and `x₂ ∈ [u, u₂)`,
            -- contradicting `hpf.interval_inj`!
            have hbase_u : radialCoverInv W r (θ u) ∈ liftedBase W 0 := by
              by_contra hnotB
              have hu_I : u ∈ Icc (0 : ℝ) 1 := ⟨hu₁.1.trans hu.1, hu.2.trans hu₂.2⟩
              have hmem_s : radialCoverInv W r (θ u) ∈ liftedStrand W r 0 ∨ radialCoverInv W r (θ u) ∈ liftedStrand W r 1 := by
                rcases hpf.interval_image 0 (hθ_in u hu_I) with (h0 | hb) | h1
                · exact Or.inl h0
                · exact (hnotB hb).elim
                · exact Or.inr h1
              -- Either strand `j ∈ {0, 1}` meets `liftedBase W 0` ONLY at `p_j := W 0 + 2π j`!
              have hmeet_pt : ∀ j : ℤ, (liftedStrand W r j) ∩ liftedBase W 0 ⊆ {(W 0 + 2 * π * (j : ℝ) : ℂ)} := by
                rintro j _ ⟨⟨q, hq, rfl⟩, ⟨y, hy, hyeq⟩⟩
                have hq0 : q = 0 := by
                  rcases eq_or_lt_of_le (zero_le (a := q)) with h0 | hqpos
                  · exact h0.symm
                  · exfalso
                    have hphys : pt (e.η ((a : ℝ) + q)) = e.inv a (pt (Complex.exp (Complex.I * (y : ℂ)))) := by
                      rw [← inv_coverTip_shift he hat hq.2 j, hyeq]
                    have hcirc : Complex.exp (Complex.I * (y : ℂ)) ∈ circle := by
                      rw [circle, mem_sphere_zero_iff_norm, mul_comm]; exact norm_cis y
                    -- `e.inv a (pt (exp (I * y))) ∈ pt '' e.trace a`, contradicting `e.η (a + q) ∉ e.trace a` (since `R = ∅` and `a < a + q ≤ t`)!
                    have hf_a := (N24_5Ray.atTip_of_generated he a).1
                    have hfr := ArcNonconstancy.mapsTo_frontier hf_a.1 ⟨_, hcirc, rfl⟩
                    rw [← hphys] at hfr
                    have hq_le : (a : ℝ) + q ≤ t := by
                      have := (NNReal.coe_le_coe.2 hq.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith
                    have hnot_tr : e.η ((a : ℝ) + q) ∉ e.trace a := by
                      rintro (h0 | ⟨s, hs, hs_eq⟩)
                      · rw [← hl_exp _ hq_le] at h0; exact Complex.exp_ne_zero _ h0
                      · have := hη_inj (hs.trans hat.le) hq_le hs_eq
                        have : (0 : ℝ) < q := NNReal.coe_pos.2 hqpos; linarith
                    -- `e.η (a + q) ∈ e.trace a` by `frontier (e.domain a) ⊆ pt '' e.trace a`, contradiction!
                    have hmem_tr : pt (e.η ((a : ℝ) + q)) ∈ pt '' e.trace a := by
                      by_contra hnot_pt
                      have hcomp_tr : IsCompact (e.trace a) := by
                        let φ : ℝ → ℂ := fun x => if x ≤ 0 then 0 else e.η ((a : ℝ) + Real.log x)
                        have hφc : ContinuousOn φ (Icc 0 1) := by
                          intro x hx
                          rcases eq_or_lt_of_le hx.1 with rfl | hx0
                          · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
                            have hlim : Tendsto (fun y : ℝ => e.η ((a : ℝ) + Real.log y)) (𝓝[>] 0) (𝓝 0) :=
                              (he a).1.comp (tendsto_atBot_add_const_left _ (a : ℝ) Real.tendsto_log_nhdsGT_zero)
                            rw [Metric.tendsto_nhds] at hlim ⊢
                            intro ε hε
                            obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε hε)
                            refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun y ⟨hyB, hyI⟩ => ?_⟩
                            rcases eq_or_lt_of_le hyI.1 with rfl | hy0
                            · simp [φ, hε]
                            · rw [show φ y = e.η ((a : ℝ) + Real.log y) by simp [φ, not_le.2 hy0]]; exact hη ⟨hyB, hy0⟩
                          · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] x := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx0)
                            have hc_at : ContinuousWithinAt (fun y : ℝ => e.η ((a : ℝ) + Real.log y)) (Icc 0 1) x :=
                              ((he a).2.2.1 _ (by have := Real.log_nonpos hx.1 hx.2; linarith)).comp
                                (continuousAt_const.add (Real.continuousAt_log hx0.ne')).continuousWithinAt
                                (fun y hy => by have := Real.log_nonpos hy.1 hy.2; linarith)
                            exact hc_at.congr_of_eventuallyEq
                              (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun y hy => by simp [φ, not_le.2 hy.2])
                              (by simp [φ, not_le.2 hx0])
                        have himg : φ '' Icc 0 1 = e.trace a := by
                          ext z; constructor
                          · rintro ⟨x, hx, rfl⟩
                            rcases eq_or_lt_of_le hx.1 with rfl | hx0
                            · exact Or.inl (by simp [φ])
                            · right; exact ⟨(a : ℝ) + Real.log x, by have := Real.log_nonpos hx.1 hx.2; linarith, by simp [φ, not_le.2 hx0]⟩
                          · rintro (rfl | ⟨r', hr', rfl⟩)
                            · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
                            · refine ⟨Real.exp (r' - a), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
                              simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
                        rw [← himg]; exact isCompact_Icc.image_of_continuousOn hφc
                      have hopen : IsOpen (pt '' e.trace a)ᶜ := (hcomp_tr.image OnePoint.continuous_coe).isClosed.isOpen_compl
                      have hcc : IsOpen (connectedComponentIn (pt '' e.trace a)ᶜ (pt (e.η ((a : ℝ) + q)))) := hopen.connectedComponentIn
                      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hfr) _
                        (hcc.mem_nhds (mem_connectedComponentIn hnot_pt))
                      have hmem_dom : pt (e.η ((a : ℝ) + q)) ∈ e.domain a := by
                        show _ ∈ connectedComponentIn (pt '' e.trace a)ᶜ pole
                        rw [← connectedComponentIn_eq hz2, connectedComponentIn_eq hz1]; exact mem_connectedComponentIn hnot_pt
                      exact (hf_a.1.1.2.1.1.frontier_eq ▸ hfr).2 hmem_dom
                    obtain ⟨w, hw, heqw⟩ := hmem_tr
                    exact hnot_tr (OnePoint.coe_injective heqw ▸ hw)
                subst hq0
                rw [radialCoverTip_zero hW ((((he a).2.2.2 a le_rfl).2.2.2 0 (by simp)).1)]
                simp
              -- Pick whichever strand `j ∈ {0, 1}` contains `radialCoverInv W r (θ u)`:
              have hex_j : ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ radialCoverInv W r (θ u) ∈ liftedStrand W r j := by
                rcases hmem_s with h0 | h1
                · exact ⟨0, Or.inl rfl, h0⟩
                · exact ⟨1, Or.inr rfl, h1⟩
              obtain ⟨j, hj01, hju⟩ := hex_j
              let p_j : ℂ := (W 0 + 2 * π * (j : ℝ) : ℂ)
              have hcl_S : IsClosed (liftedStrand W r j) :=
                (isCompact_Icc.image ((continuous_inward_coverTip he a).add continuous_const)).isClosed
              have hcl_rest : IsClosed (liftedBase W 0 ∪ liftedStrand W r (1 - j)) :=
                ((isCompact_Icc.image Complex.continuous_ofReal).union
                  (isCompact_Icc.image ((continuous_inward_coverTip he a).add continuous_const))).isClosed
              have hdisj_other : Disjoint (liftedStrand W r j) (liftedStrand W r (1 - j)) := by
                rcases hj01 with rfl | rfl
                · simpa using hdisj_strands
                · simpa using hdisj_strands.symm
              -- On `[u₁, u]`, `radialCoverInv W r (θ ·)` connects `u₁` (outside `liftedStrand W r j`) to `u` (in `liftedStrand W r j \ {p_j}`),
              -- so it MUST hit `p_j` at some `x₁ ∈ Ioo u₁ u`! Similarly at some `x₂ ∈ Ioo u u₂`!
              have hcont_x : ContinuousOn (fun x => radialCoverInv W r (θ x)) (Icc 0 1) :=
                (radialCoverInv_spec hW hgen).1.comp (Complex.continuous_ofReal.comp (by dsimp [θ]; fun_prop)).continuousOn fun _ _ => by simp
              have hhit_L : ∃ x ∈ Ioo u₁ u, radialCoverInv W r (θ x) = p_j := by
                have hu1_lt : u₁ < u := lt_of_le_of_ne hu.1 fun h => hnot_strand u₁ hu₁ hzeq.symm j (h ▸ hju)
                have hcov : Icc u₁ u ⊆ (Icc u₁ u ∩ (fun x => radialCoverInv W r (θ x)) ⁻¹' liftedStrand W r j) ∪
                    (Icc u₁ u ∩ (fun x => radialCoverInv W r (θ x)) ⁻¹' (liftedBase W 0 ∪ liftedStrand W r (1 - j))) := by
                  intro x hx; have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hu₁.1.trans hx.1, hx.2.trans (hu.2.trans hu₂.2)⟩
                  rcases hpf.interval_image 0 (hθ_in x hx01) with (h0 | hb) | h1
                  · rcases hj01 with rfl | rfl
                    · exact Or.inl ⟨hx, h0⟩
                    · exact Or.inr ⟨hx, Or.inr (by simpa using h0)⟩
                  · exact Or.inr ⟨hx, Or.inl hb⟩
                  · rcases hj01 with rfl | rfl
                    · exact Or.inr ⟨hx, Or.inr (by simpa using h1)⟩
                    · exact Or.inl ⟨hx, h1⟩
                have hc1 := (hcont_x.mono fun x hx => ⟨hu₁.1.trans hx.1, hx.2.trans (hu.2.trans hu₂.2)⟩).preimage_isClosed_of_isClosed isClosed_Icc hcl_S
                have hc2 := (hcont_x.mono fun x hx => ⟨hu₁.1.trans hx.1, hx.2.trans (hu.2.trans hu₂.2)⟩).preimage_isClosed_of_isClosed isClosed_Icc hcl_rest
                by_contra hno
                have hdisj_ab : (Icc u₁ u ∩ ((Icc u₁ u ∩ (fun x => radialCoverInv W r (θ x)) ⁻¹' liftedStrand W r j) ∩
                    (Icc u₁ u ∩ (fun x => radialCoverInv W r (θ x)) ⁻¹' (liftedBase W 0 ∪ liftedStrand W r (1 - j))))) = ∅ := by
                  ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
                  rintro ⟨hx, ⟨_, hS⟩, ⟨_, hB | hO⟩⟩
                  · rcases eq_or_lt_of_le hx.1 with rfl | hx1
                    · exact hnot_strand u₁ hu₁ hzeq.symm j hS
                    · rcases eq_or_lt_of_le hx.2 with rfl | hx2
                      · exact hnotB hB
                      · exact hno ⟨x, ⟨hx1, hx2⟩, hmeet_pt j ⟨hS, hB⟩⟩
                  · exact Set.disjoint_left.1 hdisj_other hS hO
                rcases isPreconnected_iff_subset_of_fully_disjoint_closed.1 isPreconnected_Icc _ _ hc1 hc2 hcov hdisj_ab with h1 | h2
                · exact hnot_strand u₁ hu₁ hzeq.symm j (h1 (left_mem_Icc.2 hu1_lt.le)).2
                · rcases (h2 (right_mem_Icc.2 hu1_lt.le)).2 with hB | hO
                  · exact hnotB hB
                  · exact Set.disjoint_left.1 hdisj_other hju hO
              have hhit_R : ∃ x ∈ Ioo u u₂, radialCoverInv W r (θ x) = p_j := by
                have hu2_gt : u < u₂ := lt_of_le_of_ne hu.2 fun h => hnot_strand u₂ hu₂ (heq.symm.trans hzeq.symm) j (h ▸ hju)
                have hcov : Icc u u₂ ⊆ (Icc u u₂ ∩ (fun x => radialCoverInv W r (θ x)) ⁻¹' liftedStrand W r j) ∪
                    (Icc u u₂ ∩ (fun x => radialCoverInv W r (θ x)) ⁻¹' (liftedBase W 0 ∪ liftedStrand W r (1 - j))) := by
                  intro x hx; have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨(hu₁.1.trans hu.1).trans hx.1, hx.2.trans hu₂.2⟩
                  rcases hpf.interval_image 0 (hθ_in x hx01) with (h0 | hb) | h1
                  · rcases hj01 with rfl | rfl
                    · exact Or.inl ⟨hx, h0⟩
                    · exact Or.inr ⟨hx, Or.inr (by simpa using h0)⟩
                  · exact Or.inr ⟨hx, Or.inl hb⟩
                  · rcases hj01 with rfl | rfl
                    · exact Or.inr ⟨hx, Or.inr (by simpa using h1)⟩
                    · exact Or.inl ⟨hx, h1⟩
                have hc1 := (hcont_x.mono fun x hx => ⟨(hu₁.1.trans hu.1).trans hx.1, hx.2.trans hu₂.2⟩).preimage_isClosed_of_isClosed isClosed_Icc hcl_S
                have hc2 := (hcont_x.mono fun x hx => ⟨(hu₁.1.trans hu.1).trans hx.1, hx.2.trans hu₂.2⟩).preimage_isClosed_of_isClosed isClosed_Icc hcl_rest
                by_contra hno
                have hdisj_ab : (Icc u u₂ ∩ ((Icc u u₂ ∩ (fun x => radialCoverInv W r (θ x)) ⁻¹' liftedStrand W r j) ∩
                    (Icc u u₂ ∩ (fun x => radialCoverInv W r (θ x)) ⁻¹' (liftedBase W 0 ∪ liftedStrand W r (1 - j))))) = ∅ := by
                  ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
                  rintro ⟨hx, ⟨_, hS⟩, ⟨_, hB | hO⟩⟩
                  · rcases eq_or_lt_of_le hx.1 with rfl | hx1
                    · exact hnotB hB
                    · rcases eq_or_lt_of_le hx.2 with rfl | hx2
                      · exact hnot_strand u₂ hu₂ (heq.symm.trans hzeq.symm) j hS
                      · exact hno ⟨x, ⟨hx1, hx2⟩, hmeet_pt j ⟨hS, hB⟩⟩
                  · exact Set.disjoint_left.1 hdisj_other hS hO
                rcases isPreconnected_iff_subset_of_fully_disjoint_closed.1 isPreconnected_Icc _ _ hc1 hc2 hcov hdisj_ab with h1 | h2
                · exact hnot_strand u₂ hu₂ (heq.symm.trans hzeq.symm) j (h1 (right_mem_Icc.2 hu2_gt.le)).2
                · rcases (h2 (left_mem_Icc.2 hu2_gt.le)).2 with hB | hO
                  · exact hnotB hB
                  · exact Set.disjoint_left.1 hdisj_other hju hO
              obtain ⟨x₁, hx₁, hx₁p⟩ := hhit_L
              obtain ⟨x₂, hx₂, hx₂p⟩ := hhit_R
              have hθ12 := hpf.interval_inj 0
                (hθ_in x₁ ⟨hu₁.1.trans hx₁.1.le, (hx₁.2.trans_le hu.2).le.trans hu₂.2⟩)
                (hθ_in x₂ ⟨(hu₁.1.trans hu.1).trans hx₂.1.le, hx₂.2.le.trans hu₂.2⟩) (hx₁p.trans hx₂p.symm)
              have hcoef : e.X t - side.select 0 fullTurn ≠ 0 := by
                cases side <;> simp [Side.select] <;> linarith [hX.1, hX.2]
              have hx12 : x₁ = x₂ := mul_right_cancel₀ hcoef (by dsimp [θ] at hθ12; linarith)
              linarith [hx₁.2, hx₂.1]
            obtain ⟨y, _, hyeq⟩ := hbase_u
            rw [hG_eq_θ u, ← hyeq]
            have hcirc : Complex.exp (Complex.I * (y : ℂ)) ∈ circle := by
              rw [circle, mem_sphere_zero_iff_norm, mul_comm]; exact norm_cis y
            have hf_a := (N24_5Ray.atTip_of_generated he a).1
            have hfr := ArcNonconstancy.mapsTo_frontier hf_a.1 ⟨_, hcirc, rfl⟩
            by_contra hnot_pt
            have hcomp_tr : IsCompact (e.trace a) := by
              let φ : ℝ → ℂ := fun x => if x ≤ 0 then 0 else e.η ((a : ℝ) + Real.log x)
              have hφc : ContinuousOn φ (Icc 0 1) := by
                intro x hx
                rcases eq_or_lt_of_le hx.1 with rfl | hx0
                · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
                  have hlim : Tendsto (fun y' : ℝ => e.η ((a : ℝ) + Real.log y')) (𝓝[>] 0) (𝓝 0) :=
                    (he a).1.comp (tendsto_atBot_add_const_left _ (a : ℝ) Real.tendsto_log_nhdsGT_zero)
                  rw [Metric.tendsto_nhds] at hlim ⊢
                  intro ε hε
                  obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε hε)
                  refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun y' ⟨hyB, hyI⟩ => ?_⟩
                  rcases eq_or_lt_of_le hyI.1 with rfl | hy0
                  · simp [φ, hε]
                  · rw [show φ y' = e.η ((a : ℝ) + Real.log y') by simp [φ, not_le.2 hy0]]; exact hη ⟨hyB, hy0⟩
                · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] x := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx0)
                  have hc_at : ContinuousWithinAt (fun y' : ℝ => e.η ((a : ℝ) + Real.log y')) (Icc 0 1) x :=
                    ((he a).2.2.1 _ (by have := Real.log_nonpos hx.1 hx.2; linarith)).comp
                      (continuousAt_const.add (Real.continuousAt_log hx0.ne')).continuousWithinAt
                      (fun y' hy => by have := Real.log_nonpos hy.1 hy.2; linarith)
                  exact hc_at.congr_of_eventuallyEq
                    (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun y' hy => by simp [φ, not_le.2 hy.2])
                    (by simp [φ, not_le.2 hx0])
              have himg : φ '' Icc 0 1 = e.trace a := by
                ext z; constructor
                · rintro ⟨x, hx, rfl⟩
                  rcases eq_or_lt_of_le hx.1 with rfl | hx0
                  · exact Or.inl (by simp [φ])
                  · right; exact ⟨(a : ℝ) + Real.log x, by have := Real.log_nonpos hx.1 hx.2; linarith, by simp [φ, not_le.2 hx0]⟩
                · rintro (rfl | ⟨r', hr', rfl⟩)
                  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
                  · refine ⟨Real.exp (r' - a), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
                    simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
              rw [← himg]; exact isCompact_Icc.image_of_continuousOn hφc
            have hopen : IsOpen (pt '' e.trace a)ᶜ := (hcomp_tr.image OnePoint.continuous_coe).isClosed.isOpen_compl
            have hcc : IsOpen (connectedComponentIn (pt '' e.trace a)ᶜ (e.inv a (pt (Complex.exp (Complex.I * (y : ℂ)))))) :=
              hopen.connectedComponentIn
            obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hfr) _
              (hcc.mem_nhds (mem_connectedComponentIn hnot_pt))
            have hmem_dom : e.inv a (pt (Complex.exp (Complex.I * (y : ℂ)))) ∈ e.domain a := by
              show _ ∈ connectedComponentIn (pt '' e.trace a)ᶜ pole
              rw [← connectedComponentIn_eq hz2, connectedComponentIn_eq hz1]; exact mem_connectedComponentIn hnot_pt
            exact (hf_a.1.1.2.1.1.frontier_eq ▸ hfr).2 hmem_dom
          obtain ⟨a₀, ha₀⟩ := exists_rat_lt t
          obtain ⟨z, _, hzeq'⟩ := hmem_a a₀ ha₀
          rw [← hzeq']; congr 1
          by_contra hz0
          obtain ⟨M, hM⟩ := eventually_atBot.1 ((he t).1.eventually (Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.2 hz0)))
          obtain ⟨a, ha⟩ := exists_rat_lt (min M t)
          obtain ⟨w, hw, hweq⟩ := hmem_a a (ha.trans_le (min_le_right _ _))
          have hzw : z = w := OnePoint.coe_injective (hzeq'.trans hweq.symm)
          rw [← hzw] at hw
          rcases hw with rfl | ⟨s, hs, rfl⟩
          · exact hz0 rfl
          · have h1 : ‖e.η s‖ < ‖e.η s‖ := by
              simpa [Metric.mem_ball, dist_zero_right] using hM s (hs.trans (ha.le.trans (min_le_left _ _)))
            exact lt_irrefl _ h1
        -- `G u = pt 0` for all `u ∈ [u₁, u₂]` contradicts `not_const_inv_on_arc`!
        cases side with
        | left =>
          have hαlt : α u₁ < α u₂ := by dsimp [α, Side.select]; nlinarith [hX.1]
          exact not_const_inv_on_arc he t hαlt (p := pt 0) fun θ hθ => by
            let u := (θ - e.v t) / e.X t
            have hu : u ∈ Icc u₁ u₂ := by
              dsimp [u]; constructor
              · rw [le_div_iff₀ hX.1]; dsimp [α, Side.select] at hθ; linarith [hθ.1]
              · rw [div_le_iff₀ hX.1]; dsimp [α, Side.select] at hθ; linarith [hθ.2]
            have hαu : α u = θ := by dsimp [α, u, Side.select]; field_simp [hX.1.ne']; ring
            exact hαu ▸ hconst u hu
        | right =>
          have hαlt : α u₂ < α u₁ := by dsimp [α, Side.select, fullTurn]; nlinarith [hX.2]
          exact not_const_inv_on_arc he t hαlt (p := pt 0) fun θ hθ => by
            let u := (θ - e.v t) / (e.X t - fullTurn)
            have hneg : e.X t - fullTurn < 0 := sub_neg.2 hX.2
            have hu : u ∈ Icc u₁ u₂ := by
              dsimp [u]; constructor
              · rw [le_div_iff_of_neg hneg]; dsimp [α, Side.select] at hθ; linarith [hθ.2]
              · rw [div_le_iff_of_neg hneg]; dsimp [α, Side.select] at hθ; linarith [hθ.1]
            have hαu : α u = θ := by dsimp [α, u, Side.select]; field_simp [hneg.ne]; ring
            exact hαu ▸ hconst u hu
      · -- `G u₁ = G u₂ = pt (e.η s₀)` with `s₀ ≤ t`! Pick rational `a < s₀` so `e.η s₀ ∉ e.trace a`:
        -- then BOTH `radialCoverInv W r (θ u₁)` and `radialCoverInv W r (θ u₂)` lie in the SAME strand
        -- (by `before_force` or `after_force`), so `hη_inj` forces them equal, contradicting `hpf.interval_inj`!
        obtain ⟨a, ha⟩ := exists_rat_lt s₀
        have hat : (a : ℝ) < t := ha.trans_le hs₀
        let W := (e.inward a).W
        let g : Angle := fun q => 2 * π - e.X ((a : ℝ) + q)
        let r : ℝ≥0 := (t - a).toNNReal
        have hsr : (a : ℝ) + r = t := by dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; ring
        have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
        have hgen : diskGenerated W r := (((he t).2.2.2 a hat.le).2.2.2 r (by rw [hsr])).1
        have hpf := hPF a hat
        let θ : ℝ → ℝ := fun x => liftedForce W g r 0 + x * (e.X t - side.select 0 fullTurn)
        have hθ_in : ∀ x ∈ Icc (0 : ℝ) 1, θ x ∈ Icc (liftedDriver W r 0) (liftedDriver W r 1) := fun x hx => by
          cases side <;> dsimp [θ, Side.select, liftedForce, liftedDriver, g, fullTurn] <;> rw [hsr] <;> push_cast
          · exact ⟨by nlinarith [hx.1, hx.2, hX.1, hX.2], by nlinarith [hx.1, hx.2, hX.1, hX.2]⟩
          · exact ⟨by nlinarith [hx.1, hx.2, hX.1, hX.2], by nlinarith [hx.1, hx.2, hX.1, hX.2]⟩
        have hG_eq_θ : ∀ x, G x = e.inv a (pt (Complex.exp (Complex.I * radialCoverInv W r (θ x)))) := fun x => by
          have hcis : cis (θ x) = cis (α x) := by
            dsimp [θ, α]
            have hadd : ∀ y₁ y₂ : ℝ, cis (y₁ + y₂) = cis y₁ * cis y₂ := fun y₁ y₂ => by
              unfold cis; push_cast; rw [add_mul, Complex.exp_add]
            rw [hadd, hadd, cis_liftedForce_eq_cis_v a t hat 0]
          have : cpt (α x) = cpt (θ x) := congrArg pt hcis.symm
          dsimp [G]; rw [this]; exact inv_cpt_eq_coverInv he hat (θ x)
        have hu1_pos : 0 < u₁ := by
          rcases eq_or_lt_of_le hu₁.1 with rfl | hp
          · exfalso; rw [hG0] at hzeq; exact Complex.exp_ne_zero (l s₀) ((hl_exp s₀ hs₀).trans (OnePoint.coe_injective hzeq))
          · exact hp
        have hu2_pos : 0 < u₂ := hu1_pos.trans hlt
        -- Neither `radialCoverInv W r (θ u₁)` nor `radialCoverInv W r (θ u₂)` can lie in `liftedBase W 0` (since `e.η s₀ ∉ e.trace a`!)
        have hnot_base : ∀ x, G x = pt (e.η s₀) → radialCoverInv W r (θ x) ∉ liftedBase W 0 := by
          intro x hgx ⟨y, _, hyeq⟩
          have h1 := hG_eq_θ x
          rw [hgx, ← hyeq] at h1
          have hcirc : Complex.exp (Complex.I * (y : ℂ)) ∈ circle := by
            rw [circle, mem_sphere_zero_iff_norm, mul_comm]; exact norm_cis y
          have hf_a := (N24_5Ray.atTip_of_generated he a).1
          have hfr := ArcNonconstancy.mapsTo_frontier hf_a.1 ⟨_, hcirc, rfl⟩
          rw [← h1] at hfr
          have hnot_tr : e.η s₀ ∉ e.trace a := by
            rintro (h0 | ⟨s, hs, hseq⟩)
            · exact Complex.exp_ne_zero (l s₀) ((hl_exp s₀ hs₀).trans h0.symm)
            · have := hη_inj (hs.trans hat.le) hs₀ hseq; linarith
          have hmem_tr : pt (e.η s₀) ∈ pt '' e.trace a := by
            by_contra hnot_pt
            have hcomp_tr : IsCompact (e.trace a) := by
              let φ : ℝ → ℂ := fun x' => if x' ≤ 0 then 0 else e.η ((a : ℝ) + Real.log x')
              have hφc : ContinuousOn φ (Icc 0 1) := by
                intro x' hx'
                rcases eq_or_lt_of_le hx'.1 with rfl | hx0
                · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
                  have hlim : Tendsto (fun y' : ℝ => e.η ((a : ℝ) + Real.log y')) (𝓝[>] 0) (𝓝 0) :=
                    (he a).1.comp (tendsto_atBot_add_const_left _ (a : ℝ) Real.tendsto_log_nhdsGT_zero)
                  rw [Metric.tendsto_nhds] at hlim ⊢
                  intro ε hε
                  obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε hε)
                  refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun y' ⟨hyB, hyI⟩ => ?_⟩
                  rcases eq_or_lt_of_le hyI.1 with rfl | hy0
                  · simp [φ, hε]
                  · rw [show φ y' = e.η ((a : ℝ) + Real.log y') by simp [φ, not_le.2 hy0]]; exact hη ⟨hyB, hy0⟩
                · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] x' := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx0)
                  have hc_at : ContinuousWithinAt (fun y' : ℝ => e.η ((a : ℝ) + Real.log y')) (Icc 0 1) x' :=
                    ((he a).2.2.1 _ (by have := Real.log_nonpos hx'.1 hx'.2; linarith)).comp
                      (continuousAt_const.add (Real.continuousAt_log hx0.ne')).continuousWithinAt
                      (fun y' hy => by have := Real.log_nonpos hy.1 hy.2; linarith)
                  exact hc_at.congr_of_eventuallyEq
                    (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun y' hy => by simp [φ, not_le.2 hy.2])
                    (by simp [φ, not_le.2 hx0])
              have himg : φ '' Icc 0 1 = e.trace a := by
                ext z; constructor
                · rintro ⟨x', hx', rfl⟩
                  rcases eq_or_lt_of_le hx'.1 with rfl | hx0
                  · exact Or.inl (by simp [φ])
                  · right; exact ⟨(a : ℝ) + Real.log x', by have := Real.log_nonpos hx'.1 hx'.2; linarith, by simp [φ, not_le.2 hx0]⟩
                · rintro (rfl | ⟨r', hr', rfl⟩)
                  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
                  · refine ⟨Real.exp (r' - a), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
                    simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
              rw [← himg]; exact isCompact_Icc.image_of_continuousOn hφc
            have hopen : IsOpen (pt '' e.trace a)ᶜ := (hcomp_tr.image OnePoint.continuous_coe).isClosed.isOpen_compl
            have hcc : IsOpen (connectedComponentIn (pt '' e.trace a)ᶜ (pt (e.η s₀))) := hopen.connectedComponentIn
            obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hfr) _
              (hcc.mem_nhds (mem_connectedComponentIn hnot_pt))
            have hmem_dom : pt (e.η s₀) ∈ e.domain a := by
              show _ ∈ connectedComponentIn (pt '' e.trace a)ᶜ pole
              rw [← connectedComponentIn_eq hz2, connectedComponentIn_eq hz1]; exact mem_connectedComponentIn hnot_pt
            exact (hf_a.1.1.2.1.1.frontier_eq ▸ hfr).2 hmem_dom
          obtain ⟨w, hw, heqw⟩ := hmem_tr
          exact hnot_tr (OnePoint.coe_injective heqw ▸ hw)
        let j_s : ℤ := side.select 1 0
        have hin_s : ∀ x ∈ Ioo (0 : ℝ) 1 ∪ {1}, G x = pt (e.η s₀) → radialCoverInv W r (θ x) ∈ liftedStrand W r j_s := by
          intro x hx hgx
          have hx01 : x ∈ Icc (0 : ℝ) 1 := by rcases hx with h | rfl; exact Ioo_subset_Icc_self h; exact ⟨zero_le_one, le_rfl⟩
          have hxpos : 0 < x := by rcases hx with h | rfl; exact h.1; exact zero_lt_one
          rcases hpf.interval_image 0 (hθ_in x hx01) with (h0 | hb) | h1
          · cases side with
            | left =>
              have hθgt : liftedForce W g r 0 < θ x := by dsimp [θ, Side.select]; nlinarith [hX.1]
              exact (hpf.after_force 0 (θ x) ⟨hθgt, (hθ_in x hx01).2⟩ (liftedStrand_subset_left le_rfl h0)).elim
            | right => exact h0
          · exact (hnot_base x hgx hb).elim
          · cases side with
            | left => exact h1
            | right =>
              have hθlt : θ x < liftedForce W g r 0 := by dsimp [θ, Side.select, fullTurn]; nlinarith [hX.2]
              exact (hpf.before_force 0 (θ x) ⟨(hθ_in x hx01).1, hθlt⟩ (liftedStrand_subset_right le_rfl h1)).elim
        have h1_s := hin_s u₁ (by rcases eq_or_lt_of_le hu₁.2 with rfl | hl; exact Or.inr rfl; exact Or.inl ⟨hu1_pos, hl⟩) hzeq.symm
        have h2_s := hin_s u₂ (by rcases eq_or_lt_of_le hu₂.2 with rfl | hl; exact Or.inr rfl; exact Or.inl ⟨hu2_pos, hl⟩) (heq.symm.trans hzeq.symm)
        obtain ⟨q₁, hq₁, hq₁eq⟩ := h1_s
        obtain ⟨q₂, hq₂, hq₂eq⟩ := h2_s
        have hphys1 : pt (e.η ((a : ℝ) + q₁)) = pt (e.η s₀) := by
          rw [← inv_coverTip_shift he hat hq₁.2 j_s, hq₁eq, ← hG_eq_θ u₁]; exact hzeq.symm
        have hphys2 : pt (e.η ((a : ℝ) + q₂)) = pt (e.η s₀) := by
          rw [← inv_coverTip_shift he hat hq₂.2 j_s, hq₂eq, ← hG_eq_θ u₂]; exact heq.symm.trans hzeq.symm
        have hq1_le : (a : ℝ) + q₁ ≤ t := by have := (NNReal.coe_le_coe.2 hq₁.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith
        have hq2_le : (a : ℝ) + q₂ ≤ t := by have := (NNReal.coe_le_coe.2 hq₂.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith
        have hq12 : q₁ = q₂ := NNReal.coe_injective (by
          have := hη_inj hq1_le hq2_le (OnePoint.coe_injective (hphys1.trans hphys2.symm)); linarith)
        have hθeq := hpf.interval_inj 0 (hθ_in u₁ hu₁) (hθ_in u₂ hu₂) (hq₁eq.symm.trans (by rw [hq12]; exact hq₂eq))
        have hcoef : e.X t - side.select 0 fullTurn ≠ 0 := by
          cases side <;> simp [Side.select] <;> linarith [hX.1, hX.2]
        exact hlt.ne (mul_right_cancel₀ hcoef (by dsimp [θ] at hθeq; linarith))
    -- Now `G` and `prefixTo t` are both continuous injective maps on `Icc 0 1` with the SAME endpoints (`pt 0`, `pt (e.η t)`)
    -- and `G '' Icc 0 1 ⊆ (prefixTo t).trace`, hence `OuterArc e t side = e.prefixTo t` via `N5_2.ofFun_comp`!
    let F : ℝ → Sph := fun u => if u ≤ 0 then pt 0 else pt (e.η (t + Real.log u))
    have hFc : ContinuousOn F (Icc 0 1) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · rw [ContinuousWithinAt, show F 0 = pt 0 by simp [F]]
        have hlim : Tendsto (fun y : ℝ => pt (e.η (t + Real.log y))) (𝓝[>] 0) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp ((he t).1.comp (tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero))
        exact tendsto_nhdsWithin_iff_subtype.2 (by
          -- Direct `nhds` check for `F` at `0`:
          have h0 : Tendsto (fun y : ℝ => if y ≤ 0 then (0 : ℂ) else e.η (t + Real.log y)) (𝓝[Icc 0 1] 0) (𝓝 0) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1
              (Metric.tendsto_nhds.1 ((he t).1.comp (tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero)) ε hε)
            refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun y ⟨hyB, hyI⟩ => ?_⟩
            rcases eq_or_lt_of_le hyI.1 with rfl | hy0
            · simp [hε]
            · rw [if_neg (not_le.2 hy0)]; exact hη ⟨hyB, hy0⟩
          have h1 := (OnePoint.continuous_coe.tendsto 0).comp h0
          have hEq : (fun y : ℝ => pt (if y ≤ 0 then (0 : ℂ) else e.η (t + Real.log y))) = F := by
            funext y; dsimp [F]; split_ifs <;> rfl
          rw [hEq] at h1
          exact tendsto_nhdsWithin_iff_subtype.1 h1)
      · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] x := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx0)
        have hc_at : ContinuousWithinAt (fun y : ℝ => pt (e.η (t + Real.log y))) (Icc 0 1) x :=
          OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
            (((he t).2.2.1 _ (by have := Real.log_nonpos hx.1 hx.2; linarith)).comp
              (continuousAt_const.add (Real.continuousAt_log hx0.ne')).continuousWithinAt
              (fun y hy => by have := Real.log_nonpos hy.1 hy.2; linarith))
        exact hc_at.congr_of_eventuallyEq
          (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun y hy => by simp [F, not_le.2 hy.2])
          (by simp [F, not_le.2 hx0])
    have hF_inj : InjOn F (Icc 0 1) := by
      intro x₁ hx₁ x₂ hx₂ hfeq
      rcases eq_or_lt_of_le hx₁.1 with rfl | hx₁0 <;> rcases eq_or_lt_of_le hx₂.1 with rfl | hx₂0
      · rfl
      · simp [F, not_le.2 hx₂0] at hfeq
        have hle : t + Real.log x₂ ≤ t := by have := Real.log_nonpos hx₂.1 hx₂.2; linarith
        exact (Complex.exp_ne_zero (l (t + Real.log x₂)) ((hl_exp _ hle).trans (OnePoint.coe_injective hfeq.symm))).elim
      · simp [F, not_le.2 hx₁0] at hfeq
        have hle : t + Real.log x₁ ≤ t := by have := Real.log_nonpos hx₁.1 hx₁.2; linarith
        exact (Complex.exp_ne_zero (l (t + Real.log x₁)) ((hl_exp _ hle).trans (OnePoint.coe_injective hfeq))).elim
      · simp [F, not_le.2 hx₁0, not_le.2 hx₂0] at hfeq
        have h1 : t + Real.log x₁ ≤ t := by have := Real.log_nonpos hx₁.1 hx₁.2; linarith
        have h2 : t + Real.log x₂ ≤ t := by have := Real.log_nonpos hx₂.1 hx₂.2; linarith
        have hlog := hη_inj h1 h2 (OnePoint.coe_injective hfeq)
        exact Real.log_injOn_pos hx₁0 hx₂0 (by linarith)
    have hF_img : F '' Icc 0 1 = pt '' e.trace t := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hx0
        · exact ⟨0, Or.inl rfl, by simp [F]⟩
        · exact ⟨e.η (t + Real.log x), Or.inr ⟨t + Real.log x, by have := Real.log_nonpos hx.1 hx.2; linarith, rfl⟩, by simp [F, not_le.2 hx0]⟩
      · rintro ⟨z, rfl | ⟨s, hs, rfl⟩, rfl⟩
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [F]⟩
        · refine ⟨Real.exp (s - t), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
          simp [F, not_le.2 (Real.exp_pos _), Real.log_exp]
    -- Reparametrize `G = F ∘ φ` and apply `N5_2.ofFun_comp`!
    let φ : ℝ → ℝ := fun x => Classical.epsilon fun y => y ∈ Icc (0 : ℝ) 1 ∧ F y = G x
    have hφ_spec : ∀ x ∈ Icc (0 : ℝ) 1, φ x ∈ Icc (0 : ℝ) 1 ∧ F (φ x) = G x := fun x hx =>
      Classical.epsilon_spec (hF_img.symm.subset (hG_maps hx))
    have hφ0 : φ 0 = 0 := hF_inj (hφ_spec 0 ⟨le_rfl, zero_le_one⟩).1 ⟨le_rfl, zero_le_one⟩
      ((hφ_spec 0 ⟨le_rfl, zero_le_one⟩).2.trans (hG0.trans (by simp [F])))
    have hφ1 : φ 1 = 1 := hF_inj (hφ_spec 1 ⟨zero_le_one, le_rfl⟩).1 ⟨zero_le_one, le_rfl⟩
      ((hφ_spec 1 ⟨zero_le_one, le_rfl⟩).2.trans (hG1.trans (by simp [F])))
    have hφ_inj : InjOn φ (Icc 0 1) := fun x hx y hy heq =>
      hG_inj hx hy ((hφ_spec x hx).2.symm.trans ((congrArg F heq).trans (hφ_spec y hy).2))
    have hφ_cont : ContinuousOn φ (Icc 0 1) := by
      intro x hx
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      by_contra hnot
      have hfreq : ∀ n : ℕ, ∃ y ∈ Icc (0 : ℝ) 1, dist y x < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (φ y) (φ x) := by
        intro n; by_contra hall; push_neg at hall; apply hnot
        exact Metric.mem_nhdsWithin_iff.2 ⟨1 / ((n : ℝ) + 1), by positivity, fun y ⟨hyB, hyI⟩ => hall y hyI hyB⟩
      choose yn hynI hynD hynε using hfreq
      have hyn_lim : Tendsto yn atTop (𝓝 x) := by
        rw [Metric.tendsto_nhds]; intro η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
        refine eventually_atTop.2 ⟨N, fun n hn => (hynD n).trans ?_⟩
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hη).1 (hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hn))); linarith
      obtain ⟨s, hsI, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => (hφ_spec (yn n) (hynI n)).1)
      have hF1 : Tendsto (fun k => F (φ (yn (ψ k)))) atTop (𝓝 (F s)) :=
        (hFc s hsI).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_lim
          (Filter.Eventually.of_forall fun k => (hφ_spec _ (hynI _)).1))
      have hF2 : Tendsto (fun k => G (yn (ψ k))) atTop (𝓝 (G x)) :=
        (hGc x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hyn_lim.comp hψ_mono.tendsto_atTop) (Filter.Eventually.of_forall fun k => hynI _))
      have hEq_f : (fun k => F (φ (yn (ψ k)))) = (fun k => G (yn (ψ k))) := funext fun k => (hφ_spec _ (hynI _)).2
      rw [hEq_f] at hF1
      have hFs : F s = F (φ x) := (tendsto_nhds_unique hF1 hF2).trans (hφ_spec x hx).2.symm
      have hsq : s = φ x := hF_inj hsI (hφ_spec x hx).1 hFs
      have hdist_lim : Tendsto (fun k => dist (φ (yn (ψ k))) (φ x)) atTop (𝓝 0) := by
        simpa [hsq] using (hψ_lim.dist tendsto_const_nhds)
      linarith [le_of_tendsto' hdist_lim fun k => hynε (ψ k)]
    have hφ_mono : MonotoneOn φ (Icc 0 1) := by
      rcases hφ_cont.strictMonoOn_of_injOn_Icc' zero_le_one hφ_inj with hm | hm
      · exact hm.monotoneOn
      · exfalso; have := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one; rw [hφ0, hφ1] at this; linarith
    have hcongr : OuterArc e t side = Curve.ofFun (F ∘ φ) :=
      N1_2.ofFun_congr fun x hx => (hφ_spec x hx).2.symm
    exact hcongr.trans (N5_2.ofFun_comp hFc (fun x hx => (hφ_spec x hx).1) hφ_cont hφ_mono hφ0 hφ1)
  · -- === CASE 2: `R.Nonempty`, with `v = max R < t` and `u = max {r < v | e.η r = e.η v}` ===
    right
    -- 1. Since `e.η '' Icc u v` separates `0` from `∞`, pick a rational `a < u` so negative that
    --    `pt '' e.trace a ∩ closure (e.domain t) = ∅`!
    have h0_not_unb : pt 0 ∉ unboundedComp (e.η '' Icc u v) :=
      zero_notMem_unboundedComp_loop he hl_cont hl_inj hl_exp hu_great.1.1 hv_great.1.1.le hu_great.1.2
    have hloop_comp : IsCompact (e.η '' Icc u v) :=
      isCompact_Icc.image_of_continuousOn (hηc.continuousOn)
    have h0_not_loop : (0 : ℂ) ∉ e.η '' Icc u v := by
      rintro ⟨s, hs, hs0⟩; exact Complex.exp_ne_zero (l s) ((hl_exp s (hs.2.trans hv_great.1.1.le)).trans hs0)
    have hcc0_open : IsOpen (connectedComponentIn (pt '' (e.η '' Icc u v))ᶜ (pt 0)) :=
      (hloop_comp.image OnePoint.continuous_coe).isClosed.isOpen_compl.connectedComponentIn
    have hcc0_mem : pt 0 ∈ connectedComponentIn (pt '' (e.η '' Icc u v))ᶜ (pt 0) :=
      mem_connectedComponentIn fun ⟨w, hw, heq⟩ => h0_not_loop (OnePoint.coe_injective heq ▸ hw)
    have hcc0_disj : Disjoint (connectedComponentIn (pt '' (e.η '' Icc u v))ᶜ (pt 0)) (e.domain t) := by
      rw [Set.disjoint_left]; intro y hy1 hy2
      have hdom_sub : e.domain t ⊆ unboundedComp (e.η '' Icc u v) :=
        connectedComponentIn_mono pole (compl_subset_compl.2 (image_mono fun z ⟨s, hs, hse⟩ =>
          Or.inr ⟨s, hs.2.trans hv_great.1.1.le, hse⟩))
      have hy_unb := hdom_sub hy2
      have heq1 := connectedComponentIn_eq hy1
      have heq2 := connectedComponentIn_eq hy_unb
      have : pt 0 ∈ unboundedComp (e.η '' Icc u v) := by rw [unboundedComp, ← heq2, heq1]; exact hcc0_mem
      exact h0_not_unb this
    -- Pick `ε > 0` so `pt '' ball 0 ε ⊆ connectedComponentIn (pt '' loop)ᶜ (pt 0)`, then pick rational `a < u`
    -- so `e.trace a ⊆ ball 0 ε`!
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.1
      (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hcc0_open.mem_nhds hcc0_mem))
    obtain ⟨M, hM⟩ := eventually_atBot.1 ((he t).1.eventually (Metric.ball_mem_nhds (0 : ℂ) hεpos))
    obtain ⟨a, ha⟩ := exists_rat_lt (min M u)
    have hau : (a : ℝ) < u := ha.trans_le (min_le_right _ _)
    have haM : (a : ℝ) ≤ M := ha.le.trans (min_le_left _ _)
    have hat : (a : ℝ) < t := hau.trans (hu_great.1.1.trans hv_great.1.1)
    have htr_a_disj : Disjoint (pt '' e.trace a) (closure (e.domain t)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ hcl
      have hwB : w ∈ Metric.ball (0 : ℂ) ε := by
        rcases hw with rfl | ⟨s, hs, rfl⟩
        · exact Metric.mem_ball_self hεpos
        · exact hM s (hs.trans haM)
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hcl _ (hcc0_open.mem_nhds (hε hwB))
      exact Set.disjoint_left.1 hcc0_disj hy1 hy2
    -- 2. Apply `PeriodicFrontier` at `(a, r)` where `r := (t - a).toNNReal`!
    let W := (e.inward a).W
    let g : Angle := fun q => 2 * π - e.X ((a : ℝ) + q)
    let r : ℝ≥0 := (t - a).toNNReal
    have hsr : (a : ℝ) + r = t := by dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; ring
    have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have hgen : diskGenerated W r := (((he t).2.2.2 a hat.le).2.2.2 r (by rw [hsr])).1
    have hpf := hPF a hat
    -- No point of `[liftedDriver 0, liftedDriver 1]` can map into `liftedBase W 0` under `radialCoverInv W r`,
    -- because `liftedBase W 0` projects into `pt '' e.trace a`, which is disjoint from `closure (e.domain t)`!
    have hmiss_base : ∀ θ ∈ Icc (liftedDriver W r 0) (liftedDriver W r 1),
        radialCoverInv W r θ ∉ liftedBase W 0 := by
      intro θ _ ⟨y, _, hyeq⟩
      have hcirc : Complex.exp (Complex.I * (y : ℂ)) ∈ circle := by
        rw [circle, mem_sphere_zero_iff_norm, mul_comm]; exact norm_cis y
      have hf_a := (N24_5Ray.atTip_of_generated he a).1
      have hfr_a := ArcNonconstancy.mapsTo_frontier hf_a.1 ⟨_, hcirc, rfl⟩
      have hmem_tr_a : e.inv a (pt (Complex.exp (Complex.I * (y : ℂ)))) ∈ pt '' e.trace a := by
        by_contra hnot
        have hcomp_tr : IsCompact (e.trace a) := by
          let φ : ℝ → ℂ := fun x => if x ≤ 0 then 0 else e.η ((a : ℝ) + Real.log x)
          have hφc : ContinuousOn φ (Icc 0 1) := by
            intro x hx
            rcases eq_or_lt_of_le hx.1 with rfl | hx0
            · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
              have hlim : Tendsto (fun y' : ℝ => e.η ((a : ℝ) + Real.log y')) (𝓝[>] 0) (𝓝 0) :=
                (he a).1.comp (tendsto_atBot_add_const_left _ (a : ℝ) Real.tendsto_log_nhdsGT_zero)
              rw [Metric.tendsto_nhds] at hlim ⊢
              intro ε' hε'
              obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε' hε')
              refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun y' ⟨hyB, hyI⟩ => ?_⟩
              rcases eq_or_lt_of_le hyI.1 with rfl | hy0
              · simp [φ, hε']
              · rw [show φ y' = e.η ((a : ℝ) + Real.log y') by simp [φ, not_le.2 hy0]]; exact hη ⟨hyB, hy0⟩
            · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] x := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx0)
              have hc_at : ContinuousWithinAt (fun y' : ℝ => e.η ((a : ℝ) + Real.log y')) (Icc 0 1) x :=
                ((he a).2.2.1 _ (by have := Real.log_nonpos hx.1 hx.2; linarith)).comp
                  (continuousAt_const.add (Real.continuousAt_log hx0.ne')).continuousWithinAt
                  (fun y' hy => by have := Real.log_nonpos hy.1 hy.2; linarith)
              exact hc_at.congr_of_eventuallyEq
                (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun y' hy => by simp [φ, not_le.2 hy.2])
                (by simp [φ, not_le.2 hx0])
          have himg : φ '' Icc 0 1 = e.trace a := by
            ext z; constructor
            · rintro ⟨x, hx, rfl⟩
              rcases eq_or_lt_of_le hx.1 with rfl | hx0
              · exact Or.inl (by simp [φ])
              · right; exact ⟨(a : ℝ) + Real.log x, by have := Real.log_nonpos hx.1 hx.2; linarith, by simp [φ, not_le.2 hx0]⟩
            · rintro (rfl | ⟨r', hr', rfl⟩)
              · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
              · refine ⟨Real.exp (r' - a), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
                simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
          rw [← himg]; exact isCompact_Icc.image_of_continuousOn hφc
        have hopen : IsOpen (pt '' e.trace a)ᶜ := (hcomp_tr.image OnePoint.continuous_coe).isClosed.isOpen_compl
        have hcc : IsOpen (connectedComponentIn (pt '' e.trace a)ᶜ (e.inv a (pt (Complex.exp (Complex.I * (y : ℂ)))))) :=
          hopen.connectedComponentIn
        obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hfr_a) _
          (hcc.mem_nhds (mem_connectedComponentIn hnot))
        have hmem_dom : e.inv a (pt (Complex.exp (Complex.I * (y : ℂ)))) ∈ e.domain a := by
          show _ ∈ connectedComponentIn (pt '' e.trace a)ᶜ pole
          rw [← connectedComponentIn_eq hz2, connectedComponentIn_eq hz1]; exact mem_connectedComponentIn hnot
        exact (hf_a.1.1.2.1.1.frontier_eq ▸ hfr_a).2 hmem_dom
      have hmem_cl_t : e.inv t (cpt θ) ∈ closure (e.domain t) := by
        have hf_t := (N24_5Ray.atTip_of_generated he t).1
        exact frontier_subset_closure (ArcNonconstancy.mapsTo_frontier hf_t.1 ⟨cis θ, mem_sphere_zero_iff_norm.2 (norm_cis _), rfl⟩)
      rw [inv_cpt_eq_coverInv he hat θ, ← hyeq] at hmem_cl_t
      exact Set.disjoint_left.1 htr_a_disj hmem_tr_a hmem_cl_t
    -- 3. Therefore `radialCoverInv W r` maps `[liftedDriver 0, liftedForce 0]` into `liftedStrand W r 0`
    --    and `[liftedForce 0, liftedDriver 1]` into `liftedStrand W r 1`!
    let θ_f : ℝ := liftedForce W g r 0
    have hθ_gt : liftedDriver W r 0 < θ_f := by
      dsimp [θ_f, liftedForce, liftedDriver, g]; rw [hsr]; linarith [hX.2]
    have hθ_lt : θ_f < liftedDriver W r 1 := by
      dsimp [θ_f, liftedForce, liftedDriver, g]; rw [hsr]; push_cast; linarith [hX.1]
    have hcont_cov : ContinuousOn (fun θ : ℝ => radialCoverInv W r θ) (Icc (liftedDriver W r 0) (liftedDriver W r 1)) :=
      (radialCoverInv_spec hW hgen).1.comp Complex.continuous_ofReal.continuousOn fun _ _ => by simp
    have hmaps_L : MapsTo (fun θ : ℝ => radialCoverInv W r θ) (Icc (liftedDriver W r 0) θ_f) (liftedStrand W r 0) := by
      intro θ hθ
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · have hcl_S0 : IsClosed (liftedStrand W r 0) :=
          (isCompact_Icc.image ((continuous_inward_coverTip he a).add continuous_const)).isClosed
        have hcl_pre : θ_f ∈ closure (Ico (liftedDriver W r 0) θ_f) := by
          rw [closure_Ico hθ_gt.ne]; exact right_mem_Icc.2 hθ_gt.le
        haveI : (𝓝[Ico (liftedDriver W r 0) θ_f] θ_f).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl_pre
        have hlim := ((hcont_cov θ_f ⟨hθ_gt.le, hθ_lt.le⟩).mono fun x hx => ⟨hx.1, hx.2.le.trans hθ_lt.le⟩).tendsto
        refine hcl_S0.mem_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
        rcases hpf.interval_image 0 ⟨hx.1, hx.2.le.trans hθ_lt.le⟩ with (h0 | hb) | h1
        · exact h0
        · exact (hmiss_base x ⟨hx.1, hx.2.le.trans hθ_lt.le⟩ hb).elim
        · exact (hpf.before_force 0 x hx (liftedStrand_subset_right le_rfl h1)).elim
      · rcases hpf.interval_image 0 ⟨hθ.1, hlt.le.trans hθ_lt.le⟩ with (h0 | hb) | h1
        · exact h0
        · exact (hmiss_base θ ⟨hθ.1, hlt.le.trans hθ_lt.le⟩ hb).elim
        · exact (hpf.before_force 0 θ ⟨hθ.1, hlt⟩ (liftedStrand_subset_right le_rfl h1)).elim
    have hmaps_R : MapsTo (fun θ : ℝ => radialCoverInv W r θ) (Icc θ_f (liftedDriver W r 1)) (liftedStrand W r 1) := by
      intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hgt
      · have hcl_S1 : IsClosed (liftedStrand W r 1) :=
          (isCompact_Icc.image ((continuous_inward_coverTip he a).add continuous_const)).isClosed
        have hcl_pre : θ_f ∈ closure (Ioc θ_f (liftedDriver W r 1)) := by
          rw [closure_Ioc hθ_lt.ne]; exact left_mem_Icc.2 hθ_lt.le
        haveI : (𝓝[Ioc θ_f (liftedDriver W r 1)] θ_f).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl_pre
        have hlim := ((hcont_cov θ_f ⟨hθ_gt.le, hθ_lt.le⟩).mono fun x hx => ⟨hθ_gt.le.trans hx.1.le, hx.2⟩).tendsto
        refine hcl_S1.mem_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
        rcases hpf.interval_image 0 ⟨hθ_gt.le.trans hx.1.le, hx.2⟩ with (h0 | hb) | h1
        · exact (hpf.after_force 0 x hx (liftedStrand_subset_left le_rfl h0)).elim
        · exact (hmiss_base x ⟨hθ_gt.le.trans hx.1.le, hx.2⟩ hb).elim
        · exact h1
      · rcases hpf.interval_image 0 ⟨hθ_gt.le.trans hgt.le, hθ.2⟩ with (h0 | hb) | h1
        · exact (hpf.after_force 0 θ ⟨hgt, hθ.2⟩ (liftedStrand_subset_left le_rfl h0)).elim
        · exact (hmiss_base θ ⟨hθ_gt.le.trans hgt.le, hθ.2⟩ hb).elim
        · exact h1
    -- 4. Extract `q₁, q₂ ∈ Icc 0 r` with `radialCoverTip W q₁ + 0 = radialCoverInv W r θ_f = radialCoverTip W q₂ + 2π`!
    obtain ⟨q₁, hq₁, hq₁eq⟩ := hmaps_L (right_mem_Icc.2 hθ_gt.le)
    obtain ⟨q₂, hq₂, hq₂eq⟩ := hmaps_R (left_mem_Icc.2 hθ_lt.le)
    let r₁ : ℝ := (a : ℝ) + q₁
    let r₂ : ℝ := (a : ℝ) + q₂
    have hr₁_le : r₁ ≤ t := by
      have := (NNReal.coe_le_coe.2 hq₁.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); dsimp [r₁]; linarith
    have hr₂_le : r₂ ≤ t := by
      have := (NNReal.coe_le_coe.2 hq₂.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); dsimp [r₂]; linarith
    have htip_eq1 : e.inv t (cpt (e.v t)) = pt (e.η r₁) := by
      have hcis := cis_liftedForce_eq_cis_v a t hat 0
      change cis θ_f = cis (e.v t) at hcis
      rw [show cpt (e.v t) = cpt θ_f from congrArg pt hcis.symm, inv_cpt_eq_coverInv he hat θ_f, ← hq₁eq]
      exact inv_coverTip_shift he hat hq₁.2 0
    have htip_eq2 : e.inv t (cpt (e.v t)) = pt (e.η r₂) := by
      have hcis := cis_liftedForce_eq_cis_v a t hat 0
      change cis θ_f = cis (e.v t) at hcis
      rw [show cpt (e.v t) = cpt θ_f from congrArg pt hcis.symm, inv_cpt_eq_coverInv he hat θ_f, ← hq₂eq]
      exact inv_coverTip_shift he hat hq₂.2 1
    have hη12 : e.η r₁ = e.η r₂ := OnePoint.coe_injective (htip_eq1.symm.trans htip_eq2)
    have hq12_ne : q₁ ≠ q₂ := by
      intro heq; subst heq
      have := hq₁eq.trans hq₂eq.symm
      simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero, Int.cast_one, mul_one] at this
      have hre := congrArg Complex.re this; simp at hre; linarith [Real.pi_pos]
    have hr12_ne : r₁ ≠ r₂ := fun h => hq12_ne (NNReal.coe_injective (by dsimp [r₁, r₂] at h; linarith))
    have hr₁_lt : r₁ < t := lt_of_le_of_ne hr₁_le fun h => by
      rcases lt_or_gt_of_ne hr12_ne with h1 | h2
      · exact hfresh.2 ⟨r₂, h ▸ h1, hη12.symm⟩ -- impossible since `r₁ = t` and `r₂ < t`
      · exact not_lt_of_ge hr₂_le (h ▸ h2)
    have hr₂_lt : r₂ < t := lt_of_le_of_ne hr₂_le fun h => by
      rcases lt_or_gt_of_ne hr12_ne with h1 | h2
      · exact hfresh.2 ⟨r₁, h ▸ h1, hη12⟩
      · exact not_lt_of_ge hr₁_le (h ▸ h2)
    have hq₁_lt : q₁ < r := by rw [← NNReal.coe_lt_coe]; dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; dsimp [r₁] at hr₁_lt; linarith
    have hq₂_lt : q₂ < r := by rw [← NNReal.coe_lt_coe]; dsimp [r]; rw [Real.coe_toNNReal _ (sub_nonneg.2 hat.le)]; dsimp [r₂] at hr₂_lt; linarith
    -- 5. Compute the EXACT images of `[liftedDriver 0, θ_f]` and `[θ_f, liftedDriver 1]` inside `liftedStrand 0` and `liftedStrand 1`
    --    and identify `OuterArc e t .right = e.portion r₁ t` and `OuterArc e t .left = e.portion r₂ t`!
    have hcover_end0 : radialCoverInv W r (liftedDriver W r 0) = radialCoverTip W r + (2 * π * ((0 : ℤ) : ℝ) : ℝ) := by
      simp [liftedDriver, radialCoverTip]
    have hcover_end1 : radialCoverInv W r (liftedDriver W r 1) = radialCoverTip W r + (2 * π * ((1 : ℤ) : ℝ) : ℝ) := by
      have hper := (radialCoverInv_spec hW hgen).2.2.2.2.2.2 (W r : ℂ) 1
      unfold liftedDriver radialCoverTip; push_cast at hper ⊢; exact hper
    -- Helper: continuous injection on `[0, 1]` into `H '' Icc 0 r` with ends `H q₀` and `H r` lands in `H '' Icc q₀ r`!
    have hsub_seg : ∀ {j : ℤ} {q₀ : ℝ≥0} (hq₀ : q₀ < r) {G : ℝ → ℂ},
        ContinuousOn G (Icc 0 1) → InjOn G (Icc 0 1) →
        MapsTo G (Icc 0 1) (liftedStrand W r j) →
        G 0 = radialCoverTip W q₀ + (2 * π * (j : ℝ) : ℝ) →
        G 1 = radialCoverTip W r + (2 * π * (j : ℝ) : ℝ) →
        MapsTo G (Icc 0 1) ((fun s : ℝ => radialCoverTip W (s - a).toNNReal + (2 * π * (j : ℝ) : ℝ)) '' Icc ((a : ℝ) + q₀) t) ∧
        ∀ s ∈ Ioo ((a : ℝ) + q₀) t, radialCoverTip W (s - a).toNNReal + (2 * π * (j : ℝ) : ℝ) ∈ G '' Ioo 0 1 := by
      intro j q₀ hq₀ G hGc hGi hGmaps hG0 hG1
      let H : ℝ → ℂ := fun s => radialCoverTip W (s - a).toNNReal + (2 * π * (j : ℝ) : ℝ)
      have hHc : ContinuousOn H (Icc (a : ℝ) t) :=
        (((continuous_inward_coverTip he a).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).add continuous_const).continuousOn
      have hHi : InjOn H (Icc (a : ℝ) t) := fun s₁ hs₁ s₂ hs₂ heq => by
        have h1 : radialCoverTip W (s₁ - a).toNNReal = radialCoverTip W (s₂ - a).toNNReal := add_right_cancel heq
        have h2 := hpf.lift_inj
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hs₁.2 a)⟩
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hs₂.2 a)⟩ h1
        have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
        rw [Real.coe_toNNReal _ (sub_nonneg.2 hs₁.1), Real.coe_toNNReal _ (sub_nonneg.2 hs₂.1)] at h3
        linarith
      have hstrand_eq : liftedStrand W r j = H '' Icc (a : ℝ) t := by
        ext z; constructor
        · rintro ⟨q, hq, rfl⟩
          refine ⟨(a : ℝ) + q, ⟨by linarith [q.2], by
            have := (NNReal.coe_le_coe.2 hq.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith⟩, ?_⟩
          dsimp [H]; simp [add_sub_cancel_left]
        · rintro ⟨s, hs, rfl⟩
          exact ⟨(s - a).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hs.2 a)⟩, rfl⟩
      -- Pull back `G` via `H⁻¹` to a continuous injective `f : Icc 0 1 → Icc a t` with `f 0 = a + q₀`, `f 1 = t`!
      let f : ℝ → ℝ := fun x => Classical.epsilon fun s => s ∈ Icc (a : ℝ) t ∧ H s = G x
      have hf_spec : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (a : ℝ) t ∧ H (f x) = G x := fun x hx =>
        Classical.epsilon_spec (hstrand_eq ▸ hGmaps hx)
      have hq₀_in : (a : ℝ) + q₀ ∈ Icc (a : ℝ) t := ⟨by linarith [q₀.2], by
        have := (NNReal.coe_le_coe.2 hq₀.le).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith⟩
      have hf0 : f 0 = (a : ℝ) + q₀ := hHi (hf_spec 0 ⟨le_rfl, zero_le_one⟩).1 hq₀_in
        ((hf_spec 0 ⟨le_rfl, zero_le_one⟩).2.trans (hG0.trans (by dsimp [H]; simp [add_sub_cancel_left])))
      have hf1 : f 1 = t := hHi (hf_spec 1 ⟨zero_le_one, le_rfl⟩).1 (right_mem_Icc.2 hat.le)
        ((hf_spec 1 ⟨zero_le_one, le_rfl⟩).2.trans (hG1.trans (by dsimp [H]; rfl)))
      have hf_inj : InjOn f (Icc 0 1) := fun x hx y hy heq =>
        hGi hx hy ((hf_spec x hx).2.symm.trans ((congrArg H heq).trans (hf_spec y hy).2))
      have hf_cont : ContinuousOn f (Icc 0 1) := by
        intro x hx; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε' hε'
        by_contra hnot
        have hfreq : ∀ n : ℕ, ∃ y ∈ Icc (0 : ℝ) 1, dist y x < 1 / ((n : ℝ) + 1) ∧ ε' ≤ dist (f y) (f x) := by
          intro n; by_contra hall; push_neg at hall; apply hnot
          exact Metric.mem_nhdsWithin_iff.2 ⟨1 / ((n : ℝ) + 1), by positivity, fun y ⟨hyB, hyI⟩ => hall y hyI hyB⟩
        choose yn hynI hynD hynε using hfreq
        have hyn_lim : Tendsto yn atTop (𝓝 x) := by
          rw [Metric.tendsto_nhds]; intro η hη
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
          refine eventually_atTop.2 ⟨N, fun n hn => (hynD n).trans ?_⟩
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hη).1 (hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hn))); linarith
        obtain ⟨s, hsI, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => (hf_spec (yn n) (hynI n)).1)
        have hH1 : Tendsto (fun k => H (f (yn (ψ k)))) atTop (𝓝 (H s)) :=
          (hHc s hsI).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_lim
            (Filter.Eventually.of_forall fun k => (hf_spec _ (hynI _)).1))
        have hH2 : Tendsto (fun k => G (yn (ψ k))) atTop (𝓝 (G x)) :=
          (hGc x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hyn_lim.comp hψ_mono.tendsto_atTop) (Filter.Eventually.of_forall fun k => hynI _))
        have hEq_f : (fun k => H (f (yn (ψ k)))) = (fun k => G (yn (ψ k))) := funext fun k => (hf_spec _ (hynI _)).2
        rw [hEq_f] at hH1
        have hsq : s = f x := hHi hsI (hf_spec x hx).1 ((tendsto_nhds_unique hH1 hH2).trans (hf_spec x hx).2.symm)
        have hdist_lim : Tendsto (fun k => dist (f (yn (ψ k))) (f x)) atTop (𝓝 0) := by
          simpa [hsq] using (hψ_lim.dist tendsto_const_nhds)
        linarith [le_of_tendsto' hdist_lim fun k => hynε (ψ k)]
      have hq₀_lt_t : (a : ℝ) + q₀ < t := by
        have := (NNReal.coe_lt_coe.2 hq₀).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hat.le)); linarith
      have hf_smono : StrictMonoOn f (Icc 0 1) := by
        rcases hf_cont.strictMonoOn_of_injOn_Icc' zero_le_one hf_inj with hm | hm
        · exact hm
        · exfalso; have := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one; rw [hf0, hf1] at this; linarith
      refine ⟨fun x hx => ⟨f x, ⟨hf0 ▸ hf_smono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1,
        hf1 ▸ hf_smono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2⟩, (hf_spec x hx).2⟩, fun s hs => ?_⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc zero_le_one hf_cont ⟨hf0 ▸ hs.1.le, hf1 ▸ hs.2.le⟩
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hx.1 fun h => by subst h; linarith [hf0, hs.1],
          lt_of_le_of_ne hx.2 fun h => by subst h; linarith [hf1, hs.2]⟩
      exact ⟨x, hx_oo, (hf_spec x hx).2.symm.trans (congrArg H hfx)⟩
    -- Apply `hsub_seg` to BOTH `G_right` (`before_force`, `j = 0`, `q₀ = q₁`) and `G_left` (`after_force`, `j = 1`, `q₀ = q₂`)!
    let G_R : ℝ → ℂ := fun x => radialCoverInv W r (θ_f + x * (e.X t - fullTurn))
    let G_L : ℝ → ℂ := fun x => radialCoverInv W r (θ_f + x * e.X t)
    have hθR_in : ∀ x ∈ Icc (0 : ℝ) 1, θ_f + x * (e.X t - fullTurn) ∈ Icc (liftedDriver W r 0) θ_f := fun x hx => by
      dsimp [θ_f, liftedForce, liftedDriver, g, fullTurn]; rw [hsr]
      exact ⟨by nlinarith [hx.1, hx.2, hX.1, hX.2], by nlinarith [hx.1, hx.2, hX.1, hX.2]⟩
    have hθL_in : ∀ x ∈ Icc (0 : ℝ) 1, θ_f + x * e.X t ∈ Icc θ_f (liftedDriver W r 1) := fun x hx => by
      dsimp [θ_f, liftedForce, liftedDriver, g, fullTurn]; rw [hsr]; push_cast
      exact ⟨by nlinarith [hx.1, hx.2, hX.1, hX.2], by nlinarith [hx.1, hx.2, hX.1, hX.2]⟩
    have hGR_seg := hsub_seg (j := 0) hq₁_lt (G := G_R)
      (hcont_cov.comp (by fun_prop) fun x hx => ⟨(hθR_in x hx).1, (hθR_in x hx).2.trans hθ_lt.le⟩)
      (fun x hx y hy heq => by
        have := hpf.interval_inj 0 ⟨(hθR_in x hx).1, (hθR_in x hx).2.trans hθ_lt.le⟩
          ⟨(hθR_in y hy).1, (hθR_in y hy).2.trans hθ_lt.le⟩ heq
        have hne : e.X t - fullTurn ≠ 0 := (sub_neg.2 hX.2).ne
        exact mul_right_cancel₀ hne (by linarith))
      (fun x hx => hmaps_L (hθR_in x hx))
      (by dsimp [G_R]; rw [zero_mul, add_zero]; exact hq₁eq.symm)
      (by
        have h1 : θ_f + 1 * (e.X t - fullTurn) = liftedDriver W r 0 := by
          dsimp [θ_f, liftedForce, liftedDriver, g, fullTurn]; rw [hsr]; ring
        dsimp [G_R]; rw [h1]; exact hcover_end0)
    have hGL_seg := hsub_seg (j := 1) hq₂_lt (G := G_L)
      (hcont_cov.comp (by fun_prop) fun x hx => ⟨hθ_gt.le.trans (hθL_in x hx).1, (hθL_in x hx).2⟩)
      (fun x hx y hy heq => by
        have := hpf.interval_inj 0 ⟨hθ_gt.le.trans (hθL_in x hx).1, (hθL_in x hx).2⟩
          ⟨hθ_gt.le.trans (hθL_in y hy).1, (hθL_in y hy).2⟩ heq
        exact mul_right_cancel₀ hX.1.ne' (by linarith))
      (fun x hx => hmaps_R (hθL_in x hx))
      (by dsimp [G_L]; rw [zero_mul, add_zero]; exact hq₂eq.symm)
      (by
        have h1 : θ_f + 1 * e.X t = liftedDriver W r 1 := by
          dsimp [θ_f, liftedForce, liftedDriver, g, fullTurn]; rw [hsr]; push_cast; ring
        dsimp [G_L]; rw [h1]; exact hcover_end1)
    -- Deduce `OuterArc e t .right = e.portion r₁ t` and `OuterArc e t .left = e.portion r₂ t` via `curve_ofFun_eq_of_cover_arc`!
    have hP_cont : ContinuousOn (fun z : ℂ => e.inv a (pt (Complex.exp (Complex.I * z)))) {z : ℂ | 0 ≤ z.im} := by
      have hf_a := (N24_5Ray.atTip_of_generated he a).1
      refine hf_a.1.2.comp (OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_
      intro z hz
      have hnorm : ‖Complex.exp (Complex.I * z)‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Real.exp_le_one_iff]
        linarith [show (0 : ℝ) ≤ z.im from hz]
      have hmem : Complex.exp (Complex.I * z) ∈ closure D := by
        rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]; exact hnorm
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hmem, rfl⟩
    have hOuter_R : OuterArc e t .right = e.portion r₁ t := by
      let H : ℝ → ℂ := fun s => radialCoverTip W (s - a).toNNReal + (2 * π * ((0 : ℤ) : ℝ) : ℝ)
      let P : ℂ → Sph := fun z => e.inv a (pt (Complex.exp (Complex.I * z)))
      have hHc : ContinuousOn H (Icc r₁ t) :=
        (((continuous_inward_coverTip he a).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).add continuous_const).continuousOn
      have hHi : InjOn H (Icc r₁ t) := fun s₁ hs₁ s₂ hs₂ heq => by
        have h1 : radialCoverTip W (s₁ - a).toNNReal = radialCoverTip W (s₂ - a).toNNReal := add_right_cancel heq
        have h2 := hpf.lift_inj
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hs₁.2 a)⟩
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hs₂.2 a)⟩ h1
        have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
        rw [Real.coe_toNNReal _ (sub_nonneg.2 ((by linarith [q₁.2] : (a : ℝ) ≤ r₁).trans hs₁.1)),
          Real.coe_toNNReal _ (sub_nonneg.2 ((by linarith [q₁.2] : (a : ℝ) ≤ r₁).trans hs₂.1))] at h3
        linarith
      have hPc : ContinuousOn P (H '' Icc r₁ t) := hP_cont.mono fun _ ⟨s, hs, hse⟩ => by
        rw [← hse]; dsimp [H]
        have hgen_s : diskGenerated W (s - a).toNNReal :=
          (((he t).2.2.2 a hat.le).2.2.2 (s - a).toNNReal (by
            rw [Real.coe_toNNReal _ (sub_nonneg.2 ((by linarith [q₁.2] : (a : ℝ) ≤ r₁).trans hs.1))]; linarith [hs.2])).1
        simpa using radialCoverTip_im_nonneg hW hgen_s
      have hG_eq : OuterArc e t .right = Curve.ofFun (fun x => P (G_R x)) := by
        apply N1_2.ofFun_congr; intro x _
        have hcis : cis (e.v t + x * (e.X t - fullTurn)) = cis (θ_f + x * (e.X t - fullTurn)) := by
          have hadd : ∀ y₁ y₂ : ℝ, cis (y₁ + y₂) = cis y₁ * cis y₂ := fun y₁ y₂ => by
            unfold cis; push_cast; rw [add_mul, Complex.exp_add]
          rw [hadd, hadd, cis_liftedForce_eq_cis_v a t hat 0]
        change e.inv t (cpt (e.v t + x * (e.X t - fullTurn))) = P (G_R x)
        rw [show cpt (e.v t + x * (e.X t - fullTurn)) = cpt (θ_f + x * (e.X t - fullTurn)) from congrArg pt hcis]
        exact inv_cpt_eq_coverInv he hat _
      have hP_eq : Curve.ofFun (fun x => P (H (r₁ + (t - r₁) * x))) = e.portion r₁ t := by
        apply N1_2.ofFun_congr; intro x hx
        have hle : r₁ + (t - r₁) * x ≤ t := by nlinarith [hx.1, hx.2, hr₁_lt]
        have hge : (a : ℝ) ≤ r₁ + (t - r₁) * x := by nlinarith [hx.1, q₁.2, hr₁_lt]
        have hqle : (r₁ + (t - r₁) * x - a).toNNReal ≤ r := Real.toNNReal_le_toNNReal (sub_le_sub_right hle a)
        have := inv_coverTip_shift he hat hqle 0
        dsimp [P, H] at this ⊢
        rw [this, Real.coe_toNNReal _ (sub_nonneg.2 hge), add_sub_cancel]
      rw [hG_eq, ← hP_eq]
      exact curve_ofFun_eq_of_cover_arc hr₁_lt hHc hHi hPc
        (hcont_cov.comp (by fun_prop) fun x hx => ⟨(hθR_in x hx).1, (hθR_in x hx).2.trans hθ_lt.le⟩)
        (fun x hx y hy heq => by
          have := hpf.interval_inj 0 ⟨(hθR_in x hx).1, (hθR_in x hx).2.trans hθ_lt.le⟩
            ⟨(hθR_in y hy).1, (hθR_in y hy).2.trans hθ_lt.le⟩ heq
          exact mul_right_cancel₀ (sub_neg.2 hX.2).ne (by linarith))
        hGR_seg.1
        (by dsimp [G_R, H, r₁]; rw [zero_mul, add_zero, add_sub_cancel_left]; simpa using hq₁eq.symm)
        (by
          have h1 : θ_f + 1 * (e.X t - fullTurn) = liftedDriver W r 0 := by
            dsimp [θ_f, liftedForce, liftedDriver, g, fullTurn]; rw [hsr]; ring
          dsimp [G_R, H]; rw [h1]; exact hcover_end0)
    have hOuter_L : OuterArc e t .left = e.portion r₂ t := by
      let H : ℝ → ℂ := fun s => radialCoverTip W (s - a).toNNReal + (2 * π * ((1 : ℤ) : ℝ) : ℝ)
      let P : ℂ → Sph := fun z => e.inv a (pt (Complex.exp (Complex.I * z)))
      have hHc : ContinuousOn H (Icc r₂ t) :=
        (((continuous_inward_coverTip he a).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).add continuous_const).continuousOn
      have hHi : InjOn H (Icc r₂ t) := fun s₁ hs₁ s₂ hs₂ heq => by
        have h1 : radialCoverTip W (s₁ - a).toNNReal = radialCoverTip W (s₂ - a).toNNReal := add_right_cancel heq
        have h2 := hpf.lift_inj
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hs₁.2 a)⟩
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hs₂.2 a)⟩ h1
        have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
        rw [Real.coe_toNNReal _ (sub_nonneg.2 ((by linarith [q₂.2] : (a : ℝ) ≤ r₂).trans hs₁.1)),
          Real.coe_toNNReal _ (sub_nonneg.2 ((by linarith [q₂.2] : (a : ℝ) ≤ r₂).trans hs₂.1))] at h3
        linarith
      have hPc : ContinuousOn P (H '' Icc r₂ t) := hP_cont.mono fun _ ⟨s, hs, hse⟩ => by
        rw [← hse]; dsimp [H]
        have hgen_s : diskGenerated W (s - a).toNNReal :=
          (((he t).2.2.2 a hat.le).2.2.2 (s - a).toNNReal (by
            rw [Real.coe_toNNReal _ (sub_nonneg.2 ((by linarith [q₂.2] : (a : ℝ) ≤ r₂).trans hs.1))]; linarith [hs.2])).1
        simpa using radialCoverTip_im_nonneg hW hgen_s
      have hG_eq : OuterArc e t .left = Curve.ofFun (fun x => P (G_L x)) := by
        apply N1_2.ofFun_congr; intro x _
        have hcis : cis (e.v t + x * (e.X t - 0)) = cis (θ_f + x * e.X t) := by
          rw [sub_zero]
          have hadd : ∀ y₁ y₂ : ℝ, cis (y₁ + y₂) = cis y₁ * cis y₂ := fun y₁ y₂ => by
            unfold cis; push_cast; rw [add_mul, Complex.exp_add]
          rw [hadd, hadd, cis_liftedForce_eq_cis_v a t hat 0]
        change e.inv t (cpt (e.v t + x * (e.X t - 0))) = P (G_L x)
        rw [show cpt (e.v t + x * (e.X t - 0)) = cpt (θ_f + x * e.X t) from congrArg pt hcis]
        exact inv_cpt_eq_coverInv he hat _
      have hP_eq : Curve.ofFun (fun x => P (H (r₂ + (t - r₂) * x))) = e.portion r₂ t := by
        apply N1_2.ofFun_congr; intro x hx
        have hle : r₂ + (t - r₂) * x ≤ t := by nlinarith [hx.1, hx.2, hr₂_lt]
        have hge : (a : ℝ) ≤ r₂ + (t - r₂) * x := by nlinarith [hx.1, q₂.2, hr₂_lt]
        have hqle : (r₂ + (t - r₂) * x - a).toNNReal ≤ r := Real.toNNReal_le_toNNReal (sub_le_sub_right hle a)
        have := inv_coverTip_shift he hat hqle 1
        dsimp [P, H] at this ⊢
        rw [this, Real.coe_toNNReal _ (sub_nonneg.2 hge), add_sub_cancel]
      rw [hG_eq, ← hP_eq]
      exact curve_ofFun_eq_of_cover_arc hr₂_lt hHc hHi hPc
        (hcont_cov.comp (by fun_prop) fun x hx => ⟨hθ_gt.le.trans (hθL_in x hx).1, (hθL_in x hx).2⟩)
        (fun x hx y hy heq => by
          have := hpf.interval_inj 0 ⟨hθ_gt.le.trans (hθL_in x hx).1, (hθL_in x hx).2⟩
            ⟨hθ_gt.le.trans (hθL_in y hy).1, (hθL_in y hy).2⟩ heq
          exact mul_right_cancel₀ hX.1.ne' (by linarith))
        hGL_seg.1
        (by dsimp [G_L, H, r₂]; rw [zero_mul, add_zero, add_sub_cancel_left]; simpa using hq₂eq.symm)
        (by
          have h1 : θ_f + 1 * e.X t = liftedDriver W r 1 := by
            dsimp [θ_f, liftedForce, liftedDriver, g, fullTurn]; rw [hsr]; push_cast; ring
          dsimp [G_L, H]; rw [h1]; exact hcover_end1)
    -- 6. Prove `max r₁ r₂ = v` and `min r₁ r₂ = u` using the 4-case `before_force`/`after_force` contradiction!
    have hdom_a_of_cl : ∀ z : ℂ, pt z ∈ closure (e.domain t) → pt z ∈ e.domain a := fun z hz => by
      have hnot : pt z ∉ pt '' e.trace a := fun h => Set.disjoint_left.1 htr_a_disj h hz
      have hcomp_tr : IsCompact (e.trace a) := by
        let φ : ℝ → ℂ := fun x => if x ≤ 0 then 0 else e.η ((a : ℝ) + Real.log x)
        have hφc : ContinuousOn φ (Icc 0 1) := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hx0
          · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
            have hlim : Tendsto (fun y' : ℝ => e.η ((a : ℝ) + Real.log y')) (𝓝[>] 0) (𝓝 0) :=
              (he a).1.comp (tendsto_atBot_add_const_left _ (a : ℝ) Real.tendsto_log_nhdsGT_zero)
            rw [Metric.tendsto_nhds] at hlim ⊢
            intro ε' hε'
            obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hlim ε' hε')
            refine Metric.mem_nhdsWithin_iff.2 ⟨η, hηpos, fun y' ⟨hyB, hyI⟩ => ?_⟩
            rcases eq_or_lt_of_le hyI.1 with rfl | hy0
            · simp [φ, hε']
            · rw [show φ y' = e.η ((a : ℝ) + Real.log y') by simp [φ, not_le.2 hy0]]; exact hη ⟨hyB, hy0⟩
          · have hnhd : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 1] x := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx0)
            have hc_at : ContinuousWithinAt (fun y' : ℝ => e.η ((a : ℝ) + Real.log y')) (Icc 0 1) x :=
              ((he a).2.2.1 _ (by have := Real.log_nonpos hx.1 hx.2; linarith)).comp
                (continuousAt_const.add (Real.continuousAt_log hx0.ne')).continuousWithinAt
                (fun y' hy => by have := Real.log_nonpos hy.1 hy.2; linarith)
            exact hc_at.congr_of_eventuallyEq
              (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin hnhd) fun y' hy => by simp [φ, not_le.2 hy.2])
              (by simp [φ, not_le.2 hx0])
        have himg : φ '' Icc 0 1 = e.trace a := by
          ext z'; constructor
          · rintro ⟨x, hx, rfl⟩
            rcases eq_or_lt_of_le hx.1 with rfl | hx0
            · exact Or.inl (by simp [φ])
            · right; exact ⟨(a : ℝ) + Real.log x, by have := Real.log_nonpos hx.1 hx.2; linarith, by simp [φ, not_le.2 hx0]⟩
          · rintro (rfl | ⟨r', hr', rfl⟩)
            · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [φ]⟩
            · refine ⟨Real.exp (r' - a), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
              simp [φ, not_le.2 (Real.exp_pos _), Real.log_exp]
        rw [← himg]; exact isCompact_Icc.image_of_continuousOn hφc
      have hopen : IsOpen (pt '' e.trace a)ᶜ := (hcomp_tr.image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hcc : IsOpen (connectedComponentIn (pt '' e.trace a)ᶜ (pt z)) := hopen.connectedComponentIn
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hz _ (hcc.mem_nhds (mem_connectedComponentIn hnot))
      have hy_a : y ∈ e.domain a :=
        connectedComponentIn_mono pole (compl_subset_compl.2 (image_mono fun w hw => by
          rcases hw with rfl | ⟨s, hs, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨s, hs.trans hat.le, rfl⟩)) hy2
      show pt z ∈ connectedComponentIn (pt '' e.trace a)ᶜ pole
      rw [← connectedComponentIn_eq hy_a, connectedComponentIn_eq hy1]; exact mem_connectedComponentIn hnot
    have hshift_of_dom : ∀ {s₁ s₂ : ℝ}, (a : ℝ) ≤ s₁ → s₁ ≤ t → (a : ℝ) ≤ s₂ → s₂ ≤ t →
        pt (e.η s₁) ∈ e.domain a → e.η s₁ = e.η s₂ →
        ∃ k : ℤ, radialCoverTip W (s₁ - a).toNNReal =
          radialCoverTip W (s₂ - a).toNNReal + (2 * π * (k : ℝ) : ℝ) := by
      intro s₁ s₂ hs₁a hs₁t hs₂a hs₂t hdom hηeq
      have hD1 : radialTip W (s₁ - a).toNNReal ∈ D :=
        inward_tip_mem_D_of_exterior he (a : ℝ) (s₁ - a).toNNReal (by
          rwa [Real.coe_toNNReal _ (sub_nonneg.2 hs₁a), add_sub_cancel])
      have hD2 : radialTip W (s₂ - a).toNNReal ∈ D :=
        inward_tip_mem_D_of_exterior he (a : ℝ) (s₂ - a).toNNReal (by
          rwa [Real.coe_toNNReal _ (sub_nonneg.2 hs₂a), add_sub_cancel, ← hηeq])
      have hstep1 := ((he t).2.2.2 a hat.le).2.2.2 (s₁ - a).toNNReal (by
        rw [Real.coe_toNNReal _ (sub_nonneg.2 hs₁a)]; linarith)
      have hstep2 := ((he t).2.2.2 a hat.le).2.2.2 (s₂ - a).toNNReal (by
        rw [Real.coe_toNNReal _ (sub_nonneg.2 hs₂a)]; linarith)
      have hinv_eq : e.inv a (pt (radialTip W (s₁ - a).toNNReal)) = e.inv a (pt (radialTip W (s₂ - a).toNNReal)) := by
        have h1 := hstep1.2.1; rw [Real.coe_toNNReal _ (sub_nonneg.2 hs₁a), add_sub_cancel] at h1
        have h2 := hstep2.2.1; rw [Real.coe_toNNReal _ (sub_nonneg.2 hs₂a), add_sub_cancel] at h2
        rw [h1, h2, hηeq]
      have hf_a := (N24_5Ray.atTip_of_generated he a).1
      have htip_eq : radialTip W (s₁ - a).toNNReal = radialTip W (s₂ - a).toNNReal :=
        OnePoint.coe_injective (hf_a.1.1.2.2.1.injOn ⟨_, hD1, rfl⟩ ⟨_, hD2, rfl⟩ hinv_eq)
      have hexp_eq : Complex.exp (Complex.I * radialCoverTip W (s₁ - a).toNNReal) =
          Complex.exp (Complex.I * radialCoverTip W (s₂ - a).toNNReal) := by
        rw [radialCoverTip_exp hW hstep1.1, radialCoverTip_exp hW hstep2.1, htip_eq]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp_eq
      refine ⟨k, ?_⟩
      have hmul := congrArg ((-Complex.I) * ·) hk
      simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_add] at hmul
      rw [hmul]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    -- First prove `max r₁ r₂ = v`!
    have hmax_eq_v : max r₁ r₂ = v := by
      have hle : max r₁ r₂ ≤ v := by
        apply hv_great.2
        rcases lt_or_gt_of_ne hr12_ne with h12 | h21
        · rw [max_eq_right h12.le]; exact ⟨hr₂_lt, r₁, h12, hη12⟩
        · rw [max_eq_left h21.le]; exact ⟨hr₁_lt, r₂, h21, hη12.symm⟩
      refine le_antisymm hle ?_
      by_contra hlt; push_neg at hlt
      -- `r₁ < v < t` AND `r₂ < v < t`!
      have hv_gt1 : r₁ < v := (le_max_left r₁ r₂).trans_lt hlt
      have hv_gt2 : r₂ < v := (le_max_right r₁ r₂).trans_lt hlt
      -- Since `v ∈ Ioo r₁ t`, `pt (e.η v) ∈ closure (e.domain t)` (from `hGR_seg.2`), so `pt (e.η v) ∈ e.domain a`!
      obtain ⟨xR, hxR, hxR_eq⟩ := hGR_seg.2 v ⟨hv_gt1, hv_great.1.1⟩
      obtain ⟨xL, hxL, hxL_eq⟩ := hGL_seg.2 v ⟨hv_gt2, hv_great.1.1⟩
      have hv_cl : pt (e.η v) ∈ closure (e.domain t) := by
        have hf_t := (N24_5Ray.atTip_of_generated he t).1
        have hfr := ArcNonconstancy.mapsTo_frontier hf_t.1 ⟨cis (θ_f + xR * (e.X t - fullTurn)), mem_sphere_zero_iff_norm.2 (norm_cis _), rfl⟩
        have h1 : e.inv t (cpt (θ_f + xR * (e.X t - fullTurn))) = pt (e.η v) := by
          rw [inv_cpt_eq_coverInv he hat _]
          change e.inv a (pt (Complex.exp (Complex.I * G_R xR))) = pt (e.η v)
          rw [← hxR_eq]
          have hqle : (v - a).toNNReal ≤ r := Real.toNNReal_le_toNNReal (sub_le_sub_right hv_great.1.1.le a)
          have := inv_coverTip_shift he hat hqle 0
          rwa [Real.coe_toNNReal _ (sub_nonneg.2 (hau.trans hu_great.1.1).le), add_sub_cancel] at this
        exact h1 ▸ frontier_subset_closure hfr
      obtain ⟨k, hk⟩ := hshift_of_dom (hau.trans hu_great.1.1).le hv_great.1.1.le hau.le
        (hu_great.1.1.le.trans hv_great.1.1.le) (hdom_a_of_cl _ hv_cl) hu_great.1.2.symm
      -- `k ≠ 0` (since `u < v` and `hpf.lift_inj`)!
      have hk0 : k ≠ 0 := by
        rintro rfl; simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero] at hk
        have h2 := hpf.lift_inj
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hv_great.1.1.le a)⟩
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hu_great.1.1.le.trans hv_great.1.1.le) a)⟩ hk
        have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
        rw [Real.coe_toNNReal _ (sub_nonneg.2 (hau.trans hu_great.1.1).le),
          Real.coe_toNNReal _ (sub_nonneg.2 hau.le)] at h3
        linarith [hu_great.1.1]
      rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
      · -- `k ≤ -1`, so `1 + k ≤ 0`: `G_L xL = radialCoverTip W (v-a) + 2π = radialCoverTip W (u-a) + 2π(1+k) ∈ liftedLeft W r 0`,
        -- contradicting `hpf.after_force 0`!
        have hmem_L : G_L xL ∈ liftedLeft W r 0 := by
          rw [← hxL_eq, hk]
          have h1 : radialCoverTip W (u - a).toNNReal + ((2 * π * (k : ℝ) : ℝ) : ℂ) + ((2 * π * ((1 : ℤ) : ℝ) : ℝ) : ℂ) =
              radialCoverTip W (u - a).toNNReal + ((2 * π * ((k + 1 : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [h1]
          exact liftedStrand_subset_left (by omega) ⟨(u - a).toNNReal,
            ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hu_great.1.1.le.trans hv_great.1.1.le) a)⟩, rfl⟩
        have hθ_gt' : θ_f < θ_f + xL * e.X t := by nlinarith [hxL.1, hX.1]
        exact hpf.after_force 0 (θ_f + xL * e.X t) ⟨hθ_gt', (hθL_in xL (Ioo_subset_Icc_self hxL)).2⟩ hmem_L
      · -- `k ≥ 1`: `G_R xR = radialCoverTip W (v-a) + 0 = radialCoverTip W (u-a) + 2π k ∈ liftedRight W r 1`,
        -- contradicting `hpf.before_force 0`!
        have hmem_R : G_R xR ∈ liftedRight W r 1 := by
          rw [← hxR_eq, hk]
          simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero]
          exact liftedStrand_subset_right (by omega) ⟨(u - a).toNNReal,
            ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hu_great.1.1.le.trans hv_great.1.1.le) a)⟩, rfl⟩
        have hθ_lt' : θ_f + xR * (e.X t - fullTurn) < θ_f := by nlinarith [hxR.1, hX.2]
        exact hpf.before_force 0 (θ_f + xR * (e.X t - fullTurn)) ⟨(hθR_in xR (Ioo_subset_Icc_self hxR)).1, hθ_lt'⟩ hmem_R
    -- Second prove `min r₁ r₂ = u`!
    have hmin_eq_u : min r₁ r₂ = u := by
      have hle : min r₁ r₂ ≤ u := by
        apply hu_great.2
        rcases lt_or_gt_of_ne hr12_ne with h12 | h21
        · have hv_eq : r₂ = v := by rw [← hmax_eq_v, max_eq_right h12.le]
          rw [min_eq_left h12.le]; exact ⟨hv_eq ▸ h12, hv_eq ▸ hη12⟩
        · have hv_eq : r₁ = v := by rw [← hmax_eq_v, max_eq_left h21.le]
          rw [min_eq_right h21.le]; exact ⟨hv_eq ▸ h21, hv_eq ▸ hη12.symm⟩
      refine le_antisymm hle ?_
      by_contra hlt; push_neg at hlt
      -- `min r₁ r₂ < u < v = max r₁ r₂ < t`!
      -- Notice `pt (e.η v) = pt (e.η r₁) = e.inv t (cpt (e.v t)) ∈ closure (e.domain t)`, hence `∈ e.domain a`!
      have hv_cl : pt (e.η v) ∈ closure (e.domain t) := by
        have hf_t := (N24_5Ray.atTip_of_generated he t).1
        have hfr := ArcNonconstancy.mapsTo_frontier hf_t.1 ⟨cis (e.v t), mem_sphere_zero_iff_norm.2 (norm_cis _), rfl⟩
        have h1 : e.inv t (cpt (e.v t)) = pt (e.η v) := by
          rcases lt_or_gt_of_ne hr12_ne with h12 | h21
          · rw [htip_eq2, ← hmax_eq_v, max_eq_right h12.le]
          · rw [htip_eq1, ← hmax_eq_v, max_eq_left h21.le]
        exact h1 ▸ frontier_subset_closure hfr
      have hu_cl : pt (e.η u) ∈ closure (e.domain t) := hu_great.1.2.symm ▸ hv_cl
      obtain ⟨k, hk⟩ := hshift_of_dom hau.le (hu_great.1.1.le.trans hv_great.1.1.le)
        (hau.trans hu_great.1.1).le hv_great.1.1.le (hdom_a_of_cl _ hu_cl) hu_great.1.2
      have hk0 : k ≠ 0 := by
        rintro rfl; simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero] at hk
        have h2 := hpf.lift_inj
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hu_great.1.1.le.trans hv_great.1.1.le) a)⟩
          ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hv_great.1.1.le a)⟩ hk
        have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
        rw [Real.coe_toNNReal _ (sub_nonneg.2 hau.le),
          Real.coe_toNNReal _ (sub_nonneg.2 (hau.trans hu_great.1.1).le)] at h3
        linarith [hu_great.1.1]
      rcases lt_or_gt_of_ne hr12_ne with h12 | h21
      · -- Case `r₁ < u < v = r₂`!
        have hv_eq : r₂ = v := by rw [← hmax_eq_v, max_eq_right h12.le]
        have hr1_lt_u : r₁ < u := by rwa [min_eq_left h12.le] at hlt
        have hq2_eq : q₂ = (v - a).toNNReal := NNReal.coe_injective (by
          rw [Real.coe_toNNReal _ (sub_nonneg.2 (hau.trans hu_great.1.1).le)]; dsimp [r₂] at hv_eq; linarith)
        have hq1_eq_q2 : radialCoverTip W q₁ = radialCoverTip W q₂ + ((2 * π * ((1 : ℤ) : ℝ) : ℝ) : ℂ) := by
          have := hq₁eq.trans hq₂eq.symm
          simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero] at this
          exact this
        -- Check `k = 1`, `k ≥ 2`, `k ≤ -1`:
        rcases lt_trichotomy k 1 with hk_lt1 | rfl | hk_gt1
        · -- `k ≤ -1` (since `k ≠ 0` and `k < 1`): `-k ≥ 1`!
          -- `v ∈ Ioo r₁ t` gives `xR ∈ Ioo 0 1` with `G_R xR = radialCoverTip W q₂ + 0 = radialCoverTip W (u-a) + 2π(-k) ∈ liftedRight W r 1`!
          obtain ⟨xR, hxR, hxR_eq⟩ := hGR_seg.2 v ⟨hr1_lt_u.trans hu_great.1.1, hv_great.1.1⟩
          have hmem_R : G_R xR ∈ liftedRight W r 1 := by
            rw [← hxR_eq]
            simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero]
            have hinv : radialCoverTip W (v - a).toNNReal = radialCoverTip W (u - a).toNNReal + ((2 * π * ((-k : ℤ) : ℝ) : ℝ) : ℂ) := by
              push_cast; linear_combination -hk
            rw [hinv]
            exact liftedStrand_subset_right (by omega) ⟨(u - a).toNNReal,
              ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hu_great.1.1.le.trans hv_great.1.1.le) a)⟩, rfl⟩
          have hθ_lt' : θ_f + xR * (e.X t - fullTurn) < θ_f := by nlinarith [hxR.1, hX.2]
          exact hpf.before_force 0 (θ_f + xR * (e.X t - fullTurn)) ⟨(hθR_in xR (Ioo_subset_Icc_self hxR)).1, hθ_lt'⟩ hmem_R
        · -- `k = 1`: `radialCoverTip W (u-a) = radialCoverTip W q₂ + 2π = radialCoverTip W q₁`, contradicting `r₁ < u`!
          rw [← hq2_eq, ← hq1_eq_q2] at hk
          have h2 := hpf.lift_inj
            ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hu_great.1.1.le.trans hv_great.1.1.le) a)⟩ hq₁.2 hk
          have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
          rw [Real.coe_toNNReal _ (sub_nonneg.2 hau.le)] at h3
          dsimp [r₁] at hr1_lt_u; linarith
        · -- `k ≥ 2`: `u ∈ Ioo r₁ t` gives `xR ∈ Ioo 0 1` with `G_R xR = radialCoverTip W (u-a) = radialCoverTip W (v-a) + 2π k ∈ liftedRight W r 1`!
          obtain ⟨xR, hxR, hxR_eq⟩ := hGR_seg.2 u ⟨hr1_lt_u, hu_great.1.1.trans hv_great.1.1⟩
          have hmem_R : G_R xR ∈ liftedRight W r 1 := by
            rw [← hxR_eq, hk]
            simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero]
            exact liftedStrand_subset_right (by omega) ⟨(v - a).toNNReal,
              ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hv_great.1.1.le a)⟩, rfl⟩
          have hθ_lt' : θ_f + xR * (e.X t - fullTurn) < θ_f := by nlinarith [hxR.1, hX.2]
          exact hpf.before_force 0 (θ_f + xR * (e.X t - fullTurn)) ⟨(hθR_in xR (Ioo_subset_Icc_self hxR)).1, hθ_lt'⟩ hmem_R
      · -- Symmetric case `r₂ < u < v = r₁`!
        have hv_eq : r₁ = v := by rw [← hmax_eq_v, max_eq_left h21.le]
        have hr2_lt_u : r₂ < u := by rwa [min_eq_right h21.le] at hlt
        have hq1_eq : q₁ = (v - a).toNNReal := NNReal.coe_injective (by
          rw [Real.coe_toNNReal _ (sub_nonneg.2 (hau.trans hu_great.1.1).le)]; dsimp [r₁] at hv_eq; linarith)
        have hq2_eq_q1 : radialCoverTip W q₂ = radialCoverTip W q₁ + ((2 * π * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) := by
          have := hq₁eq.trans hq₂eq.symm
          simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, add_zero, Int.cast_one, mul_one, Int.cast_neg] at this ⊢
          push_cast; linear_combination -this
        rcases lt_trichotomy k (-1) with hk_lt | rfl | hk_gt
        · -- `k ≤ -2`: `u ∈ Ioo r₂ t` gives `xL ∈ Ioo 0 1` with `G_L xL = radialCoverTip W (u-a) + 2π = radialCoverTip W (v-a) + 2π(k+1) ∈ liftedLeft W r 0`!
          obtain ⟨xL, hxL, hxL_eq⟩ := hGL_seg.2 u ⟨hr2_lt_u, hu_great.1.1.trans hv_great.1.1⟩
          have hmem_L : G_L xL ∈ liftedLeft W r 0 := by
            rw [← hxL_eq, hk]
            have h1 : radialCoverTip W (v - a).toNNReal + ((2 * π * (k : ℝ) : ℝ) : ℂ) + ((2 * π * ((1 : ℤ) : ℝ) : ℝ) : ℂ) =
                radialCoverTip W (v - a).toNNReal + ((2 * π * ((k + 1 : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [h1]
            exact liftedStrand_subset_left (by omega) ⟨(v - a).toNNReal,
              ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right hv_great.1.1.le a)⟩, rfl⟩
          have hθ_gt' : θ_f < θ_f + xL * e.X t := by nlinarith [hxL.1, hX.1]
          exact hpf.after_force 0 (θ_f + xL * e.X t) ⟨hθ_gt', (hθL_in xL (Ioo_subset_Icc_self hxL)).2⟩ hmem_L
        · -- `k = -1`: `radialCoverTip W (u-a) = radialCoverTip W q₁ - 2π = radialCoverTip W q₂`, contradicting `r₂ < u`!
          rw [← hq1_eq, ← hq2_eq_q1] at hk
          have h2 := hpf.lift_inj
            ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hu_great.1.1.le.trans hv_great.1.1.le) a)⟩ hq₂.2 hk
          have h3 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
          rw [Real.coe_toNNReal _ (sub_nonneg.2 hau.le)] at h3
          dsimp [r₂] at hr2_lt_u; linarith
        · -- `k ≥ 1`: `v ∈ Ioo r₂ t` gives `xL ∈ Ioo 0 1` with `G_L xL = radialCoverTip W (v-a) + 2π = radialCoverTip W (u-a) + 2π(1-k) ∈ liftedLeft W r 0`!
          obtain ⟨xL, hxL, hxL_eq⟩ := hGL_seg.2 v ⟨hr2_lt_u.trans hu_great.1.1, hv_great.1.1⟩
          have hmem_L : G_L xL ∈ liftedLeft W r 0 := by
            rw [← hxL_eq]
            have hinv : radialCoverTip W (v - a).toNNReal + ((2 * π * ((1 : ℤ) : ℝ) : ℝ) : ℂ) =
                radialCoverTip W (u - a).toNNReal + ((2 * π * ((1 - k : ℤ) : ℝ) : ℝ) : ℂ) := by
              push_cast; linear_combination -hk
            rw [hinv]
            exact liftedStrand_subset_left (by omega) ⟨(u - a).toNNReal,
              ⟨zero_le, Real.toNNReal_le_toNNReal (sub_le_sub_right (hu_great.1.1.le.trans hv_great.1.1.le) a)⟩, rfl⟩
          have hθ_gt' : θ_f < θ_f + xL * e.X t := by nlinarith [hxL.1, hX.1]
          exact hpf.after_force 0 (θ_f + xL * e.X t) ⟨hθ_gt', (hθL_in xL (Ioo_subset_Icc_self hxL)).2⟩ hmem_L
    -- 7. Conclude with `s = .right` if `r₁ < r₂` (so `r₁ = u, r₂ = v`) and `s = .left` if `r₂ < r₁` (so `r₂ = u, r₁ = v`)!
    rcases lt_or_gt_of_ne hr12_ne with h12 | h21
    · have hu_eq : r₁ = u := by rw [← hmin_eq_u, min_eq_left h12.le]
      have hv_eq : r₂ = v := by rw [← hmax_eq_v, max_eq_right h12.le]
      exact ⟨v, u, .right, hv_great, hu_great, hu_eq ▸ htip_eq1, hu_eq ▸ hOuter_R, hv_eq ▸ hOuter_L⟩
    · have hu_eq : r₂ = u := by rw [← hmin_eq_u, min_eq_right h21.le]
      have hv_eq : r₁ = v := by rw [← hmax_eq_v, max_eq_left h21.le]
      exact ⟨v, u, .left, hv_great, hu_great, hu_eq ▸ htip_eq2, hu_eq ▸ hOuter_L, hv_eq ▸ hOuter_R⟩

end IGBlueprint.Lib.N29_6
