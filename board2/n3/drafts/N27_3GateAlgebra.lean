import IGBlueprint.Lib.N27_3Flattening
import IGBlueprint.Lib.N27_3PassageGeom
import IGBlueprint.S27Secant
import IGBlueprint.CommonGate

/-! Pure deterministic algebra and conformal transport of `Passage.rule`, `Passage.signed`,
`Passage.crossesAt`, `Passage.onSide`, `Passage.noCommonNear`, and `Passage.matchedOut` for Node 27.3:
1. Exact `flowing k` parameter identities linking `Δ ∈ (-π χ, 2λ - π χ)` with
   `m = Δ / λ - 2 ∈ (crit k, avoid k)` and `(2λ - π χ) / χ = π k / (4 - k)`.
2. `pairLift_preserves_upper_half`: any continuous injective map `g` on `closedBall 0 r` with
   `PairLift (closedBall 0 r) g L`, `g 0 = 0`, mapping `(0, r] → (0, ∞)` and `[-r, 0) → (-∞, 0)`
   and sending `closedBall 0 r \ ℝ` into `ℂ \ ℝ`, preserves the signs of `Im z` (`> 0`, `< 0`, `= 0`).
3. `exists_signed_at_firstAt`, `signed_unique_at_firstAt`, `crossesAt_implies_signed_at_firstAt`.
4. Full conformal `GateChart` invariance (`gateChart_carries_rule_iff`): `C.good O` and
   `C.carries` transport `signed`, `onSide`, `crossesAt`, `noCommonNear`, `matchedOut`, and `rule`
   equivalently between physical passages `(a, b)` and half-plane boundary passages `(v₁, v₂)`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint

/-- Difference of two arguments of the same nonzero complex number is an integer multiple of `2π`. -/
theorem argOf_sub_argOf {a b : ℝ} {z : ℂ} (ha : ArgOf a z) (hb : ArgOf b z) :
    ∃ k : ℤ, a - b = k * fullTurn := by
  have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha.1)
  have heq : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) :=
    mul_left_cancel₀ hne (ha.2.trans hb.2.symm)
  have h1 : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp [fullTurn] at him ⊢; linarith

/-- A continuous real function on a preconnected set taking values in `2π ℤ` is constant
(acyclic copy of `N29_1.connected_turn_constant`, strictly below `S27Common` and `S27Arrival`). -/
theorem connected_turn_constant' {X : Type} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {d : X → ℝ} (hd : ContinuousOn d U)
    (hint : ∀ x ∈ U, ∃ j : ℤ, d x = j * fullTurn) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    d x = d y := by
  have hturn : 0 < fullTurn := by unfold fullTurn; positivity
  let j := fun z => ⌊d z / fullTurn⌋
  have hj : ∀ z ∈ U, (j z : ℝ) = d z / fullTurn := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    have h : d z / fullTurn = n := by rw [hn, mul_div_cancel_right₀ _ hturn.ne']
    simp [j, h]
  have hjc : ContinuousOn j U := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2
    ((hd.div_const _).congr hj)
  have heq := hU.constant hjc hx hy
  have := (hj x hx).symm.trans ((congrArg (fun k : ℤ => (k : ℝ)) heq).trans (hj y hy))
  exact (div_left_inj' hturn.ne').mp this

/-! ### Part 1: Parameter identities for `flowing k` -/

theorem chi_pos_of_flowing {k : ℝ} (hk : flowing k) : 0 < chi k := by
  unfold chi QuantumZipper.chiC
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hlt : Real.sqrt k < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt hk.1.le hk.2
  have h1 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  rw [sub_pos, div_lt_div_iff₀ two_pos hsq]
  nlinarith

theorem lam_pos_of_flowing {k : ℝ} (hk : flowing k) : 0 < lam k := by
  unfold lam InteractingSLE.sleLambda
  exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)

private theorem period_pos_of_flowing {k : ℝ} (hk : flowing k) : 0 < period k := by
  unfold period
  exact mul_pos (mul_pos two_pos Real.pi_pos) (chi_pos_of_flowing hk)

theorem pi_chi_eq_lam {k : ℝ} (hk : flowing k) :
    π * chi k = (2 - k / 2) * lam k := by
  unfold chi QuantumZipper.chiC lam InteractingSLE.sleLambda
  have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
  have hsq2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  field_simp [hsq]
  nlinarith [hsq2]

theorem two_lam_sub_pi_chi {k : ℝ} (hk : flowing k) :
    2 * lam k - π * chi k = (k / 2) * lam k := by
  rw [pi_chi_eq_lam hk]; ring

theorem two_lam_sub_pi_chi_div_chi {k : ℝ} (hk : flowing k) :
    (2 * lam k - π * chi k) / chi k = π * k / (4 - k) := by
  have hchi : chi k ≠ 0 := (chi_pos_of_flowing hk).ne'
  have h4k : 4 - k ≠ 0 := by linarith [hk.2]
  rw [div_eq_div_iff hchi h4k, two_lam_sub_pi_chi hk]
  unfold chi QuantumZipper.chiC lam InteractingSLE.sleLambda
  have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
  have hsq2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  field_simp [hsq]
  nlinarith [hsq2]

theorem gap_mem_Ioo_iff_weight {k Δ : ℝ} (hk : flowing k) :
    Δ ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) ↔
      Δ / lam k - 2 ∈ Ioo (crit k) (avoid k) := by
  have hlam : 0 < lam k := lam_pos_of_flowing hk
  unfold crit avoid
  rw [mem_Ioo, mem_Ioo, pi_chi_eq_lam hk, two_lam_sub_pi_chi hk]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hlam]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hlam]; linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hlam] at h1; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hlam] at h2; linarith

/-! ### Part 2: Orientation preservation from `PairLift` -/

/-- Any continuous open injective map `g` on `closedBall 0 r` with a `PairLift` sending `0 ↦ 0`,
`(0, r] → (0, ∞)`, `[-r, 0) → (-∞, 0)`, and `closedBall 0 r \ ℝ → ℂ \ ℝ` preserves the upper
and lower half-disks (winding number `+1` rules out half-plane reversal). -/
theorem pairLift_preserves_upper_half {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    (hgc : ContinuousOn g (closedBall 0 r)) (hgi : InjOn g (closedBall 0 r))
    (hgopen : IsOpen (g '' ball 0 r))
    (hPL : PairLift (closedBall 0 r) g L) (hg0 : g 0 = 0)
    (hg_pos : ∀ x ∈ Ioc (0 : ℝ) r, (g (x : ℂ)).im = 0 ∧ 0 < (g (x : ℂ)).re)
    (hg_neg : ∀ x ∈ Ico (-r) (0 : ℝ), (g (x : ℂ)).im = 0 ∧ (g (x : ℂ)).re < 0)
    (hg_off : ∀ z ∈ closedBall (0 : ℂ) r, z.im ≠ 0 → (g z).im ≠ 0) :
    (∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → 0 < (g z).im) ∧
    (∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → (g z).im < 0) := by
  let Upos := {z ∈ closedBall (0 : ℂ) r | 0 < z.im}
  let Uneg := {z ∈ closedBall (0 : ℂ) r | z.im < 0}
  have hUpos_c : IsPreconnected Upos :=
    ((convex_closedBall (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hUneg_c : IsPreconnected Uneg :=
    ((convex_closedBall (0 : ℂ) r).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hsign_const : ∀ {S : Set ℂ}, IsPreconnected S → S ⊆ closedBall (0 : ℂ) r →
      (∀ z ∈ S, z.im ≠ 0) → (∀ z ∈ S, (g z).im < 0) ∨ (∀ z ∈ S, 0 < (g z).im) := by
    intro S hSc hSsub hSoff
    by_cases hSne : S.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hSne
      rcases lt_or_gt_of_ne (hg_off w₀ (hSsub hw₀) (hSoff w₀ hw₀)) with hlt | hgt
      · left; intro z hz; by_contra hge; push_neg at hge
        have h0 := (hSc.image (fun w => (g w).im) (Complex.continuous_im.comp_continuousOn (hgc.mono hSsub))).Icc_subset
          ⟨w₀, hw₀, rfl⟩ ⟨z, hz, rfl⟩ ⟨hlt.le, hge⟩
        obtain ⟨w, hw, hw0⟩ := h0; exact hg_off w (hSsub hw) (hSoff w hw) hw0
      · right; intro z hz; by_contra hle; push_neg at hle
        have h0 := (hSc.image (fun w => (g w).im) (Complex.continuous_im.comp_continuousOn (hgc.mono hSsub))).Icc_subset
          ⟨z, hz, rfl⟩ ⟨w₀, hw₀, rfl⟩ ⟨hle, hgt.le⟩
        obtain ⟨w, hw, hw0⟩ := h0; exact hg_off w (hSsub hw) (hSoff w hw) hw0
    · rw [Set.not_nonempty_iff_eq_empty] at hSne; subst hSne; left; intro _ h; exact h.elim
  have hreal_zero : ∀ z ∈ closedBall (0 : ℂ) r, z.im = 0 → (g z).im = 0 := fun z hz him0 => by
    have hzre : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
    have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hzeq]
    rcases lt_trichotomy z.re 0 with hrl | hr0 | hrg
    · exact (hg_neg z.re ⟨(abs_le.1 hzre).1, hrl⟩).1
    · rw [hr0, Complex.ofReal_zero, hg0, Complex.zero_im]
    · exact (hg_pos z.re ⟨hrg, (abs_le.1 hzre).2⟩).1
  have hboth : (∃ z ∈ closedBall (0 : ℂ) r, (g z).im < 0) ∧ (∃ z ∈ closedBall (0 : ℂ) r, 0 < (g z).im) := by
    have h0in : (0 : ℂ) ∈ g '' ball 0 r := ⟨0, mem_ball_self hr, hg0⟩
    obtain ⟨ρg, hρg, hρg_sub⟩ := Metric.isOpen_iff.1 hgopen 0 h0in
    obtain ⟨z₁, hz₁, hz₁eq⟩ := hρg_sub (show (⟨0, -(ρg / 2)⟩ : ℂ) ∈ ball 0 ρg by
      rw [mem_ball_zero_iff]; simp [Complex.norm_def, Complex.normSq_apply]; nlinarith [Real.sqrt_sq (half_pos hρg).le])
    obtain ⟨z₂, hz₂, hz₂eq⟩ := hρg_sub (show (⟨0, ρg / 2⟩ : ℂ) ∈ ball 0 ρg by
      rw [mem_ball_zero_iff]; simp [Complex.norm_def, Complex.normSq_apply]; nlinarith [Real.sqrt_sq (half_pos hρg).le])
    exact ⟨⟨z₁, ball_subset_closedBall hz₁, by rw [hz₁eq]; simp; linarith⟩,
      ⟨z₂, ball_subset_closedBall hz₂, by rw [hz₂eq]; simp; linarith⟩⟩
  rcases hsign_const hUpos_c (fun _ h => h.1) (fun _ h => h.2.ne') with hp_neg | hp_pos <;>
    rcases hsign_const hUneg_c (fun _ h => h.1) (fun _ h => h.2.ne) with hn_neg | hn_pos
  · exfalso; obtain ⟨z, hz, hzpos⟩ := hboth.2
    rcases lt_trichotomy z.im 0 with hlt | heq0 | hgt
    · linarith [hn_neg z ⟨hz, hlt⟩]
    · linarith [hreal_zero z hz heq0]
    · linarith [hp_neg z ⟨hz, hgt⟩]
  · -- Flip case: `Upos → im < 0` and `Uneg → im > 0`; rule out by single-valued `L 0 (r * cis θ)`!
    exfalso
    let γ : ℝ → ℂ := fun θ => (r : ℂ) * cis θ
    have hγ_cb : ∀ θ, γ θ ∈ closedBall (0 : ℂ) r := fun θ => by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hγ_ne : ∀ θ, γ θ ≠ 0 := fun θ => mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
    have hγ_cont : Continuous γ :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    let ψ : ℝ → ℝ := fun θ => L 0 (γ θ)
    have hψ_cont : Continuous ψ :=
      hPL.1.comp_continuous (continuous_const.prodMk hγ_cont)
        fun θ => ⟨mem_closedBall_self hr.le, hγ_cb θ, (hγ_ne θ).symm⟩
    have hψ_arg : ∀ θ, ArgOf (ψ θ + θ) (g (γ θ)) := fun θ => by
      have ha := (hPL.2 0 (mem_closedBall_self hr.le) (γ θ) (hγ_cb θ) (hγ_ne θ).symm).1
      rw [hg0, sub_zero, sub_zero] at ha
      have hγ_arg : ArgOf θ (γ θ) := ⟨hγ_ne θ, by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]; rfl⟩
      have hmul := N27_2.arg_mul ha hγ_arg
      rwa [div_mul_cancel₀ _ (hγ_ne θ)] at hmul
    have hupper : ∀ θ ∈ Ioo (0 : ℝ) π, (g (γ θ)).im < 0 := fun θ hθ =>
      hp_neg (γ θ) ⟨hγ_cb θ, by
        have : (γ θ).im = r * Real.sin θ := by simp [γ, cis, Complex.exp_mul_I]
        rw [this]; exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)⟩
    have hlower : ∀ θ ∈ Ioo π (2 * π), 0 < (g (γ θ)).im := fun θ hθ =>
      hn_pos (γ θ) ⟨hγ_cb θ, by
        have : (γ θ).im = r * Real.sin θ := by simp [γ, cis, Complex.exp_mul_I]
        rw [this]
        exact mul_neg_of_pos_of_neg hr (by
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ - π by linarith [hθ.1]) (show θ - π < π by linarith [hθ.2])
          rw [Real.sin_sub_pi] at this; linarith)⟩
    have hψ_pi : ψ π = ψ 0 - 2 * π := by
      let dup : ℝ → ℝ := fun θ => ψ θ + θ - (g (γ θ)).arg
      have hdup_c : ContinuousOn dup (Ioo 0 π) :=
        (hψ_cont.add continuous_id).continuousOn.sub
          (Complex.continuousOn_arg.comp (hgc.comp hγ_cont.continuousOn fun θ _ => hγ_cb θ)
            fun θ hθ => Complex.mem_slitPlane_iff.2 (Or.inr (hupper θ hθ).ne))
      have hdup_int : ∀ θ ∈ Ioo (0 : ℝ) π, ∃ k : ℤ, dup θ = k * fullTurn := fun θ _ => by
        have h1 := (hψ_arg θ).2
        have h2 := Complex.norm_mul_exp_arg_mul_I (g (γ θ))
        have hn : (‖g (γ θ)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hψ_arg θ).1).ne'
        have hexp : Complex.exp (((dup θ : ℝ) : ℂ) * Complex.I) = 1 := by
          have hc : Complex.exp (((ψ θ + θ : ℝ) : ℂ) * Complex.I) = Complex.exp (((g (γ θ)).arg : ℂ) * Complex.I) :=
            mul_left_cancel₀ hn (h1.symm.trans h2.symm)
          rw [show dup θ = (ψ θ + θ) - (g (γ θ)).arg from rfl, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc,
            div_self (Complex.exp_ne_zero _)]
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
        refine ⟨k, ?_⟩; have him := congrArg Complex.im hk; simp [fullTurn] at him; linarith
      have hconst : ∀ θ ∈ Ioo (0 : ℝ) π, dup θ = dup (π / 2) := fun θ hθ =>
        connected_turn_constant' isPreconnected_Ioo hdup_c hdup_int hθ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hgγ_cont : Continuous (fun θ => g (γ θ)) :=
        (hgc.comp hγ_cont.continuousOn fun θ _ => hγ_cb θ).continuous_iff_continuousOn.2
          (hgc.comp hγ_cont.continuousOn fun θ _ => hγ_cb θ)
      have hlim0 : Tendsto dup (𝓝[>] 0) (𝓝 (ψ 0)) := by
        have hγ0 : γ 0 = (r : ℂ) := by simp [γ, cis]
        have hgr := hg_pos r ⟨hr, le_rfl⟩
        have hgr_slit : g (γ 0) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hγ0.symm ▸ hgr.2))
        have harg0 : (g (γ 0)).arg = 0 := by rw [hγ0, Complex.arg_eq_zero_iff]; exact ⟨hgr.2.le, hgr.1⟩
        have ht1 := ((hψ_cont.add continuous_id).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        have ht2 := ((Complex.continuousAt_arg hgr_slit).comp hgγ_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        simpa [dup, harg0] using ht1.sub ht2
      have hlimpi : Tendsto dup (𝓝[<] π) (𝓝 (ψ π + 2 * π)) := by
        have hγpi : γ π = (-r : ℂ) := by simp [γ, cis, Complex.exp_mul_I, Real.cos_pi, Real.sin_pi]
        have hgnr := hg_neg (-r) ⟨le_rfl, neg_lt_zero.2 hr⟩
        have harg_pi : Tendsto (fun θ => (g (γ θ)).arg) (𝓝[<] π) (𝓝 (-π)) := by
          have hneg_slit : -g (γ π) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by
            rw [hγpi, Complex.neg_re]; exact neg_pos.2 (by simpa using hgnr.2)))
          have hneg_arg : (-g (γ π)).arg = 0 := by
            rw [hγpi, Complex.arg_eq_zero_iff]
            exact ⟨by simp only [Complex.neg_re]; linarith [show (g ((-r : ℝ) : ℂ)).re < 0 from hgnr.2],
              by simp only [Complex.neg_im, neg_eq_zero]; exact hgnr.1⟩
          have ht := (((Complex.continuousAt_arg hneg_slit).comp hgγ_cont.neg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).sub_const π
          rw [hneg_arg, zero_sub] at ht
          refine ht.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
          have harg_neg : (-g (γ θ)).arg = (g (γ θ)).arg + π :=
            Complex.arg_neg_eq_arg_add_pi_of_im_neg (hupper θ hθ)
          linarith
        have ht1 := ((hψ_cont.add continuous_id).continuousAt (x := π)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [dup, show ψ π + π - -π = ψ π + 2 * π by ring] using ht1.sub harg_pi
      have heq0 : ψ 0 = dup (π / 2) := tendsto_nhds_unique hlim0
        (tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT Real.pi_pos) fun θ hθ => (hconst θ hθ).symm))
      have heqpi : ψ π + 2 * π = dup (π / 2) := tendsto_nhds_unique hlimpi
        (tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT Real.pi_pos) fun θ hθ => (hconst θ hθ).symm))
      linarith
    have hψ_2pi : ψ (2 * π) = ψ π - 2 * π := by
      let dlo : ℝ → ℝ := fun θ => ψ θ + θ - (g (γ θ)).arg
      have hdlo_c : ContinuousOn dlo (Ioo π (2 * π)) :=
        (hψ_cont.add continuous_id).continuousOn.sub
          (Complex.continuousOn_arg.comp (hgc.comp hγ_cont.continuousOn fun θ _ => hγ_cb θ)
            fun θ hθ => Complex.mem_slitPlane_iff.2 (Or.inr (hlower θ hθ).ne'))
      have hdlo_int : ∀ θ ∈ Ioo π (2 * π), ∃ k : ℤ, dlo θ = k * fullTurn := fun θ _ => by
        have h1 := (hψ_arg θ).2
        have h2 := Complex.norm_mul_exp_arg_mul_I (g (γ θ))
        have hn : (‖g (γ θ)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hψ_arg θ).1).ne'
        have hexp : Complex.exp (((dlo θ : ℝ) : ℂ) * Complex.I) = 1 := by
          have hc : Complex.exp (((ψ θ + θ : ℝ) : ℂ) * Complex.I) = Complex.exp (((g (γ θ)).arg : ℂ) * Complex.I) :=
            mul_left_cancel₀ hn (h1.symm.trans h2.symm)
          rw [show dlo θ = (ψ θ + θ) - (g (γ θ)).arg from rfl, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc,
            div_self (Complex.exp_ne_zero _)]
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
        refine ⟨k, ?_⟩; have him := congrArg Complex.im hk; simp [fullTurn] at him; linarith
      have hconst : ∀ θ ∈ Ioo π (2 * π), dlo θ = dlo (3 * π / 2) := fun θ hθ =>
        connected_turn_constant' isPreconnected_Ioo hdlo_c hdlo_int hθ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hgγ_cont : Continuous (fun θ => g (γ θ)) :=
        continuous_iff_continuousOn_univ.2 (hgc.comp hγ_cont.continuousOn fun θ _ => hγ_cb θ)
      have hlimpi : Tendsto dlo (𝓝[>] π) (𝓝 (ψ π)) := by
        have hγpi : γ π = (-r : ℂ) := by simp [γ, cis, Complex.exp_mul_I, Real.cos_pi, Real.sin_pi]
        have hgnr := hg_neg (-r) ⟨le_rfl, neg_lt_zero.2 hr⟩
        have harg_pi : Tendsto (fun θ => (g (γ θ)).arg) (𝓝[>] π) (𝓝 π) := by
          have hneg_slit : -g (γ π) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by
            rw [hγpi, Complex.neg_re]; exact neg_pos.2 (by simpa using hgnr.2)))
          have hneg_arg : (-g (γ π)).arg = 0 := by
            rw [hγpi, Complex.arg_eq_zero_iff]
            exact ⟨by simp only [Complex.neg_re]; linarith [show (g ((-r : ℝ) : ℂ)).re < 0 from hgnr.2],
              by simp only [Complex.neg_im, neg_eq_zero]; exact hgnr.1⟩
          have ht := (((Complex.continuousAt_arg hneg_slit).comp hgγ_cont.neg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).add_const π
          rw [hneg_arg, zero_add] at ht
          refine ht.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : π < 2 * π)] with θ hθ
          have harg_neg : (-g (γ θ)).arg = (g (γ θ)).arg - π :=
            Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hlower θ hθ)
          linarith
        have ht1 := ((hψ_cont.add continuous_id).continuousAt (x := π)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [dlo] using ht1.sub harg_pi
      have hlim2pi : Tendsto dlo (𝓝[<] (2 * π)) (𝓝 (ψ (2 * π) + 2 * π)) := by
        have hγ2pi : γ (2 * π) = (r : ℂ) := by simp [γ, cis, Complex.exp_mul_I, Real.cos_two_pi, Real.sin_two_pi]
        have hgr := hg_pos r ⟨hr, le_rfl⟩
        have hgr_slit : g (γ (2 * π)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hγ2pi.symm ▸ hgr.2))
        have harg2pi : (g (γ (2 * π))).arg = 0 := by rw [hγ2pi, Complex.arg_eq_zero_iff]; exact ⟨hgr.2.le, hgr.1⟩
        have ht1 := ((hψ_cont.add continuous_id).continuousAt (x := 2 * π)).tendsto.mono_left nhdsWithin_le_nhds
        have ht2 := ((Complex.continuousAt_arg hgr_slit).comp hgγ_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        simpa [dlo, harg2pi] using ht1.sub ht2
      have heqpi : ψ π = dlo (3 * π / 2) := tendsto_nhds_unique hlimpi
        (tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : π < 2 * π)) fun θ hθ => (hconst θ hθ).symm))
      have heq2pi : ψ (2 * π) + 2 * π = dlo (3 * π / 2) := tendsto_nhds_unique hlim2pi
        (tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : π < 2 * π)) fun θ hθ => (hconst θ hθ).symm))
      linarith
    have hγ_per : γ (2 * π) = γ 0 := by simp [γ, cis, Complex.exp_mul_I, Real.cos_two_pi, Real.sin_two_pi]
    have hψ_per : ψ (2 * π) = ψ 0 := by simp [ψ, hγ_per]
    linarith [Real.pi_pos]
  · exact ⟨fun z hz h => hp_pos z ⟨hz, h⟩, fun z hz h => hn_neg z ⟨hz, h⟩⟩
  · exfalso; obtain ⟨z, hz, hzneg⟩ := hboth.1
    rcases lt_trichotomy z.im 0 with hlt | heq0 | hgt
    · linarith [hn_pos z ⟨hz, hlt⟩]
    · linarith [hreal_zero z hz heq0]
    · linarith [hp_pos z ⟨hz, hgt⟩]

/-- Helper: `PairLift` for `F₂.F ∘ F₁.F.symm` (difference of pair lifts) and for `F₂.F ∘ C.map ∘ F₁.F.symm`. -/
theorem pairLift_inv_comp {K : Set ℂ} {F₁ F₂ : Flattening} (h₁ : PairLift univ F₁.F F₁.L)
    (h₂ : PairLift univ F₂.F F₂.L) :
    PairLift K (F₁.F.symm.trans F₂.F)
      (fun z w => F₂.L (F₁.F.symm z) (F₁.F.symm w) - F₁.L (F₁.F.symm z) (F₁.F.symm w)) := by
  refine ⟨?_, fun z _ w _ hzw => ?_⟩
  · have hD : MapsTo (fun p : ℂ × ℂ => (F₁.F.symm p.1, F₁.F.symm p.2))
        {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} {p | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2} :=
      fun _ hp => ⟨mem_univ _, mem_univ _, F₁.F.symm.injective.ne hp.2.2⟩
    have hc : ContinuousOn (fun p : ℂ × ℂ => (F₁.F.symm p.1, F₁.F.symm p.2))
        {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} :=
      (F₁.F.symm.continuous.comp continuous_fst).prodMk (F₁.F.symm.continuous.comp continuous_snd) |>.continuousOn
    exact (h₂.1.comp hc hD).sub (h₁.1.comp hc hD)
  · have hne' : F₁.F.symm z ≠ F₁.F.symm w := F₁.F.symm.injective.ne hzw
    have ha1 := h₁.2 _ (mem_univ _) _ (mem_univ _) hne'
    have ha2 := h₂.2 _ (mem_univ _) _ (mem_univ _) hne'
    refine ⟨?_, by rw [ha1.2, ha2.2]⟩
    have hsub1 : F₁.F (F₁.F.symm w) - F₁.F (F₁.F.symm z) = w - z := by simp
    rw [hsub1] at ha1
    have hne_g : F₂.F (F₁.F.symm w) - F₂.F (F₁.F.symm z) ≠ 0 :=
      sub_ne_zero.2 (F₂.F.injective.ne hne'.symm)
    have hne_wz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have hne_d : F₁.F.symm w - F₁.F.symm z ≠ 0 := sub_ne_zero.2 hne'.symm
    refine ⟨div_ne_zero hne_g hne_wz, ?_⟩
    have h1 := ha1.1.2; have h2 := ha2.1.2
    rw [norm_div] at h1 h2 ⊢
    simp only [cis, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    have hc1 : Complex.exp ((F₁.L (F₁.F.symm z) (F₁.F.symm w) : ℂ) * Complex.I) =
        ((w - z) / (F₁.F.symm w - F₁.F.symm z)) / ((‖w - z‖ / ‖F₁.F.symm w - F₁.F.symm z‖ : ℝ) : ℂ) := by
      have hn : ((‖w - z‖ / ‖F₁.F.symm w - F₁.F.symm z‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos (norm_pos_iff.2 hne_wz) (norm_pos_iff.2 hne_d)).ne'
      exact eq_div_of_mul_eq hn (by rw [mul_comm]; exact h1)
    have hc2 : Complex.exp ((F₂.L (F₁.F.symm z) (F₁.F.symm w) : ℂ) * Complex.I) =
        ((F₂.F (F₁.F.symm w) - F₂.F (F₁.F.symm z)) / (F₁.F.symm w - F₁.F.symm z)) /
          ((‖F₂.F (F₁.F.symm w) - F₂.F (F₁.F.symm z)‖ / ‖F₁.F.symm w - F₁.F.symm z‖ : ℝ) : ℂ) := by
      have hn : ((‖F₂.F (F₁.F.symm w) - F₂.F (F₁.F.symm z)‖ / ‖F₁.F.symm w - F₁.F.symm z‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos (norm_pos_iff.2 hne_g) (norm_pos_iff.2 hne_d)).ne'
      exact eq_div_of_mul_eq hn (by rw [mul_comm]; exact h2)
    rw [hc1, hc2]
    have hng : (‖F₂.F (F₁.F.symm w) - F₂.F (F₁.F.symm z)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne_g).ne'
    have hnwz : (‖w - z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne_wz).ne'
    have hnd : (‖F₁.F.symm w - F₁.F.symm z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne_d).ne'
    push_cast; field_simp [hne_d, hne_wz, hng, hnwz, hnd]

theorem pairLift_chart_comp {U K : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {F₁ F₂ : Flattening} (hf : PairLift U f L) (hfc : ContinuousOn f U) (hfi : InjOn f U)
    (hmaps : MapsTo F₁.F.symm K U) (h₁ : PairLift univ F₁.F F₁.L) (h₂ : PairLift univ F₂.F F₂.L) :
    PairLift K (fun z => F₂.F (f (F₁.F.symm z)))
      (fun z w => F₂.L (f (F₁.F.symm z)) (f (F₁.F.symm w)) +
        L (F₁.F.symm z) (F₁.F.symm w) - F₁.L (F₁.F.symm z) (F₁.F.symm w)) := by
  refine ⟨?_, fun z hz w hw hzw => ?_⟩
  · have hD1 : MapsTo (fun p : ℂ × ℂ => (F₁.F.symm p.1, F₁.F.symm p.2))
        {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} {p | p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2} :=
      fun _ hp => ⟨hmaps hp.1, hmaps hp.2.1, F₁.F.symm.injective.ne hp.2.2⟩
    have hc1 : ContinuousOn (fun p : ℂ × ℂ => (F₁.F.symm p.1, F₁.F.symm p.2))
        {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} :=
      ((F₁.F.symm.continuous.comp continuous_fst).prodMk (F₁.F.symm.continuous.comp continuous_snd)).continuousOn
    have hD2 : MapsTo (fun p : ℂ × ℂ => (f (F₁.F.symm p.1), f (F₁.F.symm p.2)))
        {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} {p | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2} :=
      fun _ hp => ⟨mem_univ _, mem_univ _, hfi.ne (hmaps hp.1) (hmaps hp.2.1) (F₁.F.symm.injective.ne hp.2.2)⟩
    have hc2 : ContinuousOn (fun p : ℂ × ℂ => (f (F₁.F.symm p.1), f (F₁.F.symm p.2)))
        {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} :=
      ((hfc.comp F₁.F.symm.continuous.continuousOn (fun _ hp => hmaps hp.1)).comp continuousOn_fst (fun _ hp => hp)).prodMk
        ((hfc.comp F₁.F.symm.continuous.continuousOn (fun _ hp => hmaps hp.2.1)).comp continuousOn_snd (fun _ hp => hp))
    have hD3 : MapsTo (fun p : ℂ × ℂ => (F₁.F.symm p.1, F₁.F.symm p.2))
        {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2} {p | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2} :=
      fun _ hp => ⟨mem_univ _, mem_univ _, F₁.F.symm.injective.ne hp.2.2⟩
    exact ((h₂.1.comp hc2 hD2).add (hf.1.comp hc1 hD1)).sub (h₁.1.comp hc1 hD3)
  · have hne' : F₁.F.symm z ≠ F₁.F.symm w := F₁.F.symm.injective.ne hzw
    have hfne : f (F₁.F.symm z) ≠ f (F₁.F.symm w) := hfi.ne (hmaps hz) (hmaps hw) hne'
    have ha1 := h₁.2 _ (mem_univ _) _ (mem_univ _) hne'
    have haf := hf.2 _ (hmaps hz) _ (hmaps hw) hne'
    have ha2 := h₂.2 _ (mem_univ _) _ (mem_univ _) hfne
    refine ⟨?_, by rw [ha1.2, haf.2, ha2.2]⟩
    have hcomp := N27_2.arg_mul haf.1 ha2.1
    have hmul : ((f (F₁.F.symm w) - f (F₁.F.symm z)) / (F₁.F.symm w - F₁.F.symm z)) *
        ((F₂.F (f (F₁.F.symm w)) - F₂.F (f (F₁.F.symm z))) / (f (F₁.F.symm w) - f (F₁.F.symm z))) =
        (F₂.F (f (F₁.F.symm w)) - F₂.F (f (F₁.F.symm z))) / (F₁.F.symm w - F₁.F.symm z) := by
      rw [div_mul_div_comm, mul_comm (f (F₁.F.symm w) - f (F₁.F.symm z)),
        mul_div_mul_right _ _ (sub_ne_zero.2 hfne.symm)]
    rw [hmul] at hcomp
    have hsub1 : F₁.F (F₁.F.symm w) - F₁.F (F₁.F.symm z) = w - z := by simp
    rw [hsub1] at ha1
    have hne_g : F₂.F (f (F₁.F.symm w)) - F₂.F (f (F₁.F.symm z)) ≠ 0 :=
      sub_ne_zero.2 (F₂.F.injective.ne hfne.symm)
    have hne_wz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have hne_d : F₁.F.symm w - F₁.F.symm z ≠ 0 := sub_ne_zero.2 hne'.symm
    refine ⟨div_ne_zero hne_g hne_wz, ?_⟩
    have h1 := ha1.1.2; have h2 := hcomp.2
    rw [norm_div] at h1 h2 ⊢
    rw [add_comm (F₂.L _ _) (L _ _)]
    simp only [cis, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    have hc1 : Complex.exp ((F₁.L (F₁.F.symm z) (F₁.F.symm w) : ℂ) * Complex.I) =
        ((w - z) / (F₁.F.symm w - F₁.F.symm z)) / ((‖w - z‖ / ‖F₁.F.symm w - F₁.F.symm z‖ : ℝ) : ℂ) := by
      have hn : ((‖w - z‖ / ‖F₁.F.symm w - F₁.F.symm z‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos (norm_pos_iff.2 hne_wz) (norm_pos_iff.2 hne_d)).ne'
      exact eq_div_of_mul_eq hn (by rw [mul_comm]; exact h1)
    have hc2 : Complex.exp (((L (F₁.F.symm z) (F₁.F.symm w) + F₂.L (f (F₁.F.symm z)) (f (F₁.F.symm w)) : ℝ) : ℂ) * Complex.I) =
        ((F₂.F (f (F₁.F.symm w)) - F₂.F (f (F₁.F.symm z))) / (F₁.F.symm w - F₁.F.symm z)) /
          ((‖F₂.F (f (F₁.F.symm w)) - F₂.F (f (F₁.F.symm z))‖ / ‖F₁.F.symm w - F₁.F.symm z‖ : ℝ) : ℂ) := by
      have hn : ((‖F₂.F (f (F₁.F.symm w)) - F₂.F (f (F₁.F.symm z))‖ / ‖F₁.F.symm w - F₁.F.symm z‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos (norm_pos_iff.2 hne_g) (norm_pos_iff.2 hne_d)).ne'
      exact eq_div_of_mul_eq hn (by rw [mul_comm]; exact h2)
    rw [hc1, hc2]
    have hng : (‖F₂.F (f (F₁.F.symm w)) - F₂.F (f (F₁.F.symm z))‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne_g).ne'
    have hnwz : (‖w - z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne_wz).ne'
    have hnd : (‖F₁.F.symm w - F₁.F.symm z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne_d).ne'
    push_cast; field_simp [hne_d, hne_wz, hng, hnwz, hnd]

/-- Any two flattenings `F₁, F₂` straight at `a` at `s` agree on the signs of `height e b u` near `a.pos s`! -/
theorem flattenings_same_side {a : Passage} {s : ℝ} (hla : a.localArc s)
    {F₁ F₂ : Flattening} (hF₁ : F₁.straight a s) (hF₂ : F₂.straight a s) :
    ∃ W ∈ 𝓝 (a.pos s), ∀ w ∈ W,
      (0 < (F₁.F w).im ↔ 0 < (F₂.F w).im) ∧ ((F₁.F w).im < 0 ↔ (F₂.F w).im < 0) := by
  obtain ⟨da, hda, _, hca, hia, _⟩ := hla
  obtain ⟨N₁, hN₁, hm₁, him₁⟩ := hF₁.2.2
  obtain ⟨N₂, hN₂, hm₂, him₂⟩ := hF₂.2.2
  obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hN₁ hN₂)
  let δ := min da (ρ₁ / 2)
  have hδ : 0 < δ := lt_min hda (half_pos hρ₁)
  have hsub_N : Icc (s - δ) (s + δ) ⊆ N₁ ∩ N₂ := fun u hu => hρ₁_sub (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_right da (ρ₁ / 2)])
  have hsub_a : Icc (s - δ) (s + δ) ⊆ Icc (s - da) (s + da) :=
    Icc_subset_Icc (by linarith [min_le_left da (ρ₁ / 2)]) (by linarith [min_le_left da (ρ₁ / 2)])
  have h1_lt : (F₁.F (a.pos (s - δ))).re < 0 := by
    have := hm₁ (hsub_N ⟨le_rfl, by linarith⟩).1 (mem_of_mem_nhds hN₁) (by linarith)
    rwa [hF₁.2.1, Complex.zero_re] at this
  have h1_gt : 0 < (F₁.F (a.pos (s + δ))).re := by
    have := hm₁ (mem_of_mem_nhds hN₁) (hsub_N ⟨by linarith, le_rfl⟩).1 (by linarith)
    rwa [hF₁.2.1, Complex.zero_re] at this
  let r_ax := min (-(F₁.F (a.pos (s - δ))).re) ((F₁.F (a.pos (s + δ))).re)
  have hr_ax : 0 < r_ax := lt_min (neg_pos.2 h1_lt) h1_gt
  have hre1_c : ContinuousOn (fun u => (F₁.F (a.pos u)).re) (Icc (s - δ) (s + δ)) :=
    Complex.continuous_re.comp_continuousOn (F₁.F.continuous.comp_continuousOn (hca.mono hsub_a))
  have hreal_mem : ∀ x ∈ Icc (-(r_ax / 2)) (r_ax / 2), ∃ u ∈ Icc (s - δ) (s + δ),
      F₁.F (a.pos u) = (x : ℂ) := fun x hx => by
    obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc (by linarith : s - δ ≤ s + δ) hre1_c
      ⟨by linarith [hx.1, min_le_left (-(F₁.F (a.pos (s - δ))).re) ((F₁.F (a.pos (s + δ))).re)],
       by linarith [hx.2, min_le_right (-(F₁.F (a.pos (s - δ))).re) ((F₁.F (a.pos (s + δ))).re)]⟩
    exact ⟨u, hu, Complex.ext hueq (him₁ u (hsub_N hu).1)⟩
  let g : ℂ ≃ₜ ℂ := F₁.F.symm.trans F₂.F
  have hg0 : g 0 = 0 := by change F₂.F (F₁.F.symm 0) = 0; rw [F₁.F.symm_apply_eq.2 hF₁.2.1.symm, hF₂.2.1]
  have hg_pos : ∀ x ∈ Ioc (0 : ℝ) (r_ax / 2), (g (x : ℂ)).im = 0 ∧ 0 < (g (x : ℂ)).re := fun x hx => by
    obtain ⟨u, hu, hueq⟩ := hreal_mem x ⟨by linarith [hx.1], hx.2⟩
    have hsu : s < u := by
      by_contra hle; push_neg at hle
      rcases hle.eq_or_lt with rfl | hlt
      · rw [hF₁.2.1] at hueq; exact hx.1.ne (congrArg Complex.re hueq)
      · have := hm₁ (hsub_N hu).1 (mem_of_mem_nhds hN₁) hlt
        rw [hueq, hF₁.2.1] at this; simp at this; linarith [hx.1]
    have hgx : g (x : ℂ) = F₂.F (a.pos u) := by
      change F₂.F (F₁.F.symm (x : ℂ)) = _; rw [← hueq, F₁.F.symm_apply_apply]
    rw [hgx]; refine ⟨him₂ u (hsub_N hu).2, ?_⟩
    have := hm₂ (mem_of_mem_nhds hN₂) (hsub_N hu).2 hsu; rwa [hF₂.2.1, Complex.zero_re] at this
  have hg_neg : ∀ x ∈ Ico (-(r_ax / 2)) (0 : ℝ), (g (x : ℂ)).im = 0 ∧ (g (x : ℂ)).re < 0 := fun x hx => by
    obtain ⟨u, hu, hueq⟩ := hreal_mem x ⟨hx.1, by linarith [hx.2]⟩
    have hus : u < s := by
      by_contra hle; push_neg at hle
      rcases hle.eq_or_lt with rfl | hlt
      · rw [hF₁.2.1] at hueq; exact hx.2.ne' (congrArg Complex.re hueq)
      · have := hm₁ (mem_of_mem_nhds hN₁) (hsub_N hu).1 hlt
        rw [hueq, hF₁.2.1] at this; simp at this; linarith [hx.2]
    have hgx : g (x : ℂ) = F₂.F (a.pos u) := by
      change F₂.F (F₁.F.symm (x : ℂ)) = _; rw [← hueq, F₁.F.symm_apply_apply]
    rw [hgx]; refine ⟨him₂ u (hsub_N hu).2, ?_⟩
    have := hm₂ (hsub_N hu).2 (mem_of_mem_nhds hN₂) hus; rwa [hF₂.2.1, Complex.zero_re] at this
  let w₂ : ℝ → ℂ := fun τ => a.pos (s - δ + 2 * δ * τ)
  have hw₂m : MapsTo (fun τ : ℝ => s - δ + 2 * δ * τ) (Icc 0 1) (Icc (s - δ) (s + δ)) := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hw₂c : ContinuousOn w₂ (Icc 0 1) := (hca.mono hsub_a).comp (by fun_prop).continuousOn hw₂m
  have hw₂i : InjOn w₂ (Icc 0 1) := fun τ₁ hτ₁ τ₂ hτ₂ he => by
    have := hia (hsub_a (hw₂m hτ₁)) (hsub_a (hw₂m hτ₂)) he; nlinarith [hδ]
  have hw₂mid : w₂ (1 / 2) = a.pos s := by dsimp only [w₂]; congr 1; ring
  have hw₂line : ∀ᶠ τ in 𝓝 (1 / 2 : ℝ), (F₂.F (w₂ τ)).im = 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)] with τ hτ
    exact him₂ _ (hsub_N (hw₂m (Ioo_subset_Icc_self hτ))).2
  obtain ⟨N₂_b, hN₂_bo, hN₂_bm, hN₂_bi⟩ :=
    exists_real_bank_of_local_line hw₂c hw₂i (by norm_num) F₂.F (hw₂mid.symm ▸ hF₂.2.1) hw₂line
  rw [hw₂mid] at hN₂_bm
  have h0_mem : (0 : ℂ) ∈ F₁.F.symm ⁻¹' N₂_b := by
    change F₁.F.symm 0 ∈ N₂_b; rw [F₁.F.symm_apply_eq.2 hF₁.2.1.symm]; exact hN₂_bm
  obtain ⟨r_b, hr_b, hr_b_sub⟩ := Metric.isOpen_iff.1 (hN₂_bo.preimage F₁.F.symm.continuous) 0 h0_mem
  let r := min (r_ax / 2) (r_b / 2)
  have hr : 0 < r := lt_min (half_pos hr_ax) (half_pos hr_b)
  have hg_off : ∀ z ∈ closedBall (0 : ℂ) r, z.im ≠ 0 → (g z).im ≠ 0 := fun z hz hzim hgim => by
    have hzN : F₁.F.symm z ∈ N₂_b := hr_b_sub (closedBall_subset_ball (by linarith [min_le_right (r_ax / 2) (r_b / 2)]) hz)
    obtain ⟨τ, hτ, hτeq⟩ := (hN₂_bi _ hzN).2 hgim
    have h1 : z = F₁.F (w₂ τ) := by rw [hτeq, F₁.F.apply_symm_apply]
    exact hzim (by rw [h1]; exact him₁ _ (hsub_N (hw₂m hτ)).1)
  have hpres := pairLift_preserves_upper_half hr g.continuous.continuousOn g.injective.injOn
    (g.isOpenMap _ isOpen_ball) (pairLift_inv_comp hF₁.1 hF₂.1) hg0
    (fun x hx => hg_pos x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩)
    (fun x hx => hg_neg x ⟨(neg_le_neg (min_le_left _ _)).trans hx.1, hx.2⟩) hg_off
  refine ⟨F₁.F ⁻¹' ball 0 r, (isOpen_ball.preimage F₁.F.continuous).mem_nhds (by simp [hF₁.2.1, hr]), fun w hw => ?_⟩
  have hcb : F₁.F w ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hw
  have hg_eq : g (F₁.F w) = F₂.F w := by simp [g]
  have hreal0 : (F₁.F w).im = 0 → (F₂.F w).im = 0 := fun him0 => by
    have hre : |(F₁.F w).re| ≤ r_ax / 2 := (Complex.abs_re_le_norm _).trans ((mem_closedBall_zero_iff.1 hcb).trans (min_le_left _ _))
    have hzeq : F₁.F w = ((F₁.F w).re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [← hg_eq, hzeq]
    rcases lt_trichotomy (F₁.F w).re 0 with hrl | hr0 | hrg
    · exact (hg_neg _ ⟨(abs_le.1 hre).1, hrl⟩).1
    · rw [hr0, Complex.ofReal_zero, hg0, Complex.zero_im]
    · exact (hg_pos _ ⟨hrg, (abs_le.1 hre).2⟩).1
  constructor
  · constructor
    · intro h; rw [← hg_eq]; exact hpres.1 _ hcb h
    · intro h; by_contra hle; push_neg at hle
      rcases hle.eq_or_lt with heq0 | hlt
      · linarith [hreal0 heq0]
      · linarith [hpres.2 _ hcb hlt, hg_eq]
  · constructor
    · intro h; rw [← hg_eq]; exact hpres.2 _ hcb h
    · intro h; by_contra hge; push_neg at hge
      rcases hge.eq_or_lt with heq0 | hgt
      · linarith [hreal0 heq0.symm]
      · linarith [hpres.1 _ hcb hgt, hg_eq]

/-! ### Part 3: Existence and uniqueness of `signed` at a `firstAt` contact -/

theorem firstAt_strict_side_of_flattening {a b : Passage} {T s t : ℝ}
    (hfa : a.firstAt b T s t) {F : Flattening} (hF : F.straight a s) :
    ∃ e : Side, ∀ᶠ u in 𝓝[<] t, 0 < F.height e b u := by
  obtain ⟨hTI, hsT, hisol, hfb, hpos_eq, hdisj⟩ := hfa
  obtain ⟨da, hda, ha_sub, ha_cont, ha_inj, _⟩ := hisol.1
  obtain ⟨db, hdb, hb_sub, hb_cont, hb_inj, _⟩ := hfb.1
  obtain ⟨_, hF0, NF, hNF, _, hNF_im⟩ := hF
  obtain ⟨ρF, hρF, hρF_sub⟩ := Metric.mem_nhds_iff.1 hNF
  let d := min (min da (ρF / 2)) (T - s)
  have hd : 0 < d := lt_min (lt_min hda (half_pos hρF)) (sub_pos.2 hsT)
  have hd_sub_a : Icc (s - d) (s + d) ⊆ Icc (s - da) (s + da) :=
    Icc_subset_Icc (by linarith [(min_le_left _ _).trans (min_le_left _ _)])
      (by linarith [(min_le_left _ _).trans (min_le_left _ _)])
  have hd_sub_NF : Icc (s - d) (s + d) ⊆ NF := fun τ hτ => hρF_sub (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2, (min_le_left _ _).trans (min_le_right _ _)])
  let w_arc : ℝ → ℂ := fun r => a.pos (s - d + 2 * d * r)
  have hw_maps : MapsTo (fun r : ℝ => s - d + 2 * d * r) (Icc 0 1) (Icc (s - d) (s + d)) := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hwc : ContinuousOn w_arc (Icc 0 1) :=
    (ha_cont.mono hd_sub_a).comp (by fun_prop : Continuous fun r : ℝ => s - d + 2 * d * r).continuousOn hw_maps
  have hwi : InjOn w_arc (Icc 0 1) := fun r₁ hr₁ r₂ hr₂ he => by
    have := ha_inj (hd_sub_a (hw_maps hr₁)) (hd_sub_a (hw_maps hr₂)) he; nlinarith [hd]
  have hw_mid : w_arc (1 / 2) = a.pos s := by dsimp only [w_arc]; congr 1; ring
  have hline : ∀ᶠ r in 𝓝 (1 / 2 : ℝ), (F.F (w_arc r)).im = 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact hNF_im _ (hd_sub_NF (hw_maps (Ioo_subset_Icc_self hr)))
  obtain ⟨N_bank, hNo, hNmem, hNiff⟩ :=
    exists_real_bank_of_local_line hwc hwi (by norm_num) F.F (hw_mid.symm ▸ hF0) hline
  rw [hw_mid, hpos_eq] at hNmem
  have hb_at : ContinuousAt b.pos t := hb_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ₀, hδ₀, hδ₀_N⟩ := Metric.eventually_nhds_iff.1 (hb_at.eventually (hNo.mem_nhds hNmem))
  let δ := min δ₀ db
  have hδ : 0 < δ := lt_min hδ₀ hdb
  have hne0 : ∀ u ∈ Ioo (t - δ) t, (F.F (b.pos u)).im ≠ 0 := fun u hu him0 => by
    have hu_N : b.pos u ∈ N_bank := hδ₀_N (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_left δ₀ db])
    obtain ⟨r, hr, hreq⟩ := (hNiff (b.pos u) hu_N).2 him0
    have hτ_le_T : s - d + 2 * d * r ≤ T := by
      have h1 : s - d + 2 * d * r ≤ s + d := (hw_maps hr).2
      linarith [min_le_right (min da (ρF / 2)) (T - s)]
    have hτ_I : s - d + 2 * d * r ∈ a.I := ha_sub (hd_sub_a (hw_maps hr))
    have hu_I : u ∈ b.I := hb_sub ⟨by linarith [hu.1, min_le_right δ₀ db], by linarith [hu.2]⟩
    exact Set.disjoint_left.1 hdisj ⟨u, ⟨hu_I, hu.2⟩, rfl⟩ ⟨s - d + 2 * d * r, ⟨hτ_I, hτ_le_T⟩, hreq⟩
  have him_cont : ContinuousOn (fun u => (F.F (b.pos u)).im) (Ioo (t - δ) t) :=
    Complex.continuous_im.comp_continuousOn (F.F.continuous.comp_continuousOn
      (hb_cont.mono fun u hu => ⟨by linarith [hu.1, min_le_right δ₀ db], by linarith [hu.2]⟩))
  have hmid : t - δ / 2 ∈ Ioo (t - δ) t := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne0 _ hmid) with hneg | hpos
  · refine ⟨Side.right, Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : t - δ < t)) fun u hu => ?_⟩
    have hlt0 : (F.F (b.pos u)).im < 0 := by
      by_contra hge; push_neg at hge
      obtain ⟨v, hv, hv0⟩ := (isPreconnected_Ioo.image _ him_cont).Icc_subset
        ⟨t - δ / 2, hmid, rfl⟩ ⟨u, hu, rfl⟩ ⟨hneg.le, hge⟩
      exact hne0 v hv hv0
    simpa [Flattening.height, Side.sign] using hlt0
  · refine ⟨Side.left, Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : t - δ < t)) fun u hu => ?_⟩
    have hgt0 : 0 < (F.F (b.pos u)).im := by
      by_contra hle; push_neg at hle
      obtain ⟨v, hv, hv0⟩ := (isPreconnected_Ioo.image _ him_cont).Icc_subset
        ⟨u, hu, rfl⟩ ⟨t - δ / 2, hmid, rfl⟩ ⟨hle, hpos.le⟩
      exact hne0 v hv hv0
    simpa [Flattening.height, Side.sign] using hgt0

theorem exists_branches_of_strict_side {a b : Passage} {s t : ℝ} {e : Side}
    (hp : a.pairedAt b s t) {F : Flattening} (hF : F.straight a s)
    (hb : ∀ᶠ u in 𝓝[<] t, 0 < F.height e b u) :
    ∃ m n : ℤ, F.branches e a b s t m n := by
  obtain ⟨⟨da, hda, _, ha_cont, ha_inj, ha_sec⟩, ⟨db, hdb, _, hb_cont, hb_inj, hb_sec⟩, hpos_eq⟩ := hp
  obtain ⟨hPL, hF0, NF, hNF, hmono, hNF_im⟩ := hF
  obtain ⟨ρF, hρF, hρF_sub⟩ := Metric.mem_nhds_iff.1 hNF
  let d₁ := min da (ρF / 2)
  have hd₁ : 0 < d₁ := lt_min hda (half_pos hρF)
  have hsub₁ : Ioo s (s + d₁) ⊆ Icc (s - da) (s + da) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2, min_le_left da (ρF / 2)]⟩
  have hsub₁_NF : Ioo s (s + d₁) ⊆ NF := fun u hu => hρF_sub (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, min_le_right da (ρF / 2)])
  have hA_cont : ContinuousOn (fun u => F.angle a s u) (Ioo s (s + d₁)) := by
    have h1 : ContinuousOn (fun u => a.arg s u) (Ioo s (s + d₁)) :=
      ha_sec.1.comp (continuousOn_const.prodMk continuousOn_id) fun u hu =>
        ⟨⟨by linarith, by linarith⟩, hsub₁ hu, hu.1⟩
    have h2 : ContinuousOn (fun u => F.L (a.pos s) (a.pos u)) (Ioo s (s + d₁)) :=
      hPL.1.comp (continuousOn_const.prodMk (ha_cont.mono hsub₁)) fun u hu =>
        ⟨mem_univ _, mem_univ _, ha_inj.ne ⟨by linarith, by linarith⟩ (hsub₁ hu) hu.1.ne⟩
    exact h1.add h2
  have hA_int : ∀ u ∈ Ioo s (s + d₁), ∃ m : ℤ, F.angle a s u = fullTurn * m := fun u hu => by
    have hne : a.pos u - a.pos s ≠ 0 := sub_ne_zero.2 (ha_inj.ne (hsub₁ hu) ⟨by linarith, by linarith⟩ hu.1.ne')
    have harg1 := ha_sec.2 (s, u) ⟨⟨by linarith, by linarith⟩, hsub₁ hu, hu.1⟩
    have harg2 := (hPL.2 (a.pos s) (mem_univ _) (a.pos u) (mem_univ _) (ha_inj.ne ⟨by linarith, by linarith⟩ (hsub₁ hu) hu.1.ne)).1
    have hprod := N27_2.arg_mul harg1 harg2
    have hmul : (a.pos u - a.pos s) * ((F.F (a.pos u) - F.F (a.pos s)) / (a.pos u - a.pos s)) = F.F (a.pos u) := by
      rw [mul_div_cancel₀ _ hne, hF0, sub_zero]
    rw [hmul] at hprod
    have him0 : (F.F (a.pos u)).im = 0 := hNF_im u (hsub₁_NF hu)
    have hre_pos : 0 < (F.F (a.pos u)).re := by
      have := hmono (mem_of_mem_nhds hNF) (hsub₁_NF hu) hu.1
      rwa [hF0, Complex.zero_re] at this
    have hF_real : F.F (a.pos u) = ((F.F (a.pos u)).re : ℂ) := Complex.ext rfl (by simp [him0])
    have hnorm : ‖F.F (a.pos u)‖ = (F.F (a.pos u)).re := by
      rw [hF_real, Complex.norm_real, Real.norm_of_nonneg hre_pos.le]
    have hcis1 : Complex.exp ((F.angle a s u : ℂ) * Complex.I) = 1 := by
      have h2 := hprod.2; rw [hnorm, ← hF_real] at h2
      exact mul_left_cancel₀ hprod.1 (by simpa [Flattening.angle, cis] using h2.symm.trans (mul_one _).symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hcis1
    refine ⟨m, ?_⟩; have him := congrArg Complex.im hm; simp [fullTurn] at him; linarith
  have hmid₁ : s + d₁ / 2 ∈ Ioo s (s + d₁) := ⟨by linarith, by linarith⟩
  obtain ⟨m, hm_mid⟩ := hA_int _ hmid₁
  have hm_ev : ∀ᶠ u in 𝓝[>] s, F.angle a s u = fullTurn * m :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : s < s + d₁)) fun u hu =>
      (connected_turn_constant' isPreconnected_Ioo hA_cont
        (fun x hx => let ⟨k, hk⟩ := hA_int x hx; ⟨k, by rw [hk, mul_comm]⟩) hu hmid₁).trans hm_mid
  obtain ⟨l, hl, hlb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hb
  let d₂ := min db (t - l)
  have hd₂ : 0 < d₂ := lt_min hdb (sub_pos.2 hl)
  have hsub₂ : Ioo (t - d₂) t ⊆ Icc (t - db) (t + db) := fun u hu =>
    ⟨by linarith [hu.1, min_le_left db (t - l)], by linarith [hu.2]⟩
  have hsub₂_ht : ∀ u ∈ Ioo (t - d₂) t, 0 < F.height e b u := fun u hu =>
    hlb ⟨by linarith [hu.1, min_le_right db (t - l)], hu.2⟩
  have hB_cont : ContinuousOn (fun u => F.angle b u t - Flattening.halfArg e (-F.F (b.pos u))) (Ioo (t - d₂) t) := by
    have h1 : ContinuousOn (fun u => b.arg u t) (Ioo (t - d₂) t) :=
      hb_sec.1.comp (continuousOn_id.prodMk continuousOn_const) fun u hu =>
        ⟨hsub₂ hu, ⟨by linarith, by linarith⟩, hu.2⟩
    have h2 : ContinuousOn (fun u => F.L (b.pos u) (b.pos t)) (Ioo (t - d₂) t) :=
      hPL.1.comp ((hb_cont.mono hsub₂).prodMk continuousOn_const) fun u hu =>
        ⟨mem_univ _, mem_univ _, hb_inj.ne (hsub₂ hu) ⟨by linarith, by linarith⟩ hu.2.ne⟩
    have h3 : ContinuousOn (fun u => Flattening.halfArg e (-F.F (b.pos u))) (Ioo (t - d₂) t) := by
      have harg_c : ContinuousOn (fun u => (-F.F (b.pos u)).arg) (Ioo (t - d₂) t) :=
        Complex.continuousOn_arg.comp (F.F.continuous.neg.comp_continuousOn (hb_cont.mono hsub₂))
          fun u hu => Complex.mem_slitPlane_iff.2 (Or.inr fun him0 => by
            have hh := hsub₂_ht u hu; simp only [Complex.neg_im, neg_eq_zero] at him0
            simp [Flattening.height, him0] at hh)
      refine harg_c.congr fun u hu => N27_2.halfArg_eq e (fun him0 => by
        have hh := hsub₂_ht u hu; simp only [Complex.neg_im, neg_eq_zero] at him0
        simp [Flattening.height, him0] at hh)
    exact (h1.add h2).sub h3
  have hB_int : ∀ u ∈ Ioo (t - d₂) t, ∃ n : ℤ,
      F.angle b u t - Flattening.halfArg e (-F.F (b.pos u)) = fullTurn * n := fun u hu => by
    have hne : b.pos t - b.pos u ≠ 0 := sub_ne_zero.2 (hb_inj.ne ⟨by linarith, by linarith⟩ (hsub₂ hu) hu.2.ne')
    have harg1 := hb_sec.2 (u, t) ⟨hsub₂ hu, ⟨by linarith, by linarith⟩, hu.2⟩
    have harg2 := (hPL.2 (b.pos u) (mem_univ _) (b.pos t) (mem_univ _) (hb_inj.ne (hsub₂ hu) ⟨by linarith, by linarith⟩ hu.2.ne)).1
    have hprod := N27_2.arg_mul harg1 harg2
    have hmul : (b.pos t - b.pos u) * ((F.F (b.pos t) - F.F (b.pos u)) / (b.pos t - b.pos u)) = -F.F (b.pos u) := by
      rw [mul_div_cancel₀ _ hne, ← hpos_eq, hF0, zero_sub]
    rw [hmul] at hprod
    have him_ne : (-F.F (b.pos u)).im ≠ 0 := fun him0 => by
      have hh := hsub₂_ht u hu; simp only [Complex.neg_im, neg_eq_zero] at him0; simp [Flattening.height, him0] at hh
    rw [N27_2.halfArg_eq e him_ne]
    have hcis1 : Complex.exp (((F.angle b u t - (-F.F (b.pos u)).arg : ℝ) : ℂ) * Complex.I) = 1 := by
      have h2 := hprod.2; have h3 := Complex.norm_mul_exp_arg_mul_I (-F.F (b.pos u))
      have hnorm_ne : (‖-F.F (b.pos u)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hprod.1).ne'
      have heq_exp : Complex.exp ((F.angle b u t : ℂ) * Complex.I) =
          Complex.exp (((-F.F (b.pos u)).arg : ℂ) * Complex.I) :=
        mul_left_cancel₀ hnorm_ne (by simpa [Flattening.angle, cis] using h2.symm.trans h3.symm)
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq_exp, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hcis1
    refine ⟨n, ?_⟩; have him := congrArg Complex.im hn; simp [fullTurn] at him; linarith
  have hmid₂ : t - d₂ / 2 ∈ Ioo (t - d₂) t := ⟨by linarith, by linarith⟩
  obtain ⟨n, hn_mid⟩ := hB_int _ hmid₂
  have hn_ev : ∀ᶠ u in 𝓝[<] t, F.angle b u t = Flattening.halfArg e (-F.F (b.pos u)) + fullTurn * n :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : t - d₂ < t)) fun u hu => by
      have hconst := connected_turn_constant' isPreconnected_Ioo hB_cont
        (fun x hx => let ⟨k, hk⟩ := hB_int x hx; ⟨k, by rw [hk, mul_comm]⟩) hu hmid₂
      linarith [hconst.trans hn_mid]
  exact ⟨m, n, hm_ev, hn_ev⟩

theorem exists_signed_at_firstAt {a b : Passage} {k T s t : ℝ} (hfa : a.firstAt b T s t) :
    ∃ e d, a.signed b k s t e d := by
  have hp : a.pairedAt b s t := ⟨hfa.2.2.1.1, hfa.2.2.2.1.1, hfa.2.2.2.2.1⟩
  obtain ⟨F, hF⟩ := exists_flattening_of_localArc hp.1
  obtain ⟨e, hb⟩ := firstAt_strict_side_of_flattening hfa hF
  obtain ⟨m, n, hbr⟩ := exists_branches_of_strict_side hp hF hb
  exact ⟨e, b.offset - a.offset + ((n - m : ℤ) : ℝ) * period k, hp, F, hF,
    ⟨hb.mono fun _ h => h.le, hb.frequently⟩, m, n, hbr, rfl⟩

theorem raises_of_signed {a b : Passage} {k s t : ℝ} {e : Side} {d : ℝ}
    (h : a.signed b k s t e d) : a.raises b k d := by
  obtain ⟨_, _, _, _, m, n, _, hd⟩ := h; exact ⟨n - m, hd⟩

theorem signed_unique_at_firstAt {a b : Passage} {k T s t : ℝ} {e₁ e₂ : Side} {d₁ d₂ : ℝ}
    (hk : flowing k) (hfa : a.firstAt b T s t)
    (h₁ : a.signed b k s t e₁ d₁) (h₂ : a.signed b k s t e₂ d₂) :
    e₁ = e₂ ∧ d₁ = d₂ := by
  obtain ⟨hp, F₁, hF₁, hfrom₁, m₁, n₁, hbr₁, hd₁⟩ := h₁
  obtain ⟨_, F₂, hF₂, hfrom₂, m₂, n₂, hbr₂, hd₂⟩ := h₂
  obtain ⟨e₁', hb₁'⟩ := firstAt_strict_side_of_flattening hfa hF₁
  obtain ⟨e₂', hb₂'⟩ := firstAt_strict_side_of_flattening hfa hF₂
  have he₁_eq : e₁' = e₁ := by
    by_contra hne; have hopp : e₁' = e₁.opp := by cases e₁ <;> cases e₁' <;> simp_all [Side.opp]
    obtain ⟨u, h1, h2⟩ := (hfrom₁.2.and_eventually hb₁').exists; rw [hopp] at h2
    cases e₁ <;> simp [Flattening.height, Side.opp, Side.sign] at h1 h2 <;> linarith
  subst he₁_eq
  have he₂_eq : e₂' = e₂ := by
    by_contra hne; have hopp : e₂' = e₂.opp := by cases e₂ <;> cases e₂' <;> simp_all [Side.opp]
    obtain ⟨u, h1, h2⟩ := (hfrom₂.2.and_eventually hb₂').exists; rw [hopp] at h2
    cases e₂ <;> simp [Flattening.height, Side.opp, Side.sign] at h1 h2 <;> linarith
  subst he₂_eq
  obtain ⟨W, hW, hsame⟩ := flattenings_same_side hp.1 hF₁ hF₂
  have hb_W : ∀ᶠ u in 𝓝[<] t, b.pos u ∈ W := by
    obtain ⟨db, hdb, _, hcb, _, _⟩ := hp.2
    have hca : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    exact (hca.tendsto.mono_left nhdsWithin_le_nhds).eventually (hp.2.2 ▸ hW)
  have he_eq : e₁' = e₂' := by
    by_contra hne; have hopp : e₂' = e₁'.opp := by cases e₁' <;> cases e₂' <;> simp_all [Side.opp]
    obtain ⟨u, huW, h1, h2⟩ := (hb_W.and (hb₁'.and hb₂')).exists
    rw [hopp] at h2
    cases e₁' <;> simp [Flattening.height, Side.opp, Side.sign] at h1 h2
    · exact not_lt.2 ((hsame _ huW).1.1 h1).le (by linarith)
    · exact not_lt.2 ((hsame _ huW).2.1 (by linarith)).le (by linarith)
  subst he_eq
  obtain ⟨⟨V, x, y, hV⟩, hdiff₁⟩ := n27_2 k hk e₁' a b s t hp F₁ hF₁ hb₁' m₁ n₁ hbr₁
  have hdiff₂ := (n27_2 k hk e₁' a b s t hp F₂ hF₂ hb₂' m₂ n₂ hbr₂).2 V x y hV
  obtain ⟨u, hu⟩ := ((hdiff₁ V x y hV).and hdiff₂).exists
  obtain ⟨v, hv1, hv2⟩ := (hu.1.and hu.2).exists
  refine ⟨rfl, ?_⟩; rw [hd₁, hd₂]; linarith

theorem crossesAt_implies_signed_at_firstAt {a b : Passage} {k T s t : ℝ} {e : Side}
    (hk : flowing k) (hfa : a.firstAt b T s t) (hcr : a.crossesAt b s t e) :
    ∃ d, a.signed b k s t e d := by
  obtain ⟨hp, F, hF, hsw⟩ := hcr
  obtain ⟨e', hb'⟩ := firstAt_strict_side_of_flattening hfa hF
  have heq : e' = e := by
    by_contra hne; have hopp : e' = e.opp := by cases e <;> cases e' <;> simp_all [Side.opp]
    obtain ⟨u, h1, h2⟩ := (hsw.1.and_eventually hb').exists; rw [hopp] at h2
    cases e <;> simp [Flattening.height, Side.opp, Side.sign] at h1 h2 <;> linarith
  subst heq
  obtain ⟨m, n, hbr⟩ := exists_branches_of_strict_side hp hF hb'
  exact ⟨b.offset - a.offset + ((n - m : ℤ) : ℝ) * period k, hp, F, hF,
    ⟨hb'.mono fun _ h => h.le, hb'.frequently⟩, m, n, hbr, rfl⟩

/-! ### Part 4: Conformal `GateChart` invariance of the entire local `Passage.rule` -/

/-- Under a conformal `GateChart` `C` carrying `a` to `v₁` at `(s, u₁)`, ANY flattenings
`F_a.straight a s` and `F_v.straight v₁ u₁` agree on the signs of imaginary parts via `C.map`! -/
/-- Local chart regularity: `GateChart.good C O` without the unused `points C.cap ⊆ H` conjunct,
allowing interior physical charts anywhere in `ℂ` (e.g. `C.map = id`, `C.arg = C.turn = 0` on a
small disk inside `O` for Lead 27.5 / Q016). -/
abbrev LocalChartGood (C : GateChart) (O : Window) : Prop :=
  let V := points C.cap
  IsConnected V ∧ DifferentiableOn ℂ C.map V ∧
  InjOn C.map V ∧ MapsTo C.map V (points O) ∧
  Lift V C.map C.arg ∧ PairLift V C.map C.turn ∧
  ∀ z ∈ V, Tendsto (C.turn z) (𝓝[≠] z) (𝓝 (C.arg z))

/-- Local chart transport data: `GateChart.carries C k a s v u` without the unused `v.gateArc u`
conjunct (for arbitrary interior ordinary-helper local clocks). -/
abbrev LocalChartCarries (C : GateChart) (k : ℝ) (a : Passage) (s : ℝ) (v : Passage) (u : ℝ) : Prop :=
  ∃ I : Set ℝ, I ∈ 𝓝 s ∧ I ⊆ a.I ∧
    ∃ t : ℝ → ℝ, t s = u ∧ MapsTo t I v.I ∧
      StrictMonoOn t I ∧ ContinuousOn t I ∧
      (∀ r ∈ I, v.pos (t r) ∈ points C.cap ∧ C.map (v.pos (t r)) = a.pos r) ∧
      ∀ r ∈ I, ∀ w ∈ I, r < w →
        a.offset + chi k * a.arg r w =
          v.offset + chi k * (v.arg (t r) (t w) + C.turn (v.pos (t r)) (v.pos (t w)))

/-- Core side-preservation lemma without the unused `points C.cap ⊆ H` and `v₁.gateArc u₁` conjuncts. -/
theorem gateChart_same_side_local {O : Window} {C : GateChart} {k : ℝ}
    {a v₁ : Passage} {s u₁ : ℝ} (hC : LocalChartGood C O) (h1 : LocalChartCarries C k a s v₁ u₁)
    (hla : a.localArc s) (hlv : v₁.localArc u₁)
    {Fa Fv : Flattening} (hFa : Fa.straight a s) (hFv : Fv.straight v₁ u₁) :
    ∃ W ∈ 𝓝 (v₁.pos u₁), W ⊆ points C.cap ∧ ∀ w ∈ W,
      (0 < (Fv.F w).im ↔ 0 < (Fa.F (C.map w)).im) ∧ ((Fv.F w).im < 0 ↔ (Fa.F (C.map w)).im < 0) := by
  obtain ⟨Ia, hIa_nhds, _, t₁, ht₁_s, _, ht₁_mono, ht₁_cont, ht₁_pos, _⟩ := h1
  obtain ⟨da, hda, _, hca, hia, _⟩ := hla
  obtain ⟨dv, hdv, _, hcv, hiv, _⟩ := hlv
  obtain ⟨Na, hNa, hma, hima⟩ := hFa.2.2
  obtain ⟨Nv, hNv, hmv, himv⟩ := hFv.2.2
  -- Pick `δ > 0` so `Icc (s - δ) (s + δ) ⊆ Ia ∩ Na ∩ Icc (s-da) (s+da)` and `t₁ '' Icc (s-δ) (s+δ) ⊆ Nv ∩ Icc (u₁-dv) (u₁+dv)`.
  have ht₁_at : ContinuousAt t₁ s := ht₁_cont.continuousAt hIa_nhds
  have ht₁_nhds : t₁ ⁻¹' (Nv ∩ Icc (u₁ - dv) (u₁ + dv)) ∈ 𝓝 s :=
    ht₁_at.preimage_mem_nhds (ht₁_s.symm ▸ Filter.inter_mem hNv (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem hIa_nhds hNa) (Filter.inter_mem (Icc_mem_nhds (by linarith : s - da < s) (by linarith : s < s + da)) ht₁_nhds))
  let δ := ρ₀ / 2
  have hδ : 0 < δ := half_pos hρ₀
  have hsub_all : ∀ q ∈ Icc (s - δ) (s + δ),
      q ∈ Ia ∧ q ∈ Na ∧ q ∈ Icc (s - da) (s + da) ∧ t₁ q ∈ Nv ∧ t₁ q ∈ Icc (u₁ - dv) (u₁ + dv) := fun q hq => by
    have h1' := hρ₀_sub (show q ∈ ball s ρ₀ by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
    exact ⟨h1'.1.1, h1'.1.2, h1'.2.1, h1'.2.2.1, h1'.2.2.2⟩
  let g : ℂ → ℂ := fun z => Fa.F (C.map (Fv.F.symm z))
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [Fv.F.symm_apply_eq.2 hFv.2.1.symm, ← ht₁_s, (ht₁_pos s (mem_of_mem_nhds hIa_nhds)).2, hFa.2.1]
  -- Find `r_cap > 0` so `Fv.F.symm '' closedBall 0 r_cap ⊆ points C.cap`!
  have h0_cap : (0 : ℂ) ∈ Fv.F.symm ⁻¹' points C.cap := by
    change Fv.F.symm 0 ∈ points C.cap
    rw [Fv.F.symm_apply_eq.2 hFv.2.1.symm, ← ht₁_s]; exact (ht₁_pos s (mem_of_mem_nhds hIa_nhds)).1
  obtain ⟨r_cap, hr_cap, hr_cap_sub⟩ := Metric.isOpen_iff.1 (C.cap.isOpen.preimage Fv.F.symm.continuous) 0 h0_cap
  -- Axis interval on `Fv`: `t₁(s - δ) < u₁ < t₁(s + δ)`, so `Fv.F (v₁.pos (t₁ (s - δ))).re < 0 < Fv.F (v₁.pos (t₁ (s + δ))).re`.
  have hlt_lo : (Fv.F (v₁.pos (t₁ (s - δ)))).re < 0 := by
    have hlt : t₁ (s - δ) < u₁ := ht₁_s ▸ ht₁_mono (hsub_all _ ⟨le_rfl, by linarith⟩).1 (mem_of_mem_nhds hIa_nhds) (by linarith)
    have := hmv (hsub_all _ ⟨le_rfl, by linarith⟩).2.2.2.1 (mem_of_mem_nhds hNv) hlt
    rwa [hFv.2.1, Complex.zero_re] at this
  have hgt_hi : 0 < (Fv.F (v₁.pos (t₁ (s + δ)))).re := by
    have hgt : u₁ < t₁ (s + δ) := ht₁_s ▸ ht₁_mono (mem_of_mem_nhds hIa_nhds) (hsub_all _ ⟨by linarith, le_rfl⟩).1 (by linarith)
    have := hmv (mem_of_mem_nhds hNv) (hsub_all _ ⟨by linarith, le_rfl⟩).2.2.2.1 hgt
    rwa [hFv.2.1, Complex.zero_re] at this
  let r_ax := min (-(Fv.F (v₁.pos (t₁ (s - δ)))).re) ((Fv.F (v₁.pos (t₁ (s + δ)))).re)
  have hr_ax : 0 < r_ax := lt_min (neg_pos.2 hlt_lo) hgt_hi
  have hre_c : ContinuousOn (fun q => (Fv.F (v₁.pos (t₁ q))).re) (Icc (s - δ) (s + δ)) :=
    Complex.continuous_re.comp_continuousOn (Fv.F.continuous.comp_continuousOn
      (hcv.comp (ht₁_cont.mono fun q hq => (hsub_all q hq).1) fun q hq => (hsub_all q hq).2.2.2.2))
  have hreal_mem : ∀ x ∈ Icc (-(r_ax / 2)) (r_ax / 2), ∃ q ∈ Icc (s - δ) (s + δ),
      Fv.F (v₁.pos (t₁ q)) = (x : ℂ) := fun x hx => by
    obtain ⟨q, hq, hqeq⟩ := intermediate_value_Icc (by linarith : s - δ ≤ s + δ) hre_c
      ⟨by linarith [hx.1, min_le_left (-(Fv.F (v₁.pos (t₁ (s - δ)))).re) ((Fv.F (v₁.pos (t₁ (s + δ)))).re)],
       by linarith [hx.2, min_le_right (-(Fv.F (v₁.pos (t₁ (s - δ)))).re) ((Fv.F (v₁.pos (t₁ (s + δ)))).re)]⟩
    exact ⟨q, hq, Complex.ext hqeq (himv _ (hsub_all q hq).2.2.2.1)⟩
  have hg_pos : ∀ x ∈ Ioc (0 : ℝ) (r_ax / 2), (g (x : ℂ)).im = 0 ∧ 0 < (g (x : ℂ)).re := fun x hx => by
    obtain ⟨q, hq, hqeq⟩ := hreal_mem x ⟨by linarith [hx.1], hx.2⟩
    have hsq : s < q := by
      by_contra hle; push_neg at hle
      rcases hle.eq_or_lt with rfl | hlt
      · rw [ht₁_s, hFv.2.1] at hqeq; exact hx.1.ne (congrArg Complex.re hqeq)
      · have := hmv (hsub_all q hq).2.2.2.1 (mem_of_mem_nhds hNv)
          (ht₁_s ▸ ht₁_mono (hsub_all q hq).1 (mem_of_mem_nhds hIa_nhds) hlt)
        rw [hqeq, hFv.2.1] at this; simp at this; linarith [hx.1]
    have hgx : g (x : ℂ) = Fa.F (a.pos q) := by
      dsimp only [g]; rw [← hqeq, Fv.F.symm_apply_apply, (ht₁_pos q (hsub_all q hq).1).2]
    rw [hgx]; refine ⟨hima q (hsub_all q hq).2.1, ?_⟩
    have := hma (mem_of_mem_nhds hNa) (hsub_all q hq).2.1 hsq; rwa [hFa.2.1, Complex.zero_re] at this
  have hg_neg : ∀ x ∈ Ico (-(r_ax / 2)) (0 : ℝ), (g (x : ℂ)).im = 0 ∧ (g (x : ℂ)).re < 0 := fun x hx => by
    obtain ⟨q, hq, hqeq⟩ := hreal_mem x ⟨hx.1, by linarith [hx.2]⟩
    have hqs : q < s := by
      by_contra hle; push_neg at hle
      rcases hle.eq_or_lt with rfl | hlt
      · rw [ht₁_s, hFv.2.1] at hqeq; exact hx.2.ne' (congrArg Complex.re hqeq)
      · have := hmv (mem_of_mem_nhds hNv) (hsub_all q hq).2.2.2.1
          (ht₁_s ▸ ht₁_mono (mem_of_mem_nhds hIa_nhds) (hsub_all q hq).1 hlt)
        rw [hqeq, hFv.2.1] at this; simp at this; linarith [hx.2]
    have hgx : g (x : ℂ) = Fa.F (a.pos q) := by
      dsimp only [g]; rw [← hqeq, Fv.F.symm_apply_apply, (ht₁_pos q (hsub_all q hq).1).2]
    rw [hgx]; refine ⟨hima q (hsub_all q hq).2.1, ?_⟩
    have := hma (hsub_all q hq).2.1 (mem_of_mem_nhds hNa) hqs; rwa [hFa.2.1, Complex.zero_re] at this
  -- Local bank for `Fa` on `a.pos '' [s - δ, s + δ]`!
  let w_a : ℝ → ℂ := fun τ => a.pos (s - δ + 2 * δ * τ)
  have hwm : MapsTo (fun τ : ℝ => s - δ + 2 * δ * τ) (Icc 0 1) (Icc (s - δ) (s + δ)) := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hwc : ContinuousOn w_a (Icc 0 1) :=
    (hca.mono fun q hq => (hsub_all q hq).2.2.1).comp (by fun_prop).continuousOn hwm
  have hwi : InjOn w_a (Icc 0 1) := fun τ₁ hτ₁ τ₂ hτ₂ he => by
    have := hia (hsub_all _ (hwm hτ₁)).2.2.1 (hsub_all _ (hwm hτ₂)).2.2.1 he; nlinarith [hδ]
  have hwmid : w_a (1 / 2) = a.pos s := by dsimp only [w_a]; congr 1; ring
  have hwline : ∀ᶠ τ in 𝓝 (1 / 2 : ℝ), (Fa.F (w_a τ)).im = 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)] with τ hτ
    exact hima _ (hsub_all _ (hwm (Ioo_subset_Icc_self hτ))).2.1
  obtain ⟨Na_b, hNa_bo, hNa_bm, hNa_bi⟩ :=
    exists_real_bank_of_local_line hwc hwi (by norm_num) Fa.F (hwmid.symm ▸ hFa.2.1) hwline
  rw [hwmid] at hNa_bm
  have h0_Nb : (0 : ℂ) ∈ (C.map ∘ Fv.F.symm) ⁻¹' Na_b := by
    change C.map (Fv.F.symm 0) ∈ Na_b
    rw [Fv.F.symm_apply_eq.2 hFv.2.1.symm, ← ht₁_s, (ht₁_pos s (mem_of_mem_nhds hIa_nhds)).2]; exact hNa_bm
  have hC_cont_at : ContinuousAt (C.map ∘ Fv.F.symm) 0 :=
    (hC.2.1.continuousOn.continuousAt (C.cap.isOpen.mem_nhds h0_cap)).comp Fv.F.symm.continuous.continuousAt
  obtain ⟨r_b, hr_b, hr_b_sub⟩ := Metric.eventually_nhds_iff.1 (hC_cont_at.eventually (hNa_bo.mem_nhds hNa_bm))
  let r := min (min (r_ax / 2) (r_cap / 2)) (r_b / 2)
  have hr : 0 < r := lt_min (lt_min (half_pos hr_ax) (half_pos hr_cap)) (half_pos hr_b)
  have hcb_cap : MapsTo Fv.F.symm (closedBall (0 : ℂ) r) (points C.cap) := fun z hz =>
    hr_cap_sub (closedBall_subset_ball (by linarith [(min_le_left _ _).trans (min_le_right _ _)]) hz)
  have hgc : ContinuousOn g (closedBall 0 r) :=
    Fa.F.continuous.comp_continuousOn ((hC.2.1.continuousOn).comp Fv.F.symm.continuous.continuousOn hcb_cap)
  have hgi : InjOn g (closedBall 0 r) :=
    Fa.F.injective.injOn.comp (hC.2.2.1.comp Fv.F.symm.injective.injOn hcb_cap) (mapsTo_univ _ _)
  have hgopen : IsOpen (g '' ball 0 r) := by
    -- `Fv.F.symm '' ball 0 r` is an open subset of `points C.cap`, and `C.map` is nonconstant holomorphic hence open!
    have hV_open : IsOpen (Fv.F.symm '' ball 0 r) := Fv.F.symm.isOpenMap _ isOpen_ball
    have hV_sub : Fv.F.symm '' ball 0 r ⊆ points C.cap := by
      rintro _ ⟨z, hz, rfl⟩; exact hcb_cap (ball_subset_closedBall hz)
    -- Every injective holomorphic function on an open set is an open map (`OpenMappingTheorem` / `Complex.isOpenMap_of_differentiableOn` or `LQGMetric` / `Koebe`):
    -- Wait: we can use `QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn` + `HasStrictFDerivAt.isOpen_image`!
    have hC_open : IsOpen (C.map '' (Fv.F.symm '' ball 0 r)) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨w, hw, rfl⟩
      have hw_cap : w ∈ points C.cap := hV_sub hw
      have hd_ne : deriv C.map w ≠ 0 :=
        QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn C.cap.isOpen hC.2.1 hC.2.2.1 hw_cap
      have hda : DifferentiableAt ℂ C.map w := hC.2.1.differentiableAt (C.cap.isOpen.mem_nhds hw_cap)
      have hstr : HasStrictDerivAt C.map (deriv C.map w) w :=
        (hC.2.1.analyticAt (C.cap.isOpen.mem_nhds hw_cap)).hasStrictDerivAt
      exact hstr.map_nhds_eq_of_ne_zero hd_ne ▸ Filter.image_mem_map (hV_open.mem_nhds hw)
    rw [show g '' ball 0 r = Fa.F '' (C.map '' (Fv.F.symm '' ball 0 r)) by
      ext y; simp [g]]
    exact Fa.F.isOpenMap _ hC_open
  have hg_off : ∀ z ∈ closedBall (0 : ℂ) r, z.im ≠ 0 → (g z).im ≠ 0 := fun z hz hzim hgim => by
    have hzNb : C.map (Fv.F.symm z) ∈ Na_b := hr_b_sub (by
      have := mem_closedBall_zero_iff.1 hz; rw [dist_zero_right]; linarith [min_le_right (min (r_ax / 2) (r_cap / 2)) (r_b / 2)])
    obtain ⟨τ, hτ, hτeq⟩ := (hNa_bi _ hzNb).2 hgim
    have hq := hwm hτ
    have hCeq : C.map (Fv.F.symm z) = C.map (v₁.pos (t₁ (s - δ + 2 * δ * τ))) := by
      rw [← hτeq]; exact (ht₁_pos _ (hsub_all _ hq).1).2.symm
    have hveq : Fv.F.symm z = v₁.pos (t₁ (s - δ + 2 * δ * τ)) :=
      hC.2.2.1 (hcb_cap hz) (ht₁_pos _ (hsub_all _ hq).1).1 hCeq
    have hzeq : z = Fv.F (v₁.pos (t₁ (s - δ + 2 * δ * τ))) := by rw [← hveq, Fv.F.apply_symm_apply]
    exact hzim (by rw [hzeq]; exact himv _ (hsub_all _ hq).2.2.2.1)
  have hPL_g := pairLift_chart_comp hC.2.2.2.2.2.1 hC.2.1.continuousOn hC.2.2.1 hcb_cap hFv.1 hFa.1
  have hpres := pairLift_preserves_upper_half hr hgc hgi hgopen hPL_g hg0
    (fun x hx => hg_pos x ⟨hx.1, hx.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩)
    (fun x hx => hg_neg x ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))).trans hx.1, hx.2⟩) hg_off
  refine ⟨Fv.F ⁻¹' ball 0 r, (isOpen_ball.preimage Fv.F.continuous).mem_nhds (by simp [hFv.2.1, hr]),
    fun w hw => hcb_cap (ball_subset_closedBall hw) |> fun h => by simpa using h, fun w hw => ?_⟩
  have hcb : Fv.F w ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hw
  have hg_eq : g (Fv.F w) = Fa.F (C.map w) := by simp [g]
  have hreal0 : (Fv.F w).im = 0 → (Fa.F (C.map w)).im = 0 := fun him0 => by
    have hre : |(Fv.F w).re| ≤ r_ax / 2 := (Complex.abs_re_le_norm _).trans
      ((mem_closedBall_zero_iff.1 hcb).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hzeq : Fv.F w = ((Fv.F w).re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [← hg_eq, hzeq]
    rcases lt_trichotomy (Fv.F w).re 0 with hrl | hr0 | hrg
    · exact (hg_neg _ ⟨(abs_le.1 hre).1, hrl⟩).1
    · rw [hr0, Complex.ofReal_zero, hg0, Complex.zero_im]
    · exact (hg_pos _ ⟨hrg, (abs_le.1 hre).2⟩).1
  constructor
  · constructor
    · intro h; rw [← hg_eq]; exact hpres.1 _ hcb h
    · intro h; by_contra hle; push_neg at hle
      rcases hle.eq_or_lt with heq0 | hlt
      · linarith [hreal0 heq0]
      · linarith [hpres.2 _ hcb hlt, hg_eq]
  · constructor
    · intro h; rw [← hg_eq]; exact hpres.2 _ hcb h
    · intro h; by_contra hge; push_neg at hge
      rcases hge.eq_or_lt with heq0 | hgt
      · linarith [hreal0 heq0.symm]
      · linarith [hpres.1 _ hcb hgt, hg_eq]

/-- Exact wrapper of `gateChart_same_side_local` for `GateChart.good` and `GateChart.carries`. -/
theorem gateChart_same_side {O : Window} {C : GateChart} {k : ℝ}
    {a v₁ : Passage} {s u₁ : ℝ} (hC : C.good O) (h1 : C.carries k a s v₁ u₁)
    (hla : a.localArc s) (hlv : v₁.localArc u₁)
    {Fa Fv : Flattening} (hFa : Fa.straight a s) (hFv : Fv.straight v₁ u₁) :
    ∃ W ∈ 𝓝 (v₁.pos u₁), W ⊆ points C.cap ∧ ∀ w ∈ W,
      (0 < (Fv.F w).im ↔ 0 < (Fa.F (C.map w)).im) ∧ ((Fv.F w).im < 0 ↔ (Fa.F (C.map w)).im < 0) :=
  gateChart_same_side_local hC.2 h1.2 hla hlv hFa hFv

/-- Explicit `Real.arccos` formula for `Flattening.halfArg` on the closed `e`-half-plane minus `0`. -/
theorem halfArg_eq_arccos {e : Side} {u : ℂ} (hu : u ≠ 0) (him : 0 ≤ e.sign * u.im) :
    Flattening.halfArg e u = e.sign * Real.arccos (u.re / ‖u‖) := by
  cases e with
  | right =>
    simp only [Flattening.halfArg, Side.select, Side.sign, one_mul] at him ⊢
    have hcos : Real.cos u.arg = u.re / ‖u‖ := Complex.cos_arg hu
    rw [← hcos, Real.arccos_cos (Complex.arg_nonneg_iff.2 him) (Complex.arg_le_pi u)]
  | left =>
    simp only [Flattening.halfArg, Side.select, Side.sign, neg_one_mul] at him ⊢
    have hsu : star u ≠ 0 := by simpa using hu
    have hsim : 0 ≤ (star u).im := by simpa using him
    have hcos : Real.cos (star u).arg = (star u).re / ‖star u‖ := Complex.cos_arg hsu
    have hre : (star u).re = u.re := rfl
    have hnorm : ‖star u‖ = ‖u‖ := norm_star u
    rw [← hnorm, ← hre, ← hcos,
      Real.arccos_cos (Complex.arg_nonneg_iff.2 hsim) (Complex.arg_le_pi (star u))]
    ring

/-- `Flattening.halfArg e u` is an argument of `u` whenever `u ≠ 0` and `0 ≤ e.sign * u.im`. -/
theorem argOf_halfArg {e : Side} {u : ℂ} (hu : u ≠ 0) (him : 0 ≤ e.sign * u.im) :
    ArgOf (Flattening.halfArg e u) u := by
  refine ⟨hu, ?_⟩
  cases e with
  | right =>
    simp only [Flattening.halfArg, Side.select, cis]
    exact (Complex.norm_mul_exp_arg_mul_I u).symm
  | left =>
    simp only [Flattening.halfArg, Side.select, cis]
    have h1 := Complex.norm_mul_exp_arg_mul_I (star u)
    have h2 := congrArg star h1
    simp only [star_star, star_mul', star_def, Complex.conj_ofReal, norm_star,
      ← Complex.exp_conj, map_mul, Complex.conj_I] at h2
    convert h2.symm using 2
    · rw [Complex.ofReal_neg]; ring
    · push_cast; ring

/-- The punctured closed half-disk `{z ∈ ball 0 r | z ≠ 0 ∧ 0 ≤ -e.sign * z.im}` is connected. -/
theorem isConnected_punctured_closedHalfDisk {r : ℝ} (hr : 0 < r) (e : Side) :
    IsConnected {z : ℂ | z ∈ Metric.ball (0 : ℂ) r ∧ z ≠ 0 ∧ 0 ≤ -e.sign * z.im} := by
  let S : Set ℂ := {z : ℂ | z ∈ Metric.ball (0 : ℂ) r ∧ z ≠ 0 ∧ 0 ≤ -e.sign * z.im}
  have hbase : ((r / 2 : ℝ) : ℂ) ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · exact_mod_cast (half_pos hr).ne'
    · simp
  refine IsPathConnected.isConnected ⟨((r / 2 : ℝ) : ℂ), hbase, fun z hz => ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz.2.1
  let w : ℂ := ((r / 2 / ‖z‖ : ℝ) : ℂ) * z
  have hw_norm : ‖w‖ = r / 2 := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (half_pos hr) hzn)]
    exact div_mul_cancel₀ (r / 2) hzn.ne'
  have hw_ne : w ≠ 0 := by rw [← norm_pos_iff, hw_norm]; exact half_pos hr
  have hw_im : 0 ≤ -e.sign * w.im := by
    have hwi : w.im = (r / 2 / ‖z‖) * z.im := by simp [w, Complex.mul_im]
    rw [hwi, show -e.sign * (r / 2 / ‖z‖ * z.im) = (r / 2 / ‖z‖) * (-e.sign * z.im) by ring]
    exact mul_nonneg (div_nonneg (half_pos hr).le hzn.le) hz.2.2
  -- Path 1: radial segment from `((r/2) : ℂ)` to `w`? Better: from `w` to `z`, then arc from `(r/2)` to `w`!
  -- First join `(r/2 : ℂ)` to `w` along the semicircle of radius `r/2` in `S`:
  let θ : ℝ := Flattening.halfArg e.opp w
  have hθ_im : 0 ≤ e.opp.sign * w.im := by
    cases e <;> simpa [Side.opp, Side.sign] using hw_im
  have hθ_arg : ArgOf θ w := argOf_halfArg hw_ne hθ_im
  have hθ_range : 0 ≤ e.opp.sign * θ ∧ e.opp.sign * θ ≤ π := by
    rw [halfArg_eq_arccos hw_ne hθ_im]
    have hsq : e.opp.sign * e.opp.sign = 1 := by cases e <;> simp [Side.opp, Side.sign]
    rw [← mul_assoc, hsq, one_mul]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  let γ₁ : Path ((r / 2 : ℝ) : ℂ) w :=
    ⟨⟨fun t : unitInterval => ((r / 2 : ℝ) : ℂ) * cis ((t : ℝ) * θ),
      continuous_const.mul (N21_2.continuous_cis.comp (continuous_subtype_val.mul continuous_const))⟩,
     by simp [cis],
     by simp only [Set.Icc.coe_one, one_mul]; rw [← hw_norm]; exact hθ_arg.2.symm⟩
  have hγ₁_S : ∀ t : unitInterval, γ₁ t ∈ S := fun t => by
    have hnorm_t : ‖γ₁ t‖ = r / 2 := by
      simp only [γ₁, ContinuousMap.coe_mk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), cis, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hnorm_t]; linarith
    · rw [← norm_pos_iff, hnorm_t]; exact half_pos hr
    · have him_t : (γ₁ t).im = (r / 2) * Real.sin ((t : ℝ) * θ) := by
        simp [γ₁, cis, Complex.exp_mul_I]
      rw [him_t]
      have hsin : 0 ≤ e.opp.sign * Real.sin ((t : ℝ) * θ) := by
        cases e with
        | left =>
          simp only [Side.opp, Side.sign, one_mul] at hθ_range ⊢
          exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 hθ_range.1)
            ((mul_le_of_le_one_left hθ_range.1 t.2.2).trans hθ_range.2)
        | right =>
          simp only [Side.opp, Side.sign, neg_one_mul] at hθ_range ⊢
          rw [← Real.sin_neg]
          have h1 : 0 ≤ -((t : ℝ) * θ) := by nlinarith [t.2.1, hθ_range.1]
          have h2 : -((t : ℝ) * θ) ≤ π := by nlinarith [t.2.1, t.2.2, hθ_range.1, hθ_range.2]
          exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      have hsign_eq : -e.sign = e.opp.sign := by cases e <;> simp [Side.opp, Side.sign]
      rw [hsign_eq, show e.opp.sign * (r / 2 * Real.sin ((t : ℝ) * θ)) = (r / 2) * (e.opp.sign * Real.sin ((t : ℝ) * θ)) by ring]
      exact mul_nonneg (half_pos hr).le hsin
  -- Second join `w` to `z` radially inside `S`:
  let γ₂ : Path w z :=
    ⟨⟨fun t : unitInterval => (((1 - (t : ℝ)) * (r / 2 / ‖z‖) + (t : ℝ) : ℝ) : ℂ) * z,
      (Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val)).mul
        continuous_const⟩,
     by simp [w], by simp⟩
  have hγ₂_S : ∀ t : unitInterval, γ₂ t ∈ S := fun t => by
    let α : ℝ := (1 - (t : ℝ)) * (r / 2 / ‖z‖) + (t : ℝ)
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · dsimp only [α]; rw [← ht0, sub_zero, one_mul, add_zero]; exact div_pos (half_pos hr) hzn
      · dsimp only [α]; linarith [mul_nonneg (sub_nonneg.2 t.2.2) (div_nonneg (half_pos hr).le hzn.le)]
    have hnorm_t : ‖γ₂ t‖ = α * ‖z‖ := by
      change ‖(α : ℂ) * z‖ = α * ‖z‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
    have hαz_lt : α * ‖z‖ < r := by
      have hz_lt : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
      dsimp only [α]
      rw [add_mul, mul_assoc, div_mul_cancel₀ (r / 2) hzn.ne']
      nlinarith [t.2.1, t.2.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hnorm_t]; exact hαz_lt
    · rw [← norm_pos_iff, hnorm_t]; exact mul_pos hα_pos hzn
    · have him_t : (γ₂ t).im = α * z.im := by change ((α : ℂ) * z).im = α * z.im; simp [Complex.mul_im]
      rw [him_t, show -e.sign * (α * z.im) = α * (-e.sign * z.im) by ring]
      exact mul_nonneg hα_pos.le hz.2.2
  exact ⟨γ₁.trans γ₂, fun t => by
    dsimp only [Path.trans, ContinuousMap.coe_mk]
    split_ifs <;> [exact hγ₁_S _; exact hγ₂_S _]⟩

/-- **Connectedness calibration for an orientation-preserving `PairLift` preserving `ℝ` and half-planes**:
On a ball `ball 0 r₀`, if `G 0 = 0`, `G` is continuous and injective on `ball 0 r₀`,
`PairLift (ball 0 r₀) G L_G`, `G` maps `(0, r₀)` into `(0, ∞)`, and `G` preserves strict
imaginary-part signs, then there is a SINGLE integer `K : ℤ` such that:
1. `L_G 0 x = K * fullTurn` for all `x ∈ (0, r₀)`,
2. for EVERY side `e : Side` and EVERY `z ∈ ball 0 r₀ \ {0}` with `0 ≤ -e.sign * z.im`:
   `L_G 0 z = Flattening.halfArg e (-G z) - Flattening.halfArg e (-z) + K * fullTurn`! -/
theorem pairLift_halfArg_const {r₀ : ℝ} (hr₀ : 0 < r₀) {G : ℂ → ℂ} {L_G : ℂ → ℂ → ℝ}
    (hG0 : G 0 = 0) (hGc : ContinuousOn G (Metric.ball 0 r₀)) (hGi : InjOn G (Metric.ball 0 r₀))
    (hPL : PairLift (Metric.ball 0 r₀) G L_G)
    (hG_pos : ∀ x ∈ Ioo (0 : ℝ) r₀, 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0)
    (hG_side : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      (0 < z.im ↔ 0 < (G z).im) ∧ (z.im < 0 ↔ (G z).im < 0)) :
    ∃ K : ℤ,
      (∀ x ∈ Ioo (0 : ℝ) r₀, L_G 0 (x : ℂ) = (K : ℝ) * fullTurn) ∧
      ∀ (e : Side) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r₀ → z ≠ 0 → 0 ≤ -e.sign * z.im →
        L_G 0 z = Flattening.halfArg e (-G z) - Flattening.halfArg e (-z) + (K : ℝ) * fullTurn := by
  have hbase_mem : ((r₀ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr₀)]; linarith
  have hbase_ne : ((r₀ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr₀).ne'
  have hbase_arg := (hPL.2 0 (Metric.mem_ball_self hr₀) ((r₀ / 2 : ℝ) : ℂ) hbase_mem hbase_ne.symm).1
  have hbase_pos : 0 < ((G ((r₀ / 2 : ℝ) : ℂ) - G 0) / (((r₀ / 2 : ℝ) : ℂ) - 0)).re ∧
      ((G ((r₀ / 2 : ℝ) : ℂ) - G 0) / (((r₀ / 2 : ℝ) : ℂ) - 0)).im = 0 := by
    rw [hG0, sub_zero, sub_zero]
    have hp := hG_pos (r₀ / 2) ⟨half_pos hr₀, by linarith⟩
    have hGe : G ((r₀ / 2 : ℝ) : ℂ) = ((G ((r₀ / 2 : ℝ) : ℂ)).re : ℂ) := Complex.ext rfl hp.2
    rw [hGe, ← Complex.ofReal_div]
    exact ⟨div_pos hp.1 (half_pos hr₀), rfl⟩
  have hcis_base : cis (L_G 0 ((r₀ / 2 : ℝ) : ℂ)) = 1 := by
    have hval := hbase_arg.2
    set w := (G ((r₀ / 2 : ℝ) : ℂ) - G 0) / (((r₀ / 2 : ℝ) : ℂ) - 0)
    have hwe : w = (w.re : ℂ) := Complex.ext rfl hbase_pos.2
    have hwn : ‖w‖ = w.re := by rw [hwe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbase_pos.1]
    rw [hwn] at hval
    have hne : ((w.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hbase_pos.1.ne'
    have hmul : ((w.re : ℝ) : ℂ) * cis (L_G 0 ((r₀ / 2 : ℝ) : ℂ)) = ((w.re : ℝ) : ℂ) * 1 := by
      rw [mul_one, ← hwe]; exact hval.symm
    exact mul_left_cancel₀ hne hmul
  have hex_K : ∃ K : ℤ, L_G 0 ((r₀ / 2 : ℝ) : ℂ) = (K : ℝ) * fullTurn := by
    obtain ⟨K, hK⟩ := Complex.exp_eq_one_iff.1 (by simpa [cis] using hcis_base)
    refine ⟨K, ?_⟩
    have hIm := congrArg Complex.im hK
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at hIm
    unfold fullTurn; linarith
  obtain ⟨K, hK⟩ := hex_K
  have hmain : ∀ (e : Side) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r₀ → z ≠ 0 → 0 ≤ -e.sign * z.im →
      L_G 0 z = Flattening.halfArg e (-G z) - Flattening.halfArg e (-z) + (K : ℝ) * fullTurn := by
    intro e
    let S : Set ℂ := {z : ℂ | z ∈ Metric.ball (0 : ℂ) r₀ ∧ z ≠ 0 ∧ 0 ≤ -e.sign * z.im}
    have hS_conn : IsConnected S := isConnected_punctured_closedHalfDisk hr₀ e
    have hGz_ne : ∀ z ∈ S, G z ≠ 0 := fun z hz => hG0 ▸ hGi.ne hz.1 (Metric.mem_ball_self hr₀) hz.2.1
    have hGz_im : ∀ z ∈ S, 0 ≤ -e.sign * (G z).im := fun z hz => by
      have hs := hG_side z hz.1
      cases e <;> simp only [Side.sign, neg_neg, one_mul, neg_one_mul] at hz ⊢
      · by_contra hlt; push_neg at hlt; linarith [hs.1.2 hlt, hz.2.2]
      · by_contra hlt; push_neg at hlt; linarith [hs.2.2 (neg_lt_zero.1 hlt), hz.2.2]
    let Φ : ℂ → ℝ := fun z => (L_G 0 z - (Flattening.halfArg e (-G z) - Flattening.halfArg e (-z))) / fullTurn
    have hΦ_cont : ContinuousOn Φ S := by
      have hL_c : ContinuousOn (fun z => L_G 0 z) S :=
        hPL.1.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz => ⟨Metric.mem_ball_self hr₀, hz.1, hz.2.1.symm⟩
      have hh1_c : ContinuousOn (fun z => Flattening.halfArg e (-G z)) S := by
        have heq : EqOn (fun z => Flattening.halfArg e (-G z))
            (fun z => e.sign * Real.arccos ((-G z).re / ‖-G z‖)) S := fun z hz =>
          halfArg_eq_arccos (neg_ne_zero.2 (hGz_ne z hz)) (by simpa using hGz_im z hz)
        refine ContinuousOn.congr ?_ heq
        exact continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
          ((Complex.continuous_re.comp_continuousOn (hGc.mono (fun _ h => h.1)).neg).div
            (continuous_norm.comp_continuousOn (hGc.mono (fun _ h => h.1)).neg)
            fun z hz => norm_ne_zero_iff.2 (neg_ne_zero.2 (hGz_ne z hz))))
      have hh2_c : ContinuousOn (fun z => Flattening.halfArg e (-z)) S := by
        have heq : EqOn (fun z => Flattening.halfArg e (-z))
            (fun z => e.sign * Real.arccos ((-z).re / ‖-z‖)) S := fun z hz =>
          halfArg_eq_arccos (neg_ne_zero.2 hz.2.1) (by simpa using hz.2.2)
        refine ContinuousOn.congr ?_ heq
        exact continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
          ((Complex.continuous_re.comp_continuousOn continuousOn_id.neg).div
            (continuous_norm.comp_continuousOn continuousOn_id.neg)
            fun z hz => norm_ne_zero_iff.2 (neg_ne_zero.2 hz.2.1)))
      exact (hL_c.sub (hh1_c.sub hh2_c)).div_const fullTurn
    have hΦ_int : ∀ z ∈ S, ∃ k : ℤ, Φ z = (k : ℝ) := fun z hz => by
      have haL := (hPL.2 0 (Metric.mem_ball_self hr₀) z hz.1 hz.2.1.symm).1
      rw [hG0, sub_zero, sub_zero] at haL
      have ha1 := argOf_halfArg (neg_ne_zero.2 (hGz_ne z hz)) (by simpa using hGz_im z hz)
      have ha2 := argOf_halfArg (neg_ne_zero.2 hz.2.1) (by simpa using hz.2.2)
      have hadiv : ArgOf (Flattening.halfArg e (-G z) - Flattening.halfArg e (-z)) (G z / z) := by
        have hdiv : (-G z) / (-z) = G z / z := neg_div_neg_eq _ _
        rw [← hdiv]
        refine ⟨div_ne_zero ha1.1 ha2.1, ?_⟩
        rw [norm_div, Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
            div_mul_div_comm, ha1.2, ha2.2]
      have hcis_eq : cis (L_G 0 z - (Flattening.halfArg e (-G z) - Flattening.halfArg e (-z))) = 1 := by
        have hq : cis (L_G 0 z) = cis (Flattening.halfArg e (-G z) - Flattening.halfArg e (-z)) := by
          have hn : (‖G z / z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (div_ne_zero (hGz_ne z hz) hz.2.1)).ne'
          exact mul_left_cancel₀ hn (haL.2.symm.trans hadiv.2)
        simp only [cis, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hq, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (by simpa [cis] using hcis_eq)
      refine ⟨k, ?_⟩
      have hIm := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_mul, Complex.ofReal_ofNat] at hIm
      have hft : fullTurn ≠ 0 := by unfold fullTurn; positivity
      dsimp only [Φ]; rw [div_eq_iff hft]; unfold fullTurn; linarith
    have hbase_S : ((r₀ / 2 : ℝ) : ℂ) ∈ S := ⟨hbase_mem, hbase_ne, by simp⟩
    have hΦ_base : Φ ((r₀ / 2 : ℝ) : ℂ) = (K : ℝ) := by
      have hp := hG_pos (r₀ / 2) ⟨half_pos hr₀, by linarith⟩
      have h1 : Flattening.halfArg e (-G ((r₀ / 2 : ℝ) : ℂ)) = e.sign * Real.arccos (-1) := by
        rw [halfArg_eq_arccos (neg_ne_zero.2 (hGz_ne _ hbase_S)) (by simp [hp.2])]
        have hGe : -G ((r₀ / 2 : ℝ) : ℂ) = ((-(G ((r₀ / 2 : ℝ) : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hp.2])
        rw [hGe, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (neg_lt_zero.2 hp.1),
          neg_neg, neg_div_self hp.1.ne']
      have h2 : Flattening.halfArg e (-((r₀ / 2 : ℝ) : ℂ)) = e.sign * Real.arccos (-1) := by
        rw [halfArg_eq_arccos (neg_ne_zero.2 hbase_ne) (by simp)]
        have hxe : -((r₀ / 2 : ℝ) : ℂ) = ((-(r₀ / 2) : ℝ) : ℂ) := by push_cast; rfl
        rw [hxe, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (neg_lt_zero.2 (half_pos hr₀)), neg_neg, neg_div_self (half_pos hr₀).ne']
      have hft : fullTurn ≠ 0 := by unfold fullTurn; positivity
      dsimp only [Φ]; rw [h1, h2, sub_self, sub_zero, hK, mul_div_cancel_right₀ _ hft]
    -- Connected image of `Φ` inside discrete `ℤ` is a singleton `{K}`!
    have hconn_im : IsConnected (Φ '' S) := hS_conn.image Φ hΦ_cont
    intro z hz hzne hzim
    have hzS : z ∈ S := ⟨hz, hzne, hzim⟩
    have hΦz_eq : Φ z = (K : ℝ) := by
      by_contra hne
      obtain ⟨kz, hkz⟩ := hΦ_int z hzS
      have hne_int : kz ≠ K := fun h => hne (hkz.trans (congrArg Int.cast h))
      have hmid_not : ∀ m : ℤ, ((K : ℝ) + (1 / 2 : ℝ)) ≠ (m : ℝ) := fun m hm => by
        have h2 : (2 * K + 1 : ℤ) = 2 * m := by
          have : ((2 * K + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
          exact Int.cast_injective this
        omega
      rcases lt_or_gt_of_ne hne_int with hlt | hgt
      · have hlt_r : Φ z < (K : ℝ) - 1 / 2 := by
          rw [hkz]; have : (kz : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
          linarith
        have hgt_r : (K : ℝ) - 1 / 2 < Φ ((r₀ / 2 : ℝ) : ℂ) := by rw [hΦ_base]; linarith
        have hmem_mid : (K : ℝ) - 1 / 2 ∈ Φ '' S :=
          hconn_im.isPreconnected.intermediate_value ⟨z, hzS, rfl⟩ ⟨_, hbase_S, rfl⟩ ⟨hlt_r.le, hgt_r.le⟩
        obtain ⟨w, hwS, hwm⟩ := hmem_mid
        obtain ⟨km, hkm⟩ := hΦ_int w hwS
        have : (2 * K - 1 : ℤ) = 2 * km := by
          have : ((2 * K - 1 : ℤ) : ℝ) = ((2 * km : ℤ) : ℝ) := by push_cast; linarith
          exact Int.cast_injective this
        omega
      · have hgt_r : (K : ℝ) + 1 / 2 < Φ z := by
          rw [hkz]; have : (K : ℝ) + 1 ≤ (kz : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
          linarith
        have hlt_r : Φ ((r₀ / 2 : ℝ) : ℂ) < (K : ℝ) + 1 / 2 := by rw [hΦ_base]; linarith
        have hmem_mid : (K : ℝ) + 1 / 2 ∈ Φ '' S :=
          hconn_im.isPreconnected.intermediate_value ⟨_, hbase_S, rfl⟩ ⟨z, hzS, rfl⟩ ⟨hlt_r.le, hgt_r.le⟩
        obtain ⟨w, hwS, hwm⟩ := hmem_mid
        obtain ⟨km, hkm⟩ := hΦ_int w hwS
        exact hmid_not km (hwm.symm.trans hkm)
    have hft : fullTurn ≠ 0 := by unfold fullTurn; positivity
    dsimp only [Φ] at hΦz_eq
    have hmul := (div_eq_iff hft).1 hΦz_eq
    linarith
  refine ⟨K, fun x hx => ?_, hmain⟩
  have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have h1 := hmain .right (x : ℂ) hx_mem hx_ne (by simp)
  have hp := hG_pos x hx
  have ha1 : Flattening.halfArg .right (-G (x : ℂ)) = Real.arccos (-1) := by
    rw [halfArg_eq_arccos (neg_ne_zero.2 (by intro h; have := congrArg Complex.re h; simp at this; linarith)) (by simp [hp.2])]
    have hGe : -G (x : ℂ) = ((-(G (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hp.2])
    rw [hGe, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (neg_lt_zero.2 hp.1), neg_neg, neg_div_self hp.1.ne']; simp [Side.sign]
  have ha2 : Flattening.halfArg .right (-(x : ℂ)) = Real.arccos (-1) := by
    rw [halfArg_eq_arccos (neg_ne_zero.2 hx_ne) (by simp)]
    have hxe : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; rfl
    rw [hxe, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (neg_lt_zero.2 hx.1), neg_neg, neg_div_self hx.1.ne']; simp [Side.sign]
  rw [h1, ha1, ha2, sub_self, zero_add]

/-- **General uniqueness of `(e, d)` in `a.signed b k s t e d` at any `pairedAt` (no `firstAt` required!)**:
Works for arbitrary later contacts, including infinitely many accumulating horizontal contacts
(weak eventual closed side `0 ≤ height` and frequent strict side `0 < height`), by comparing
the two straight flattenings via `flattenings_same_side`, `pairLift_inv_comp`, and
`pairLift_halfArg_const`. -/
theorem signed_unique_at_pairedAt {a b : Passage} {k s t : ℝ} {e₁ e₂ : Side} {d₁ d₂ : ℝ}
    (hs₁ : a.signed b k s t e₁ d₁) (hs₂ : a.signed b k s t e₂ d₂) :
    e₁ = e₂ ∧ d₁ = d₂ := by
  obtain ⟨hpa, F₁, hF₁, hfrom₁, m₁, n₁, ⟨hbr₁_r, hbr₁_q⟩, hd₁⟩ := hs₁
  obtain ⟨_, F₂, hF₂, hfrom₂, m₂, n₂, ⟨hbr₂_r, hbr₂_q⟩, hd₂⟩ := hs₂
  obtain ⟨W, hW_nhds, hW_same⟩ := flattenings_same_side hpa.1 hF₁ hF₂
  obtain ⟨db, hdb, _, hcb, hib, _⟩ := hpa.2
  have hcb_at : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  -- Step 1: `e₁ = e₂` using `hfrom₁.1` (`∀ᶠ 0 ≤ F₁.height e₁`) and `hfrom₂.2` (`∃ᶠ 0 < F₂.height e₂`)!
  have he_eq : e₁ = e₂ := by
    by_contra hne
    have heopp : e₂ = e₁.opp := by cases e₁ <;> cases e₂ <;> simp_all [Side.opp]
    subst heopp
    obtain ⟨q, hq_pos, hq_le, hqW⟩ :=
      (hfrom₂.2.and_eventually (hfrom₁.1.and
        ((hcb_at.tendsto.mono_left nhdsWithin_le_nhds).eventually (hpa.2.2 ▸ hW_nhds)))).exists
    have hsm := hW_same _ hqW
    cases e₁ with
    | right =>
      simp only [Flattening.height, Side.opp, Side.sign, neg_neg, one_mul, neg_one_mul] at hq_pos hq_le
      linarith [hsm.1.2 hq_pos]
    | left =>
      simp only [Flattening.height, Side.opp, Side.sign, neg_neg, one_mul, neg_one_mul] at hq_pos hq_le
      linarith [hsm.2.2 (neg_pos.1 hq_pos)]
  subst he_eq
  refine ⟨rfl, ?_⟩
  -- Step 2: Apply `pairLift_inv_comp` + `pairLift_halfArg_const` to `G = F₂.F ∘ F₁.F.symm` near `0`!
  obtain ⟨ρ_w, hρ_w, hρ_w_sub⟩ := Metric.mem_nhds_iff.1
    (F₁.F.symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [F₁.F.symm_apply_eq.2 hF₁.2.1.symm]; exact hW_nhds))
  obtain ⟨N₁, hN₁, hm₁, him₁⟩ := hF₁.2.2
  obtain ⟨N₂, hN₂, hm₂, him₂⟩ := hF₂.2.2
  obtain ⟨da, hda, _, hca, _, _⟩ := hpa.1
  obtain ⟨ρ_a, hρ_a, hρ_a_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hN₁ (Filter.inter_mem hN₂ (Icc_mem_nhds (by linarith : s - da < s) (by linarith : s < s + da))))
  let δ_a := ρ_a / 2
  have hδ_a : 0 < δ_a := half_pos hρ_a
  have hIcc_δa : Icc s (s + δ_a) ⊆ N₁ ∩ (N₂ ∩ Icc (s - da) (s + da)) := fun r hr =>
    hρ_a_sub (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hre_hi : 0 < (F₁.F (a.pos (s + δ_a))).re := by
    have hlt := hm₁ (mem_of_mem_nhds hN₁) (hIcc_δa ⟨by linarith, le_rfl⟩).1 (by linarith)
    rwa [hF₁.2.1, Complex.zero_re] at hlt
  let r₀ : ℝ := min ρ_w (F₁.F (a.pos (s + δ_a))).re
  have hr₀ : 0 < r₀ := lt_min hρ_w hre_hi
  let G : ℂ → ℂ := fun z => F₂.F (F₁.F.symm z)
  let L_G : ℂ → ℂ → ℝ := fun z w => F₂.L (F₁.F.symm z) (F₁.F.symm w) - F₁.L (F₁.F.symm z) (F₁.F.symm w)
  have hG0 : G 0 = 0 := by
    change F₂.F (F₁.F.symm 0) = 0
    rw [F₁.F.symm_apply_eq.2 hF₁.2.1.symm, hF₂.2.1]
  have hGc : ContinuousOn G (Metric.ball 0 r₀) :=
    (F₂.F.continuous.comp F₁.F.symm.continuous).continuousOn
  have hGi : InjOn G (Metric.ball 0 r₀) :=
    (F₂.F.injective.comp F₁.F.symm.injective).injOn
  have hGPL : PairLift (Metric.ball 0 r₀) G L_G := by
    have h := pairLift_inv_comp (K := Metric.ball 0 r₀) hF₁.1 hF₂.1
    exact h
  have hG_pos : ∀ x ∈ Ioo (0 : ℝ) r₀, 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0 := fun x hx => by
    have hre_c : ContinuousOn (fun r => (F₁.F (a.pos r)).re) (Icc s (s + δ_a)) :=
      Complex.continuous_re.comp_continuousOn (F₁.F.continuous.comp_continuousOn
        (hca.mono fun r hr => (hIcc_δa hr).2.2))
    obtain ⟨r, hr, hreq⟩ := intermediate_value_Ioo (by linarith : s ≤ s + δ_a) hre_c
      ⟨by rw [hF₁.2.1, Complex.zero_re]; exact hx.1, hx.2.trans_le (min_le_right _ _)⟩
    have hr_mem := hIcc_δa ⟨hr.1.le, hr.2.le⟩
    have hF1_eq : F₁.F (a.pos r) = (x : ℂ) := Complex.ext hreq (him₁ r hr_mem.1)
    have hG_eq : G (x : ℂ) = F₂.F (a.pos r) := by
      change F₂.F (F₁.F.symm (x : ℂ)) = F₂.F (a.pos r)
      rw [← hF1_eq, F₁.F.symm_apply_apply]
    rw [hG_eq]
    exact ⟨by have := hm₂ (mem_of_mem_nhds hN₂) hr_mem.2.1 hr.1; rwa [hF₂.2.1, Complex.zero_re] at this,
      him₂ r hr_mem.2.1⟩
  have hG_side : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      (0 < z.im ↔ 0 < (G z).im) ∧ (z.im < 0 ↔ (G z).im < 0) := fun z hz => by
    have hsm := hW_same (F₁.F.symm z) (hρ_w_sub (Metric.ball_subset_ball (min_le_left _ _) hz))
    simpa [G] using hsm
  obtain ⟨K, hK_pos, hK_half⟩ := pairLift_halfArg_const hr₀ hG0 hGc hGi hGPL hG_pos hG_side
  have hft : fullTurn ≠ 0 := by unfold fullTurn; positivity
  -- Compare `m₂ - m₁ = K` on `𝓝[>] s`!
  have hm_diff : (m₂ : ℝ) - (m₁ : ℝ) = (K : ℝ) := by
    have hca_a : ContinuousAt (fun r => F₁.F (a.pos r)) s :=
      F₁.F.continuous.continuousAt.comp (hca.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
    have h0 : F₁.F (a.pos s) = 0 := hF₁.2.1
    obtain ⟨r, h1, h2, hrb, hrN, hsr⟩ :=
      (hbr₁_r.and (hbr₂_r.and (((hca_a.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (h0 ▸ Metric.ball_mem_nhds 0 hr₀)).and ((mem_nhdsWithin_of_mem_nhds hN₁).and self_mem_nhdsWithin)))).exists
    have hr_re : 0 < (F₁.F (a.pos r)).re := by
      have := hm₁ (mem_of_mem_nhds hN₁) hrN hsr; rwa [hF₁.2.1, Complex.zero_re] at this
    have hr_im : (F₁.F (a.pos r)).im = 0 := him₁ r hrN
    have hxe : F₁.F (a.pos r) = ((F₁.F (a.pos r)).re : ℂ) := Complex.ext rfl hr_im
    have hre_lt : (F₁.F (a.pos r)).re < r₀ := by
      rw [Metric.mem_ball, dist_zero_right, hxe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_re] at hrb
      exact hrb
    have hLG := hK_pos (F₁.F (a.pos r)).re ⟨hr_re, hre_lt⟩
    rw [← hxe] at hLG
    have h0v : F₁.F.symm 0 = a.pos s := F₁.F.symm_apply_eq.2 hF₁.2.1.symm
    dsimp only [L_G] at hLG
    rw [h0v, F₁.F.symm_apply_apply] at hLG
    unfold Flattening.angle at h1 h2
    have hmul : fullTurn * ((m₂ : ℝ) - (m₁ : ℝ)) = fullTurn * (K : ℝ) := by linarith
    exact mul_left_cancel₀ hft hmul
  -- Compare `n₂ - n₁ = K` on `𝓝[<] t` (ONLY weak closed side `0 ≤ height` and injectivity near `t`, NO `firstAt`!)
  have hn_diff : (n₂ : ℝ) - (n₁ : ℝ) = (K : ℝ) := by
    have hcb_F : ContinuousAt (fun q => F₁.F (b.pos q)) t :=
      F₁.F.continuous.continuousAt.comp hcb_at
    have h0 : F₁.F (b.pos t) = 0 := hpa.2.2 ▸ hF₁.2.1
    obtain ⟨q, h1, h2, hqb, hqle, hqdb, hqt⟩ :=
      (hbr₁_q.and (hbr₂_q.and (((hcb_F.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (h0 ▸ Metric.ball_mem_nhds 0 hr₀)).and (hfrom₁.1.and
          ((mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith : t - db < t) (by linarith : t < t + db))).and
            self_mem_nhdsWithin))))).exists
    have hne_pos : b.pos q ≠ b.pos t := hib.ne hqdb ⟨by linarith, by linarith⟩ hqt.ne
    have hqne : F₁.F (b.pos q) ≠ 0 := fun hz => hne_pos (F₁.F.injective (hz.trans h0.symm))
    have hLG := hK_half e₁ (F₁.F (b.pos q)) hqb hqne hqle
    have h0v : F₁.F.symm 0 = b.pos t := F₁.F.symm_apply_eq.2 h0.symm
    dsimp only [G, L_G] at hLG
    rw [h0v, F₁.F.symm_apply_apply] at hLG
    have hsym₁ : F₁.L (b.pos t) (b.pos q) = F₁.L (b.pos q) (b.pos t) :=
      (hF₁.1.2 (b.pos t) (mem_univ _) (b.pos q) (mem_univ _) hne_pos.symm).2
    have hsym₂ : F₂.L (b.pos t) (b.pos q) = F₂.L (b.pos q) (b.pos t) :=
      (hF₂.1.2 (b.pos t) (mem_univ _) (b.pos q) (mem_univ _) hne_pos.symm).2
    rw [hsym₁, hsym₂] at hLG
    unfold Flattening.angle at h1 h2
    have hmul : fullTurn * ((n₂ : ℝ) - (n₁ : ℝ)) = fullTurn * (K : ℝ) := by linarith
    exact mul_left_cancel₀ hft hmul
  rw [hd₁, hd₂]
  have hsub : ((n₁ - m₁ : ℤ) : ℝ) = ((n₂ - m₂ : ℤ) : ℝ) := by push_cast; linarith
  rw [hsub]

/-- **Core conformal local chart transport without `points C.cap ⊆ H` or `v.gateArc u`**
(Lead 27.5 / Q016 interior-disk local mark transport):
Works on ANY open domain `C.cap` anywhere in `ℂ` (including `C.map = id`, `C.arg = C.turn = 0`
on a small physical disk inside `O`) and ANY local clock reparametrization (`LocalChartCarries`),
bi-directionally transporting `onSide`, `crossesAt`, `noCommonNear`, `matchedOut`, arbitrary
`signed`, and `rule` at any `a.pairedAt b s t` and `v₁.pairedAt v₂ u₁ u₂`. -/
theorem gateChart_carries_local_iff_core {O : Window} {C : GateChart} {k : ℝ}
    {a b v₁ v₂ : Passage} {s t u₁ u₂ : ℝ}
    (hk : flowing k) (hC : LocalChartGood C O)
    (h1 : LocalChartCarries C k a s v₁ u₁) (h2 : LocalChartCarries C k b t v₂ u₂)
    (hpa : a.pairedAt b s t) (hpv : v₁.pairedAt v₂ u₁ u₂)
    (ha_Icc : ∀ x ∈ a.I, ∀ y ∈ a.I, Icc x y ⊆ a.I) (ha_cont : ContinuousOn a.pos a.I)
    (hb_Icc : ∀ x ∈ b.I, ∀ y ∈ b.I, Icc x y ⊆ b.I) (hb_cont : ContinuousOn b.pos b.I)
    (hv₁_Icc : ∀ x ∈ v₁.I, ∀ y ∈ v₁.I, Icc x y ⊆ v₁.I) (hv₁_cont : ContinuousOn v₁.pos v₁.I)
    (hv₂_Icc : ∀ x ∈ v₂.I, ∀ y ∈ v₂.I, Icc x y ⊆ v₂.I) (hv₂_cont : ContinuousOn v₂.pos v₂.I) :
    (∀ e, a.onSide b s t e ↔ v₁.onSide v₂ u₁ u₂ e) ∧
    (∀ e, a.crossesAt b s t e ↔ v₁.crossesAt v₂ u₁ u₂ e) ∧
    (a.noCommonNear b s t ↔ v₁.noCommonNear v₂ u₁ u₂) ∧
    (a.matchedOut b k s t ↔ v₁.matchedOut v₂ k u₁ u₂) ∧
    (∀ e d, a.signed b k s t e d ↔ v₁.signed v₂ k u₁ u₂ e d) ∧
    (a.rule b k s t ↔ v₁.rule v₂ k u₁ u₂) := by
  obtain ⟨Ia, hIa_nhds, hIa_sub, t₁, ht₁_s, ht₁_map, ht₁_mono, ht₁_cont, ht₁_pos, ht₁_arg⟩ := h1
  obtain ⟨Ib, hIb_nhds, hIb_sub, t₂, ht₂_t, ht₂_map, ht₂_mono, ht₂_cont, ht₂_pos, ht₂_arg⟩ := h2
  have ht₁_nhds_map : Tendsto t₁ (𝓝 s) (𝓝 u₁) := ht₁_s ▸ (ht₁_cont.continuousAt hIa_nhds).tendsto
  have ht₂_nhds_map : Tendsto t₂ (𝓝 t) (𝓝 u₂) := ht₂_t ▸ (ht₂_cont.continuousAt hIb_nhds).tendsto
  have ht₁_gt : Tendsto t₁ (𝓝[>] s) (𝓝[>] u₁) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨ht₁_nhds_map.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hIa_nhds] with r hr hrI
    rw [← ht₁_s]; exact ht₁_mono (mem_of_mem_nhds hIa_nhds) hrI hr
  have ht₂_lt : Tendsto t₂ (𝓝[<] t) (𝓝[<] u₂) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨ht₂_nhds_map.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hIb_nhds] with r hr hrI
    rw [← ht₂_t]; exact ht₂_mono hrI (mem_of_mem_nhds hIb_nhds) hr
  have ht₂_gt : Tendsto t₂ (𝓝[>] t) (𝓝[>] u₂) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨ht₂_nhds_map.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hIb_nhds] with r hr hrI
    rw [← ht₂_t]; exact ht₂_mono (mem_of_mem_nhds hIb_nhds) hrI hr
  obtain ⟨δb, hδb, hδb_Ib⟩ := Metric.mem_nhds_iff.1 hIb_nhds
  have hIcc_Ib : Icc (t - δb / 2) (t + δb / 2) ⊆ Ib := fun q hq =>
    hδb_Ib (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
  obtain ⟨δa, hδa, hδa_Ia⟩ := Metric.mem_nhds_iff.1 hIa_nhds
  have hIcc_Ia : Icc (s - δa / 2) (s + δa / 2) ⊆ Ia := fun q hq =>
    hδa_Ia (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
  obtain ⟨Fa, hFa⟩ := exists_flattening_of_localArc hpa.1
  obtain ⟨Fv, hFv⟩ := exists_flattening_of_localArc hpv.1
  obtain ⟨W, hW_nhds, _, hW_same⟩ :=
    gateChart_same_side_local hC ⟨Ia, hIa_nhds, hIa_sub, t₁, ht₁_s, ht₁_map, ht₁_mono, ht₁_cont, ht₁_pos, ht₁_arg⟩
      hpa.1 hpv.1 hFa hFv
  have hW_ev_b : ∀ᶠ q in 𝓝 t, v₂.pos (t₂ q) ∈ W ∧ C.map (v₂.pos (t₂ q)) = b.pos q := by
    have h1' : ∀ᶠ q in 𝓝 t, v₂.pos (t₂ q) ∈ W := by
      obtain ⟨dv₂, hdv₂, _, hcv₂, _, _⟩ := hpv.2
      have hca : ContinuousAt v₂.pos u₂ := hcv₂.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      exact (hca.tendsto.comp ht₂_nhds_map).eventually (hpv.2.2 ▸ hW_nhds)
    exact h1'.and (hIb_nhds.mono fun q hq => (ht₂_pos q hq).2)
  have hht_iff : ∀ e : Side, ∀ᶠ q in 𝓝 t,
      (0 < Fv.height e v₂ (t₂ q) ↔ 0 < Fa.height e b q) ∧
      (0 ≤ Fv.height e v₂ (t₂ q) ↔ 0 ≤ Fa.height e b q) := fun e => by
    filter_upwards [hW_ev_b] with q ⟨hqW, hqeq⟩
    have hsm := hW_same _ hqW
    rw [hqeq] at hsm
    cases e <;> simp only [Flattening.height, Side.sign, neg_neg, one_mul, neg_one_mul]
    · exact ⟨hsm.1, by constructor <;> intro h <;> by_contra hlt <;> push_neg at hlt
        · exact not_lt.2 h (hsm.2.2 hlt)
        · exact not_lt.2 h (hsm.2.1 hlt)⟩
    · constructor
      · exact ⟨fun h => neg_pos.2 (hsm.2.1 (neg_pos.1 h)), fun h => neg_pos.2 (hsm.2.2 (neg_pos.1 h))⟩
      · constructor <;> intro h <;> by_contra hlt <;> push_neg at hlt
        · exact not_lt.2 h (neg_neg_of_pos (hsm.1.2 (neg_lt_zero.1 hlt)))
        · exact not_lt.2 h (neg_neg_of_pos (hsm.1.1 (neg_lt_zero.1 hlt)))
  -- Transport `onSide`
  have honSide_iff : ∀ e : Side, a.onSide b s t e ↔ v₁.onSide v₂ u₁ u₂ e := fun e => by
    constructor
    · rintro ⟨_, F, hF, hev⟩
      obtain ⟨WF, hWF, hsmF⟩ := flattenings_same_side hpa.1 hF hFa
      obtain ⟨db, hdb, _, hcb, _, _⟩ := hpa.2
      have hcb_at : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hev_a : ∀ᶠ q in 𝓝 t, 0 ≤ Fa.height e b q := by
        filter_upwards [hev, hcb_at.tendsto.eventually (hpa.2.2 ▸ hWF)] with q hq hqW
        have hsm := hsmF _ hqW
        cases e <;> simp only [Flattening.height, Side.sign, neg_neg, one_mul, neg_one_mul] at hq ⊢
        · by_contra hlt; push_neg at hlt; linarith [hsm.2.2 hlt]
        · by_contra hlt; push_neg at hlt; linarith [hsm.1.2 (by linarith)]
      have hev_v_q : ∀ᶠ q in 𝓝 t, 0 ≤ Fv.height e v₂ (t₂ q) := by
        filter_upwards [hev_a, hht_iff e] with q hq hiff; exact hiff.2.2 hq
      obtain ⟨ρ, hρ, hρq⟩ := Metric.eventually_nhds_iff.1 hev_v_q
      let δ' := min (δb / 2) (ρ / 2)
      have hδ' : 0 < δ' := lt_min (half_pos hδb) (half_pos hρ)
      have hlo : t₂ (t - δ') < u₂ := ht₂_t ▸ ht₂_mono (hIcc_Ib ⟨by linarith [min_le_left (δb / 2) (ρ / 2)], by linarith⟩) (mem_of_mem_nhds hIb_nhds) (by linarith)
      have hhi : u₂ < t₂ (t + δ') := ht₂_t ▸ ht₂_mono (mem_of_mem_nhds hIb_nhds) (hIcc_Ib ⟨by linarith, by linarith [min_le_left (δb / 2) (ρ / 2)]⟩) (by linarith)
      refine ⟨hpv, Fv, hFv, Filter.mem_of_superset (Ioo_mem_nhds hlo hhi) fun r hr => ?_⟩
      obtain ⟨q, hq, rfl⟩ := intermediate_value_Ioo (by linarith : t - δ' ≤ t + δ')
        (ht₂_cont.mono fun q hq => hIcc_Ib ⟨by linarith [hq.1, min_le_left (δb / 2) (ρ / 2)], by linarith [hq.2, min_le_left (δb / 2) (ρ / 2)]⟩) hr
      exact hρq (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right (δb / 2) (ρ / 2)])
    · rintro ⟨_, F, hF, hev⟩
      obtain ⟨WF, hWF, hsmF⟩ := flattenings_same_side hpv.1 hF hFv
      obtain ⟨dv₂, hdv₂, _, hcv₂, _, _⟩ := hpv.2
      have hcv₂_at : ContinuousAt v₂.pos u₂ := hcv₂.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hev_v : ∀ᶠ r in 𝓝 u₂, 0 ≤ Fv.height e v₂ r := by
        filter_upwards [hev, hcv₂_at.tendsto.eventually (hpv.2.2 ▸ hWF)] with r hr hrW
        have hsm := hsmF _ hrW
        cases e <;> simp only [Flattening.height, Side.sign, neg_neg, one_mul, neg_one_mul] at hr ⊢
        · by_contra hlt; push_neg at hlt; linarith [hsm.2.2 hlt]
        · by_contra hlt; push_neg at hlt; linarith [hsm.1.2 (by linarith)]
      refine ⟨hpa, Fa, hFa, ?_⟩
      filter_upwards [ht₂_nhds_map.eventually hev_v, hht_iff e] with q hq hiff
      exact hiff.2.1 hq
  -- Transport `crossesAt`
  have hcrosses_iff : ∀ e : Side, a.crossesAt b s t e ↔ v₁.crossesAt v₂ u₁ u₂ e := fun e => by
    have hfreq_pull : ∀ (e' : Side), (∃ᶠ q in 𝓝[<] t, 0 < Fa.height e' b q) ↔ (∃ᶠ r in 𝓝[<] u₂, 0 < Fv.height e' v₂ r) := fun e' => by
      constructor
      · intro hf; rw [Filter.frequently_iff] at hf ⊢
        intro U hU
        obtain ⟨q, hqU, hqpos, hqiff⟩ :=
          (hf.and_eventually ((ht₂_lt.eventually hU).and (nhdsWithin_le_nhds (hht_iff e')))).exists
        exact ⟨t₂ q, hqU, hqiff.1.2 hqpos⟩
      · intro hf; rw [Filter.frequently_iff] at hf ⊢
        intro U hU
        obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhdsWithin_iff.1 hU
        obtain ⟨ρ₂, hρ₂, hρ₂_iff⟩ := Metric.eventually_nhds_iff.1 (hht_iff e')
        let δ'' := min (min (δb / 2) (ρ / 2)) (ρ₂ / 2)
        have hδ'' : 0 < δ'' := lt_min (lt_min (half_pos hδb) (half_pos hρ)) (half_pos hρ₂)
        have hlo'' : t₂ (t - δ'') < u₂ := ht₂_t ▸ ht₂_mono
          (hIcc_Ib ⟨by linarith [(min_le_left _ _).trans (min_le_left _ _)], by linarith⟩) (mem_of_mem_nhds hIb_nhds) (by linarith)
        obtain ⟨r, hr_in, hr_pos⟩ := hf (Ioo_mem_nhdsLT hlo'')
        obtain ⟨q, hq, rfl⟩ := intermediate_value_Ioo (by linarith : t - δ'' ≤ t)
          (ht₂_cont.mono fun q hq => hIcc_Ib ⟨by linarith [hq.1, (min_le_left _ _).trans (min_le_left _ _)], by linarith [hq.2]⟩)
          ⟨hr_in.1, ht₂_t.symm ▸ hr_in.2⟩
        have hqU : q ∈ U := hρU ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, (min_le_left _ _).trans (min_le_right _ _)], hq.2⟩
        have hqiff := hρ₂_iff (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right _ _])
        exact ⟨q, hqU, hqiff.1.1 hr_pos⟩
    have hfreq_pull_gt : ∀ (e' : Side), (∃ᶠ q in 𝓝[>] t, 0 < Fa.height e' b q) ↔ (∃ᶠ r in 𝓝[>] u₂, 0 < Fv.height e' v₂ r) := fun e' => by
      constructor
      · intro hf; rw [Filter.frequently_iff] at hf ⊢
        intro U hU
        obtain ⟨q, hqU, hqpos, hqiff⟩ :=
          (hf.and_eventually ((ht₂_gt.eventually hU).and (nhdsWithin_le_nhds (hht_iff e')))).exists
        exact ⟨t₂ q, hqU, hqiff.1.2 hqpos⟩
      · intro hf; rw [Filter.frequently_iff] at hf ⊢
        intro U hU
        obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhdsWithin_iff.1 hU
        obtain ⟨ρ₂, hρ₂, hρ₂_iff⟩ := Metric.eventually_nhds_iff.1 (hht_iff e')
        let δ'' := min (min (δb / 2) (ρ / 2)) (ρ₂ / 2)
        have hδ'' : 0 < δ'' := lt_min (lt_min (half_pos hδb) (half_pos hρ)) (half_pos hρ₂)
        have hhi'' : u₂ < t₂ (t + δ'') := ht₂_t ▸ ht₂_mono (mem_of_mem_nhds hIb_nhds)
          (hIcc_Ib ⟨by linarith, by linarith [(min_le_left _ _).trans (min_le_left _ _)]⟩) (by linarith)
        obtain ⟨r, hr_in, hr_pos⟩ := hf (Ioo_mem_nhdsGT hhi'')
        obtain ⟨q, hq, rfl⟩ := intermediate_value_Ioo (by linarith : t ≤ t + δ'')
          (ht₂_cont.mono fun q hq => hIcc_Ib ⟨by linarith [hq.1], by linarith [hq.2, (min_le_left _ _).trans (min_le_left _ _)]⟩)
          ⟨ht₂_t.symm ▸ hr_in.1, hr_in.2⟩
        have hqU : q ∈ U := hρU ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, (min_le_left _ _).trans (min_le_right _ _)], hq.1⟩
        have hqiff := hρ₂_iff (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right _ _])
        exact ⟨q, hqU, hqiff.1.1 hr_pos⟩
    constructor
    · rintro ⟨_, F, hF, hsw1, hsw2⟩
      obtain ⟨WF, hWF, hsmF⟩ := flattenings_same_side hpa.1 hF hFa
      obtain ⟨db, hdb, _, hcb, _, _⟩ := hpa.2
      have hcb_at : ContinuousAt b.pos t := hcb.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hW_t : ∀ᶠ q in 𝓝 t, b.pos q ∈ WF := hcb_at.tendsto.eventually (hpa.2.2 ▸ hWF)
      have hf1 : ∃ᶠ q in 𝓝[<] t, 0 < Fa.height e b q :=
        (hsw1.and_eventually (nhdsWithin_le_nhds hW_t)).mono fun q ⟨hq1, hqW⟩ => by
          cases e <;> simp only [Flattening.height, Side.sign, neg_neg, one_mul, neg_one_mul] at hq1 ⊢
          · exact (hsmF _ hqW).1.1 hq1
          · exact neg_pos.2 ((hsmF _ hqW).2.1 (neg_pos.1 hq1))
      have hf2 : ∃ᶠ q in 𝓝[>] t, 0 < Fa.height e.opp b q :=
        (hsw2.and_eventually (nhdsWithin_le_nhds hW_t)).mono fun q ⟨hq2, hqW⟩ => by
          cases e <;> simp only [Flattening.height, Side.opp, Side.sign, neg_neg, one_mul, neg_one_mul] at hq2 ⊢
          · exact neg_pos.2 ((hsmF _ hqW).2.1 (neg_pos.1 hq2))
          · exact (hsmF _ hqW).1.1 hq2
      exact ⟨hpv, Fv, hFv, (hfreq_pull e).1 hf1, (hfreq_pull_gt e.opp).1 hf2⟩
    · rintro ⟨_, F, hF, hsw1, hsw2⟩
      obtain ⟨WF, hWF, hsmF⟩ := flattenings_same_side hpv.1 hF hFv
      obtain ⟨dv₂, hdv₂, _, hcv₂, _, _⟩ := hpv.2
      have hcv₂_at : ContinuousAt v₂.pos u₂ := hcv₂.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hW_u₂ : ∀ᶠ r in 𝓝 u₂, v₂.pos r ∈ WF := hcv₂_at.tendsto.eventually (hpv.2.2 ▸ hWF)
      have hf1 : ∃ᶠ r in 𝓝[<] u₂, 0 < Fv.height e v₂ r :=
        (hsw1.and_eventually (nhdsWithin_le_nhds hW_u₂)).mono fun r ⟨hr1, hrW⟩ => by
          cases e <;> simp only [Flattening.height, Side.sign, neg_neg, one_mul, neg_one_mul] at hr1 ⊢
          · exact (hsmF _ hrW).1.1 hr1
          · exact neg_pos.2 ((hsmF _ hrW).2.1 (neg_pos.1 hr1))
      have hf2 : ∃ᶠ r in 𝓝[>] u₂, 0 < Fv.height e.opp v₂ r :=
        (hsw2.and_eventually (nhdsWithin_le_nhds hW_u₂)).mono fun r ⟨hr2, hrW⟩ => by
          cases e <;> simp only [Flattening.height, Side.opp, Side.sign, neg_neg, one_mul, neg_one_mul] at hr2 ⊢
          · exact neg_pos.2 ((hsmF _ hrW).2.1 (neg_pos.1 hr2))
          · exact (hsmF _ hrW).1.1 hr2
      exact ⟨hpa, Fa, hFa, (hfreq_pull e).2 hf1, (hfreq_pull_gt e.opp).2 hf2⟩
  -- Local piece shrinkage helper: any `p₁.piece x x₂ = p₂.piece y y₂` on continuous passages
  -- with local injectivity near `(x, y)` shrinks into any target upper bounds `(x_max, y_max)`!
  have hpiece_shrink : ∀ {p₁ p₂ : Passage} {x x₂ y y₂ x_max y_max : ℝ},
      x < x₂ → y < y₂ → x < x_max → y < y_max →
      ContinuousOn p₁.pos (Icc x x₂) → ContinuousOn p₂.pos (Icc y y₂) →
      InjOn p₁.pos (Icc x x_max) → InjOn p₂.pos (Icc y y_max) →
      p₁.piece x x₂ = p₂.piece y y₂ →
      ∃ x' ∈ Ioc x (min x₂ x_max), ∃ y' ∈ Ioc y (min y₂ y_max),
        ∃ φ : ℝ → ℝ, φ x = y ∧ φ x' = y' ∧ MapsTo φ (Icc x x') (Icc y y') ∧
          StrictMonoOn φ (Icc x x') ∧ ContinuousOn φ (Icc x x') ∧
          SurjOn φ (Icc x x') (Icc y y') ∧ ∀ r ∈ Icc x x', p₂.pos (φ r) = p₁.pos r := by
    intro p₁ p₂ x x₂ y y₂ x_max y_max hx hy hxm hym hc1 hc2 hi1 hi2 heq
    let A : RawCurve := ⟨fun r : unitInterval => pt (p₁.pos (x + (x₂ - x) * (r : ℝ))),
      OnePoint.continuous_coe.comp (hc1.comp_continuous (by fun_prop) fun r =>
        ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩)⟩
    let B : RawCurve := ⟨fun r : unitInterval => pt (p₂.pos (y + (y₂ - y) * (r : ℝ))),
      OnePoint.continuous_coe.comp (hc2.comp_continuous (by fun_prop) fun r =>
        ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩)⟩
    have hm : CurveBorel.matchCost A B = 0 :=
      CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
        ((N17_2Chart.ofFun_eq fun _ => rfl).symm.trans (heq.trans (N17_2Chart.ofFun_eq fun _ => rfl))))
    -- Pick a tiny `ε_y > 0` so `y + (y₂ - y) * ε_y ≤ min y₂ y_max`, and find `x' > x` close enough
    -- that `p₁.pos '' Icc x x'` avoids `p₂.pos (y + (y₂ - y) * ε_y)`!
    let r_y : ℝ := min 1 ((min y₂ y_max - y) / (y₂ - y))
    have hr_y_pos : 0 < r_y := lt_min one_pos (div_pos (sub_pos.2 (lt_min hy hym)) (sub_pos.2 hy))
    have hr_y_le1 : r_y ≤ 1 := min_le_left _ _
    let w_stop : unitInterval := ⟨r_y, ⟨hr_y_pos.le, hr_y_le1⟩⟩
    let y_stop : ℝ := y + (y₂ - y) * r_y
    have hy_stop_gt : y < y_stop := by dsimp only [y_stop]; nlinarith [sub_pos.2 hy]
    have hy_stop_le : y_stop ≤ min y₂ y_max := by
      dsimp only [y_stop]
      have h1 : (y₂ - y) * r_y ≤ min y₂ y_max - y := by
        calc (y₂ - y) * r_y ≤ (y₂ - y) * ((min y₂ y_max - y) / (y₂ - y)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.2 hy.le)
          _ = min y₂ y_max - y := mul_div_cancel₀ _ (sub_ne_zero.2 hy.ne')
      linarith
    have hpos0 : p₁.pos x = p₂.pos y := by
      letI : MetricSpace Sph := CurveBorel.sphMetric
      have h0 : A 0 = B 0 := by
        by_contra hne
        obtain ⟨e, he⟩ := N1_2.exists_match hm (dist_pos.2 hne)
        have hlt := he 0; rw [OrderIso.map_bot e] at hlt; exact lt_irrefl _ hlt
      exact OnePoint.coe_injective (by simpa [A, B] using h0)
    have hne_stop : p₁.pos x ≠ p₂.pos y_stop := fun he =>
      hy_stop_gt.ne (hi2 ⟨le_rfl, hym.le⟩ ⟨hy_stop_gt.le, hy_stop_le.trans (min_le_right _ _)⟩ (hpos0.symm.trans he))
    -- By continuity of `p₁.pos` on `Icc x x₂`, pick `x' ∈ Ioc x (min x₂ x_max)` with `p₂.pos y_stop ∉ p₁.pos '' Icc x x'`!
    have hca_x : ContinuousWithinAt p₁.pos (Icc x x₂) x := hc1 x ⟨le_rfl, hx.le⟩
    obtain ⟨δx, hδx, hδx_ne⟩ := Metric.eventually_nhdsWithin_iff.1
      (hca_x.eventually (isOpen_compl_singleton.mem_nhds hne_stop))
    let x' := min (min x₂ x_max) (x + δx / 2)
    have hx'_gt : x < x' := lt_min (lt_min hx hxm) (by linarith)
    have hx'_le : x' ≤ min x₂ x_max := min_le_left _ _
    let u' : unitInterval := ⟨(x' - x) / (x₂ - x), ⟨div_nonneg (sub_nonneg.2 hx'_gt.le) (sub_nonneg.2 hx.le),
      (div_le_one (sub_pos.2 hx)).2 (by linarith [hx'_le.trans (min_le_left _ _)])⟩⟩
    obtain ⟨v', hv'_eq, hv'_mono⟩ := N61_1.exists_mono_match hm u'
    have hv'_lt : (v' : ℝ) < r_y := by
      by_contra hge; push_neg at hge
      obtain ⟨u₀, hu₀_le, hu₀_eq⟩ := hv'_mono w_stop (Subtype.coe_le_coe.1 hge)
      have hx₀_mem : x + (x₂ - x) * (u₀ : ℝ) ∈ Icc x x' :=
        ⟨by nlinarith [u₀.2.1], by
          have h1 : (u₀ : ℝ) ≤ (x' - x) / (x₂ - x) := hu₀_le
          have h2 : (x₂ - x) * (u₀ : ℝ) ≤ x' - x := (le_div_iff₀' (sub_pos.2 hx)).1 h1
          linarith⟩
      have hx₀_ball : dist (x + (x₂ - x) * (u₀ : ℝ)) x < δx := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hx₀_mem.1])]
        linarith [hx₀_mem.2, min_le_right (min x₂ x_max) (x + δx / 2)]
      have hne := hδx_ne hx₀_ball ⟨hx₀_mem.1, hx₀_mem.2.trans (hx'_le.trans (min_le_left _ _))⟩
      exact hne (OnePoint.coe_injective (by simpa [A, B, w_stop, y_stop] using hu₀_eq.symm))
    let y' : ℝ := y + (y₂ - y) * (v' : ℝ)
    have hy'_le : y' ≤ min y₂ y_max :=
      (by dsimp only [y', y_stop]; nlinarith [sub_pos.2 hy] : y' ≤ y_stop).trans hy_stop_le
    have hx'_pos : p₁.pos x' = p₂.pos y' := by
      have h1 : x + (x₂ - x) * (u' : ℝ) = x' := by dsimp only [u']; field_simp [(sub_pos.2 hx).ne']; ring
      exact OnePoint.coe_injective (by simpa [A, B, h1, y'] using hv'_eq)
    have hy'_gt : y < y' := lt_of_le_of_ne (by dsimp only [y']; nlinarith [v'.2.1, sub_pos.2 hy]) fun h => by
      have : p₁.pos x' = p₁.pos x := hx'_pos.trans (h.symm ▸ hpos0.symm)
      exact hx'_gt.ne' (hi1 ⟨hx'_gt.le, hx'_le.trans (min_le_right _ _)⟩ ⟨le_rfl, hxm.le⟩ this)
    -- Cleanly handle `r = x'` separately before calling `exists_mono_match`!
    have hmatch_clean : ∀ r ∈ Icc x x', ∃ q ∈ Icc y y', p₂.pos q = p₁.pos r := fun r hr => by
      by_cases hrx' : r = x'
      · exact ⟨y', ⟨hy'_gt.le, le_rfl⟩, hrx' ▸ hx'_pos.symm⟩
      · have hr_lt : r < x' := lt_of_le_of_ne hr.2 hrx'
        let ur : unitInterval := ⟨(r - x) / (x₂ - x), ⟨div_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hx.le),
          (div_le_one (sub_pos.2 hx)).2 (by linarith [hr.2.trans (hx'_le.trans (min_le_left _ _))])⟩⟩
        obtain ⟨vr, hvr_eq, hvr_mono⟩ := N61_1.exists_mono_match hm ur
        have hvr_le : (vr : ℝ) ≤ (v' : ℝ) := by
          by_contra hgt; push_neg at hgt
          obtain ⟨u₁, hu₁_le, hu₁_eq⟩ := hvr_mono v' (Subtype.coe_le_coe.1 hgt.le)
          have h2 : (x₂ - x) * (u₁ : ℝ) ≤ r - x := (le_div_iff₀' (sub_pos.2 hx)).1 hu₁_le
          have hr_eq_x' : x + (x₂ - x) * (u₁ : ℝ) = x' := hi1
            ⟨by nlinarith [u₁.2.1], by linarith [hr.2.trans (hx'_le.trans (min_le_right _ _))]⟩
            ⟨hx'_gt.le, hx'_le.trans (min_le_right _ _)⟩
            (OnePoint.coe_injective (by simpa [A, B, y'] using hu₁_eq.symm) |>.trans hx'_pos.symm)
          linarith
        exact ⟨y + (y₂ - y) * (vr : ℝ), ⟨by nlinarith [vr.2.1], by dsimp only [y']; nlinarith [sub_pos.2 hy]⟩,
          OnePoint.coe_injective (by
            have hr1 : x + (x₂ - x) * (ur : ℝ) = r := by dsimp only [ur]; field_simp [(sub_pos.2 hx).ne']; ring
            simpa [A, B, hr1] using hvr_eq.symm)⟩
    have hsurj_clean : ∀ q ∈ Icc y y', ∃ r ∈ Icc x x', p₁.pos r = p₂.pos q := fun q hq => by
      let wq : unitInterval := ⟨(q - y) / (y₂ - y), ⟨div_nonneg (sub_nonneg.2 hq.1) (sub_nonneg.2 hy.le),
        (div_le_one (sub_pos.2 hy)).2 (by linarith [hq.2.trans (hy'_le.trans (min_le_left _ _))])⟩⟩
      have hwq_le : wq ≤ v' := by
        change (q - y) / (y₂ - y) ≤ (v' : ℝ)
        rw [div_le_iff₀ (sub_pos.2 hy)]
        have : q ≤ y' := hq.2; dsimp only [y'] at this; linarith
      obtain ⟨ur, hur_le, hur_eq⟩ := hv'_mono wq hwq_le
      have h2 : (x₂ - x) * (ur : ℝ) ≤ x' - x := (le_div_iff₀' (sub_pos.2 hx)).1 hur_le
      refine ⟨x + (x₂ - x) * (ur : ℝ), ⟨by nlinarith [ur.2.1], by linarith⟩, ?_⟩
      have hq1 : y + (y₂ - y) * (wq : ℝ) = q := by dsimp only [wq]; field_simp [(sub_pos.2 hy).ne']; ring
      exact OnePoint.coe_injective (by simpa [A, B, hq1] using hur_eq.symm)
    -- Now `p₁.pos '' Icc x x' = p₂.pos '' Icc y y'` and both are continuous injective, so `φ := p₂.pos⁻¹ ∘ p₁.pos`
    -- is a strictly increasing continuous bijection (since `φ x = y` and `φ x' = y'` and `φ` is injective+continuous)!
    let φ : ℝ → ℝ := fun r => if hr : r ∈ Icc x x' then Classical.choose (hmatch_clean r hr) else y
    have hφ_mem : ∀ r ∈ Icc x x', φ r ∈ Icc y y' := fun r hr => by
      simp only [φ, dif_pos hr]; exact (Classical.choose_spec (hmatch_clean r hr)).1
    have hφ_pos : ∀ r ∈ Icc x x', p₂.pos (φ r) = p₁.pos r := fun r hr => by
      simp only [φ, dif_pos hr]; exact (Classical.choose_spec (hmatch_clean r hr)).2
    have hi2' : InjOn p₂.pos (Icc y y') := hi2.mono (Icc_subset_Icc_right (hy'_le.trans (min_le_right _ _)))
    have hi1' : InjOn p₁.pos (Icc x x') := hi1.mono (Icc_subset_Icc_right (hx'_le.trans (min_le_right _ _)))
    have hφx : φ x = y := hi2' (hφ_mem x ⟨le_rfl, hx'_gt.le⟩) ⟨le_rfl, hy'_gt.le⟩ ((hφ_pos x ⟨le_rfl, hx'_gt.le⟩).trans hpos0)
    have hφx' : φ x' = y' := hi2' (hφ_mem x' ⟨hx'_gt.le, le_rfl⟩) ⟨hy'_gt.le, le_rfl⟩ ((hφ_pos x' ⟨hx'_gt.le, le_rfl⟩).trans hx'_pos)
    have hφ_inj : InjOn φ (Icc x x') := fun r₁ hr₁ r₂ hr₂ he =>
      hi1' hr₁ hr₂ ((hφ_pos r₁ hr₁).symm.trans ((congrArg p₂.pos he).trans (hφ_pos r₂ hr₂)))
    have hφ_surj : SurjOn φ (Icc x x') (Icc y y') := fun q hq => by
      obtain ⟨r, hr, hreq⟩ := hsurj_clean q hq
      exact ⟨r, hr, hi2' (hφ_mem r hr) hq ((hφ_pos r hr).trans hreq)⟩
    have hφ_cont : ContinuousOn φ (Icc x x') := by
      -- Homeomorphism from compact `Icc y y'` onto `p₂.pos '' Icc y y'`:
      have hc2' : ContinuousOn p₂.pos (Icc y y') := hc2.mono (Icc_subset_Icc_right (hy'_le.trans (min_le_left _ _)))
      have hc1' : ContinuousOn p₁.pos (Icc x x') := hc1.mono (Icc_subset_Icc_right (hx'_le.trans (min_le_left _ _)))
      let e : Icc y y' ≃ₜ p₂.pos '' Icc y y' :=
        Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (fun q : Icc y y' => ⟨p₂.pos q.1, ⟨q.1, q.2, rfl⟩⟩)
          ⟨fun q₁ q₂ he => Subtype.ext (hi2' q₁.2 q₂.2 (congrArg Subtype.val he)),
           fun ⟨_, q, hq, rfl⟩ => ⟨⟨q, hq⟩, rfl⟩⟩)
          ((continuousOn_iff_continuous_restrict.1 hc2').subtype_mk _)
      have hcomp_c : Continuous (fun r : Icc x x' => (e.symm ⟨p₁.pos r.1, ⟨φ r.1, hφ_mem r.1 r.2, hφ_pos r.1 r.2⟩⟩).1) :=
        continuous_subtype_val.comp (e.symm.continuous.comp ((continuousOn_iff_continuous_restrict.1 hc1').subtype_mk _))
      have heq_f : ∀ r : Icc x x', (e.symm ⟨p₁.pos r.1, ⟨φ r.1, hφ_mem r.1 r.2, hφ_pos r.1 r.2⟩⟩).1 = φ r.1 := fun r => by
        have h := congrArg Subtype.val (e.apply_symm_apply ⟨p₁.pos r.1, ⟨φ r.1, hφ_mem r.1 r.2, hφ_pos r.1 r.2⟩⟩)
        exact hi2' (e.symm _).2 (hφ_mem r.1 r.2) (h.trans (hφ_pos r.1 r.2).symm)
      rw [continuousOn_iff_continuous_restrict]
      exact hcomp_c.congr heq_f
    have hφ_mono : StrictMonoOn φ (Icc x x') := by
      rcases hφ_cont.strictMonoOn_of_injOn_Icc' hx'_gt.le hφ_inj with hm | ha
      · exact hm
      · exfalso; have := ha ⟨le_rfl, hx'_gt.le⟩ ⟨hx'_gt.le, le_rfl⟩ hx'_gt; rw [hφx, hφx'] at this; linarith
    exact ⟨x', ⟨hx'_gt, hx'_le⟩, y', ⟨hy'_gt, hy'_le⟩, φ, hφx, hφx', hφ_mem, hφ_mono, hφ_cont, hφ_surj, hφ_pos⟩
  -- Transport `noCommonNear`
  have hnoCommon_iff : a.noCommonNear b s t ↔ v₁.noCommonNear v₂ u₁ u₂ := by
    obtain ⟨da, hda, _, _, hia, _⟩ := hpa.1
    obtain ⟨db, hdb, _, _, hib, _⟩ := hpa.2
    obtain ⟨dv₁, hdv₁, _, _, hiv₁, _⟩ := hpv.1
    obtain ⟨dv₂, hdv₂, _, _, hiv₂, _⟩ := hpv.2
    let δ₁ := min (δa / 2) da
    let δ₂ := min (δb / 2) db
    have hδ₁ : 0 < δ₁ := lt_min (half_pos hδa) hda
    have hδ₂ : 0 < δ₂ := lt_min (half_pos hδb) hdb
    -- Shrink `δ₁, δ₂` further so `t₁ '' Icc (s - δ₁) (s + δ₁) ⊆ Icc (u₁ - dv₁) (u₁ + dv₁)` and `t₂ '' Icc (t - δ₂) (t + δ₂) ⊆ Icc (u₂ - dv₂) (u₂ + dv₂)`!
    obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.eventually_nhds_iff.1
      (ht₁_nhds_map.eventually (Icc_mem_nhds (by linarith : u₁ - dv₁ < u₁) (by linarith : u₁ < u₁ + dv₁)))
    obtain ⟨ρ₂, hρ₂, hρ₂_sub⟩ := Metric.eventually_nhds_iff.1
      (ht₂_nhds_map.eventually (Icc_mem_nhds (by linarith : u₂ - dv₂ < u₂) (by linarith : u₂ < u₂ + dv₂)))
    let e₁ := min δ₁ (ρ₁ / 2)
    let e₂ := min δ₂ (ρ₂ / 2)
    have he₁ : 0 < e₁ := lt_min hδ₁ (half_pos hρ₁)
    have he₂ : 0 < e₂ := lt_min hδ₂ (half_pos hρ₂)
    have he₁_Ia : Icc (s - e₁) (s + e₁) ⊆ Ia := fun r hr =>
      hIcc_Ia ⟨by linarith [hr.1, (min_le_left _ _).trans (min_le_left _ _)],
        by linarith [hr.2, (min_le_left _ _).trans (min_le_left _ _)]⟩
    have he₂_Ib : Icc (t - e₂) (t + e₂) ⊆ Ib := fun q hq =>
      hIcc_Ib ⟨by linarith [hq.1, (min_le_left _ _).trans (min_le_left _ _)],
        by linarith [hq.2, (min_le_left _ _).trans (min_le_left _ _)]⟩
    have hsameOut_iff : ∀ p ∈ Ioo (s - e₁) (s + e₁), ∀ q ∈ Ioo (t - e₂) (t + e₂),
        a.sameOut b p q ↔ v₁.sameOut v₂ (t₁ p) (t₂ q) := fun p hp q hq => by
      have hp_a : Icc p (s + e₁) ⊆ Icc (s - da) (s + da) := fun r hr =>
        ⟨by linarith [hp.1, hr.1, (min_le_left _ _).trans (min_le_right _ _)],
         by linarith [hr.2, (min_le_left _ _).trans (min_le_right _ _)]⟩
      have hq_b : Icc q (t + e₂) ⊆ Icc (t - db) (t + db) := fun r hr =>
        ⟨by linarith [hq.1, hr.1, (min_le_left _ _).trans (min_le_right _ _)],
         by linarith [hr.2, (min_le_left _ _).trans (min_le_right _ _)]⟩
      have hp_v₁ : Icc (t₁ p) (t₁ (s + e₁)) ⊆ Icc (u₁ - dv₁) (u₁ + dv₁) := fun r hr => by
        have hlo := hρ₁_sub (show dist p s < ρ₁ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hp.1, hp.2, min_le_right δ₁ (ρ₁ / 2)])
        have hhi := hρ₁_sub (show dist (s + e₁) s < ρ₁ by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he₁]; linarith [min_le_right δ₁ (ρ₁ / 2)])
        exact ⟨hlo.1.trans hr.1, hr.2.trans hhi.2⟩
      have hq_v₂ : Icc (t₂ q) (t₂ (t + e₂)) ⊆ Icc (u₂ - dv₂) (u₂ + dv₂) := fun r hr => by
        have hlo := hρ₂_sub (show dist q t < ρ₂ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right δ₂ (ρ₂ / 2)])
        have hhi := hρ₂_sub (show dist (t + e₂) t < ρ₂ by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he₂]; linarith [min_le_right δ₂ (ρ₂ / 2)])
        exact ⟨hlo.1.trans hr.1, hr.2.trans hhi.2⟩
      constructor
      · rintro ⟨u, huI, v, hvI, hpu, hqv, hpc⟩
        obtain ⟨u', hu', v', hv', φ, hφp, hφu', hφm, hφmono, hφc, hφs, hφpos⟩ :=
          hpiece_shrink hpu hqv hp.2 hq.2
            (ha_cont.mono (ha_Icc _ (hIa_sub (he₁_Ia (Ioo_subset_Icc_self hp))) _ huI))
            (hb_cont.mono (hb_Icc _ (hIb_sub (he₂_Ib (Ioo_subset_Icc_self hq))) _ hvI))
            (hia.mono hp_a) (hib.mono hq_b) hpc
        have hu'_Ia : Icc p u' ⊆ Ia := fun r hr => he₁_Ia ⟨by linarith [hp.1, hr.1], hr.2.trans (hu'.2.trans (min_le_right _ _))⟩
        have hv'_Ib : Icc q v' ⊆ Ib := fun r hr => he₂_Ib ⟨by linarith [hq.1, hr.1], hr.2.trans (hv'.2.trans (min_le_right _ _))⟩
        have ht₁_lt : t₁ p < t₁ u' := ht₁_mono (hu'_Ia ⟨le_rfl, hu'.1.le⟩) (hu'_Ia ⟨hu'.1.le, le_rfl⟩) hu'.1
        have ht₂_lt' : t₂ q < t₂ v' := ht₂_mono (hv'_Ib ⟨le_rfl, hv'.1.le⟩) (hv'_Ib ⟨hv'.1.le, le_rfl⟩) hv'.1
        -- Define `ψ : Icc (t₁ p) (t₁ u') → Icc (t₂ q) (t₂ v')` as `t₂ ∘ φ ∘ t₁⁻¹`!
        let et₁ : Icc p u' ≃ₜ Icc (t₁ p) (t₁ u') :=
          Continuous.homeoOfEquivCompactToT2
            (f := Equiv.ofBijective (fun r : Icc p u' => ⟨t₁ r.1, ⟨(ht₁_mono.monotoneOn (hu'_Ia ⟨le_rfl, hu'.1.le⟩) (hu'_Ia r.2) r.2.1),
              (ht₁_mono.monotoneOn (hu'_Ia r.2) (hu'_Ia ⟨hu'.1.le, le_rfl⟩) r.2.2)⟩⟩)
              ⟨fun r₁ r₂ he => Subtype.ext (ht₁_mono.injOn (hu'_Ia r₁.2) (hu'_Ia r₂.2) (congrArg Subtype.val he)),
               fun ⟨y, hy⟩ => by
                 obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hu'.1.le (ht₁_cont.mono hu'_Ia) hy
                 exact ⟨⟨r, hr⟩, rfl⟩⟩)
            ((continuousOn_iff_continuous_restrict.1 (ht₁_cont.mono hu'_Ia)).subtype_mk _)
        let ψ : ℝ → ℝ := fun y => if hy : y ∈ Icc (t₁ p) (t₁ u') then t₂ (φ (et₁.symm ⟨y, hy⟩).1) else t₂ q
        refine ⟨t₁ u', ht₁_map (hu'_Ia ⟨hu'.1.le, le_rfl⟩), t₂ v', ht₂_map (hv'_Ib ⟨hv'.1.le, le_rfl⟩), ht₁_lt, ht₂_lt', ?_⟩
        refine piece_eq_of_strictMono_match ht₁_lt ht₂_lt'
          (hv₁_cont.mono (hv₁_Icc _ (ht₁_map (hu'_Ia ⟨le_rfl, hu'.1.le⟩)) _ (ht₁_map (hu'_Ia ⟨hu'.1.le, le_rfl⟩))))
          (hv₂_cont.mono (hv₂_Icc _ (ht₂_map (hv'_Ib ⟨le_rfl, hv'.1.le⟩)) _ (ht₂_map (hv'_Ib ⟨hv'.1.le, le_rfl⟩))))
          (φ := ψ) ?_ ?_ ?_ ?_ ?_ ?_
        · simp only [ψ, dif_pos ⟨le_rfl, ht₁_lt.le⟩]
          have h0 : (et₁.symm ⟨t₁ p, ⟨le_rfl, ht₁_lt.le⟩⟩).1 = p := by
            have := congrArg Subtype.val (et₁.apply_symm_apply ⟨t₁ p, ⟨le_rfl, ht₁_lt.le⟩⟩)
            exact ht₁_mono.injOn (hu'_Ia (et₁.symm _).2) (hu'_Ia ⟨le_rfl, hu'.1.le⟩) this
          rw [h0, hφp]
        · simp only [ψ, dif_pos ⟨ht₁_lt.le, le_rfl⟩]
          have h1 : (et₁.symm ⟨t₁ u', ⟨ht₁_lt.le, le_rfl⟩⟩).1 = u' := by
            have := congrArg Subtype.val (et₁.apply_symm_apply ⟨t₁ u', ⟨ht₁_lt.le, le_rfl⟩⟩)
            exact ht₁_mono.injOn (hu'_Ia (et₁.symm _).2) (hu'_Ia ⟨hu'.1.le, le_rfl⟩) this
          rw [h1, hφu']
        · intro y hy; simp only [ψ, dif_pos hy]
          have hφy := hφm (et₁.symm ⟨y, hy⟩).2
          exact ⟨ht₂_mono.monotoneOn (hv'_Ib ⟨le_rfl, hv'.1.le⟩) (hv'_Ib hφy) hφy.1,
            ht₂_mono.monotoneOn (hv'_Ib hφy) (hv'_Ib ⟨hv'.1.le, le_rfl⟩) hφy.2⟩
        · intro y₁ hy₁ y₂ hy₂ hlt; simp only [ψ, dif_pos hy₁, dif_pos hy₂]
          have hr_lt : (et₁.symm ⟨y₁, hy₁⟩).1 < (et₁.symm ⟨y₂, hy₂⟩).1 := by
            by_contra hge; push_neg at hge
            have hle := ht₁_mono.monotoneOn (hu'_Ia (et₁.symm ⟨y₂, hy₂⟩).2) (hu'_Ia (et₁.symm ⟨y₁, hy₁⟩).2) hge
            have h1 := congrArg Subtype.val (et₁.apply_symm_apply ⟨y₁, hy₁⟩)
            have h2 := congrArg Subtype.val (et₁.apply_symm_apply ⟨y₂, hy₂⟩)
            change t₁ (et₁.symm ⟨y₁, hy₁⟩).1 = y₁ at h1
            change t₁ (et₁.symm ⟨y₂, hy₂⟩).1 = y₂ at h2
            linarith
          exact ht₂_mono (hv'_Ib (hφm (et₁.symm ⟨y₁, hy₁⟩).2)) (hv'_Ib (hφm (et₁.symm ⟨y₂, hy₂⟩).2))
            (hφmono (et₁.symm ⟨y₁, hy₁⟩).2 (et₁.symm ⟨y₂, hy₂⟩).2 hr_lt)
        · rw [continuousOn_iff_continuous_restrict]
          have hc : Continuous (fun y : Icc (t₁ p) (t₁ u') => t₂ (φ (et₁.symm y).1)) :=
            (ht₂_cont.mono hv'_Ib).comp_continuous ((hφc.comp_continuous (continuous_subtype_val.comp et₁.symm.continuous)
              fun y => (et₁.symm y).2)) fun y => hφm (et₁.symm y).2
          exact hc.congr fun y => (dif_pos y.2).symm
        · intro y hy; simp only [ψ, dif_pos hy]
          set r := (et₁.symm ⟨y, hy⟩).1
          have hr : r ∈ Icc p u' := (et₁.symm ⟨y, hy⟩).2
          have htr : t₁ r = y := congrArg Subtype.val (et₁.apply_symm_apply ⟨y, hy⟩)
          have hCeq : C.map (v₂.pos (t₂ (φ r))) = C.map (v₁.pos y) := by
            rw [(ht₂_pos (φ r) (hv'_Ib (hφm hr))).2, hφpos r hr, ← htr, (ht₁_pos r (hu'_Ia hr)).2]
          exact hC.2.2.1 (ht₂_pos (φ r) (hv'_Ib (hφm hr))).1 (htr ▸ (ht₁_pos r (hu'_Ia hr)).1) hCeq
      · rintro ⟨u, huI, v, hvI, hpu, hqv, hpc⟩
        have ht₁_max : t₁ p < t₁ (s + e₁) := ht₁_mono (he₁_Ia (Ioo_subset_Icc_self hp)) (he₁_Ia ⟨by linarith, le_rfl⟩) hp.2
        have ht₂_max : t₂ q < t₂ (t + e₂) := ht₂_mono (he₂_Ib (Ioo_subset_Icc_self hq)) (he₂_Ib ⟨by linarith, le_rfl⟩) hq.2
        obtain ⟨u', hu', v', hv', φ, hφp, hφu', hφm, hφmono, hφc, hφs, hφpos⟩ :=
          hpiece_shrink hpu hqv ht₁_max ht₂_max
            (hv₁_cont.mono (hv₁_Icc _ (ht₁_map (he₁_Ia (Ioo_subset_Icc_self hp))) _ huI))
            (hv₂_cont.mono (hv₂_Icc _ (ht₂_map (he₂_Ib (Ioo_subset_Icc_self hq))) _ hvI))
            (hiv₁.mono hp_v₁) (hiv₂.mono hq_v₂) hpc
        obtain ⟨p', hp', hp'eq⟩ := intermediate_value_Icc hp.2.le
          (ht₁_cont.mono fun r hr => he₁_Ia ⟨by linarith [hp.1, hr.1], hr.2⟩) ⟨hu'.1.le, hu'.2.trans (min_le_right _ _)⟩
        obtain ⟨q', hq', hq'eq⟩ := intermediate_value_Icc hq.2.le
          (ht₂_cont.mono fun r hr => he₂_Ib ⟨by linarith [hq.1, hr.1], hr.2⟩) ⟨hv'.1.le, hv'.2.trans (min_le_right _ _)⟩
        have hpp' : p < p' := lt_of_le_of_ne hp'.1 fun h => hu'.1.ne (h ▸ hp'eq)
        have hqq' : q < q' := lt_of_le_of_ne hq'.1 fun h => hv'.1.ne (h ▸ hq'eq)
        have hp'_Ia : Icc p p' ⊆ Ia := fun r hr => he₁_Ia ⟨by linarith [hp.1, hr.1], hr.2.trans hp'.2⟩
        have hq'_Ib : Icc q q' ⊆ Ib := fun r hr => he₂_Ib ⟨by linarith [hq.1, hr.1], hr.2.trans hq'.2⟩
        let et₂ : Icc q q' ≃ₜ Icc (t₂ q) v' :=
          Continuous.homeoOfEquivCompactToT2
            (f := Equiv.ofBijective (fun r : Icc q q' => ⟨t₂ r.1, ⟨ht₂_mono.monotoneOn (hq'_Ib ⟨le_rfl, hqq'.le⟩) (hq'_Ib r.2) r.2.1,
              hq'eq ▸ ht₂_mono.monotoneOn (hq'_Ib r.2) (hq'_Ib ⟨hqq'.le, le_rfl⟩) r.2.2⟩⟩)
              ⟨fun r₁ r₂ he => Subtype.ext (ht₂_mono.injOn (hq'_Ib r₁.2) (hq'_Ib r₂.2) (congrArg Subtype.val he)),
               fun ⟨y, hy⟩ => by
                 obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hqq'.le (ht₂_cont.mono hq'_Ib) (hq'eq.symm ▸ hy)
                 exact ⟨⟨r, hr⟩, rfl⟩⟩)
            ((continuousOn_iff_continuous_restrict.1 (ht₂_cont.mono hq'_Ib)).subtype_mk _)
        let ψ : ℝ → ℝ := fun r => if hr : r ∈ Icc p p' then
          (et₂.symm ⟨φ (t₁ r), hφm ⟨ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hpp'.le⟩) (hp'_Ia hr) hr.1,
            hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hr) (hp'_Ia ⟨hpp'.le, le_rfl⟩) hr.2⟩⟩).1 else q
        refine ⟨p', hIa_sub (hp'_Ia ⟨hpp'.le, le_rfl⟩), q', hIb_sub (hq'_Ib ⟨hqq'.le, le_rfl⟩), hpp', hqq', ?_⟩
        refine piece_eq_of_strictMono_match hpp' hqq'
          (ha_cont.mono fun r hr => hIa_sub (hp'_Ia hr)) (hb_cont.mono fun r hr => hIb_sub (hq'_Ib hr))
          (φ := ψ) ?_ ?_ ?_ ?_ ?_ ?_
        · simp only [ψ, dif_pos ⟨le_rfl, hpp'.le⟩]
          have h := congrArg Subtype.val (et₂.apply_symm_apply ⟨φ (t₁ p), hφm ⟨le_rfl, hu'.1.le⟩⟩)
          rw [hφp] at h
          exact ht₂_mono.injOn (hq'_Ib (et₂.symm _).2) (hq'_Ib ⟨le_rfl, hqq'.le⟩) h
        · simp only [ψ, dif_pos ⟨hpp'.le, le_rfl⟩]
          have h := congrArg Subtype.val (et₂.apply_symm_apply ⟨φ (t₁ p'), hφm ⟨hu'.1.le, le_rfl⟩⟩)
          rw [hp'eq, hφu', ← hq'eq] at h
          exact ht₂_mono.injOn (hq'_Ib (et₂.symm _).2) (hq'_Ib ⟨hqq'.le, le_rfl⟩) h
        · intro r hr; simp only [ψ, dif_pos hr]; exact (et₂.symm _).2
        · intro r₁ hr₁ r₂ hr₂ hlt; simp only [ψ, dif_pos hr₁, dif_pos hr₂]
          have hlt_φ : φ (t₁ r₁) < φ (t₁ r₂) := hφmono
            ⟨ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hpp'.le⟩) (hp'_Ia hr₁) hr₁.1, hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hr₁) (hp'_Ia ⟨hpp'.le, le_rfl⟩) hr₁.2⟩
            ⟨ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hpp'.le⟩) (hp'_Ia hr₂) hr₂.1, hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hr₂) (hp'_Ia ⟨hpp'.le, le_rfl⟩) hr₂.2⟩
            (ht₁_mono (hp'_Ia hr₁) (hp'_Ia hr₂) hlt)
          by_contra hge; push_neg at hge
          have hle := ht₂_mono.monotoneOn (hq'_Ib (et₂.symm _).2) (hq'_Ib (et₂.symm _).2) hge
          have h1 := congrArg Subtype.val (et₂.apply_symm_apply ⟨φ (t₁ r₁), _⟩)
          have h2 := congrArg Subtype.val (et₂.apply_symm_apply ⟨φ (t₁ r₂), _⟩)
          linarith
        · rw [continuousOn_iff_continuous_restrict]
          have hc : Continuous (fun r : Icc p p' =>
              (et₂.symm ⟨φ (t₁ r.1), hφm ⟨ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hpp'.le⟩) (hp'_Ia r.2) r.2.1,
                hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia r.2) (hp'_Ia ⟨hpp'.le, le_rfl⟩) r.2.2⟩⟩).1) :=
            continuous_subtype_val.comp (et₂.symm.continuous.comp
              ((hφc.comp_continuous (continuousOn_iff_continuous_restrict.1 (ht₁_cont.mono hp'_Ia)) fun r =>
                ⟨ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hpp'.le⟩) (hp'_Ia r.2) r.2.1,
                 hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia r.2) (hp'_Ia ⟨hpp'.le, le_rfl⟩) r.2.2⟩).subtype_mk _))
          exact hc.congr fun r => (dif_pos r.2).symm
        · intro r hr; simp only [ψ, dif_pos hr]
          have hqeq : t₂ (et₂.symm ⟨φ (t₁ r), _⟩).1 = φ (t₁ r) :=
            congrArg Subtype.val (et₂.apply_symm_apply _)
          rw [← (ht₂_pos _ (hq'_Ib (et₂.symm _).2)).2, hqeq,
            hφpos (t₁ r) ⟨ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hpp'.le⟩) (hp'_Ia hr) hr.1,
              hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hr) (hp'_Ia ⟨hpp'.le, le_rfl⟩) hr.2⟩,
            (ht₁_pos r (hp'_Ia hr)).2]
    constructor
    · rintro ⟨N, hN, V, hV, hno⟩
      obtain ⟨ρN, hρN, hρN_sub⟩ := Metric.mem_nhds_iff.1 hN
      obtain ⟨ρV, hρV, hρV_sub⟩ := Metric.mem_nhds_iff.1 hV
      let dN := min e₁ (ρN / 2)
      let dV := min e₂ (ρV / 2)
      have hdN : 0 < dN := lt_min he₁ (half_pos hρN)
      have hdV : 0 < dV := lt_min he₂ (half_pos hρV)
      have hloN : t₁ (s - dN) < u₁ := ht₁_s ▸ ht₁_mono (he₁_Ia ⟨by linarith [min_le_left e₁ (ρN / 2)], by linarith⟩) (mem_of_mem_nhds hIa_nhds) (by linarith)
      have hhiN : u₁ < t₁ (s + dN) := ht₁_s ▸ ht₁_mono (mem_of_mem_nhds hIa_nhds) (he₁_Ia ⟨by linarith, by linarith [min_le_left e₁ (ρN / 2)]⟩) (by linarith)
      have hloV : t₂ (t - dV) < u₂ := ht₂_t ▸ ht₂_mono (he₂_Ib ⟨by linarith [min_le_left e₂ (ρV / 2)], by linarith⟩) (mem_of_mem_nhds hIb_nhds) (by linarith)
      have hhiV : u₂ < t₂ (t + dV) := ht₂_t ▸ ht₂_mono (mem_of_mem_nhds hIb_nhds) (he₂_Ib ⟨by linarith, by linarith [min_le_left e₂ (ρV / 2)]⟩) (by linarith)
      refine ⟨Ioo (t₁ (s - dN)) (t₁ (s + dN)), Ioo_mem_nhds hloN hhiN,
        Ioo (t₂ (t - dV)) (t₂ (t + dV)), Ioo_mem_nhds hloV hhiV, fun x hx y hy hso => ?_⟩
      obtain ⟨p, hp, rfl⟩ := intermediate_value_Ioo (by linarith : s - dN ≤ s + dN)
        (ht₁_cont.mono fun r hr => he₁_Ia ⟨by linarith [hr.1, min_le_left e₁ (ρN / 2)], by linarith [hr.2, min_le_left e₁ (ρN / 2)]⟩) hx
      obtain ⟨q, hq, rfl⟩ := intermediate_value_Ioo (by linarith : t - dV ≤ t + dV)
        (ht₂_cont.mono fun r hr => he₂_Ib ⟨by linarith [hr.1, min_le_left e₂ (ρV / 2)], by linarith [hr.2, min_le_left e₂ (ρV / 2)]⟩) hy
      have hpN : p ∈ N := hρN_sub (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hp.1, hp.2, min_le_right e₁ (ρN / 2)])
      have hqV : q ∈ V := hρV_sub (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right e₂ (ρV / 2)])
      exact hno p hpN q hqV ((hsameOut_iff p ⟨by linarith [hp.1, min_le_left e₁ (ρN / 2)], by linarith [hp.2, min_le_left e₁ (ρN / 2)]⟩
        q ⟨by linarith [hq.1, min_le_left e₂ (ρV / 2)], by linarith [hq.2, min_le_left e₂ (ρV / 2)]⟩).2 hso)
    · rintro ⟨N, hN, V, hV, hno⟩
      refine ⟨Ioo (s - e₁) (s + e₁) ∩ t₁ ⁻¹' N, Filter.inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (ht₁_nhds_map.eventually hN),
        Ioo (t - e₂) (t + e₂) ∩ t₂ ⁻¹' V, Filter.inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (ht₂_nhds_map.eventually hV),
        fun p hp q hq hso => hno (t₁ p) hp.2 (t₂ q) hq.2 ((hsameOut_iff p hp.1 q hq.1).1 hso)⟩
  -- Transport `matchedOut` (using `C.carries` angle equation!)
  have hmatchedOut_iff : a.matchedOut b k s t ↔ v₁.matchedOut v₂ k u₁ u₂ := by
    obtain ⟨da, hda, _, _, hia, _⟩ := hpa.1
    obtain ⟨db, hdb, _, _, hib, _⟩ := hpa.2
    obtain ⟨dv₁, hdv₁, _, _, hiv₁, _⟩ := hpv.1
    obtain ⟨dv₂, hdv₂, _, _, hiv₂, _⟩ := hpv.2
    obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.eventually_nhds_iff.1
      (ht₁_nhds_map.eventually (Icc_mem_nhds (by linarith : u₁ - dv₁ < u₁) (by linarith : u₁ < u₁ + dv₁)))
    obtain ⟨ρ₂, hρ₂, hρ₂_sub⟩ := Metric.eventually_nhds_iff.1
      (ht₂_nhds_map.eventually (Icc_mem_nhds (by linarith : u₂ - dv₂ < u₂) (by linarith : u₂ < u₂ + dv₂)))
    let e₁ := min (min (δa / 2) da) (ρ₁ / 2)
    let e₂ := min (min (δb / 2) db) (ρ₂ / 2)
    have he₁ : 0 < e₁ := lt_min (lt_min (half_pos hδa) hda) (half_pos hρ₁)
    have he₂ : 0 < e₂ := lt_min (lt_min (half_pos hδb) hdb) (half_pos hρ₂)
    have he₁_Ia : Icc s (s + e₁) ⊆ Ia := fun r hr =>
      hIcc_Ia ⟨by linarith [hr.1], by linarith [hr.2, (min_le_left _ _).trans (min_le_left _ _)]⟩
    have he₂_Ib : Icc t (t + e₂) ⊆ Ib := fun r hr =>
      hIcc_Ib ⟨by linarith [hr.1], by linarith [hr.2, (min_le_left _ _).trans (min_le_left _ _)]⟩
    constructor
    · rintro ⟨u, huI, v, hvI, hsu, htv, hpc, hang⟩
      obtain ⟨u', hu', v', hv', φ, hφs, hφu', hφm, hφmono, hφc, _, hφpos⟩ :=
        hpiece_shrink hsu htv (by linarith : s < s + e₁) (by linarith : t < t + e₂)
          (ha_cont.mono (ha_Icc _ (hIa_sub (mem_of_mem_nhds hIa_nhds)) _ huI))
          (hb_cont.mono (hb_Icc _ (hIb_sub (mem_of_mem_nhds hIb_nhds)) _ hvI))
          (hia.mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, (min_le_left _ _).trans (min_le_right _ _)]⟩)
          (hib.mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, (min_le_left _ _).trans (min_le_right _ _)]⟩) hpc
      have hu'_Ia : Icc s u' ⊆ Ia := fun r hr => he₁_Ia ⟨hr.1, hr.2.trans (hu'.2.trans (min_le_right _ _))⟩
      have hv'_Ib : Icc t v' ⊆ Ib := fun r hr => he₂_Ib ⟨hr.1, hr.2.trans (hv'.2.trans (min_le_right _ _))⟩
      have ht₁_lt : u₁ < t₁ u' := ht₁_s ▸ ht₁_mono (hu'_Ia ⟨le_rfl, hu'.1.le⟩) (hu'_Ia ⟨hu'.1.le, le_rfl⟩) hu'.1
      have ht₂_lt' : u₂ < t₂ v' := ht₂_t ▸ ht₂_mono (hv'_Ib ⟨le_rfl, hv'.1.le⟩) (hv'_Ib ⟨hv'.1.le, le_rfl⟩) hv'.1
      -- Homeomorphism `et₁ : Icc s u' ≃ₜ Icc u₁ (t₁ u')` and `et₂ : Icc t v' ≃ₜ Icc u₂ (t₂ v')`
      let et₁ : Icc s u' ≃ₜ Icc u₁ (t₁ u') :=
        Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun r : Icc s u' => ⟨t₁ r.1, ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hu'_Ia ⟨le_rfl, hu'.1.le⟩) (hu'_Ia r.2) r.2.1,
            ht₁_mono.monotoneOn (hu'_Ia r.2) (hu'_Ia ⟨hu'.1.le, le_rfl⟩) r.2.2⟩⟩)
            ⟨fun r₁ r₂ he => Subtype.ext (ht₁_mono.injOn (hu'_Ia r₁.2) (hu'_Ia r₂.2) (congrArg Subtype.val he)),
             fun ⟨y, hy⟩ => by
               obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hu'.1.le (ht₁_cont.mono hu'_Ia) (ht₁_s.symm ▸ hy)
               exact ⟨⟨r, hr⟩, rfl⟩⟩)
          ((continuousOn_iff_continuous_restrict.1 (ht₁_cont.mono hu'_Ia)).subtype_mk _)
      let et₂ : Icc t v' ≃ₜ Icc u₂ (t₂ v') :=
        Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun r : Icc t v' => ⟨t₂ r.1, ⟨ht₂_t ▸ ht₂_mono.monotoneOn (hv'_Ib ⟨le_rfl, hv'.1.le⟩) (hv'_Ib r.2) r.2.1,
            ht₂_mono.monotoneOn (hv'_Ib r.2) (hv'_Ib ⟨hv'.1.le, le_rfl⟩) r.2.2⟩⟩)
            ⟨fun r₁ r₂ he => Subtype.ext (ht₂_mono.injOn (hv'_Ib r₁.2) (hv'_Ib r₂.2) (congrArg Subtype.val he)),
             fun ⟨y, hy⟩ => by
               obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hv'.1.le (ht₂_cont.mono hv'_Ib) (ht₂_t.symm ▸ hy)
               exact ⟨⟨r, hr⟩, rfl⟩⟩)
          ((continuousOn_iff_continuous_restrict.1 (ht₂_cont.mono hv'_Ib)).subtype_mk _)
      let ψ : ℝ → ℝ := fun y => if hy : y ∈ Icc u₁ (t₁ u') then t₂ (φ (et₁.symm ⟨y, hy⟩).1) else u₂
      refine ⟨t₁ u', ht₁_map (hu'_Ia ⟨hu'.1.le, le_rfl⟩), t₂ v', ht₂_map (hv'_Ib ⟨hv'.1.le, le_rfl⟩), ht₁_lt, ht₂_lt', ?_, ?_⟩
      · refine piece_eq_of_strictMono_match ht₁_lt ht₂_lt'
          (hv₁_cont.mono (hv₁_Icc _ (ht₁_s ▸ ht₁_map (hu'_Ia ⟨le_rfl, hu'.1.le⟩)) _ (ht₁_map (hu'_Ia ⟨hu'.1.le, le_rfl⟩))))
          (hv₂_cont.mono (hv₂_Icc _ (ht₂_t ▸ ht₂_map (hv'_Ib ⟨le_rfl, hv'.1.le⟩)) _ (ht₂_map (hv'_Ib ⟨hv'.1.le, le_rfl⟩))))
          (φ := ψ) ?_ ?_ ?_ ?_ ?_ ?_
        · simp only [ψ, dif_pos ⟨le_rfl, ht₁_lt.le⟩]
          have h0 : (et₁.symm ⟨u₁, ⟨le_rfl, ht₁_lt.le⟩⟩).1 = s := by
            have := congrArg Subtype.val (et₁.apply_symm_apply ⟨u₁, ⟨le_rfl, ht₁_lt.le⟩⟩)
            exact ht₁_mono.injOn (hu'_Ia (et₁.symm _).2) (hu'_Ia ⟨le_rfl, hu'.1.le⟩) (this.trans ht₁_s.symm)
          rw [h0, hφs, ht₂_t]
        · simp only [ψ, dif_pos ⟨ht₁_lt.le, le_rfl⟩]
          have h1 : (et₁.symm ⟨t₁ u', ⟨ht₁_lt.le, le_rfl⟩⟩).1 = u' := by
            have := congrArg Subtype.val (et₁.apply_symm_apply ⟨t₁ u', ⟨ht₁_lt.le, le_rfl⟩⟩)
            exact ht₁_mono.injOn (hu'_Ia (et₁.symm _).2) (hu'_Ia ⟨hu'.1.le, le_rfl⟩) this
          rw [h1, hφu']
        · intro y hy; simp only [ψ, dif_pos hy]
          have hφy := hφm (et₁.symm ⟨y, hy⟩).2
          exact ⟨ht₂_t ▸ ht₂_mono.monotoneOn (hv'_Ib ⟨le_rfl, hv'.1.le⟩) (hv'_Ib hφy) hφy.1,
            ht₂_mono.monotoneOn (hv'_Ib hφy) (hv'_Ib ⟨hv'.1.le, le_rfl⟩) hφy.2⟩
        · intro y₁ hy₁ y₂ hy₂ hlt; simp only [ψ, dif_pos hy₁, dif_pos hy₂]
          have hr_lt : (et₁.symm ⟨y₁, hy₁⟩).1 < (et₁.symm ⟨y₂, hy₂⟩).1 := by
            by_contra hge; push_neg at hge
            have hle := ht₁_mono.monotoneOn (hu'_Ia (et₁.symm ⟨y₂, hy₂⟩).2) (hu'_Ia (et₁.symm ⟨y₁, hy₁⟩).2) hge
            have h1 := congrArg Subtype.val (et₁.apply_symm_apply ⟨y₁, hy₁⟩)
            have h2 := congrArg Subtype.val (et₁.apply_symm_apply ⟨y₂, hy₂⟩)
            linarith
          exact ht₂_mono (hv'_Ib (hφm (et₁.symm ⟨y₁, hy₁⟩).2)) (hv'_Ib (hφm (et₁.symm ⟨y₂, hy₂⟩).2))
            (hφmono (et₁.symm ⟨y₁, hy₁⟩).2 (et₁.symm ⟨y₂, hy₂⟩).2 hr_lt)
        · rw [continuousOn_iff_continuous_restrict]
          have hc : Continuous (fun y : Icc u₁ (t₁ u') => t₂ (φ (et₁.symm y).1)) :=
            (ht₂_cont.mono hv'_Ib).comp_continuous ((hφc.comp_continuous (continuous_subtype_val.comp et₁.symm.continuous)
              fun y => (et₁.symm y).2)) fun y => hφm (et₁.symm y).2
          exact hc.congr fun y => (dif_pos y.2).symm
        · intro y hy; simp only [ψ, dif_pos hy]
          set r := (et₁.symm ⟨y, hy⟩).1
          have hr : r ∈ Icc s u' := (et₁.symm ⟨y, hy⟩).2
          have htr : t₁ r = y := congrArg Subtype.val (et₁.apply_symm_apply ⟨y, hy⟩)
          have hCeq : C.map (v₂.pos (t₂ (φ r))) = C.map (v₁.pos y) := by
            rw [(ht₂_pos (φ r) (hv'_Ib (hφm hr))).2, hφpos r hr, ← htr, (ht₁_pos r (hu'_Ia hr)).2]
          exact hC.2.2.1 (ht₂_pos (φ r) (hv'_Ib (hφm hr))).1 (htr ▸ (ht₁_pos r (hu'_Ia hr)).1) hCeq
      · -- Transport the secant angle identity via `ht₁_arg` and `ht₂_arg` (the `C.turn` terms cancel!)
        intro x hx y hy hxy
        set r₀ := (et₁.symm ⟨x, hx⟩).1
        set q₀ := (et₂.symm ⟨y, hy⟩).1
        have hr₀ : r₀ ∈ Icc s u' := (et₁.symm ⟨x, hx⟩).2
        have hq₀ : q₀ ∈ Icc t v' := (et₂.symm ⟨y, hy⟩).2
        have htr₀ : t₁ r₀ = x := congrArg Subtype.val (et₁.apply_symm_apply ⟨x, hx⟩)
        have htq₀ : t₂ q₀ = y := congrArg Subtype.val (et₂.apply_symm_apply ⟨y, hy⟩)
        have hapos : a.pos r₀ = b.pos q₀ := by
          rw [← (ht₁_pos r₀ (hu'_Ia hr₀)).2, ← (ht₂_pos q₀ (hv'_Ib hq₀)).2, htr₀, htq₀, hxy]
        have hang0 := hang r₀ ⟨hr₀.1, hr₀.2.trans (hu'.2.trans (min_le_left _ _))⟩
          q₀ ⟨hq₀.1, hq₀.2.trans (hv'.2.trans (min_le_left _ _))⟩ hapos
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hang0
        -- Pull back ball of radius `ε` via continuity of `et₁.symm` and `et₂.symm`!
        have het1_c := et₁.symm.continuous.continuousAt (x := ⟨x, hx⟩)
        have het2_c := et₂.symm.continuous.continuousAt (x := ⟨y, hy⟩)
        obtain ⟨δ₁', hδ₁', hδ₁'_sub⟩ := Metric.continuousAt_iff.1 (continuous_subtype_val.continuousAt.comp het1_c) ε hε
        obtain ⟨δ₂', hδ₂', hδ₂'_sub⟩ := Metric.continuousAt_iff.1 (continuous_subtype_val.continuousAt.comp het2_c) ε hε
        let δ' := min δ₁' δ₂'
        have hδ' : 0 < δ' := lt_min hδ₁' hδ₂'
        refine Metric.eventually_nhds_iff.2 ⟨δ', hδ', fun z hz hp1 hp2 hq1 hq2 hlt1 hlt2 h1eq h2eq => ?_⟩
        set rp := (et₁.symm ⟨z.1.1, hp1⟩).1; set qp := (et₂.symm ⟨z.1.2, hp2⟩).1
        set rq := (et₁.symm ⟨z.2.1, hq1⟩).1; set qq := (et₂.symm ⟨z.2.2, hq2⟩).1
        have hrp := (et₁.symm ⟨z.1.1, hp1⟩).2; have hqp := (et₂.symm ⟨z.1.2, hp2⟩).2
        have hrq := (et₁.symm ⟨z.2.1, hq1⟩).2; have hqq := (et₂.symm ⟨z.2.2, hq2⟩).2
        have htrp : t₁ rp = z.1.1 := congrArg Subtype.val (et₁.apply_symm_apply _)
        have htqp : t₂ qp = z.1.2 := congrArg Subtype.val (et₂.apply_symm_apply _)
        have htrq : t₁ rq = z.2.1 := congrArg Subtype.val (et₁.apply_symm_apply _)
        have htqq : t₂ qq = z.2.2 := congrArg Subtype.val (et₂.apply_symm_apply _)
        have hdist_z : dist ((rp, qp), (rq, qq)) ((r₀, q₀), (r₀, q₀)) < ε := by
          have hz1 := lt_of_le_of_lt (Prod.dist_fst_le _ _) hz
          have hz2 := lt_of_le_of_lt (Prod.dist_snd_le _ _) hz
          rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
          refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)
          · exact hδ₁'_sub ((lt_of_le_of_lt (Prod.dist_fst_le _ _) hz1).trans_le (min_le_left _ _))
          · exact hδ₂'_sub ((lt_of_le_of_lt (Prod.dist_snd_le _ _) hz1).trans_le (min_le_right _ _))
          · exact hδ₁'_sub ((lt_of_le_of_lt (Prod.dist_fst_le _ _) hz2).trans_le (min_le_left _ _))
          · exact hδ₂'_sub ((lt_of_le_of_lt (Prod.dist_snd_le _ _) hz2).trans_le (min_le_right _ _))
        have hlt_r : rp < rq := by
          by_contra hge; push_neg at hge
          have := ht₁_mono.monotoneOn (hu'_Ia hrq) (hu'_Ia hrp) hge; rw [htrp, htrq] at this; linarith
        have hlt_q : qp < qq := by
          by_contra hge; push_neg at hge
          have := ht₂_mono.monotoneOn (hv'_Ib hqq) (hv'_Ib hqp) hge; rw [htqp, htqq] at this; linarith
        have hpeq : a.pos rp = b.pos qp := by
          rw [← (ht₁_pos rp (hu'_Ia hrp)).2, ← (ht₂_pos qp (hv'_Ib hqp)).2, htrp, htqp, h1eq]
        have hqeq : a.pos rq = b.pos qq := by
          rw [← (ht₁_pos rq (hu'_Ia hrq)).2, ← (ht₂_pos qq (hv'_Ib hqq)).2, htrq, htqq, h2eq]
        have hA_ang := hball hdist_z
          ⟨hrp.1, hrp.2.trans (hu'.2.trans (min_le_left _ _))⟩ ⟨hqp.1, hqp.2.trans (hv'.2.trans (min_le_left _ _))⟩
          ⟨hrq.1, hrq.2.trans (hu'.2.trans (min_le_left _ _))⟩ ⟨hqq.1, hqq.2.trans (hv'.2.trans (min_le_left _ _))⟩
          hlt_r hlt_q hpeq hqeq
        have hc1 := ht₁_arg rp (hu'_Ia hrp) rq (hu'_Ia hrq) hlt_r
        have hc2 := ht₂_arg qp (hv'_Ib hqp) qq (hv'_Ib hqq) hlt_q
        rw [htrp, htrq] at hc1; rw [htqp, htqq] at hc2
        rw [h1eq, h2eq] at hc1
        linarith [hA_ang, hc1, hc2]
    · rintro ⟨u, huI, v, hvI, hsu, htv, hpc, hang⟩
      have ht₁_max : u₁ < t₁ (s + e₁) := ht₁_s ▸ ht₁_mono (he₁_Ia ⟨le_rfl, he₁.le⟩) (he₁_Ia ⟨he₁.le, le_rfl⟩) (by linarith)
      have ht₂_max : u₂ < t₂ (t + e₂) := ht₂_t ▸ ht₂_mono (he₂_Ib ⟨le_rfl, he₂.le⟩) (he₂_Ib ⟨he₂.le, le_rfl⟩) (by linarith)
      have hp_v₁ : Icc u₁ (t₁ (s + e₁)) ⊆ Icc (u₁ - dv₁) (u₁ + dv₁) := fun r hr => by
        have hhi := hρ₁_sub (show dist (s + e₁) s < ρ₁ by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he₁]; linarith [min_le_right (min (δa / 2) da) (ρ₁ / 2)])
        exact ⟨by linarith [hr.1], hr.2.trans hhi.2⟩
      have hq_v₂ : Icc u₂ (t₂ (t + e₂)) ⊆ Icc (u₂ - dv₂) (u₂ + dv₂) := fun r hr => by
        have hhi := hρ₂_sub (show dist (t + e₂) t < ρ₂ by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he₂]; linarith [min_le_right (min (δb / 2) db) (ρ₂ / 2)])
        exact ⟨by linarith [hr.1], hr.2.trans hhi.2⟩
      obtain ⟨u', hu', v', hv', φ, hφs, hφu', hφm, hφmono, hφc, _, hφpos⟩ :=
        hpiece_shrink hsu htv ht₁_max ht₂_max
          (hv₁_cont.mono (hv₁_Icc _ (ht₁_s ▸ ht₁_map (he₁_Ia ⟨le_rfl, he₁.le⟩)) _ huI))
          (hv₂_cont.mono (hv₂_Icc _ (ht₂_t ▸ ht₂_map (he₂_Ib ⟨le_rfl, he₂.le⟩)) _ hvI))
          (hiv₁.mono hp_v₁) (hiv₂.mono hq_v₂) hpc
      obtain ⟨p', hp', hp'eq⟩ := intermediate_value_Icc (by linarith : s ≤ s + e₁)
        (ht₁_cont.mono he₁_Ia) ⟨ht₁_s.symm ▸ hu'.1.le, hu'.2.trans (min_le_right _ _)⟩
      obtain ⟨q', hq', hq'eq⟩ := intermediate_value_Icc (by linarith : t ≤ t + e₂)
        (ht₂_cont.mono he₂_Ib) ⟨ht₂_t.symm ▸ hv'.1.le, hv'.2.trans (min_le_right _ _)⟩
      have hsp' : s < p' := lt_of_le_of_ne hp'.1 fun h => hu'.1.ne (ht₁_s ▸ h ▸ hp'eq)
      have htq' : t < q' := lt_of_le_of_ne hq'.1 fun h => hv'.1.ne (ht₂_t ▸ h ▸ hq'eq)
      have hp'_Ia : Icc s p' ⊆ Ia := fun r hr => he₁_Ia ⟨hr.1, hr.2.trans hp'.2⟩
      have hq'_Ib : Icc t q' ⊆ Ib := fun r hr => he₂_Ib ⟨hr.1, hr.2.trans hq'.2⟩
      let et₂ : Icc t q' ≃ₜ Icc u₂ v' :=
        Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun r : Icc t q' => ⟨t₂ r.1, ⟨ht₂_t ▸ ht₂_mono.monotoneOn (hq'_Ib ⟨le_rfl, htq'.le⟩) (hq'_Ib r.2) r.2.1,
            hq'eq ▸ ht₂_mono.monotoneOn (hq'_Ib r.2) (hq'_Ib ⟨htq'.le, le_rfl⟩) r.2.2⟩⟩)
            ⟨fun r₁ r₂ he => Subtype.ext (ht₂_mono.injOn (hq'_Ib r₁.2) (hq'_Ib r₂.2) (congrArg Subtype.val he)),
             fun ⟨y, hy⟩ => by
               obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc htq'.le (ht₂_cont.mono hq'_Ib) (ht₂_t.symm ▸ hq'eq.symm ▸ hy)
               exact ⟨⟨r, hr⟩, rfl⟩⟩)
          ((continuousOn_iff_continuous_restrict.1 (ht₂_cont.mono hq'_Ib)).subtype_mk _)
      let ψ : ℝ → ℝ := fun r => if hr : r ∈ Icc s p' then
        (et₂.symm ⟨φ (t₁ r), hφm ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hsp'.le⟩) (hp'_Ia hr) hr.1,
          hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hr) (hp'_Ia ⟨hsp'.le, le_rfl⟩) hr.2⟩⟩).1 else t
      refine ⟨p', hIa_sub (hp'_Ia ⟨hsp'.le, le_rfl⟩), q', hIb_sub (hq'_Ib ⟨htq'.le, le_rfl⟩), hsp', htq', ?_, ?_⟩
      · refine piece_eq_of_strictMono_match hsp' htq'
          (ha_cont.mono fun r hr => hIa_sub (hp'_Ia hr)) (hb_cont.mono fun r hr => hIb_sub (hq'_Ib hr))
          (φ := ψ) ?_ ?_ ?_ ?_ ?_ ?_
        · simp only [ψ, dif_pos ⟨le_rfl, hsp'.le⟩]
          have h := congrArg Subtype.val (et₂.apply_symm_apply ⟨φ (t₁ s), hφm ⟨ht₁_s ▸ le_rfl, ht₁_s ▸ hu'.1.le⟩⟩)
          rw [ht₁_s, hφs] at h
          exact ht₂_mono.injOn (hq'_Ib (et₂.symm _).2) (hq'_Ib ⟨le_rfl, htq'.le⟩) (h.trans ht₂_t.symm)
        · simp only [ψ, dif_pos ⟨hsp'.le, le_rfl⟩]
          have h := congrArg Subtype.val (et₂.apply_symm_apply ⟨φ (t₁ p'), _⟩)
          rw [hp'eq, hφu', ← hq'eq] at h
          exact ht₂_mono.injOn (hq'_Ib (et₂.symm _).2) (hq'_Ib ⟨htq'.le, le_rfl⟩) h
        · intro r hr; simp only [ψ, dif_pos hr]; exact (et₂.symm _).2
        · intro r₁ hr₁ r₂ hr₂ hlt; simp only [ψ, dif_pos hr₁, dif_pos hr₂]
          have hlt_φ : φ (t₁ r₁) < φ (t₁ r₂) := hφmono
            ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hsp'.le⟩) (hp'_Ia hr₁) hr₁.1, hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hr₁) (hp'_Ia ⟨hsp'.le, le_rfl⟩) hr₁.2⟩
            ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hsp'.le⟩) (hp'_Ia hr₂) hr₂.1, hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hr₂) (hp'_Ia ⟨hsp'.le, le_rfl⟩) hr₂.2⟩
            (ht₁_mono (hp'_Ia hr₁) (hp'_Ia hr₂) hlt)
          by_contra hge; push_neg at hge
          have hle := ht₂_mono.monotoneOn (hq'_Ib (et₂.symm _).2) (hq'_Ib (et₂.symm _).2) hge
          have h1 := congrArg Subtype.val (et₂.apply_symm_apply ⟨φ (t₁ r₁), _⟩)
          have h2 := congrArg Subtype.val (et₂.apply_symm_apply ⟨φ (t₁ r₂), _⟩)
          linarith
        · rw [continuousOn_iff_continuous_restrict]
          have hc : Continuous (fun r : Icc s p' => (et₂.symm ⟨φ (t₁ r.1), _⟩).1) :=
            continuous_subtype_val.comp (et₂.symm.continuous.comp
              ((hφc.comp_continuous (continuousOn_iff_continuous_restrict.1 (ht₁_cont.mono hp'_Ia)) fun r =>
                ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hsp'.le⟩) (hp'_Ia r.2) r.2.1,
                 hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia r.2) (hp'_Ia ⟨hsp'.le, le_rfl⟩) r.2.2⟩).subtype_mk _))
          exact hc.congr fun r => (dif_pos r.2).symm
        · intro r hr; simp only [ψ, dif_pos hr]
          have hqeq : t₂ (et₂.symm ⟨φ (t₁ r), _⟩).1 = φ (t₁ r) := congrArg Subtype.val (et₂.apply_symm_apply _)
          rw [← (ht₂_pos _ (hq'_Ib (et₂.symm _).2)).2, hqeq,
            hφpos (t₁ r) ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hsp'.le⟩) (hp'_Ia hr) hr.1,
              hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hr) (hp'_Ia ⟨hsp'.le, le_rfl⟩) hr.2⟩,
            (ht₁_pos r (hp'_Ia hr)).2]
      · intro x hx y hy hxy
        have htx : t₁ x ∈ Icc u₁ u := ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hsp'.le⟩) (hp'_Ia hx) hx.1,
          (hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hx) (hp'_Ia ⟨hsp'.le, le_rfl⟩) hx.2).trans (hu'.2.trans (min_le_left _ _))⟩
        have hty : t₂ y ∈ Icc u₂ v := ⟨ht₂_t ▸ ht₂_mono.monotoneOn (hq'_Ib ⟨le_rfl, htq'.le⟩) (hq'_Ib hy) hy.1,
          (hq'eq ▸ ht₂_mono.monotoneOn (hq'_Ib hy) (hq'_Ib ⟨htq'.le, le_rfl⟩) hy.2).trans (hv'.2.trans (min_le_left _ _))⟩
        have hvpos : v₁.pos (t₁ x) = v₂.pos (t₂ y) :=
          hC.2.2.1 (ht₁_pos x (hp'_Ia hx)).1 (ht₂_pos y (hq'_Ib hy)).1
            ((ht₁_pos x (hp'_Ia hx)).2.trans (hxy.trans (ht₂_pos y (hq'_Ib hy)).2.symm))
        have hang0 := hang (t₁ x) htx (t₂ y) hty hvpos
        have hmap_c : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ((t₁ z.1.1, t₂ z.1.2), (t₁ z.2.1, t₂ z.2.2))) ((x, y), (x, y)) := by
          have hc1 : ContinuousAt t₁ x := ht₁_cont.continuousAt (hIa_nhds |> Filter.mem_of_superset <| fun r hr => hr) |>
            fun _ => (ht₁_cont.mono hIcc_Ia).continuousAt (Icc_mem_nhds
              (by linarith [hx.1, (min_le_left _ _).trans (min_le_left _ _)])
              (by linarith [hx.2.trans hp'.2, (min_le_left _ _).trans (min_le_left _ _)]))
          have hc2 : ContinuousAt t₂ y := (ht₂_cont.mono hIcc_Ib).continuousAt (Icc_mem_nhds
              (by linarith [hy.1, (min_le_left _ _).trans (min_le_left _ _)])
              (by linarith [hy.2.trans hq'.2, (min_le_left _ _).trans (min_le_left _ _)]))
          exact ((hc1.comp continuousAt_fst).prodMk (hc2.comp continuousAt_snd)).comp continuousAt_fst |>.prodMk
            (((hc1.comp continuousAt_fst).prodMk (hc2.comp continuousAt_snd)).comp continuousAt_snd)
        filter_upwards [hmap_c.eventually hang0] with z hz hp1 hp2 hq1 hq2 hlt1 hlt2 h1eq h2eq
        have hp1' : t₁ z.1.1 ∈ Icc u₁ u := ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hsp'.le⟩) (hp'_Ia hp1) hp1.1,
          (hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hp1) (hp'_Ia ⟨hsp'.le, le_rfl⟩) hp1.2).trans (hu'.2.trans (min_le_left _ _))⟩
        have hp2' : t₂ z.1.2 ∈ Icc u₂ v := ⟨ht₂_t ▸ ht₂_mono.monotoneOn (hq'_Ib ⟨le_rfl, htq'.le⟩) (hq'_Ib hp2) hp2.1,
          (hq'eq ▸ ht₂_mono.monotoneOn (hq'_Ib hp2) (hq'_Ib ⟨htq'.le, le_rfl⟩) hp2.2).trans (hv'.2.trans (min_le_left _ _))⟩
        have hq1' : t₁ z.2.1 ∈ Icc u₁ u := ⟨ht₁_s ▸ ht₁_mono.monotoneOn (hp'_Ia ⟨le_rfl, hsp'.le⟩) (hp'_Ia hq1) hq1.1,
          (hp'eq ▸ ht₁_mono.monotoneOn (hp'_Ia hq1) (hp'_Ia ⟨hsp'.le, le_rfl⟩) hq1.2).trans (hu'.2.trans (min_le_left _ _))⟩
        have hq2' : t₂ z.2.2 ∈ Icc u₂ v := ⟨ht₂_t ▸ ht₂_mono.monotoneOn (hq'_Ib ⟨le_rfl, htq'.le⟩) (hq'_Ib hq2) hq2.1,
          (hq'eq ▸ ht₂_mono.monotoneOn (hq'_Ib hq2) (hq'_Ib ⟨htq'.le, le_rfl⟩) hq2.2).trans (hv'.2.trans (min_le_left _ _))⟩
        have hlt1' : t₁ z.1.1 < t₁ z.2.1 := ht₁_mono (hp'_Ia hp1) (hp'_Ia hq1) hlt1
        have hlt2' : t₂ z.1.2 < t₂ z.2.2 := ht₂_mono (hq'_Ib hp2) (hq'_Ib hq2) hlt2
        have h1eq' : v₁.pos (t₁ z.1.1) = v₂.pos (t₂ z.1.2) :=
          hC.2.2.1 (ht₁_pos _ (hp'_Ia hp1)).1 (ht₂_pos _ (hq'_Ib hp2)).1
            ((ht₁_pos _ (hp'_Ia hp1)).2.trans (h1eq.trans (ht₂_pos _ (hq'_Ib hp2)).2.symm))
        have h2eq' : v₁.pos (t₁ z.2.1) = v₂.pos (t₂ z.2.2) :=
          hC.2.2.1 (ht₁_pos _ (hp'_Ia hq1)).1 (ht₂_pos _ (hq'_Ib hq2)).1
            ((ht₁_pos _ (hp'_Ia hq1)).2.trans (h2eq.trans (ht₂_pos _ (hq'_Ib hq2)).2.symm))
        have hv_ang := hz hp1' hp2' hq1' hq2' hlt1' hlt2' h1eq' h2eq'
        have hc1 := ht₁_arg z.1.1 (hp'_Ia hp1) z.2.1 (hp'_Ia hq1) hlt1
        have hc2 := ht₂_arg z.1.2 (hq'_Ib hp2) z.2.2 (hq'_Ib hq2) hlt2
        rw [h1eq', h2eq'] at hc1
        linarith [hv_ang, hc1, hc2]
  -- Transport arbitrary `signed` bi-directionally via `pairLift_chart_comp` + `pairLift_halfArg_const`!
  -- First, helper showing `F₁.fromSide e a_in t ∧ F₁.gap e a_rec a_in k s t d ↔ F₂.fromSide ...`
  -- for ANY two flattenings straight at `(a_rec, s)` (via `pairLift_inv_comp` + `pairLift_halfArg_const`),
  -- AND directly between `(a, b, Fa)` and `(v₁, v₂, Fv)` via `pairLift_chart_comp` + `pairLift_halfArg_const`!
  have hsigned_iff : ∀ (e : Side) (d : ℝ), a.signed b k s t e d ↔ v₁.signed v₂ k u₁ u₂ e d := fun e d => by
    -- Helper: given ANY `F_a` straight at `(a, s)` and `F_v` straight at `(v₁, u₁)`,
    -- `F_a.fromSide e b t ∧ F_a.gap e a b k s t d ↔ F_v.fromSide e v₂ u₂ ∧ F_v.gap e v₁ v₂ k u₁ u₂ d`!
    have hcomp_iff : ∀ (F_a F_v : Flattening), F_a.straight a s → F_v.straight v₁ u₁ →
        (F_a.fromSide e b t ∧ F_a.gap e a b k s t d ↔
          F_v.fromSide e v₂ u₂ ∧ F_v.gap e v₁ v₂ k u₁ u₂ d) := fun F_a F_v hFa' hFv' => by
      obtain ⟨W', hW'_nhds, _, hW'_same⟩ :=
        gateChart_same_side_local hC ⟨Ia, hIa_nhds, hIa_sub, t₁, ht₁_s, ht₁_map, ht₁_mono, ht₁_cont, ht₁_pos, ht₁_arg⟩
          hpa.1 hpv.1 hFa' hFv'
      -- Choose `r₀ > 0` so `F_v.F.symm '' ball 0 r₀ ⊆ points C.cap ∩ W'` and `(0, r₀)` lies in `F_v.F (v₁.pos '' (Ioi u₁ ∩ ...))`!
      have h0_cap : F_v.F.symm 0 ∈ points C.cap ∩ W' := by
        have h0v : F_v.F.symm 0 = v₁.pos u₁ := F_v.F.symm_apply_eq.2 hFv'.2.1.symm
        rw [h0v]; exact ⟨ht₁_s ▸ (ht₁_pos s (mem_of_mem_nhds hIa_nhds)).1, mem_of_mem_nhds hW'_nhds⟩
      obtain ⟨ρ_w, hρ_w, hρ_w_sub⟩ := Metric.mem_nhds_iff.1
        (F_v.F.symm.continuous.continuousAt.preimage_mem_nhds
          (Filter.inter_mem (C.cap.isOpen.mem_nhds h0_cap.1)
            (by rw [F_v.F.symm_apply_eq.2 hFv'.2.1.symm]; exact hW'_nhds)))
      obtain ⟨Nv, hNv, hmv, himv⟩ := hFv'.2.2
      obtain ⟨Na, hNa, hma, hima⟩ := hFa'.2.2
      obtain ⟨dv₁, hdv₁, _, hcv₁, _, _⟩ := hpv.1
      obtain ⟨ρ_t, hρ_t, hρ_t_sub⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem hIa_nhds (Filter.inter_mem hNa
          (Filter.inter_mem (ht₁_nhds_map.preimage_mem_nhds hNv)
            (ht₁_nhds_map.preimage_mem_nhds (Icc_mem_nhds (by linarith : u₁ - dv₁ < u₁) (by linarith : u₁ < u₁ + dv₁))))))
      let δ₁ := min (δa / 2) (ρ_t / 2)
      have hδ₁ : 0 < δ₁ := lt_min (half_pos hδa) (half_pos hρ_t)
      have hIcc_δ₁ : Icc s (s + δ₁) ⊆ Ia ∩ Na := fun r hr =>
        have hmem := hρ_t_sub (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right (δa / 2) (ρ_t / 2)])
        ⟨hmem.1, hmem.2.1⟩
      have hre_hi : 0 < (F_v.F (v₁.pos (t₁ (s + δ₁)))).re := by
        have hmem := hρ_t_sub (show dist (s + δ₁) s < ρ_t by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ₁]; linarith [min_le_right (δa / 2) (ρ_t / 2)])
        have hlt := hmv (mem_of_mem_nhds hNv) hmem.2.2.1 (ht₁_s ▸ ht₁_mono (mem_of_mem_nhds hIa_nhds) hmem.1 (by linarith))
        rwa [hFv'.2.1, Complex.zero_re] at hlt
      let r₀ : ℝ := min ρ_w (F_v.F (v₁.pos (t₁ (s + δ₁)))).re
      have hr₀ : 0 < r₀ := lt_min hρ_w hre_hi
      let G : ℂ → ℂ := fun z => F_a.F (C.map (F_v.F.symm z))
      let L_G : ℂ → ℂ → ℝ := fun z w =>
        F_a.L (C.map (F_v.F.symm z)) (C.map (F_v.F.symm w)) +
        C.turn (F_v.F.symm z) (F_v.F.symm w) - F_v.L (F_v.F.symm z) (F_v.F.symm w)
      have hball_maps : MapsTo F_v.F.symm (Metric.ball 0 r₀) (points C.cap) := fun z hz =>
        (hρ_w_sub (Metric.ball_subset_ball (min_le_left _ _) hz)).1
      have hball_W : MapsTo F_v.F.symm (Metric.ball 0 r₀) W' := fun z hz =>
        (hρ_w_sub (Metric.ball_subset_ball (min_le_left _ _) hz)).2
      have hG0 : G 0 = 0 := by
        change F_a.F (C.map (F_v.F.symm 0)) = 0
        rw [F_v.F.symm_apply_eq.2 hFv'.2.1.symm, ← ht₁_s, (ht₁_pos s (mem_of_mem_nhds hIa_nhds)).2, hFa'.2.1]
      have hGc : ContinuousOn G (Metric.ball 0 r₀) :=
        F_a.F.continuous.comp_continuousOn (hC.2.1.continuousOn.comp F_v.F.symm.continuous.continuousOn hball_maps)
      have hGi : InjOn G (Metric.ball 0 r₀) := fun z₁ hz₁ z₂ hz₂ hze =>
        F_v.F.symm.injective (hC.2.2.1 (hball_maps hz₁) (hball_maps hz₂) (F_a.F.injective hze))
      have hGPL : PairLift (Metric.ball 0 r₀) G L_G :=
        pairLift_chart_comp hC.2.2.2.2.2.1 hC.2.1.continuousOn hC.2.2.1 hball_maps hFv'.1 hFa'.1
      have hG_pos : ∀ x ∈ Ioo (0 : ℝ) r₀, 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0 := fun x hx => by
        have hre_c : ContinuousOn (fun r => (F_v.F (v₁.pos (t₁ r))).re) (Icc s (s + δ₁)) :=
          Complex.continuous_re.comp_continuousOn (F_v.F.continuous.comp_continuousOn
            (hcv₁.comp (ht₁_cont.mono fun r hr => (hIcc_δ₁ hr).1) fun r hr =>
              (hρ_t_sub (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right (δa / 2) (ρ_t / 2)])).2.2.2))
        obtain ⟨r, hr, hreq⟩ := intermediate_value_Ioo (by linarith : s ≤ s + δ₁) hre_c
          ⟨by rw [ht₁_s, hFv'.2.1, Complex.zero_re]; exact hx.1, hx.2.trans_le (min_le_right _ _)⟩
        have hr_mem := hρ_t_sub (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right (δa / 2) (ρ_t / 2)])
        have hFv_eq : F_v.F (v₁.pos (t₁ r)) = (x : ℂ) := Complex.ext hreq (himv _ hr_mem.2.2.1)
        have hG_eq : G (x : ℂ) = F_a.F (a.pos r) := by
          change F_a.F (C.map (F_v.F.symm (x : ℂ))) = F_a.F (a.pos r)
          rw [← hFv_eq, F_v.F.symm_apply_apply, (ht₁_pos r hr_mem.1).2]
        rw [hG_eq]
        exact ⟨by have := hma (mem_of_mem_nhds hNa) hr_mem.2.1 hr.1; rwa [hFa'.2.1, Complex.zero_re] at this,
          hima r hr_mem.2.1⟩
      have hG_side : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
          (0 < z.im ↔ 0 < (G z).im) ∧ (z.im < 0 ↔ (G z).im < 0) := fun z hz => by
        have hsm := hW'_same (F_v.F.symm z) (hball_W hz)
        simpa [G] using hsm
      obtain ⟨K, hK_pos, hK_half⟩ := pairLift_halfArg_const hr₀ hG0 hGc hGi hGPL hG_pos hG_side
      -- Pointwise height comparison `F_a.height e b q ↔ F_v.height e v₂ (t₂ q)` near `t`!
      have hht' : ∀ᶠ q in 𝓝 t,
          (0 < F_v.height e v₂ (t₂ q) ↔ 0 < F_a.height e b q) ∧
          (0 ≤ F_v.height e v₂ (t₂ q) ↔ 0 ≤ F_a.height e b q) := by
        obtain ⟨dv₂, hdv₂, _, hcv₂, _, _⟩ := hpv.2
        have hca : ContinuousAt v₂.pos u₂ := hcv₂.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
        filter_upwards [(hca.tendsto.comp ht₂_nhds_map).eventually (hpv.2.2 ▸ hW'_nhds), hIb_nhds] with q hqW hqI
        have hsm := hW'_same _ hqW
        rw [(ht₂_pos q hqI).2] at hsm
        cases e <;> simp only [Flattening.height, Side.sign, neg_neg, one_mul, neg_one_mul]
        · exact ⟨hsm.1, by constructor <;> intro h <;> by_contra hlt <;> push_neg at hlt
            · exact not_lt.2 h (hsm.2.2 hlt)
            · exact not_lt.2 h (hsm.2.1 hlt)⟩
        · constructor
          · exact ⟨fun h => neg_pos.2 (hsm.2.1 (neg_pos.1 h)), fun h => neg_pos.2 (hsm.2.2 (neg_pos.1 h))⟩
          · constructor <;> intro h <;> by_contra hlt <;> push_neg at hlt
            · exact not_lt.2 h (neg_neg_of_pos (hsm.1.2 (neg_lt_zero.1 hlt)))
            · exact not_lt.2 h (neg_neg_of_pos (hsm.1.1 (neg_lt_zero.1 hlt)))
      -- First: `F_a.fromSide e b t ↔ F_v.fromSide e v₂ u₂`!
      have hfrom_iff : F_a.fromSide e b t ↔ F_v.fromSide e v₂ u₂ := by
        constructor
        · rintro ⟨hle, hfr⟩
          have hle_q : ∀ᶠ q in 𝓝[<] t, 0 ≤ F_v.height e v₂ (t₂ q) := by
            filter_upwards [hle, nhdsWithin_le_nhds hht'] with q h1 h2; exact h2.2.2 h1
          obtain ⟨ρ, hρ, hρq⟩ := Metric.eventually_nhdsWithin_iff.1 hle_q
          let δ' := min (δb / 2) (ρ / 2)
          have hδ' : 0 < δ' := lt_min (half_pos hδb) (half_pos hρ)
          have hlo : t₂ (t - δ') < u₂ := ht₂_t ▸ ht₂_mono (hIcc_Ib ⟨by linarith [min_le_left (δb / 2) (ρ / 2)], by linarith⟩) (mem_of_mem_nhds hIb_nhds) (by linarith)
          refine ⟨Filter.mem_of_superset (Ioo_mem_nhdsLT hlo) fun r hr => ?_, ?_⟩
          · obtain ⟨q, hq, rfl⟩ := intermediate_value_Ioo (by linarith : t - δ' ≤ t)
              (ht₂_cont.mono fun q hq => hIcc_Ib ⟨by linarith [hq.1, min_le_left (δb / 2) (ρ / 2)], by linarith [hq.2]⟩)
              ⟨hr.1, ht₂_t.symm ▸ hr.2⟩
            exact hρq (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right (δb / 2) (ρ / 2)]) hq.2
          · rw [Filter.frequently_iff]
            intro U hU
            obtain ⟨q, hqU, hqp⟩ := (hfr.and_eventually ((ht₂_lt.eventually hU).and (nhdsWithin_le_nhds hht'))).exists
            exact ⟨t₂ q, hqp.1, hqp.2.1.2 hqU⟩
        · rintro ⟨hle, hfr⟩
          refine ⟨?_, ?_⟩
          · filter_upwards [ht₂_lt.eventually hle, nhdsWithin_le_nhds hht'] with q h1 h2; exact h2.2.1 h1
          · rw [Filter.frequently_iff]
            intro U hU
            obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem hU (nhdsWithin_le_nhds hht'))
            let δ' := min (δb / 2) (ρ / 2)
            have hδ' : 0 < δ' := lt_min (half_pos hδb) (half_pos hρ)
            have hlo : t₂ (t - δ') < u₂ := ht₂_t ▸ ht₂_mono (hIcc_Ib ⟨by linarith [min_le_left (δb / 2) (ρ / 2)], by linarith⟩) (mem_of_mem_nhds hIb_nhds) (by linarith)
            obtain ⟨r, hrp, hrI⟩ := (hfr.and_eventually (Ioo_mem_nhdsLT hlo)).exists
            obtain ⟨q, hq, rfl⟩ := intermediate_value_Ioo (by linarith : t - δ' ≤ t)
              (ht₂_cont.mono fun q hq => hIcc_Ib ⟨by linarith [hq.1, min_le_left (δb / 2) (ρ / 2)], by linarith [hq.2]⟩)
              ⟨hrI.1, ht₂_t.symm ▸ hrI.2⟩
            have hq_mem := hρU ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right (δb / 2) (ρ / 2)], hq.2⟩
            exact ⟨q, hq_mem.1, hq_mem.2.1.1 hrp⟩
      -- Second: exact angle transport along `r ∈ 𝓝[>] s` and `q ∈ 𝓝[<] t` (when `0 ≤ F_a.height e b q`)!
      have hchi_pos : 0 < chi k := chi_pos_of_flowing hk
      have hper_eq : period k = fullTurn * chi k := by unfold period fullTurn; ring
      have hang_r : ∀ᶠ r in 𝓝[>] s,
          a.offset + chi k * F_a.angle a s r =
            v₁.offset + chi k * (F_v.angle v₁ u₁ (t₁ r) + (K : ℝ) * fullTurn) := by
        have hv_ball : ∀ᶠ r in 𝓝[>] s, F_v.F (v₁.pos (t₁ r)) ∈ Metric.ball 0 r₀ ∧
            (F_v.F (v₁.pos (t₁ r))).im = 0 ∧ 0 < (F_v.F (v₁.pos (t₁ r))).re := by
          have hca : ContinuousAt (fun r => F_v.F (v₁.pos (t₁ r))) s :=
            (F_v.F.continuous.continuousAt.comp (hcv₁.continuousAt (Icc_mem_nhds (by linarith) (by linarith)) |>.comp_of_eq ht₁_nhds_map ht₁_s))
          have h0 : F_v.F (v₁.pos (t₁ s)) = 0 := by rw [ht₁_s, hFv'.2.1]
          filter_upwards [(hca.tendsto.mono_left nhdsWithin_le_nhds).eventually (h0 ▸ Metric.ball_mem_nhds 0 hr₀),
            mem_nhdsWithin_of_mem_nhds (ht₁_nhds_map.preimage_mem_nhds hNv),
            mem_nhdsWithin_of_mem_nhds hIa_nhds, self_mem_nhdsWithin] with r hrb hrN hrI hsr
          have hlt := hmv (mem_of_mem_nhds hNv) hrN (ht₁_s ▸ ht₁_mono (mem_of_mem_nhds hIa_nhds) hrI hsr)
          rw [hFv'.2.1, Complex.zero_re] at hlt
          exact ⟨hrb, himv _ hrN, hlt⟩
        filter_upwards [hv_ball, mem_nhdsWithin_of_mem_nhds hIa_nhds, self_mem_nhdsWithin] with r ⟨hrb, hrim, hrre⟩ hrI hsr
        have hcar := ht₁_arg s (mem_of_mem_nhds hIa_nhds) r hrI hsr
        have hxe : F_v.F (v₁.pos (t₁ r)) = ((F_v.F (v₁.pos (t₁ r))).re : ℂ) := Complex.ext rfl hrim
        have hre_lt : (F_v.F (v₁.pos (t₁ r))).re < r₀ := by
          rw [Metric.mem_ball, dist_zero_right, hxe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrre] at hrb
          exact hrb
        have hLG := hK_pos (F_v.F (v₁.pos (t₁ r))).re ⟨hrre, hre_lt⟩
        rw [← hxe] at hLG
        have h0v : F_v.F.symm 0 = v₁.pos u₁ := F_v.F.symm_apply_eq.2 hFv'.2.1.symm
        dsimp only [L_G] at hLG
        rw [h0v, F_v.F.symm_apply_apply, ← ht₁_s, (ht₁_pos s (mem_of_mem_nhds hIa_nhds)).2,
          (ht₁_pos r hrI).2] at hLG
        rw [ht₁_s] at hcar hLG
        unfold Flattening.angle
        linarith [hcar, hLG]
      have hang_q : (∀ᶠ q in 𝓝[<] t, 0 ≤ F_a.height e b q) →
          ∀ᶠ q in 𝓝[<] t,
            b.offset + chi k * (F_a.angle b q t - Flattening.halfArg e (-F_a.F (b.pos q))) =
              v₂.offset + chi k * (F_v.angle v₂ (t₂ q) u₂ - Flattening.halfArg e (-F_v.F (v₂.pos (t₂ q))) +
                (K : ℝ) * fullTurn) := fun hle_a => by
        obtain ⟨dv₂, hdv₂, _, hcv₂, hiv₂, _⟩ := hpv.2
        have hca : ContinuousAt (fun q => F_v.F (v₂.pos (t₂ q))) t :=
          F_v.F.continuous.continuousAt.comp ((hcv₂.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).comp_of_eq ht₂_nhds_map ht₂_t)
        have h0 : F_v.F (v₂.pos (t₂ t)) = 0 := by rw [ht₂_t, ← hpv.2.2, hFv'.2.1]
        have hne_q : ∀ᶠ q in 𝓝[<] t, F_v.F (v₂.pos (t₂ q)) ≠ 0 := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (ht₂_nhds_map.preimage_mem_nhds (Icc_mem_nhds (by linarith : u₂ - dv₂ < u₂) (by linarith : u₂ < u₂ + dv₂))),
            mem_nhdsWithin_of_mem_nhds hIb_nhds, self_mem_nhdsWithin] with q hqdv hqI hqt hzero
          have hlt : t₂ q < u₂ := ht₂_t ▸ ht₂_mono hqI (mem_of_mem_nhds hIb_nhds) hqt
          have hpe : v₂.pos (t₂ q) = v₂.pos u₂ := F_v.F.injective (hzero.trans (hpv.2.2 ▸ hFv'.2.1).symm)
          exact hlt.ne (hiv₂ hqdv ⟨by linarith, by linarith⟩ hpe)
        filter_upwards [(hca.tendsto.mono_left nhdsWithin_le_nhds).eventually (h0 ▸ Metric.ball_mem_nhds 0 hr₀),
          hne_q, hle_a, nhdsWithin_le_nhds hht', mem_nhdsWithin_of_mem_nhds hIb_nhds, self_mem_nhdsWithin]
          with q hqb hqne hqle hqiff hqI hqt
        have hcar := ht₂_arg q hqI t (mem_of_mem_nhds hIb_nhds) hqt
        have hqv_le : 0 ≤ -e.sign * (F_v.F (v₂.pos (t₂ q))).im := hqiff.2.2 hqle
        have hLG := hK_half e (F_v.F (v₂.pos (t₂ q))) hqb hqne hqv_le
        have h0v : F_v.F.symm 0 = v₂.pos u₂ := F_v.F.symm_apply_eq.2 (hpv.2.2 ▸ hFv'.2.1).symm
        dsimp only [G, L_G] at hLG
        rw [h0v, F_v.F.symm_apply_apply, ← ht₂_t, (ht₂_pos t (mem_of_mem_nhds hIb_nhds)).2,
          (ht₂_pos q hqI).2] at hLG
        rw [ht₂_t] at hcar hLG
        -- Use symmetry of `PairLift` (`L x y = L y x`) on `F_a.L`, `C.turn`, `F_v.L`!
        have hsym_a : F_a.L (b.pos t) (b.pos q) = F_a.L (b.pos q) (b.pos t) :=
          (hFa'.1.2 (b.pos t) (mem_univ _) (b.pos q) (mem_univ _) (by
            intro he; apply hqne
            have hpe : v₂.pos (t₂ q) = v₂.pos u₂ :=
              hC.2.2.1 (ht₂_pos q hqI).1 (ht₂_t ▸ (ht₂_pos t (mem_of_mem_nhds hIb_nhds)).1)
                ((ht₂_pos q hqI).2.trans (he.symm.trans (ht₂_pos t (mem_of_mem_nhds hIb_nhds)).2.symm))
            rw [hpe, ← hpv.2.2, hFv'.2.1])).2
        have hsym_c : C.turn (v₂.pos u₂) (v₂.pos (t₂ q)) = C.turn (v₂.pos (t₂ q)) (v₂.pos u₂) :=
          (hC.2.2.2.2.2.1.2 (v₂.pos u₂) (ht₂_t ▸ (ht₂_pos t (mem_of_mem_nhds hIb_nhds)).1)
            (v₂.pos (t₂ q)) (ht₂_pos q hqI).1 (fun he => hqne (by rw [← he, ← hpv.2.2, hFv'.2.1]))).2
        have hsym_v : F_v.L (v₂.pos u₂) (v₂.pos (t₂ q)) = F_v.L (v₂.pos (t₂ q)) (v₂.pos u₂) :=
          (hFv'.1.2 (v₂.pos u₂) (mem_univ _) (v₂.pos (t₂ q)) (mem_univ _)
            (fun he => hqne (by rw [← he, ← hpv.2.2, hFv'.2.1]))).2
        rw [hsym_a, hsym_c, hsym_v] at hLG
        unfold Flattening.angle
        linarith [hcar, hLG]
      -- Clean branch integer extraction from `a.localArc s` and `b.localArc t`:
      constructor
      · rintro ⟨hfr_a, m_a, n_a, ⟨hbr_a1, hbr_a2⟩, hd_a⟩
        have hfr_v : F_v.fromSide e v₂ u₂ := hfrom_iff.1 hfr_a
        -- Extract `m_v : ℤ` from `hbr_a1` + `hang_r` + `hpv.1.2.2.2` (`liftedSecants`)!
        have hm_v_ev : ∀ᶠ r in 𝓝[>] s,
            F_v.angle v₁ u₁ (t₁ r) = (a.offset - v₁.offset) / chi k + ((m_a - K : ℤ) : ℝ) * fullTurn := by
          filter_upwards [hbr_a1, hang_r] with r h1 h2
          rw [h1] at h2
          push_cast; field_simp [hchi_pos.ne']; linarith
        set c_m : ℝ := (a.offset - v₁.offset) / chi k + ((m_a - K : ℤ) : ℝ) * fullTurn
        have hc_m_int : ∃ m_v : ℤ, c_m = fullTurn * (m_v : ℝ) := by
          obtain ⟨dv₁', hdv₁', _, _, _, hsec₁⟩ := hpv.1
          obtain ⟨r, hr_eq, hrN, hrI, hsr, hr_dv⟩ :=
            (hm_v_ev.and ((mem_nhdsWithin_of_mem_nhds (ht₁_nhds_map.preimage_mem_nhds hNv)).and
              ((mem_nhdsWithin_of_mem_nhds hIa_nhds).and (self_mem_nhdsWithin.and
                (mem_nhdsWithin_of_mem_nhds (ht₁_nhds_map.preimage_mem_nhds (Icc_mem_nhds (by linarith : u₁ - dv₁' < u₁) (by linarith : u₁ < u₁ + dv₁')))))))).exists
          have hlt : u₁ < t₁ r := ht₁_s ▸ ht₁_mono (mem_of_mem_nhds hIa_nhds) hrI hsr
          have hre_pos : 0 < (F_v.F (v₁.pos (t₁ r))).re := by
            have := hmv (mem_of_mem_nhds hNv) hrN hlt; rwa [hFv'.2.1, Complex.zero_re] at this
          have hne_pos : v₁.pos (t₁ r) ≠ v₁.pos u₁ := fun he => hre_pos.ne' (by rw [he, hFv'.2.1, Complex.zero_re])
          have harg_sec : ArgOf (v₁.arg u₁ (t₁ r)) (v₁.pos (t₁ r) - v₁.pos u₁) :=
            hsec₁.2 u₁ ⟨by linarith, by linarith⟩ (t₁ r) hr_dv hlt
          have harg_F : ArgOf (F_v.L (v₁.pos u₁) (v₁.pos (t₁ r)))
              ((F_v.F (v₁.pos (t₁ r)) - F_v.F (v₁.pos u₁)) / (v₁.pos (t₁ r) - v₁.pos u₁)) :=
            (hFv'.1.2 _ (mem_univ _) _ (mem_univ _) hne_pos.symm).1
          have harg_ang : ArgOf c_m (F_v.F (v₁.pos (t₁ r))) := by
            have hmul := N27_2.arg_mul harg_sec harg_F
            rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne_pos), hFv'.2.1, sub_zero] at hmul
            rwa [← hr_eq]
          have hGe : F_v.F (v₁.pos (t₁ r)) = ((F_v.F (v₁.pos (t₁ r))).re : ℂ) := Complex.ext rfl (himv _ hrN)
          have hcis1 : cis c_m = 1 := by
            have h1 := harg_ang.2
            rw [hGe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos] at h1
            have hne : ((F_v.F (v₁.pos (t₁ r))).re : ℂ) ≠ 0 := by exact_mod_cast hre_pos.ne'
            exact mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)
          obtain ⟨m_v, hm_v⟩ := Complex.exp_eq_one_iff.1 (by simpa [cis] using hcis1)
          refine ⟨m_v, ?_⟩
          have hIm := congrArg Complex.im hm_v
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_mul, Complex.ofReal_ofNat] at hIm
          unfold fullTurn; linarith
        obtain ⟨m_v, hm_v⟩ := hc_m_int
        have hn_v_ev : ∀ᶠ q in 𝓝[<] t,
            F_v.angle v₂ (t₂ q) u₂ - Flattening.halfArg e (-F_v.F (v₂.pos (t₂ q))) =
              (b.offset - v₂.offset) / chi k + ((n_a - K : ℤ) : ℝ) * fullTurn := by
          filter_upwards [hbr_a2, hang_q hfr_a.1] with q h1 h2
          rw [h1, add_sub_cancel_left] at h2
          push_cast; field_simp [hchi_pos.ne']; linarith
        set c_n : ℝ := (b.offset - v₂.offset) / chi k + ((n_a - K : ℤ) : ℝ) * fullTurn
        have hc_n_int : ∃ n_v : ℤ, c_n = fullTurn * (n_v : ℝ) := by
          obtain ⟨dv₂', hdv₂', _, _, hiv₂', hsec₂⟩ := hpv.2
          obtain ⟨q, hq_eq, hqle, hqI, hqt, hq_dv⟩ :=
            (hn_v_ev.and ((ht₂_lt.eventually hfr_v.1).and
              ((mem_nhdsWithin_of_mem_nhds hIb_nhds).and (self_mem_nhdsWithin.and
                (mem_nhdsWithin_of_mem_nhds (ht₂_nhds_map.preimage_mem_nhds (Icc_mem_nhds (by linarith : u₂ - dv₂' < u₂) (by linarith : u₂ < u₂ + dv₂')))))))).exists
          have hlt : t₂ q < u₂ := ht₂_t ▸ ht₂_mono hqI (mem_of_mem_nhds hIb_nhds) hqt
          have hne_pos : v₂.pos u₂ ≠ v₂.pos (t₂ q) := hiv₂'.ne ⟨by linarith, by linarith⟩ hq_dv hlt.ne'
          have harg_sec : ArgOf (v₂.arg (t₂ q) u₂) (v₂.pos u₂ - v₂.pos (t₂ q)) :=
            hsec₂.2 (t₂ q) hq_dv u₂ ⟨by linarith, by linarith⟩ hlt
          have harg_F : ArgOf (F_v.L (v₂.pos (t₂ q)) (v₂.pos u₂))
              ((F_v.F (v₂.pos u₂) - F_v.F (v₂.pos (t₂ q))) / (v₂.pos u₂ - v₂.pos (t₂ q))) :=
            (hFv'.1.2 _ (mem_univ _) _ (mem_univ _) hne_pos.symm).1
          have harg_ang : ArgOf (F_v.angle v₂ (t₂ q) u₂) (-F_v.F (v₂.pos (t₂ q))) := by
            have hmul := N27_2.arg_mul harg_sec harg_F
            rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne_pos), ← hpv.2.2, hFv'.2.1, zero_sub] at hmul
            exact hmul
          have hne_Fv : -F_v.F (v₂.pos (t₂ q)) ≠ 0 := neg_ne_zero.2 (by
            intro hz; exact hne_pos (F_v.F.injective ((hpv.2.2 ▸ hFv'.2.1).trans hz.symm)))
          have harg_half := argOf_halfArg (e := e) hne_Fv (by simpa [Flattening.height] using hqle)
          have hcis1 : cis c_n = 1 := by
            have hq : cis (F_v.angle v₂ (t₂ q) u₂) = cis (Flattening.halfArg e (-F_v.F (v₂.pos (t₂ q)))) := by
              have hn : (‖-F_v.F (v₂.pos (t₂ q))‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne_Fv).ne'
              exact mul_left_cancel₀ hn (harg_ang.2.symm.trans harg_half.2)
            rw [← hq_eq]
            simp only [cis, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hq, div_self (Complex.exp_ne_zero _)]
          obtain ⟨n_v, hn_v⟩ := Complex.exp_eq_one_iff.1 (by simpa [cis] using hcis1)
          refine ⟨n_v, ?_⟩
          have hIm := congrArg Complex.im hn_v
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_mul, Complex.ofReal_ofNat] at hIm
          unfold fullTurn; linarith
        obtain ⟨n_v, hn_v⟩ := hc_n_int
        -- Push `hm_v_ev` and `hn_v_ev` from `𝓝[>] s` / `𝓝[<] t` to `𝓝[>] u₁` / `𝓝[<] u₂` via IVT!
        have hbr_v1 : ∀ᶠ r in 𝓝[>] u₁, F_v.angle v₁ u₁ r = fullTurn * (m_v : ℝ) := by
          obtain ⟨ρ, hρ, hρr⟩ := Metric.eventually_nhdsWithin_iff.1 hm_v_ev
          let δ' := min (δa / 2) (ρ / 2)
          have hδ' : 0 < δ' := lt_min (half_pos hδa) (half_pos hρ)
          have hhi : u₁ < t₁ (s + δ') := ht₁_s ▸ ht₁_mono (mem_of_mem_nhds hIa_nhds) (hIcc_Ia ⟨by linarith, by linarith [min_le_left (δa / 2) (ρ / 2)]⟩) (by linarith)
          refine Filter.mem_of_superset (Ioo_mem_nhdsGT hhi) fun r hr => ?_
          obtain ⟨q, hq, rfl⟩ := intermediate_value_Ioo (by linarith : s ≤ s + δ')
            (ht₁_cont.mono fun q hq => hIcc_Ia ⟨by linarith [hq.1], by linarith [hq.2, min_le_left (δa / 2) (ρ / 2)]⟩)
            ⟨ht₁_s.symm ▸ hr.1, hr.2⟩
          rw [hρr (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right (δa / 2) (ρ / 2)]) hq.1, hm_v]
        have hbr_v2 : ∀ᶠ r in 𝓝[<] u₂, F_v.angle v₂ r u₂ = Flattening.halfArg e (-F_v.F (v₂.pos r)) + fullTurn * (n_v : ℝ) := by
          obtain ⟨ρ, hρ, hρq⟩ := Metric.eventually_nhdsWithin_iff.1 hn_v_ev
          let δ' := min (δb / 2) (ρ / 2)
          have hδ' : 0 < δ' := lt_min (half_pos hδb) (half_pos hρ)
          have hlo : t₂ (t - δ') < u₂ := ht₂_t ▸ ht₂_mono (hIcc_Ib ⟨by linarith [min_le_left (δb / 2) (ρ / 2)], by linarith⟩) (mem_of_mem_nhds hIb_nhds) (by linarith)
          refine Filter.mem_of_superset (Ioo_mem_nhdsLT hlo) fun r hr => ?_
          obtain ⟨q, hq, rfl⟩ := intermediate_value_Ioo (by linarith : t - δ' ≤ t)
            (ht₂_cont.mono fun q hq => hIcc_Ib ⟨by linarith [hq.1, min_le_left (δb / 2) (ρ / 2)], by linarith [hq.2]⟩)
            ⟨hr.1, ht₂_t.symm ▸ hr.2⟩
          have h1 := hρq (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_right (δb / 2) (ρ / 2)]) hq.2
          rw [hn_v] at h1; linarith
        refine ⟨hfr_v, m_v, n_v, ⟨hbr_v1, hbr_v2⟩, ?_⟩
        -- Exact algebra: `d = b.offset - a.offset + (n_a - m_a) * period k = v₂.offset - v₁.offset + (n_v - m_v) * period k`!
        have hm_eq : a.offset + (m_a : ℝ) * period k = v₁.offset + ((m_v : ℝ) + (K : ℝ)) * period k := by
          have : c_m = fullTurn * (m_v : ℝ) := hm_v
          dsimp only [c_m] at this
          have hmul := congrArg (· * chi k) this
          rw [add_mul, div_mul_cancel₀ _ hchi_pos.ne'] at hmul
          rw [hper_eq]; push_cast at hmul ⊢; linarith
        have hn_eq : b.offset + (n_a : ℝ) * period k = v₂.offset + ((n_v : ℝ) + (K : ℝ)) * period k := by
          have : c_n = fullTurn * (n_v : ℝ) := hn_v
          dsimp only [c_n] at this
          have hmul := congrArg (· * chi k) this
          rw [add_mul, div_mul_cancel₀ _ hchi_pos.ne'] at hmul
          rw [hper_eq]; push_cast at hmul ⊢; linarith
        rw [hd_a]; push_cast; linarith
      · -- Reverse direction (`v₁, v₂ → a, b`): identical!
        rintro ⟨hfr_v, m_v, n_v, ⟨hbr_v1, hbr_v2⟩, hd_v⟩
        have hfr_a : F_a.fromSide e b t := hfrom_iff.2 hfr_v
        have hm_a_ev : ∀ᶠ r in 𝓝[>] s,
            F_a.angle a s r = (v₁.offset - a.offset) / chi k + ((m_v + K : ℤ) : ℝ) * fullTurn := by
          filter_upwards [ht₁_gt.eventually hbr_v1, hang_r] with r h1 h2
          rw [h1] at h2
          push_cast; field_simp [hchi_pos.ne']; linarith
        set c_m : ℝ := (v₁.offset - a.offset) / chi k + ((m_v + K : ℤ) : ℝ) * fullTurn
        have hc_m_int : ∃ m_a : ℤ, c_m = fullTurn * (m_a : ℝ) := by
          obtain ⟨da', hda', _, _, _, hsec₁⟩ := hpa.1
          obtain ⟨r, hr_eq, hrN, hsr, hr_da⟩ :=
            (hm_a_ev.and ((mem_nhdsWithin_of_mem_nhds hNa).and (self_mem_nhdsWithin.and
              (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith : s - da' < s) (by linarith : s < s + da')))))).exists
          have hre_pos : 0 < (F_a.F (a.pos r)).re := by
            have := hma (mem_of_mem_nhds hNa) hrN hsr; rwa [hFa'.2.1, Complex.zero_re] at this
          have hne_pos : a.pos r ≠ a.pos s := fun he => hre_pos.ne' (by rw [he, hFa'.2.1, Complex.zero_re])
          have harg_sec : ArgOf (a.arg s r) (a.pos r - a.pos s) := hsec₁.2 s ⟨by linarith, by linarith⟩ r hr_da hsr
          have harg_F : ArgOf (F_a.L (a.pos s) (a.pos r)) ((F_a.F (a.pos r) - F_a.F (a.pos s)) / (a.pos r - a.pos s)) :=
            (hFa'.1.2 _ (mem_univ _) _ (mem_univ _) hne_pos.symm).1
          have harg_ang : ArgOf c_m (F_a.F (a.pos r)) := by
            have hmul := N27_2.arg_mul harg_sec harg_F
            rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne_pos), hFa'.2.1, sub_zero] at hmul
            rwa [← hr_eq]
          have hGe : F_a.F (a.pos r) = ((F_a.F (a.pos r)).re : ℂ) := Complex.ext rfl (hima _ hrN)
          have hcis1 : cis c_m = 1 := by
            have h1 := harg_ang.2
            rw [hGe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos] at h1
            have hne : ((F_a.F (a.pos r)).re : ℂ) ≠ 0 := by exact_mod_cast hre_pos.ne'
            exact mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)
          obtain ⟨m_a, hm_a⟩ := Complex.exp_eq_one_iff.1 (by simpa [cis] using hcis1)
          refine ⟨m_a, ?_⟩
          have hIm := congrArg Complex.im hm_a
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_mul, Complex.ofReal_ofNat] at hIm
          unfold fullTurn; linarith
        obtain ⟨m_a, hm_a⟩ := hc_m_int
        have hn_a_ev : ∀ᶠ q in 𝓝[<] t,
            F_a.angle b q t - Flattening.halfArg e (-F_a.F (b.pos q)) =
              (v₂.offset - b.offset) / chi k + ((n_v + K : ℤ) : ℝ) * fullTurn := by
          filter_upwards [ht₂_lt.eventually hbr_v2, hang_q hfr_a.1] with q h1 h2
          rw [h1, add_sub_cancel_left] at h2
          push_cast; field_simp [hchi_pos.ne']; linarith
        set c_n : ℝ := (v₂.offset - b.offset) / chi k + ((n_v + K : ℤ) : ℝ) * fullTurn
        have hc_n_int : ∃ n_a : ℤ, c_n = fullTurn * (n_a : ℝ) := by
          obtain ⟨db', hdb', _, _, hib', hsec₂⟩ := hpa.2
          obtain ⟨q, hq_eq, hqle, hqt, hq_db⟩ :=
            (hn_a_ev.and (hfr_a.1.and (self_mem_nhdsWithin.and
              (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith : t - db' < t) (by linarith : t < t + db')))))).exists
          have hne_pos : b.pos t ≠ b.pos q := hib'.ne ⟨by linarith, by linarith⟩ hq_db hqt.ne'
          have harg_sec : ArgOf (b.arg q t) (b.pos t - b.pos q) := hsec₂.2 q hq_db t ⟨by linarith, by linarith⟩ hqt
          have harg_F : ArgOf (F_a.L (b.pos q) (b.pos t)) ((F_a.F (b.pos t) - F_a.F (b.pos q)) / (b.pos t - b.pos q)) :=
            (hFa'.1.2 _ (mem_univ _) _ (mem_univ _) hne_pos.symm).1
          have harg_ang : ArgOf (F_a.angle b q t) (-F_a.F (b.pos q)) := by
            have hmul := N27_2.arg_mul harg_sec harg_F
            rw [mul_div_cancel₀ _ (sub_ne_zero.2 hne_pos), ← hpa.2.2, hFa'.2.1, zero_sub] at hmul
            exact hmul
          have hne_Fa : -F_a.F (b.pos q) ≠ 0 := neg_ne_zero.2 (by
            intro hz; exact hne_pos (F_a.F.injective ((hpa.2.2 ▸ hFa'.2.1).trans hz.symm)))
          have harg_half := argOf_halfArg (e := e) hne_Fa (by simpa [Flattening.height] using hqle)
          have hcis1 : cis c_n = 1 := by
            have hq : cis (F_a.angle b q t) = cis (Flattening.halfArg e (-F_a.F (b.pos q))) := by
              have hn : (‖-F_a.F (b.pos q)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hne_Fa).ne'
              exact mul_left_cancel₀ hn (harg_ang.2.symm.trans harg_half.2)
            rw [← hq_eq]
            simp only [cis, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hq, div_self (Complex.exp_ne_zero _)]
          obtain ⟨n_a, hn_a⟩ := Complex.exp_eq_one_iff.1 (by simpa [cis] using hcis1)
          refine ⟨n_a, ?_⟩
          have hIm := congrArg Complex.im hn_a
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
            Complex.ofReal_mul, Complex.ofReal_ofNat] at hIm
          unfold fullTurn; linarith
        obtain ⟨n_a, hn_a⟩ := hc_n_int
        refine ⟨hfr_a, m_a, n_a,
          ⟨hm_a_ev.mono fun r hr => hr.trans hm_a,
           hn_a_ev.mono fun q hq => by rw [hn_a] at hq; linarith⟩, ?_⟩
        have hm_eq : v₁.offset + ((m_v : ℝ) + (K : ℝ)) * period k = a.offset + (m_a : ℝ) * period k := by
          have : c_m = fullTurn * (m_a : ℝ) := hm_a
          dsimp only [c_m] at this
          have hmul := congrArg (· * chi k) this
          rw [add_mul, div_mul_cancel₀ _ hchi_pos.ne'] at hmul
          rw [hper_eq]; push_cast at hmul ⊢; linarith
        have hn_eq : v₂.offset + ((n_v : ℝ) + (K : ℝ)) * period k = b.offset + (n_a : ℝ) * period k := by
          have : c_n = fullTurn * (n_a : ℝ) := hn_a
          dsimp only [c_n] at this
          have hmul := congrArg (· * chi k) this
          rw [add_mul, div_mul_cancel₀ _ hchi_pos.ne'] at hmul
          rw [hper_eq]; push_cast at hmul ⊢; linarith
        rw [hd_v]; push_cast; linarith
    constructor
    · rintro ⟨_, F_a, hFa', hfr_a, hgap_a⟩
      exact ⟨hpv, Fv, hFv, (hcomp_iff F_a Fv hFa' hFv).1 ⟨hfr_a, hgap_a⟩⟩
    · rintro ⟨_, F_v, hFv', hfr_v, hgap_v⟩
      exact ⟨hpa, Fa, hFa, (hcomp_iff Fa F_v hFa hFv').2 ⟨hfr_v, hgap_v⟩⟩
  -- Assemble ALL SIX equivalences, including `a.rule b k s t ↔ v₁.rule v₂ k u₁ u₂`!
  have hrule_iff : a.rule b k s t ↔ v₁.rule v₂ k u₁ u₂ := by
    unfold Passage.rule
    constructor
    · rintro ⟨⟨e, d, hs⟩, hall, hcr⟩
      refine ⟨⟨e, d, (hsigned_iff e d).1 hs⟩, fun e' d' hs' => ?_, fun e' hc' => ?_⟩
      · have h := hall e' d' ((hsigned_iff e' d').2 hs')
        exact ⟨h.1, raises_of_signed hs',
          h.2.2.1.trans (hcrosses_iff e'),
          h.2.2.2.1.trans hmatchedOut_iff,
          h.2.2.2.2.trans (and_congr (honSide_iff e') hnoCommon_iff)⟩
      · obtain ⟨d', hs', hd'⟩ := hcr e' ((hcrosses_iff e').2 hc')
        exact ⟨d', (hsigned_iff e' d').1 hs', hd'⟩
    · rintro ⟨⟨e, d, hs⟩, hall, hcr⟩
      refine ⟨⟨e, d, (hsigned_iff e d).2 hs⟩, fun e' d' hs' => ?_, fun e' hc' => ?_⟩
      · have h := hall e' d' ((hsigned_iff e' d').1 hs')
        exact ⟨h.1, raises_of_signed hs',
          h.2.2.1.trans (hcrosses_iff e').symm,
          h.2.2.2.1.trans hmatchedOut_iff.symm,
          h.2.2.2.2.trans (and_congr (honSide_iff e').symm hnoCommon_iff.symm)⟩
      · obtain ⟨d', hs', hd'⟩ := hcr e' ((hcrosses_iff e').1 hc')
        exact ⟨d', (hsigned_iff e' d').2 hs', hd'⟩
  exact ⟨honSide_iff, hcrosses_iff, hnoCommon_iff, hmatchedOut_iff, hsigned_iff, hrule_iff⟩

/-- **Conformal `GateChart` local transport for arbitrary `pairedAt` (no `firstAt` required!)**
(exact wrapper of `gateChart_carries_local_iff_core` for `C.good O` and `C.carries`). -/
theorem gateChart_carries_local_iff {O : Window} {C : GateChart} {k : ℝ}
    {a b v₁ v₂ : Passage} {s t u₁ u₂ : ℝ}
    (hk : flowing k) (hC : C.good O)
    (h1 : C.carries k a s v₁ u₁) (h2 : C.carries k b t v₂ u₂)
    (hpa : a.pairedAt b s t) (hpv : v₁.pairedAt v₂ u₁ u₂)
    (ha_Icc : ∀ x ∈ a.I, ∀ y ∈ a.I, Icc x y ⊆ a.I) (ha_cont : ContinuousOn a.pos a.I)
    (hb_Icc : ∀ x ∈ b.I, ∀ y ∈ b.I, Icc x y ⊆ b.I) (hb_cont : ContinuousOn b.pos b.I)
    (hv₁_Icc : ∀ x ∈ v₁.I, ∀ y ∈ v₁.I, Icc x y ⊆ v₁.I) (hv₁_cont : ContinuousOn v₁.pos v₁.I)
    (hv₂_Icc : ∀ x ∈ v₂.I, ∀ y ∈ v₂.I, Icc x y ⊆ v₂.I) (hv₂_cont : ContinuousOn v₂.pos v₂.I) :
    (∀ e, a.onSide b s t e ↔ v₁.onSide v₂ u₁ u₂ e) ∧
    (∀ e, a.crossesAt b s t e ↔ v₁.crossesAt v₂ u₁ u₂ e) ∧
    (a.noCommonNear b s t ↔ v₁.noCommonNear v₂ u₁ u₂) ∧
    (a.matchedOut b k s t ↔ v₁.matchedOut v₂ k u₁ u₂) ∧
    (∀ e d, a.signed b k s t e d ↔ v₁.signed v₂ k u₁ u₂ e d) ∧
    (a.rule b k s t ↔ v₁.rule v₂ k u₁ u₂) :=
  gateChart_carries_local_iff_core hk hC.2 h1.2 h2.2 hpa hpv
    ha_Icc ha_cont hb_Icc hb_cont hv₁_Icc hv₁_cont hv₂_Icc hv₂_cont

/-- Convenience wrapper of `gateChart_carries_local_iff` for any `a.freshAt b s t`
(later fresh visits as well as first contacts, matching Lead 27.5 / Q016). -/
theorem gateChart_carries_freshAt_iff {O : Window} {C : GateChart} {k : ℝ}
    {a b v₁ v₂ : Passage} {s t u₁ u₂ : ℝ}
    (hk : flowing k) (hC : C.good O)
    (h1 : C.carries k a s v₁ u₁) (h2 : C.carries k b t v₂ u₂)
    (hfr : a.freshAt b s t) (hpv : v₁.pairedAt v₂ u₁ u₂)
    (ha_Icc : ∀ x ∈ a.I, ∀ y ∈ a.I, Icc x y ⊆ a.I) (ha_cont : ContinuousOn a.pos a.I)
    (hb_Icc : ∀ x ∈ b.I, ∀ y ∈ b.I, Icc x y ⊆ b.I) (hb_cont : ContinuousOn b.pos b.I)
    (hv₁_Icc : ∀ x ∈ v₁.I, ∀ y ∈ v₁.I, Icc x y ⊆ v₁.I) (hv₁_cont : ContinuousOn v₁.pos v₁.I)
    (hv₂_Icc : ∀ x ∈ v₂.I, ∀ y ∈ v₂.I, Icc x y ⊆ v₂.I) (hv₂_cont : ContinuousOn v₂.pos v₂.I) :
    (∀ e, a.onSide b s t e ↔ v₁.onSide v₂ u₁ u₂ e) ∧
    (∀ e, a.crossesAt b s t e ↔ v₁.crossesAt v₂ u₁ u₂ e) ∧
    (a.noCommonNear b s t ↔ v₁.noCommonNear v₂ u₁ u₂) ∧
    (a.matchedOut b k s t ↔ v₁.matchedOut v₂ k u₁ u₂) ∧
    (∀ e d, a.signed b k s t e d ↔ v₁.signed v₂ k u₁ u₂ e d) ∧
    (a.rule b k s t ↔ v₁.rule v₂ k u₁ u₂) :=
  gateChart_carries_local_iff hk hC h1 h2 ⟨hfr.1.1, hfr.2.1.1, hfr.2.2⟩ hpv
    ha_Icc ha_cont hb_Icc hb_cont hv₁_Icc hv₁_cont hv₂_Icc hv₂_cont

/-- **Conformal `GateChart` transport of `rule` at a `firstAt` contact** (preserved exact wrapper!). -/
theorem gateChart_carries_rule {O : Window} {C : GateChart} {k : ℝ}
    {a b v₁ v₂ : Passage} {T s t u₁ u₂ : ℝ}
    (hk : flowing k) (hC : C.good O)
    (h1 : C.carries k a s v₁ u₁) (h2 : C.carries k b t v₂ u₂)
    (hfa : a.firstAt b T s t) (hpv : v₁.pairedAt v₂ u₁ u₂)
    (ha_down : ∀ x ∈ a.I, Iic x ⊆ a.I) (ha_cont : ContinuousOn a.pos a.I)
    (hb_down : ∀ y ∈ b.I, Iic y ⊆ b.I) (hb_cont : ContinuousOn b.pos b.I)
    (hv₁_Icc : ∀ x ∈ v₁.I, ∀ y ∈ v₁.I, Icc x y ⊆ v₁.I) (hv₁_cont : ContinuousOn v₁.pos v₁.I)
    (hv₂_Icc : ∀ x ∈ v₂.I, ∀ y ∈ v₂.I, Icc x y ⊆ v₂.I) (hv₂_cont : ContinuousOn v₂.pos v₂.I)
    (hrule_v : v₁.rule v₂ k u₁ u₂) :
    a.rule b k s t :=
  ((gateChart_carries_local_iff hk hC h1 h2 ⟨hfa.2.2.1.1, hfa.2.2.2.1.1, hfa.2.2.2.2.1⟩ hpv
    (fun _ _ y hy _ hr => ha_down y hy hr.2) ha_cont
    (fun _ _ y hy _ hr => hb_down y hy hr.2) hb_cont
    hv₁_Icc hv₁_cont hv₂_Icc hv₂_cont).2.2.2.2.2).2 hrule_v

end IGBlueprint.Lib.N27_3
