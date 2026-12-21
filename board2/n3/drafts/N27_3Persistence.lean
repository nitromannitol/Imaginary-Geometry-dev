import IGBlueprint.Lib.N27_3BallChart
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N4_6BoundaryCode
import IGBlueprint.Lib.N4_6TurnGraph
import IGBlueprint.Lib.N4_6FlaredChoice
import IGBlueprint.Lib.N21_3CenterChart

/-!
# Node 27.3 — Persistence via Shared Ball-Slit Charts & Universal Turn Graphs (`N27_3Persistence`)

Strict standard-only helper module (zero `sorry`s) implementing the persistence
analytic & geometric bridge for Node 27.3 (`freshAt → matchedIn → matchedOut`):

1. `flow_seed_params` & `flow_opening_strength`: exact identities for `p = .flow k 0 0`:
   `p.ρ = 2 - k`, `p.r = period k`, `p.A = 0`, `p.a = 2 * chi k`, `p.b = 0`, and
   `(CircleWord.reciprocal w v (2 - k)).strength k = 2 * chi k`.
2. `opening_correction_sub_chartTerm_lift`: exact algebraic cancellation of
   `o.correction k 0 w - e.chartTerm (.flow k 0 0) s (localCoord (e.inv s) (o.f w))`
   to `-chi k * α_g w + m * period k` on any connected open `U ⊆ hCap (2 * o.R)` for
   any continuous derivative lift `α_g` of `w ↦ localCoord (e.inv s) (o.f w)`.
3. `opening_word_matches_turnLaunch`: whenever an `Opening o` has `o.a = CircleWord.reciprocal w₀ v₀ (2 - k)`
   and a valid `Launch A` on `N` (`A.word = o.word`) keeps `|A.wall x| < |o.location 0|` on
   `Ioo N.outer.l N.outer.r` with `A.arg → n * 2π`, `(turnLaunch .bare n).matchesOn N k A` holds!
4. `ae_turnGraph_of_opening_reference`: pushes `N4_6TurnGraph.exists_turn_graph` down
   through `o.reference k`, showing that ONE SINGLE fixed measurable function
   `G_{N, n} : Fld N.middle.inside → Curve` recovers `A.segment N c` from
   `coordField N.middle.inside (localCoord A.embed) A.arg (chi k) h` for `o.reference k`-a.e. `(c, h)`.
5. `sameOut_of_equal_prefix_curves` & `matchedOut_of_equal_turnGraph_segments`:
   if two locally simple passages `a, b` with `a.matchedIn b k s t` produce equal stopped
   future curves past `(s, t)` (from `G_{N, n}(F₀) = G_{N, n}(F₁)`), then `a.sameOut b s t`
   and `a.matchedOut b k s t` hold!
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib N4_6 N4_6TurnGraph N4_6FieldCompose

/-! ## Section 1: Exact `Seed.flow k 0 0` parameter and `chartTerm` cancellation -/

/-- Exact parameter identities for an ordinary flow seed `p = Seed.flow k 0 0` (`hk : flowing k`). -/
theorem flow_seed_params {k : ℝ} (hk : flowing k) :
    let p : Seed := .flow k 0 0
    p.q = k ∧ p.ρ = 2 - k ∧ p.b = 0 ∧ p.σ = chi k ∧ p.r = period k ∧
      p.A = 0 ∧ p.a = 2 * chi k := by
  have hk0 : 0 < k := hk.1
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsq_ne : Real.sqrt k ≠ 0 := hsq.ne'
  have hsq2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have hpi : (2 * π) ≠ 0 := by positivity
  have hlam : lam k = π / Real.sqrt k := rfl
  have hchi : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl
  have hρ : (Seed.flow k 0 0).ρ = 2 - k := by simp [Seed.flow]
  have hr : (Seed.flow k 0 0).r = period k := by
    unfold Seed.r period fullTurn
    rw [hρ, show (Seed.flow k 0 0).q = k from rfl, hlam, hchi]
    field_simp [hsq_ne]
    nlinarith [hsq2]
  have hA : (Seed.flow k 0 0).A = 0 := by
    unfold Seed.A Seed.σ
    rw [hr, show (Seed.flow k 0 0).q = k from rfl, period]
    field_simp [hpi]
    ring
  have ha : (Seed.flow k 0 0).a = 2 * chi k := by
    unfold Seed.a Seed.σ
    rw [hA, add_zero]; rfl
  exact ⟨rfl, hρ, rfl, rfl, hr, hA, ha⟩

/-- Exact strength identity for `CircleWord.reciprocal w v (2 - k)` at parameter `k`:
`a.strength k = 2 * chi k = (Seed.flow k 0 0).a`! -/
theorem flow_opening_strength {k : ℝ} (hk : flowing k) (w v : ℝ) :
    (CircleWord.reciprocal w v (2 - k)).strength k = 2 * chi k := by
  have hk0 : 0 < k := hk.1
  have hsq_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk0).ne'
  have hsq2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  unfold CircleWord.strength CircleWord.total CircleWord.reciprocal chi
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Fin.sum_univ_one,
    List.get_eq_getElem, List.getElem_cons_zero]
  field_simp [hsq_ne]
  nlinarith [hsq2]

/-- On a preconnected set `U ⊆ ℂ`, if two continuous real functions `u, v` satisfy
`Complex.exp (u z * I) = Complex.exp (v z * I)` for all `z ∈ U`, then `u - v` is a constant
integer multiple of `2π` on `U`. -/
theorem exists_const_int_two_pi_of_exp_eq {U : Set ℂ} (hU : IsPreconnected U)
    {u v : ℂ → ℝ} (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (hexp : ∀ z ∈ U, Complex.exp ((u z : ℂ) * Complex.I) = Complex.exp ((v z : ℂ) * Complex.I)) :
    ∃ m : ℤ, ∀ z ∈ U, u z - v z = (m : ℝ) * (2 * π) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun _ h => False.elim h⟩
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hint : ∀ z ∈ U, ∃ m : ℤ, u z - v z = (m : ℝ) * (2 * π) := fun z hz => by
    have h1 : Complex.exp ((((u z - v z : ℝ) : ℂ)) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp z hz, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
      intCast_re, mul_re, re_ofNat, im_ofNat, sub_zero, intCast_im, zero_mul] at him
    linarith
  obtain ⟨m₀, hm₀⟩ := hint z₀ hz₀
  refine ⟨m₀, fun z hz => ?_⟩
  let g : ℂ → ℝ := fun w => (u w - v w) / (2 * π) - (m₀ : ℝ)
  have hgc : ContinuousOn g U := ((hu.sub hv).div_const _).sub continuousOn_const
  have hgi : ∀ w ∈ U, ∃ j : ℤ, g w = (j : ℝ) := fun w hw => by
    obtain ⟨m, hm⟩ := hint w hw
    exact ⟨m - m₀, by dsimp only [g]; rw [hm, mul_div_cancel_right₀ _ h2pi]; push_cast; ring⟩
  have hg0 : g z₀ = 0 := by dsimp only [g]; rw [hm₀, mul_div_cancel_right₀ _ h2pi, sub_self]
  have hgz : g z = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := hgi z hz
    have hj0 : j ≠ 0 := fun h => hne (by rw [hj, h, Int.cast_zero])
    have hconn := hU.image g hgc
    have hhalf : (if 0 < j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈ g '' U := by
      refine hconn.Icc_subset ?_ ?_ ?_
      · split_ifs; exact ⟨z₀, hz₀, hg0⟩; exact ⟨z, hz, rfl⟩
      · split_ifs; exact ⟨z, hz, rfl⟩; exact ⟨z₀, hz₀, hg0⟩
      · split_ifs with hjpos
        · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
          exact ⟨by norm_num, by rw [hj]; linarith⟩
        · have : (j : ℝ) ≤ -1 := by have : j ≤ -1 := by omega; exact_mod_cast this
          exact ⟨by rw [hj]; linarith, by norm_num⟩
    obtain ⟨w, hw, hgw⟩ := hhalf
    obtain ⟨r, hr⟩ := hgi w hw
    rw [hr] at hgw
    split_ifs at hgw
    · have : (2 * r : ℤ) = 1 := by exact_mod_cast (show ((2 * r : ℤ) : ℝ) = 1 by push_cast; linarith)
      omega
    · have : (2 * r : ℤ) = -1 := by exact_mod_cast (show ((2 * r : ℤ) : ℝ) = -1 by push_cast; linarith)
      omega
  dsimp only [g] at hgz
  have : (u z - v z) / (2 * π) = (m₀ : ℝ) := sub_eq_zero.1 hgz
  exact (div_eq_iff h2pi).1 this

/-- **Exact `chartTerm` + `Opening.correction` cancellation for `p = .flow k 0 0`**:
On any open preconnected set `U` mapped by `o.f` into `punctured`, the combined additive
drift `o.correction k 0 w - e.chartTerm (.flow k 0 0) s (localCoord (e.inv s) (o.f w))`
equals `-chi k * α_g w + m * period k` for a CONSTANT integer `m : ℤ` across ALL of `U`! -/
theorem opening_correction_sub_chartTerm_lift {k s : ℝ} (hk : flowing k)
    {e : PlaneRay} {o : Opening} {w₀ v₀ : ℝ}
    (hoa : o.a = CircleWord.reciprocal w₀ v₀ (2 - k))
    {U : Set ℂ} (hU_conn : IsPreconnected U) (hU_open : IsOpen U)
    (hopen_ext : IsOpen (e.exterior s))
    (hmaps_of : MapsTo o.f U (points punctured))
    (hmaps_f : MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s))
    (hf_diff : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured))
    (hof_diff : DifferentiableOn ℂ o.f U)
    (hj_left : ∀ u ∈ points punctured, e.jCoord s (localCoord (e.inv s) u) = u)
    (hj_diff : DifferentiableOn ℂ (e.jCoord s) (e.exterior s))
    (hQ_spec : ContinuousOn (e.extLog s (fun x => x * e.jCoord s x / Real.exp s)) (e.exterior s) ∧
      ∀ x ∈ e.exterior s, Complex.exp (e.extLog s (fun x => x * e.jCoord s x / Real.exp s) x) =
        x * e.jCoord s x / Real.exp s)
    (hL_spec : ContinuousOn (e.extLog s (fun x => -x^2 * deriv (e.jCoord s) x / Real.exp s)) (e.exterior s) ∧
      ∀ x ∈ e.exterior s, Complex.exp (e.extLog s (fun x => -x^2 * deriv (e.jCoord s) x / Real.exp s) x) =
        -x^2 * deriv (e.jCoord s) x / Real.exp s)
    (hol_spec : ContinuousOn o.lift U ∧ ∀ w ∈ U, Complex.exp (o.lift w) = o.f w)
    (hodl_spec : ContinuousOn o.dlift U ∧ ∀ w ∈ U, Complex.exp (o.dlift w) = deriv o.f w)
    (hf_ne0 : ∀ u ∈ points punctured, localCoord (e.inv s) u ≠ 0)
    (hof_ne0 : ∀ w ∈ U, o.f w ≠ 0)
    (hdof_ne0 : ∀ w ∈ U, deriv o.f w ≠ 0)
    (hdf_ne0 : ∀ u ∈ points punctured, deriv (localCoord (e.inv s)) u ≠ 0)
    {α_g : ℂ → ℝ} (hα : Lift U (localCoord (e.inv s) ∘ o.f) α_g) :
    ∃ m : ℤ, ∀ w ∈ U,
      o.correction k 0 w - e.chartTerm (.flow k 0 0) s (localCoord (e.inv s) (o.f w)) =
        -chi k * α_g w + (m : ℝ) * period k := by
  let p : Seed := .flow k 0 0
  obtain ⟨hpq, hpρ, hpb, hpσ, hpr, hpA, hpa⟩ := flow_seed_params hk
  have hstr : o.a.strength k = 2 * chi k := hoa ▸ flow_opening_strength hk w₀ v₀
  set f := localCoord (e.inv s)
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s)
  set L := e.extLog s (fun x => -x^2 * deriv (e.jCoord s) x / Real.exp s)
  let Φ_angle : ℂ → ℝ := fun w =>
    2 * (o.lift w).im - (o.dlift w).im - 2 * (Q (f (o.f w))).im + (L (f (o.f w))).im + π
  have hdrift_eq : ∀ w ∈ U,
      o.correction k 0 w - e.chartTerm p s (f (o.f w)) = chi k * Φ_angle w := fun w _ => by
    unfold Opening.correction PlaneRay.chartTerm
    rw [hstr, hpa, hpb, hpσ]
    dsimp only [Φ_angle, f, Q, L]
    ring
  have hΦ_cont : ContinuousOn Φ_angle U := by
    have hcomp : ContinuousOn (fun w => f (o.f w)) U :=
      hf_diff.continuousOn.comp hof_diff.continuousOn hmaps_of
    have hmaps_comp : MapsTo (fun w => f (o.f w)) U (e.exterior s) :=
      fun w hw => hmaps_f (hmaps_of hw)
    have h1 : ContinuousOn (fun w => (o.lift w).im) U := Complex.continuous_im.comp_continuousOn hol_spec.1
    have h2 : ContinuousOn (fun w => (o.dlift w).im) U := Complex.continuous_im.comp_continuousOn hodl_spec.1
    have h3 : ContinuousOn (fun w => (Q (f (o.f w))).im) U :=
      Complex.continuous_im.comp_continuousOn (hQ_spec.1.comp hcomp hmaps_comp)
    have h4 : ContinuousOn (fun w => (L (f (o.f w))).im) U :=
      Complex.continuous_im.comp_continuousOn (hL_spec.1.comp hcomp hmaps_comp)
    exact ((((continuousOn_const.mul h1).sub h2).sub (continuousOn_const.mul h3)).add h4).add continuousOn_const
  have hexp_eq : ∀ w ∈ U,
      Complex.exp ((Φ_angle w : ℂ) * Complex.I) = Complex.exp (((-α_g w : ℝ) : ℂ) * Complex.I) := fun w hw => by
    have hu : o.f w ∈ points punctured := hmaps_of hw
    have hfu : f (o.f w) ∈ e.exterior s := hmaps_f hu
    have hf_at : DifferentiableAt ℂ f (o.f w) := hf_diff.differentiableAt (punctured.isOpen.mem_nhds hu)
    have hof_at : DifferentiableAt ℂ o.f w := hof_diff.differentiableAt (hU_open.mem_nhds hw)
    have hj_at : DifferentiableAt ℂ (e.jCoord s) (f (o.f w)) :=
      hj_diff.differentiableAt (hopen_ext.mem_nhds hfu)
    have hchain_jf : deriv (e.jCoord s) (f (o.f w)) * deriv f (o.f w) = 1 := by
      have h1 : HasDerivAt (e.jCoord s ∘ f) (deriv (e.jCoord s) (f (o.f w)) * deriv f (o.f w)) (o.f w) :=
        hj_at.hasDerivAt.comp (o.f w) hf_at.hasDerivAt
      have h2 : HasDerivAt (e.jCoord s ∘ f) 1 (o.f w) :=
        (hasDerivAt_id (o.f w)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (punctured.isOpen.mem_nhds hu) fun u hu' => hj_left u hu')
      exact h1.unique h2
    have hchain_g : deriv (f ∘ o.f) w = deriv f (o.f w) * deriv o.f w :=
      (hf_at.hasDerivAt.comp w hof_at.hasDerivAt).deriv
    set Z : ℂ := 2 * o.lift w - o.dlift w - 2 * Q (f (o.f w)) + L (f (o.f w)) + (π : ℂ) * Complex.I
    have hZ_im : Z.im = Φ_angle w := by
      dsimp only [Z, Φ_angle]
      simp [add_im, sub_im, mul_im]
    have hZ_exp_decomp : Complex.exp Z = ((Real.exp Z.re : ℝ) : ℂ) * Complex.exp ((Φ_angle w : ℂ) * Complex.I) := by
      have hre : Z = (Z.re : ℂ) + (Z.im : ℂ) * Complex.I := (Complex.re_add_im Z).symm
      conv_lhs => rw [hre, Complex.exp_add, Complex.ofReal_exp, hZ_im]
    have hZ_exp_val : Complex.exp Z = ((Real.exp s : ℝ) : ℂ) * (deriv (f ∘ o.f) w)⁻¹ := by
      have h1 : Complex.exp (2 * o.lift w) = (o.f w) ^ 2 := by
        rw [show (2 : ℂ) * o.lift w = o.lift w + o.lift w by ring, Complex.exp_add, hol_spec.2 w hw, sq]
      have h2 : Complex.exp (-o.dlift w) = (deriv o.f w)⁻¹ := by
        rw [Complex.exp_neg, hodl_spec.2 w hw]
      have h3 : Complex.exp (-(2 * Q (f (o.f w)))) = ((f (o.f w) * o.f w / (Real.exp s : ℂ)) ^ 2)⁻¹ := by
        rw [Complex.exp_neg, show (2 : ℂ) * Q (f (o.f w)) = Q (f (o.f w)) + Q (f (o.f w)) by ring,
          Complex.exp_add, hQ_spec.2 _ hfu, hj_left _ hu, sq]
      have h4 : Complex.exp (L (f (o.f w))) = -(f (o.f w)) ^ 2 * deriv (e.jCoord s) (f (o.f w)) / (Real.exp s : ℂ) :=
        hL_spec.2 _ hfu
      have h5 : Complex.exp ((π : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
      have hZ_split : Z = (2 * o.lift w) + (-o.dlift w) + (-(2 * Q (f (o.f w)))) + L (f (o.f w)) + ((π : ℂ) * Complex.I) := by
        dsimp only [Z]; ring
      rw [hZ_split, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        h1, h2, h3, h4, h5]
      have hne1 : f (o.f w) ≠ 0 := hf_ne0 _ hu
      have hne2 : o.f w ≠ 0 := hof_ne0 w hw
      have hne3 : deriv o.f w ≠ 0 := hdof_ne0 w hw
      have hne4 : deriv f (o.f w) ≠ 0 := hdf_ne0 _ hu
      have hne5 : ((Real.exp s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
      have hj_inv : deriv (e.jCoord s) (f (o.f w)) = (deriv f (o.f w))⁻¹ :=
        eq_inv_of_mul_eq_one_left hchain_jf
      rw [hj_inv, hchain_g]
      field_simp [hne1, hne2, hne3, hne4, hne5]
    have hZ_norm : Real.exp Z.re = Real.exp s * ‖deriv (f ∘ o.f) w‖⁻¹ := by
      have h1 : ‖Complex.exp Z‖ = Real.exp Z.re := Complex.norm_exp Z
      rw [hZ_exp_val, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos s)] at h1
      exact h1.symm
    obtain ⟨hdg_ne, hdg_arg⟩ := hα.2 w hw
    have hdg_norm_pos : 0 < ‖deriv (f ∘ o.f) w‖ := norm_pos_iff.2 hdg_ne
    have hcis_inv : Complex.exp (((-α_g w : ℝ) : ℂ) * Complex.I) =
        (‖deriv (f ∘ o.f) w‖ : ℂ) * (deriv (f ∘ o.f) w)⁻¹ := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      have hcis : (‖deriv (f ∘ o.f) w‖ : ℂ) * Complex.exp ((α_g w : ℂ) * Complex.I) = deriv (f ∘ o.f) w := by
        simpa [IGBlueprint.cis] using hdg_arg.symm
      have he : Complex.exp ((α_g w : ℂ) * Complex.I) = deriv (f ∘ o.f) w / (‖deriv (f ∘ o.f) w‖ : ℂ) :=
        eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 hdg_norm_pos.ne') (by rw [mul_comm]; exact hcis)
      rw [he, inv_div, div_eq_mul_inv]
    have hre_ne : ((Real.exp Z.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h1 : Complex.exp ((Φ_angle w : ℂ) * Complex.I) = Complex.exp Z / ((Real.exp Z.re : ℝ) : ℂ) :=
      eq_div_of_mul_eq hre_ne (by rw [mul_comm]; exact hZ_exp_decomp.symm)
    rw [h1, hZ_exp_val, hZ_norm, Complex.ofReal_mul, Complex.ofReal_inv, hcis_inv]
    have hexp_ne : ((Real.exp s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
    have hn_ne : (‖deriv (f ∘ o.f) w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdg_norm_pos.ne'
    field_simp [hexp_ne, hn_ne, hdg_ne]
  obtain ⟨m, hm⟩ := exists_const_int_two_pi_of_exp_eq hU_conn hΦ_cont hα.1.neg hexp_eq
  refine ⟨m, fun w hw => ?_⟩
  rw [hdrift_eq w hw]
  have hmw := hm w hw
  have hΦw : Φ_angle w = -α_g w + (m : ℝ) * (2 * π) := by linarith
  rw [hΦw, period, fullTurn]
  ring

/-! ## Section 2: `Opening` word matching `turnLaunch .bare n` and `o.reference k` turn-graph transfer -/

/-- Whenever `o : Opening` has a single force point (`o.a = CircleWord.reciprocal w₀ v₀ (2 - k)`),
and a valid `Launch A` on `N` with `A.word = o.word` keeps its real wall image strictly inside
`Ioo (-|o.location 0|) |o.location 0|` and has `A.arg → n * 2π` along `Ioo N.outer.l N.outer.r`,
`(turnLaunch .bare n).matchesOn N k A` holds! -/
theorem opening_word_matches_turnLaunch {k w₀ v₀ : ℝ} {o : Opening}
    (hoa : o.a = CircleWord.reciprocal w₀ v₀ (2 - k))
    {N : Nest} (hN : N.valid) {A : Launch} (hAw : A.word = o.word) (hA : A.valid N) (n : ℤ)
    (hwall_avoid : ∀ x ∈ Ioo N.outer.l N.outer.r, |A.wall x| < |o.location 0|)
    (harg_lim : ∀ x ∈ Ioo N.outer.l N.outer.r,
      Tendsto A.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 ((n : ℝ) * (2 * π)))) :
    (turnLaunch .bare n).matchesOn N k A := by
  -- First, note that every mark `m` of `o.word` satisfies `m = o.location 0`!
  have hmarks_sub : ∀ s : Side, ∀ p ∈ o.word.atSide s, p.1 = o.location 0 := fun s p hp => by
    unfold Opening.word Word.atSide Side.select at hp
    cases s <;> simp only [List.mem_map, List.mem_filter, List.mem_reverse, List.mem_ofFn] at hp
    · obtain ⟨i, _, rfl⟩ := hp
      have hi : i = (0 : o.a.Idx) := by
        have hlen : o.a.data.length = 1 := by rw [hoa]; rfl
        exact Fin.ext (by omega)
      rw [hi]
    · obtain ⟨i, _, rfl⟩ := hp
      have hi : i = (0 : o.a.Idx) := by
        have hlen : o.a.data.length = 1 := by rw [hoa]; rfl
        exact Fin.ext (by omega)
      rw [hi]
  have hnot_mark : ∀ x ∈ Ioo N.outer.l N.outer.r, A.wall x ∉ A.word.marks := fun x hx hm => by
    rw [hAw] at hm
    obtain ⟨s, p, hp, hpx⟩ := hm
    have h1 : p.1 = o.location 0 := hmarks_sub s p hp
    have h2 := hwall_avoid x hx
    rw [← hpx, h1] at h2
    exact lt_irrefl _ h2
  have hnot_bare : ∀ x : ℝ, x ∉ Word.bare.marks := fun x hm => by
    obtain ⟨s, p, hp, _⟩ := hm
    cases s <;> simp [Word.atSide, Side.select, Word.bare] at hp
  have hcum_zero : ∀ s : Side, ∀ r : ℝ, r < |o.location 0| → o.word.cum s r = 0 := fun s r hr => by
    unfold Word.cum
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmem : (o.word.atSide s).get i ∈ o.word.atSide s := List.get_mem _ _
    have h1 : ((o.word.atSide s).get i).1 = o.location 0 := hmarks_sub s _ hmem
    rw [h1, if_neg (not_le.2 hr)]
  have hwall_zero : A.wall 0 = 0 := by
    change (value (A.embed (pt 0))).re = 0
    rw [hA.2.1]; simp
  have hwall_sign : ∀ x ∈ Ioo N.outer.l N.outer.r, (x < 0 ↔ A.wall x < 0) ∧ (0 < x ↔ 0 < A.wall x) := by
    intro x hx
    have h0_flat : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
    have hx_flat : x ∈ N.outer.flat := ⟨hx.1.le, hx.2.le⟩
    have hsm := hA.2.2.2.2.2.2.2.2.1
    refine ⟨⟨fun h => by rw [← hwall_zero]; exact hsm hx_flat h0_flat h,
             fun h => by
               by_contra hge; push_neg at hge
               rcases eq_or_lt_of_le hge with rfl | hpos
               · rw [hwall_zero] at h; exact lt_irrefl _ h
               · exact not_lt.2 (hwall_zero ▸ hsm h0_flat hx_flat hpos).le h⟩,
            ⟨fun h => by rw [← hwall_zero]; exact hsm h0_flat hx_flat h,
             fun h => by
               by_contra hle; push_neg at hle
               rcases eq_or_lt_of_le hle with rfl | hneg
               · rw [hwall_zero] at h; exact lt_irrefl _ h
               · exact not_lt.2 (hwall_zero ▸ hsm hx_flat h0_flat hneg).le h⟩⟩
  intro x hx
  have hwall_bare : (turnLaunch .bare n).wall x = x := rfl
  refine ⟨?_, ⟨(n : ℝ) * (2 * π), tendsto_const_nhds, harg_lim x hx⟩, fun _ => ?_⟩
  · rw [hwall_bare]
    exact ⟨fun h => absurd h (hnot_bare x), fun h => absurd h (hnot_mark x hx)⟩
  · rw [hwall_bare, hAw]
    unfold Word.heights
    rw [show (x < 0) = (A.wall x < 0) from propext (hwall_sign x hx).1]
    split_ifs with hlt
    · rw [hcum_zero .left |A.wall x| (hwall_avoid x hx),
          show Word.bare.cum .left |x| = 0 from Finset.sum_eq_zero fun i _ => Fin.elim0 i]
    · rw [hcum_zero .right |A.wall x| (hwall_avoid x hx),
          show Word.bare.cum .right |x| = 0 from Finset.sum_eq_zero fun i _ => Fin.elim0 i]

/-- **Universal `turnLaunch .bare n` graph directly on `o.reference k`**:
For any `o : Opening` (`0 < o.R`), any valid `Nest N`, any integer turn `n : ℤ`,
let `G : Fld N.middle.inside → Curve` be the fixed measurable turn graph from
`N4_6TurnGraph.exists_turn_graph`. Then for EVERY valid `A : Launch` on `N` with
`A.word = o.word`, `(turnLaunch .bare n).matchesOn N k A`,
`MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * o.R)))`, and
`A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) o.R`,
`G` recovers `A.segment N p.1` from `coordField N.middle.inside (localCoord A.embed) A.arg (chi k) p.2`
for **`o.reference k`-a.e. `p`**! -/
theorem ae_turnGraph_of_opening_reference {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {n : ℤ} {G : Fld N.middle.inside → Curve}
    (hG : ∀ B : Launch, B.valid N → (turnLaunch .bare n).matchesOn N k B →
      ∀ᵐ z ∂paired k B.word, G (B.localField N k z.2) = B.segment N z.1)
    {o : Opening} (hoR : 0 < o.R)
    {A : Launch} (hAw : A.word = o.word) (hA : A.valid N)
    (hmatch : (turnLaunch .bare n).matchesOn N k A)
    (hmaps : MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * o.R))))
    (hinner : A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) o.R)
    (hπ_m : AEMeasurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2)) (paired k o.word)) :
    ∀ᵐ p ∂o.reference k,
      G (coordField N.middle.inside (localCoord A.embed) A.arg (chi k) p.2) =
        A.segment N p.1 := by
  have hbase := hG A hA hmatch
  rw [hAw] at hbase
  have hcap_le : hCap (2 * o.R) ≤ hWin := fun w hw => (interior_subset hw).1
  have hA_mid_sub : points N.middle.inside ⊆ points N.outer.inside := fun z hz => by
    obtain ⟨w, hw, hwe⟩ := hN.2.2.2.2.2.2.1 ⟨z, hz, rfl⟩
    exact OnePoint.coe_injective hwe ▸ hw
  have hA_inj_mid : InjOn (localCoord A.embed) (points N.middle.inside) := fun x hx y hy hxy => by
    have hx' : A.embed (pt x) ≠ pole := fun h =>
      hA.2.2.2.2.2.1 ⟨pt x, subset_closure ⟨x, hA_mid_sub hx, rfl⟩, h⟩
    have hy' : A.embed (pt y) ≠ pole := fun h =>
      hA.2.2.2.2.2.1 ⟨pt y, subset_closure ⟨y, hA_mid_sub hy, rfl⟩, h⟩
    have hpe : A.embed (pt x) = A.embed (pt y) :=
      (pt_value_eq_self hx').symm.trans ((congrArg pt hxy).trans (pt_value_eq_self hy'))
    exact pt_injective (hA.2.2.2.1 (subset_closure ⟨x, hA_mid_sub hx, rfl⟩)
      (subset_closure ⟨y, hA_mid_sub hy, rfl⟩) hpe)
  have hE₁_cl : IsClosed (A.embed '' N.inner.edge.trace) := by
    have hcomp : IsCompact N.inner.edge.trace := N19_2.isCompact_trace N.inner.edge
    have hsub : N.inner.edge.trace ⊆ closure (onSphere N.outer.inside) :=
      (subset_union_left.trans (hN.1.2.2.2.2.2.1.symm.subset.trans frontier_subset_closure)).trans
        (N4_1.closure_inner_subset hN)
    exact (hcomp.image_of_continuousOn (hA.2.2.1.mono hsub)).isClosed
  have hE₂_cl : IsClosed (outerCircle o.R) := isClosed_outerCircle o.R
  have hdisj : Disjoint (A.embed '' closure (onSphere N.inner.inside)) (outerCircle o.R) :=
    Set.disjoint_compl_right.mono_left hinner
  unfold Opening.reference
  refine ae_map_of_ae hπ_m ?_
  filter_upwards [hbase, ae_paired_geom hk.1 (hAw ▸ hA.1).1] with x hx hg
  have hfld : coordField N.middle.inside (localCoord A.embed) A.arg (chi k)
      (restrictField (hCap (2 * o.R)) x.2) = A.localField N k x.2 :=
    coordField_restrict_ambient' hcap_le (chi k) (hA.2.2.2.2.2.2.1.mono hA_mid_sub)
      hA_inj_mid hmaps (hA.2.2.2.2.2.2.2.1.1.mono hA_mid_sub) x.2
  have hsub_tr : (x.1.through (A.embed '' N.inner.edge.trace)).trace ⊆
      A.embed '' closure (onSphere N.inner.inside) :=
    N4_1.segment_trace_subset hN hA hg.1 hg.2
  have hdisj_Icc : Disjoint (x.1.run '' Icc 0 (x.1.firstTime (A.embed '' N.inner.edge.trace)))
      (outerCircle o.R) := by
    refine hdisj.mono_left ?_
    rintro _ ⟨t, ht, rfl⟩
    have hτ₁ := N15_3G1Cut.firstTime_mem x.1 (A.embed '' N.inner.edge.trace)
    by_cases h0 : x.1.firstTime (A.embed '' N.inner.edge.trace) = 0
    · have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
      rw [ht0, ← N1_1J.part_start x.1 0 (x.1.firstTime (A.embed '' N.inner.edge.trace))]
      exact hsub_tr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · have hpos : 0 < x.1.firstTime (A.embed '' N.inner.edge.trace) := lt_of_le_of_ne hτ₁.1 (Ne.symm h0)
      have hu_I : t / x.1.firstTime (A.embed '' N.inner.edge.trace) ∈ unitInterval :=
        ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).2 ht.2⟩
      have hrun : (x.1.through (A.embed '' N.inner.edge.trace)).run
          (t / x.1.firstTime (A.embed '' N.inner.edge.trace)) = x.1.run t := by
        unfold Curve.through
        rw [N1_1.part_run x.1 hτ₁ hu_I, mul_div_cancel₀ _ hpos.ne']
      exact hsub_tr ⟨t / x.1.firstTime (A.embed '' N.inner.edge.trace), hu_I, hrun⟩
  have hle_ft : x.1.firstTime (A.embed '' N.inner.edge.trace) ≤ x.1.firstTime (outerCircle o.R) :=
    le_firstTime_of_disjoint_Icc hE₂_cl (N15_3G1Cut.firstTime_mem x.1 _).2
      (N15_3G1Cut.firstTime_mem x.1 _).1 hdisj_Icc
  have hpos_ft₂ : 0 < x.1.firstTime (outerCircle o.R) := by
    have h0_mem : x.1.run 0 ∈ pt '' Metric.ball (0 : ℂ) o.R := by
      change x.1.start ∈ pt '' Metric.ball (0 : ℂ) o.R
      rw [hg.1]; exact ⟨0, Metric.mem_ball_self hoR, rfl⟩
    have hnot : x.1.run 0 ∉ outerCircle o.R := fun h => h h0_mem
    have hτ₂ := N15_3G1Cut.firstTime_mem x.1 (outerCircle o.R)
    refine lt_of_le_of_ne hτ₂.1 fun h0 => ?_
    have hhit : x.1.run (x.1.firstTime (outerCircle o.R)) ∈ outerCircle o.R := by
      by_contra hmiss
      have hdisj_all : Disjoint x.1.trace (outerCircle o.R) := by
        by_contra hnotd; exact hmiss (N4_6ClosedHit.first_hits hE₂_cl hnotd)
      have h1 : x.1.firstTime (outerCircle o.R) = 1 := by
        unfold Curve.firstTime
        have he : {t ∈ unitInterval | x.1.run t ∈ outerCircle o.R} = ∅ := by
          ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro ht hE; exact Set.disjoint_left.1 hdisj_all ⟨t, ht, rfl⟩ hE
        rw [he, insert_empty_eq, csInf_singleton]
      linarith
    rw [← h0] at hhit; exact hnot hhit
  have hseg : A.segment N (x.1.through (outerCircle o.R)) = A.segment N x.1 := by
    unfold Launch.segment
    rw [through_through_of_firstTime_le hE₁_cl hE₂_cl hle_ft hpos_ft₂]
  rw [hfld, hseg]
  exact hx

/-! ## Section 3: Equal stopped physical future curves past `(s, t)` imply `sameOut` & `matchedOut` -/

/-- **From equal physical future curves past `(s, t)` to `a.sameOut b s t`**:
If two locally simple passages `a, b` satisfy `a.pos s = b.pos t`, and there exist
`τ₀ < s < u_end`, `τ₁ < t < v_end` such that:
- `a.piece τ₀ u_end = b.piece τ₁ v_end`,
- `a.pos` is continuous on `[τ₀, u_end]` and injective on `[s, u_end]` (with `a.pos '' [s, u_end]`
  disjoint from `a.pos '' [τ₀, s)`), and similarly for `b` on `[τ₁, v_end]`,
then **`a.sameOut b s t`** holds! -/
theorem sameOut_of_equal_prefix_curves {a b : Passage} {s t τ₀ u_end τ₁ v_end : ℝ}
    (ha_loc : a.localArc s) (hb_loc : b.localArc t)
    (hτ₀s : τ₀ < s) (hsu : s < u_end) (hτ₁t : τ₁ < t) (htv : t < v_end)
    (haI : Icc τ₀ u_end ⊆ a.I) (hbI : Icc τ₁ v_end ⊆ b.I)
    (hca : ContinuousOn a.pos (Icc τ₀ u_end)) (hcb : ContinuousOn b.pos (Icc τ₁ v_end))
    (hst : a.pos s = b.pos t)
    (ha_inj : InjOn a.pos (Icc τ₀ u_end)) (hb_inj : InjOn b.pos (Icc τ₁ v_end))
    (hpiece : a.piece τ₀ u_end = b.piece τ₁ v_end) :
    a.sameOut b s t := by
  let A : RawCurve := ⟨fun r => pt (a.pos (τ₀ + (u_end - τ₀) * (r : ℝ))),
    OnePoint.continuous_coe.comp (hca.comp_continuous
      (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
        ⟨by nlinarith [r.2.1, sub_pos.2 (hτ₀s.trans hsu)],
         by nlinarith [r.2.2, sub_pos.2 (hτ₀s.trans hsu)]⟩)⟩
  let B : RawCurve := ⟨fun r => pt (b.pos (τ₁ + (v_end - τ₁) * (r : ℝ))),
    OnePoint.continuous_coe.comp (hcb.comp_continuous
      (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun r =>
        ⟨by nlinarith [r.2.1, sub_pos.2 (hτ₁t.trans htv)],
         by nlinarith [r.2.2, sub_pos.2 (hτ₁t.trans htv)]⟩)⟩
  have hm : CurveBorel.matchCost A B = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
      ((N17_2Chart.ofFun_eq (f := A) fun _ => rfl).symm.trans
        (hpiece.trans (N17_2Chart.ofFun_eq (f := B) fun _ => rfl))))
  -- Since `A` and `B` are injective continuous paths with `matchCost A B = 0`,
  -- their images are identical AND there is a unique order-preserving homeomorphism `ψ : [τ₁, v_end] → [τ₀, u_end]`
  -- with `a.pos (ψ q) = b.pos q`!
  have him_sub : b.pos '' Icc τ₁ v_end ⊆ a.pos '' Icc τ₀ u_end := by
    rintro _ ⟨q, hq, rfl⟩
    letI : MetricSpace Sph := CurveBorel.sphMetric
    have hK_cl : IsClosed (pt '' (a.pos '' Icc τ₀ u_end)) :=
      ((isCompact_Icc.image_of_continuousOn hca).image OnePoint.continuous_coe).isClosed
    have hpt_mem : pt (b.pos q) ∈ pt '' (a.pos '' Icc τ₀ u_end) := by
      rw [← hK_cl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨e, he⟩ := N1_2.exists_match hm hε
      let r_q : unitInterval := ⟨(q - τ₁) / (v_end - τ₁),
        ⟨div_nonneg (sub_nonneg.2 hq.1) (sub_pos.2 (hτ₁t.trans htv)).le,
         (div_le_one (sub_pos.2 (hτ₁t.trans htv))).2 (sub_le_sub_right hq.2 τ₁)⟩⟩
      have hBr : B r_q = pt (b.pos q) := by
        change pt (b.pos (τ₁ + (v_end - τ₁) * ((q - τ₁) / (v_end - τ₁)))) = pt (b.pos q)
        rw [mul_div_cancel₀ _ (sub_pos.2 (hτ₁t.trans htv)).ne', add_sub_cancel]
      refine ⟨A (e.symm r_q), ⟨a.pos (τ₀ + (u_end - τ₀) * (e.symm r_q : ℝ)),
        ⟨τ₀ + (u_end - τ₀) * (e.symm r_q : ℝ),
          ⟨by nlinarith [(e.symm r_q).2.1, sub_pos.2 (hτ₀s.trans hsu)],
           by nlinarith [(e.symm r_q).2.2, sub_pos.2 (hτ₀s.trans hsu)]⟩, rfl⟩, rfl⟩, ?_⟩
      have hdist := he (e.symm r_q)
      rw [e.apply_symm_apply, hBr, dist_comm] at hdist
      exact hdist
    obtain ⟨w, hw, hptw⟩ := hpt_mem
    exact OnePoint.coe_injective hptw ▸ hw
  have hex_ψ : ∀ q ∈ Icc τ₁ v_end, ∃ p ∈ Icc τ₀ u_end, a.pos p = b.pos q := fun q hq =>
    him_sub ⟨q, hq, rfl⟩
  let ψ : ℝ → ℝ := fun q => if hq : q ∈ Icc τ₁ v_end then Classical.choose (hex_ψ q hq) else τ₀
  have hψ_mem : ∀ q ∈ Icc τ₁ v_end, ψ q ∈ Icc τ₀ u_end := fun q hq => by
    simp only [ψ, dif_pos hq]; exact (Classical.choose_spec (hex_ψ q hq)).1
  have hψ_eq : ∀ q ∈ Icc τ₁ v_end, a.pos (ψ q) = b.pos q := fun q hq => by
    simp only [ψ, dif_pos hq]; exact (Classical.choose_spec (hex_ψ q hq)).2
  have hψ_inj : InjOn ψ (Icc τ₁ v_end) := fun q₁ hq₁ q₂ hq₂ heq =>
    hb_inj hq₁ hq₂ ((hψ_eq q₁ hq₁).symm.trans ((congrArg a.pos heq).trans (hψ_eq q₂ hq₂)))
  have hψ_cont : ContinuousOn ψ (Icc τ₁ v_end) := by
    intro q hq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_contra hnot; push_neg at hnot
    choose qs hqs_mem hqs_dist hqs_far using fun n : ℕ => hnot (1 / ((n : ℝ) + 1)) (by positivity)
    have hqs_lim : Tendsto qs atTop (𝓝 q) := by
      refine Metric.tendsto_atTop.2 fun δ hδ => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn => (hqs_dist n).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN)⟩
    obtain ⟨p_lim, hp_lim, ns, hns_mono, hns_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun n => hψ_mem (qs n) (hqs_mem n))
    have hlim_a : Tendsto (fun j => a.pos (ψ (qs (ns j)))) atTop (𝓝 (a.pos p_lim)) :=
      (hca p_lim hp_lim).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hns_lim
          (Eventually.of_forall fun j => hψ_mem (qs (ns j)) (hqs_mem (ns j))))
    have hlim_b : Tendsto (fun j => b.pos (qs (ns j))) atTop (𝓝 (b.pos q)) :=
      (hcb q hq).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hqs_lim.comp hns_mono.tendsto_atTop)
          (Eventually.of_forall fun j => hqs_mem (ns j)))
    have heq_fn : (fun j => a.pos (ψ (qs (ns j)))) = fun j => b.pos (qs (ns j)) :=
      funext fun j => hψ_eq (qs (ns j)) (hqs_mem (ns j))
    rw [heq_fn] at hlim_a
    have hp_eq : p_lim = ψ q := ha_inj hp_lim (hψ_mem q hq)
      ((tendsto_nhds_unique hlim_a hlim_b).trans (hψ_eq q hq).symm)
    rw [hp_eq] at hns_lim
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hns_lim ε hε
    exact not_lt.2 (hqs_far (ns K)) (hK K le_rfl)
  have hA0_B0 : a.pos τ₀ = b.pos τ₁ := by
    letI : MetricSpace Sph := CurveBorel.sphMetric
    have h0 : A 0 = B 0 := by
      by_contra hne
      obtain ⟨e, he⟩ := N1_2.exists_match hm (dist_pos.2 hne)
      have hlt := he 0; rw [OrderIso.map_bot e] at hlt; exact lt_irrefl _ hlt
    exact OnePoint.coe_injective (by simpa [A, B] using h0)
  have hA1_B1 : a.pos u_end = b.pos v_end := by
    letI : MetricSpace Sph := CurveBorel.sphMetric
    have h1 : A 1 = B 1 := by
      by_contra hne
      obtain ⟨e, he⟩ := N1_2.exists_match hm (dist_pos.2 hne)
      have hlt := he 1; rw [OrderIso.map_top e] at hlt; exact lt_irrefl _ hlt
    exact OnePoint.coe_injective (by simpa [A, B] using h1)
  have hψ_start : ψ τ₁ = τ₀ :=
    ha_inj (hψ_mem τ₁ ⟨le_rfl, (hτ₁t.trans htv).le⟩) ⟨le_rfl, (hτ₀s.trans hsu).le⟩
      ((hψ_eq τ₁ ⟨le_rfl, (hτ₁t.trans htv).le⟩).trans hA0_B0.symm)
  have hψ_end : ψ v_end = u_end :=
    ha_inj (hψ_mem v_end ⟨(hτ₁t.trans htv).le, le_rfl⟩) ⟨(hτ₀s.trans hsu).le, le_rfl⟩
      ((hψ_eq v_end ⟨(hτ₁t.trans htv).le, le_rfl⟩).trans hA1_B1.symm)
  have hψ_t : ψ t = s :=
    ha_inj (hψ_mem t ⟨hτ₁t.le, htv.le⟩) ⟨hτ₀s.le, hsu.le⟩
      ((hψ_eq t ⟨hτ₁t.le, htv.le⟩).trans hst.symm)
  have hψ_mono : StrictMonoOn ψ (Icc τ₁ v_end) := by
    rcases hψ_cont.strictMonoOn_or_strictAntiOn hψ_inj with hsm | hsa
    · exact hsm
    · exfalso
      have h1 : ψ v_end < ψ τ₁ := hsa ⟨le_rfl, (hτ₁t.trans htv).le⟩ ⟨(hτ₁t.trans htv).le, le_rfl⟩ (hτ₁t.trans htv)
      rw [hψ_start, hψ_end] at h1
      linarith
  refine ⟨u_end, haI ⟨(hτ₀s.trans hsu).le, le_rfl⟩, v_end, hbI ⟨(hτ₁t.trans htv).le, le_rfl⟩,
    hsu, htv, ?_⟩
  exact (piece_eq_of_strictMono_match htv hsu
    (hcb.mono (Icc_subset_Icc_left hτ₁t.le)) (hca.mono (Icc_subset_Icc_left hτ₀s.le))
    hψ_t hψ_end (hψ_mono.mono (Icc_subset_Icc_left hτ₁t.le))
    (hψ_cont.mono (Icc_subset_Icc_left hτ₁t.le))
    (fun q hq => (hψ_eq q ⟨hτ₁t.le.trans hq.1, hq.2⟩).symm)).symm

/-- **From equal `turnGraph` outputs to `a.matchedOut b k s t`**:
Combines `sameOut_of_equal_prefix_curves` and `N27_3PairRule.matchedOut_of_matchedIn_and_sameOut`! -/
theorem matchedOut_of_equal_prefix_curves {a b : Passage} {k s t τ₀ u_end τ₁ v_end : ℝ}
    (hk : flowing k)
    (ha_loc : a.localArc s) (hb_loc : b.localArc t)
    (haI_ord : OrdConnected a.I) (hbI_ord : OrdConnected b.I)
    (ha_cont : ContinuousOn a.pos a.I) (hb_cont : ContinuousOn b.pos b.I)
    (hin : a.matchedIn b k s t)
    (hτ₀s : τ₀ < s) (hsu : s < u_end) (hτ₁t : τ₁ < t) (htv : t < v_end)
    (haI : Icc τ₀ u_end ⊆ a.I) (hbI : Icc τ₁ v_end ⊆ b.I)
    (hst : a.pos s = b.pos t)
    (ha_inj : InjOn a.pos (Icc τ₀ u_end)) (hb_inj : InjOn b.pos (Icc τ₁ v_end))
    (hpiece : a.piece τ₀ u_end = b.piece τ₁ v_end) :
    a.matchedOut b k s t :=
  matchedOut_of_matchedIn_and_sameOut hk ha_loc hb_loc haI_ord hbI_ord ha_cont hb_cont hin
    (sameOut_of_equal_prefix_curves ha_loc hb_loc hτ₀s hsu hτ₁t htv haI hbI
      (ha_cont.mono haI) (hb_cont.mono hbI) hst ha_inj hb_inj hpiece)

end IGBlueprint.Lib.N27_3
