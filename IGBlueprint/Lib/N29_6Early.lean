import IGBlueprint.Lib.N29_6Defs
import IGBlueprint.S23
import QuantumZipper.Proofs.Complex.TopoEilenberg

/-!
The early piece of node 29.6: a repeated point of an ordinary ray closes a loop which winds around
the origin, so a whole early part of the past lies off the closure of the exterior domain.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CA.Topo

namespace IGBlueprint.Lib.N29_6

theorem hasLogOn_mul' {f g : ℂ → ℂ} {J : Set ℂ} (hf : HasLogOn f J) (hg : HasLogOn g J) :
    HasLogOn (fun w => f w * g w) J := by
  obtain ⟨L, hL, hLe⟩ := hf
  obtain ⟨M, hM, hMe⟩ := hg
  exact ⟨fun w => L w + M w, hL.add hM, fun w hw => by rw [Complex.exp_add, hLe w hw, hMe w hw]⟩

theorem hasLogOn_inv' {f : ℂ → ℂ} {J : Set ℂ} (hf : HasLogOn f J) :
    HasLogOn (fun w => (f w)⁻¹) J := by
  obtain ⟨L, hL, hLe⟩ := hf
  exact ⟨fun w => -L w, hL.neg, fun w hw => by rw [Complex.exp_neg, hLe w hw]⟩

theorem hasLogOn_congr' {f g : ℂ → ℂ} {J : Set ℂ} (hf : HasLogOn f J) (h : EqOn f g J) :
    HasLogOn g J := by
  obtain ⟨L, hL, hLe⟩ := hf
  exact ⟨L, hL, fun w hw => (hLe w hw).trans (h hw)⟩

/-- A translation by a point far from `J` has a logarithm on `J`. -/
theorem hasLogOn_far {J : Set ℂ} {R : ℝ} (hR : ∀ w ∈ J, ‖w‖ < R) {b : ℂ} (hb : R < ‖b‖)
    (hR0 : 0 < R) : HasLogOn (fun w => w - b) J := by
  have hb0 : b ≠ 0 := norm_pos_iff.1 (hR0.trans hb)
  have hsl : ∀ w ∈ J, 1 - w / b ∈ Complex.slitPlane := by
    intro w hw
    refine Or.inl ?_
    have h1 : ‖w / b‖ < 1 := by
      rw [norm_div, div_lt_one (hR0.trans hb)]
      exact (hR w hw).trans hb
    have h2 := (Complex.abs_re_le_norm (w / b)).trans_lt h1
    rw [abs_lt] at h2
    rw [Complex.sub_re, Complex.one_re]
    linarith
  refine ⟨fun w => Complex.log (-b) + Complex.log (1 - w / b), ?_, fun w hw => ?_⟩
  · refine continuousOn_const.add (ContinuousOn.clog ?_ hsl)
    exact continuousOn_const.sub (continuousOn_id.div_const b)
  · rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hb0),
      Complex.exp_log (Complex.slitPlane_ne_zero (hsl w hw))]
    field_simp
    ring

/-- A finite point of the unbounded component of the complement of a compact part of `K` has a
logarithm of the translation by it on that part. -/
theorem hasLogOn_of_mem_unboundedComp {K J : Set ℂ} (hJ : IsCompact J) (hJK : J ⊆ K) {z : ℂ}
    (hz : pt z ∈ unboundedComp K) : HasLogOn (fun w => w - z) J := by
  have hsubK : unboundedComp K ⊆ (pt '' J)ᶜ := fun x hx h =>
    connectedComponentIn_subset _ _ hx (image_mono hJK h)
  have hzJ : z ∉ J := fun h => hsubK hz (mem_image_of_mem pt h)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ w ∈ J, ‖w‖ < R := by
    obtain ⟨R, hR⟩ := hJ.isBounded.subset_ball (0 : ℂ)
    exact ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun w hw => (mem_ball_zero_iff.1 (hR hw)).trans_le (le_max_left _ _)⟩
  set P : Sph → Prop := fun x => Option.elim x (HasLogOn (fun w => w - z) J)
    (fun b => HasLogOn (fun w => (w - z) / (w - b)) J) with hP
  have hfar : ∀ b : ℂ, R < ‖b‖ →
      (HasLogOn (fun w => (w - z) / (w - b)) J ↔ HasLogOn (fun w => w - z) J) := by
    intro b hb
    have hlog := hasLogOn_far hR hb hR0
    have hne : ∀ w ∈ J, w - b ≠ 0 := fun w hw h => by
      rw [sub_eq_zero] at h
      exact absurd (h ▸ hR w hw) (not_lt.2 hb.le)
    constructor
    · intro h
      refine hasLogOn_congr' (hasLogOn_mul' h hlog) fun w hw => ?_
      exact div_mul_cancel₀ _ (hne w hw)
    · intro h
      exact hasLogOn_congr' (hasLogOn_mul' h (hasLogOn_inv' hlog)) fun w _ =>
        (div_eq_mul_inv _ _).symm
  have hloc : ∀ x ∈ (pt '' J)ᶜ, ∀ᶠ y in 𝓝 x, y ∈ (pt '' J)ᶜ ∧ (P y ↔ P x) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty =>
      have hcpt : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall _ _
      have hmem : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 (OnePoint.infty : Sph) := by
        refine IsOpen.mem_nhds ?_ fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
        exact (OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, hcpt⟩).isOpen_compl
      filter_upwards [hmem] with y hy
      induction y using OnePoint.rec with
      | infty => exact ⟨hx, Iff.rfl⟩
      | coe b =>
        have hb : R < ‖b‖ := by
          by_contra h
          exact hy ⟨b, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
        refine ⟨?_, hfar b hb⟩
        rintro ⟨w, hw, he⟩
        rw [show w = b from OnePoint.coe_injective he] at hw
        exact absurd (hR b hw) (not_lt.2 hb.le)
    | coe c =>
      have hcJ : c ∉ J := fun h => hx (mem_image_of_mem _ h)
      obtain ⟨r, hr, hrJ, hiff⟩ := exists_ball_hasLogOn_iff hJ.isClosed z hcJ
      have hmem : pt '' ball c r ∈ 𝓝 (pt c) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
          (mem_image_of_mem _ (mem_ball_self hr))
      refine Filter.mem_of_superset hmem ?_
      rintro _ ⟨b, hb, rfl⟩
      refine ⟨?_, hiff b hb⟩
      rintro ⟨w, hw, he⟩
      rw [show w = b from OnePoint.coe_injective he] at hw
      exact hrJ hb hw
  have hopen : ∀ Q : Prop → Prop, (∀ p q : Prop, (p ↔ q) → (Q p ↔ Q q)) →
      IsOpen {x : Sph | x ∈ (pt '' J)ᶜ ∧ Q (P x)} := by
    intro Q hQ
    refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hQx⟩ => ?_
    filter_upwards [hloc x hx] with y hy
    exact ⟨hy.1, (hQ _ _ hy.2).2 hQx⟩
  have hPz : P (pt z) := by
    refine ⟨fun _ => 0, continuousOn_const, fun w hw => ?_⟩
    have : w - z ≠ 0 := sub_ne_zero.2 fun h => hzJ (h ▸ hw)
    simp [div_self this]
  have hsub := (isPreconnected_connectedComponentIn (F := (pt '' K)ᶜ)
    (x := pole)).subset_left_of_subset_union (hopen id fun _ _ h => h)
      (hopen Not fun _ _ h => not_congr h)
      (Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2)
      (fun x hx => by
        by_cases h : P x
        · exact Or.inl ⟨hsubK hx, h⟩
        · exact Or.inr ⟨hsubK hx, h⟩)
      ⟨pt z, hz, hsubK hz, hPz⟩
  have hne : (unboundedComp K).Nonempty := ⟨pt z, hz⟩
  have hpole : (pole : Sph) ∈ unboundedComp K :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
  exact (hsub hpole).2

variable {e : PlaneRay} {t : ℝ}

theorem early (hg : e.generated) (ho : e.ordinaryTo t) (hr : Repeats e t ≠ ∅) :
    ∃ a : ℚ, (a : ℝ) < t ∧ Disjoint (pt '' e.trace a) (closure (e.domain t)) := by
  obtain ⟨v, hvt, u, huv, huvη⟩ := nonempty_iff_ne_empty.2 hr
  obtain ⟨-, ⟨l, hlc, hlinj, hle⟩, hne⟩ := ho
  have hηc : ContinuousOn e.η (Iic t) := (hg t).2.2.1
  have hsub : Icc u v ⊆ Iic t := fun s hs => hs.2.trans hvt.le
  set J : Set ℂ := e.η '' Icc u v with hJ
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn (hηc.mono hsub)
  have h0J : (0 : ℂ) ∉ J := fun ⟨s, hs, h⟩ => (hne s (hsub hs)).1 h
  obtain ⟨ρ, hρ, hρJ⟩ := Metric.isOpen_iff.1 hJc.isClosed.isOpen_compl 0 h0J
  have hfar : ∀ s ∈ Icc u v, ρ ≤ ‖e.η s‖ := fun s hs => by
    by_contra h
    exact hρJ (mem_ball_zero_iff.2 (not_le.1 h)) ⟨s, hs, rfl⟩
  have hJK : J ⊆ e.trace t := fun x ⟨s, hs, h⟩ => mem_insert_of_mem _ ⟨s, hsub hs, h⟩
  have hdisj : Disjoint (pt '' ball (0 : ℂ) ρ) (e.domain t) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzd
    rw [mem_ball_zero_iff] at hz
    obtain ⟨L, hL, hLe⟩ := hasLogOn_of_mem_unboundedComp hJc hJK hzd
    have hsl : ∀ s ∈ Icc u v, 1 - z / e.η s ∈ Complex.slitPlane := by
      intro s hs
      refine Or.inl ?_
      have h1 : ‖z / e.η s‖ < 1 := by
        rw [norm_div, div_lt_one (hρ.trans_le (hfar s hs))]
        exact hz.trans_le (hfar s hs)
      have h2 := (Complex.abs_re_le_norm (z / e.η s)).trans_lt h1
      rw [abs_lt] at h2
      rw [Complex.sub_re, Complex.one_re]
      linarith
    set m : ℝ → ℂ := fun s => l s + Complex.log (1 - z / e.η s) with hm
    have hη0 : ∀ s ∈ Icc u v, e.η s ≠ 0 := fun s hs => (hne s (hsub hs)).1
    have hmc : ContinuousOn m (Icc u v) := by
      refine (hlc.mono hsub).add (ContinuousOn.clog ?_ hsl)
      exact continuousOn_const.sub (continuousOn_const.div (hηc.mono hsub) hη0)
    have hme : ∀ s ∈ Icc u v, Complex.exp (m s) = e.η s - z := by
      intro s hs
      rw [hm]
      simp only
      rw [Complex.exp_add, hle s (hsub hs),
        Complex.exp_log (Complex.slitPlane_ne_zero (hsl s hs))]
      have := hη0 s hs
      field_simp
    have hLc : ContinuousOn (fun s => L (e.η s)) (Icc u v) :=
      hL.comp (hηc.mono hsub) fun s hs => ⟨s, hs, rfl⟩
    set q : ℝ → ℂ := fun s => (m s - L (e.η s)) / (2 * π * Complex.I) with hq
    have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hqint : ∀ s ∈ Icc u v, ∃ n : ℤ, q s = n := by
      intro s hs
      have h : Complex.exp (m s - L (e.η s)) = 1 := by
        rw [Complex.exp_sub, hme s hs, hLe _ ⟨s, hs, rfl⟩]
        refine div_self (sub_ne_zero.2 fun h => ?_)
        have := hfar s hs
        rw [h] at this
        exact absurd (hz.trans_le this) (lt_irrefl _)
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      exact ⟨n, by rw [hq]; simp only; rw [hn]; field_simp⟩
    have hqc : ContinuousOn q (Icc u v) := (hmc.sub hLc).div_const _
    have hu : u ∈ Icc u v := left_mem_Icc.2 huv.le
    have hv : v ∈ Icc u v := right_mem_Icc.2 huv.le
    have hqre : ContinuousOn (fun s => (q s).re) (Icc u v) :=
      Complex.continuous_re.comp_continuousOn hqc
    have hconst : q u = q v := by
      obtain ⟨n, hn⟩ := hqint u hu
      obtain ⟨k, hk⟩ := hqint v hv
      by_contra hnk
      have hnk' : n ≠ k := fun h => hnk (by rw [hn, hk, h])
      have hhalf : ((min n k : ℤ) : ℝ) + 1 / 2 ∈ uIcc (q u).re (q v).re := by
        rw [hn, hk, Complex.intCast_re, Complex.intCast_re, mem_uIcc]
        rcases lt_or_gt_of_ne hnk' with h | h
        · left
          have h1 : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [min_eq_left h.le]
          exact ⟨by linarith, by linarith⟩
        · right
          have h1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
          rw [min_eq_right h.le]
          exact ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hse⟩ := intermediate_value_uIcc (f := fun s => (q s).re) (a := u) (b := v)
        (by rw [uIcc_of_le huv.le]; exact hqre) hhalf
      rw [uIcc_of_le huv.le] at hs
      obtain ⟨j, hj⟩ := hqint s hs
      have : (q s).re = ((min n k : ℤ) : ℝ) + 1 / 2 := hse
      rw [hj, Complex.intCast_re] at this
      have h2 : ((2 * (j - min n k) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        push_cast at this
        linarith
      have h3 : 2 * (j - min n k) = 1 := by exact_mod_cast h2
      omega
    have hmuv : m u = m v := by
      have h := hconst
      rw [hq] at h
      simp only at h
      rw [div_left_inj' h2pi, huvη] at h
      exact sub_left_inj.1 h
    have hluv : l u = l v := by
      rw [hm] at hmuv
      simp only at hmuv
      rw [huvη] at hmuv
      exact add_right_cancel hmuv
    exact huv.ne (hlinj (hsub hu) (hsub hv) hluv)
  have hcl : Disjoint (pt '' ball (0 : ℂ) ρ) (closure (e.domain t)) :=
    hdisj.closure_right (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
  obtain ⟨a0, ha0⟩ := eventually_atBot.1 ((hg t).1.eventually (ball_mem_nhds (0 : ℂ) hρ))
  obtain ⟨a, ha⟩ := exists_rat_lt (min a0 t)
  refine ⟨a, ha.trans_le (min_le_right _ _), hcl.mono_left (image_mono ?_)⟩
  rintro x (rfl | ⟨s, hs, rfl⟩)
  · exact mem_ball_self hρ
  · exact ha0 s (le_trans hs (ha.le.trans (min_le_left _ _)))

end IGBlueprint.Lib.N29_6
