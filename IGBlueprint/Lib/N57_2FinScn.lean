import IGBlueprint.Lib.N57_2FinTrn
import IGBlueprint.CoverKernelsData

/-!
# Node 57.2: the secants of a bank from the target

`start_exists`: a simple arc from zero to infinity in the closed half-plane has its lifted secants with the principal argument from zero.
`start_same`: **under the lifted chart these secants change by those of the chart**, with no multiple of a turn: near zero the secants of the chart
are at most `π/2`, and two arguments in the half-plane differ by at most `π`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- A simple arc from zero in the closed half-plane, finite before its end. -/
structure Arc0 (c : Curve) : Prop where
  simple : c.Simple
  zero : c.run 0 = pt 0
  half : c.trace ⊆ closure half
  fin : ∀ t ∈ Ico (0:ℝ) 1, c.run t ≠ pole

variable {c c' : Curve}

theorem pt_value {x : Sph} (h : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem im_cl {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := N9_4Fin.mem_shut.1 h

theorem Arc0.val (h : Arc0 c) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : pt (value (c.run t)) = c.run t ∧ 0 ≤ (value (c.run t)).im := by
  have h1 := pt_value (h.fin t ht)
  exact ⟨h1, im_cl (by rw [h1]; exact h.half ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)⟩

theorem Arc0.cont (h : Arc0 c) : ContinuousOn (value ∘ c.run) (Ico 0 1) := fun t ht => by
  have h1 : ContinuousAt value (c.run t) := by rw [← (h.val ht).1]; exact N59_2Fin.continuousAt_value
  exact (h1.comp (N17_2Window.continuous_run c).continuousAt).continuousWithinAt

theorem Arc0.inj (h : Arc0 c) {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (e : value (c.run s) = value (c.run t)) : s = t :=
  h.simple ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ (by rw [← (h.val hs).1, ← (h.val ht).1, e])

theorem Arc0.v0 (h : Arc0 c) : value (c.run 0) = 0 := by rw [h.zero]; rfl

theorem Arc0.ne (h : Arc0 c) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : value (c.run t) ≠ 0 := fun e =>
  ht.1.ne' (h.inj ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ (by rw [e, h.v0]))

theorem Arc0.arg_cont (h : Arc0 c) : ContinuousOn (fun t => (value (c.run t)).arg) (Ioo 0 1) := fun t ht =>
  ContinuousWithinAt.comp (g := Complex.arg) (f := value ∘ c.run) (t := {z | 0 ≤ z.im}) (arg_cl (h.val ⟨ht.1.le, ht.2⟩).2 (h.ne ht))
    ((h.cont t ⟨ht.1.le, ht.2⟩).mono Ioo_subset_Ico_self) fun s hs => (h.val ⟨hs.1.le, hs.2⟩).2

theorem start_exists (h : Arc0 c) : ∃ a, startingSecants c a := by
  set W := value ∘ c.run with hW
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}
  have hUc : Convex ℝ U := by
    have h1 : Convex ℝ {p : ℝ × ℝ | 0 < p.1} := convex_halfSpace_gt ⟨fun a b => rfl, fun a b => rfl⟩ 0
    have h2 : Convex ℝ {p : ℝ × ℝ | 0 < p.2 - p.1} := convex_halfSpace_gt ⟨fun a b => by simp; ring, fun a b => by simp; ring⟩ 0
    have h3 : Convex ℝ {p : ℝ × ℝ | p.2 < 1} := convex_halfSpace_lt ⟨fun a b => rfl, fun a b => rfl⟩ 1
    have : U = {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.2 - p.1} ∩ {p : ℝ × ℝ | p.2 < 1} := by
      ext p; simp [U, sub_pos, and_assoc]
    rw [this]; exact (h1.inter h2).inter h3
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hUn : U.Nonempty := ⟨(1/3, 1/2), by norm_num, by norm_num, by norm_num⟩
  have hUE : U ⊆ secantDomain (Ico 0 1) := fun p hp => ⟨⟨hp.1.le, hp.2.1.trans hp.2.2⟩, ⟨(hp.1.trans hp.2.1).le, hp.2.2⟩, hp.2.1⟩
  have hcl : secantDomain (Ico 0 1) ⊆ closure U := fun p hp => by
    have h1 : Tendsto (fun e : ℝ => ((p.1 + e * (p.2 - p.1), p.2) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 p) := by
      have : Tendsto (fun e : ℝ => ((p.1 + e * (p.2 - p.1), p.2) : ℝ × ℝ)) (𝓝 0) (𝓝 ((p.1 + 0 * (p.2 - p.1), p.2) : ℝ × ℝ)) := by
        apply Continuous.tendsto; fun_prop
      rw [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with e he
    have h2 := hp.2.2
    have h3 := hp.1.1
    refine ⟨?_, ?_, hp.2.1.2⟩
    · show 0 < p.1 + e * (p.2 - p.1); nlinarith [he.1]
    · show p.1 + e * (p.2 - p.1) < p.2; nlinarith [he.2]
  have hq : ContinuousOn (fun p : ℝ × ℝ => W p.2 - W p.1) (secantDomain (Ico 0 1)) :=
    (h.cont.comp continuousOn_snd fun p hp => hp.2.1).sub (h.cont.comp continuousOn_fst fun p hp => hp.1)
  have hq0 : ∀ p ∈ secantDomain (Ico (0:ℝ) 1), W p.2 - W p.1 ≠ 0 := fun p hp e =>
    hp.2.2.ne (h.inj hp.1 hp.2.1 (sub_eq_zero.1 e).symm)
  obtain ⟨ℓ, l1, l2⟩ := N29_5Fin.exists_log_convex hUc hUo hUn (hq.mono hUE) fun p hp => hq0 p (hUE hp)
  obtain ⟨s, s1, -, s3⟩ := ext_lift hUc hUE hcl hq (Complex.continuous_im.comp_continuousOn l1) (fun p hp => N27_1Fin.argOf_im (l2 p hp)) hq0
  -- the constant at zero
  have h0 : ∀ t ∈ Ioo (0:ℝ) 1, ((0:ℝ), t) ∈ secantDomain (Ico (0:ℝ) 1) := fun t ht => ⟨⟨le_rfl, zero_lt_one⟩, ⟨ht.1.le, ht.2⟩, ht.1⟩
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, ∃ n : ℤ, s (0, t) - (W t).arg = n * fullTurn := fun t ht => by
    have h1 := s3 _ (h0 t ht)
    have h2 : W t - W 0 = W t := by rw [show W 0 = 0 from h.v0, sub_zero]
    simp only at h1
    rw [h2] at h1
    exact N27_1Fin.argOf_diff h1 (N27_1Fin.argOf_arg (h.ne ht))
  have hhalf : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨n, hn⟩ := hd _ hhalf
  have hdc : ContinuousOn (fun t : ℝ => s (0, t) - (W t).arg) (Ioo 0 1) :=
    (s1.comp (f := fun t : ℝ => ((0:ℝ), t)) (by fun_prop) fun t ht => h0 t ht).sub h.arg_cont
  refine ⟨fun x y => s (x, y) - n * fullTurn, ⟨s1.sub continuousOn_const, fun p hp => ?_⟩, fun t ht => ?_⟩
  · have h1 := s3 p hp
    refine ⟨h1.1, h1.2.trans ?_⟩
    congr 1
    show cis (s p) = cis (s p - n * fullTurn)
    unfold cis fullTurn
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    push_cast; ring
  · have := N29_1.connected_turn_constant isPreconnected_Ioo hdc hd ht hhalf

    show s (0, t) - n * fullTurn = (W t).arg
    linarith

theorem arg_neg_inv' {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) : (-z⁻¹).arg = π - z.arg := by
  rcases h.lt_or_eq with h1 | h1
  · exact arg_neg_inv h1
  · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h1])
    have hr : z.re ≠ 0 := fun h2 => h0 (by rw [e, h2]; rfl)
    rw [e, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    rcases lt_or_gt_of_ne hr with h2 | h2
    · rw [Complex.arg_ofReal_of_neg h2, Complex.arg_ofReal_of_nonneg (by rw [neg_nonneg]; exact (inv_lt_zero.2 h2).le), sub_self]
    · rw [Complex.arg_ofReal_of_nonneg h2.le, Complex.arg_ofReal_of_neg (by rw [neg_lt_zero]; exact inv_pos.2 h2), sub_zero]

section Same

variable {W : Angle} {T : ℝ≥0} {S : ℂ × ℂ → ℝ} (hA : AllGen W) (hS : Sg W T S) {V : Set ℂ}
include hA hS

/-- **The secants of the image bank.** -/
theorem start_same (h : Arc0 c) (h' : Arc0 c') (hV : Dom W T V) {b : ℝ} (hb : b < 1) {τ : ℝ → ℝ} (hτc : ContinuousOn τ (Icc 0 b))
    (hτm : StrictMonoOn τ (Icc 0 b)) (hτ0 : τ 0 = 0) (hτ1 : ∀ u ∈ Icc 0 b, τ u < 1) (hm : ∀ u ∈ Ioc 0 b, value (c'.run u) ∈ V)
    (he : ∀ u ∈ Ioc 0 b, value (c.run (τ u)) = pz W T (value (c'.run u))) {a a' : ℝ → ℝ → ℝ} (ha : startingSecants c a) (ha' : startingSecants c' a')
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ b) :
    a (τ x) (τ y) = a' x y + sgp W T S (value (c'.run x)) (value (c'.run y)) := by
  have hb0 : 0 < b := hx.trans (hxy.trans_le hy)
  have m0 : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl, hb0.le⟩
  have hτp : ∀ u ∈ Ioc 0 b, 0 < τ u := fun u hu => by have := hτm m0 ⟨hu.1.le, hu.2⟩ hu.1; rwa [hτ0] at this
  have hP := sgp_pair hA hS hV
  let Q : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b}
  have hQc : IsPreconnected Q := by
    have h1 : Convex ℝ {p : ℝ × ℝ | 0 < p.1} := convex_halfSpace_gt ⟨fun a b => rfl, fun a b => rfl⟩ 0
    have h2 : Convex ℝ {p : ℝ × ℝ | 0 < p.2 - p.1} := convex_halfSpace_gt ⟨fun a b => by simp; ring, fun a b => by simp; ring⟩ 0
    have h3 : Convex ℝ {p : ℝ × ℝ | p.2 ≤ b} := convex_halfSpace_le ⟨fun a b => rfl, fun a b => rfl⟩ b
    have : Q = {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.2 - p.1} ∩ {p : ℝ × ℝ | p.2 ≤ b} := by
      ext p; simp [Q, sub_pos, and_assoc]
    rw [this]; exact ((h1.inter h2).inter h3).isPreconnected
  have q1 : ∀ p ∈ Q, p.1 ∈ Ioc 0 b := fun p hp => ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
  have q2 : ∀ p ∈ Q, p.2 ∈ Ioc 0 b := fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩
  have qs : ∀ p ∈ Q, p ∈ secantDomain (Ico (0:ℝ) 1) := fun p hp =>
    ⟨⟨hp.1.le, (q1 p hp).2.trans_lt hb⟩, ⟨(q2 p hp).1.le, hp.2.2.trans_lt hb⟩, hp.2.1⟩
  have i1 : ∀ {u}, u ∈ Ioc 0 b → u ∈ Icc 0 b := fun hu => ⟨hu.1.le, hu.2⟩
  have qt : ∀ p ∈ Q, (τ p.1, τ p.2) ∈ secantDomain (Ico (0:ℝ) 1) := fun p hp =>
    ⟨⟨(hτp _ (q1 p hp)).le, hτ1 _ (i1 (q1 p hp))⟩, ⟨(hτp _ (q2 p hp)).le, hτ1 _ (i1 (q2 p hp))⟩, hτm (i1 (q1 p hp)) (i1 (q2 p hp)) hp.2.1⟩
  have hne : ∀ p ∈ Q, value (c'.run p.1) ≠ value (c'.run p.2) := fun p hp e => hp.2.1.ne (h'.inj (qs p hp).1 (qs p hp).2.1 e)
  have hvc : ContinuousOn (value ∘ c'.run) (Ioc 0 b) := h'.cont.mono fun u hu => ⟨hu.1.le, hu.2.trans_lt hb⟩
  set D : ℝ × ℝ → ℝ := fun p => a (τ p.1) (τ p.2) - (a' p.1 p.2 + sgp W T S (value (c'.run p.1)) (value (c'.run p.2))) with hD
  have hDc : ContinuousOn D Q := by
    refine (ha.1.1.comp (f := fun p : ℝ × ℝ => (τ p.1, τ p.2)) ?_ qt).sub ((ha'.1.1.mono qs).add ?_)
    · exact (hτc.comp continuousOn_fst fun p hp => i1 (q1 p hp)).prodMk (hτc.comp continuousOn_snd fun p hp => i1 (q2 p hp))
    · exact hP.1.comp (f := fun p : ℝ × ℝ => (value (c'.run p.1), value (c'.run p.2)))
        ((hvc.comp continuousOn_fst q1).prodMk (hvc.comp continuousOn_snd q2)) fun p hp => ⟨hm _ (q1 p hp), hm _ (q2 p hp), hne p hp⟩
  have hDi : ∀ p ∈ Q, ∃ n : ℤ, D p = n * fullTurn := fun p hp => by
    have h1 := ha.1.2 _ (qt p hp)
    have h2 := N27_3Fin.pairLift_add hP (hm _ (q1 p hp)) (hm _ (q2 p hp)) (ha'.1.2 _ (qs p hp))
    simp only [Function.comp_apply] at h1
    rw [he _ (q1 p hp), he _ (q2 p hp)] at h1
    exact N27_1Fin.argOf_diff h1 h2
  have hxyQ : (x, y) ∈ Q := ⟨hx, hxy, hy⟩
  have hyb : y ∈ Ioc 0 b := q2 _ hxyQ
  obtain ⟨R, hR⟩ := hS.far
  -- small first time
  have t1 : Tendsto (fun u => a (τ u) (τ y)) (𝓝[>] 0) (𝓝 (a (τ 0) (τ y))) := by
    have h1 : (τ 0, τ y) ∈ secantDomain (Ico (0:ℝ) 1) := by
      rw [hτ0]; exact ⟨⟨le_rfl, zero_lt_one⟩, ⟨(hτp y hyb).le, hτ1 _ (i1 hyb)⟩, hτp y hyb⟩
    have h2 : Tendsto (fun u => (τ u, τ y)) (𝓝[>] 0) (𝓝[secantDomain (Ico (0:ℝ) 1)] (τ 0, τ y)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.prodMk_nhds ?_ tendsto_const_nhds, ?_⟩
      · refine (hτc 0 m0).mono_left ?_
        rw [← nhdsWithin_Ioc_eq_nhdsGT hb0]; exact nhdsWithin_mono _ Ioc_subset_Icc_self
      · filter_upwards [Ioo_mem_nhdsGT hyb.1] with u hu
        exact qt (u, y) ⟨hu.1, hu.2, hy⟩
    exact (ha.1.1 _ h1).tendsto.comp h2
  have t2 : Tendsto (fun u => a' u y) (𝓝[>] 0) (𝓝 (a' 0 y)) := by
    have h1 : ((0:ℝ), y) ∈ secantDomain (Ico (0:ℝ) 1) := ⟨⟨le_rfl, zero_lt_one⟩, ⟨hyb.1.le, hy.trans_lt hb⟩, hyb.1⟩
    have h2 : Tendsto (fun u : ℝ => (u, y)) (𝓝[>] 0) (𝓝[secantDomain (Ico (0:ℝ) 1)] ((0:ℝ), y)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hyb.1] with u hu
      exact qs (u, y) ⟨hu.1, hu.2, hy⟩
    exact (ha'.1.1 _ h1).tendsto.comp h2
  have t3 : Tendsto (fun u => ‖-(value (c'.run u))⁻¹ - -(value (c'.run y))⁻¹‖) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun u => value (c'.run u)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := h'.cont 0 ⟨le_rfl, zero_lt_one⟩
        have h3 : Tendsto (value ∘ c'.run) (𝓝[Ico 0 1] 0) (𝓝 0) := by have h2' := h2.tendsto; rwa [show (value ∘ c'.run) 0 = 0 from h'.v0] at h2'
        refine h3.mono_left ?_
        rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; exact nhdsWithin_mono _ Ioo_subset_Ico_self
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu using h'.ne hu
    have h4 : Tendsto (fun u => ‖(value (c'.run u))⁻¹‖) (𝓝[>] 0) atTop := by
      have := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).comp h1
      exact tendsto_norm_cobounded_atTop.comp this
    refine tendsto_atTop_mono (f := fun u => ‖(value (c'.run u))⁻¹‖ - ‖(value (c'.run y))⁻¹‖) (fun u => ?_) (tendsto_atTop_add_const_right _ _ h4)
    have := norm_sub_norm_le (-(value (c'.run u))⁻¹) (-(value (c'.run y))⁻¹)
    simpa only [norm_neg] using this
  have e1 : a (τ 0) (τ y) = (pz W T (value (c'.run y))).arg := by rw [hτ0, ha.2 _ ⟨hτp y hyb, hτ1 _ (i1 hyb)⟩, he y hyb]
  have e2 : a' 0 y = (value (c'.run y)).arg := ha'.2 _ ⟨hyb.1, hy.trans_lt hb⟩
  rw [e1] at t1; rw [e2] at t2
  have hπ := Real.pi_pos
  obtain ⟨u, ⟨⟨u1, u2⟩, u3⟩, u4⟩ := (((((Metric.tendsto_nhds.1 t1) (π/8) (by positivity)).and ((Metric.tendsto_nhds.1 t2) (π/8) (by positivity))).and
    (t3.eventually_gt_atTop R)).and (Ioo_mem_nhdsGT hyb.1)).exists
  have huQ : (u, y) ∈ Q := ⟨u4.1, u4.2, hy⟩
  have hc := N29_1.connected_turn_constant hQc hDc hDi hxyQ huQ
  obtain ⟨n, hn⟩ := hDi _ huQ
  have hub := q1 _ huQ
  have hab : ∀ z ∈ V, 0 ≤ (-z⁻¹).arg - 0 ∧ (-z⁻¹).arg ≤ π ∧ 0 ≤ (ph W T (-z⁻¹)).arg ∧ (ph W T (-z⁻¹)).arg ≤ π := fun z hz =>
    ⟨by rw [sub_zero]; exact Complex.arg_nonneg_iff.2 (inv_cl (hV.im z hz)), Complex.arg_le_pi _, Complex.arg_nonneg_iff.2 (ph_im hA (inv_cl (hV.im z hz))), Complex.arg_le_pi _⟩
  have hSb := abs_le.1 (hR _ (hV.ep (hm u hub) (hm y hyb) (hne _ huQ)) u3)
  rw [Real.dist_eq] at u1 u2
  have u1' := abs_lt.1 u1
  have u2' := abs_lt.1 u2
  obtain ⟨g1, g2, g3, g4⟩ := hab _ (hm u hub)
  have k1 : (pz W T (value (c'.run y))).arg = π - (ph W T (-(value (c'.run y))⁻¹)).arg :=
    arg_neg_inv' (ph_im hA (inv_cl (hV.im _ (hm y hyb)))) (hV.ph _ (hm y hyb))
  have k2 := arg_neg_inv' (hV.im _ (hm y hyb)) (hV.ne _ (hm y hyb))
  have hDu : D (u, y) = a (τ u) (τ y) - (a' u y + sgp W T S (value (c'.run u)) (value (c'.run y))) := rfl
  unfold sgp at hDu
  have hft : fullTurn = 2 * π := rfl
  have hn0 : n = 0 := by
    have b1 : D (u, y) < 2 * π := by rw [hDu]; linarith
    have b2 : -(2 * π) < D (u, y) := by rw [hDu]; linarith
    rw [hn, hft] at b1 b2
    have c1 : (n:ℝ) < 1 := by nlinarith
    have c2 : (-1:ℝ) < n := by nlinarith
    have c1' : n < 1 := by exact_mod_cast c1
    have c2' : -1 < n := by exact_mod_cast c2
    omega
  rw [hn0] at hn
  have hf : D (x, y) = 0 := by rw [hc, hn]; simp
  have : D (x, y) = a (τ x) (τ y) - (a' x y + sgp W T S (value (c'.run x)) (value (c'.run y))) := rfl
  linarith

end Same

end IGBlueprint.Lib.N57_2Fin
