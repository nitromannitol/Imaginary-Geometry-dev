import IGBlueprint.Meetings
import IGBlueprint.Lib.N4_2Core

/-! Transport the divided-difference argument along a path of distinct pairs. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N27_2

theorem arg_mul {z w : ℂ} {a b : ℝ} (ha : ArgOf a z) (hb : ArgOf b w) :
    ArgOf (a+b) (z*w) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_⟩
  rw [norm_mul, Complex.ofReal_mul, cis, Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_mul_mul_comm (‖z‖ : ℂ)]
  exact congrArg₂ (· * ·) ha.2 hb.2

theorem pair_comp {K : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {F : Flattening}
    (h : PairLift K f L) (hi : InjOn f K) (hF : PairLift univ F.F F.L)
    {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) (hne : p ≠ q) :
    ArgOf (L q p + F.L (f q) (f p)) ((F.F (f p) - F.F (f q))/(p-q)) := by
  have hfp := sub_ne_zero.mpr (hi.ne hp hq hne)
  have hh := arg_mul (h.2 _ hq _ hp hne.symm).1
    (hF.2 _ (mem_univ _) _ (mem_univ _) (hi.ne hq hp hne.symm)).1
  rwa [div_mul_div_comm, mul_comm (f p - f q), mul_div_mul_right _ _ hfp] at hh

theorem increment {K : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {F : Flattening}
    (hc : ContinuousOn f K) (h : PairLift K f L) (hi : InjOn f K)
    (hF : PairLift univ F.F F.L)
    {p q : unitInterval → ℂ} (hp : Continuous p) (hq : Continuous q)
    (hpK : ∀ t, p t ∈ K) (hqK : ∀ t, q t ∈ K) (hne : ∀ t, p t ≠ q t)
    {d : ℝ} (hd : ∀ t, (p t - q t).arg = d)
    (hs : ∀ t, F.F (f (p t)) - F.F (f (q t)) ∈ Complex.slitPlane) :
    (L (q 1) (p 1) + F.L (f (q 1)) (f (p 1))) -
      (L (q 0) (p 0) + F.L (f (q 0)) (f (p 0))) =
    (F.F (f (p 1)) - F.F (f (q 1))).arg - (F.F (f (p 0)) - F.F (f (q 0))).arg := by
  have cp := hc.comp_continuous hp hpK
  have cq := hc.comp_continuous hq hqK
  have cL : Continuous (fun t => L (q t) (p t)) :=
    h.1.comp_continuous (hq.prodMk hp) fun t => ⟨hqK t,hpK t,(hne t).symm⟩
  have cF : Continuous (fun t => F.L (f (q t)) (f (p t))) :=
    hF.1.comp_continuous (cq.prodMk cp) fun t =>
      ⟨mem_univ _,mem_univ _,hi.ne (hqK t) (hpK t) (hne t).symm⟩
  have ca : Continuous (fun t => (F.F (f (p t)) - F.F (f (q t))).arg) :=
    continuous_iff_continuousAt.mpr fun t => (Complex.continuousAt_arg (hs t)).comp (f := fun u => F.F (f (p u)) - F.F (f (q u)))
      ((F.F.continuous.comp cp).sub (F.F.continuous.comp cq)).continuousAt
  have ha : ∀ t, Circle.exp (L (q t) (p t) + F.L (f (q t)) (f (p t))) =
      Circle.exp ((F.F (f (p t)) - F.F (f (q t))).arg - d) := by
    intro t
    rw [← hd t]
    exact (N4_2.exp_eq_unit (pair_comp h hi hF (hpK t) (hqK t) (hne t))).trans
      (N4_2.exp_eq_unit (N4_2.argOf_div
        (sub_ne_zero.mpr (F.F.injective.ne (hi.ne (hpK t) (hqK t) (hne t))))
        (sub_ne_zero.mpr (hne t)))).symm
  have hh := N4_2.increment_eq (cL.add cF) (ca.sub (continuous_const (y := d))) ha
  simpa only [Pi.add_apply, Pi.sub_apply, sub_sub_sub_cancel_right] using hh

theorem halfArg_eq {z : ℂ} (e : Side) (hz : z.im ≠ 0) : Flattening.halfArg e z = z.arg := by
  cases e
  · change -(star z).arg = z.arg
    rw [Complex.star_def, Complex.arg_conj, if_neg (fun h => hz (Complex.arg_eq_pi_iff.mp h).2),
      neg_neg]
  · rfl

theorem coord_continuous {K : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K)
    (hc : ContinuousOn f K) (hi : InjOn f K) {p : unitInterval → ℂ} (hp : ∀ t, p t ∈ K)
    (h : Continuous (fun t => f (p t))) : Continuous p := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : K → ℂ := fun z => f z
  have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hc
  have hg := cg.isClosedEmbedding (fun x y he => Subtype.ext (hi x.2 y.2 he))
  let u : unitInterval → K := fun t => ⟨p t, hp t⟩
  have hu : Continuous u := hg.isEmbedding.continuous_iff.mpr h
  exact continuous_subtype_val.comp hu

theorem ray_gap (e : Side) {x y : ℝ} (h : e.sign * x < e.sign * y) :
    (x : ℂ) ≠ y ∧ ((x : ℂ) - y).arg = e.select 0 π := by
  refine ⟨fun he => h.ne (congrArg _ (Complex.ofReal_injective he)), ?_⟩
  rw [← Complex.ofReal_sub]
  cases e
  · simp only [Side.sign, neg_one_mul, neg_lt_neg_iff] at h
    exact Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr h.le)
  · simp only [Side.sign, one_mul] at h
    exact Complex.arg_ofReal_of_neg (sub_neg.mpr h)

/-- Move the outgoing endpoint back to the contact as the incoming endpoint moves
away from it. At intermediate times the two endpoints lie in opposite chart rays.
The flattened difference stays in the slit plane, including both endpoints. -/
theorem compare {K : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {F : Flattening}
    (hK : IsCompact K) (hc : ContinuousOn f K) (h : PairLift K f L) (hi : InjOn f K)
    (hF : PairLift univ F.F F.L) (e : Side) (a b : Passage) {s u v t : ℝ}
    (hu : s < u) (hv : v < t) (ca : ContinuousOn a.pos (Icc s u))
    (cb : ContinuousOn b.pos (Icc v t)) (x y : ℝ → ℝ)
    (hx : ∀ i ∈ Icc s u, (x i : ℂ) ∈ K ∧ f (x i) = a.pos i ∧
      (F.F (a.pos i)).im = 0 ∧ (s < i → e.sign * x i < 0 ∧ 0 < (F.F (a.pos i)).re))
    (hy : ∀ j ∈ Icc v t, (y j : ℂ) ∈ K ∧ f (y j) = b.pos j ∧
      (j < t → 0 < e.sign * y j ∧ (F.F (b.pos j)).im ≠ 0))
    (hx0 : x s = 0) (hy0 : y t = 0) (ha : F.F (a.pos s) = 0) (hb : F.F (b.pos t) = 0) :
    L (y v) 0 + F.L (b.pos v) (b.pos t) - (L 0 (x u) + F.L (a.pos s) (a.pos u)) =
      Flattening.halfArg e (-F.F (b.pos v)) := by
  let i : unitInterval → ℝ := fun r => u - r.val * (u-s)
  let j : unitInterval → ℝ := fun r => t - r.val * (t-v)
  have ci : Continuous i := by unfold i; fun_prop
  have cj : Continuous j := by unfold j; fun_prop
  have imem (r : unitInterval) : i r ∈ Icc s u := by
    unfold i; constructor <;> nlinarith [r.property.1, r.property.2]
  have jmem (r : unitInterval) : j r ∈ Icc v t := by
    unfold j; constructor <;> nlinarith [r.property.1, r.property.2]
  have hor (r : unitInterval) : s < i r ∨ j r < t := by
    rcases r.property.1.eq_or_lt with h0|hr
    · left; simpa [i, ← h0] using hu
    · right; exact sub_lt_self _ (mul_pos hr (sub_pos.mpr hv))
  let p : unitInterval → ℂ := fun r => x (i r)
  let q : unitInterval → ℂ := fun r => y (j r)
  have pk (r) : p r ∈ K := (hx _ (imem r)).1
  have qk (r) : q r ∈ K := (hy _ (jmem r)).1
  have fp (r) : f (p r) = a.pos (i r) := (hx _ (imem r)).2.1
  have fq (r) : f (q r) = b.pos (j r) := (hy _ (jmem r)).2.1
  have cp := coord_continuous hK hc hi pk
    ((ca.comp_continuous ci imem).congr (fun r => (fp r).symm))
  have cq := coord_continuous hK hc hi qk
    ((cb.comp_continuous cj jmem).congr (fun r => (fq r).symm))
  have gap (r) : p r ≠ q r ∧ (p r - q r).arg = e.select 0 π := by
    apply ray_gap
    rcases (imem r).1.eq_or_lt with he|hli
    · rw [← he, hx0, mul_zero]
      exact ((hy _ (jmem r)).2.2 ((hor r).resolve_left (not_lt_of_ge he.ge))).1
    have hi' := ((hx _ (imem r)).2.2.2 hli).1
    rcases (jmem r).2.eq_or_lt with he|hlj
    · rwa [he, hy0, mul_zero]
    exact hi'.trans ((hy _ (jmem r)).2.2 hlj).1
  have slit (r) : F.F (f (p r)) - F.F (f (q r)) ∈ Complex.slitPlane := by
    rw [fp, fq, Complex.mem_slitPlane_iff]
    rcases (jmem r).2.eq_or_lt with he|hlj
    · left
      rw [he, hb, sub_zero]
      exact ((hx _ (imem r)).2.2.2 ((hor r).resolve_right (not_lt_of_ge he.ge))).2
    · right
      rw [Complex.sub_im, (hx _ (imem r)).2.2.1, zero_sub]
      exact neg_ne_zero.mpr ((hy _ (jmem r)).2.2 hlj).2
  have key := increment hc h hi hF cp cq pk qk (fun r => (gap r).1) (fun r => (gap r).2) slit
  simp only [fp, fq] at key
  simp only [p, q, i, j, show (0 : unitInterval).val = 0 by rfl, show (1 : unitInterval).val = 1 by rfl, zero_mul,
    sub_zero, one_mul, sub_sub_cancel, hx0, hy0, Complex.ofReal_zero] at key
  have h0 : (F.F (a.pos u)).arg = 0 := by
    have harg := (hx u (right_mem_Icc.mpr hu.le)).2.2
    exact Complex.arg_eq_zero_iff.mpr ⟨(harg.2 hu).2.le,harg.1⟩
  have hpos := ((hy v (left_mem_Icc.mpr hv.le)).2.2 hv).2
  have heq : b.pos t = a.pos s := F.F.injective (hb.trans ha.symm)
  rw [ha, hb, zero_sub, sub_zero, h0, sub_zero, ← halfArg_eq e
    (by rwa [Complex.neg_im, neg_ne_zero])] at key
  rw [heq] at key ⊢
  exact key

end IGBlueprint.Lib.N27_2
