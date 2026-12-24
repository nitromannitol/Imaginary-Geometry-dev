import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N47_2FinLawBr

/-!
# Node 79.1, change of coordinates in a pocket: the reading map does not turn at the inner edge

`turn_zero`: a univalent map of one strip into another one, which keeps the outer edge near one point without turning there and takes the inner edge
near `w₀` to the inner edge, does not turn at `w₀`: the lift of the argument of its derivative, normalized at the outer edge, tends to 0 and not to
another multiple of `2π`. Proof by secants: along a chain of pairs `(a, b)` with `b` nearer to the inner edge than `a`, before and after the map,
the argument of the difference quotient is the difference of two principal arguments.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv argDiv)

/-- the open strip -/
def Sr (m : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 m}

theorem isOpen_Sr (m : ℝ) : IsOpen (Sr m) := isOpen_Ioo.preimage Complex.continuous_re

theorem convex_Sr (m : ℝ) : Convex ℝ (Sr m) := (convex_Ioo 0 m).linear_preimage Complex.reLm

/-- A difference quotient of a map whose derivative stays in the half-plane around the direction `c`. -/
theorem secant_pos {f : ℂ → ℂ} {N : Set ℂ} (hN : Convex ℝ N) (hNo : IsOpen N) (hd : DifferentiableOn ℂ f N) {c : ℂ}
    (hc : ∀ z ∈ N, 0 < (c * deriv f z).re) {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N) (hne : z ≠ w) :
    0 < (c * ((f w - f z) / (w - z))).re := by
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
  set g : ℝ → ℝ := fun t => (c * ((f (z + t * (w - z)) - f z) / (w - z))).re with hg
  have hin : ∀ t ∈ Icc (0:ℝ) 1, z + t * (w - z) ∈ N := fun t ht => by
    have := hN.add_smul_sub_mem hz hw ht
    simpa [Complex.real_smul] using this
  have hder : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (c * deriv f (z + t * (w - z))).re t := fun t ht => by
    have h1 : HasDerivAt f (deriv f (z + t * (w - z))) (z + (t:ℂ) * (w - z)) :=
      (hd.differentiableAt (hNo.mem_nhds (hin t ht))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℂ => z + s * (w - z)) (w - z) (t:ℂ) := by
      simpa using ((hasDerivAt_id (t:ℂ)).mul_const (w - z)).const_add z
    have h3 : HasDerivAt (fun s : ℂ => c * ((f (z + s * (w - z)) - f z) / (w - z)))
        (c * (deriv f (z + t * (w - z)) * (w - z) / (w - z))) (t:ℂ) :=
      (((h1.comp (t:ℂ) h2).sub_const (f z)).div_const (w - z)).const_mul c
    rw [mul_div_cancel_right₀ _ hwz] at h3
    exact h3.real_of_complex
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope g (fun t => (c * deriv f (z + t * (w - z))).re) one_pos
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt) (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have g0 : g 0 = 0 := by simp [hg]
  have g1 : g 1 = (c * ((f w - f z) / (w - z))).re := by simp [hg]
  rw [g0, g1, sub_zero, sub_zero, div_one] at e
  rw [← e]
  exact hc _ (hin t (Ioo_subset_Icc_self ht))

/-- The lifted argument of a secant stays within a quarter turn of the lifted arguments of the derivative. -/
theorem secant_near {f : ℂ → ℂ} {α : ℂ → ℝ} {L : ℂ → ℂ → ℝ} {U N : Set ℂ} (hL : PairLift U f L) (hNU : N ⊆ U)
    (hdg : ∀ z ∈ N, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) (hN : Convex ℝ N) (hNo : IsOpen N) (hd : DifferentiableOn ℂ f N)
    (hα : ∀ z ∈ N, ArgOf (α z) (deriv f z)) {c : ℝ} (hc : ∀ z ∈ N, |α z - c| < π / 2) {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N)
    (hne : z ≠ w) : |L z w - c| < π / 2 := by
  have re_cis : ∀ x : ℝ, (cis x).re = Real.cos x := fun x => by unfold cis; exact Complex.exp_ofReal_mul_I_re x
  have hrot : ∀ (x : ℝ) (q : ℂ), ArgOf x q → (cis (-c) * q).re = ‖q‖ * Real.cos (x - c) := fun x q h => by
    rw [h.2, ← mul_assoc, mul_comm (cis (-c)), mul_assoc, Complex.re_ofReal_mul]
    have : cis (-c) * cis x = cis (x - c) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, re_cis]
    congr 1
    rw [← h.2]
  have hpos : ∀ z ∈ N, 0 < (cis (-c) * deriv f z).re := fun z hz => by
    rw [hrot _ _ (hα z hz)]
    exact mul_pos (norm_pos_iff.2 (hα z hz).1) (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 (hc z hz)).1], (abs_lt.1 (hc z hz)).2⟩)
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
  have hin : ∀ t ∈ Icc (0:ℝ) 1, z + t * (w - z) ∈ N := fun t ht => by
    have := hN.add_smul_sub_mem hz hw ht
    simpa [Complex.real_smul] using this
  have hpne : ∀ t ∈ Ioc (0:ℝ) 1, z ≠ z + t * (w - z) := fun t ht e => by
    have : (t:ℂ) * (w - z) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact ht.1.ne' (by exact_mod_cast h)
    · exact hwz h
  set F : ℝ → ℝ := fun t => L z (z + t * (w - z)) - c with hF
  have hpc : Continuous fun t : ℝ => z + (t:ℂ) * (w - z) := by fun_prop
  have hFc : ContinuousOn F (Ioc 0 1) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    exact hL.1.comp (f := fun t : ℝ => (z, z + (t:ℂ) * (w - z))) (continuous_const.prodMk hpc).continuousOn
      fun t ht => ⟨hNU hz, hNU (hin t ⟨ht.1.le, ht.2⟩), hpne t ht⟩
  have hFne : ∀ t ∈ Ioc (0:ℝ) 1, 0 < Real.cos (F t) := fun t ht => by
    have h1 := (hL.2 z (hNU hz) _ (hNU (hin t ⟨ht.1.le, ht.2⟩)) (hpne t ht)).1
    have h2 := secant_pos hN hNo hd hpos hz (hin t ⟨ht.1.le, ht.2⟩) (hpne t ht)
    rw [hrot _ _ h1] at h2
    exact pos_of_mul_pos_right h2 (norm_nonneg _)
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 (α z - c)) := by
    refine ((hdg z hz).comp (f := fun t : ℝ => z + (t:ℂ) * (w - z)) ?_).sub_const c
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hpc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using (hpne t ht).symm
  obtain ⟨t₀, ht₀, h0⟩ : ∃ t ∈ Ioc (0:ℝ) 1, |F t| < π / 2 := by
    have := (hF0.abs.eventually (gt_mem_nhds (hc z hz))).and (Ioc_mem_nhdsGT one_pos)
    obtain ⟨t, h1, h2⟩ := this.exists
    exact ⟨t, h2, h1⟩
  have hF1 : F 1 = L z w - c := by simp [hF]
  rw [← hF1]
  by_contra hcon
  rw [not_lt] at hcon
  have hab : ContinuousOn (fun t => |F t|) (Ioc 0 1) := hFc.abs
  have hconn : IsPreconnected ((fun t => |F t|) '' Ioc (0:ℝ) 1) := isPreconnected_Ioc.image _ hab
  obtain ⟨t, ht, e⟩ := hconn.ordConnected.out ⟨t₀, ht₀, rfl⟩ ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩ ⟨h0.le, hcon⟩
  have := hFne t ht
  rw [← Real.cos_abs, show |F t| = π / 2 from e, Real.cos_pi_div_two] at this
  exact lt_irrefl _ this

/-- the pairs whose first point is farther from the inner edge than the second one, before and after `f` -/
def Ord (f : ℂ → ℂ) : Set (ℂ × ℂ) := {p | p.2.re < p.1.re ∧ (f p.2).re < (f p.1).re}

theorem arg_small {z : ℂ} (hz : 0 < z.re) : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)

/-- On a connected set of ordered pairs the lifted argument of the difference quotient differs from the difference of the principal arguments by a
constant number of turns. -/
theorem turn_const {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {U : Set ℂ} (hL : PairLift U f L) (hf : ContinuousOn f U) {P : Set (ℂ × ℂ)}
    (hP : IsPreconnected P) (hPU : P ⊆ U ×ˢ U) (hPo : P ⊆ Ord f) {p q : ℂ × ℂ} (hp : p ∈ P) (hq : q ∈ P) :
    L p.1 p.2 - ((f p.1 - f p.2).arg - (p.1 - p.2).arg) = L q.1 q.2 - ((f q.1 - f q.2).arg - (q.1 - q.2).arg) := by
  have hne : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp e => by
    have := (hPo hp).1; rw [e] at this; exact lt_irrefl _ this
  have hr1 : ∀ p ∈ P, 0 < (p.1 - p.2).re := fun p hp => by rw [Complex.sub_re]; linarith [(hPo hp).1]
  have hr2 : ∀ p ∈ P, 0 < (f p.1 - f p.2).re := fun p hp => by rw [Complex.sub_re]; linarith [(hPo hp).2]
  have harg : ∀ {g : ℂ × ℂ → ℂ}, ContinuousOn g P → (∀ p ∈ P, 0 < (g p).re) → ContinuousOn (fun p => (g p).arg) P := fun hg h p hp =>
    (Complex.continuousAt_arg (Or.inl (h p hp))).comp_continuousWithinAt (hg p hp)
  refine N29_1.connected_turn_constant hP
    (d := fun p : ℂ × ℂ => L p.1 p.2 - ((f p.1 - f p.2).arg - (p.1 - p.2).arg)) ?_ ?_ hp hq
  · refine (hL.1.mono fun p hp => ⟨(hPU hp).1, (hPU hp).2, hne p hp⟩).sub ((harg ?_ hr2).sub (harg ?_ hr1))
    · exact (hf.comp continuousOn_fst fun p hp => (hPU hp).1).sub (hf.comp continuousOn_snd fun p hp => (hPU hp).2)
    · exact continuousOn_fst.sub continuousOn_snd
  · intro p hp
    have h1 := (hL.2 p.1 (hPU hp).1 p.2 (hPU hp).2 (hne p hp)).1
    have h2 : (p.1 - p.2) ≠ 0 := sub_ne_zero.2 (hne p hp)
    have h3 : (f p.1 - f p.2) ≠ 0 := fun e => by have := hr2 p hp; rw [e] at this; simp at this
    have h4 := argDiv (N27_1Fin.argOf_arg h3) (N27_1Fin.argOf_arg h2)
    rw [show (f p.1 - f p.2) / (p.1 - p.2) = (f p.2 - f p.1) / (p.2 - p.1) by rw [← neg_sub, ← neg_sub (p.2), neg_div_neg_eq]] at h4
    exact N27_1Fin.argOf_diff h1 h4

/-- **The reading map does not turn at the inner edge.** -/
theorem turn_zero {m M : ℝ} (hm : 0 < m) {f : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ f (Sr m)) (hi : InjOn f (Sr m))
    (hmap : MapsTo f (Sr m) (Sr M)) (hα : Lift (Sr m) f α) (h1 : Tendsto f (𝓝[Sr m] (m:ℂ)) (𝓝 (M:ℂ)))
    (h1' : Tendsto α (𝓝[Sr m] (m:ℂ)) (𝓝 0)) {w₀ : ℂ} (hw₀ : w₀.re = 0)
    (h2 : Tendsto (fun w => (f w).re) (𝓝[Sr m] w₀) (𝓝 0)) {n : ℤ} (h3 : Tendsto α (𝓝[Sr m] w₀) (𝓝 (n * fullTurn))) : n = 0 := by
  have hSo := isOpen_Sr m
  have hSc := convex_Sr m
  have hfc : ContinuousOn f (Sr m) := hd.continuousOn
  have hM : 0 < M := by
    have h := hmap (show ((m/2 : ℝ) : ℂ) ∈ Sr m by show ((m/2 : ℝ) : ℂ).re ∈ Ioo 0 m; rw [Complex.ofReal_re]; constructor <;> linarith)
    exact h.1.trans h.2
  have hrec : Continuous Complex.re := Complex.continuous_re
  -- points of the strip near a point of its closure
  have ne : ∀ {w : ℂ}, w.re ∈ Icc 0 m → (𝓝[Sr m] w).NeBot := fun {w} hw => by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have e : Sr m = Complex.re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]; exact hw
  have hmc : ((m:ℂ)).re ∈ Icc 0 m := by rw [Complex.ofReal_re]; exact ⟨hm.le, le_rfl⟩
  have hwc : w₀.re ∈ Icc 0 m := by rw [hw₀]; exact ⟨le_rfl, hm.le⟩
  have := ne hmc
  have := ne hwc
  have hπ := Real.pi_pos
  -- the two convex neighbourhoods
  have t1 : Tendsto (fun w => (f w).re) (𝓝[Sr m] (m:ℂ)) (𝓝 M) := by
    have := (hrec.tendsto (M:ℂ)).comp h1; rwa [Complex.ofReal_re] at this
  have t2 : Tendsto Complex.re (𝓝[Sr m] (m:ℂ)) (𝓝 m) := by
    have := (hrec.tendsto (m:ℂ)).mono_left (nhdsWithin_le_nhds (s := Sr m)); simpa using this
  have t3 : Tendsto Complex.re (𝓝[Sr m] w₀) (𝓝 0) := by
    have := (hrec.tendsto w₀).mono_left (nhdsWithin_le_nhds (s := Sr m)); rwa [hw₀] at this
  have ev1 : ∀ᶠ w in 𝓝[Sr m] (m:ℂ), |α w - 0| < π/2 ∧ m/2 < w.re ∧ M/2 < (f w).re := by
    refine ((h1'.sub_const 0).abs.eventually (gt_mem_nhds (by simpa using half_pos hπ))).and
      ((t2.eventually (lt_mem_nhds (by linarith))).and (t1.eventually (lt_mem_nhds (by linarith))))
  have ev2 : ∀ᶠ w in 𝓝[Sr m] w₀, |α w - n * fullTurn| < π/2 ∧ w.re < m/2 ∧ (f w).re < M/2 := by
    refine ((h3.sub_const (n * fullTurn)).abs.eventually (gt_mem_nhds (by simpa using half_pos hπ))).and
      ((t3.eventually (gt_mem_nhds (by linarith))).and (h2.eventually (gt_mem_nhds (by linarith))))
  obtain ⟨r1, hr1, b1⟩ := Metric.mem_nhdsWithin_iff.1 ev1
  obtain ⟨r2, hr2, b2⟩ := Metric.mem_nhdsWithin_iff.1 ev2
  set N1 : Set ℂ := ball (m:ℂ) r1 ∩ Sr m with hN1
  set N2 : Set ℂ := ball w₀ r2 ∩ Sr m with hN2
  have c1 : Convex ℝ N1 := (convex_ball _ _).inter hSc
  have c2 : Convex ℝ N2 := (convex_ball _ _).inter hSc
  have m1 : N1 ∈ 𝓝[Sr m] (m:ℂ) := inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr1)) self_mem_nhdsWithin
  have m2 : N2 ∈ 𝓝[Sr m] w₀ := inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr2)) self_mem_nhdsWithin
  obtain ⟨b₀, hb₀⟩ := (show N1.Nonempty from nonempty_of_mem m1)
  obtain ⟨a', ha'⟩ := (show N2.Nonempty from nonempty_of_mem m2)
  -- the segment between them is compact in the strip
  have hσS : segment ℝ a' b₀ ⊆ Sr m := hSc.segment_subset ha'.2 hb₀.2
  have hσK : IsCompact (segment ℝ a' b₀) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have hσn : (segment ℝ a' b₀).Nonempty := ⟨a', left_mem_segment _ _ _⟩
  have hfr : ContinuousOn (fun w => (f w).re) (segment ℝ a' b₀) := hrec.comp_continuousOn (hfc.mono hσS)
  obtain ⟨x1, hx1, e1⟩ := hσK.exists_isMinOn hσn hrec.continuousOn
  obtain ⟨x2, hx2, e2⟩ := hσK.exists_isMaxOn hσn hrec.continuousOn
  obtain ⟨x3, hx3, e3⟩ := hσK.exists_isMinOn hσn hfr
  obtain ⟨x4, hx4, e4⟩ := hσK.exists_isMaxOn hσn hfr
  obtain ⟨a₀, ha₀, ha1, ha2⟩ : ∃ a₀ ∈ N1, x2.re < a₀.re ∧ (f x4).re < (f a₀).re :=
    ((eventually_mem_set.2 m1).and ((t2.eventually (lt_mem_nhds (hσS hx2).2)).and
      (t1.eventually (lt_mem_nhds (hmap (hσS hx4)).2)))).exists
  obtain ⟨b, hb, hb1, hb2⟩ : ∃ b ∈ N2, b.re < x1.re ∧ (f b).re < (f x3).re :=
    ((eventually_mem_set.2 m2).and ((t3.eventually (gt_mem_nhds (hσS hx1).1)).and
      (h2.eventually (gt_mem_nhds (hmap (hσS hx3)).1)))).exists
  -- a narrower strip with a lift for pairs
  set lo : ℝ := b.re / 2 with hlo
  set hi' : ℝ := (max a₀.re b₀.re + m) / 2 with hhi
  have q1 : 0 < b.re := hb.2.1
  have q2 : max a₀.re b₀.re < m := max_lt ha₀.2.2 hb₀.2.2
  set U : Set ℂ := {w | w.re ∈ Ioo lo hi'} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage hrec
  have hUc : Convex ℝ U := (convex_Ioo lo hi').linear_preimage Complex.reLm
  have x12 : x1.re ≤ a'.re := e1 (left_mem_segment _ _ _)
  have x12' : x1.re ≤ b₀.re := e1 (right_mem_segment _ _ _)
  have x13 : x1.re ≤ x2.re := e2 hx1
  have x14 : a'.re ≤ x2.re := e2 (left_mem_segment _ _ _)
  have memU : ∀ {w : ℂ}, lo < w.re → w.re < hi' → w ∈ U := fun h h' => ⟨h, h'⟩
  have ybu : b ∈ U := memU (by linarith) (by linarith [le_max_right a₀.re b₀.re])
  have ya : a₀ ∈ U := memU (by linarith) (by linarith [le_max_left a₀.re b₀.re])
  have yb : b₀ ∈ U := memU (by linarith) (by linarith [le_max_right a₀.re b₀.re])
  have ya' : a' ∈ U := memU (by linarith) (by linarith [le_max_left a₀.re b₀.re])
  have hUcl : closure U ⊆ Sr m := by
    have e : U = Complex.re ⁻¹' Ioo lo hi' := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo (ya.1.trans ya.2).ne]
    exact fun w hw => ⟨by have := hw.1; linarith, by have := hw.2; linarith⟩
  have hUS : U ⊆ Sr m := subset_closure.trans hUcl
  obtain ⟨L, hLp, hLd⟩ := N27_4.exists_pairLift_diag hUo hUc ya (hfc.mono hUcl) (hi.mono hUcl) (hd.mono hUS)
    (show Lift U f α from ⟨hα.1.mono hUS, fun z hz => hα.2 z (hUS hz)⟩)
  have hLU : PairLift U f L := ⟨hLp.1.mono fun p hp => ⟨subset_closure hp.1, subset_closure hp.2.1, hp.2.2⟩,
    fun z hz w hw => hLp.2 z (subset_closure hz) w (subset_closure hw)⟩
  -- the number of turns along the chain
  set k : ℂ × ℂ → ℝ := fun p => L p.1 p.2 - ((f p.1 - f p.2).arg - (p.1 - p.2).arg) with hk
  have stepB : ∀ {a x y : ℂ} {s : Set ℂ}, a ∈ U → Convex ℝ s → x ∈ s → y ∈ s → x ∈ U → y ∈ U →
      (∀ z ∈ segment ℝ x y, z.re < a.re ∧ (f z).re < (f a).re) → k (a, x) = k (a, y) := by
    intro a x y s ha _ _ _ hx hy hz
    have hP : IsPreconnected ({a} ×ˢ segment ℝ x y) := isPreconnected_singleton.prod (convex_segment x y).isPreconnected
    refine turn_const hLU (hfc.mono hUS) hP ?_ ?_ ⟨rfl, left_mem_segment _ _ _⟩ ⟨rfl, right_mem_segment _ _ _⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      rw [mem_singleton_iff] at hu; subst hu
      exact ⟨ha, hUc.segment_subset hx hy hv⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      rw [mem_singleton_iff] at hu; subst hu
      exact hz v hv
  have stepA : ∀ {b x y : ℂ}, b ∈ U → x ∈ U → y ∈ U →
      (∀ z ∈ segment ℝ x y, b.re < z.re ∧ (f b).re < (f z).re) → k (x, b) = k (y, b) := by
    intro b x y hb hx hy hz
    have hP : IsPreconnected (segment ℝ x y ×ˢ {b}) := (convex_segment x y).isPreconnected.prod isPreconnected_singleton
    refine turn_const hLU (hfc.mono hUS) hP ?_ ?_ ⟨left_mem_segment _ _ _, rfl⟩ ⟨right_mem_segment _ _ _, rfl⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      rw [mem_singleton_iff] at hv; subst hv
      exact ⟨hUc.segment_subset hx hy hu, hb⟩
    · rintro ⟨u, v⟩ ⟨hu, hv⟩
      rw [mem_singleton_iff] at hv; subst hv
      exact hz u hu
  have s1 : k (a₀, a') = k (a₀, b₀) := stepB (s := univ) ya convex_univ trivial trivial ya' yb fun z hz =>
    ⟨lt_of_le_of_lt (e2 hz) ha1, lt_of_le_of_lt (e4 hz) ha2⟩
  have s2 : k (a₀, a') = k (a₀, b) := stepB (s := univ) ya convex_univ trivial trivial ya' ybu fun z hz => by
    have h := b2 (c2.segment_subset ha' hb hz)
    have h' := b1 ha₀
    exact ⟨by linarith [h.2.1, h'.2.1], by linarith [h.2.2, h'.2.2]⟩
  have s3 : k (a₀, b) = k (b₀, b) := stepA ybu ya yb fun z hz => by
    have h := b1 (c1.segment_subset ha₀ hb₀ hz)
    have h' := b2 hb
    exact ⟨by linarith [h.2.1, h'.2.1], by linarith [h.2.2, h'.2.2]⟩
  have s4 : k (a', b) = k (b₀, b) := stepA ybu ya' yb fun z hz =>
    ⟨lt_of_lt_of_le hb1 (e1 hz), lt_of_lt_of_le hb2 (e3 hz)⟩
  have o1 : b₀.re < a₀.re ∧ (f b₀).re < (f a₀).re :=
    ⟨lt_of_le_of_lt (e2 (right_mem_segment _ _ _)) ha1, lt_of_le_of_lt (e4 (right_mem_segment _ _ _)) ha2⟩
  have o2 : b.re < a'.re ∧ (f b).re < (f a').re :=
    ⟨lt_of_lt_of_le hb1 (e1 (left_mem_segment _ _ _)), lt_of_lt_of_le hb2 (e3 (left_mem_segment _ _ _))⟩
  have near : ∀ {N : Set ℂ} {c : ℝ} {z w : ℂ}, Convex ℝ N → IsOpen N → N ⊆ Sr m → (∀ z ∈ N, |α z - c| < π/2) → z ∈ N → w ∈ N →
      z ∈ U → w ∈ U → z ≠ w → |L z w - c| < π/2 := by
    intro N c z w hN hNo hNS hc hz hw hzU hwU hne
    exact secant_near hLU (inter_subset_right (s := N)) (fun z hz => hLd z hz.2) (hN.inter hUc) (hNo.inter hUo) (hd.mono (inter_subset_left.trans hNS))
      (fun z hz => hα.2 z (hNS hz.1)) (fun z hz => hc z hz.1) ⟨hz, hzU⟩ ⟨hw, hwU⟩ hne
  have L1 : |L a₀ b₀ - 0| < π/2 := near c1 (isOpen_ball.inter hSo) inter_subset_right (fun z hz => (b1 hz).1) ha₀ hb₀ ya yb
    fun e => by have := o1.1; rw [e] at this; exact lt_irrefl _ this
  have L2 : |L a' b - n * fullTurn| < π/2 := near c2 (isOpen_ball.inter hSo) inter_subset_right (fun z hz => (b2 hz).1) ha' hb ya' ybu
    fun e => by have := o2.1; rw [e] at this; exact lt_irrefl _ this
  have r1 := abs_lt.1 (arg_small (show 0 < (f a₀ - f b₀).re by rw [Complex.sub_re]; linarith [o1.2]))
  have r2 := abs_lt.1 (arg_small (show 0 < (a₀ - b₀).re by rw [Complex.sub_re]; linarith [o1.1]))
  have r3 := abs_lt.1 (arg_small (show 0 < (f a' - f b).re by rw [Complex.sub_re]; linarith [o2.2]))
  have r4 := abs_lt.1 (arg_small (show 0 < (a' - b).re by rw [Complex.sub_re]; linarith [o2.1]))
  have L1' := abs_lt.1 L1
  have L2' := abs_lt.1 L2
  have ek : k (a₀, b₀) = k (a', b) := by rw [← s1, s2, s3, s4]
  have kint : ∃ j : ℤ, k (a₀, b₀) = j * fullTurn := by
    have h1 := (hLU.2 a₀ ya b₀ yb (fun e => by have := o1.1; rw [e] at this; exact lt_irrefl _ this)).1
    have h2 : (a₀ - b₀) ≠ 0 := fun e => by have := r2; have h := o1.1; rw [sub_eq_zero.1 e] at h; exact lt_irrefl _ h
    have h3 : (f a₀ - f b₀) ≠ 0 := fun e => by have h := o1.2; rw [sub_eq_zero.1 e] at h; exact lt_irrefl _ h
    have h4 := argDiv (N27_1Fin.argOf_arg h3) (N27_1Fin.argOf_arg h2)
    rw [show (f a₀ - f b₀) / (a₀ - b₀) = (f b₀ - f a₀) / (b₀ - a₀) by rw [← neg_sub, ← neg_sub b₀, neg_div_neg_eq]] at h4
    exact N27_1Fin.argOf_diff h1 h4
  obtain ⟨j, hj⟩ := kint
  have hft : fullTurn = 2 * π := rfl
  have ka : k (a₀, b₀) = L a₀ b₀ - ((f a₀ - f b₀).arg - (a₀ - b₀).arg) := rfl
  have kb : k (a', b) = L a' b - ((f a' - f b).arg - (a' - b).arg) := rfl
  have j0 : j = 0 := by
    have h1 : (j:ℝ) * (2*π) < 1 * (2*π) := by rw [← hft, ← hj, hft, ka]; linarith [L1'.2, r1.1, r2.2]
    have h2 : (-1) * (2*π) < (j:ℝ) * (2*π) := by rw [← hft, ← hj, hft, ka]; linarith [L1'.1, r1.2, r2.1]
    have h1' : (j:ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
    have h2' : (-1:ℝ) < j := lt_of_mul_lt_mul_right h2 (by positivity)
    have : j < 1 := by exact_mod_cast h1'
    have : -1 < j := by exact_mod_cast h2'
    omega
  rw [ek, j0, Int.cast_zero, zero_mul, kb] at hj
  rw [hft] at L2'
  have h1 : (n:ℝ) * (2*π) < 1 * (2*π) := by linarith [L2'.1, r3.2, r4.1]
  have h2 : (-1) * (2*π) < (n:ℝ) * (2*π) := by linarith [L2'.2, r3.1, r4.2]
  have h1' : (n:ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h2' : (-1:ℝ) < n := lt_of_mul_lt_mul_right h2 (by positivity)
  have : n < 1 := by exact_mod_cast h1'
  have : -1 < n := by exact_mod_cast h2'
  omega

end IGBlueprint.Lib.N79_1Dlp
