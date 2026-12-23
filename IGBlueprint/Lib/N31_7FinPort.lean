import IGBlueprint.Lib.N31_7FinNb
import IGBlueprint.Lib.N31_6FinArm

/-!
# Node 31.7: the port at which a nearby ray is attached

The rays are read in the log plane about the seed `v` of a third ray `e`. `exists_branch`: a branch of the logarithm on a
small set. `attached_of`: a ray which starts in a set with a branch and merges with `e` in this set has the port which the branch
shows. `ports`: in a flat neighbourhood of a point of `e` the port is the side of the seed. `same_port`: two rays which are joined
in a set off `e` have the same port.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {e : PlaneRay} {v u u' p : ℂ} {x x' : ℝ → ℂ} {N : Set ℂ} {φ : ℂ → ℂ} {c m n : ℤ}

/-- A branch of `log (w - v)`. -/
structure Br (v : ℂ) (N : Set ℂ) (φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn φ N
  val : ∀ w ∈ N, Complex.exp (φ w) + v = w

theorem exists_branch {w₀ : ℂ} (hw : Complex.exp w₀ + v = p) (hN : N ⊆ ball p (dist p v)) : ∃ φ, Br v N φ ∧ φ p = w₀ := by
  have hpv : p - v ≠ 0 := by rw [← hw, add_sub_cancel_right]; exact Complex.exp_ne_zero _
  have hs : ∀ w ∈ N, (w - v) / (p - v) ∈ Complex.slitPlane := fun w hw' => by
    have h1 : (w - v) / (p - v) = 1 + (w - p) / (p - v) := by field_simp; ring
    rw [h1]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 hpv), ← dist_eq_norm, ← dist_eq_norm]
    exact hN hw'
  refine ⟨fun w => w₀ + Complex.log ((w - v) / (p - v)), ⟨?_, fun w hw' => ?_⟩, ?_⟩
  · exact continuousOn_const.add (ContinuousOn.clog (by fun_prop) hs)
  · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs w hw')), eq_sub_of_add_eq hw]
    field_simp; ring
  · show w₀ + Complex.log ((p - v) / (p - v)) = w₀
    rw [div_self hpv, Complex.log_one, add_zero]

theorem turn_eq_zero {n : ℤ} (h : turn n = 0) : n = 0 := by
  unfold turn fullTurn at h
  have h4 : (n : ℂ) = 0 := by simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  exact_mod_cast h4

/-- Two lifts of one path which agree at one time. -/
theorem eq_of_lift {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ r, Complex.exp (f r) = Complex.exp (g r)) (r₀ : X) (h0 : f r₀ = g r₀) : ∀ r, f r = g r := by
  obtain ⟨n, hn⟩ := lifts_differ hf hg h r₀
  have h1 := hn r₀
  rw [h0, left_eq_add] at h1
  intro r; rw [hn r, h1, add_zero]

theorem ck_bot (hx : Ridge x u) : Tendsto (ck hx) atBot (𝓝[Ico 0 1] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun s => ⟨(ck_mem hx s).1.le, (ck_mem hx s).2⟩⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨s₀, h0⟩ := exists_ck hx (q := min (ε / 2) (1 / 2)) ⟨by positivity, by
    have := min_le_right (ε / 2) (1 / 2 : ℝ); linarith⟩
  filter_upwards [eventually_le_atBot s₀] with s hs
  have h1 := (ck_strictMono hx).monotone hs
  rw [h0] at h1
  have h2 := min_le_left (ε / 2) (1 / 2 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_pos (ck_mem hx s).1]
  linarith

/-- A lift read by a branch, from its start on. -/
theorem lift_branch (hx : Ridge x u) (hNo : IsOpen N) (hφ : Br v N φ) (hu : u ∈ N) {l : ℝ → ℂ} (hl : Lft (crv x u) v l)
    (h0 : l 0 = φ u + turn n) {t : ℝ} (ht : ∀ r ≤ t, x r ∈ N) : ∀ r ≤ t, l (ck hx r) = φ (x r) + turn n := by
  have : PreconnectedSpace (Iic t) := Subtype.preconnectedSpace isPreconnected_Iic
  obtain ⟨hc, hp⟩ := lift_path hx hl
  have h1 : Continuous fun r : Iic t => φ (x r) + turn n :=
    (hφ.cont.comp_continuous (hx.cont.comp continuous_subtype_val) fun r => ht r.1 r.2).add continuous_const
  obtain ⟨n', hn'⟩ := lifts_differ (f := fun r : Iic t => l (ck hx r)) (hc.comp continuous_subtype_val) h1 (fun r => by
    rw [exp_turn]
    exact add_right_cancel (b := v) ((congrFun hp r).trans (hφ.val _ (ht r r.2)).symm)) ⟨t, self_mem_Iic⟩
  have h2 : Tendsto (fun r => l (ck hx r)) atBot (𝓝 (l 0)) := (hl.cont 0 ⟨le_rfl, one_pos⟩).tendsto.comp (ck_bot hx)
  have h3 : Tendsto (fun r => φ (x r) + turn n + turn n') atBot (𝓝 (φ u + turn n + turn n')) :=
    (((hφ.cont.continuousAt (hNo.mem_nhds hu)).tendsto.comp hx.bot).add_const _).add_const _
  have h4 : l 0 = φ u + turn n + turn n' := by
    refine tendsto_nhds_unique h2 (h3.congr' ?_)
    filter_upwards [eventually_le_atBot t] with r hr
    exact (hn' ⟨r, hr⟩).symm
  rw [h0, left_eq_add] at h4
  intro r hr
  have h5 := hn' ⟨r, hr⟩
  rwa [h4, add_zero] at h5

/-- The start of a lift in a strip, read by a branch. -/
theorem start_eq (H : Hub e v) (hx : Ridge x u) (hφ : Br v N φ) (hu : u ∈ N) (hg : φ u + turn n ∈ Gap e c) {l : ℝ → ℂ}
    (hl : Good e v c (crv x u) l) : l 0 = φ u + turn n := by
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h1 := hl.lift.val 0 hz
  rw [run_zero hx] at h1
  have h2 : Complex.exp (l 0) = Complex.exp (φ u + turn n) := by
    rw [exp_turn]
    exact add_right_cancel (b := v) ((OnePoint.coe_injective h1).trans (hφ.val u hu).symm)
  obtain ⟨n', hn'⟩ := exists_turn h2
  have h3 := gapOnce e v H c _ n' hg (hn' ▸ hl.strip 0 hz)
  rw [hn', h3, turn_zero, add_zero]

/-- **The port shown by a branch.** -/
theorem attached_of (H : Hub e v) (hA : Arm e v x u) (hNo : IsOpen N) (hφ : Br v N φ) (hu : u ∈ N)
    (hg : φ u + turn n ∈ Gap e c) {s' t' : ℝ} (hm : Mat (pos e v) x s' t') (hx : ∀ r ≤ t', x r ∈ N)
    (he : φ (x t') = line e m s') {i : Fin 2} (hi : c + (i.val : ℤ) = m + n) : Attached e v c (crv x u) i := by
  obtain ⟨l, hl⟩ := stripLift e v x u H hA c
  refine ⟨l, hl, ?_⟩
  have h1 := lift_branch hA.ridge hNo hφ hu hl.lift (start_eq H hA.ridge hφ hu hg hl) hx t' le_rfl
  rw [he, ← line_turn, ← hi] at h1
  obtain ⟨F, hF⟩ := hm.symm
  let G := (ckI hA.ridge t').symm.trans F
  have : PreconnectedSpace (Ico (ck hA.ridge t') 1) := Subtype.preconnectedSpace isPreconnected_Ico
  refine tailed_of_iso (ck_mem hA.ridge t') G ?_
  refine eq_of_lift (X := Ico (ck hA.ridge t') 1)
    (hl.lift.cont.comp_continuous continuous_subtype_val fun r => ck_sub hA.ridge r)
    ((properLine H.nice _).cont.comp (continuous_subtype_val.comp G.continuous)) (fun r => ?_)
    ⟨ck hA.ridge t', le_rfl, (ck_mem hA.ridge t').2⟩ ?_
  · refine add_right_cancel (b := v) (OnePoint.coe_injective ((hl.lift.val r (ck_sub hA.ridge r)).trans ?_))
    rw [exp_line H.nice, run_ckI]
    exact congrArg pt (hF _).symm
  · have h2 : (ckI hA.ridge t').symm ⟨ck hA.ridge t', le_rfl, (ck_mem hA.ridge t').2⟩ = ⟨t', self_mem_Ici⟩ := by
      rw [OrderIso.symm_apply_eq]; exact Subtype.ext rfl
    have h3 : ((G ⟨ck hA.ridge t', le_rfl, (ck_mem hA.ridge t').2⟩ : Ici s') : ℝ) = s' := by
      show ((F ((ckI hA.ridge t').symm _) : Ici s') : ℝ) = s'
      rw [h2]; exact iso_base F
    show l (ck hA.ridge t') = line e _ (G _ : Ici s')
    rw [h3, h1]

/-! ### Two rays joined off the third one -/

theorem gap_open (he : Nice e) (c : ℤ) : IsOpen (Gap e c) :=
  (properLine he c).sides.1.inter (properLine he (c + 1)).sides.2.1

/-- A connected set off all lifts which meets a gap is in it. -/
theorem gap_of_conn (he : Nice e) {A : Set ℂ} (hA : IsPreconnected A) (hoff : ∀ m, Disjoint A (range (line e m)))
    {q : ℂ} (hq : q ∈ A) (hqg : q ∈ Gap e c) : A ⊆ Gap e c := by
  have key : ∀ m, A ⊆ upSet (line e m) ∨ A ⊆ downSet (line e m) := fun m => by
    obtain ⟨hU, hD, hdis, hcov, -⟩ := (properLine he m).sides
    refine hA.subset_or_subset hU hD hdis ?_
    rw [hcov]; exact fun w hw => disjoint_left.1 (hoff m) hw
  have h1 := (key c).resolve_right fun h => not_up_down he hqg.1 (subset_closure (h hq))
  have h2 := (key (c + 1)).resolve_left fun h => not_up_down he (h hq) (subset_closure hqg.2)
  exact fun w hw => ⟨h1 hw, h2 hw⟩

/-- **Two rays which are joined off `e` have the same port.** -/
theorem same_port (H : Hub e v) (hNo : IsOpen N) (hNc : IsPreconnected N) (hpN : p ∈ N) (hb : N ⊆ ball p (dist p v))
    (hNe : ∀ r, pos e v r ∉ N) (hA : Arm e v x u) (hA' : Arm e v x' u') (hu : u ∈ N) (hu' : u' ∈ N) (hj : Joined x x' N)
    {i j : Fin 2} (hi : Attached e v c (crv x u) i) (hi' : Attached e v c (crv x' u') j) : i = j := by
  obtain ⟨l, hl, ht⟩ := hi
  obtain ⟨l', hl', ht'⟩ := hi'
  have hpv : p ≠ v := fun h => by
    have := hb hpN
    rw [h, dist_self] at this
    exact absurd this (by simp)
  obtain ⟨φ, hφ, -⟩ := exists_branch (w₀ := Complex.log (p - v)) (by
    rw [Complex.exp_log (sub_ne_zero.2 hpv), sub_add_cancel]) hb
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨n, hn⟩ : ∃ n, l 0 = φ u + turn n := exists_turn (by
    have h1 := hl.lift.val 0 hz
    rw [run_zero hA.ridge] at h1
    exact add_right_cancel (b := v) ((OnePoint.coe_injective h1).trans (hφ.val u hu).symm))
  have hG : (fun w => φ w + turn n) '' N ⊆ Gap e c := by
    refine gap_of_conn H.nice (hNc.image _ (hφ.cont.add continuousOn_const)) (fun m => disjoint_left.2 ?_) ⟨u, hu, rfl⟩
      (by show φ u + turn n ∈ Gap e c; rw [← hn]; exact hl.gap)
    rintro _ ⟨w, hw, rfl⟩ ⟨r, hr⟩
    have h1 := exp_line (v := v) H.nice m r
    rw [hr] at h1
    change Complex.exp (φ w + turn n) + v = _ at h1
    rw [exp_turn, hφ.val w hw] at h1
    exact hNe r (h1 ▸ hw)
  have h0' := start_eq H hA'.ridge hφ hu' (hG ⟨u', hu', rfl⟩) hl'
  obtain ⟨s, t, hm, hs, ht₁⟩ := hj
  have e1 := lift_branch hA.ridge hNo hφ hu hl.lift hn hs s le_rfl
  have e2 := lift_branch hA'.ridge hNo hφ hu' hl'.lift h0' ht₁ t le_rfl
  obtain ⟨n', hsh⟩ := tailShift v x u x' u' l l' s t hA.ridge hA'.ridge hl.lift hl'.lift hm
  have cs := ck_mem hA.ridge s
  have ct := ck_mem hA'.ridge t
  have h5 := tailIndex e v H l l' _ _ n' _ _ ⟨cs.1.le, cs.2⟩ ⟨ct.1.le, ct.2⟩ ht ht' hsh
  have h6 : n' = 0 := by
    obtain ⟨E, hE⟩ := hsh
    have h7 : ((E ⟨_, le_rfl, cs.2⟩ : Ico (ck hA'.ridge t) 1) : ℝ) = ck hA'.ridge t := by
      refine le_antisymm ?_ (E ⟨_, le_rfl, cs.2⟩).2.1
      have h8 : E ⟨_, le_rfl, cs.2⟩ ≤ E (E.symm ⟨_, le_rfl, ct.2⟩) := E.monotone (E.symm ⟨_, le_rfl, ct.2⟩).2.1
      rw [E.apply_symm_apply] at h8
      exact h8
    have h9 := hE ⟨_, le_rfl, cs.2⟩
    rw [h7, e2, ← hm.pos] at h9
    change l (ck hA.ridge s) = _ at h9
    rw [e1, left_eq_add] at h9
    exact turn_eq_zero h9
  exact Fin.ext (by omega)

end IGBlueprint.Lib.N31_7Fin
