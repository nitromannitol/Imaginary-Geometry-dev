import IGBlueprint.Lib.N11_4ScaLan

/-!
# Node 11.4, `CarryStep`: the walls of the two walks

`val₁`, `read₁'`, `bdd₁`: the wall beside the middle, for the first walk. `val₂`, `read₂'`, `bdd₂`: the turned remaining wall, for the second walk;
a remaining wall is nowhere positive, so on a positive wall the second walk has the value zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal

namespace IGBlueprint.Lib.N11_4Sca

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdp IGBlueprint.Lib.N7_4
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sda (pch Beside)
open IGBlueprint.Lib.N9_3Fin (Rim rim_real)
open IGBlueprint.Lib.N10_7Fin (rim_trace exists_disk sgn abs_sgn)
open IGBlueprint.Lib.N12_2Fin (bp bp_cont near_iff)

variable {A : Scheme} {Φ : Strand A} {x y a : Curve} {u v : Wall} {s : Side}

/-! ### Walls -/

/-- The values of a wall are bounded. -/
theorem val_bound (u : Wall) : ∃ B : ℝ, 0 ≤ B ∧ ∀ r, |u.val r| ≤ B := by
  refine ⟨|u.bottom| + ∑ i, |u.diff i|, by positivity, fun r => ?_⟩
  unfold Wall.val
  refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- A value is taken again close to the right, off a finite set. -/
theorem val_again (u : Wall) (r : ℝ) {S : Set ℝ} (hS : S.Finite) {b : ℝ} (hb : r < b) : ∃ z ∈ Ioo r b, z ∉ S ∧ u.val z = u.val r := by
  obtain ⟨c, hc, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right u r)
  obtain ⟨z, hz, hz'⟩ := (Ioo_infinite (lt_min hc hb : r < min c b)).exists_notMem_finite hS
  exact ⟨z, ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩, hz', h ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩⟩

theorem step_fin (v : Wall) : {z : ℝ | ∃ m ∈ v.steps, m.1 = z⁻¹}.Finite := by
  refine ((Set.Finite.image (fun m : ℝ × ℝ => m.1⁻¹) (List.finite_toSet v.steps))).subset ?_
  rintro z ⟨m, hm, e⟩
  exact ⟨m, hm, by show m.1⁻¹ = z; rw [e, inv_inv]⟩

theorem flip_nonneg (hv : v.valid) (h : ∀ r, 0 ≤ r → v.val r ≤ 0) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ v.flip.val r := by
  obtain ⟨z, hz, h1, h2⟩ := val_again v.flip r (step_fin v) (lt_add_one r)
  have z0 : 0 < z := hr.trans_lt hz.1
  rw [← h2, flip_val' hv z0 fun m hm e => h1 ⟨m, hm, e⟩]
  linarith [h _ (inv_nonneg.2 z0.le)]

theorem flip_diff (hv : v.valid) (h : ∀ i, v.diff i ≠ 0) (i : v.flip.Idx) : v.flip.diff i ≠ 0 := by
  have h1 : ∀ m ∈ v.flip.steps, m.2 ≠ 0 := by
    rw [N8_1Fin.flip_eq hv]
    intro m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    obtain ⟨j, hj⟩ := List.get_of_mem (List.mem_reverse.1 hm')
    have h2 := h j
    unfold Wall.diff at h2
    rw [hj] at h2
    exact h2
  exact h1 _ (List.get_mem _ i)

theorem flip_len (hv : v.valid) : v.flip.steps.length = v.steps.length := by
  rw [N8_1Fin.flip_eq hv, List.length_map, List.length_reverse]

/-- The marks of the wall are not in the windows without marks. -/
theorem mark_far {P : Profile} (hp : P.valid) {d : ℝ} (hd : P.clearEnds d) (e : End) (s : Side) (i : (P.wall s).Idx) : bp s ((P.wall s).pos i) ∉ e.near d := by
  intro h
  have ht := (hp.1 s).2 i
  have hl : level (bp s ((P.wall s).pos i)) = Real.log ((P.wall s).pos i) := by
    show Real.log ‖((s.sign * (P.wall s).pos i : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sgn, abs_of_pos ht]
  have h2 := abs_lt.1 (hd.2 s i)
  rcases near_iff.1 h with h1 | ⟨-, -, h1⟩
  · cases e
    · have h3 : bp s ((P.wall s).pos i) = realPt 0 := h1.trans realPt_zero.symm
      exact ht.ne' ((mul_eq_zero.1 (realPt_inj h3)).resolve_left (sign_ne _))
    · exact OnePoint.coe_ne_infty _ h1
  · rw [hl] at h1
    cases e
    · have h1 : d < -1 * Real.log ((P.wall s).pos i) := h1
      linarith [h2.1]
    · have h1 : d < 1 * Real.log ((P.wall s).pos i) := h1
      linarith [h2.2]

/-! ### The first walk -/

theorem val₁ (hp : Φ.p.valid) (hx : Middle x) {ρ : ℝ} (hd : Φ.p.clearEnds ρ) (e : End) :
    (∀ r : ℝ, 0 < r → pch Φ.s x (bp Φ.s r) ∈ e.near ρ → (Φ.u.inSide (incident x Φ.s.sign)).val r = e.wallValue Φ.u) ∧
      ∀ j, pch Φ.s x (bp Φ.s ((Φ.u.inSide (incident x Φ.s.sign)).pos j)) ∉ e.near ρ := by
  refine ⟨fun r hr h => N11_4Sdy.disk_val hp hd hx Φ.s hr h, fun j => ?_⟩
  obtain ⟨T, hT, hw⟩ := exists_disk hx Φ.s
  have hu : Φ.u.valid := hp.1 _
  have h1 : (Φ.u.inSide (incident x Φ.s.sign)).steps.get j ∈ (N8_1Fin.mvU T Φ.u).steps := by
    rw [← hw _ hu]; exact List.get_mem _ _
  obtain ⟨m, hm, e1⟩ := List.mem_map.1 h1
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have h2 : (Φ.u.inSide (incident x Φ.s.sign)).pos j = T (Φ.u.pos i) := by
    show ((Φ.u.inSide (incident x Φ.s.sign)).steps.get j).1 = T (Φ.u.steps.get i).1
    rw [← e1, hi]
  rw [h2, show pch Φ.s x (bp Φ.s (T (Φ.u.pos i))) = bp Φ.s (Φ.u.pos i) from hT.bank _ (hu.2 i).le]
  exact mark_far hp hd e Φ.s i

theorem side_bound (hu : u.valid) (hx : Middle x) (s : Side) {B : ℝ} (hB : ∀ r, |u.val r| ≤ B) (r : ℝ) :
    |(u.inSide (incident x s.sign)).val r| ≤ B := by
  obtain ⟨T, -, hw⟩ := exists_disk hx s
  rw [hw _ hu, show r = T (T.symm r) from (T.apply_symm_apply r).symm, N8_1Fin.mvU_val]
  exact hB _

/-! ### The second walk -/

local notation "θ" => N11_4Sge.thr Φ.s x a

theorem thr_cont (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) : ContinuousOn θ (closure half) :=
  (N11_4Sge.thr_ext (freeChord_of_middle hx Φ.s) (N11_4Sdo.free_bes B)).choose_spec.1.2

theorem thr_bp (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) : Continuous fun t => θ (bp Φ.s.opp t) :=
  (thr_cont hx B).comp_continuous (bp_cont _) fun _ => realPt_mem _

/-- The value of the turned wall in a window without marks, read at a point close by. -/
theorem flip_core (hp : Φ.p.valid) (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) {ρ : ℝ} (hd : Φ.p.clearEnds ρ) (e : End) {r : ℝ} (hr : 0 < r)
    (hn : θ (bp Φ.s.opp r) ∈ e.near ρ) {Q : Sph → Prop} (hQ : ∀ᶠ t : ℝ in 𝓝 r, Q (θ (bp Φ.s.opp t))) :
    (v.flip.val r = -e.wallValue Φ.u ∧ ∃ w : ℝ, 0 < w ∧ Q (pch Φ.s x (bp Φ.s w))) ∨
      (v.flip.val r = 0 ∧ ∃ z : ℝ, 0 < z ∧ (∀ᶠ q : ℝ in 𝓝 z, 0 < q ∧ Q (pch Φ.s x ((incident a Φ.s.opp.sign).chart (bp Φ.s q)))) ∧
        ¬ ∀ᶠ q in 𝓝 z, (incident a Φ.s.opp.sign).chart (realPt (Φ.s.sign*q)) ∈ Φ.s.physicalRay) := by
  obtain ⟨z, z0, h1, h2⟩ := N11_4Sdo.flip_pick B hr (Q := fun p => p ∈ e.near ρ ∧ Q p)
    (((thr_bp hx B).continuousAt.eventually ((N10_9Fin.isOpen_near _ _).mem_nhds hn)).and hQ)
  by_cases h3 : ∀ᶠ q in 𝓝 z, (incident a Φ.s.opp.sign).chart (realPt (Φ.s.sign*q)) ∈ Φ.s.physicalRay
  · left
    obtain ⟨-, h5, h6⟩ := h2.self_of_nhds
    obtain ⟨w', hw', e1⟩ := h3.self_of_nhds
    obtain ⟨e2, w0⟩ := N11_4Sdo.bp_ray hw'
    have e3 : (incident a Φ.s.opp.sign).chart (bp Φ.s z) = bp Φ.s |w'| := e1.symm.trans e2
    rw [e3] at h5 h6
    refine ⟨?_, _, w0, h6⟩
    have e4 : |(incident a Φ.s.opp.sign).atReal (Φ.s.sign * z)| = |w'| := by
      unfold Pocket.atReal
      rw [← e1]
      show |((w' : ℝ) : ℂ).re| = _
      rw [Complex.ofReal_re]
    rw [h1, ite_eq_left h3, e4]
    exact congrArg Neg.neg (N11_4Sdy.disk_val hp hd hx Φ.s w0 h5)
  · right
    refine ⟨by rw [h1, ite_eq_right h3, neg_zero], z, z0, h2.mono fun q hq => ⟨hq.1, hq.2.2⟩, h3⟩

/-- Where the chart runs along the wall. -/
theorem flip_on (hp : Φ.p.valid) (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) {ρ : ℝ} (hd : Φ.p.clearEnds ρ) (e : End) {r : ℝ} (hr : 0 < r)
    (hn : θ (bp Φ.s.opp r) ∈ e.near ρ) (hw : ∀ᶠ t : ℝ in 𝓝 r, θ (bp Φ.s.opp t) ∈ closure Φ.s.physicalRay) : v.flip.val r = -e.wallValue Φ.u := by
  rcases flip_core hp hx B hd e hr hn hw with h | ⟨-, z, -, h1, h2⟩
  · exact h.1
  · refine (h2 (h1.mono fun q hq => ?_)).elim
    obtain ⟨w, hw, e1⟩ := N11_4Sdo.on_ray hx B hq.1 hq.2
    rw [show (incident a Φ.s.opp.sign).chart (realPt (Φ.s.sign*q)) = bp Φ.s w from e1]
    exact N11_4Sdj.bp_ray hw

/-- Off the wall. -/
theorem flip_off (hp : Φ.p.valid) (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) {ρ : ℝ} (hd : Φ.p.clearEnds ρ) (e : End) {r : ℝ} (hr : 0 < r)
    (hn : θ (bp Φ.s.opp r) ∈ e.near ρ) (hw : θ (bp Φ.s.opp r) ∉ closure Φ.s.physicalRay) : v.flip.val r = 0 := by
  rcases flip_core hp hx B hd e hr hn (Q := fun p => p ∉ closure Φ.s.physicalRay)
    ((thr_bp hx B).continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hw)) with ⟨-, w, w0, h⟩ | h
  · refine (h ?_).elim
    rw [N10_7Fin.closure_ray, ← (N11_4Sdo.pch_rim hx Φ.s).1]
    exact mem_image_of_mem _ (N11_4Sdo.ray_rim (N11_4Sdj.bp_ray w0))
  · exact h.1

/-- The value near the first end of the second walk. -/
theorem val₂ (hp : Φ.p.valid) (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) (hle : ∀ r, 0 ≤ r → v.val r ≤ 0) {ρ : ℝ} (hd : Φ.p.clearEnds ρ) (e : End)
    (hy : e.wallValue Φ.u < 0 → y.trace ∩ e.near ρ ⊆ closure Φ.s.physicalRay) (hT : θ '' Rim Φ.s.opp = y.trace) :
    (∀ r : ℝ, 0 < r → θ (bp Φ.s.opp r) ∈ e.near ρ → v.flip.val r = max 0 (-e.wallValue Φ.u)) ∧
      ∀ j, θ (bp Φ.s.opp (v.flip.pos j)) ∉ e.near ρ := by
  have key : ∀ r : ℝ, 0 < r → θ (bp Φ.s.opp r) ∈ e.near ρ → v.flip.val r = max 0 (-e.wallValue Φ.u) := by
    intro r hr hn
    have h0 := flip_nonneg B.valid hle hr.le
    rcases lt_or_ge (e.wallValue Φ.u) 0 with h | h
    · rw [max_eq_right (by linarith)]
      refine flip_on hp hx B hd e hr hn ?_
      filter_upwards [(thr_bp hx B).continuousAt.eventually ((N10_9Fin.isOpen_near _ _).mem_nhds hn), lt_mem_nhds hr] with t ht t0
      refine hy h ⟨?_, ht⟩
      rw [← hT]; exact mem_image_of_mem _ (N11_4Sdo.ray_rim (N11_4Sdj.bp_ray t0))
    · rw [max_eq_left (by linarith)]
      rcases flip_core hp hx B hd e hr hn (Q := fun _ => True) (Eventually.of_forall fun _ => trivial) with h1 | h1
      · linarith [h1.1]
      · exact h1.1
  refine ⟨key, fun j hn => ?_⟩
  have hv := Wall.valid_flip B.valid
  have hr := hv.2 j
  obtain ⟨b, c, hbc, h1⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (((thr_bp hx B).continuousAt.eventually ((N10_9Fin.isOpen_near _ _).mem_nhds hn)).and (lt_mem_nhds hr))
  exact N10_7Fin.no_jump hv (flip_diff B.valid B.steps) (v := max 0 (-e.wallValue Φ.u))
    (Eventually.of_forall fun r hr => key r (h1 hr).2 (h1 hr).1) _ (List.get_mem _ j) hbc

/-- The readings in the whole window. -/
theorem read₂' (hp : Φ.p.valid) (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) (hle : ∀ r, 0 ≤ r → v.val r ≤ 0) {ρ : ℝ} (hd : Φ.p.clearEnds ρ) (e : End)
    {r : ℝ} (hr : 0 < r) (hn : θ (bp Φ.s.opp r) ∈ e.near ρ) :
    ((∀ᶠ u : ℝ in 𝓝 (Φ.s.opp.sign * r), θ (realPt u) ∈ closure Φ.s.physicalRay) → v.flip.val r = max 0 (-e.wallValue Φ.u)) ∧
      (θ (bp Φ.s.opp r) ∉ closure Φ.s.physicalRay → v.flip.val r = 0) := by
  refine ⟨fun h => ?_, flip_off hp hx B hd e hr hn⟩
  have h1 := flip_on hp hx B hd e hr hn
    (((continuous_const.mul continuous_id).continuousAt : ContinuousAt (fun t : ℝ => Φ.s.opp.sign * t) _).eventually h)
  have h0 := flip_nonneg B.valid hle hr.le
  rw [h1] at h0 ⊢
  exact (max_eq_right h0).symm

theorem bdd₂ (hp : Φ.p.valid) (hx : Middle x) (B : Beside Φ.s Φ.u x y a v) {b : ℝ} (hb : 0 ≤ b) (hB : ∀ r, |Φ.u.val r| ≤ b) {n : ℕ} (hn : v.steps.length ≤ n) :
    v.flip.bounded n b := by
  refine ⟨(flip_len B.valid).trans_le hn, fun r hr => ?_⟩
  obtain ⟨z, hz, -, h2⟩ := val_again v.flip r finite_empty (lt_add_one r)
  rw [← h2]
  obtain ⟨q, -, h3, -⟩ := N11_4Sdo.flip_pick B (hr.trans_lt hz.1) (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
  rw [h3, abs_neg]
  split_ifs
  · exact side_bound (hp.1 _) hx _ hB _
  · rw [abs_zero]; exact hb

end IGBlueprint.Lib.N11_4Sca
