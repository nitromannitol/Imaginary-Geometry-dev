import IGBlueprint.Lib.N72_3FinLapSph

/-!
# Node 72.3: the band of the lifted path at the collision

`gm p r` is the lifted path in the coordinate of the cover. `cut_right`: the point one turn before the end is on the right wall (it is on the boundary of the
band, and by `left_false` not on the left side of a disk). `band_low`: the band lies below the line of the right wall or on it. `up_free`, `line_off`: the
hypotheses of `N72_3FinLapUni`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_3Fin.Lap

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N47_2Fin (run_mem trace_ends rim_trace trace_closed walk_closed pre_of_ordered arc_split mem_arc disk_closed)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed disk_rim disk_open)

variable {p : ConeProfile} {r : Radial}

/-- The lifted path in the coordinate of the cover. -/
def gm (p : ConeProfile) (r : Radial) (s : ℝ) : ℂ := -Complex.I * lg p r s

theorem up_gm (s : ℝ) : N62_7Fin.up (lg p r s) = dn (gm p r s) := rfl

variable (h : Good p r)
include h

theorem gm_loop : ∃ q, Loop (gm p r) q := by
  obtain ⟨q, hq, e⟩ := h.lg_end
  refine ⟨q, continuous_const.mul h.lg_cont, by unfold gm; rw [h.lg_zero, mul_zero], fun s => ?_, fun s hs s' hs' n en => ?_, hq, ?_⟩
  · have := h.lg_re s
    unfold gm; simp; exact this
  · have h1 : lg p r s = lg p r s' + n * (2 * π * Complex.I) := by
      unfold gm at en
      linear_combination Complex.I * en + (lg p r s - lg p r s') * Complex.I_sq
    have h2 := h.lg_same hs hs' (by rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
    rw [h2, left_eq_add, mul_eq_zero] at h1
    exact_mod_cast h1.resolve_right Complex.two_pi_I_ne_zero
  · unfold gm; rw [e]; linear_combination (-2 * π) * Complex.I_sq

theorem old_trace : (old p r).trace = dn '' (gm p r '' Icc 0 1) := by
  obtain ⟨φ, hφ⟩ := h.exists_clock
  rw [show (old p r).trace = _ from hφ.trace, image_image]; rfl

theorem old_fin : (old p r).finish = dn (gm p r 1) := by
  obtain ⟨φ, hφ⟩ := h.exists_clock
  exact hφ.finish

theorem old_ne0 : pt 0 ∉ (old p r).trace := h.old_lift.zero

variable {W : BankPair} (hW : W.encloses (old p r)) {q : ℝ} (L : Loop (gm p r) q)
include hW L

theorem cl_ne {x : Sph} (hx : x ∈ W.closed) : x ≠ pt 0 := fun e => by
  rw [hW.2.1, e] at hx
  exact N60_4Fin.zero_out h.old_lift.sub (old_ne0 h) hx

theorem cl_mem {x : Sph} (hx : x ∈ W.closed) : cu x ∈ fl (gm p r '' Icc 0 1) := by
  have h1 := cl_ne h hW L hx
  rw [hW.2.1, old_trace h] at hx
  exact cl_fl L.im_ge hx h1

theorem tr_cl {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dn (gm p r t) ∈ W.closed :=
  trace_closed (pre_of_ordered hW.1) (by rw [old_trace h]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩)

theorem wal_gm (s : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc (0 : ℝ) 1, wal W s u = gm p r t := by
  have h1 := rim_trace (pre_of_ordered hW.1) (rim_of (run_mem (W s) hu))
  rw [old_trace h] at h1
  obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h1
  exact ⟨t, ht, by unfold wal; rw [← e, cu_dn]⟩

/-- **The point one turn before the end is on the boundary of the band.** -/
theorem cut_rim : dn (gm p r q) ∈ W.rim := by
  have hfr : frontier W.closed = W.rim := hW.1.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hfr, frontier, (band_closed W).closure_eq]
  refine ⟨tr_cl h hW L ⟨L.mem.1, L.mem.2.le⟩, fun h1 => ?_⟩
  have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), dn (gm p r t - 2 * π) ∈ interior W.closed := by
    have h3 : Tendsto (fun t => dn (gm p r t - 2 * π)) (𝓝[<] 1) (𝓝 (dn (gm p r q))) := by
      have h4 := (dn_cont.comp (L.cont.sub continuous_const)).tendsto (x := (1 : ℝ)) (f := fun t => dn (gm p r t - 2 * π))
      simp only [L.fin, add_sub_cancel_right] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    exact h3.eventually (isOpen_interior.mem_nhds h1)
  obtain ⟨t, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have h5 := cl_mem h hW L (interior_subset h3)
  rw [cu_dn] at h5
  have h6 := (L.twice (n := 1) le_rfl h5 (by
    rw [Int.cast_one, mul_one, sub_add_cancel]; exact sub_fl ⟨t, ⟨h4.1.le, h4.2.le⟩, rfl⟩)).2
  exact L.new ⟨h4.1.le, h4.2⟩ (by rw [L.fin, ← h6, sub_add_cancel])

theorem wal_zero (s : Side) : wal W s 0 = gm p r 1 := by
  unfold wal
  rw [show (W s).run 0 = _ from (hW.1.1 s).2.1, old_fin h, cu_dn]

/-- A side which contains the cut point gives a wall in the sense of `Wl`. -/
theorem wal_wl {s : Side} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (e : wal W s a = gm p r q) : Wl (wal W s) a := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (W s).run t ≠ pt 0 := fun t ht => cl_ne h hW L (wal_mem t ht)
  have hz := wal_zero h hW L s
  refine ⟨fun t ht => ?_, fun t ht t' ht' e => (hW.1.1 s).1 ht ht' (cu_inj (hne t ht) (hne t' ht') e), ⟨lt_of_le_of_ne ha.1 fun h0 => ?_, ha.2⟩,
    by rw [hz, e, L.fin], ?_, fun t ht => ?_, fun t ht t' ht' n hn e' => ?_⟩
  · exact ((cu_cont (hne t ht)).comp (N17_2Window.continuous_run (W s)).continuousAt).continuousWithinAt
  · rw [← h0, hz] at e; exact L.new L.mem e.symm
  · unfold wal
    rw [show (W s).run 1 = _ from (hW.1.1 s).2.2, h.old_lift.start, cu_pole]
  · exact fl_im L.im_ge (cl_mem h hW L (wal_mem t ht))
  · rw [e]
    exact L.twice hn (cl_mem h hW L (wal_mem t ht)) (by rw [← e']; exact cl_mem h hW L (wal_mem t' ht'))

variable {s : Side} {a : ℝ} (hA : Wl (wal W s) a) (e : wal W s a = gm p r q)
include hA e

/-- A disk does not meet the line of a wall. -/
theorem disk_off {C : Chamber} (hC : C ∈ W.disks) {x : Sph} (hx : x ∈ C.U) : cu x ∉ range (gam (wal W s) a) := fun hr => by
  obtain ⟨u, hu, n, e1⟩ := hA.mem_range.1 hr
  have hu1 := hA.sub hu
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨hA.mem.1.le, hA.mem.2⟩
  have hxc : x ∈ W.closed := disk_closed hC (subset_closure hx)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, cu x ≠ wal W s t := fun t ht e2 => by
    have h1 := cu_inj (cl_ne h hW L hxc) (cl_ne h hW L (wal_mem t ht)) e2
    exact disjoint_left.1 (disk_rim hW.1 hC) hx (h1 ▸ rim_of (run_mem _ ht))
  have m1 := cl_mem h hW L (wal_mem (s := s) u hu1)
  have m2 := cl_mem h hW L hxc
  rcases lt_trichotomy n 0 with h1 | h1 | h1
  · have h2 := (L.twice (n := -n) (by omega) m2 (by rw [e1]; push_cast; rw [mul_neg, add_neg_cancel_right]; exact m1)).2
    exact key a ha1 (h2.trans e.symm)
  · subst h1; exact key u hu1 (by rw [e1]; simp)
  · obtain ⟨h2, h3⟩ := L.twice (n := n) (by omega) m1 (by rw [show cu ((W s).run u) = wal W s u from rfl, ← e1]; exact m2)
    refine key 0 ⟨le_rfl, zero_le_one⟩ ?_
    rw [wal_zero h hW L, L.fin, e1, show wal W s u = gm p r q from h3, h2]; simp

theorem disk_bdd : ∃ M : ℝ, ∀ x ∈ W.closed, ‖cu x‖ < M := by
  have h1 : IsCompact (cu '' W.closed) := (band_closed W).isCompact.image_of_continuousOn fun x hx => (cu_cont (cl_ne h hW L hx)).continuousWithinAt
  obtain ⟨M, hM⟩ := h1.isBounded.exists_norm_le
  exact ⟨M + 1, fun x hx => (hM _ ⟨x, hx, rfl⟩).trans_lt (lt_add_one M)⟩

omit hA e in
/-- **The cut point is on the right wall.** -/
theorem cut_right : ∃ a, Wl (wal W .right) a ∧ wal W .right a = gm p r q := by
  have key : dn (gm p r q) ∈ (W .right).trace → ∃ a, Wl (wal W .right) a ∧ wal W .right a = gm p r q := by
    rintro ⟨a, ha, e⟩
    have e1 : wal W .right a = gm p r q := by unfold wal; rw [e, cu_dn]
    exact ⟨a, wal_wl h hW L ha e1, e1⟩
  rcases cut_rim h hW L with h1 | h1
  · by_contra hn
    have h2 : dn (gm p r q) ∉ W.contacts := fun h2 => hn (key h2.2)
    obtain ⟨C, ⟨hC, h3⟩, -⟩ := hW.1.2.2.2.1 .left _ ⟨h1, h2⟩
    obtain ⟨a, ha, e⟩ := h1
    have e1 : wal W .left a = gm p r q := by unfold wal; rw [e, cu_dn]
    have hA := wal_wl h hW L ha e1
    obtain ⟨f, hf⟩ := hC.2.2.2
    have hU := hW.2.2.2 C hC
    obtain ⟨β, b1, b2, b3⟩ := bank_par hW.1 hC hf .left
    obtain ⟨M, hM⟩ := disk_bdd h hW L hA e1
    rw [← hf.2 .left] at h3
    obtain ⟨_, ⟨x, hx, rfl⟩, e2⟩ := h3
    have hx' : 0 < -x := by have : 0 < (-1 : ℝ) * x := hx; linarith
    refine hA.left_false (cha_diff hf.1 hU) (cha_inj hf.1 hU) (M := M) (fun w hw => hM _ (disk_closed hC (subset_closure (cha_mem hf.1 hU hw))))
      (fun w hw => disk_off h hW L hA e1 hC (cha_mem hf.1 hU hw)) b1 b2 (fun y hy => ?_) hx' ((hW.1.1 .left).1 (b2 _ hx') ha ?_)
    · have e3 : f (realPt (-y)) = (W .left).run (β y) := by rw [← b3 y hy]; congr 2; show -y = (-1) * y; ring
      have h4 := cha_tend hf.1 (-y) (by rw [e3]; exact cl_ne h hW L (wal_mem _ (b2 y hy)))
      rw [e3] at h4; exact h4
    · rw [← b3 _ hx', e, ← e2]; congr 2; show (-1) * -x = x; ring
  · exact key h1

omit hA e in
/-- **The band is on the lower side.** -/
theorem band_low {a : ℝ} (hA : Wl (wal W .right) a) (e : wal W .right a = gm p r q) {x : Sph} (hx : x ∈ W.closed) : cu x ∉ upSet (gam (wal W .right) a) := by
  have hd : ∀ C ∈ W.disks, ∀ y ∈ C.U, cu y ∈ downSet (gam (wal W .right) a) := fun C hC y hy => by
    obtain ⟨f, hf⟩ := hC.2.2.2
    have hU := hW.2.2.2 C hC
    obtain ⟨β, b1, b2, b3⟩ := bank_par hW.1 hC hf .right
    obtain ⟨M, hM⟩ := disk_bdd h hW L hA e
    have h1 := hA.right_down (cha_diff hf.1 hU) (cha_inj hf.1 hU) (M := M) (fun w hw => hM _ (disk_closed hC (subset_closure (cha_mem hf.1 hU hw))))
      (fun w hw => disk_off h hW L hA e hC (cha_mem hf.1 hU hw)) b1 b2 fun y hy => by
        have e3 : f (realPt y) = (W .right).run (β y) := by rw [← b3 y hy]; congr 2; show y = 1 * y; ring
        have h4 := cha_tend hf.1 y (by rw [e3]; exact cl_ne h hW L (wal_mem _ (b2 y hy)))
        rw [e3] at h4; exact h4
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hf.1.1.1.1.2.2.1.surjOn hy
    exact h1 hw
  have hc : ∀ C ∈ W.disks, ∀ y ∈ closure C.U, cu y ∉ upSet (gam (wal W .right) a) := fun C hC y hy => by
    refine hA.not_up ((((cu_cont (cl_ne h hW L (disk_closed hC hy))).continuousWithinAt (s := C.U)).mem_closure_image hy |> closure_mono ?_))
    rintro _ ⟨z, hz, rfl⟩; exact hd C hC z hz
  have hr : ∀ y ∈ (W .right).trace, cu y ∉ upSet (gam (wal W .right) a) := by
    rintro _ ⟨t, ht, rfl⟩ hu
    obtain ⟨-, -, d, c, -⟩ := hA.line.sides
    by_cases hta : t ≤ a
    · have h1 : wal W .right t ∈ (range (gam (wal W .right) a))ᶜ := by rw [← c]; exact Or.inl hu
      exact h1 (hA.mem_range.2 ⟨t, ⟨ht.1, hta⟩, 0, by simp⟩)
    · exact disjoint_left.1 d hu (hA.rest_down ⟨not_le.1 hta, ht.2⟩)
  rcases hx with hx | hx
  · obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hx
    exact hc C hC x (subset_closure h1)
  · rcases hx with hx | hx
    · by_cases h2 : x ∈ W.contacts
      · exact hr x h2.2
      · obtain ⟨C, ⟨hC, h3⟩, -⟩ := hW.1.2.2.2.1 .left _ ⟨hx, h2⟩
        obtain ⟨f, hf⟩ := hC.2.2.2
        rw [← hf.2 .left] at h3
        obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := h3
        refine hc C hC _ ?_
        have h4 := (hf.1.1.1.2 _ (N9_8.realPt_mem_closure_half y)).mono subset_closure |>.mem_closure_image (N9_8.realPt_mem_closure_half y)
        rwa [hf.1.1.1.1.2.2.1.image_eq] at h4
    · exact hr x hx

end IGBlueprint.Lib.N72_3Fin.Lap
