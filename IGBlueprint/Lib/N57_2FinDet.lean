import IGBlueprint.Lib.N57_2FinOcc
import IGBlueprint.Lib.N57_2FinLoc
import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N54_1FinHit
import IGBlueprint.Lib.N40_2CorGlue

/-!
# Node 57.2: the banks are a function of the past and of the later banks

`det`: two rooted paths with the same past and the same later banks have the same banks. `piece_tr`: the piece of the path in the image of a later disk is
the image of the later piece, if the two ends of the disk are not on the past.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

local notation "I" => unitInterval

theorem ph_congr {W W' : Angle} {T : ℝ≥0} (h : ∀ u ≤ T, W u = W' u) : ph W T = ph W' T := by
  funext w
  unfold ph
  rw [N28_1Fin.radialCoverInv_congr (N23_1.radialInv_eq_of_prefix fun u hu => h u hu), h T le_rfl, h 0 bot_le]

theorem Ph_congr {W W' : Angle} {T : ℝ≥0} (h : ∀ u ≤ T, W u = W' u) : Ph W T = Ph W' T := by
  funext x; unfold Ph; rw [ph_congr h]

theorem lc_congr {r r' : Radial} {T : ℝ≥0} (h : ∀ u ≤ T, r.W u = r'.W u) {t : ℝ≥0} (ht : t ≤ T) : lc r t = lc r' t := by
  unfold lc
  rw [N40_2Cor.coverTip_congr fun u (hu : u ≤ t) => h u (hu.trans ht), h 0 bot_le]

variable {r r₂ r' r₂' : Radial} {T : ℝ≥0} {v' : ℂ} {Z Z₂ Z' : BankPair}

/-- The image of an open set of the half-plane, away from the past, is open. -/
theorem Ph_open {W : Angle} (hA : AllGen W) {V : Set Sph} (hV : IsOpen V) (hs : V ⊆ half) : IsOpen (Ph W T '' V) := by
  refine N47_2Fin.open_image hV (fun h => N17_2Comp.pole_not_mem_half (hs h)) (fun x hx y hy e => ?_) fun z hz => Ph_conf hA (hs hz)
  exact Ph_inj hA (subset_closure (hs hx)) (subset_closure (hs hy)) e fun _ => half_free hA (hs hx)

theorem split_trace (hw : Whole r) (hA : AllGen r.W) (S : Stp r T r' v' Z') : (liftC r).trace ⊆ (fun t => wp (lc r t)) '' Icc 0 T ∪ Ph r.W T '' (liftC r').trace ∧
    (fun t => wp (lc r t)) '' Icc 0 T ⊆ (liftC r).trace ∧ Ph r.W T '' (liftC r').trace ⊆ (liftC r).trace := by
  obtain ⟨a, ha, h1, -, h3⟩ := lift_tail hA S.gen S.later hw S.whole
  have hc : (liftC r').trace ⊆ closure half := (lift_ok S.whole S.gen v' S.start).1.2.2.1
  have h4 : ((liftC r').map (Ph r.W T)).trace = Ph r.W T '' (liftC r').trace := N54_1Fin.trace_map_on ((Ph_cont hA).mono hc)
  have h5 : ((liftC r).part a 1).trace = (liftC r).run '' Icc a 1 := N15_1.trace_part _ ha.1 ha.2 le_rfl
  rw [h1, h4] at h5
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_total x a with h | h
    · left; rw [← h3]; exact ⟨x, ⟨hx.1, h⟩, rfl⟩
    · right; rw [h5]; exact ⟨x, ⟨h, hx.2⟩, rfl⟩
  · rw [← h3]; exact image_mono (Icc_subset_Icc_right ha.2)
  · rw [h5]; exact image_mono (Icc_subset_Icc_left ha.1)

/-- One band contains the other. -/
theorem det_sub (hw : Whole r) (hA : AllGen r.W) (hw₂ : Whole r₂) (hA₂ : AllGen r₂.W) (hW : ∀ u ≤ T, r.W u = r₂.W u)
    (S : Stp r T r' v' Z') (S₂ : Stp r₂ T r₂' v' Z') (hZ : Is Z (liftC r)) (hZ₂ : Is Z₂ (liftC r₂)) : Z.closed ⊆ Z₂.closed := by
  have hF := band_closed Z₂
  have hFc : IsPreconnected Z₂.closedᶜ := hZ₂.ord.2.2.2.2.2.2.2.2.2.2.2.1.isPreconnected
  have hsF : north (-1) ∉ Z₂.closed := fun h => south_out (hZ₂.sub h)
  have ht₂ : (liftC r₂).trace ⊆ Z₂.closed := trace_closed (pre_of_ordered hZ₂.ord)
  obtain ⟨a1, -, -⟩ := split_trace hw hA S
  obtain ⟨-, b2, b3⟩ := split_trace hw₂ hA₂ S₂
  have hP' := pre_of_ordered S.is.ord
  have hP₂' := pre_of_ordered S₂.is.ord
  have key : (liftC r).trace ⊆ Z₂.closed := by
    refine a1.trans (union_subset ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      refine ht₂ (b2 ⟨t, ht, ?_⟩)
      show wp _ = wp _; rw [lc_congr hW ht.2]
    · rintro _ ⟨x, hx, rfl⟩
      rw [Ph_congr hW]
      have hrim : Ph r₂.W T '' Z'.rim ⊆ Z₂.closed := (image_mono (rim_trace hP₂')).trans (b3.trans ht₂)
      rcases trace_closed hP' hx with h | h
      · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 h
        by_contra hn
        have hCh := S.is.disk C hC
        have hCo : IsOpen C.U := disk_open hC
        have hD := Ph_open hA₂ (T := T) hCo hCh
        have h1 : Z₂.closedᶜ ⊆ Ph r₂.W T '' C.U := by
          refine N14_1.subset_of_frontier hFc hD (fun y hy hf => ?_) ⟨_, hn, ⟨x, hxC, rfl⟩⟩
          rw [hD.frontier_eq] at hf
          have hcl : closure (Ph r₂.W T '' C.U) ⊆ Ph r₂.W T '' closure C.U := by
            refine closure_minimal (image_mono subset_closure) ?_
            exact (isClosed_closure.isCompact.image_of_continuousOn ((Ph_cont hA₂).mono (closure_mono hCh))).isClosed
          obtain ⟨z, hz, rfl⟩ := hcl hf.1
          by_cases hzC : z ∈ C.U
          · exact hf.2 ⟨z, hzC, rfl⟩
          · exact hy (hrim ⟨z, front_rim hC (by rw [hCo.frontier_eq]; exact ⟨hz, hzC⟩), rfl⟩)
        obtain ⟨z, hz, e⟩ := h1 hsF
        exact south_out (e ▸ subset_closure (Ph_half hA₂ (hCh hz)))
      · exact hrim ⟨x, h, rfl⟩
  rw [hZ.fill]
  unfold coverFill
  rw [compl_subset_comm]
  exact hFc.subset_connectedComponentIn hsF (compl_subset_compl.2 key)

/-- **The banks are determined by the past and the later banks.** -/
theorem det {u : ℂ} (h0 : r.W 0 = 2 * u.arg) (h0₂ : r₂.W 0 = 2 * u.arg) (hw : Whole r) (hA : AllGen r.W) (hw₂ : Whole r₂) (hA₂ : AllGen r₂.W) (hW : ∀ u ≤ T, r.W u = r₂.W u)
    (S : Stp r T r' v' Z') (S₂ : Stp r₂ T r₂' v' Z') (hZ : Is Z (liftC r)) (hZ₂ : Is Z₂ (liftC r₂)) : Z = Z₂ :=
  banks_eq' hZ.ord hZ₂.ord
    (((lift_ok hw hA u h0).1.2.1).trans ((lift_ok hw₂ hA₂ u h0₂).1.2.1).symm)
    ((lift_end hA hw).trans (lift_end hA₂ hw₂).symm)
    (fun C hC hp => N17_2Comp.pole_not_mem_half (hZ.disk C hC hp))
    ((det_sub hw hA hw₂ hA₂ hW S S₂ hZ hZ₂).antisymm (det_sub hw₂ hA₂ hw hA (fun u hu => (hW u hu).symm) S₂ S hZ₂ hZ))

/-- The piece of the image of a curve between points which have one preimage. -/
theorem between_map {c : Curve} {Φ : SphereMap} (hc : ContinuousOn Φ c.trace) {p q : Sph} (hp : p ∈ c.trace) (hq : q ∈ c.trace)
    (hpu : ∀ x ∈ c.trace, Φ x = Φ p → x = p) (hqu : ∀ x ∈ c.trace, Φ x = Φ q → x = q) (hle : c.firstTime {p} ≤ c.firstTime {q}) :
    Φ p ∈ (c.map Φ).trace ∧ Φ q ∈ (c.map Φ).trace ∧ (c.map Φ).firstTime {Φ p} ≤ (c.map Φ).firstTime {Φ q} ∧
      (c.map Φ).between (Φ p) (Φ q) = (c.between p q).map Φ := by
  have hF : ContinuousOn (fun s => Φ (c.run s)) I := hc.comp (N17_2Window.continuous_run c).continuousOn fun t ht => run_mem c ht
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hr : ∀ u ∈ Icc (0:ℝ) 1, (c.map Φ).run (φ u) = Φ (c.run u) := hφ.run
  have hfirst : ∀ p ∈ c.trace, (∀ x ∈ c.trace, Φ x = Φ p → x = p) → (c.map Φ).firstTime {Φ p} = φ (c.firstTime {p}) ∧ Φ p ∈ (c.map Φ).trace := by
    intro p hp hu
    have h1 := N4_1.firstTime_mem c {p}
    have h2 := first_run hp
    have hz' : Φ p ∈ (c.map Φ).trace := ⟨_, hφ.maps h1, by rw [hr _ h1, h2]⟩
    refine ⟨le_antisymm (N4_1.firstTime_le (hφ.maps h1) (by rw [hr _ h1, h2]; rfl)) ?_, hz'⟩
    obtain ⟨x, hx, e⟩ := hφ.surj (N4_1.firstTime_mem (c.map Φ) {Φ p})
    have h3 := first_run hz'
    rw [← e, hr x hx] at h3
    rw [← e]
    exact hφ.mono h1 hx (N4_1.firstTime_le hx (hu _ (run_mem c hx) h3))
  obtain ⟨e1, m1⟩ := hfirst p hp hpu
  obtain ⟨e2, m2⟩ := hfirst q hq hqu
  have hpI := N4_1.firstTime_mem c {p}
  have hqI := N4_1.firstTime_mem c {q}
  refine ⟨m1, m2, by rw [e1, e2]; exact hφ.mono hpI hqI hle, ?_⟩
  unfold Curve.between
  rw [e1, e2]
  have hsub : Icc (c.firstTime {p}) (c.firstTime {q}) ⊆ I := Icc_subset_Icc hpI.1 hqI.2
  have h1 : ContinuousOn (fun s => c.run (c.firstTime {p} + (c.firstTime {q} - c.firstTime {p}) * s)) I :=
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  rw [part_of hle (hφ.cont.mono hsub) (hφ.mono.mono hsub) fun t ht => hr t (hsub ht)]
  refine (map_ofFun h1 (hc.mono ?_)).symm
  rintro _ ⟨s, hs, rfl⟩
  exact run_mem c (hsub (aff_mem hle hs))

/-- **The piece of the path in the image of a later disk.** -/
theorem piece_tr {u : ℂ} (h0 : r.W 0 = 2 * u.arg) (hw : Whole r) (hA : AllGen r.W) (S : Stp r T r' v' Z') {C : Chamber} (hC : C ∈ Z'.disks)
    (he : C.enter ≠ pt 0 ∧ ph r.W T (wc C.enter) ∉ Str r.W T) (hl : C.leave ≠ pt 0 ∧ ph r.W T (wc C.leave) ∉ Str r.W T) :
    (C.image (Ph r.W T)).piece (liftC r) = (C.piece (liftC r')).map (Ph r.W T) := by
  obtain ⟨a, ha, h1, h2, h3⟩ := lift_tail hA S.gen S.later hw S.whole
  have hP := pre_of_ordered S.is.ord
  have hcl : (liftC r').trace ⊆ closure half := (lift_ok S.whole S.gen v' S.start).1.2.2.1
  obtain ⟨m1, m2, hlt, -⟩ := (hP.tiled.1 C hC).2
  have huniq : ∀ p ∈ (liftC r').trace, p ≠ pt 0 → ph r.W T (wc p) ∉ Str r.W T → ∀ x ∈ (liftC r').trace, Ph r.W T x = Ph r.W T p → x = p :=
    fun p hp h0 hn x hx e => (Ph_inj hA (hcl hp) (hcl hx) e.symm fun _ => hn).symm
  obtain ⟨k1, k2, k3, k4⟩ := between_map ((Ph_cont hA).mono hcl) m1 m2 (huniq _ m1 he.1 he.2) (huniq _ m2 hl.1 hl.2) hlt.le
  -- the image points are not on the past
  have hpast : ∀ p, p ≠ pt 0 → ph r.W T (wc p) ∉ Str r.W T → Ph r.W T p ∈ ((liftC r').map (Ph r.W T)).trace → a < 1 ∧ Ph r.W T p ∈ (liftC r).trace ∧
      (liftC r).firstTime {Ph r.W T p} ∈ Icc a 1 := fun p h0 hn hm => by
    have hno : Ph r.W T p ∉ (liftC r).run '' Icc 0 a := by
      rw [h3]
      rintro ⟨t, ht, e⟩
      unfold Ph at e
      rw [ite_eq_right h0] at e
      refine hn ⟨t, ht.2, 0, ?_⟩
      have := wp_inj e
      rw [← this]; unfold lc; simp
    rw [← h1, N15_1.trace_part _ ha.1 ha.2 le_rfl] at hm
    have hm' : Ph r.W T p ∈ (liftC r).trace := image_mono (Icc_subset_Icc_left ha.1) hm
    have hI := N4_1.firstTime_mem (liftC r) {Ph r.W T p}
    have hge : a < (liftC r).firstTime {Ph r.W T p} := by
      by_contra hle
      exact hno ⟨_, ⟨hI.1, not_lt.1 hle⟩, first_run hm'⟩
    exact ⟨hge.trans_le hI.2, hm', hge.le, hI.2⟩
  obtain ⟨ha1, n1, n2⟩ := hpast _ he.1 he.2 k1
  obtain ⟨-, n3, n4⟩ := hpast _ hl.1 hl.2 k2
  have hne : ∃ t ∈ I, (liftC r).run t ≠ (liftC r).run 0 := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => ?_⟩
    have h5 := (lift_ok hw hA u h0).1.2.1
    have h6 := lift_end hA hw
    rw [h6] at e
    exact (OnePoint.coe_ne_infty (0:ℂ)) (e.trans h5)
  obtain ⟨τ, hτ⟩ := exists_rest hne ha ⟨zero_le_one, le_rfl⟩ ha1
  rw [h1] at hτ
  have h7 : (liftC r).firstTime {Ph r.W T C.enter} ≤ (liftC r).firstTime {Ph r.W T C.leave} := by
    rw [hτ.first n1 n2, hτ.first n3 n4, hτ.le_iff n2 n4] at k3; exact k3
  show (liftC r).between (Ph r.W T C.enter) (Ph r.W T C.leave) = _
  rw [← hτ.between n1 n2 n3 n4 h7]
  exact k4

end IGBlueprint.Lib.N57_2Fin
