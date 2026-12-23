import IGBlueprint.Lib.N64_5FinBan
import IGBlueprint.Lib.N67_2FinTal
import IGBlueprint.Lib.N67_2FinDefs

/-!
# Node 68.4: the boundary of the cell near its root, in the cover

`back_pts`: near the new lift of the root there are points of the old lifted path which lie in the image of the boundary of the cell and in the occupied region of the joined
band. (The part `back` of the old bank is a boundary of the band which is changed; its points are not on the joined walks, except the contacts of the old band, which
contain no interval.) `past_near`: near the new lift of the root the old lifted path is visited only near its end. `Occ d`: the occupied region in the half-plane, an open set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N64_5Fin (Base exists_setup lapStep)
open IGBlueprint.Fusion (oldBanks changed joined inclusion)
open IGBlueprint.Fusion (old rPlus rMinus birthTimes)

variable {d : Fusion}

/-- The facts on the old band. -/
theorem old_facts (h : Base d) : N60_4Fin.oldShape d (oldBanks d) := (lapStep d h).1.1

/-- **Points of the old path near the root.** -/
theorem back_pts (h : Base d) {O : Set Sph} (hO : IsOpen O) (hr : rPlus d ∈ O) : ∃ y ∈ O, y ∈ (joined d).occupied ∧ y ∈ (old d).trace ∧
    coverIn d.u y ≠ (Fusion.past d).finish ∧ ∃ v ∈ closure half, inclusion d v = y := by
  obtain ⟨R, τ, r₀, r₁, w₀, hS, -⟩ := exists_setup h
  obtain ⟨-, m2, -, -, -, -⟩ := hS.result
  obtain ⟨⟨-, -, -, -, o5, o6, o7, -⟩, o8, o9, -⟩ := old_facts h
  set σ := Fusion.side d with hσ
  -- a set around the root without the other lift
  have hO' : IsOpen (O ∩ {rMinus d}ᶜ) := hO.inter isClosed_singleton.isOpen_compl
  have s0 : (oldBanks d σ).run 0 = rPlus d := (o9 σ).1
  have hc : Continuous (oldBanks d σ).run := N17_2Window.continuous_run _
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (hO'.preimage hc) 0 (show (oldBanks d σ).run 0 ∈ O ∩ {rMinus d}ᶜ by
    rw [s0]; exact ⟨hr, fun e => o7 (mem_singleton_iff.1 e).symm⟩)
  have hw := hS.hw₀
  obtain ⟨w, hw1, hw2⟩ := hS.wW.free σ 0 mem0 (min w₀ (δ / 2)) ⟨le_min hw.1.le (half_pos hδ).le, (min_le_left _ _).trans hw.2.le⟩ (lt_min hw.1 (half_pos hδ))
  have hw3 := lt_min_iff.1 hw1.2
  have hwI : w ∈ unitInterval := ⟨hw1.1.le, hw3.1.le.trans hw.2.le⟩
  obtain ⟨y1, y2⟩ := h1 (show w ∈ ball 0 δ by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw1.1])
  set y := (oldBanks d σ).run w with hy
  -- the coordinate on the ray
  obtain ⟨_, ⟨r, hrr, rfl⟩, e⟩ := hS.piece.subset ⟨w, ⟨hwI.1, hw3.1.le⟩, rfl⟩
  have hrI : r ∈ unitInterval := ⟨hS.hr₀.1.le.trans hrr.1, hrr.2⟩
  have hRh : R.run r ∈ closure half := hS.Rh (run_mem _ hrI)
  have hr0 : r ≠ r₀ := fun e' => by
    rw [e', ← hS.seam] at e
    exact hw3.1.ne' (hS.wW.simple σ hS.w₀I hwI e)
  have hr1 : r ≠ 1 := fun e' => by
    rw [e', show R.run 1 = pole from hS.rp, ← hS.staW, ← hS.wW.start σ] at e
    exact hw1.1.ne (hS.wW.simple σ mem0 hwI e)
  have hold : y ∈ (oldBanks d).closed := Or.inr (N57_2Fin.rim_of (run_mem _ hwI))
  have hsub : (oldBanks d).rim ⊆ (old d).trace := union_subset (o8.1.2.2.2.2.2.2.1 .left).1 (o8.1.2.2.2.2.2.2.1 .right).1
  have hyt : y ∈ (old d).trace := hsub (N57_2Fin.rim_of (run_mem _ hwI))
  refine ⟨y, y1, ?_, hyt, ?_, _, hRh, e⟩
  · refine (m2.superset (Or.inr hold)).resolve_right fun h2 => ?_
    rcases (N64_5Fin.rim_iff σ _).1 h2 with h3 | h3
    · rw [hS.tJ] at h3
      rcases h3 with ⟨_, ⟨t, ht, rfl⟩, e'⟩ | ⟨w', hw', e'⟩
      · have htI : t ∈ unitInterval := ⟨ht.1, ht.2.trans hS.τI.2⟩
        have hAh : (N65_2Fin.intrinsic d σ).run t ∈ closure half := hS.sub (Or.inr (N57_2Fin.rim_of (run_mem _ htI)))
        have h4 := hS.Fi hAh hRh (e'.trans e.symm)
        rcases ht.1.eq_or_lt with h5 | h5
        · rw [← h5, show (N65_2Fin.intrinsic d σ).run 0 = pt 0 from hS.st σ, ← hS.rz] at h4
          have := hS.rs mem0 hrI h4
          linarith [hS.hr₀.1, hrr.1]
        · rcases ht.2.eq_or_lt with h6 | h6
          · rw [h6, hS.hq] at h4; exact hr0 (hS.rs hS.r₀I hrI h4).symm
          · exact hS.freeA t ⟨h5, h6⟩ (h4 ▸ run_mem _ hrI)
      · have := hS.wW.simple σ ⟨hS.hw₀.1.le.trans hw'.1, hw'.2⟩ hwI e'
        linarith [hw'.1, hw3.1]
    · rw [hS.tJ'] at h3
      rcases h3 with ⟨_, ⟨t, ht, rfl⟩, e'⟩ | h3
      · have hAh : (N65_2Fin.intrinsic d σ.opp).run t ∈ closure half := hS.sub (Or.inr (N57_2Fin.rim_of (run_mem _ ht)))
        have h4 := hS.Fi hAh hRh (e'.trans e.symm)
        rcases ht.1.eq_or_lt with h5 | h5
        · rw [← h5, show (N65_2Fin.intrinsic d σ.opp).run 0 = pt 0 from hS.st _, ← hS.rz] at h4
          have := hS.rs mem0 hrI h4
          linarith [hS.hr₀.1, hrr.1]
        · rcases ht.2.eq_or_lt with h6 | h6
          · rw [h6, show (N65_2Fin.intrinsic d σ.opp).run 1 = pole from hS.fi _, ← hS.rp] at h4
            exact hr1 (hS.rs mem1 hrI h4).symm
          · exact hS.freeO t ⟨h5, h6⟩ (h4 ▸ run_mem _ hrI)
      · exact hw2 ((N64_5Fin.con_iff σ _).2 ⟨run_mem _ hwI, h3⟩)
  · intro e'
    obtain ⟨t, ht, et⟩ := hyt
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, show (old d).run 1 = rPlus d from rfl, ← s0] at et
      exact hw1.1.ne (hS.wW.simple σ mem0 hwI et)
    · refine y2 ?_
      rw [← o5]
      exact ⟨t, ⟨⟨ht.1, h2⟩, by rw [et]; exact e'⟩, et⟩

/-- **The old path is near the root only near its end.** -/
theorem past_near (h : Base d) {ε : ℝ} (hε : 0 < ε) : ∃ O, IsOpen O ∧ rPlus d ∈ O ∧ ∀ y ∈ O, y ∈ (old d).trace → ∃ σ ∈ Ioc (1 - ε) 1, σ ∈ unitInterval ∧
    (Fusion.past d).run σ = coverIn d.u y := by
  obtain ⟨⟨-, o2, -, -, -, o6, -⟩, o8, -, o10⟩ := old_facts h
  have hsub : (old d).trace ⊆ (oldBanks d).closed := by
    rw [o8.2.1]; exact fun x hx hx' => (connectedComponentIn_subset _ _ hx') hx
  have hF : ContinuousOn (fun t => coverIn d.u ((old d).run t)) (Icc 0 1) :=
    (o10.mono hsub).comp (N17_2Window.continuous_run _).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, (Fusion.past d).run (φ t) = coverIn d.u ((old d).run t) := fun t ht => by rw [← o2]; exact hφ.run t ht
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousOn_iff.1 hφ.cont 1 ⟨zero_le_one, le_rfl⟩ ε hε
  have hK : IsClosed ((old d).run '' Icc 0 (1 - δ)) := (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  refine ⟨_, hK.isOpen_compl, ?_, fun y hy hy' => ?_⟩
  · rintro ⟨t, ht, e⟩
    have h2 : t ∈ (old d).times (rPlus d) := ⟨⟨ht.1, by linarith [ht.2]⟩, e⟩
    rw [o6] at h2
    linarith [ht.2, mem_singleton_iff.1 h2]
  · obtain ⟨t, ht, rfl⟩ := hy'
    have h2 : 1 - δ < t := not_le.1 fun h3 => hy ⟨t, ⟨ht.1, h3⟩, rfl⟩
    have h3 := h1 t ht (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
    rw [hφ.toClk.one, Real.dist_eq, abs_lt] at h3
    exact ⟨φ t, ⟨by linarith [h3.1], (hφ.maps ht).2⟩, hφ.maps ht, hrun t ht⟩

/-- The occupied region in the half-plane is open. -/
theorem occ_open {R : N67_2Fin.Rooting} (h : N67_2Fin.rootedPast R d) (hc : IsClosed (coverIn d.u '' (joined d).rim)) :
    IsOpen (coverIn d.u '' (joined d).occupied) := by
  have e : coverIn d.u '' (joined d).occupied = ⋃ C ∈ (joined d).disks, coverIn d.u '' C.U := by
    unfold BankPair.occupied; rw [image_iUnion₂]
  rw [e]
  refine isOpen_biUnion fun C hC => ?_
  obtain ⟨x, -, e'⟩ := (h.2.2.2.2.2 C hC).1
  rw [e']; exact (N1_1.isOpen_half.sdiff hc).connectedComponentIn

end IGBlueprint.Lib.N68_4Fin
