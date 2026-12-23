import IGBlueprint.Lib.N44_2FinDefs
import IGBlueprint.Lib.N44_1FinFilArc
import IGBlueprint.Lib.N44_1FinGro
import IGBlueprint.Lib.N44_1FinSub
import IGBlueprint.Lib.N36_2FinTarDet
import IGBlueprint.Lib.N74_1Full
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N9_4FinMob
import IGBlueprint.Lib.N12_1FinCur

/-!
# Node 44.2, `TargetStep`: the boundary points of a component of the future

At the visit of a seed the past is one side of the two arms of the seed. The arms form a simple arc, whose complement on the sphere is
connected. So the frontier of a component of the future is not a part of the arms, and the component has an interval of the line which
is not in the past (`exists_real_seed`). By the density of the visits this holds at each time (`exists_real`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N44_1Fin (Legs Fills vis vis_spec opening)
open IGBlueprint.Lib.N36_2Fin (Past Sv Cell isClosed_past past_mono mem_past exists_cell exists_near sv_anti first_facts)

local notation "I" => unitInterval

/-- **The complement of the two arms of a seed is connected.** -/
theorem compl_arms {z : SeedList} {a : Side → ℕ → Curve} (L : Legs z a) (m : ℕ) :
    IsPreconnected ((a .left m).trace ∪ (a .right m).trace)ᶜ := by
  have hs : ∀ s, (a s m).start = pt (z m) := fun s => L.start s m
  have hj : (a .left m).rev.finish = (a .right m).start := by rw [N31_6.finish_rev, hs, hs]
  have hsim : ((a .left m).rev.join (a .right m)).Simple := by
    refine N7_3Fin.simple_join hj (N14_1.simple_rev (L.simple .left m)) (L.simple .right m) fun p hp hp' => ?_
    rw [N14_1.trace_rev_eq] at hp
    have h : p ∈ (a .left m).trace ∩ (a Side.left.opp m).trace := ⟨hp, hp'⟩
    rw [L.cross .left m m, ite_eq_left rfl] at h
    rw [hs]; exact h
  have h := (N74_1Full.isConnected_compl_trace hsim).isPreconnected
  rwa [N7_3Fin.trace_join hj, N14_1.trace_rev_eq] at h

/-- Near a real point or the pole there are rational points. -/
theorem exists_rat {N : Set Sph} (hN : IsOpen N) {p : Sph} (hp : p ∈ N) (h1 : p ∈ closure half) (h2 : p ∉ half) :
    ∃ q : ℚ, realPt q ∈ N := by
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  obtain ⟨x, hx⟩ : ∃ x : ℝ, realPt x ∈ N := by
    induction p using OnePoint.rec with
    | infty =>
      obtain ⟨r, hr⟩ := ((N12_1Fin.real_far .right).eventually (hN.mem_nhds hp)).exists
      exact ⟨_, hr⟩
    | coe w =>
      have h3 : 0 ≤ w.im := N9_4Fin.mem_shut.1 h1
      have h4 : w.im = 0 := le_antisymm (not_lt.1 fun h => h2 ⟨w, h, rfl⟩) h3
      refine ⟨w.re, ?_⟩
      have : realPt w.re = pt w := congrArg pt (Complex.ext (by simp) (by simp [h4]))
      rw [this]; exact hp
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (hN.preimage hc) ⟨x, hx⟩
  exact ⟨q, hq⟩

variable {z : SeedList} {a : Side → ℕ → Curve} {c : Curve} {v : Sph}

/-- **At the visit of a seed**: each component of the future has a rational boundary point which is not in the past. -/
theorem exists_real_seed (L : Legs z a) (F : Fills z a c) (i : ℕ) (hv : v ∈ closure half) (hvt : v ∉ Past c (vis c z i)) :
    ∃ q : ℚ, realPt q ∈ closure (Sv (Past c (vis c z i)) v) ∧ realPt q ∉ Past c (vis c z i) := by
  set P := Past c (vis c z i) with hP
  set A : Set Sph := (a .left i).trace ∪ (a .right i).trace with hA
  have hPc : IsClosed P := isClosed_past _ _
  have hAc : IsClosed A := (N74_1Full.isCompact_trace (A := a .left i)).isClosed.union (N74_1Full.isCompact_trace (A := a .right i)).isClosed
  have hP1 : P = closure (opening (a .left i) (a .right i)) := N44_1Fin.Fills.past_eq F i
  have hP2 : half ∩ frontier P = half ∩ A := N44_1Fin.Fills.past_front F i
  have hAs : A ⊆ closure half := union_subset (N44_1Fin.Legs.closed L .left i) (N44_1Fin.Legs.closed L .right i)
  have hc := exists_cell hPc hv hvt
  set V := Sv P v with hV
  have hVo : IsOpen V := hc.isOpen hPc
  -- the frontier of the component is not a part of the arms
  obtain ⟨p, hp1, hp2, hp3⟩ : ∃ p ∈ closure V, p ∉ V ∧ p ∉ A := by
    by_contra hno
    push Not at hno
    obtain ⟨y, hy⟩ := hc.nonempty
    have hyA : y ∈ Aᶜ := fun h => by
      have h1 : y ∈ half ∩ frontier P := hP2 ▸ ⟨(hc.sub hy).1, h⟩
      exact (hc.sub hy).2 (hPc.frontier_subset h1.2)
    have h1 : Aᶜ ⊆ V := (compl_arms L i).subset_of_closure_inter_subset hVo ⟨y, hyA, hy⟩ fun x hx => by
      by_contra h
      exact hx.2 (hno x hx.1 h)
    have h2 : pt (-Complex.I) ∉ closure half := fun h => by
      have := N9_4Fin.mem_shut.1 h; simp at this; linarith
    exact h2 (subset_closure (hc.sub (h1 fun h => h2 (hAs h))).1)
  have hph : p ∈ closure half := closure_mono (fun x hx => (hc.sub hx).1) hp1
  obtain ⟨N, hNA, hNo, hpN, hNc⟩ := exists_near hph hAc.isOpen_compl hp3
  obtain ⟨y, hyN, hyV⟩ := mem_closure_iff.1 hp1 N hNo hpN
  have h1 : N ∩ half ⊆ Pᶜ := by
    refine hNc.subset_of_closure_inter_subset hPc.isOpen_compl ⟨y, ⟨hyN, (hc.sub hyV).1⟩, (hc.sub hyV).2⟩ fun x hx hxP => ?_
    have h2 : x ∈ frontier P := by rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure hxP, hx.1⟩
    have h3 : x ∈ half ∩ A := hP2 ▸ ⟨hx.2.2, h2⟩
    exact hNA hx.2.1 h3.2
  have h2 : N ∩ half ⊆ V := by
    rw [hc.comp_eq hyV]
    exact hNc.subset_connectedComponentIn ⟨hyN, (hc.sub hyV).1⟩ fun x hx => ⟨hx.2, h1 hx⟩
  have h3 : ∀ x ∈ N, x ∉ P := fun x hx hxP => by
    rw [hP1] at hxP
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 hxP N hNo hx
    exact h1 ⟨hu, hu'.1⟩ (by rw [hP1]; exact subset_closure hu')
  obtain ⟨q, hq⟩ := exists_rat hNo hpN hph fun h => hp2 (h2 ⟨hpN, h⟩)
  refine ⟨q, ?_, h3 _ hq⟩
  rw [mem_closure_iff]
  intro O hO hqO
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 (N9_8.realPt_mem_closure_half q) _ (hO.inter hNo) ⟨hqO, hq⟩
  exact ⟨u, hu.1, h2 ⟨hu.2, hu'⟩⟩

/-- **At each time**: the component of a target which was not visited has a rational boundary point which is not in the past. -/
theorem exists_real (L : Legs z a) (F : Fills z a c) (hv : v ∈ closure half) {t : ℝ} (ht : 0 ≤ t) (hvt : v ∉ Past c t) :
    ∃ q : ℚ, q ≠ 0 ∧ realPt q ∈ closure (Sv (Past c t) v) ∧ realPt q ∉ Past c t := by
  have h0 : v ≠ c.start := fun e => hvt ⟨0, ⟨le_rfl, ht⟩, e.symm⟩
  obtain ⟨p1, p2, p3, p4⟩ := first_facts (show v ∈ c.trace by rw [F.cross.2.2]; exact hv) h0
  have htτ : t < c.firstTime {v} := by
    by_contra h
    exact hvt (by have := mem_past c p1.le (not_lt.1 h); rwa [p3] at this)
  obtain ⟨i, hi, hi'⟩ := N44_1Fin.Cod.time_between F.visits.2 ht htτ p2.2
  have hvi : v ∉ Past c (vis c z i) := by
    rintro ⟨s, hs, e⟩
    exact p4 s hs.1 (hs.2.trans_lt hi') e
  obtain ⟨q, h1, h2⟩ := exists_real_seed L F i hv hvi
  have h3 : Past c t ⊆ Past c (vis c z i) := past_mono c hi.le
  refine ⟨q, ?_, closure_mono (sv_anti (isClosed_past _ _) (isClosed_past _ _) h3 hv) h1, fun h => h2 (h3 h)⟩
  rintro rfl
  refine h2 ⟨0, ⟨le_rfl, ht.trans hi.le⟩, ?_⟩
  show c.start = _
  rw [F.cross.1]; simp [realPt]

end IGBlueprint.Lib.N44_2Fin
