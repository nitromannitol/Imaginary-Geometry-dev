import IGBlueprint.Lib.N68_4FinGet
import IGBlueprint.Lib.N68_3FinAsm

/-!
# Node 68.4: a seed in the band of another seed comes earlier

`occ_early`: from the two records of 68.3, for the word and for its complement. A seed in the band of `u` has an index `≥ 1` (`lowerStep`). If it came later, then in the reversed
filling it would come earlier, so its index there is `≥ 1` too (`early_index`); but the two indices have the sum one (`flipStep`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N67_2Fin (Rooting)
open IGBlueprint.Lib.N68_3Fin (Sit Occ Idx)

variable {R : Rooting} {K : ℝ} {w : Word} {g : HField} {e e' : BoundaryList} {z : SeedList} {A A' : Curve}

/-- The cover has no point over the seed. -/
theorem cover_ne_seed {u : ℂ} (hu : u ∈ H) {x : Sph} (hx : x ∈ half) : coverIn u x ≠ pt u := fun e => by
  have h0 : x ≠ pt 0 := fun e' => N51_3Fin.zero_not_half (e' ▸ hx)
  have h1 : diskToHalf u (coverDisk u x) = diskToHalf u (pt 0) := e.trans N49_1Fin.toHalf_zero.symm
  have h2 := N47_2Fin.injOn_dth hu (subset_closure (N57_2Fin.cov_disc u hx)) (subset_closure ⟨0, Metric.mem_ball_self one_pos, rfl⟩) h1
  rw [N59_2Fin.coverDisk_ex u h0] at h2
  exact mul_ne_zero (N60_2Fin.cis_ne _) (Complex.exp_ne_zero _) (OnePoint.coe_injective h2)

/-- The band of the fusion is in the band of the geometric banks. -/
theorem joined_occ (h : Sit R K w g e z A) (i : ℕ) {p : Sph} (hp : p ∈ coverIn (z i) '' (N64_5Fin.joined (fusedAt K w g (z i))).occupied) :
    p ∈ coverIn (z i) '' (N56_9Fin.geometricBanks K w (z i) g).occupied := by
  obtain ⟨hcl, hrim⟩ := h.same i
  obtain ⟨-, -, -, -, hd, -⟩ := h.past i
  obtain ⟨x, hx, rfl⟩ := hp
  have h1 : x ∈ (N64_5Fin.joined (fusedAt K w g (z i))).closed := Or.inl hx
  have h2 : x ∉ (N64_5Fin.joined (fusedAt K w g (z i))).rim := fun h3 => disjoint_left.1 hd ⟨x, hx, rfl⟩ ⟨x, h3, rfl⟩
  rw [hcl] at h1
  rw [hrim] at h2
  exact ⟨x, h1.resolve_right h2, rfl⟩

/-- **A seed in the band comes earlier.** -/
theorem occ_early (hK : narrow K) (h : Sit R K w g e z A) (h' : Sit R K (w.complement K) (exchangeSigned K g) e' (fun i => localCoord exchange (z i)) A')
    (hx : ∀ i, N56_9Fin.stopsExchange K w (z i) g)
    (hp : ∀ i s, pole ∉ (N56_9Fin.stoppedArm K (w.complement K) (localCoord exchange (z i)) (exchangeSigned K g) s).trace) (i j : ℕ)
    (ho : pt (z j) ∈ coverIn (z i) '' (N64_5Fin.joined (fusedAt K w g (z i))).occupied) : tm A z j < tm A z i := by
  have ho' : Occ K w g (z j) (z i) := joined_occ h i ho
  have hij : j ≠ i := by
    rintro rfl
    obtain ⟨x, hx, e1⟩ := ho'
    have hx1 := (N67_2Fin.occ_facts (h.good j).pos (N68_3Fin.bks_of (h.good j).pos (h.shape j)).occ).1 hx
    exact cover_ne_seed (h.good j).pos hx1 e1
  by_contra hn
  have h1 := (N68_3Fin.order_of N68_3Fin.closeStep N68_3Fin.lowerStep N68_3Fin.flipStep N68_3Fin.cellStep N68_3Fin.innerStep N68_3Fin.collarStep hK h h' hx hp hij).2.2
    (N68_3Fin.order_total h.dense h.list hij hn)
  obtain ⟨m, m1, m2⟩ := N68_3Fin.early_index N68_3Fin.lowerStep N68_3Fin.cellStep N68_3Fin.innerStep N68_3Fin.collarStep hK h' hij h1
  obtain ⟨n, n1, n2⟩ := N68_3Fin.lowerStep K w (z i) (z j) g (h.good i).pos (h.good j).pos (h.good i) (h.shape i) (h.stop i) (h.away i) (h.off j i hij).1
  rw [ite_eq_left ho'] at n1
  have h5 := N68_3Fin.flipStep K w (z i) (z j) g n (h.good i).pos (h.good j).pos (h.shape i) (h.stop i) (h.away i) (h.off j i hij).1 (hx i) (hp i) n2
  have := N68_3Fin.idx_unique (N68_3Fin.closeStep _ _ _ _ (h'.stop i)) m2 h5
  omega

/-- The same for the reversed filling. -/
theorem occ_early' (hK : narrow K) (h : Sit R K w g e z A) (h' : Sit R K (w.complement K) (exchangeSigned K g) e' (fun i => localCoord exchange (z i)) A')
    (hx : ∀ i, N56_9Fin.stopsExchange K w (z i) g)
    (hp : ∀ i s, pole ∉ (N56_9Fin.stoppedArm K (w.complement K) (localCoord exchange (z i)) (exchangeSigned K g) s).trace) (i j : ℕ)
    (ho : pt (localCoord exchange (z j)) ∈ coverIn (localCoord exchange (z i)) ''
      (N64_5Fin.joined (fusedAt K (w.complement K) (exchangeSigned K g) (localCoord exchange (z i)))).occupied) :
    tm A' (fun i => localCoord exchange (z i)) j < tm A' (fun i => localCoord exchange (z i)) i := by
  have ho' : Occ K (w.complement K) (exchangeSigned K g) (localCoord exchange (z j)) (localCoord exchange (z i)) := joined_occ h' i ho
  have hij : j ≠ i := by
    rintro rfl
    obtain ⟨x, hx, e1⟩ := ho'
    have hx1 := (N67_2Fin.occ_facts (h'.good j).pos (N68_3Fin.bks_of (h'.good j).pos (h'.shape j)).occ).1 hx
    exact cover_ne_seed (h'.good j).pos hx1 e1
  by_contra hn
  have h1 := (N68_3Fin.order_of N68_3Fin.closeStep N68_3Fin.lowerStep N68_3Fin.flipStep N68_3Fin.cellStep N68_3Fin.innerStep N68_3Fin.collarStep hK h h' hx hp hij.symm).2.1
    (N68_3Fin.order_total h'.dense h'.list hij hn)
  obtain ⟨m, m1, m2⟩ := N68_3Fin.early_index N68_3Fin.lowerStep N68_3Fin.cellStep N68_3Fin.innerStep N68_3Fin.collarStep hK h hij h1
  obtain ⟨n, n1, n2⟩ := N68_3Fin.lowerStep K (w.complement K) (localCoord exchange (z i)) (localCoord exchange (z j)) (exchangeSigned K g) (h'.good i).pos (h'.good j).pos (h'.good i) (h'.shape i) (h'.stop i) (h'.away i) (h'.off j i hij).1
  rw [ite_eq_left ho'] at n1
  have h5 := N68_3Fin.flipStep K w (z i) (z j) g m (h.good i).pos (h.good j).pos (h.shape i) (h.stop i) (h.away i) (h.off j i hij).1 (hx i) (hp i) m2
  have := N68_3Fin.idx_unique (N68_3Fin.closeStep _ _ _ _ (h'.stop i)) n2 h5
  omega

end IGBlueprint.Lib.N68_4Fin
