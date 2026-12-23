import IGBlueprint.Lib.N48_4FinDor
import IGBlueprint.Lib.N36_2FinBlo

/-!
# Node 48.3, `UniStep`: one disk of the past

`Blk.cell_iff`: at a time in the block, a component of the rest of the block is the part of the disk in one component `U` off the past of the
contour. Off the target `U` is in the disk, since the boundary of the disk is visited after the target. `uni_of_blk`: hence the block visits
each component of the rest without interruption.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N48_4Fin (Blk Cho Door)
open IGBlueprint.Lib.N48_4Fin.Blk (Conv First)

local notation "I" => unitInterval

variable {c : Contour} {f : SphereMap} {C : Set ℂ} {a b : Curve} {θ : I → ℝ} {Q : ℝ → ℝ}

/-- A component which does not contain the target and meets the disk is in the disk. -/
theorem off_sub (B : Blk c f C a θ) (hA : c.atArea) (h0 : First c) (hu : Conv c) (hfr : frontier C ⊆ c.η '' Ici (c.through 0)) {s t : I}
    (hU : c.η (θ t) ∈ (c.η '' Iic (θ s))ᶜ) (hC : c.η (θ t) ∈ C) (hn : (0:ℂ) ∉ rm c (c.η (θ t)) (θ s)) : rm c (c.η (θ t)) (θ s) ⊆ C := by
  have hcη : Continuous c.η := hA.1.1
  set U := rm c (c.η (θ t)) (θ s) with hUd
  have hm : c.η (θ t) ∈ U := mem_connectedComponentIn hU
  refine N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ⟨_, hm, hC⟩ (disjoint_left.2 fun y hy hy' => ?_)
  obtain ⟨r, hr, rfl⟩ := hfr hy'
  have hr0 : c.through 0 < r := lt_of_le_of_ne hr fun e => hn (by rw [← h0.1, e]; exact hy)
  have h0n : (0:ℂ) ∈ (c.η '' Iic (θ s))ᶜ := fun ⟨t', ht', e⟩ => h0.2 t' (lt_of_le_of_lt ht' (B.lt s)) e
  have hpre : c.η ⁻¹' rm c 0 (θ s) ∈ 𝓝 (c.through 0) :=
    hcη.continuousAt.preimage_mem_nhds (by rw [h0.1]; exact (rm_open hA 0 (θ s)).mem_nhds (mem_connectedComponentIn h0n))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hpre
  obtain ⟨x', x1', x2'⟩ := exists_between (max_lt (B.lt t) (show c.through 0 - ε < c.through 0 by linarith))
  obtain ⟨y', y1', y2'⟩ := exists_between x2'
  obtain ⟨z, z1, z2, z3⟩ := hu (θ s) _ ⟨_, hU, rfl⟩ _ r x' y' hm hy ((le_max_left _ _).trans_lt x1') y1' (y2'.trans hr0)
  have z4 : c.η z ∈ rm c 0 (θ s) := hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right _ _).trans_lt x1'])
  have z3 : c.η z ∈ rm c (c.η (θ t)) (θ s) := z3
  refine hn ?_
  rw [hUd, rm_eq z3, ← rm_eq z4]
  exact mem_connectedComponentIn h0n

/-- **A component of the rest of the block, in the plane.** -/
theorem cell_iff (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (hA : c.atArea) (h0 : First c) (hu : Conv c)
    (hfr : frontier C ⊆ c.η '' Ici (c.through 0)) {s t : I} (hs : (s:ℝ) < 1) (ht : a.run t ∈ half \ Past a s) {p : Sph} (hp : p ∈ half) :
    value (f p) ∈ rm c (c.η (θ t)) (θ s) ↔ p ∈ connectedComponentIn (half \ Past a s) (a.run t) := by
  have hcl := isClosed_past a s
  have hpole : pole ∉ Past a s := K.prj.not_mem hs
  have e0 : value (f (a.run t)) = c.η (θ t) := by rw [B.eq]; rfl
  have hU : c.η (θ t) ∈ (c.η '' Iic (θ s))ᶜ := e0 ▸ fun h => ht.2 ((B.past_iff ht.1).1 h)
  have hC : c.η (θ t) ∈ C := e0 ▸ (B.inC ht.1).2
  by_cases hn : (0:ℂ) ∈ rm c (c.η (θ t)) (θ s)
  · have h1 : rm c (c.η (θ t)) (θ s) = rm c 0 (θ s) := rm_eq hn
    have h2 : c.η (θ t) ∈ rm c 0 (θ s) := h1 ▸ mem_connectedComponentIn hU
    have h3 : a.run t ∈ Sv (Past a s) pole := (B.surv K D hA h0 hu hs ht.1).1 (e0 ▸ h2)
    have h4 := exists_cell hcl N48_4Fin.pole_mem hpole
    rw [h1, B.surv K D hA h0 hu hs hp, h4.comp_eq h3]
  · have hsub := off_sub B hA h0 hu hfr hU hC hn
    obtain ⟨g, g1, g2⟩ := B.inv
    have hgi : ∀ q ∈ half, g (value (f q)) = q := fun q hq => by
      obtain ⟨h1, h2⟩ := B.inC hq
      exact B.unif.2.2.1.injOn (g2 _ h2).1 hq ((g2 _ h2).2.trans h1.symm)
    constructor
    · intro hpU
      have h1 : IsPreconnected (g '' rm c (c.η (θ t)) (θ s)) := isPreconnected_connectedComponentIn.image g (g1.mono hsub)
      have h2 : g '' rm c (c.η (θ t)) (θ s) ⊆ half \ Past a s := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨h3, h4⟩ := g2 w (hsub hw)
        refine ⟨h3, fun h => rm_sub _ _ hw ?_⟩
        have := (B.past_iff h3).2 h
        rwa [h4] at this
      exact h1.subset_connectedComponentIn ⟨_, mem_connectedComponentIn hU, e0 ▸ hgi _ ht.1⟩ h2 ⟨_, hpU, hgi p hp⟩
    · intro hpV
      have hVs := connectedComponentIn_subset (half \ Past a s) (a.run t)
      have hE : ContinuousOn (value ∘ f) (connectedComponentIn (half \ Past a s) (a.run t)) := by
        intro y hy
        have hy1 := (hVs hy).1
        have hy2 : f y ≠ pole := by rw [(B.inC hy1).1]; exact OnePoint.coe_ne_infty _
        exact (WindSwap.continuousAt_value hy2).comp_continuousWithinAt
          ((B.cf y (subset_closure hy1)).mono fun z hz => subset_closure (hVs hz).1)
      refine (isPreconnected_connectedComponentIn.image _ hE).subset_connectedComponentIn ⟨_, mem_connectedComponentIn ht, e0⟩ ?_ ⟨p, hpV, rfl⟩
      rintro _ ⟨y, hy, rfl⟩ h
      exact (hVs hy).2 ((B.past_iff (hVs hy).1).1 h)

/-- **The block visits each component of the rest without interruption.** -/
theorem uni_of_blk (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (hA : c.atArea) (h0 : First c) (hu : Conv c)
    (hfr : frontier C ⊆ c.η '' Ici (c.through 0)) : Uni a := by
  intro s hs hs1 V hV
  have hcη : Continuous c.η := hA.1.1
  have eR : a.remaining half s = half \ Past a s := by
    unfold Curve.remaining Past
    rw [N15_1.trace_part a le_rfl hs.1 hs.2]
  rw [eR] at hV
  rw [cvx_iff]
  intro u hu' v hv x y h1 h2 h3
  obtain ⟨z, hz, rfl⟩ := hV
  have hVs := connectedComponentIn_subset (half \ Past a s) z
  have hut : a.run u ∈ half \ Past a s := hVs hu'
  rw [mem_ofPred_eq, connectedComponentIn_eq hu'] at hv
  have hvh : a.run v ∈ half := (connectedComponentIn_subset _ _ hv).1
  have key : ∀ {p : Sph}, p ∈ half → (value (f p) ∈ rm c (c.η (θ u)) (θ ⟨s, hs⟩) ↔ p ∈ connectedComponentIn (half \ Past a s) (a.run u)) :=
    fun {p} hp => cell_iff B K D hA h0 hu hfr (s := ⟨s, hs⟩) hs1 hut hp
  have e : ∀ r : I, value (f (a.run r)) = c.η (θ r) := fun r => by rw [B.eq]; rfl
  have k1 := (key hut.1).2 (mem_connectedComponentIn hut)
  have k2 := (key hvh).2 hv
  rw [e] at k1 k2
  have hU : c.η (θ u) ∈ (c.η '' Iic (θ ⟨s, hs⟩))ᶜ := rm_sub _ _ k1
  obtain ⟨r, r1, r2, r3⟩ := hu (θ ⟨s, hs⟩) _ ⟨_, hU, rfl⟩ _ _ _ _ k1 k2 (B.mono h1) (B.mono h2) (B.mono h3)
  obtain ⟨t, -, rfl⟩ := intermediate_value_Icc h2.le B.cont.continuousOn ⟨r1.le, r2.le⟩
  have hty : t < y := B.mono.lt_iff_lt.1 r2
  have hxt : x < t := B.mono.lt_iff_lt.1 r1
  have hO : IsOpen {r : I | c.η (θ r) ∈ rm c (c.η (θ u)) (θ ⟨s, hs⟩)} := (rm_open hA _ _).preimage (hcη.comp B.cont)
  have hne : NeBot (𝓝[>] t) := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioi' ⟨y, hty⟩]; exact self_mem_Ici)
  obtain ⟨t', t1, t2⟩ : ∃ t' ∈ Ioi t, Ioc t t' ⊆ {r : I | c.η (θ r) ∈ rm c (c.η (θ u)) (θ ⟨s, hs⟩)} := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO t r3
    obtain ⟨w, w1, w2⟩ := (hne.nonempty_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε))))
    refine ⟨w, w1, fun r hr => hb ?_⟩
    have h4 : |(w:ℝ) - t| < ε := w2
    have h5 : (t:ℝ) < r := hr.1
    have h6 : (r:ℝ) ≤ w := hr.2
    show |(r:ℝ) - t| < ε
    rw [abs_lt] at h4 ⊢
    constructor <;> linarith [h4.1, h4.2]
  obtain ⟨m, m1, m2, m3⟩ := B.dense t (min t' y) (lt_min t1 hty)
  refine ⟨m, ?_, hxt.trans m1, m2.trans_le (min_le_right _ _)⟩
  rw [mem_ofPred_eq, connectedComponentIn_eq hu']
  exact (key m3).1 (by rw [e]; exact t2 ⟨m1, (m2.trans_le (min_le_left _ _)).le⟩)

end IGBlueprint.Lib.N48_3Fin
