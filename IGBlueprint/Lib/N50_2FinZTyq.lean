import IGBlueprint.Lib.N50_2FinZCls
import IGBlueprint.Lib.N50_2FinZMks

/-!
# Node 50.2, step `LastStep`: a typical host with the same two disks

`near_host`: the lower disk at the place of the target is the lower disk of a close mark of the list, and the host of the first label and this mark is
clean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N48_1Fin (diskAt_spec)

/-- **A mark close to the place** which has the same disk. -/
theorem near_mark {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {e e' : ℂ → PlaneRay} {p : ℂ} {A B : Ray} {s : Side} {U V : Set ℂ}
    (P : Plm k q L R c e e' p A B) (F : N32_2Fin.Full e e' (range q) c c.through) (hq : Dense (range q))
    (hU : IsComp (sd c (c.through p) s) U) (hV : IsOpen V) (hp : p ∈ V) : ∃ m, q m ∈ V ∧ IsComp (sd c (c.through (q m)) s) U := by
  rcases P with ⟨m, rfl, -, -⟩ | ⟨x, y, D, 𝒱, H, -, -⟩
  · exact ⟨m, hp, hU⟩
  obtain ⟨-, -, -, δ, hδ, h2⟩ := H.M.near H.F.area.1 H.P.once H.P.val hU
  obtain ⟨ρ, hρ, h3⟩ := H.P.times H.F.area.1 (isOpen_ball (x := c.through p) (ε := δ)) (mem_ball_self hδ)
  obtain ⟨_, ⟨h4, h5⟩, m, rfl⟩ := hq.inter_open_nonempty _ (hV.inter (isOpen_ball (x := p) (ε := ρ))) ⟨p, hp, mem_ball_self hρ⟩
  refine ⟨m, h4, h2 _ ?_⟩
  have := h3 (c.through (q m)) (by rw [F.thru.val _ (mem_range_self m)]; exact mem_ball.1 h5)
  rwa [mem_ball, Real.dist_eq] at this

theorem comp_same {S U U' : Set ℂ} {z : ℂ} (h : IsComp S U) (h' : IsComp S U') (hz : z ∈ U) (hz' : z ∈ U') : U = U' := by
  obtain ⟨x, -, rfl⟩ := h
  obtain ⟨y, -, rfl⟩ := h'
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- **A typical host with the same two disks.** -/
theorem near_host {K : ℝ} {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {h : PlaneField} {i j : ℕ} {q : ℕ → ℂ} {L' R' : ℕ → PlaneField → Ray} {a b : ℕ}
    {e e' : ℂ → PlaneRay} {u : ℂ} {A B A₁ B₁ : Ray} {q₁ : ℕ → ℂ} {L₁ R₁ : ℕ → Ray} {a₁ b₁ : ℕ} (h2K : 2 < dual K) (hu : u ∈ H)
    (hc : (hst K z L R h i j).clean) (M : Mk (hst K z L R h i j) q (L' · h) (R' · h) a b)
    (G : Gen (dual K) q (L' · h) (R' · h) (ctr (dual K) h) e e') (P : Plm (dual K) q (L' · h) (R' · h) (ctr (dual K) h) e e' (plc (hst K z L R h i j) u) A B)
    (M₁ : Mk (pnt (hst K z L R h i j) (plc (hst K z L R h i j) u) A₁ B₁) q₁ L₁ R₁ a₁ b₁) (hc₁ : (pnt (hst K z L R h i j) (plc (hst K z L R h i j) u) A₁ B₁).clean) :
    ∃ m, (hst K q L' R' h a m).clean ∧
      points ((hst K q L' R' h a m).V.window (hst K q L' R' h a m).u) =
        points ((pnt (hst K z L R h i j) (plc (hst K z L R h i j) u) A₁ B₁).V.window (pnt (hst K z L R h i j) (plc (hst K z L R h i j) u) A₁ B₁).u) := by
  set d := hst K z L R h i j with hd
  set E := pnt d (plc d u) A₁ B₁ with hE
  obtain ⟨v1, v2, v3⟩ := M₁.lower h2K hc₁
  have hp := (plc_mem hc hu).2
  have DC := M.right h2K
  obtain ⟨c1, c2, c3⟩ := diskAt_spec DC (M.mem_right hc)
  have ℓ := mk_len M₁ h2K v1
  have hU : IsComp (sd d.c (d.c.through (plc d u)) .left) (points (E.V.window E.u)) := by
    have h1 := (ℓ.disk.2.2 _ v1).2.2.1
    rw [ℓ.side] at h1; exact h1
  obtain ⟨m, m1, m2⟩ := near_mark P G.full M.sites.dense.1 hU (d.C.window d.z).isOpen hp
  set d' := hst K q L' R' h a m with hd'
  have ez : d'.z = d.z := M.z
  have ew : d'.b.walls d'.i = d.b.walls d.i := M.wz
  have key : ∀ l : Lens, l.atWalls d.k (d.b.walls d.i) .right → (q m - d.z ∈ l.physical ↔ d.u - d.z ∈ l.physical) := fun l hl => by
    rw [← phy, ← phy]
    have i1 := (DC.2.2 l hl).2.2.1
    have i2 := (DC.2.2 _ c1).2.2.1
    have c3' : d.u ∈ points (d.C.window d.z) := c3
    constructor
    · intro h; rw [comp_same i1 i2 h m1]; exact c3'
    · intro h; rw [comp_same i1 i2 h c3']; exact m1
  have eC : d'.C = d.C := by
    show diskAt d.k (d'.b.walls d'.i) .right (q m - d'.z) = diskAt d.k (d.b.walls d.i) .right (d.u - d.z)
    rw [ez, ew]
    unfold diskAt
    congr 1
    funext l
    exact propext ⟨fun h => ⟨h.1, h.2.1, (key l h.1).1 h.2.2⟩, fun h => ⟨h.1, h.2.1, (key l h.1).2 h.2.2⟩⟩
  have M' : Mk d' q (L' · h) (R' · h) a m := ⟨⟨M.sites.dense, M.sites.dy, mem_range_self m⟩, M.geo, rfl, rfl, rfl, rfl⟩
  have hcl : d'.clean := by
    refine ⟨?_, ?_⟩
    · have h2 := M.geo.prj_act (N36_2Fin.site M'.sites m) a
      refine h2.2 ?_
      have h3 := SphereTopology.isComp_subset (DC.2.2 _ c1).2.2.1 m1
      show q m ∈ points (d.c.openSide (q a) .right)
      rw [M.z]; exact h3
    · rw [eC, ez, ew]; exact hc.2
  refine ⟨m, hcl, ?_⟩
  obtain ⟨w1, w2, w3⟩ := M'.lower h2K hcl
  have ℓ' := mk_len M' h2K w1
  have hU' : IsComp (sd d.c (d.c.through (q m)) .left) (points (d'.V.window d'.u)) := by
    have h1 := (ℓ'.disk.2.2 _ w1).2.2.1
    rw [ℓ'.side] at h1; exact h1
  have v3' : d.z ∈ points (E.V.window E.u) := v3
  exact comp_same hU' m2 (ez ▸ w3) v3'

end IGBlueprint.Lib.N50_2Fin.LastZ
