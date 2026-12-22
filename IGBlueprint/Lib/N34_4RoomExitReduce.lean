import IGBlueprint.Lib.N34_4RoomLinesReduce

/-! # Node 34.4: the flow lines from another room, from the port

The two flow lines from a fixed point `w` miss every other room, once (i) a line reaches another
room only after leaving its room through the wall passage of its own angle, and (ii) after that it
stays on the wall of this angle. The walls lie in no room (node 32.3). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

/-- The wall passage from `z` of the angle `θ = ±π/2` which bounds the rooms of the side `e`. -/
def ownPassage (k : ℝ) (d : Walls) (e : Side) (θ : ℝ) : Passage :=
  let b := incidentPair k d e
  if θ = π/2 then e.select b.1 b.2 else e.select b.2 b.1

/-- The wall from `z` of the angle `θ = ±π/2`, in the plane. -/
def ownWall (z : ℂ) (L R : Ω → Ray) (θ : ℝ) (x : Ω) : Curve :=
  if θ = π/2 then planeBranch z (L x) else planeBranch z (R x)

/-- The two flow lines from `w` miss every room other than the room of `w`. -/
theorem lines_miss_of_exit (h32_3 : type_of% @IGBlueprint.n32_3)
    (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e,
      (∀ U, IsComp (points ((ordinaryContour k (h x)).openSide z e)) U →
        ∃ l : Lens, l.atWalls k (wallData L R x) e ∧ l.scaled ∧ points (l.window z) = U) ∧
      ∀ l : Lens, l.atWalls k (wallData L R x) e →
        IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (l.window z)))
    (w : ℂ) (Lw Rw : Ω → Ray)
    (hLw : ordinarySample P (.plane (period k)) k w (π/2) h Lw)
    (hRw : ordinarySample P (.plane (period k)) k w (-π/2) h Rw)
    (hex : ∀ θ : ℝ, θ = π/2 ∨ θ = -π/2 → ∀ Lθ : Ω → Ray,
      ordinarySample P (.plane (period k)) k w θ h Lθ →
      ∀ᵐ x ∂P, ∀ (e : Side) (m : Lens), m.atWalls k (wallData L R x) e →
        w ∈ points (m.window z) →
        IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (m.window z)) →
        ∀ V, IsComp (points ((ordinaryContour k (h x)).openSide z e)) V → w ∉ V →
        ∀ t ∈ Icc (0:ℝ) 1, (planeBranch w (Lθ x)).run t ∈ pt '' V →
        ∃ s ∈ Icc 0 t,
          (∀ r ∈ Icc 0 s, (planeBranch w (Lθ x)).run r ∈ closure (onSphere (m.window z))) ∧
          ∃ q ∈ closure (points m.dom) ∩ range (ownPassage k (wallData L R x) e θ).pos,
            (planeBranch w (Lθ x)).run s = pt (z + Complex.exp q))
    (hme : ∀ θ : ℝ, θ = π/2 ∨ θ = -π/2 → ∀ Lθ : Ω → Ray,
      ordinarySample P (.plane (period k)) k w θ h Lθ →
      ∀ᵐ x ∂P, ∀ (e : Side) (m : Lens), m.atWalls k (wallData L R x) e →
        w ∈ points (m.window z) →
        IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (m.window z)) →
        ∀ s ∈ Icc (0:ℝ) 1,
        (∀ r ∈ Icc 0 s, (planeBranch w (Lθ x)).run r ∈ closure (onSphere (m.window z))) →
        ∀ q ∈ closure (points m.dom) ∩ range (ownPassage k (wallData L R x) e θ).pos,
        (planeBranch w (Lθ x)).run s = pt (z + Complex.exp q) →
        ∀ t ∈ Icc s 1, (planeBranch w (Lθ x)).run t ∈ (ownWall z L R θ x).trace)
    :
    ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      w ∈ points ((ordinaryContour k (h x)).openSide z e) → w ∉ points (l.window z) →
      Disjoint (onSphere (l.window z))
        ((planeBranch w (Lw x)).trace ∪ (planeBranch w (Rw x)).trace) := by
  have hk' : flowing k := ⟨hk, hu⟩
  have aux : ∀ (θ : ℝ), θ = π/2 ∨ θ = -π/2 → ∀ Lθ : Ω → Ray,
      ordinarySample P (.plane (period k)) k w θ h Lθ →
      ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
        w ∈ points ((ordinaryContour k (h x)).openSide z e) → w ∉ points (l.window z) →
        Disjoint (onSphere (l.window z)) (planeBranch w (Lθ x)).trace := by
    intro θ hθ Lθ hLθ
    filter_upwards [hg, (h32_3 k P z h L R hk' hp hl hr).1,
      hex θ hθ Lθ hLθ,
      hme θ hθ Lθ hLθ]
      with x hgx hcb hex hme e l hle hw hwl
    obtain ⟨hcomp, hlens⟩ := hgx e
    have hV : IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (l.window z)) :=
      hlens l hle
    have hU : IsComp (points ((ordinaryContour k (h x)).openSide z e))
        (connectedComponentIn (points ((ordinaryContour k (h x)).openSide z e)) w) := ⟨w, hw, rfl⟩
    obtain ⟨m, hm, -, hmU⟩ := hcomp _ hU
    have hwm : w ∈ points (m.window z) := by
      rw [hmU]; exact mem_connectedComponentIn hw
    have hmc : IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (m.window z)) := by
      rw [hmU]; exact hU
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨t, ht, hty⟩ := hy'
    obtain ⟨s, hs, hstay, q, hq, hsq⟩ :=
      hex e m hm hwm hmc _ hV hwl t ht (hty ▸ ⟨v, hv, rfl⟩)
    have htw : (planeBranch w (Lθ x)).run t ∈ (ownWall z L R θ x).trace :=
      hme e m hm hwm hmc s ⟨hs.1, hs.2.trans ht.2⟩ hstay q hq hsq t ⟨hs.2, ht.2⟩
    rw [hty] at htw
    have hfr : pt v ∈ frontier ((ordinaryContour k (h x)).side z e).trace := by
      have e1 := hcb.2.1 e
      change frontier ((ordinaryContour k (h x)).side z e).trace = _ at e1
      rw [e1]
      refine mem_insert_of_mem _ ?_
      unfold ownWall at htw
      split_ifs at htw
      exacts [Or.inl htw, Or.inr htw]
    have hint : v ∈ interior ((ordinaryContour k (h x)).side z e).finiteTrace := by
      obtain ⟨u, -, hUeq⟩ := hV
      rw [hUeq] at hv
      exact connectedComponentIn_subset _ _ hv
    have hint' : pt v ∈ interior ((ordinaryContour k (h x)).side z e).trace :=
      interior_maximal (image_subset_iff.2 interior_subset)
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior) ⟨v, hint, rfl⟩
    exact hfr.2 hint'
  filter_upwards [aux (π/2) (Or.inl rfl) Lw hLw, aux (-π/2) (Or.inr rfl) Rw hRw]
    with x h1 h2 e l hle hw hwl
  exact disjoint_union_right.2 ⟨h1 e l hle hw hwl, h2 e l hle hw hwl⟩

end IGBlueprint.Lib.N34_4
