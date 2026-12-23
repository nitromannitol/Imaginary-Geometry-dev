import IGBlueprint.Lib.N50_2FinZRed
import IGBlueprint.Lib.N50_2FinChd

/-!
# Node 50.2, step `LastStep`: the host at the place of the target, from its marks

`Mk e q L R a b` are the marks of the host `e = pnt d p A B`, `p = plc d u`. `MarkStep`: there are rays `A`, `B` from `p` with such marks.
`LowStep`: an almost sure property of the critical pair holds for the fields of the lower disks at `p`, and the block of each of these disks is the
paired filling of its field. `BandMk`: the two banks of `e`. `hostStep_of`: these three statements give `HostStep`; so they give `LastStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N48_1Fin (diskAt_spec)

variable {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {A B : Ray} {u : ℂ}

/-- **The marks with the place of the target as the second label.** -/
def MarkStep : Prop := Inp → ∀ K, narrow K → ∀ u ∈ H, ∀ z L R, Rays K z L R → Cln K z L R fun d =>
  ∃ A B q L' R' a b, Mk (pnt d (plc d u) A B) q L' R' a b ∧ Wo (dual K) (wls A B)

/-- **The fields of the lower disks at the place of the target.** -/
def LowStep : Prop := Inp → ∀ K, narrow K → ∀ u ∈ H, ∀ Ψ : HField → Prop, (∀ᵐ g ∂(criticalPair K).field K, Ψ g) →
  ∀ z L R, Rays K z L R → Cln K z L R fun d => ∀ A B q L' R' a b, let e := pnt d (plc d u) A B
    Mk e q L' R' a b → Wo (dual K) (wls A B) → ∀ l : Lens, l.atWalls e.k (e.b.walls e.j) .left → l.scaled →
      Ψ (l.lowerField e.k e.u (e.b.actual e.k e.j)) ∧ l.lowerBlock e.u e.c = pairedFill e.K (l.lowerField e.k e.u (e.b.actual e.k e.j))

/-- **The two banks of the host at the place of the target.** -/
def BandMk : Prop := Inp → ∀ K, narrow K → (∀ u ∈ H, earlyBanks K .bare u) → ∀ u ∈ H, ∀ z L R, Rays K z L R → Cln K z L R fun d =>
  ∀ A B q L' R' a b, let e := pnt d (plc d u) A B
    Mk e q L' R' a b → Wo (dual K) (wls A B) → e.clean → e.q = u → e.g = d.g → Site e → resolved e →
      ∀ F C, Fra e F C → Chd e F C → ∃ Z, Bnd e C Z

/-! ### The two disks -/

theorem phy {l : Lens} {x y : ℂ} : y ∈ points (l.window x) ↔ y - x ∈ l.physical := by
  rw [N34_5FinPrj.points_window]
  exact ⟨fun ⟨w, hw, e⟩ => by rw [← e]; show w + x - x ∈ _; rwa [add_sub_cancel_right], fun h => ⟨_, h, sub_add_cancel _ _⟩⟩

theorem Mk.right (M : Mk d q L R a b) (h2K : 2 < d.k) : d.c.onDisks d.k (d.b.walls d.i) d.z .right := by
  have := M.geo.many h2K a .right
  rw [M.wz, M.z] at this; exact this

theorem Mk.left (M : Mk d q L R a b) (h2K : 2 < d.k) : d.c.onDisks d.k (d.b.walls d.j) d.u .left := by
  have := M.geo.many h2K b .left
  rw [M.wu, M.u] at this; exact this

/-- The lower disk of the host. -/
theorem Mk.lower (M : Mk d q L R a b) (h2K : 2 < d.k) (hc : d.clean) :
    d.V.atWalls d.k (d.b.walls d.j) .left ∧ d.V.scaled ∧ d.z ∈ points (d.V.window d.u) :=
  diskAt_spec (M.left h2K) (M.mem_left hc)

/-- **The two disks**, for one host. -/
theorem site_det (M : Mk d q L R a b) (h2K : 2 < d.k) (hc : d.clean) (hV : ∃ A₀, N48_2Fin.Rv A₀ (pairedFill d.K d.v)) : Site d := by
  have DC := M.right h2K
  have DV := M.left h2K
  obtain ⟨c1, c2, c3⟩ := diskAt_spec DC (M.mem_right hc)
  obtain ⟨v1, v2, v3⟩ := M.lower h2K hc
  obtain ⟨⟨y, hy, ey⟩, e1⟩ := chart_mem c1.1.1 c3
  have hq : d.q = y := by show value _ = y; exact (congrArg value ey).symm
  obtain ⟨g1, g2⟩ := chart_mem v1.1.1 v3
  have hqV : d.qV ∈ H := by
    have h1 : ∃ x, x ∈ half ∧ d.inV x = pt d.z := ⟨_, exch_half g1, by
      show d.V.chartAt d.u (exchange (exchange _)) = _
      rw [N3_2.exchange_exchange]; exact g2⟩
    obtain ⟨⟨w, hw, e⟩, -⟩ := Classical.epsilon_spec h1
    show value (InverseOn d.inV half (pt d.z)) ∈ H
    rw [show InverseOn d.inV half (pt d.z) = pt w from e.symm]; exact hw
  have hinj : InjOn d.V.project H := by
    have h1 := DV.1.injOn
    obtain ⟨-, li⟩ := N34_5FinDsk.lift_conf v1.1.1
    have sub : points d.V.dom ⊆ (incidentPair d.k (d.b.walls d.j) .left).1.gapRegion (incidentPair d.k (d.b.walls d.j) .left).2 := by
      obtain ⟨x, -, e⟩ := v1.1.2.1
      rw [e]; exact connectedComponentIn_subset _ _
    have hm : ∀ x ∈ H, d.V.liftMap x ∈ points d.V.dom := fun x hx => N29_8Lens.dom_image v1.1.1 ▸ mem_image_of_mem _ hx
    intro x hx y hy e
    refine li hx hy (h1 (sub (hm x hx)) (sub (hm y hy)) ?_)
    exact congrArg (· + d.u) (show Complex.exp (d.V.liftMap x) = Complex.exp (d.V.liftMap y) from e)
  obtain ⟨A₀, hA⟩ := hV
  exact ⟨by rw [hq]; exact hy, by rw [hq]; show d.inC (pt y) = _; rw [ey]; exact e1, phy.1 v3, phy.1 c3, v1, v2, (DV.2.2 _ v1).1, (DC.2.2 _ c1).1,
    hinj, hA.cut hqV⟩

/-! ### The host at a point of the upper disk -/

/-- The place of the target is in the upper disk. -/
theorem plc_mem (hc : d.clean) (hu : u ∈ H) : d.inC (pt u) = pt (plc d u) ∧ plc d u ∈ points (d.C.window d.z) := by
  have h1 : d.inC (pt u) ∈ pt '' points (d.C.window d.z) := by
    have := N34_5FinPrj.img_window hc.2.1.1.1 d.z
    have h2 : d.C.chartAt d.z (pt u) ∈ d.C.chartAt d.z '' half := mem_image_of_mem _ ⟨u, hu, rfl⟩
    rwa [this] at h2
  obtain ⟨w, hw, e⟩ := h1
  have e2 : plc d u = w := by show value (d.inC (pt u)) = w; rw [← e]; rfl
  exact ⟨by rw [e2, e], e2 ▸ hw⟩

/-- **The upper disk of the host at the place** is the upper disk of the host. -/
theorem pnt_C {q₀ : ℕ → ℂ} {L₀ R₀ : ℕ → Ray} {a₀ b₀ : ℕ} (M₀ : Mk d q₀ L₀ R₀ a₀ b₀) (h2K : 2 < d.k) (hc : d.clean) (hu : u ∈ H) :
    (pnt d (plc d u) A B).C = d.C := by
  have DC := M₀.right h2K
  obtain ⟨c1, c2, c3⟩ := diskAt_spec DC (M₀.mem_right hc)
  have hp := (plc_mem hc hu).2
  have key : ∀ l : Lens, l.atWalls d.k (d.b.walls d.i) .right → (plc d u - d.z ∈ l.physical ↔ d.u - d.z ∈ l.physical) := fun l hl => by
    rw [← phy, ← phy]
    obtain ⟨x, -, ex⟩ := (DC.2.2 l hl).2.2.1
    obtain ⟨y, -, ey⟩ := (DC.2.2 _ c1).2.2.1
    have ey' : points (d.C.window d.z) = connectedComponentIn (points (d.c.openSide d.z .right)) y := ey
    have c3' : d.u ∈ points (d.C.window d.z) := c3
    rw [ey'] at hp c3'
    rw [ex]
    have e1 := connectedComponentIn_eq hp
    have e2 := connectedComponentIn_eq c3'
    constructor
    · intro h; rw [connectedComponentIn_eq h, ← e1]; exact c3'
    · intro h; rw [connectedComponentIn_eq h, ← e2]; exact hp
  show diskAt d.k (d.b.walls d.i) .right (plc d u - d.z) = diskAt d.k (d.b.walls d.i) .right (d.u - d.z)
  unfold diskAt
  congr 1
  funext l
  exact propext ⟨fun h => ⟨h.1, h.2.1, (key l h.1).1 h.2.2⟩, fun h => ⟨h.1, h.2.1, (key l h.1).2 h.2.2⟩⟩

/-- **The host at the place is clean, and it has the target `u` and the same field.** -/
theorem pnt_clean {q₀ : ℕ → ℂ} {L₀ R₀ : ℕ → Ray} {a₀ b₀ : ℕ} (M₀ : Mk d q₀ L₀ R₀ a₀ b₀) (h2K : 2 < d.k) (hc : d.clean) (hu : u ∈ H)
    (M : Mk (pnt d (plc d u) A B) q L R a b) :
    (pnt d (plc d u) A B).clean ∧ (pnt d (plc d u) A B).q = u ∧ (pnt d (plc d u) A B).g = d.g := by
  have eC := pnt_C (A := A) (B := B) M₀ h2K hc hu
  obtain ⟨p1, p2⟩ := plc_mem hc hu
  have h1 : plc d u ∈ points (d.c.openSide d.z .right) := SphereTopology.isComp_subset ((M₀.right h2K).2.2 _ hc.2.1).2.2.1 p2
  have h2 := M.geo.prj_act (N36_2Fin.site M.sites b) a
  rw [M.z, M.u] at h2
  have hcl : (pnt d (plc d u) A B).clean := by
    refine ⟨h2.2 h1, ?_⟩
    rw [eC]; exact hc.2
  have eI : (pnt d (plc d u) A B).inC = d.inC := by unfold Host.inC; rw [eC]; rfl
  refine ⟨hcl, ?_, ?_⟩
  · obtain ⟨⟨y, hy, ey⟩, e1⟩ := chart_mem (z := d.z) hc.2.1.1.1 p2
    have h3 : (pt y) = pt u := hc.2.2.2.1 (subset_closure ⟨y, hy, rfl⟩) (subset_closure ⟨u, hu, rfl⟩) (by
      rw [ey]; exact e1.trans p1.symm)
    show value (InverseOn (pnt d (plc d u) A B).inC half (pt (plc d u))) = u
    rw [eI]
    show value (InverseOn (d.C.chartAt d.z) half (pt (plc d u))) = u
    rw [← ey, h3]; rfl
  · unfold Host.g; rw [eC]; rfl

end IGBlueprint.Lib.N50_2Fin
