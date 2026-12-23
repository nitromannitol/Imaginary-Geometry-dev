import IGBlueprint.Lib.N63_5FinZer

/-!
# Node 63.5: the host of a label in the common disk

`Lab`, `Prs`: what is used of the two sides of a label, and of the order of two labels; both hold almost surely for all labels of the list (`lab_ae`, `prs_ae`).
`Sib d m`: the host `d` with the label `m` in place of the target. If the label `m` is in the common disk, this host has the same upper disk, it is clean, and
the target of `d` is after its target (`sib_same`, `sib_clean`, `sib_aft`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Ridge crv sd plaw)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N50_2Fin (lst Rays)

/-- The two sides of a label. -/
structure Lab (k : ℝ) (b : PlaneList) (m : ℕ) : Prop where
  dr : (ordinaryContour k b.h).onDisks k (b.walls m) (b.label m) .right
  dl : (ordinaryContour k b.h).onDisks k (b.walls m) (b.label m) .left
  dis : Disjoint (points ((ordinaryContour k b.h).openSide (b.label m) .left)) (points ((ordinaryContour k b.h).openSide (b.label m) .right))
  arm : ∀ s, ∀ x ∈ points ((ordinaryContour k b.h).openSide (b.label m) .right), pt x ∉ (b.arm m s).trace

/-- The order of two labels. -/
structure Prs (k : ℝ) (b : PlaneList) (m n : ℕ) : Prop where
  iff : (ordinaryContour k b.h).through (b.label m) < (ordinaryContour k b.h).through (b.label n) ↔
    b.label n ∈ points ((ordinaryContour k b.h).openSide (b.label m) .right)
  left : b.label m ∈ points ((ordinaryContour k b.h).openSide (b.label n) .left) →
    (ordinaryContour k b.h).through (b.label m) < (ordinaryContour k b.h).through (b.label n)

variable {K : ℝ} {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The rays of a mark miss its open future. -/
theorem lab_of {k : ℝ} (hk : 2 < k) {q : ℕ → ℂ} {L R : ℕ → Ray} {b : PlaneList} {a m : ℕ} {u : ℂ} (hS : Sites q u) (G : Geo k q L R (ordinaryContour k b.h))
    (ha : q a = b.label m) (eL : L a = b.ray m .right) (eR : R a = b.ray m .left) : Lab k b m := by
  have hw : wls (L a) (R a) = b.walls m := by rw [eL, eR]; rfl
  have h1 := G.many hk a .right
  have h2 := G.many hk a .left
  have h3 := G.prj_disj hS a
  rw [hw, ha] at h1 h2
  rw [ha] at h3
  refine ⟨h1, h2, h3, fun s x hx => ?_⟩
  obtain ⟨E, E', W, F, hE, hE'⟩ := G.world
  have hm : b.label m ∈ range q := ha ▸ mem_range_self a
  obtain ⟨δ, hδ⟩ := W.alt _ hm
  obtain ⟨-, k2, -, k4, -⟩ := N32_3Fin.sideStep _ E E' _ W hS.dy _ _ F _ hm δ hδ
  have h5 : x ∈ (N31_7Fin.tr (pth E (b.label m)) (b.label m) ∪ N31_7Fin.tr (pth E' (b.label m)) (b.label m))ᶜ := by
    rw [← k4]; exact Or.inr (k2 ▸ hx)
  have key : ∀ {y : ℝ → ℂ}, Ridge y (b.label m) → b.arm m s = crv y (b.label m) → x ∉ N31_7Fin.tr y (b.label m) → pt x ∉ (b.arm m s).trace := fun {y} hy e h => by
    rw [e, N31_7Fin.trace_crv hy]
    rintro (h6 | ⟨v, hv, e'⟩)
    · exact OnePoint.coe_ne_infty _ h6
    · exact h (OnePoint.coe_injective e' ▸ hv)
  cases s
  · refine key (W.sw.ridge hm) ?_ fun h => h5 (Or.inr h)
    obtain ⟨i, hi⟩ := hE' a
    show planeBranch (b.label m) (b.ray m .left) = _
    rw [← eR, hi, ha]; exact N48_1Fin.branch_eq (W.nR _ hm) _
  · refine key (W.ridge hm) ?_ fun h => h5 (Or.inl h)
    obtain ⟨i, hi⟩ := hE a
    show planeBranch (b.label m) (b.ray m .right) = _
    rw [← eL, hi, ha]; exact N48_1Fin.branch_eq (W.nL _ hm) _

/-- **The sides of the labels**, almost surely. -/
theorem lab_ae (I : Inp) (hK : narrow K) (hR : Rays K z L R) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m, Lab (dual K) (lst z L R h) m := by
  have hk := N36_2Fin.flw hK.1
  refine ae_all_iff.2 fun m => ?_
  have hne : z m ≠ z m + 1 := fun h => one_ne_zero (left_eq_add.1 h)
  obtain ⟨A, B, hAB⟩ := N36_2Fin.exists_two hk (z m + 1)
  obtain ⟨q, L', R', a, b, hq, hT, ha, hb, e1, e2, e3, e4⟩ := N50_2Fin.exists_pair hk hne (hR.two m) hAB
  filter_upwards [N36_2Fin.geo_ae I.h343 I.h344 hk hq hT] with h G
  exact lab_of (b := lst z L R h) (N48_1Fin.dual_wide hK) hq G ha (congrFun e1 h) (congrFun e2 h)

/-- **The order of the labels**, almost surely. -/
theorem prs_ae (I : Inp) (hK : narrow K) (hR : Rays K z L R) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m n, z m ≠ z n → Prs (dual K) (lst z L R h) m n := by
  have hk := N36_2Fin.flw hK.1
  refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
  by_cases hne : z m = z n
  · exact ae_of_all _ fun h hn => absurd hne hn
  obtain ⟨q, L', R', a, b, hq, hT, ha, hb, -, -, -, -⟩ := N50_2Fin.exists_pair hk hne (hR.two m) (hR.two n)
  filter_upwards [N36_2Fin.geo_ae I.h343 I.h344 hk hq hT] with h G _
  constructor
  · have := G.prj_act hq a
    rw [ha] at this; exact this
  · intro h1
    change z m ∈ points ((ctr (dual K) h).openSide (z n) .left) at h1
    show (ctr (dual K) h).through (z m) < (ctr (dual K) h).through (z n)
    have h2 := N48_2Fin.left_eq G hq b
    rw [hb] at h2
    rw [h2] at h1
    obtain ⟨_, _, _, F, _, _⟩ := G.world
    by_contra h3
    exact h1 ⟨(ctr (dual K) h).through (z m), not_lt.1 h3, F.thru.val _ (ha ▸ mem_range_self a)⟩

/-! ### The host -/

/-- The host with the label `m` in place of the target. -/
def Sib (d : Host) (m : ℕ) : Host := ⟨d.K, d.b, d.i, m⟩

variable {d : Host} {m : ℕ}

theorem comp_same {V A B : Set ℂ} (hA : IsComp V A) (hB : IsComp V B) {u w : ℂ} (h1 : u ∈ A) (h2 : w ∈ A) (h3 : u ∈ B) : w ∈ B := by
  obtain ⟨x, -, rfl⟩ := hA
  obtain ⟨y, -, rfl⟩ := hB
  rwa [connectedComponentIn_eq h3, ← connectedComponentIn_eq h1]

theorem comp_sub {V A : Set ℂ} (hA : IsComp V A) : A ⊆ V := by
  obtain ⟨x, -, rfl⟩ := hA; exact connectedComponentIn_subset _ _

theorem mem_win {l : Lens} {x y : ℂ} : x - y ∈ l.physical ↔ x ∈ points (l.window y) := by
  rw [N34_5FinPrj.points_window]
  exact ⟨fun h => ⟨_, h, sub_add_cancel _ _⟩, by rintro ⟨v, hv, rfl⟩; rwa [add_sub_cancel_right]⟩

theorem win_ne {l : Lens} {x y : ℂ} (h : x ∈ points (l.window y)) : x ≠ y := fun e => by
  have h1 := mem_win.2 h
  rw [e, sub_self] at h1
  obtain ⟨v, -, e'⟩ := h1
  exact Complex.exp_ne_zero v e'

/-- A label in the common disk is in the two open disks. -/
theorem mem_D (h : pt (d.b.label m) ∈ d.D) : d.b.label m ∈ points (d.C.window d.z) ∧ d.b.label m ∈ points (d.V.window d.u) := by
  obtain ⟨⟨x, hx, e⟩, ⟨y, hy, e'⟩⟩ := h
  exact ⟨OnePoint.coe_injective e ▸ hx, OnePoint.coe_injective e' ▸ hy⟩

/-- **The host of the label has the same upper disk.** -/
theorem sib_same (hc : d.clean) (hS : N50_2Fin.Site d) (hi : Lab d.k d.b d.i) (h : pt (d.b.label m) ∈ d.D) : (Sib d m).C = d.C := by
  have h1 : d.u ∈ points (d.C.window d.z) := mem_win.1 hS.u_mem
  have h2 := (mem_D h).1
  have hD := (hi.dr.2.2 _ hc.2.1).2.2.1
  show diskAt d.k (d.b.walls d.i) .right (d.b.label m - d.z) = diskAt d.k (d.b.walls d.i) .right (d.u - d.z)
  unfold diskAt
  congr 1
  funext l
  refine propext ⟨fun ⟨a1, a2, a3⟩ => ⟨a1, a2, ?_⟩, fun ⟨a1, a2, a3⟩ => ⟨a1, a2, ?_⟩⟩
  · exact mem_win.2 (comp_same hD (hi.dr.2.2 _ a1).2.2.1 h2 h1 (mem_win.1 a3))
  · exact mem_win.2 (comp_same hD (hi.dr.2.2 _ a1).2.2.1 h1 h2 (mem_win.1 a3))

/-- **The host of the label is clean.** -/
theorem sib_clean (hc : d.clean) (hS : N50_2Fin.Site d) (hi : Lab d.k d.b d.i) (hp : d.b.label d.i ≠ d.b.label m → Prs d.k d.b d.i m)
    (h : pt (d.b.label m) ∈ d.D) : (Sib d m).clean := by
  refine ⟨(hp (win_ne (mem_D h).1).symm).iff.2 (comp_sub (hi.dr.2.2 _ hc.2.1).2.2.1 (mem_D h).1), ?_⟩
  rw [sib_same hc hS hi h]; exact hc.2

/-- **The target of `d` is after the target of the host of the label.** -/
theorem sib_aft (hc : d.clean) (hS : N50_2Fin.Site d) (hS' : N50_2Fin.Site (Sib d m)) (hi : Lab d.k d.b d.i) (hj : Lab d.k d.b d.j) (hm : Lab d.k d.b m)
    (hp : d.b.label m ≠ d.b.label d.j → Prs d.k d.b m d.j) (h : pt (d.b.label m) ∈ d.D) : Aft (Sib d m) d.q := by
  have hC : (Sib d m).inC (pt d.q) = pt d.u := by
    show (Sib d m).C.chartAt d.z (pt d.q) = _
    rw [sib_same hc hS hi h]; exact hS.q_eq
  have h1 := hp (win_ne (mem_D h).2)
  have h2 : d.u ∈ points ((ordinaryContour d.k d.b.h).openSide (d.b.label m) .right) :=
    h1.iff.1 (h1.left (comp_sub (hj.dl.2.2 _ hS.walls).2.2.1 (mem_D h).2))
  have h3 : ∀ l : Lens, l.atWalls d.k (d.b.walls m) .left → pt d.u ∉ closure (onSphere (l.window (d.b.label m))) := fun l hl => by
    have h4 := comp_sub (hm.dl.2.2 _ hl).2.2.1
    have ho : IsOpen (pt '' points ((ordinaryContour d.k d.b.h).openSide (d.b.label m) .right)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ ((ordinaryContour d.k d.b.h).openSide (d.b.label m) .right).2
    have h5 : Disjoint (pt '' points ((ordinaryContour d.k d.b.h).openSide (d.b.label m) .right)) (onSphere (l.window (d.b.label m))) :=
      (disjoint_image_iff OnePoint.coe_injective).2 (hm.dis.symm.mono_right h4)
    exact disjoint_left.1 (h5.closure_right ho) ⟨_, h2, rfl⟩
  refine ⟨hS.q_mem, ?_, fun s => ?_, fun l hl => ?_⟩
  · rw [hC]; exact h3 _ hS'.walls
  · rw [hC]; exact hm.arm s _ h2
  · rw [hC]; exact fun h4 => h3 l hl (subset_closure h4)

end IGBlueprint.Lib.N63_5Fin
