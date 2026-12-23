import IGBlueprint.Lib.N50_2FinTma
import IGBlueprint.Lib.N57_2FinGlw
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N9_3FinOrient

/-!
# Node 50.2, `MeasStep`: a relation between a path and its two banks

`RelB x P`: the two curves `P s` lie on the outer frontier of the path `x`, and the other components of the complement have charts whose two rays go to
the two curves; the ends of each chart are the first and the last point of the path in the closed disk (`OkE`). All conditions are closed or Borel
conditions for one function `e` and countably many labels. `RelB.range_eq`: the relation determines the images of the two curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-- The function of a chart, two times of the path, two times of each bank. -/
abbrev Edg := C(Khf, ℂ) × (I × I) × (Side → I × I)

/-- The component outside. -/
def Ot (A : Region) : Region := connectedComponentIn Aᶜ (north (-1))

/-- The two images. -/
def rgs (P : Side → RawCurve) : Region := ⋃ s, range (P s)

/-- **A disk with its data.** -/
structure OkE (x : RawCurve) (P : Side → RawCurve) (e : Edg) : Prop where
  ch : ChtG e.1
  off : ∀ y : Khf, y.1 ∈ half → ∀ s t, cvD (e.1 y) ≠ P s t
  ent : cvD (e.1 ifK) = x e.2.1.1
  lev : cvD (e.1 (rlK 0)) = x e.2.1.2
  tim : ∀ (y : Khf) (u : I), x u = cvD (e.1 y) → e.2.1.1 ≤ u ∧ u ≤ e.2.1.2
  ray : ∀ (s : Side) (r : ℝ), 0 < s.sign * r → ∃ t, cvD (e.1 (rlK r)) = P s t
  opp : ∀ (s : Side) (r : ℝ), 0 < s.sign * r → ∀ t, cvD (e.1 (rlK r)) ≠ P s.opp t
  e0 : ∀ s, cvD (e.1 (rlK 0)) = P s (e.2.2 s).1
  e1 : ∀ s, cvD (e.1 ifK) = P s (e.2.2 s).2
  cov : ∀ s u, (e.2.2 s).1 ≤ u → u ≤ (e.2.2 s).2 → ∃ y : Khf, y.1 ∉ half ∧ cvD (e.1 y) = P s u

/-- **The relation.** -/
structure RelB (x : RawCurve) (P : Side → RawCurve) : Prop where
  out : ∀ s t, P s t ∉ Ot (range x)
  inn : ∀ t, x t ∉ Ot (rgs P)
  adh : ∀ s n, P s (denseSeq I n) ∈ closure (Ot (range x))
  edge : ∀ s n, (∃ t, P s (denseSeq I n) = P s.opp t) ∨
    ∃ e, OkE x P e ∧ (e.2.2 s).1 < denseSeq I n ∧ denseSeq I n < (e.2.2 s).2
  fill : ∀ n, (∃ s t, P s t = denseSeq Sph n) ∨ denseSeq Sph n ∈ Ot (range x) ∨
    ∃ e, OkE x P e ∧ ∃ y : Khf, y.1 ∈ half ∧ cvD (e.1 y) = denseSeq Sph n

variable {x : RawCurve} {P P' : Side → RawCurve} {e : Edg}

theorem mem_rgs (P : Side → RawCurve) (s : Side) (t : I) : P s t ∈ rgs P := mem_iUnion.2 ⟨s, t, rfl⟩

theorem oppopp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem side_or (s r : Side) : r = s ∨ r = s.opp := by cases s <;> cases r <;> simp [Side.opp]

theorem finite_side : Finite Side := Finite.of_injective (fun s : Side => decide (s = .left)) fun a b hab => by
  cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)

theorem rgs_closed (P : Side → RawCurve) : IsClosed (rgs P) := by
  have := finite_side
  exact isClosed_iUnion_of_finite fun s => (isCompact_range (P s).continuous).isClosed

/-- Two regions off a closed set with their frontiers in it are equal or disjoint. -/
theorem reg_eq {ρ U V : Region} (oU : IsOpen U) (cU : IsPreconnected U) (fU : frontier U ⊆ ρ) (dU : Disjoint U ρ) (oV : IsOpen V)
    (cV : IsPreconnected V) (fV : frontier V ⊆ ρ) (dV : Disjoint V ρ) (h : (U ∩ V).Nonempty) : U = V :=
  Subset.antisymm (N14_1.subset_of_frontier cU oV (fun _ hx h' => disjoint_left.1 dU hx (fV h')) h)
    (N14_1.subset_of_frontier cV oU (fun _ hx h' => disjoint_left.1 dV hx (fU h')) (inter_comm U V ▸ h))

/-- The disk of the data. -/
def dskE (e : Edg) : Region := mapG e.1 '' half

theorem OkE.region (h : OkE x P e) : IsOpen (dskE e) ∧ IsPreconnected (dskE e) ∧ frontier (dskE e) ⊆ rgs P ∧ Disjoint (dskE e) (rgs P) ∧
    dskE e ⊆ half ∧ (dskE e).Nonempty := by
  have hs := h.ch.strip
  refine ⟨hs.1.1.1.2.1.1, hs.1.1.1.2.1.2.isPreconnected, ?_, ?_, mapG_half h.ch, hs.1.1.1.2.1.2.nonempty⟩
  · unfold dskE
    rw [(N38_1Fin.frontier_strip hs).1]
    rintro _ ⟨y, hy, rfl⟩
    rw [mapG_eq e.1 ⟨y, frontier_subset_closure hy⟩]
    rcases N17_2Far.frontier_half_cases hy with rfl | ⟨r, rfl⟩
    · exact (h.e1 .left) ▸ mem_rgs P .left _
    · by_cases h0 : r = 0
      · subst h0
        have := (h.e0 .left) ▸ mem_rgs P .left (e.2.2 .left).1
        exact this
      · obtain ⟨s, hr⟩ := N9_3Fin.sign_pos_or h0
        obtain ⟨t, ht⟩ := h.ray s r hr
        have := ht ▸ mem_rgs P s t
        exact this
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hm
    obtain ⟨s, t, ht⟩ := mem_iUnion.1 hm
    exact h.off ⟨y, subset_closure hy⟩ hy s t ((mapG_eq e.1 ⟨y, subset_closure hy⟩).symm.trans ht.symm)

/-- **The images are the frontier of the component outside.** -/
theorem RelB.rim (h : RelB x P) : rgs P = frontier (Ot (range x)) ∧ north (-1) ∈ Ot (range x) ∧ IsOpen (Ot (range x)) := by
  have hx : IsClosed (range x) := (isCompact_range x.continuous).isClosed
  have ho : IsOpen (Ot (range x)) := hx.isOpen_compl.connectedComponentIn
  have hne : (Ot (range x)).Nonempty := closure_nonempty_iff.1 ⟨_, h.adh .left 0⟩
  have hn : north (-1) ∈ (range x)ᶜ := connectedComponentIn_nonempty_iff.1 hne
  have hm : north (-1) ∈ Ot (range x) := mem_connectedComponentIn hn
  have h1 : Ot (range x) ⊆ (rgs P)ᶜ := fun w hw hw' => by
    obtain ⟨s, t, rfl⟩ := mem_iUnion.1 hw'; exact h.out s t hw
  have h2 : Ot (range x) = Ot (rgs P) := by
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hm h1) ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (h1 hm)) ?_
    rintro w hw ⟨t, rfl⟩; exact h.inn t hw
  refine ⟨Subset.antisymm ?_ ?_, hm, ho⟩
  · intro w hw
    rw [ho.frontier_eq]
    refine ⟨?_, fun h' => h1 h' hw⟩
    obtain ⟨s, t, rfl⟩ := mem_iUnion.1 hw
    exact (denseRange_denseSeq I).induction_on (p := fun t => P s t ∈ closure (Ot (range x))) t
      (isClosed_closure.preimage (P s).continuous) (h.adh s)
  · rw [h2]
    have := SphereTopology.frontier_subset_compl_of_isComp (rgs_closed P).isOpen_compl ⟨north (-1), h1 hm, rfl⟩
    rwa [compl_compl] at this

theorem RelB.sub (h : RelB x P) (h' : RelB x P') (s : Side) : range (P s) ⊆ range (P' s) := by
  rintro _ ⟨u, rfl⟩
  by_contra hn
  have eρ : rgs P = rgs P' := h.rim.1.trans h'.rim.1.symm
  obtain ⟨s', v, hv⟩ : ∃ s' v, P' s' v = P s u := by
    obtain ⟨s', v, hv⟩ := mem_iUnion.1 (eρ ▸ mem_rgs P s u); exact ⟨s', v, hv⟩
  obtain rfl : s' = s.opp := (side_or s s').resolve_left fun e => hn ⟨v, e ▸ hv⟩
  -- a label close to `v`
  have hTo : IsOpen {m : I | P' s.opp m ∉ range (P' s)} := ((isCompact_range (P' s).continuous).isClosed.preimage (P' s.opp).continuous).isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hTo v (by show _ ∉ _; rw [hv]; exact hn)
  obtain ⟨n, hd⟩ := (denseRange_denseSeq I).exists_dist_lt v hε
  set d := denseSeq I n
  have bet : ∀ m : I, ((v ≤ m ∧ m ≤ d) ∨ (d ≤ m ∧ m ≤ v)) → P' s.opp m ∉ range (P' s) := fun m hm => hb (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hd
    rw [abs_lt]
    rcases hm with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith [Subtype.coe_le_coe.2 a, Subtype.coe_le_coe.2 b, hd.1, hd.2])
  have hdT := bet d (by rcases le_total v d with a | a; exacts [Or.inl ⟨a, le_rfl⟩, Or.inr ⟨le_rfl, a⟩])
  rcases h'.edge s.opp n with ⟨t, ht⟩ | ⟨e', ok', lo, hi⟩
  · rw [oppopp] at ht; exact hdT ⟨t, ht.symm⟩
  have n0 : cvD (e'.1 (rlK 0)) ∈ range (P' s) := ⟨_, (ok'.e0 s).symm⟩
  have n1 : cvD (e'.1 ifK) ∈ range (P' s) := ⟨_, (ok'.e1 s).symm⟩
  have l1 : (e'.2.2 s.opp).1 ≤ v := by
    by_contra hc
    exact bet _ (Or.inl ⟨(not_le.1 hc).le, lo.le⟩) (ok'.e0 s.opp ▸ n0)
  have l2 : v ≤ (e'.2.2 s.opp).2 := by
    by_contra hc
    exact bet _ (Or.inr ⟨hi.le, (not_le.1 hc).le⟩) (ok'.e1 s.opp ▸ n1)
  obtain ⟨y, hy, ey⟩ := ok'.cov s.opp v l1 l2
  obtain ⟨r, hr, er⟩ : ∃ r : ℝ, 0 < s.opp.sign * r ∧ cvD (e'.1 (rlK r)) = P s u := by
    rw [hv] at ey
    have hyf : y.1 ∈ frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨y.2, hy⟩
    rcases N17_2Far.frontier_half_cases hyf with e1 | ⟨r, e1⟩
    · have : y = ifK := Subtype.ext e1
      rw [← ey, this] at hn; exact absurd n1 hn
    · have e2 : y = rlK r := Subtype.ext e1
      rw [e2] at ey
      by_cases h0 : r = 0
      · subst h0; rw [← ey] at hn; exact absurd n0 hn
      · obtain ⟨s', hr⟩ := N9_3Fin.sign_pos_or h0
        rcases side_or s s' with rfl | rfl
        · obtain ⟨t, ht⟩ := ok'.ray s' r hr
          exact absurd ⟨t, ht.symm.trans ey⟩ hn
        · exact ⟨r, hr, ey⟩
  -- the same disk for the other pair
  obtain ⟨o', c', f', d', s1, ne'⟩ := ok'.region
  obtain ⟨m, hm⟩ := (denseRange_denseSeq Sph).exists_mem_open o' ne'
  obtain ⟨eO, hN, oO⟩ := h'.rim
  have hdO : Disjoint (Ot (range x)) (rgs P') := by
    rw [eO, oO.frontier_eq]; exact disjoint_left.2 fun w hw hw' => hw'.2 hw
  obtain ⟨e, ok, y1, hy1, ey1⟩ := ((h.fill m).resolve_left fun ⟨s2, t, ht⟩ =>
    disjoint_left.1 d' hm (eρ ▸ ht ▸ mem_rgs P s2 t)).resolve_left fun hO => by
      have := reg_eq o' c' f' d' oO isPreconnected_connectedComponentIn eO.ge hdO ⟨_, hm, hO⟩
      exact N57_2Fin.south_out (subset_closure (s1 (this ▸ hN)))
  obtain ⟨o, c, f, dd, -, -⟩ := ok.region
  have eU : dskE e' = dskE e := reg_eq o' c' f' d' o c (eρ ▸ f) (eρ ▸ dd) ⟨_, hm, ⟨y1.1, hy1, (mapG_eq e.1 y1).trans ey1⟩⟩
  have hs := ok.ch.strip
  have hs' := ok'.ch.strip
  have cl : mapG e.1 '' closure half = mapG e'.1 '' closure half := by
    rw [← (N38_1Fin.frontier_strip hs).2.1, ← (N38_1Fin.frontier_strip hs').2.1]; exact congrArg closure eU.symm
  have tr : ∀ y : Khf, ∃ y' : Khf, cvD (e'.1 y') = cvD (e.1 y) := fun y => by
    obtain ⟨y', hy', e2⟩ := cl ▸ mem_image_of_mem (mapG e.1) y.2
    exact ⟨⟨y', hy'⟩, by rw [← mapG_eq, ← mapG_eq]; exact e2⟩
  have tr' : ∀ y : Khf, ∃ y' : Khf, cvD (e.1 y') = cvD (e'.1 y) := fun y => by
    obtain ⟨y', hy', e2⟩ := cl.symm ▸ mem_image_of_mem (mapG e'.1) y.2
    exact ⟨⟨y', hy'⟩, by rw [← mapG_eq, ← mapG_eq]; exact e2⟩
  have t1 : e.2.1.1 = e'.2.1.1 := by
    obtain ⟨y2, h2⟩ := tr' ifK
    obtain ⟨y3, h3⟩ := tr ifK
    exact le_antisymm (ok.tim y2 _ (ok'.ent.symm.trans h2.symm)).1 (ok'.tim y3 _ (ok.ent.symm.trans h3.symm)).1
  have t2 : e.2.1.2 = e'.2.1.2 := by
    obtain ⟨y2, h2⟩ := tr' (rlK 0)
    obtain ⟨y3, h3⟩ := tr (rlK 0)
    exact le_antisymm (ok'.tim y3 _ (ok.lev.symm.trans h3.symm)).2 (ok.tim y2 _ (ok'.lev.symm.trans h2.symm)).2
  have p1 : mapG e.1 pole = mapG e'.1 pole := by
    rw [show mapG e.1 pole = _ from mapG_eq e.1 ifK, show mapG e'.1 pole = _ from mapG_eq e'.1 ifK, ok.ent, ok'.ent, t1]
  have z0 : ∀ G, mapG G (pt 0) = cvD (G (rlK 0)) := fun G => by
    rw [← mapG_eq]; show _ = mapG G (realPt 0); rw [N7_3Fin.realPt_zero]
  have p2 : mapG e.1 (pt 0) = mapG e'.1 (pt 0) := by rw [z0, z0, ok.lev, ok'.lev, t2]
  have hs2 : StripChart (mapG e.1) (mapG e'.1 '' half) (mapG e'.1 (pt 0)) (mapG e'.1 pole) := by
    have := hs; rw [p1, p2] at this
    rwa [show mapG e.1 '' half = mapG e'.1 '' half from eU.symm] at this
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique (fun hp => N17_2Comp.pole_not_mem_half (s1 hp)) hs' hs2
  have e3 : cvD (e.1 (rlK (a * r))) = P s u := by
    rw [← er, ← mapG_eq, ← mapG_eq]
    have := he (rlK r).2
    rw [this]
    show _ = mapG e.1 (dilation a (realPt r))
    congr 1
    show pt _ = dilation a (realPt r)
    rw [N17_2Chart.dilation_eq]
    show pt _ = pt _
    push_cast; simp
  refine ok.opp s.opp (a * r) ?_ u ?_
  · rw [mul_left_comm]; exact mul_pos ha hr
  · rw [oppopp]; exact e3

/-- **The relation determines the two images.** -/
theorem RelB.range_eq (h : RelB x P) (h' : RelB x P') (s : Side) : range (P s) = range (P' s) := Subset.antisymm (h.sub h' s) (h'.sub h s)

end IGBlueprint.Lib.N50_2Fin
