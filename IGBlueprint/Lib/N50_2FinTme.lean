import IGBlueprint.Lib.N50_2FinTmd
import IGBlueprint.Lib.N57_2FinSep
import IGBlueprint.Lib.N57_2FinClo

/-!
# Node 50.2, `MeasStep`: the banks have the relation to the path

`in_int`: the path is in the closed disk only between its two ends. `exists_Ok`: the data of a disk of the band. `pairs_of`: a band which encloses the
path `X` has the relation `Pairs` to `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (front_cases edge_free contact_of contact_on edge_unique edge_times first_run run_mem trace_closed rim_trace pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (disk_rim disk_open rim_of)

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

variable {X : Curve} {Z : BankPair} {C : Chamber}

/-- **The path is in the closed disk only between the two ends.** -/
theorem in_int (h : Z.ordered X) (hC : C ∈ Z.disks) {u : ℝ} (hu : u ∈ I) (hm : X.run u ∈ closure C.U) : C.first X ≤ u ∧ u ≤ C.last X := by
  have hs := fun s => (h.1 s).1
  have P := pre_of_ordered h
  obtain ⟨-, ce, cl, hlt, -⟩ := P.tiled.1 C hC
  have hsplit : ∀ B ∈ Z.disks, X.run u ∈ closure B.U → X.run u ∉ B.U → X.run u = B.leave ∨ X.run u = B.enter ∨
      ∃ s, X.run u ∈ (Z.across B s).openTrace := fun B hB h1 h2 => front_cases hB (by rw [(disk_open hB).frontier_eq]; exact ⟨h1, h2⟩)
  have fi : ∀ p ∈ X.trace, X.firstTime {p} ∈ X.times p := fun p hp => ⟨N4_1.firstTime_mem X {p}, first_run hp⟩
  by_cases hc : X.run u ∈ Z.contacts
  · obtain ⟨a, ha⟩ := encard_eq_one.1 (P.once _ hc)
    have hua : u = a := by
      have : u ∈ X.times (X.run u) := ⟨hu, rfl⟩
      rw [ha] at this; exact this
    have hn : X.run u ∉ C.U := fun h1 => disjoint_left.1 (disk_rim h hC) h1 (Or.inl hc.1)
    rcases hsplit C hC hm hn with e | e | ⟨s, e⟩
    · have h1 := fi _ cl
      rw [← e, ha] at h1
      have h2 : C.last X = u := (congrArg (fun p => X.firstTime {p}) e.symm).trans ((mem_singleton_iff.1 h1).trans hua.symm)
      exact ⟨h2 ▸ hlt.le, h2.ge⟩
    · have h1 := fi _ ce
      rw [← e, ha] at h1
      have h2 : C.first X = u := (congrArg (fun p => X.firstTime {p}) e.symm).trans ((mem_singleton_iff.1 h1).trans hua.symm)
      exact ⟨h2.le, h2 ▸ hlt.le⟩
    · exact absurd hc (edge_free hs h.2.1 hC e)
  · obtain ⟨B, ⟨hB, hBc, hBt⟩, -⟩ := P.inside _ ⟨run_mem X hu, hc⟩
    have key : B = C := by
      by_contra hne
      have hd := P.apart B hB C hC hne
      have m1 : X.run u ∉ B.U := fun h1 => by
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hm _ (disk_open hB) h1
        exact disjoint_left.1 hd hy hy'
      have m2 : X.run u ∉ C.U := fun h1 => by
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hBc _ (disk_open hC) h1
        exact disjoint_left.1 hd hy' hy
      have get : ∀ A ∈ Z.disks, X.run u ∈ closure A.U → X.run u ∉ A.U → ∃ s, X.run u ∈ (Z.across A s).openTrace := fun A hA h1 h2 => by
        rcases hsplit A hA h1 h2 with e | e | e
        · exact absurd (e ▸ hA.2.1) hc
        · exact absurd (e ▸ hA.1) hc
        · exact e
      obtain ⟨s, e⟩ := get B hB hBc m1
      obtain ⟨r, e'⟩ := get C hC hm m2
      have t1 := N47_2Fin.across_sub hB (N47_2Fin.open_sub _ e)
      have t2 := N47_2Fin.across_sub hC (N47_2Fin.open_sub _ e')
      have hsr : s = r := by by_contra hsr; exact hc (contact_of t1 t2 hsr)
      subst hsr
      exact hne (edge_unique hs h.2.1 hB hC e e')
    subst key
    exact hBt ⟨hu, rfl⟩

/-- **The data of a disk of the band.** -/
theorem exists_Ok (h : Z.ordered X) (hC : C ∈ Z.disks) (hU : C.U ⊆ half) : ∃ e, OkE X.rep (fun s => (Z s).rep) e ∧
    (∀ c ∈ C.U, ∃ y : Khf, y.1 ∈ half ∧ cvD (e.1 y) = c) ∧
    ∀ (s : Side) (t : I), (Z s).rep t ∈ (Z.across C s).openTrace → (e.2.2 s).1 < t ∧ t < (e.2.2 s).2 := by
  have hs := fun s => (h.1 s).1
  have rr : ∀ (c : Curve) (t : I), c.rep t = c.run t := fun c t => (N17_2Chart.run_coe c t).symm
  obtain ⟨-, ce, cl, hlt, -⟩ := h.2.2.2.2.2.1.1 C hC
  obtain ⟨f, hf, hb⟩ := hC.2.2.2
  obtain ⟨G, hG, eG⟩ := exists_G hf hU
  choose l hl e he hle e1 e2 e3 using fun s => edge_times (hs s) hC
  have hbij := hf.1.1.1.2.2.1
  have g0 : cvD (G (rlK 0)) = C.leave := by
    rw [eG]; show f (realPt 0) = _
    rw [N7_3Fin.realPt_zero]; exact hf.1.2.1
  have g1 : cvD (G ifK) = C.enter := (eG _).trans hf.1.2.2
  have gr : ∀ (s : Side) (r : ℝ), 0 < s.sign * r → cvD (G (rlK r)) ∈ (Z.across C s).openTrace := fun s r hr => by
    rw [eG, ← hb s]; exact ⟨realPt r, ⟨r, hr, rfl⟩, rfl⟩
  have onS : ∀ (s : Side), (Z.across C s).openTrace ⊆ (Z s).trace := fun s w hw => N47_2Fin.across_sub hC (N47_2Fin.open_sub _ hw)
  have get : ∀ {c : Curve} {w : Sph}, w ∈ c.trace → ∃ t : I, w = c.rep t := fun {c w} hw => by
    rw [trace_rep] at hw; obtain ⟨t, rfl⟩ := hw; exact ⟨t, rfl⟩
  refine ⟨(G, (⟨C.first X, N4_1.firstTime_mem X _⟩, ⟨C.last X, N4_1.firstTime_mem X _⟩), fun s => (⟨l s, hl s⟩, ⟨e s, he s⟩)), ⟨hG, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy s t heq
    have h1 : cvD (G y) ∈ C.U := by rw [eG]; exact hbij.mapsTo hy
    refine disjoint_left.1 (disk_rim h hC) h1 (rim_of (s := s) ?_)
    rw [show cvD (G y) = _ from heq, trace_rep]; exact ⟨t, rfl⟩
  · rw [rr]; exact g1.trans (first_run ce).symm
  · rw [rr]; exact g0.trans (first_run cl).symm
  · intro y u hu
    have h1 : X.run u ∈ closure C.U := by
      rw [← rr, hu]
      show cvD (G y) ∈ _
      rw [eG, (N38_1Fin.frontier_strip hf).2.1]; exact mem_image_of_mem f y.2
    exact in_int h hC u.2 h1
  · intro s r hr
    exact get (onS s (gr s r hr))
  · intro s r hr t heq
    have h1 := gr s r hr
    refine edge_free hs h.2.1 hC h1 (contact_of (onS s h1) (s' := s.opp) ?_ (by cases s <;> decide))
    rw [show cvD (G (rlK r)) = _ from heq, trace_rep]; exact ⟨t, rfl⟩
  · intro s; rw [rr]; exact g0.trans (e1 s).symm
  · intro s; rw [rr]; exact g1.trans (e2 s).symm
  · intro s u h1 h2
    have rn : ∀ r : ℝ, (rlK r).1 ∉ half := fun r => N7_3Fin.realPt_not_half r
    rcases (show l s ≤ u from h1).eq_or_lt with a | a
    · exact ⟨rlK 0, rn 0, g0.trans ((e1 s).symm.trans (by rw [rr, ← a]))⟩
    rcases (show (u : ℝ) ≤ e s from h2).eq_or_lt with b | b
    · exact ⟨ifK, N17_2Comp.pole_not_mem_half, g1.trans ((e2 s).symm.trans (by rw [rr, b]))⟩
    have h3 : (Z s).run u ∈ (Z.across C s).openTrace := by rw [e3]; exact ⟨u, ⟨a, b⟩, rfl⟩
    rw [← hb s] at h3
    obtain ⟨_, ⟨r, hr, rfl⟩, h4⟩ := h3
    exact ⟨rlK r, rn r, (eG _).trans (h4.trans (rr _ _).symm)⟩
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn hc
    exact ⟨⟨y, subset_closure hy⟩, hy, eG _⟩
  · intro s t ht
    rw [rr, e3] at ht
    obtain ⟨t', ht', h1⟩ := ht
    have := hs s ⟨(hl s).1.trans ht'.1.le, ht'.2.le.trans (he s).2⟩ t.2 h1
    rw [this] at ht'; exact ht'

/-- **A band around the path has the relation to the path.** -/
theorem pairs_of (h : Z.encloses X) : Pairs X.rep Z := by
  obtain ⟨ho, hf, hcl, hd⟩ := h
  have hs := fun s => (ho.1 s).1
  have rr : ∀ (c : Curve) (t : I), c.rep t = c.run t := fun c t => (N17_2Chart.run_coe c t).symm
  have eO : Ot (range X.rep) = Z.closedᶜ := by rw [hf, ← trace_rep]; exact (compl_compl _).symm
  have er : rgs (fun s => (Z s).rep) = Z.rim := by
    ext w
    simp only [rgs, mem_iUnion]
    constructor
    · rintro ⟨s, hw⟩; exact rim_of (s := s) (by rw [trace_rep]; exact hw)
    · intro hw; obtain ⟨s, hw⟩ := N57_2Fin.of_rim hw; exact ⟨s, by rw [← trace_rep]; exact hw⟩
  have hfr : frontier Z.closed = Z.rim := ho.2.2.2.2.2.2.2.2.2.2.2.2
  have hcc : IsClosed Z.closed := ho.2.2.2.2.2.2.2.2.2.2.1
  have hrim : Z.rim ⊆ Z.closed := subset_union_right
  have hsouth : north (-1) ∉ Z.closed := fun h1 => N57_2Fin.south_out (hcl h1)
  have eO' : Ot (rgs fun s => (Z s).rep) = Z.closedᶜ := by
    rw [er, N57_2Fin.fill_cover hcc ho.2.2.2.2.2.2.2.2.2.2.2.1.isPreconnected hsouth hrim hfr.subset]; exact (compl_compl _).symm
  have mr : ∀ s (t : I), (Z s).rep t ∈ Z.rim := fun s t => er ▸ mem_rgs (fun s => (Z s).rep) s t
  refine ⟨⟨fun s t => ?_, fun t => ?_, fun s n => ?_, fun s n => ?_, fun n => ?_⟩, fun s => ⟨hs s, ?_, ?_⟩⟩
  · rw [eO]; exact fun h1 => h1 (hrim (mr s t))
  · rw [eO', notMem_compl_iff, hf]
    show _ ∈ (Ot X.trace)ᶜ
    refine fun h1 => connectedComponentIn_subset _ _ h1 ?_
    rw [trace_rep]; exact ⟨t, rfl⟩
  · rw [eO]
    have h1 := hfr ▸ mr s (denseSeq I n)
    rw [frontier_eq_closure_inter_closure] at h1
    exact h1.2
  · set w := (Z s).rep (denseSeq I n) with hw
    have hwt : w ∈ (Z s).trace := by rw [trace_rep]; exact ⟨_, rfl⟩
    by_cases hc : w ∈ Z.contacts
    · have h1 := contact_on s.opp hc
      rw [trace_rep] at h1
      obtain ⟨t, ht⟩ := h1
      exact Or.inl ⟨t, ht.symm⟩
    · obtain ⟨C, ⟨hC, hm⟩, -⟩ := ho.2.2.2.1 s w ⟨hwt, hc⟩
      obtain ⟨e, h1, -, h3⟩ := exists_Ok ho hC (hd C hC)
      exact Or.inr ⟨e, h1, h3 s _ hm⟩
  · by_cases h1 : denseSeq Sph n ∈ Z.closed
    · rcases h1 with h1 | h1
      · obtain ⟨C, hC, hm⟩ := mem_iUnion₂.1 h1
        obtain ⟨e, h2, h3, -⟩ := exists_Ok ho hC (hd C hC)
        exact Or.inr (Or.inr ⟨e, h2, h3 _ hm⟩)
      · rw [← er] at h1
        obtain ⟨s, t, ht⟩ := mem_iUnion.1 h1
        exact Or.inl ⟨s, t, ht⟩
    · exact Or.inr (Or.inl (by rw [eO]; exact h1))
  · exact (ho.1 s).2.1.trans (N17_2Chart.run_coe X (1 : I))
  · exact (ho.1 s).2.2.trans (N17_2Chart.run_coe X (0 : I))

end IGBlueprint.Lib.N50_2Fin
