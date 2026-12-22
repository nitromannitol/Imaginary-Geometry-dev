import IGBlueprint.Lib.ExtWangWuLevelScene
import IGBlueprint.Lib.ExtWangWuLevelRoom

/-! # The scenes on the two sides

Four ordered lines `Wl`, `L`, `R`, `Wr` from left to right. In the chamber between `Wl` and `Wr`
the reading of `R` is pasted along the reading of `L` on the right (`scene_right`), and the reading
of `L` is pasted along the reading of `R` on the left (`scene_left`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint
open QuantumZipper (Hbar)
open InteractingSLE InteractingSLE.WangWu InteractingSLE.Sec7
open InteractingSLE.Sec7.Lemma71N InteractingSLE.Sec7.Lemma71O InteractingSLE.Sec7.Lemma71P
open InteractingSLE.Sec7.Lemma71I (IsSimpleProper NoCommonArc realPath arcRange_realPath)
open InteractingSLE.Sec7.Lemma71Pin (IsBetweenPt)

variable {A B : ℝ≥0 → ℂ}

/-- The order of two lines: `B` does not enter the right side of `A`. -/
def LeftOf (B A : ℝ≥0 → ℂ) : Prop := Disjoint (range B) (rightSideOf (range A))

theorem side_cases (hA : IsSimpleProper A) {z : ℂ} (hz : z ∈ H \ range A) :
    z ∈ leftSideOf (range A) ∨ z ∈ rightSideOf (range A) := by
  have h := hA.isProperArc.mem_leftSideOf_or_mem_rightSideOf hz.1
    (by rw [arcRange_realPath]; exact hz.2)
  rwa [arcRange_realPath] at h

theorem LeftOf.swap (hB : IsSimpleProper B) (hA : IsSimpleProper A) (h : LeftOf B A) :
    Disjoint (range A) (leftSideOf (range B)) := by
  have hβ' := hB.isProperArc
  have hα' := hA.isProperArc
  have h' : Disjoint (arcRange (realPath B)) (rightSideOf (arcRange (realPath A))) := by
    rw [arcRange_realPath, arcRange_realPath]; exact h
  have h2 := IsDiscCrosscut.disjoint_crossRange_crossSide_swap hα'.isDiscCrosscut_toDisc
    hβ'.isDiscCrosscut_toDisc ((disjoint_rightSideOf_iff hα' hβ').1 h')
  rw [Set.disjoint_left]
  intro z hzα hzL
  have hzH : z ∈ H := hzL.1.1
  have hzα' : z ∈ arcRange (realPath A) := by rw [arcRange_realPath]; exact hzα
  rw [← arcRange_realPath B] at hzL
  exact Set.disjoint_left.1 h2
    ((hα'.cayley_mem_crossRange_iff (Hbar_sub_H hzH)).2 hzα') ((hβ'.mem_leftSideOf_iff hzH).1 hzL)

theorem sides_of (hA : IsSimpleProper A) :
    Sides (range A) (rightSideOf (range A)) (leftSideOf (range A)) := by
  have hcl : IsClosed (range A) := Lemma71Pin.IsSimpleProper.isClosed_range hA
  refine ⟨AuditFix.Frontier.isOpen_sideOf (I := Ioi 0) hcl,
    AuditFix.Frontier.isOpen_sideOf (I := Iio 0) hcl, ?_, ?_, ?_⟩
  · have := hA.isProperArc.disjoint_leftSideOf_rightSideOf
    rw [arcRange_realPath] at this
    exact this.symm
  · rintro T hT hTA ⟨z, hzT, hz⟩ w hw
    exact mem_rightSideOf_of_mem_connectedComponentIn hz (hT.subset_connectedComponentIn hzT hTA hw)
  · rintro T hT hTA ⟨z, hzT, hz⟩ w hw
    exact mem_leftSideOf_of_mem_connectedComponentIn hz (hT.subset_connectedComponentIn hzT hTA hw)

theorem Sides.symm {A SA SO : Set ℂ} (h : Sides A SA SO) : Sides A SO SA :=
  ⟨h.openO, h.openA, h.disj.symm, h.connO, h.connA⟩

/-- A common point of the outer two of three ordered lines is on the middle line. -/
theorem mem_middle {R M L : ℝ≥0 → ℂ} (hR : IsSimpleProper R) (hM : IsSimpleProper M)
    (h1 : LeftOf M R) (h2 : LeftOf L M) : range R ∩ range L ⊆ range M := by
  rintro z ⟨⟨t, rfl⟩, hzL⟩
  by_contra hzM
  have ht : 0 < t := by
    rcases eq_zero_or_pos t with h | h
    · exact absurd ⟨0, by rw [h, hM.2.2.1, hR.2.2.1]⟩ hzM
    · exact h
  rcases side_cases hM ⟨hR.2.2.2.1 t ht, hzM⟩ with h | h
  · exact disjoint_left.1 (h1.swap hM hR) (mem_range_self t) h
  · exact disjoint_left.1 h2 hzL h

theorem noCommon_near (h : NoCommonArc A B) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ≥0, dist u t < ε ∧ A u ∉ range B := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
  have ha0 : (0 : ℝ) < a := lt_of_le_of_lt t.2 ha1
  obtain ⟨u, hu1, hu2, hu⟩ := h a b (by exact_mod_cast ha0) (by exact_mod_cast hb1)
  refine ⟨u, ?_, hu⟩
  rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
  linarith

theorem betweenPt_of (hA : IsSimpleProper A) (hB : IsSimpleProper B) {z : ℂ}
    (hz : z ∈ leftSideOf (range A)) (hz' : z ∈ rightSideOf (range B)) :
    IsBetweenPt (range A) (range B) z := by
  have h1 := (sides_of hA).disj
  have h2 := (sides_of hB).disj
  exact (Lemma71Pin.isBetweenPt_iff hA hB).2 ⟨⟨hz.1.1, fun h => h.elim hz.1.2 hz'.1.2⟩,
    fun h => disjoint_left.1 h1 h hz, fun h => disjoint_left.1 h2 hz' h⟩

theorem closure_two (hA : IsSimpleProper A) (hB : IsSimpleProper B) :
    closure (range A ∪ range B) = range A ∪ range B :=
  ((Lemma71Pin.IsSimpleProper.isClosed_range hA).union
    (Lemma71Pin.IsSimpleProper.isClosed_range hB)).closure_eq

variable {Wl Wr L R ηL ηR : ℝ≥0 → ℂ} {C : Set ℂ} {c : Chart} {e : ℕ → ℂ} {Ck : ℕ → Set ℂ}
  {ck : ℕ → Chart} {Dk : ℕ → ℝ≥0 → ℂ}

theorem ChamberAt.reads (h : ChamberAt Wl Wr L C c ηL) :
    Room (land c) C ∧ Reads (land c) L ηL ∧ (∀ u, ηL u ∈ closure (range ηL ∩ H)) := by
  obtain ⟨a, b, Ψ, γ', κ, e, hP, hη⟩ := h
  exact ⟨room_of_frame hP.frame, reads_of_seg hP e hη, dense_of_seg hP e hη⟩

theorem ChamberAt.walls (h : ChamberAt Wl Wr L C c ηL) :
    IsSimpleProper Wl ∧ IsSimpleProper Wr ∧ IsSimpleProper L ∧
      C ⊆ leftSideOf (range Wr) ∩ rightSideOf (range Wl) ∧
      (∃ z, C = connectedComponentIn (H \ (range Wr ∪ range Wl)) z) ∧
      (∀ x : ℝ, x < 0 → land c x ∈ range Wl ∩ H ∧ land c x ∉ range Wr) ∧
      (∀ x : ℝ, 0 < x → land c x ∈ range Wr ∩ H ∧ land c x ∉ range Wl) ∧
      land c 0 ∈ range Wr ∧ land c 0 ∈ range Wl := by
  obtain ⟨a, b, Ψ, γ', κ, e, hP, -⟩ := h
  have hF := hP.frame
  refine ⟨hF.hβ, hF.hα, hP.hγ, hF.subset_sides, ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨z, -, -, -, hz⟩ := hF.hC
    exact ⟨z, hz⟩
  · obtain ⟨s, hs, hsα, he⟩ := PocketFrame.land_ofReal_neg hF hx
    rw [he]
    exact ⟨⟨mem_range_self s, hF.hβ.2.2.2.1 s hs⟩, hsα⟩
  · obtain ⟨s, hs, hsβ, he⟩ := PocketFrame.land_ofReal_pos hF hx
    rw [he]
    exact ⟨⟨mem_range_self s, hF.hα.2.2.2.1 s hs⟩, hsβ⟩
  · rw [PocketFrame.land_zero hF]; exact mem_range_self _
  · obtain ⟨s, hs⟩ := PocketFrame.exists_land_zero_eq hF
    rw [hs]; exact mem_range_self _

/-- **The right scene.** -/
theorem scene_right (he : DenseRange e) (hL : ChamberAt Wl Wr L C c ηL)
    (hR : ChamberAt Wl Wr R C c ηR) (o1 : LeftOf Wl L) (o2 : LeftOf L Wr) (o3 : LeftOf L R)
    (o4 : LeftOf R Wr) (hNC : NoCommonArc R L)
    (gL : N4_5I.Good (N15_1.chordOf hL.reads.2.1.proper))
    (gR : N4_5I.Good (N15_1.chordOf hR.reads.2.1.proper))
    (inner : ∀ k, IsBetweenPt (range Wr) (range L) (e k) →
      Ck k = connectedComponentIn (H \ closure (range Wr ∪ range L)) (e k) ∧
        ChamberAt L Wr R (Ck k) (ck k) (Dk k)) :
    Scene .right (land c) C L R ηL ηR (fun k => land (ck k)) Dk := by
  obtain ⟨hWl, hWr, hLs, hCs, hCc, hneg, hpos, -, -⟩ := hL.walls
  have hRs := hR.walls.2.2.1
  have hS := sides_of hLs
  refine scene_of (W := range Wr) (V := range Wl) he hL.reads.1 hL.reads.2.1 hR.reads.2.1 hRs.2.1
    hRs.1 gL gR hR.reads.2.2 hS hCc
    (fun x hx => (hpos x (by simpa [Side.sign] using hx)).1)
    (fun x hx => (hneg x (by simpa [Side.sign] using hx)).1) ?_ ?_ (o3.swap hLs hRs)
    (mem_middle hWr hRs o4 o3) (fun t ε hε => noCommon_near hNC t hε) ?_
  · rintro z ⟨hz, hzL⟩
    exact (side_cases hLs hzL).resolve_left fun h => disjoint_left.1 (o2.swap hLs hWr) hz h
  · rintro z ⟨hz, hzL⟩
    exact (side_cases hLs hzL).resolve_right fun h => disjoint_left.1 o1 hz h
  · intro k hk hkC
    obtain ⟨hCk, hch⟩ := inner k (betweenPt_of hWr hLs (hCs hkC).1 hk)
    rw [closure_two hWr hLs] at hCk
    obtain ⟨-, -, -, -, -, hn, hp, -, h0⟩ := hch.walls
    refine ⟨hCk ▸ hch.reads.1, fun x hx => (hp x (by simpa [Side.sign] using hx)).2,
      fun x hx => ?_, hch.reads.2.1⟩
    rcases lt_trichotomy x 0 with h | h | h
    · exact (hn x h).1.1
    · rw [h]; exact_mod_cast h0
    · exact absurd (by simpa [Side.sign] using h) hx

/-- **The left scene.** -/
theorem scene_left (he : DenseRange e) (hL : ChamberAt Wl Wr L C c ηL)
    (hR : ChamberAt Wl Wr R C c ηR) (o1 : LeftOf Wl R) (o2 : LeftOf R Wr) (o3 : LeftOf L R)
    (o4 : LeftOf Wl L) (hNC : NoCommonArc L R)
    (gL : N4_5I.Good (N15_1.chordOf hL.reads.2.1.proper))
    (gR : N4_5I.Good (N15_1.chordOf hR.reads.2.1.proper))
    (inner : ∀ k, IsBetweenPt (range R) (range Wl) (e k) →
      Ck k = connectedComponentIn (H \ closure (range R ∪ range Wl)) (e k) ∧
        ChamberAt Wl R L (Ck k) (ck k) (Dk k)) :
    Scene .left (land c) C R L ηR ηL (fun k => land (ck k)) Dk := by
  obtain ⟨hWl, hWr, hRs, hCs, hCc, hneg, hpos, -, -⟩ := hR.walls
  have hLs := hL.walls.2.2.1
  have hS := (sides_of hRs).symm
  refine scene_of (W := range Wl) (V := range Wr) he hR.reads.1 hR.reads.2.1 hL.reads.2.1 hLs.2.1
    hLs.1 gR gL hL.reads.2.2 hS (by rwa [union_comm])
    (fun x hx => (hneg x (by simpa [Side.sign] using hx)).1)
    (fun x hx => (hpos x (by simpa [Side.sign] using hx)).1) ?_ ?_ o3
    (fun z hz => mem_middle hRs hLs o3 o4 ⟨hz.2, hz.1⟩) (fun t ε hε => noCommon_near hNC t hε) ?_
  · rintro z ⟨hz, hzR⟩
    exact (side_cases hRs hzR).resolve_right fun h => disjoint_left.1 o1 hz h
  · rintro z ⟨hz, hzR⟩
    exact (side_cases hRs hzR).resolve_left fun h => disjoint_left.1 (o2.swap hRs hWr) hz h
  · intro k hk hkC
    obtain ⟨hCk, hch⟩ := inner k (betweenPt_of hRs hWl hk (hCs hkC).2)
    rw [closure_two hRs hWl] at hCk
    obtain ⟨-, -, -, -, -, hn, hp, h0, -⟩ := hch.walls
    rw [union_comm (range Wl)]
    refine ⟨hCk ▸ hch.reads.1, fun x hx => (hn x (by simpa [Side.sign] using hx)).2,
      fun x hx => ?_, hch.reads.2.1⟩
    rcases lt_trichotomy x 0 with h | h | h
    · exact absurd (by simpa [Side.sign] using h) hx
    · rw [h]; exact_mod_cast h0
    · exact (hp x h).1.1

end IGBlueprint.Lib.ExtWangWuLevel
