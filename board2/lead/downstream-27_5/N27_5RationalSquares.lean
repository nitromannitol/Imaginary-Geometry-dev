import IGBlueprint.Lib.RationalBallCover

/-! A finite rational polygonal neighborhood of a compact connected
arc, with prescribed compact clearance. The neighborhood is selected
from a countable list of unions of rational coordinate squares. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5RationalSquares

abbrev SquareIndex := ℚ×ℚ×ℚ

def openSquare (b : SquareIndex) : Set ℂ :=
  {z | |z.re-(b.1:ℝ)|<(b.2.2:ℝ) ∧ |z.im-(b.2.1:ℝ)|<(b.2.2:ℝ)}

def closedSquare (b : SquareIndex) : Set ℂ :=
  {z | |z.re-(b.1:ℝ)|≤(b.2.2:ℝ) ∧ |z.im-(b.2.1:ℝ)|≤(b.2.2:ℝ)}

def openUnion (S : Finset SquareIndex) : Set ℂ := ⋃ b∈S,openSquare b

def closedUnion (S : Finset SquareIndex) : Set ℂ := ⋃ b∈S,closedSquare b

theorem isOpen_square (b : SquareIndex) : IsOpen (openSquare b) :=
  (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)

theorem isClosed_square (b : SquareIndex) : IsClosed (closedSquare b) :=
  (isClosed_le (continuous_re.sub continuous_const).abs continuous_const).inter
    (isClosed_le (continuous_im.sub continuous_const).abs continuous_const)

theorem square_subset_closed (b : SquareIndex) : openSquare b⊆closedSquare b :=
  fun _ hz=>⟨hz.1.le,hz.2.le⟩

theorem convex_closed_square (b : SquareIndex) : Convex ℝ (closedSquare b) := by
  have he : closedSquare b =
      (reLm ⁻¹' Icc ((b.1:ℝ)-b.2.2) ((b.1:ℝ)+b.2.2)) ∩
        (imLm ⁻¹' Icc ((b.2.1:ℝ)-b.2.2) ((b.2.1:ℝ)+b.2.2)) := by
    ext z
    change (|z.re-(b.1:ℝ)|≤(b.2.2:ℝ) ∧ |z.im-(b.2.1:ℝ)|≤(b.2.2:ℝ)) ↔
      (((b.1:ℝ)-b.2.2≤z.re ∧ z.re≤(b.1:ℝ)+b.2.2) ∧
        ((b.2.1:ℝ)-b.2.2≤z.im ∧ z.im≤(b.2.1:ℝ)+b.2.2))
    rw [abs_le,abs_le]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rw [he]
  exact ((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage imLm)

theorem exists_square {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z∈O) :
    ∃ b : SquareIndex,z∈openSquare b ∧ closedSquare b⊆O := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨q1,hq1,hq1'⟩ := exists_rat_btwn (show z.re-δ/8<z.re+δ/8 by linarith)
  obtain ⟨q2,hq2,hq2'⟩ := exists_rat_btwn (show z.im-δ/8<z.im+δ/8 by linarith)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show δ/4<δ/3 by linarith)
  refine ⟨(q1,q2,r),?_,?_⟩
  · change |z.re-(q1:ℝ)|<(r:ℝ) ∧ |z.im-(q2:ℝ)|<(r:ℝ)
    rw [abs_lt,abs_lt]
    constructor <;> constructor <;> linarith
  · intro w hw
    change |w.re-(q1:ℝ)|≤(r:ℝ) ∧ |w.im-(q2:ℝ)|≤(r:ℝ) at hw
    have hwr : |w.re-z.re|≤(r:ℝ)+δ/8 := by
      have h := abs_le.mp hw.1
      apply abs_le.mpr
      constructor <;> linarith [h.1,h.2]
    have hwi : |w.im-z.im|≤(r:ℝ)+δ/8 := by
      have h := abs_le.mp hw.2
      apply abs_le.mpr
      constructor <;> linarith [h.1,h.2]
    apply hsub
    rw [mem_ball,Complex.dist_eq]
    have hl := Complex.norm_le_abs_re_add_abs_im (w-z)
    simp only [sub_re,sub_im] at hl
    linarith

theorem isClosed_union (S : Finset SquareIndex) : IsClosed (closedUnion S) :=
  S.finite_toSet.isClosed_biUnion fun b _=>isClosed_square b

theorem isCompact_square (b : SquareIndex) : IsCompact (closedSquare b) := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_square b)
  apply (isBounded_closedBall (x:=N14_1.ctr b) (r:=2*|(b.2.2:ℝ)|)).subset
  intro z hz
  rw [mem_closedBall,Complex.dist_eq]
  have h := Complex.norm_le_abs_re_add_abs_im (z-N14_1.ctr b)
  simp only [sub_re,sub_im,N14_1.ctr,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,
    mul_zero,mul_one,zero_mul,zero_sub,sub_zero,zero_add,add_zero] at h
  linarith [hz.1,hz.2,le_abs_self (b.2.2:ℝ)]

theorem isCompact_union (S : Finset SquareIndex) : IsCompact (closedUnion S) :=
  S.finite_toSet.isCompact_biUnion fun b _=>isCompact_square b

theorem open_subset_closed (S : Finset SquareIndex) : openUnion S⊆closedUnion S :=
  iUnion_mono fun b=>iUnion_mono fun _=>square_subset_closed b

/-- The finite polygon is attached to the connected set it covers;
every member of the finite cover intersects that set. -/
theorem exists_closed_polygon {K O : Set ℂ} (hK : IsCompact K)
    (hConn : IsConnected K) (hO : IsOpen O) (hKO : K⊆O) :
    ∃ S : Finset SquareIndex,K⊆openUnion S ∧ closedUnion S⊆O ∧
      IsConnected (closedUnion S) := by
  let ι := {b : SquareIndex // closedSquare b⊆O ∧ (openSquare b∩K).Nonempty}
  have hcov : K⊆⋃ i : ι,openSquare i.1 := by
    intro z hz
    obtain ⟨b,hb,hbO⟩ := exists_square hO (hKO hz)
    exact mem_iUnion.2 ⟨⟨b,hbO,z,hb,hz⟩,hb⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover (fun i : ι=>openSquare i.1)
    (fun i=>isOpen_square i.1) hcov
  let S := T.map (Function.Embedding.subtype _)
  have hS (b : SquareIndex) (hb : b∈S) :
      closedSquare b⊆O ∧ (openSquare b∩K).Nonempty := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.1 hb
    exact i.2
  have hKU : K⊆openUnion S := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hT hz)
    obtain ⟨hit,hiz⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨i.1,mem_iUnion.2 ⟨Finset.mem_map_of_mem _ hit,hiz⟩⟩
  refine ⟨S,hKU,iUnion_subset fun b=>iUnion_subset fun hb=>(hS b hb).1,?_⟩
  have hKC := hKU.trans (open_subset_closed S)
  refine ⟨hConn.1.mono hKC,?_⟩
  have hEq : closedUnion S=⋃₀ ((fun b=>closedSquare b∪K) '' (S:Set SquareIndex)) := by
    ext z
    simp only [closedUnion,mem_iUnion,mem_sUnion,mem_image,Finset.mem_coe]
    constructor
    · rintro ⟨b,hb,hz⟩
      exact ⟨_,⟨b,hb,rfl⟩,Or.inl hz⟩
    · rintro ⟨_,⟨b,hb,rfl⟩,hz|hz⟩
      · exact ⟨b,hb,hz⟩
      · simpa only [closedUnion,mem_iUnion] using hKC hz
  rw [hEq]
  obtain ⟨z,hz⟩ := hConn.1
  refine isPreconnected_sUnion z _ (fun s hs=>?_) (fun s hs=>?_)
  · obtain ⟨b,_,rfl⟩ := hs
    exact Or.inr hz
  · obtain ⟨b,hb,rfl⟩ := hs
    obtain ⟨w,hw,hwK⟩ := (hS b hb).2
    exact IsPreconnected.union' ⟨w,square_subset_closed b hw,hwK⟩
      (convex_closed_square b).isPreconnected hConn.2

end IGBlueprint.Lib.N27_5RationalSquares

#print axioms IGBlueprint.Lib.N27_5RationalSquares.exists_closed_polygon
