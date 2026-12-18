import IGBlueprint.Lib.N4_6BankNhd
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.LiftedFuture

/-! Near a common cleared incoming arc, both pulled-back earlier trace sets
coincide in one relative neighborhood. This removes the divergent histories
using compact clearance at the receiving bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N4_6ClearArc

open IGBlueprint IGBlueprint.Lib.N4_6BankNhd

/-- The chosen inverse is an actual inverse throughout the image of the closed cap. -/
theorem inverse_spec {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {y : Sph} (hy : y ∈ A.neighborhood C) :
    InverseOn A.f (closure (onSphere C.inside)) y ∈ closure (onSphere C.inside) ∧
      A.f (InverseOn A.f (closure (onSphere C.inside)) y) = y := by
  exact Classical.epsilon_spec hy

theorem inverse_left {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {z : Sph} (hz : z ∈ closure (onSphere C.inside)) :
    InverseOn A.f (closure (onSphere C.inside)) (A.f z) = z := by
  have h := inverse_spec hA (show A.f z ∈ A.neighborhood C from ⟨z,hz,rfl⟩)
  exact hA.2.2.1 h.1 hz h.2

/-- The inverse chosen in the frozen piece definition is continuous on the
receiving neighborhood. -/
theorem continuousOn_inverse {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) : ContinuousOn (InverseOn A.f (closure (onSphere C.inside))) (A.neighborhood C) := by
  let K := closure (onSphere C.inside)
  have h := LiftedFuture.continuousOn_invFunOn (K := K) isClosed_closure.isCompact hA.2.1 hA.2.2.1
  refine h.congr ?_
  rintro _ ⟨z,hz,rfl⟩
  exact (inverse_left hA hz).trans (hA.2.2.1.leftInvOn_invFunOn hz).symm

/-- Membership in the observed incoming piece is exactly membership in the
physical incoming interval after applying the receiving chart. -/
theorem mem_piece_trace_iff {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {c : Curve} {u t x : ℝ} (hclear : A.clear C c u t x)
    {z : Sph} (hz : z ∈ closure (onSphere C.inside)) :
    z ∈ (A.piece C c u t).trace ↔ A.f z ∈ c.run '' Icc u t := by
  obtain ⟨hu,hut,ht1,hend,hinside,hclear,hsimple⟩ := hclear
  have htr : (c.part u t).trace ⊆ A.neighborhood C := by
    rw [N15_1.trace_part c hu hut.le ht1.le]
    exact hinside
  have hK : IsCompact (A.neighborhood C) := isClosed_closure.isCompact.image_of_continuousOn hA.2.1
  have heq : (A.piece C c u t).trace =
      InverseOn A.f (closure (onSphere C.inside)) '' (c.part u t).trace := by
    unfold BankView.piece
    rw [N17_2Chart.map_eq hK htr (continuousOn_inverse hA),N15_3G1Cut.trace_ofRaw,N15_3G1Cut.trace_eq_range (c.part u t)]
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(c.part u t).rep q,⟨q,rfl⟩,rfl⟩
    · rintro ⟨_,⟨q,rfl⟩,rfl⟩
      exact ⟨q,rfl⟩
  rw [heq,N15_1.trace_part c hu hut.le ht1.le]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [(inverse_spec hA (hinside hy)).2]
  · intro h
    exact ⟨A.f z,h,inverse_left hA hz⟩

/-- The divergent earlier prefix has compact trace and misses the cleared point
in the receiving chart. -/
theorem closed_earlier_preimage {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (c : Curve) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    IsClosed (closure (onSphere C.inside) ∩ A.f ⁻¹' (c.run '' Icc 0 u)) := by
  have hc : IsCompact (c.run '' Icc 0 u) :=
    isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run c).mono (Icc_subset_Icc_right hu1))
  exact hA.2.1.preimage_isClosed_of_isClosed isClosed_closure hc.isClosed

/-- The two physical past traces, read in the same bank chart, coincide in an
open relative neighborhood of the common terminal point. Earlier histories
are absent there, and the equality comes from the given common incoming arc. -/
theorem common_past_nhd {C : Cap} {A B : BankView} {v : ℝ} {s : Side}
    (hC : C.valid) (hA : A.good C v s) (hB : B.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {c d : Curve} {u t r q : ℝ} (hc : A.clear C c u t x) (hd : B.clear C d r q x)
    (he : A.piece C c u t = B.piece C d r q) :
    ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧
      ∀ z ∈ O ∩ closure (onSphere C.inside),
        (A.f z ∉ c.run '' Icc 0 u) ∧ (B.f z ∉ d.run '' Icc 0 r) ∧
        (A.f z ∈ c.run '' Icc 0 t ↔ B.f z ∈ d.run '' Icc 0 q) := by
  let K := closure (onSphere C.inside)
  let E := K ∩ A.f ⁻¹' (c.run '' Icc 0 u)
  let F := K ∩ B.f ⁻¹' (d.run '' Icc 0 r)
  have hE : IsClosed E := closed_earlier_preimage hA c u hc.1 (hc.2.1.le.trans hc.2.2.1.le)
  have hF : IsClosed F := closed_earlier_preimage hB d r hd.1 (hd.2.1.le.trans hd.2.2.1.le)
  have hxE : realPt x ∉ E := fun h => hc.2.2.2.2.2.1 h.2
  have hxF : realPt x ∉ F := fun h => hd.2.2.2.2.2.1 h.2
  refine ⟨Eᶜ ∩ Fᶜ,hE.isOpen_compl.inter hF.isOpen_compl,⟨hxE,hxF⟩,?_⟩
  intro z hz
  have hzA : A.f z ∉ c.run '' Icc 0 u := fun h => hz.1.1 ⟨hz.2,h⟩
  have hzB : B.f z ∉ d.run '' Icc 0 r := fun h => hz.1.2 ⟨hz.2,h⟩
  refine ⟨hzA,hzB,?_⟩
  have ha : A.f z ∈ c.run '' Icc 0 t ↔ A.f z ∈ c.run '' Icc u t := by
    constructor
    · rintro ⟨k,hk,he⟩
      have huk : u ≤ k := by by_contra hn; exact hzA ⟨k,⟨hk.1,(lt_of_not_ge hn).le⟩,he⟩
      exact ⟨k,⟨huk,hk.2⟩,he⟩
    · rintro ⟨k,hk,he⟩
      exact ⟨k,⟨hc.1.trans hk.1,hk.2⟩,he⟩
  have hb : B.f z ∈ d.run '' Icc 0 q ↔ B.f z ∈ d.run '' Icc r q := by
    constructor
    · rintro ⟨k,hk,he⟩
      have hrk : r ≤ k := by by_contra hn; exact hzB ⟨k,⟨hk.1,(lt_of_not_ge hn).le⟩,he⟩
      exact ⟨k,⟨hrk,hk.2⟩,he⟩
    · rintro ⟨k,hk,he⟩
      exact ⟨k,⟨hd.1.trans hk.1,hk.2⟩,he⟩
  rw [ha,hb,← mem_piece_trace_iff hA hc hz.2,← mem_piece_trace_iff hB hd hz.2,he]

end IGBlueprint.Lib.N4_6ClearArc
