import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N79_1RulHldLst
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N79_1RulMat

/-!
# Step 1b of 79.1, `HoldStep`: from the two lines to chambers

`Frame I B C f g …`: the two curves `B`, `C` of `AnnularCut.pieces` are the parts in the closed strip of the two new lines.
`Frame.countable`: countably many complete chambers. `Frame.last`: a last chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N29_1 N29_5Fin

/-- The chambers of two curves in the strip, as in `AnnularCut.disks`. -/
def chambers (I : AnnularCut) (B C : Curve) (G : Set ℂ) : Set Chamber :=
  {D : Chamber | IsComp (I.strip \ (B.trace ∪ C.trace)) D.U ∧ D.marked ∧ D.U ⊆ pt '' G ∧ D.enter ∈ B.trace ∩ C.trace ∧
    (D.leave ∈ I.oneEdge ∨ D.leave ∈ B.trace ∩ C.trace ∧ B.firstTime {D.enter} < B.firstTime {D.leave})}

/-- The curve `B` is the part of the line `F` in the closed strip. -/
structure Reads (B : Curve) (F : ℝ → ℂ) (M : ℝ) : Prop where
  pole : pole ∉ B.trace
  mem : ∀ z : ℂ, pt z ∈ B.trace ↔ z ∈ range F ∧ z.re ∈ Icc 0 M

structure Frame (I : AnnularCut) (B C : Curve) (f g : ℝ → ℂ) (e e' s₀ s₀' H Y Y' : ℝ) : Prop where
  X : Duo f g e e' s₀ s₀' H I.modulus Y Y'
  B : Reads B (dev f s₀ H) I.modulus
  C : Reads C (dev g s₀' H) I.modulus

theorem pt_emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem exists_pt {x : Sph} (h : x ≠ pole) : ∃ z, x = pt z := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => exact ⟨z, rfl⟩

theorem preconn_pt {S : Set ℂ} : IsPreconnected (pt '' S) ↔ IsPreconnected S := pt_emb.isInducing.isPreconnected_image

theorem closure_pt {S : Set ℂ} {z : ℂ} : pt z ∈ closure (pt '' S) ↔ z ∈ closure S := by
  rw [pt_emb.isInducing.closure_eq_preimage_closure_image]; rfl

theorem isOpen_comp {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] {O U : Set X} (hO : IsOpen O) (hU : IsComp O U) :
    IsOpen U := by
  obtain ⟨z, -, rfl⟩ := hU; exact hO.connectedComponentIn

/-- An open plane set has countably many components. -/
theorem countable_comp {O : Set ℂ} (hO : IsOpen O) : {U : Set ℂ | IsComp O U}.Countable := by
  have h : {U : Set ℂ | IsComp O U}.PairwiseDisjoint id := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
  refine h.countable_of_isOpen (fun U hU => isOpen_comp hO hU) ?_
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, mem_connectedComponentIn hz⟩

variable {I : AnnularCut} {B C : Curve} {f g : ℝ → ℂ} {e e' s₀ s₀' H M Y Y' : ℝ}

/-- The regions between the new lines are between the old ones. -/
theorem Duo.out (X : Duo f g e e' s₀ s₀' H M Y Y') : Gap (dev f s₀ H) (dev g s₀' H) ⊆ Gap f g := by
  have h1 : Below f (dev f s₀ H) := below_of_up X.D.proper X.D.dev_proper (X.D.above X.low X.lt)
  have h2 : Below (cj g) (dev (cj g) s₀' (-H)) :=
    below_of_up X.conj.D.proper X.conj.D.dev_proper (X.conj.D.above X.conj.low X.conj.lt)
  rintro z ⟨hz1, hz2⟩
  refine ⟨h1.2 hz1, (mem_up_cj g z).1 (h2.2 ?_)⟩
  rw [dev_cj]; exact (mem_up_cj _ z).2 hz2

namespace Frame

variable (P : Frame I B C f g e e' s₀ s₀' H Y Y')
include P

theorem strip_eq : I.strip \ (B.trace ∪ C.trace) = pt '' Duo.room f g s₀ s₀' H I.modulus := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hx⟩
    have hz' : z.re ∈ Icc 0 I.modulus := ⟨hz.1.le, hz.2.le⟩
    exact ⟨z, ⟨hz, fun h => hx (Or.inl ((P.B.mem z).2 ⟨h, hz'⟩)), fun h => hx (Or.inr ((P.C.mem z).2 ⟨h, hz'⟩))⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h1, h2⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro (h | h)
    · exact h1 ((P.B.mem z).1 h).1
    · exact h2 ((P.C.mem z).1 h).1

theorem isOpen_room : IsOpen (Duo.room f g s₀ s₀' H I.modulus) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    ((closed_range P.X.D.dev_proper).isOpen_compl.inter (closed_range P.X.D'.dev_proper).isOpen_compl)

/-- A chamber, read in the plane. -/
theorem read {U' : Region} (h : IsComp (I.strip \ (B.trace ∪ C.trace)) U') :
    ∃ U, U' = pt '' U ∧ IsComp (Duo.room f g s₀ s₀' H I.modulus) U := by
  rw [P.strip_eq] at h
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h
  refine ⟨connectedComponentIn (Duo.room f g s₀ s₀' H I.modulus) z, ?_, z, hz, rfl⟩
  refine Subset.antisymm ?_ ((preconn_pt.2 isPreconnected_connectedComponentIn).subset_connectedComponentIn
    ⟨z, mem_connectedComponentIn hz, rfl⟩ (image_mono (connectedComponentIn_subset _ _)))
  have h1 : connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z) =
      pt '' (pt ⁻¹' connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z)) :=
    (image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))).symm
  rw [h1]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn ⟨z, hz, rfl⟩) ?_)
  · rw [← preconn_pt, ← h1]; exact isPreconnected_connectedComponentIn
  · intro w hw
    obtain ⟨w', hw', he⟩ := connectedComponentIn_subset _ _ hw
    rwa [← pt_emb.injective he]

theorem countable : {D ∈ chambers I B C (Gap f g) | Disjoint (closure D.U) I.oneEdge}.Countable := by
  classical
  have key : ∀ U : Set ℂ, IsComp (Duo.room f g s₀ s₀' H I.modulus) U →
      {D ∈ chambers I B C (Gap f g) | Disjoint (closure D.U) I.oneEdge ∧ D.U = pt '' U}.Countable := by
    intro U hU
    by_cases hG : U ⊆ Gap f g
    · have hmax : ∀ V : Set ℂ, IsPreconnected V → V ⊆ Duo.room f g s₀ s₀' H I.modulus → (V ∩ U).Nonempty → V ⊆ U := by
        obtain ⟨z, hz, rfl⟩ := hU
        rintro V hV hVR ⟨w, hw1, hw2⟩
        rw [connectedComponentIn_eq hw2]
        exact hV.subset_connectedComponentIn hw1 hVR
      have hUp : IsPreconnected U := by obtain ⟨z, hz, rfl⟩ := hU; exact isPreconnected_connectedComponentIn
      have hUR : U ⊆ Duo.room f g s₀ s₀' H I.modulus := by obtain ⟨z, hz, rfl⟩ := hU; exact connectedComponentIn_subset _ _
      obtain ⟨p₁, p₂, hp⟩ := P.X.contacts hUp (P.X.comp_gap hUR hG hmax)
      have hx : ∀ x : Sph, x ∈ closure (pt '' U) → x ∈ B.trace ∩ C.trace → x ∈ ({pt p₁, pt p₂} : Set Sph) := by
        intro x hx hxB
        obtain ⟨p, rfl⟩ := exists_pt (fun h => P.B.pole (h ▸ hxB.1) : x ≠ IGBlueprint.pole)
        rcases hp p (closure_pt.1 hx) ((P.B.mem p).1 hxB.1).1 ((P.C.mem p).1 hxB.2).1 with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h]; rfl)
      have hfin : ((fun q : Sph × Sph => (⟨pt '' U, q.1, q.2⟩ : Chamber)) ''
          (({pt p₁, pt p₂} : Set Sph) ×ˢ ({pt p₁, pt p₂} : Set Sph))).Finite := ((toFinite _).prod (toFinite _)).image _
      refine hfin.countable.mono ?_
      rintro ⟨V, x, y⟩ ⟨⟨-, hm, -, h1, h2⟩, h3, h4⟩
      have h4 : V = pt '' U := h4
      subst h4
      have hchart : ∃ F, StripChart F (pt '' U) x y := hm
      obtain ⟨F, ⟨⟨⟨-, -, hbij, -, -⟩, hcont⟩, hx0, hy0⟩, -⟩ := hchart
      have him : F '' closure half ⊆ closure (pt '' U) := hcont.image_closure.trans (closure_mono hbij.image_eq.subset)
      have hxc : x ∈ closure (pt '' U) := him ⟨pt 0, (congrArg pt Complex.ofReal_zero : realPt 0 = pt 0) ▸ N9_8.realPt_mem_closure_half 0, hx0⟩
      have hyc : y ∈ closure (pt '' U) := him ⟨IGBlueprint.pole, N1_1.pole_mem_closure_half, hy0⟩
      refine ⟨(x, y), ⟨hx x hxc h1, hx y hyc ?_⟩, rfl⟩
      rcases h2 with h2 | h2
      · exact absurd h2 (Set.disjoint_left.1 h3 hyc)
      · exact h2.1
    · convert countable_empty (α := Chamber)
      refine eq_empty_of_forall_notMem ?_
      rintro D ⟨⟨-, -, h, -⟩, -, hD⟩
      refine hG fun z hz => ?_
      obtain ⟨w, hw, he⟩ := h (hD ▸ ⟨z, hz, rfl⟩ : pt z ∈ D.U)
      rwa [← pt_emb.injective he]
  refine ((countable_comp P.isOpen_room).biUnion fun U hU => key U hU).mono ?_
  intro D hD
  obtain ⟨U, hU, hU'⟩ := P.read hD.1.1
  exact mem_biUnion hU' ⟨hD.1, hD.2, hU⟩

/-- **There is a last chamber.** -/
theorem last : ∃ D ∈ chambers I B C (Gap f g), D.leave ∈ I.oneEdge ∧ IGBlueprint.pole ∉ closure D.U ∧ D.enter ∉ I.oneEdge := by
  have X := P.X
  have posF : ∀ t, 0 ≤ t → 0 ≤ (dev f s₀ H t).re := fun t ht => by
    rcases le_total t 1 with h | h
    · rw [dev_mid ht h]; simp
    · rw [dev_right X.D.re0 h]; exact X.D.pos _ (by linarith [X.D.s0])
  have posK : ∀ t, 0 ≤ t → 0 ≤ (dev g s₀' H t).re := fun t ht => by
    rcases le_total t 1 with h | h
    · rw [dev_mid ht h]; simp
    · rw [dev_right X.D'.re0 h]; exact X.D'.pos _ (by linarith [X.D'.s0])
  obtain ⟨J, hJ, hin, hgap, hJsub, ⟨x, hxJ, hxF, hxK, hxM⟩, m, hmJ, hmM⟩ :=
    last_disk (side_dev X.D X.wide X.s1 X.re X.right) (side_dev X.D' X.wide X.s1' X.re' X.right') X.new X.ends posF posK
      (show dev f s₀ H 0 = dev g s₀' H 0 by rw [dev_left le_rfl, dev_left le_rfl])
  have hroom : jordanIn J ⊆ Duo.room f g s₀ s₀' H I.modulus := by
    intro z hz
    refine ⟨hin hz, ?_, ?_⟩
    · rintro ⟨t, ht⟩; exact (range_notMem_sides X.D.dev_proper t).1 (ht ▸ (hgap hz).1)
    · rintro ⟨t, ht⟩; exact (range_notMem_sides X.D'.dev_proper t).2 (ht ▸ (hgap hz).2)
  obtain ⟨z₀, hz₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hcc := InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hJ hz₀
  have hbd := InteractingSLE.WangWu.isBounded_jordanIn hJ
  have hxm : x ≠ m := fun h => by rw [h, hmM] at hxM; exact lt_irrefl _ hxM
  obtain ⟨F, hF, -⟩ := N4_5.exists_stripChart hJ hz₀.1 (hcc ▸ hbd) hxJ hmJ hxm
  rw [hcc] at hF
  have hx0 : 0 ≤ x.re := by
    have h1 : x ∈ closure (jordanIn J) := InteractingSLE.WangWu.mem_closure_jordanIn hJ hxJ
    have h2 : closure (jordanIn J) ⊆ {z | 0 ≤ z.re} :=
      closure_minimal (fun z hz => (hin hz).1.le) (isClosed_le continuous_const Complex.continuous_re)
    exact h2 h1
  have hxI : x.re ∈ Icc 0 I.modulus := ⟨hx0, hxM.le⟩
  refine ⟨⟨pt '' jordanIn J, pt x, pt m⟩, ⟨?_, ⟨F, hF⟩, image_mono (hgap.trans X.out),
    ⟨(P.B.mem x).2 ⟨hxF, hxI⟩, (P.C.mem x).2 ⟨hxK, hxI⟩⟩, Or.inl ⟨m, hmM, rfl⟩⟩, ⟨m, hmM, rfl⟩, ?_, ?_⟩
  · rw [P.strip_eq]
    refine ⟨pt z₀, ⟨z₀, hroom hz₀, rfl⟩, ?_⟩
    refine Subset.antisymm ((preconn_pt.2 (InteractingSLE.WangWu.isPreconnected_jordanIn hJ)).subset_connectedComponentIn
      ⟨z₀, hz₀, rfl⟩ (image_mono hroom)) ?_
    have h1 : connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z₀) =
        pt '' (pt ⁻¹' connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z₀)) :=
      (image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))).symm
    show connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z₀) ⊆ pt '' jordanIn J
    rw [h1]
    refine image_mono (InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ ?_ (Set.disjoint_left.2 ?_)
      ⟨z₀, mem_connectedComponentIn ⟨z₀, hroom hz₀, rfl⟩, hz₀⟩)
    · rw [← preconn_pt, ← h1]; exact isPreconnected_connectedComponentIn
    · intro w hw hwJ
      obtain ⟨w', hw', he⟩ := connectedComponentIn_subset _ _ hw
      rw [pt_emb.injective he] at hw'
      rcases hJsub hwJ with (h | h) | h
      · exact hw'.2.1 h
      · exact hw'.2.2 h
      · exact hw'.1.2.ne h
  · have h1 : IsClosed (pt '' closure (jordanIn J)) := (hbd.isCompact_closure.image OnePoint.continuous_coe).isClosed
    intro h
    obtain ⟨w, -, hw⟩ := closure_minimal (image_mono subset_closure) h1 h
    exact OnePoint.coe_ne_infty w hw
  · rintro ⟨w, hw, he⟩
    rw [pt_emb.injective he] at hw
    exact hxM.ne hw

end Frame

end IGBlueprint.Lib.N79_1RulHld
