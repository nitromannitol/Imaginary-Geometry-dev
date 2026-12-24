import IGBlueprint.Lib.N11_4TrimLanding
import IGBlueprint.Lib.N11_4TrimTails

/-!
# Node 11.4: beyond the gates the side of the alternative chord meets a flank only between its cuts

A flank is its trimmed part and the two parts cut off.  The part cut off at the first end is in the hull of that end, which is off the closure
of the first part (the clause `behind` of the gates); the part cut off at the far end is in the hull of that end, inside the closed cap.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap}

/-- A connected part of a simple curve contains the arc between any two of its points. -/
theorem arc_subset_of_preconnected {c : Curve} (hc : c.Simple) {S : Set Sph} (hS : IsPreconnected S) (hSc : S ⊆ c.trace)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hSa : c.run a ∈ S) (hSb : c.run b ∈ S) :
    c.run '' uIcc a b ⊆ S := by
  set f : unitInterval → Sph := fun u => c.run u.1 with hf
  have finj : Function.Injective f := fun u v e => Subtype.ext (hc u.2 v.2 e)
  have fcont : Continuous f := (N11_3Fin.run_cont c).comp_continuous continuous_subtype_val fun u => u.2
  have femb := (fcont.isClosedEmbedding finj).isEmbedding.isInducing
  have im : f '' (f ⁻¹' S) = S := by
    refine image_preimage_eq_of_subset fun p hp => ?_
    obtain ⟨u, hu, rfl⟩ := hSc hp
    exact ⟨⟨u, hu⟩, rfl⟩
  have pre : IsPreconnected (Subtype.val '' (f ⁻¹' S)) :=
    (femb.isPreconnected_image.1 (im.symm ▸ hS)).image _ continuous_subtype_val.continuousOn
  have ma : a ∈ Subtype.val '' (f ⁻¹' S) := ⟨⟨a, ha⟩, hSa, rfl⟩
  have mb : b ∈ Subtype.val '' (f ⁻¹' S) := ⟨⟨b, hb⟩, hSb, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, rfl⟩ := pre.ordConnected.uIcc_subset ma mb hu
  exact hv

/-- A simple curve is its part between two cuts and the two parts cut off. -/
theorem trace_subset_cuts {c : Curve} (hc : c.Simple) (g : PairOfCuts)
    (h0 : (c.cutTo .bottom (g .bottom)).finish ∈ c.trace) (h1 : (c.cutTo .top (g .top)).finish ∈ c.trace) :
    c.trace ⊆ (c.betweenCuts g).trace ∪ (c.cutTo .bottom (g .bottom)).trace ∪ (c.cutTo .top (g .top)).trace := by
  have out : ∀ e : End, (e.outward c).rev.trace = c.trace := fun e => by
    unfold End.outward
    split_ifs
    · exact N14_1.trace_rev_eq c
    · rw [N14_1.trace_rev_eq, N14_1.trace_rev_eq]
  have part : ∀ (e : End) (Z : Region), IsPreconnected (c.cutTo e Z).trace ∧ (c.cutTo e Z).trace ⊆ c.trace := by
    intro e Z
    rw [trace_cutTo_simple hc e Z]
    have τI := N15_3G1Cut.firstTime_mem (e.outward c).rev Z
    refine ⟨isPreconnected_Icc.image _ ((N11_3Fin.run_cont _).mono (Icc_subset_Icc τI.1 le_rfl)), ?_⟩
    rw [← out e]
    exact image_mono (Icc_subset_Icc τI.1 le_rfl)
  have ends : ∀ (e : End) (Z : Region), (e.outward c).start ∈ (c.cutTo e Z).trace ∧ (c.cutTo e Z).finish ∈ (c.cutTo e Z).trace := by
    intro e Z
    refine ⟨?_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
    rw [← start_cutTo c e Z]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have at_time : ∀ x ∈ c.trace, c.run (c.firstTime {x}) = x := fun x hx =>
    run_firstTime_closed isClosed_singleton ⟨x, hx, rfl⟩
  set α := c.firstTime {(c.cutTo .bottom (g .bottom)).finish} with hα
  set β := c.firstTime {(c.cutTo .top (g .top)).finish} with hβ
  have αI : α ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem _ _
  have βI : β ∈ Icc (0 : ℝ) 1 := N4_1.firstTime_mem _ _
  have low : c.run '' uIcc 0 α ⊆ (c.cutTo .bottom (g .bottom)).trace := by
    refine arc_subset_of_preconnected hc (part _ _).1 (part _ _).2 ⟨le_rfl, zero_le_one⟩ αI ?_ ?_
    · exact (ends .bottom (g .bottom)).1
    · rw [at_time _ h0]
      exact (ends _ _).2
  have high : c.run '' uIcc β 1 ⊆ (c.cutTo .top (g .top)).trace := by
    refine arc_subset_of_preconnected hc (part _ _).1 (part _ _).2 βI ⟨zero_le_one, le_rfl⟩ ?_ ?_
    · rw [at_time _ h1]
      exact (ends _ _).2
    · have e : (End.top.outward c).start = c.run 1 := Lib.N1_1J.part_start c 1 0
      exact e ▸ (ends .top (g .top)).1
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := hp
  rw [betweenCuts_trace, ← hα, ← hβ]
  by_cases k0 : σ ≤ α
  · exact Or.inl (Or.inr (low ⟨σ, mem_uIcc.2 (Or.inl ⟨hσ.1, k0⟩), rfl⟩))
  by_cases k1 : β ≤ σ
  · exact Or.inr (high ⟨σ, mem_uIcc.2 (Or.inl ⟨k1, hσ.2⟩), rfl⟩)
  exact Or.inl (Or.inl ⟨σ, mem_uIcc.2 (Or.inl ⟨(not_le.1 k0).le, (not_le.1 k1).le⟩), rfl⟩)

/-- A point of a flank in the closure of the capped part and off the closed cap is on the trimmed flank. -/
theorem flank_trimmed_of_closure (E : MidChord.Ends J₀ J₁) (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) {p : Sph}
    (cl : p ∈ closure (capPart J₀ J₁ κ phys x)) (far : p ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)))
    (t : Side) (hp : p ∈ (x.c t).trace) : p ∈ ((trim J₀ J₁ κ x).2.1 t).trace := by
  have meet : ∀ (J : Junction), J.OK → ∀ (D H : ℝ), J.flankOK (J.flank κ t) t D H (x.c t) →
      ((x.c t).cutTo J.e (cutOf J κ t D)).finish ∈ (x.c t).trace := fun J hJ D H f =>
    (finish_cutTo J.e (isClosed_cutOf (flankBoxes hJ κ) t D) (meets_cutOf (hs t).1 f)).2
  have half_off : ∀ (J : Junction), J.OK → ∀ (D H : ℝ), H ≤ J.deep D → J.flankOK (J.flank κ t) t D H (x.c t) →
      ((x.c t).cutTo J.e (cutOf J κ t D)).trace ⊆ hull J κ D :=
    fun J hJ D H hh f => tail_hull hJ (flankBoxes hJ κ) hh (hs t).1 (hs t).2 f
  have off : ∀ (J : Junction), J.OK → (J.box κ).off ≤ ((max J.a J.b : ℕ) : ℝ) * J.L := by
    intro J hJ
    have ham : (J.a : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    cases κ with
    | walk s => exact le_rfl
    | redraw => exact mul_le_mul_of_nonneg_right ham hJ.pos.le
    | free => exact mul_le_mul_of_nonneg_right ham hJ.pos.le
  set g : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hg
  have g0 : g J₀.e = cutOf J₀ κ t x.D₀ := if_pos rfl
  have g1 : g J₁.e = cutOf J₁ κ t x.D₁ := if_neg (by first | exact E.other | exact E.other.symm)
  have first : p ∉ ((x.c t).cutTo J₀.e (g J₀.e)).trace := by
    intro k
    rw [g0] at k
    have inh : p ∈ hull J₀ κ x.D₀ :=
      half_off J₀ E.ok₀ x.D₀ (x.height₀ J₀ κ) (add_le_add_right (off J₀ E.ok₀) _) (ok.flanks₀ t) k
    have sub : capPart J₀ J₁ κ phys x ⊆ firstPart J₀ J₁ κ phys x :=
      connectedComponentIn_mono _ (sdiff_subset_sdiff_right
        (union_subset_union_right _ (hull_subset_closure_near E.ok₁ κ x.D₁)))
    exact disjoint_left.1 (h.gates x ok hs).behind (closure_mono sub cl) (Or.inl inh)
  have last : p ∉ ((x.c t).cutTo J₁.e (g J₁.e)).trace := by
    intro k
    rw [g1] at k
    exact far (hull_subset_closure_near E.ok₁ κ x.D₁
      (half_off J₁ E.ok₁ x.D₁ (x.height₁ J₁ κ) (add_le_add_right (off J₁ E.ok₁) _) (ok.flanks₁ t) k))
  have two : ∀ e : End, p ∉ ((x.c t).cutTo e (g e)).trace := by
    have k : ∀ e : End, e = J₀.e ∨ e = J₁.e := by
      intro e
      have ne := E.other
      revert ne
      cases e <;> cases J₀.e <;> cases J₁.e <;> simp
    intro e
    rcases k e with rfl | rfl
    · exact first
    · exact last
  have fin : ∀ e : End, ((x.c t).cutTo e (g e)).finish ∈ (x.c t).trace := by
    have k : ∀ e : End, e = J₀.e ∨ e = J₁.e := by
      intro e
      have ne := E.other
      revert ne
      cases e <;> cases J₀.e <;> cases J₁.e <;> simp
    intro e
    rcases k e with rfl | rfl
    · rw [g0]
      exact meet J₀ E.ok₀ _ _ (ok.flanks₀ t)
    · rw [g1]
      exact meet J₁ E.ok₁ _ _ (ok.flanks₁ t)
  have := trace_subset_cuts (hs t).2 g (fin _) (fin _) hp
  rcases this with (k | k) | k
  · exact k
  · exact absurd k (two .bottom)
  · exact absurd k (two .top)

/-- The flank clause of the far side, for any end `re` of a stretch which is on the closure of the capped part and off the closed cap. -/
theorem far_flank_of_stretch (E : MidChord.Ends J₀ J₁) (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) (rg re : ℝ)
    (stretch : ∀ r, rg < r → r < re →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x)) :
    ∃ F' : Finset ℝ, ∀ r, rg < r → r < re → r ∉ F' →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, (x.c t).trace →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farWin J₁ (trim J₀ J₁ κ x) ∨
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace := by
  refine ⟨∅, fun r a b _ hp => Or.inr ?_⟩
  obtain ⟨t, ht⟩ := mem_iUnion.1 hp
  obtain ⟨far, cl⟩ := stretch r a b
  exact mem_iUnion.2 ⟨t, flank_trimmed_of_closure E h ok hs cl far t ht⟩

end IGBlueprint.Lib.N11_4
