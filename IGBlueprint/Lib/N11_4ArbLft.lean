import IGBlueprint.Lib.N11_4ArbBas
import IGBlueprint.Lib.N11_4AwcDefs
import IGBlueprint.Lib.N11_4Aws

/-!
# Node 11.4, the arrival in the new words: `CutStepC` (B8)

As `N11_4ArwLft`: a path which starts on the cut of the key, stays over `offB J Z` and meets the slit only beyond the window is not
seen in the fit domain. A later flank is such a path by `SplitB`, the later path by `RestA.rest`.

TEXT CHANGE. With the level `6L` in `ChartB.low` the text `CutStepB` cannot be used: nothing in it excludes that a later flank meets the
shore of the other side between the levels `5L` and `6L`, and there the core may see it. `SplitB` (`N11_4AwcDefs`) excludes this.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arb

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt
open IGBlueprint.Lib.N11_4Awc (SplitB)
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin)

variable {J : Junction} {Z P S : Set Sph} {r : Side → ℝ} {k : Key} {U : Set Sph} {a : ChordData} {b ℓ m : Side → ℝ}

/-- B8, corrected: `CutStepB` with the hypothesis `SplitB`. The later parts of the path and of the flanks do not reach the core. -/
def CutStepC : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z S : Set Sph, SeatA J P Z → HullS J Z S →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SplitB J Z x → SlitA J (x.key J .redraw) → RestA J x →
  ∀ (U : Set Sph) (Q : Partition 2) (b ℓ m : Side → ℝ), DomB J S (x.key J .redraw) U → ChartB J Z r (x.key J .redraw) U Q.d b ℓ m →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → PlacedB J Z S ℓ m Q →
      ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J .redraw x \ gcut J (x.key J .redraw))

/-- A set on which the fit domain does not lie. -/
def JoinedB (J : Junction) (Z : Set Sph) (a : ChordData) (ℓ m : Side → ℝ) (w : Sph) (W : Set Sph) : Prop :=
  IsPreconnected W ∧ W ⊆ closure half ∧ w ∈ W ∧ (∃ s : Side, ∃ y ∈ Icc (ℓ s) (m s), realPt (s.sign * y) ∈ W) ∧ a.f '' W ⊆ offB J Z

theorem PlacedB.off {Q : Partition 2} (P : PlacedB J Z S ℓ m Q) {w : Sph} (hw : ∃ W, JoinedB J Z Q.d ℓ m w W) : w ∉ fitDom Q := by
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := hw
  exact disjoint_left.1 (P.keeps W w1 w2 w4 w5) w3

/-- Over a point of the cut. -/
theorem joinedB_cut (hJ : Fit J) (hk : SlitA J k) (D : DomB J S k U) (C : ChartB J Z r k U a b ℓ m) {w : Sph} (hw : w ∈ closure half)
    (hp : a.f w ∈ gcut J k) (h5 : a.f w ∈ offB J Z)
    (hs : ∀ t, a.f w ∈ J.e.near (-(6 * J.L)) → a.f w ∉ shoreOf J k t) (h1 : a.f w ∈ k.2.trace → a.f w ∉ Win J) :
    ∃ W, JoinedB J Z a ℓ m w W := by
  have hn : w ∉ half := fun hh => (domB_sub D) (C.maps hh) hp
  rcases boundary_cases hw hn with rfl | rfl | ⟨s, y, hy, rfl⟩
  · have e : a.f (pt 0) = k.2.start := C.launch
    exact absurd (e ▸ near_sub J.e (by linarith [hJ.pos]) (hk.start_win hJ)) (h1 (e ▸ start_mem _))
  · obtain ⟨T, -, h2, h3, -, h4, -⟩ := C.tail hk .left (lt_add_one (m .left))
    have e : a.f pole = J.e.turn (pt 0) := C.goal
    exact absurd (e ▸ h2 h4) (hs _ (e ▸ h3 h4))
  · rw [ray_abs hy] at h1 h5 hs ⊢
    rcases lt_or_ge |y| (ℓ s) with h2 | h2
    · obtain ⟨t, ht, e, h3, -⟩ := C.bank s |y| ⟨abs_nonneg y, h2⟩
      rw [e] at h1
      exact absurd (h3 t ⟨ht.1, le_rfl⟩) (h1 (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
    rcases lt_or_ge (m s) |y| with h3 | h3
    · exact absurd (C.outer s |y| ((C.order s).2.2.trans_lt h3)).1 (hs _ (C.low s |y| h3))
    · refine ⟨{realPt (s.sign * |y|)}, isPreconnected_singleton, singleton_subset_iff.2 (N2_9.realPt_mem_closure_half _), rfl,
        ⟨s, |y|, ⟨h2, h3⟩, rfl⟩, ?_⟩
      rw [image_singleton]
      exact singleton_subset_iff.2 h5

/-- **A path beyond `6L` from the cut is not seen in the fit domain.** -/
theorem joinedB_path (hJ : Fit J) (hk : SlitA J k) (D : DomB J S k U) (C : ChartB J Z r k U a b ℓ m) {h : ℝ → Sph}
    (hc : ContinuousOn h (Icc 0 1)) (h0 : h 0 ∈ gcut J k) (h5 : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ offB J Z)
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, h u ∈ J.e.near (-(6 * J.L)) → h u ∉ shoreOf J k t)
    (h1 : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ k.2.trace → h u ∉ Win J) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q : Sph}
    (hq : q ∈ closure half) (e : a.f q = h u) : ∃ W, JoinedB J Z a ℓ m q W := by
  by_cases hK : h u ∈ gcut J k
  · exact joinedB_cut hJ hk D C hq (e ▸ hK) (e ▸ h5 u hu) (e ▸ hs u hu) (e ▸ h1 u hu)
  have hsub : Icc 0 u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hu.2
  -- the last time on the cut
  have hS : IsCompact {v ∈ Icc 0 u | h v ∈ gcut J k} := by
    have := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_gcut J k)
    exact isCompact_Icc.of_isClosed_subset this fun v hv => hv.1
  obtain ⟨v₀, ⟨hv₀, hv₀K⟩, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, hu.1⟩, h0⟩
  have hlt : v₀ < u := hv₀.2.lt_of_ne fun h' => hK (h' ▸ hv₀K)
  have hIoc : Ioc v₀ u ⊆ Icc 0 1 := fun v hv => hsub ⟨hv₀.1.trans hv.1.le, hv.2⟩
  have hqU : h u ∈ U := by
    have hqh : q ∈ half := by
      by_contra h'
      exact hK (e ▸ C.line_cut D hq h')
    exact e ▸ C.maps hqh
  have himU : h '' Ioc v₀ u ⊆ U := by
    obtain ⟨z, -, ez⟩ := D.comp
    rw [ez] at hqU ⊢
    rw [connectedComponentIn_eq hqU]
    refine (isPreconnected_Ioc.image _ (hc.mono hIoc)).subset_connectedComponentIn (mem_image_of_mem _ ⟨hlt, le_rfl⟩) ?_
    rintro _ ⟨v, hv, rfl⟩ hvK
    exact absurd (hmax ⟨⟨hv₀.1.trans hv.1.le, hv.2⟩, hvK⟩) (not_le.2 hv.1)
  have hfree : ∀ v ∈ Ioc v₀ u, h v ∈ U := fun v hv => himU (mem_image_of_mem _ hv)
  obtain ⟨g, hgc, hg⟩ := C.exists_inv D
  set W₀ := g '' (h '' Ioc v₀ u) with hW₀
  have hpre : IsPreconnected W₀ := (isPreconnected_Ioc.image _ (hc.mono hIoc)).image _ (hgc.mono himU)
  have hW₀h : W₀ ⊆ half := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact (hg _ (hfree v hv)).1
  have hfW : a.f '' W₀ = h '' Ioc v₀ u := by
    rw [hW₀, image_image]
    refine (image_congr fun p hp => ?_).trans (image_id' _)
    obtain ⟨v, hv, rfl⟩ := hp
    exact (hg _ (hfree v hv)).2.1
  have hcl : closure W₀ ⊆ closure half := closure_mono hW₀h
  have himg : a.f '' closure W₀ ⊆ h '' Icc v₀ u := by
    refine (C.cont.mono hcl).image_closure.trans (closure_minimal ?_ ?_)
    · rw [hfW]; exact image_mono Ioc_subset_Icc_self
    · exact (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hv₀.1 hu.2))).isClosed
  obtain ⟨w, hw, hwe⟩ : h v₀ ∈ a.f '' closure W₀ := by
    have h2 : IsClosed (a.f '' closure W₀) := (isClosed_closure.isCompact.image_of_continuousOn (C.cont.mono hcl)).isClosed
    have h3 : h v₀ ∈ closure (h '' Ioc v₀ u) := by
      refine ((hc v₀ (hsub hv₀)).mono hIoc).mem_closure_image ?_
      rw [closure_Ioc hlt.ne]
      exact ⟨le_rfl, hlt.le⟩
    exact closure_minimal (hfW ▸ image_mono subset_closure) h2 h3
  obtain ⟨W, w1, w2, w3, ⟨s, y, hy, w4⟩, w5⟩ := joinedB_cut (Z := Z) hJ hk D C (hcl hw) (hwe ▸ hv₀K) (hwe ▸ h5 v₀ (hsub hv₀))
    (hwe ▸ hs v₀ (hsub hv₀))    (hwe ▸ h1 v₀ (hsub hv₀))
  have hqW : q ∈ W₀ := by
    rw [(hg _ hqU).2.2 q hq e]
    exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hlt, le_rfl⟩)
  refine ⟨closure W₀ ∪ W, hpre.closure.union w hw w3 w1, union_subset hcl w2, Or.inl (subset_closure hqW), ⟨s, y, hy, Or.inr w4⟩, ?_⟩
  rw [image_union]
  refine union_subset (himg.trans ?_) w5
  rintro _ ⟨v, hv, rfl⟩
  exact (h5 v ⟨hv₀.1.trans hv.1, hv.2.trans hu.2⟩)

/-- The later part of one flank. -/
theorem flank_restB (hJ : Fit J) {x : ArrChord} (F : FlanksA J P Z x) (FS : SplitB J Z x) (hk : SlitA J (x.key J .redraw))
    {Q : Partition 2} (D : DomB J S (x.key J .redraw) U) (C : ChartB J Z r (x.key J .redraw) U Q.d b ℓ m)
    (hcl : fitDom Q ⊆ closure half) (hp : PlacedB J Z S ℓ m Q) (t : Side) :
    ∃ R : Set Sph, IsClosed R ∧ flk J (dep x) t \ gcut J (x.key J .redraw) ⊆ R ∧ ∀ q ∈ fitDom Q, Q.d.f q ∉ R := by
  have hL := hJ.pos
  by_cases ht : J.e.wallValue (J.p.wall t) = 0
  · refine ⟨∅, isClosed_empty, ?_, fun _ _ => notMem_empty _⟩
    rintro p ⟨h1, h2⟩
    have hw : p ∈ Win J := by_contra fun h => h2 (far_gcut h)
    have h3 := (F.facts.wall t ht).1 ⟨h1, near_sub J.e (by linarith) hw⟩
    exact absurd (low_gcut (physicalRay_compl_half t h3)) h2
  obtain ⟨g, s, τ, hs, hsτ, hτ, hgc, hgi, hgf, hgb, hg0, -, hgl, hgo⟩ := FS t ht
  have hτ0 : 0 ≤ τ := hs.trans hsτ
  have hbar : ∀ u ∈ Icc 0 τ, g u ∈ gcut J (x.key J .redraw) := fun u hu => by
    refine shore_gcut (t := t) ?_
    unfold shoreOf
    rw [ite_eq_right ht, ← hgb]
    exact mem_image_of_mem _ hu
  rcases hτ.eq_or_lt with h1 | h1
  · refine ⟨∅, isClosed_empty, ?_, fun _ _ => notMem_empty _⟩
    rintro p ⟨h2, h3⟩
    rw [← hgf] at h2
    obtain ⟨u, hu, rfl⟩ := h2
    exact absurd (hbar u (h1 ▸ hu)) h3
  have hsub : Icc τ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hτ0 le_rfl
  -- the later part is over what the gates keep off
  have h5 : ∀ u ∈ Icc τ 1, g u ∈ offB J Z := fun u hu => (hgl u ⟨hsτ.trans hu.1, hu.2⟩).imp id fun h h' =>
    h (near_sub J.e (by linarith) h')
  -- the key ends beyond `19L`
  have hτn : g τ ∉ J.e.near (-(19 * J.L)) := by
    obtain ⟨-, -, g', c1, c2, c3, c4, c5, -⟩ := F.facts.arc t ht
    have h2 : g' '' Icc 0 1 = g '' Icc 0 τ := c3.trans hgb.symm
    obtain ⟨v, hv, e⟩ : g' 1 ∈ g '' Icc 0 τ := h2 ▸ mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
    have h3 := N11_4Aws.arc_fill hv.1 c1 c2 (hgc.mono (Icc_subset_Icc le_rfl (hv.2.trans hτ)))
      (h2 ▸ image_mono (Icc_subset_Icc le_rfl hv.2)) (hg0.trans c4.symm) e
    have h4 : g τ ∈ g '' Icc 0 τ := mem_image_of_mem g ⟨hτ0, le_rfl⟩
    rw [← h2] at h4
    obtain ⟨w, hw, e'⟩ := h3 h4
    have e2 : w = τ := hgi ⟨hw.1, hw.2.trans (hv.2.trans hτ)⟩ ⟨hτ0, hτ⟩ e'
    have e3 : v = τ := le_antisymm hv.2 (e2 ▸ hw.2)
    rw [← e3, e]; exact c5
  -- near the end it is on no shore
  have hs' : ∀ u ∈ Icc τ 1, ∀ t', g u ∈ J.e.near (-(6 * J.L)) → g u ∉ shoreOf J (x.key J .redraw) t' := by
    intro u hu t' hn hsh
    by_cases e : t' = t
    · rw [e] at hsh
      unfold shoreOf at hsh
      rw [ite_eq_right ht, ← hgb] at hsh
      obtain ⟨v, hv, e'⟩ := hsh
      have h2 : v = u := hgi ⟨hv.1, hv.2.trans hτ⟩ (hsub hu) e'
      have h3 : u = τ := le_antisymm (h2 ▸ hv.2) hu.1
      exact hτn (h3 ▸ near_sub J.e (by linarith) hn)
    · have h2 : t' = t.opp := by cases t <;> cases t' <;> first | rfl | exact absurd rfl e
      exact hgo u ⟨hsτ.trans hu.1, hu.2⟩ (near_sub J.e (by linarith) hn) (h2 ▸ hsh)
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, τ + (1 - τ) * u ∈ Icc τ 1 := fun u hu =>
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hτ) hu.1), by nlinarith [mul_le_of_le_one_right (sub_nonneg.2 hτ) hu.2]⟩
  refine ⟨g '' Icc τ 1, (isCompact_Icc.image_of_continuousOn (hgc.mono hsub)).isClosed, ?_, ?_⟩
  · rintro p ⟨h2, h3⟩
    rw [← hgf] at h2
    obtain ⟨u, hu, rfl⟩ := h2
    exact mem_image_of_mem _ ⟨le_of_not_ge fun h => h3 (hbar u ⟨hu.1, h⟩), hu.2⟩
  · rintro q hq ⟨u, hu, e⟩
    have h1' : 0 < 1 - τ := sub_pos.2 h1
    refine hp.off (joinedB_path (h := fun v => g (τ + (1 - τ) * v)) hJ hk D C
      (hgc.comp (by fun_prop) fun v hv => hsub (hm v hv)) ?_ (fun v hv => h5 _ (hm v hv)) (fun v hv => hs' _ (hm v hv)) (fun v hv h2 h3 => ?_)
      (u := (u - τ) / (1 - τ)) ⟨div_nonneg (sub_nonneg.2 hu.1) h1'.le, (div_le_one h1').2 (by linarith [hu.2])⟩ (hcl hq) ?_) hq
    · show g (τ + (1 - τ) * 0) ∈ _
      rw [mul_zero, add_zero]
      exact hbar τ ⟨hτ0, le_rfl⟩
    · exact disjoint_left.1 (F.slit t ht) ⟨hgf ▸ mem_image_of_mem _ (hsub (hm v hv)), h3⟩ h2
    · show Q.d.f q = g (τ + (1 - τ) * ((u - τ) / (1 - τ)))
      rw [mul_div_cancel₀ _ h1'.ne', add_sub_cancel]
      exact e.symm

/-- **B8.** -/
theorem cutStepC : CutStepC := by
  intro J hJ _ P Z S _ _ r N₀ B₀ x _ F FS hk hR U Q b ℓ m D C ⟨N, B, δ, _, hv⟩ hp
  have hL := hJ.pos
  have hcl : fitDom Q ⊆ closure half := fitDom_subset_closure hv
  obtain ⟨h, hc, h0, hU, h6, h1⟩ := hR.rest
  choose R hRc hRf hRq using flank_restB hJ F FS hk D C hcl hp
  have := finite_side
  have hclosed : IsClosed (h '' Icc 0 1 ∪ ⋃ t, R t) :=
    (isCompact_Icc.image_of_continuousOn hc).isClosed.union (isClosed_iUnion_of_finite hRc)
  intro q hq hn
  refine (closure_minimal ?_ hclosed hn).elim ?_ fun h2 => ?_
  · rintro p ⟨⟨w, hw, rfl⟩, hpn⟩
    rcases hw with hw | hw | hw
    · exact absurd (low_gcut fun h' => hw ((dilationHomeo_mem_half (Real.exp_pos _) w).1 h')) hpn
    · obtain ⟨t, ht⟩ := mem_iUnion.1 hw
      exact Or.inr (mem_iUnion.2 ⟨t, hRf t ⟨mem_image_of_mem (arrShift J .redraw x) ht, hpn⟩⟩)
    · have h2 : arrShift J .redraw x w ∈ arrPath J .redraw x := mem_image_of_mem _ hw
      rw [← hU] at h2
      exact Or.inl (h2.resolve_left fun h3 => hpn (slit_gcut h3))
  · rintro ⟨u, hu, e⟩
    refine hp.off (joinedB_path hJ hk D C hc ?_ (fun u hu => Or.inr (h6 u hu)) (fun u hu _ h2 => absurd h2 (h6 u hu)) (fun u hu h2 h3 => ?_) hu (hcl hq)
      e.symm) hq
    · rw [h0]; exact slit_gcut (finish_mem _)
    · rw [h1 u hu h2] at h3
      exact hk.finish (near_sub J.e (by linarith) h3)
  · obtain ⟨t, ht⟩ := mem_iUnion.1 h2
    exact hRq t q hq ht

end Lib.N11_4Arb
end IGBlueprint
