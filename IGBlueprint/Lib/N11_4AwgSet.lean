import IGBlueprint.Lib.N11_4AwgTri
import IGBlueprint.Lib.N11_4AwgSca

/-!
# Node 11.4, the arrival gates: the two sets of a chart

`Tn`: the component of `∞` over the hull `S`; it holds `0` (`DomB.join`). `Wn s`: the component of the mark on the side `s` over `offB J Z`; it
holds the line between `ℓ s` and `m s` and is more than a point (`exists_other`). `over_slits`, `over_P`: what lies on the line on its two sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Awg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4Avg (Once lift mk mk_cl)
open IGBlueprint.Lib.N11_4Rga (comp_closed)

variable {J : Junction} {P Z S : Set Sph} {r : Side → ℝ} {k : Key} {U : Set Sph} {a : ChordData} {b ℓ m : Side → ℝ}

def Tn (S : Set Sph) (a : ChordData) : Set Sph := connectedComponentIn (closure half ∩ a.f ⁻¹' S) pole
def Wn (J : Junction) (Z : Set Sph) (a : ChordData) (b : Side → ℝ) (s : Side) : Set Sph :=
  connectedComponentIn (closure half ∩ a.f ⁻¹' offB J Z) (mk b s)

theorem offB_closed (hP : SeatA J P Z) : IsClosed (offB J Z) := hP.central.union (isOpen_near J.e _).isClosed_compl

theorem offB_S (hS : HullS J Z S) : Disjoint (offB J Z) S :=
  disjoint_left.2 fun _ h1 h2 => h1.elim (fun h => disjoint_left.1 hS.off h2 h) fun h => h (hS.near h2)

theorem T_sub : Tn S a ⊆ closure half ∩ a.f ⁻¹' S := connectedComponentIn_subset _ _
theorem W_sub (s : Side) : Wn J Z a b s ⊆ closure half ∩ a.f ⁻¹' offB J Z := connectedComponentIn_subset _ _

theorem T_W (hS : HullS J Z S) (s : Side) : Disjoint (Tn S a) (Wn J Z a b s) :=
  disjoint_left.2 fun _ h1 h2 => disjoint_left.1 (offB_S hS) (W_sub s h2).2 (T_sub h1).2

/-- The line on the side `s` from `x` to `y`. -/
theorem seg_conn (s : Side) (x y : ℝ) : IsPreconnected ((fun v => realPt (s.sign * v)) '' Icc x y) :=
  isPreconnected_Icc.image _ (side_line s).continuousOn

section
variable (hJ : Fit J) (hA : Arcs J) (hP : SeatA J P Z) (hS : HullS J Z S) (hk : SlitA J k) (hap : ApartA J k) (hkP : KeyP J P k)
  (D : DomB J S k U) (C : ChartB J Z r k U a b ℓ m)
include C

theorem f_cont : ContinuousOn a.f (closure half) := C.good.2.1.2

theorem f_cl {u : Sph} (hu : u ∈ closure half) : a.f u ∈ closure half :=
  closure_mono (show a.f '' half ⊆ half from C.good.2.2) (C.good.2.1.2.image_closure (mem_image_of_mem _ hu))

omit C in
include D in
theorem dom_sub : U ⊆ (gcut J k)ᶜ := by
  obtain ⟨z, -, e⟩ := D.comp
  rw [e]
  exact connectedComponentIn_subset _ _

include D in
theorem f_win {u : Sph} (hu : u ∈ half) : a.f u ∈ U ∧ a.f u ∈ Win J := by
  have h : a.f u ∈ U := (show a.f '' half = U from C.region) ▸ mem_image_of_mem _ hu
  exact ⟨h, by_contra fun h' => dom_sub D h (Or.inl (Or.inl (Or.inr h')))⟩

theorem f_zero : a.f (pt 0) = k.2.start := C.launch
theorem f_pole : a.f pole = J.e.turn (pt 0) := C.goal

include D in
theorem once_dom {p : Sph} (hp : p ∈ U) : Once a p := by
  obtain ⟨u, hu, e⟩ := (show a.f '' half = U from C.region).symm ▸ hp
  have h1 := dom_sub D hp
  refine ⟨u, subset_closure hu, e, fun v hv h => C.inj u (subset_closure hu) v hv ?_ ?_ (h.trans e.symm)⟩ <;> rw [e]
  · exact by_contra fun h' => h1 (Or.inl (Or.inl (Or.inr h')))
  · exact fun h' => h1 (Or.inl (Or.inr h'))

include hk in
theorem once_end : Once a (J.e.turn (pt 0)) := by
  refine ⟨pole, N17_2Chart.pole_mem, f_pole C, fun v hv h => ?_⟩
  refine C.inj pole N17_2Chart.pole_mem v hv ?_ ?_ (h.trans (f_pole C).symm) <;> rw [f_pole C]
  · exact point_near J _
  · exact fun h => disjoint_left.1 hk.low h (subset_closure (point_near J _))

include D in
theorem pole_T : pole ∈ closure half ∩ a.f ⁻¹' S := by
  obtain ⟨E, hE, -, -, he, -⟩ := D.join
  exact ⟨N17_2Chart.pole_mem, by rw [mem_preimage, f_pole C]; exact hE he⟩

include hk D in
/-- **The tip belongs to the component of the end.** -/
theorem zero_T : pt 0 ∈ Tn S a := by
  obtain ⟨E, hE, hEc, hs, he, hoff⟩ := D.join
  have h1 : IsPreconnected (closure half ∩ a.f ⁻¹' E) := lift (f_cont C) hEc.isPreconnected fun p hp => by
    by_cases e1 : p = k.2.start
    · rw [e1]
      exact ⟨pt 0, zero_mem_closure_half, f_zero C, fun v hv h => C.tip v hv h⟩
    · by_cases e2 : p = J.e.turn (pt 0)
      · rw [e2]; exact once_end hk C
      · exact once_dom D C (hoff ⟨hp, fun h => h.elim e1 e2⟩)
  have h2 : pole ∈ closure half ∩ a.f ⁻¹' E := ⟨N17_2Chart.pole_mem, by rw [mem_preimage, f_pole C]; exact he⟩
  exact h1.subset_connectedComponentIn (F := closure half ∩ a.f ⁻¹' S) h2 (fun p hp => ⟨hp.1, hE hp.2⟩)
    ⟨zero_mem_closure_half, by rw [mem_preimage, f_zero C]; exact hs⟩

include hS D in
theorem T_closed : IsClosed (Tn S a) :=
  comp_closed ((f_cont C).preimage_isClosed_of_isClosed isClosed_closure hS.closed) (pole_T D C)

theorem line_W (s : Side) {y : ℝ} (hy : y ∈ Icc (ℓ s) (m s)) : realPt (s.sign * y) ∈ closure half ∩ a.f ⁻¹' offB J Z :=
  ⟨N2_9.realPt_mem_closure_half _, C.middle s y hy⟩

theorem mk_W (s : Side) : mk b s ∈ closure half ∩ a.f ⁻¹' offB J Z := line_W C s ⟨(C.order s).2.1, (C.order s).2.2⟩

include hP in
theorem W_closed (s : Side) : IsClosed (Wn J Z a b s) :=
  comp_closed ((f_cont C).preimage_isClosed_of_isClosed isClosed_closure (offB_closed hP)) (mk_W C s)

theorem middle_W (s : Side) : (fun v => realPt (s.sign * v)) '' Icc (ℓ s) (m s) ⊆ Wn J Z a b s := by
  refine (seg_conn s _ _).subset_connectedComponentIn (F := closure half ∩ a.f ⁻¹' offB J Z)
    ⟨b s, ⟨(C.order s).2.1, (C.order s).2.2⟩, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact line_W C s hv

/-- A connected set over `offB J Z` with a point of the line between `ℓ s` and `m s` belongs to the mark. -/
theorem far_mark {W : Set Sph} (hW : IsPreconnected W) (hWc : W ⊆ closure half) (hWf : a.f '' W ⊆ offB J Z) {s : Side} {y : ℝ}
    (hy : y ∈ Icc (ℓ s) (m s)) (hu : realPt (s.sign * y) ∈ W) : W ⊆ Wn J Z a b s := by
  have h1 : IsPreconnected ((fun v => realPt (s.sign * v)) '' Icc (ℓ s) (m s) ∪ W) :=
    IsPreconnected.union (realPt (s.sign * y)) ⟨y, hy, rfl⟩ hu (seg_conn s _ _) hW
  refine subset_union_right.trans (h1.subset_connectedComponentIn (F := closure half ∩ a.f ⁻¹' offB J Z)
    (Or.inl ⟨b s, ⟨(C.order s).2.1, (C.order s).2.2⟩, rfl⟩) (union_subset ?_ fun p hp => ⟨hWc hp, hWf ⟨p, hp, rfl⟩⟩))
  rintro _ ⟨v, hv, rfl⟩
  exact line_W C s hv

include hJ hP hk hap in
/-- Near the mark, all of the closed half plane lies over `offB J Z`. -/
theorem mark_nhds (s : Side) : ∃ N ∈ 𝓝 (a.f (mk b s)), N ∩ closure half ⊆ offB J Z := by
  have hL := hJ.pos
  set p := a.f (mk b s) with hp
  by_cases h1 : p ∈ Win J
  · have h2 : p ∈ k.2.trace := (C.mark s).resolve_right fun h => h h1
    have h3 : p ∈ shoreOf J k (arriveSide J.e s) := by
      have hc : IsClosed (shoreOf J k (arriveSide J.e s)) := by
        unfold shoreOf
        split_ifs
        · exact isClosed_closure
        · exact (N11_4Rdg.shiftH J).isClosedMap _ (isClosed_trace _)
      have h4 : Tendsto (fun y : ℝ => a.f (realPt (s.sign * y))) (𝓝[>] (b s)) (𝓝 p) := by
        refine ((f_cont C) _ (mk_cl s)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y => N2_9.realPt_mem_closure_half _⟩)
        exact ((side_line s).tendsto (b s)).mono_left nhdsWithin_le_nhds
      exact hc.mem_of_tendsto h4 (by filter_upwards [self_mem_nhdsWithin] with y hy using (C.outer s y hy).1)
    unfold shoreOf at h3
    split_ifs at h3 with h5
    · obtain ⟨c, hc, hcv, -, hsub⟩ := hk.fam
      obtain ⟨ρ, hρ, h⟩ := hP.touch
      exact ⟨sBall p ρ, N60_1Fin.sBall_nhds hρ, fun q hq => Or.inl
        (h c hc hcv p (hsub h2) (f_cl C (mk_cl s)) (physicalRay_compl_half _ h3) hq)⟩
    · exact absurd h2 (disjoint_left.1 (hap _ h5) ⟨h3, h1⟩)
  · refine ⟨(closure (J.e.near (-(6 * J.L))))ᶜ, isClosed_closure.isOpen_compl.mem_nhds fun h => h1 ?_,
      fun q hq => Or.inr fun h => hq.1 (subset_closure h)⟩
    exact N11_4Fre.closure_near J.e (show 6 * J.L < 12 * J.L by linarith) h

include hJ hP hk hap in
/-- **The component of a mark is more than a point.** -/
theorem exists_other (s : Side) : ∃ v : ℂ, pt v ∈ Wn J Z a b s ∧ v ≠ ((s.sign * b s : ℝ) : ℂ) := by
  obtain ⟨N, hN, hNo⟩ := mark_nhds hJ hP hk hap C s
  have h1 : Tendsto (fun y : ℝ => a.f (realPt (s.sign * y))) (𝓝 (b s)) (𝓝 (a.f (mk b s))) :=
    ((f_cont C) _ (mk_cl s)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(side_line s).tendsto (b s),
      Eventually.of_forall fun y => N2_9.realPt_mem_closure_half _⟩)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually hN)
  have h3 : (fun v => realPt (s.sign * v)) '' Icc (b s) (b s + ε / 2) ⊆ Wn J Z a b s := by
    refine far_mark C (seg_conn s _ _) ?_ ?_ (y := b s) ⟨(C.order s).2.1, (C.order s).2.2⟩ ⟨b s, ⟨le_rfl, by linarith⟩, rfl⟩
    · rintro _ ⟨v, -, rfl⟩; exact N2_9.realPt_mem_closure_half _
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine hNo ⟨h2 v ?_, f_cl C (N2_9.realPt_mem_closure_half _)⟩
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]
  refine ⟨((s.sign * (b s + ε / 2) : ℝ) : ℂ), h3 ⟨b s + ε / 2, ⟨by linarith, le_rfl⟩, rfl⟩, fun e => ?_⟩
  have h4 := mul_left_cancel₀ (by cases s <;> simp [Side.sign] : s.sign ≠ 0) (ofReal_injective e)
  linarith

include hk in
/-- Before `ℓ s` the line lies over the slits. -/
theorem bank_slits (s : Side) {y : ℝ} (hy : y ∈ Ico 0 (ℓ s)) : a.f (realPt (s.sign * y)) ∈ slits J := by
  obtain ⟨t, ht, e, -, -⟩ := C.bank s y hy
  obtain ⟨c, hc, hcv, -, hsub⟩ := hk.fam
  exact ⟨c, ⟨hc, hcv⟩, hsub (e ▸ mem_image_of_mem _ (Ico_subset_Icc_self ht))⟩

include hJ hP hkP in
/-- Beyond `m s` the line lies over `P`. -/
theorem shore_P (s : Side) {y : ℝ} (hy : m s < y) : a.f (realPt (s.sign * y)) ∈ P := by
  have h1 := (C.outer s y ((C.order s).2.2.trans_lt hy)).1
  unfold shoreOf at h1
  split_ifs at h1 with h2
  · exact hP.low (physicalRay_compl_half _ h1)
  · exact hkP _ h2 ⟨h1, N11_4Fre.near_sub J.e (by linarith [hJ.pos]) (C.low s y hy)⟩

end

end IGBlueprint.Lib.N11_4Awg
