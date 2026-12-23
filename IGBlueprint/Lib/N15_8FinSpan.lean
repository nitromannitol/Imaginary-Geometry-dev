import IGBlueprint.Lib.N15_7FinChamber
import IGBlueprint.Lib.N7_3FinPiece

/-!
# Node 15.8: gaps along the positive ray and their images

`Span U a b L R`: the topological part of a gap. `gap_iff`: against the positive ray, the side conditions
of a gap follow from its frontier. `arc_move`, `span_move`: the image of a gap under an injective
continuous map which reverses both paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_7Fin (arc_between component_of)

local notation "I" => unitInterval

/-- The topological part of a gap. -/
structure Span (U : Region) (a b : Sph) (L R : Curve) : Prop where
  region : IsRegion U
  off : U ⊆ half \ (L.trace ∪ R.trace)
  left : L.precedes a b
  right : R.precedes a b
  rim : frontier U = (L.between a b).trace ∪ (R.between a b).trace
  apart : Disjoint (L.between a b).openTrace (R.between a b).openTrace

/-- Two different points in the order of a simple curve. -/
theorem order_times {c : Curve} (hc : c.Simple) {a b : Sph} (h : c.precedes a b) (hab : a ≠ b) :
    ∃ s ∈ I, ∃ t ∈ I, s < t ∧ c.run s = a ∧ c.run t = b := by
  obtain ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩, h⟩ := h
  rw [N15_1.firstTime_run hc hs, N15_1.firstTime_run hc ht] at h
  exact ⟨s, hs, t, ht, h.lt_of_ne fun e => hab (by rw [e]), rfl, rfl⟩

theorem run_arc {c : Curve} (hc : c.Simple) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) :
    (c.between (c.run s) (c.run t)).trace = c.run '' Icc s t ∧
      (c.between (c.run s) (c.run t)).openTrace = c.run '' Ioo s t :=
  (arc_between hc (N5_2Fin.continuousOn_run c) hc rfl rfl hs ht hst).2

theorem between_sub {c : Curve} {a b : Sph} (h : c.precedes a b) : (c.between a b).trace ⊆ c.trace := by
  have h0 := (N4_1.firstTime_mem c {a}).1
  have h1 := (N4_1.firstTime_mem c {b}).2
  rw [Curve.between, N15_1.trace_part c h0 h.2.2 h1]
  exact image_mono (Icc_subset_Icc h0 h1)

theorem self_mem (c : Curve) {a : Sph} (hc : c.Simple) (h : a ∈ c.trace) :
    a ∈ (c.between a a).openTrace := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Curve.between, N15_1.firstTime_run hc hs]
  have h1 := N15_1.trace_part c hs.1 le_rfl hs.2
  rw [Icc_self, image_singleton] at h1
  have h2 : (c.part s s).run (1/2) ∈ (c.part s s).trace := N9_8.run_mem_trace _ _
  rw [h1] at h2
  exact h2

theorem Span.ne {U : Region} {a b : Sph} {L R : Curve} (h : Span U a b L R) (hL : L.Simple)
    (hR : R.Simple) : a ≠ b := by
  rintro rfl
  exact disjoint_left.1 h.apart (self_mem L hL h.left.1) (self_mem R hR h.right.1)

/-- **An arc under a map which reverses the path.** -/
theorem arc_move {Φ : SphereMap} {K : Set Sph} (hc : ContinuousOn Φ K) (hi : InjOn Φ K)
    {c d : Curve} (h1 : c.Simple) (h2 : d.Simple) (hK : c.trace ⊆ K) (ht : d.trace = Φ '' c.trace)
    (hs : d.start = Φ c.finish) {a b : Sph} (h : c.precedes a b) (hab : a ≠ b) :
    d.precedes (Φ b) (Φ a) ∧ (d.between (Φ b) (Φ a)).trace = Φ '' (c.between a b).trace ∧
      (d.between (Φ b) (Φ a)).openTrace = Φ '' (c.between a b).openTrace := by
  obtain ⟨s, hs', t, ht', hst, rfl, rfl⟩ := order_times h1 h hab
  have hflip : ∀ x ∈ I, 1 - x ∈ I := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hf : MapsTo (fun x : ℝ => 1 - x) I I := hflip
  have hrK : ∀ x, c.run x ∈ K := fun x => hK (N9_8.run_mem_trace c x)
  have him : (fun x : ℝ => 1 - x) '' I = I := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hflip y hy, fun hx => ⟨1 - x, hflip x hx, by ring⟩⟩
  obtain ⟨e1, e2⟩ := run_arc h1 hs' ht' hst
  obtain ⟨e3, e4, e5⟩ := arc_between h2 (γ := fun x => Φ (c.run (1 - x)))
    (hc.comp ((N5_2Fin.continuousOn_run c).comp (by fun_prop) hf) fun x _ => hrK _)
    (fun x hx y hy e => by
      have := h1 (hflip x hx) (hflip y hy) (hi (hrK _) (hrK _) e)
      linarith)
    (by rw [sub_zero]; exact hs.symm)
    (by
      rw [ht]
      show (fun x => Φ (c.run (1 - x))) '' I = Φ '' (c.run '' I)
      rw [show (fun x : ℝ => Φ (c.run (1 - x))) = Φ ∘ c.run ∘ (fun x : ℝ => 1 - x) from rfl,
        image_comp, image_comp, him])
    (hflip t ht') (hflip s hs') (by linarith)
  simp only [sub_sub_cancel] at e3 e4 e5
  refine ⟨e3, ?_, ?_⟩
  · rw [e4, e1, show (fun x : ℝ => Φ (c.run (1 - x))) = Φ ∘ c.run ∘ (fun x : ℝ => 1 - x) from rfl,
      image_comp, image_comp, image_const_sub_Icc]
    simp
  · rw [e5, e2, show (fun x : ℝ => Φ (c.run (1 - x))) = Φ ∘ c.run ∘ (fun x : ℝ => 1 - x) from rfl,
      image_comp, image_comp, image_const_sub_Ioo]
    simp

/-- **The image of the topological part of a gap.** -/
theorem span_move {Φ : SphereMap} {K : Set Sph} (hKc : IsClosed K) (hc : ContinuousOn Φ K)
    (hi : InjOn Φ K) {L₁ R₁ L₂ R₂ : Curve} (l1 : L₁.Simple) (l2 : L₂.Simple) (r1 : R₁.Simple)
    (r2 : R₂.Simple) (hL : L₁.trace ⊆ K) (hR : R₁.trace ⊆ K) (htL : L₂.trace = Φ '' L₁.trace)
    (htR : R₂.trace = Φ '' R₁.trace) (hsL : L₂.start = Φ L₁.finish) (hsR : R₂.start = Φ R₁.finish)
    {U : Region} {a b : Sph} (h : Span U a b L₁ R₁) (hUK : U ⊆ K) (ho : IsOpen (Φ '' U))
    (hh : Φ '' U ⊆ half) : Span (Φ '' U) (Φ b) (Φ a) L₂ R₂ := by
  have hab := h.ne l1 r1
  obtain ⟨a1, a2, a3⟩ := arc_move hc hi l1 l2 hL htL hsL h.left hab
  obtain ⟨b1, b2, b3⟩ := arc_move hc hi r1 r2 hR htR hsR h.right hab
  have hcl : closure U ⊆ K := closure_minimal hUK hKc
  have hO : ∀ {c : Curve}, c.openTrace ⊆ c.trace := fun {c} => image_mono Ioo_subset_Icc_self
  have himg : closure (Φ '' U) = Φ '' closure U := by
    refine Subset.antisymm ?_ (hc.mono hcl).image_closure
    exact closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn (hc.mono hcl)).isClosed
  refine ⟨⟨ho, h.region.2.image _ (hc.mono hUK)⟩, ?_, a1, b1, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hh ⟨z, hz, rfl⟩, ?_⟩
    rw [htL, htR]
    rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
    · exact (h.off hz).2 (Or.inl (hi (hL hw) (hUK hz) e ▸ hw))
    · exact (h.off hz).2 (Or.inr (hi (hR hw) (hUK hz) e ▸ hw))
  · rw [a2, b2, ← image_union, ← h.rim, ho.frontier_eq, h.region.1.frontier_eq, himg]
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hn⟩
      exact ⟨w, ⟨hw, fun h' => hn ⟨w, h', rfl⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      rintro ⟨w', hw', e⟩
      exact hn (hi (hUK hw') (hcl hw) e ▸ hw')
  · rw [a3, b3, disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    have := hi (hR (between_sub h.right (hO hw'))) (hL (between_sub h.left (hO hw))) e
    exact disjoint_left.1 h.apart hw (this ▸ hw')

/-! ### The gaps along the positive ray -/

theorem ray_mem {x : ℝ} : realPt x ∈ (alongRay .right).trace ↔ 0 ≤ x := by
  rw [N7_3Fin.alongRay_trace]
  constructor
  · rintro (h | ⟨y, hy, h⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have hy' : 0 ≤ (1 : ℝ) * y := hy
      rw [← N9_8.realPt_injective h]
      linarith
  · exact fun h => Or.inr ⟨x, show 0 ≤ (1 : ℝ) * x by linarith, rfl⟩

theorem ray_sub {w : ℂ} (h : pt w ∈ (alongRay .right).trace) : ∃ y : ℝ, realPt y = pt w := by
  rw [N7_3Fin.alongRay_trace] at h
  rcases h with h | ⟨y, -, h⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact ⟨y, h⟩

/-- **The gaps of a path along the positive ray.** -/
theorem gap_iff {C : Chamber} {L : Curve} : C.gap L (alongRay .right) ↔
    C.marked ∧ Span C.U C.leave C.enter L (alongRay .right) := by
  set A := alongRay .right
  have hcomp := N15_7Fin.finite_compl A L
  have hopen : IsOpen (QuantumZipper.H \ (A.finiteTrace ∪ L.finiteTrace)) :=
    N4_5.isOpen_QH.sdiff ((N9_8.isClosed_finiteTrace _).union (N9_8.isClosed_finiteTrace _))
  constructor
  · rintro ⟨h1, ⟨V, ⟨z, hz, -, -, rfl⟩, hV⟩, h3, h4, h5, h6⟩
    refine ⟨h1, ?_, ?_, h3, h4, h5, h6⟩
    · rw [hV]
      exact ⟨OnePoint.isOpenMap_coe _ hopen.connectedComponentIn,
        (isConnected_connectedComponentIn_iff.2 hz).image _ OnePoint.continuous_coe.continuousOn⟩
    · rw [hV, union_comm L.trace]
      rintro _ ⟨w, hw, rfl⟩
      have := connectedComponentIn_subset _ _ hw
      rw [← hcomp] at this
      exact this
  · rintro ⟨h1, h⟩
    refine ⟨h1, ?_, h.left, h.right, h.rim, h.apart⟩
    have hfr : ∀ {w}, w ∈ closure C.U → w ∉ C.U → w ∈ L.trace ∪ A.trace := fun {w} hw hn => by
      have : w ∈ frontier C.U := by rw [h.region.1.frontier_eq]; exact ⟨hw, hn⟩
      rw [h.rim] at this
      exact union_subset_union (between_sub h.left) (between_sub h.right) this
    obtain ⟨p, hp⟩ := h.region.2.nonempty
    obtain ⟨z, hz, rfl⟩ := (h.off hp).1
    have hoff : C.U ⊆ half \ (A.trace ∪ L.trace) := by rw [union_comm]; exact h.off
    have e := component_of h.region hoff (fun w hw => by
      by_contra hn
      exact hw.2.2 (union_comm _ _ ▸ hfr hw.1 hn)) sdiff_subset hp
    rw [hcomp] at e
    have hzA : z ∈ QuantumZipper.H \ (A.finiteTrace ∪ L.finiteTrace) := by
      rw [← hcomp]; exact hoff hp
    refine ⟨_, ⟨z, hzA, ?_, ?_, rfl⟩, e⟩
    · rintro ⟨-, x, hx, hxA, -⟩
      exact hxA (ray_mem.2 hx.le)
    · rintro ⟨-, x, hx, hxL, hxc⟩
      have h0 : QuantumZipper.H \ (A.finiteTrace ∪ L.finiteTrace) = QuantumZipper.H \ L.finiteTrace := by
        ext w
        refine ⟨fun h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩, fun h => ⟨h.1, ?_⟩⟩
        rintro (h' | h')
        · obtain ⟨y, hy⟩ := ray_sub h'
          exact N15_6P.realPt_not_half y (hy ▸ N17_2Chart.mem_half.2 h.1)
        · exact h.2 h'
      rw [← h0] at hxc
      have h2 : realPt x ∈ closure C.U := by rw [e]; exact N15_7Fin.closure_pt hxc
      rcases hfr h2 fun h3 => N15_6P.realPt_not_half x (h.off h3).1 with h4 | h4
      · exact hxL h4
      · exact absurd (ray_mem.1 h4) (not_le.2 hx)

end IGBlueprint.Lib.N15_8Fin
