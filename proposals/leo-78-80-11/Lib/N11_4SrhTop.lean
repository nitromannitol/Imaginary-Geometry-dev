import IGBlueprint.Lib.N11_4SqfReg
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.S2_N11_4Access

/-! # Node 11.4, the middle of a walk, `OnceStep`: the launch point of a state is one access

What is left out of the domain of a state is the lower side, the two flanks and the path so far. The launch point `p` is the end of the path, which is simple.
Off `p` each part stays joined to the first end of the walk: the path starts there, and a point of a flank can be joined along the flank to one of the two ends without
`p`. So the complement of the domain stays connected without `p` (`joined`), and `N11_4.preimage_unique` applies. It does not matter whether `p` is on a flank, on the
line or in the half plane. `onceAt`: the statement for every strand; `onceStep`: **`OnceStep`**, for every condition on the labels. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Srh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqf IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda

local notation "I" => unitInterval

theorem run_on (z : Curve) : ContinuousOn z.run I := N1_2.continuousOn_run z

theorem trace_cl (z : Curve) : IsClosed z.trace := (N4_1.isCompact_trace z).isClosed

theorem compl_cl : IsClosed halfᶜ := (OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl

/-- The lower side is connected, also without a point of the closed half plane. -/
theorem line_conn {p : Sph} (hp : p ∈ closure half) : IsPreconnected (halfᶜ \ {p}) :=
  IGBlueprint.R11w.Rrd.below_conn.subset_closure
    (fun _ hq => ⟨fun h1 => disjoint_left.1 IGBlueprint.R11w.Rrd.below_half hq (subset_closure h1),
      fun h1 => disjoint_left.1 IGBlueprint.R11w.Rrd.below_half hq (h1 ▸ hp)⟩)
    (sdiff_subset.trans IGBlueprint.R11w.Rrd.compl_below)

/-- A simple flank stays joined to the lower side when a point is taken out. -/
theorem flank_join {z : Curve} (h0 : z.start ∉ half) (h1 : z.finish ∉ half) (hs : z.Simple) {p o y : Sph} (hp : p ∈ closure half) (ho : o ∈ halfᶜ \ {p})
    (hy : y ∈ z.trace) (hne : y ≠ p) : ∃ T ⊆ (halfᶜ ∪ z.trace) \ {p}, o ∈ T ∧ y ∈ T ∧ IsPreconnected T := by
  obtain ⟨r, hr, rfl⟩ := hy
  have arc : ∀ a ∈ I, z.run a ∉ half → (∀ v ∈ uIcc a r, z.run v ≠ p) → ∃ T ⊆ (halfᶜ ∪ z.trace) \ {p}, o ∈ T ∧ z.run r ∈ T ∧ IsPreconnected T := fun a ha hl hn => by
    have hI : uIcc a r ⊆ I := (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset ha hr
    refine ⟨(halfᶜ \ {p}) ∪ z.run '' uIcc a r, ?_, Or.inl ho, Or.inr ⟨r, right_mem_uIcc, rfl⟩,
      (line_conn hp).union (z.run a) ⟨hl, hn a left_mem_uIcc⟩ ⟨a, left_mem_uIcc, rfl⟩ (isPreconnected_uIcc.image _ ((run_on z).mono hI))⟩
    rintro _ (hq | ⟨x, hx, rfl⟩)
    · exact ⟨Or.inl hq.1, hq.2⟩
    · exact ⟨Or.inr ⟨x, hI hx, rfl⟩, hn x hx⟩
  by_cases h : ∃ v ∈ Icc 0 r, z.run v = p
  · obtain ⟨v, hv, e⟩ := h
    have hvr : v < r := hv.2.lt_of_ne fun k => hne (k ▸ e)
    refine arc 1 ⟨zero_le_one, le_rfl⟩ h1 fun x hx k => ?_
    rw [uIcc_of_ge hr.2] at hx
    have := hs ⟨hr.1.trans hx.1, hx.2⟩ ⟨hv.1, hv.2.trans hr.2⟩ (k.trans e.symm)
    linarith [hx.1]
  · refine arc 0 ⟨le_rfl, zero_le_one⟩ h0 fun x hx k => h ⟨x, ?_, k⟩
    rwa [uIcc_of_le hr.1] at hx

/-- **What is off the domain stays connected without the end of the path.** -/
theorem joined {c : Side → Curve} {P : Curve} (hc : ∀ t, (c t).start ∉ half ∧ (c t).finish ∉ half ∧ (c t).Simple) (hP : P.Simple) (h0 : P.start ∉ half)
    (hp : P.finish ∈ closure half) : IsPreconnected ((halfᶜ ∪ ((⋃ t, (c t).trace) ∪ P.trace)) \ {P.finish}) := by
  have one : ∀ r ∈ I, P.run r = P.finish → r = 1 := fun r hr h => hP hr ⟨zero_le_one, le_rfl⟩ h
  have hs : P.start ≠ P.finish := fun h => zero_ne_one (one 0 ⟨le_rfl, zero_le_one⟩ h)
  have m0 : P.start ∈ halfᶜ \ {P.finish} := ⟨h0, hs⟩
  refine isPreconnected_of_forall P.start fun y hy => ?_
  rcases hy.1 with h1 | h1 | ⟨r, hr, rfl⟩
  · exact ⟨_, sdiff_subset_sdiff_left subset_union_left, m0, ⟨h1, hy.2⟩, line_conn hp⟩
  · obtain ⟨t, h1⟩ := mem_iUnion.1 h1
    obtain ⟨T, h2, h3⟩ := flank_join (hc t).1 (hc t).2.1 (hc t).2.2 hp m0 h1 hy.2
    exact ⟨T, h2.trans (sdiff_subset_sdiff_left (union_subset_union_right _ (subset_union_of_subset_left (subset_iUnion (fun t => (c t).trace) t) _))), h3⟩
  · have hr1 : r < 1 := hr.2.lt_of_ne fun h => hy.2 (by rw [h]; rfl)
    refine ⟨P.run '' Ico 0 1, ?_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩, ⟨r, ⟨hr.1, hr1⟩, rfl⟩, isPreconnected_Ico.image _ ((run_on P).mono Ico_subset_Icc_self)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Or.inr (Or.inr ⟨x, Ico_subset_Icc_self hx, rfl⟩), fun h => hx.2.ne (one x (Ico_subset_Icc_self hx) h)⟩

theorem ends_off {z : Curve} (h : halfChord z) : z.start ∉ half ∧ z.finish ∉ half := by
  rw [h.1, h.2.1]
  exact ⟨N7_3Fin.realPt_zero ▸ Stp.real_not 0, N17_2Comp.pole_not_mem_half⟩

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

/-- The flanks of a state are simple and run from end to end. -/
theorem flanks (h : Ready Φ N₀ B₀ z) (t : Side) : (flk Φ z.x z.y t).start ∉ half ∧ (flk Φ z.x z.y t).finish ∉ half ∧ (flk Φ z.x z.y t).Simple := by
  obtain ⟨φ, V, l, -⟩ := h.lane
  by_cases e : t = Φ.s
  · rw [e]
    exact ⟨(ends_off l.chord).1, (ends_off l.chord).2, l.simple⟩
  · rw [show flk Φ z.x z.y t = z.x from ite_eq_right e]
    exact ⟨(ends_off l.mid.1).1, (ends_off l.mid.1).2, l.mid.2.1⟩

/-- **The launch point of a state is one access of its domain.** -/
theorem launch_once (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {q : Sph} (hq : q ∈ closure half) (e : z.d.f q = z.d.launch) : q = pt 0 := by
  obtain ⟨h1, h2⟩ := P_eq h hi
  have c0 : pt 0 ∈ closure half := N7_3Fin.realPt_zero ▸ Stp.real_cl 0
  have hf : z.P.finish = z.d.launch := by
    rw [h1, ← h2]
    exact N1_1.join_finish _ _ ((N1_1.join_finish _ _ (linked_u h)).trans h.link.symm)
  have hs : z.P.start ∉ half := by
    rw [h1, h.way.start]
    exact fun k => (N7_3Fin.realPt_zero ▸ Stp.real_not 0 : pt 0 ∉ half) ((N11_4F.turn_mem_half _ _).1 k)
  have hp : z.P.finish ∈ closure half := by
    rw [hf]
    have k := ((h.good.2.1.2 _ c0).mono subset_closure).mem_closure_image c0
    have e1 : z.d.f '' half ⊆ z.d.region := by rintro _ ⟨x, hx, rfl⟩; exact h.good.2.1.1.2.2.1.mapsTo hx
    exact closure_mono (e1.trans h.good.2.2) k
  have hK : (halfᶜ ∪ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace))ᶜ = half \ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace) := by
    rw [compl_union, compl_compl]; rfl
  exact N11_4.preimage_unique (compl_cl.union ((isClosed_iUnion_of_finite fun _ => trace_cl _).union (trace_cl _))) (hK ▸ h.region) h.good.2.1
    (Or.inr (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)) (joined (flanks h) (h1 ▸ h.way.simple) hs hp) hq c0 (e.trans hf.symm) hf.symm

theorem onceAt (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ) : OnceAt Φ N₀ B₀ N B δ H := fun z hz hi v e => by
  have h : (v : ℂ) = 0 := OnePoint.coe_injective (launch_once hz.1 hi (Stp.real_cl v) e)
  exact_mod_cast h

/-- **`OnceStep`**, for every condition on the labels. -/
theorem onceStep (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : OnceStep Adm i k p :=
  Eventually.of_forall fun _ _ _ _ _ _ _ _ N₀ B₀ N B δ H _ _ => ⟨0, fun _ _ _ _ _ => onceAt _ N₀ B₀ N B δ H⟩

end IGBlueprint.Lib.N11_4Srh
