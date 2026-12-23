import IGBlueprint.Lib.N72_7FinAbkFut
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N15_8FinArc

/-!
# Node 72.7, `AbsBankN`: the left side of a chord behind a small pocket

`Pic P N B`: `P` is the beginning of a chord to `0` in the outward coordinate, `B` a simple arc on its left which `P` runs backwards. The pocket of `0` and the path after
the end of `B` lie in the small set `N`. Then the left side `L` of each chord which begins with `P` starts in `N` and contains `B` as a part (`top`). No probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Sv Past Cell exists_cell isClosed_past)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)

local notation "I" => unitInterval

/-- The point `a` is seen from the negative half-line, off the path and off the pocket. -/
def OnLeft (P : Curve) (a : Sph) : Prop := ∃ U : Set Sph, IsPreconnected U ∧ U ⊆ half \ P.trace ∧ Disjoint U (Sv P.trace (pt 0)) ∧ a ∈ closure U ∧
  ∃ x < (0 : ℝ), realPt x ∈ closure U ∧ realPt x ∉ P.trace ∧ realPt x ∉ closure (Sv P.trace (pt 0))

/-- The beginning `P` of a chord to `0`, an arc `B` on its left, and a small set `N`. -/
structure Pic (P : Curve) (N : Set Sph) (B : Curve) : Prop where
  off : pt 0 ∉ P.trace
  back : BackwardsOn P B
  left : ∀ a ∈ B.trace ∩ half, OnLeft P a
  dense : B.trace ⊆ closure (B.trace ∩ half)
  pocket : closure (Sv P.trace (pt 0)) ⊆ N
  late : P.run '' Icc (P.firstTime {B.finish}) 1 ⊆ N

theorem ft_run {c : Curve} {z : Sph} (hz : z ∈ c.trace) : c.run (c.firstTime {z}) = z := N47_2Fin.first_run hz

theorem ft_part {X : Curve} {ω : ℝ} (h0 : 0 < ω) (h1 : ω ≤ 1) {z : Sph} (hz : z ∈ (X.part 0 ω).trace) :
    X.firstTime {z} = ω * (X.part 0 ω).firstTime {z} := by
  have hω : ω ∈ I := ⟨h0.le, h1⟩
  have h2 := N4_1.firstTime_mem (X.part 0 ω) {z}
  have h3 := ft_run hz
  rw [N17_1Fin.part_run X hω h2] at h3
  have h4 : X.firstTime {z} ≤ ω * (X.part 0 ω).firstTime {z} := N4_1.firstTime_le (unitInterval.mul_mem hω h2) h3
  refine le_antisymm h4 ?_
  have hz' : z ∈ X.trace := ⟨_, unitInterval.mul_mem hω h2, h3⟩
  have h5 := N4_1.firstTime_mem X {z}
  have h6 : X.firstTime {z} / ω ∈ I := ⟨div_nonneg h5.1 h0.le, (div_le_one h0).2 (h4.trans (mul_le_of_le_one_right h0.le h2.2))⟩
  have h7 : (X.part 0 ω).run (X.firstTime {z} / ω) = z := by
    rw [N17_1Fin.part_run X hω h6, mul_div_cancel₀ _ h0.ne', ft_run hz']
  have h8 := N4_1.firstTime_le (A := {z}) h6 h7
  rwa [le_div_iff₀ h0, mul_comm] at h8

theorem cl_trace (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

/-- **The arc is on the left side.** -/
theorem side {X L P : Curve} (hX : X.trace ⊆ P.trace ∪ closure (Sv P.trace (pt 0))) (hL : L.trace ⊆ X.trace)
    (hoff : X.finiteTrace ∩ InteractingSLE.leftSideOf L.finiteTrace = ∅) {a : Sph} (haX : a ∈ X.trace) (ha : a ∈ half) (hl : OnLeft P a) : a ∈ L.trace := by
  by_contra hn
  obtain ⟨U, u1, u2, u3, u4, x, hx, x1, x2, x3⟩ := hl
  have hPc : IsClosed P.trace := cl_trace P
  have hLc : IsClosed L.trace := cl_trace L
  -- the set `U` is off the closed pocket
  have hU : U ⊆ half \ L.trace := fun u hu => ⟨(u2 hu).1, fun h => by
    rcases hX (hL h) with h1 | h1
    · exact (u2 hu).2 h1
    · have hop : IsOpen (half \ P.trace) := N1_1.isOpen_half.sdiff hPc
      have h2 : IsOpen (connectedComponentIn (half \ P.trace) u) := hop.connectedComponentIn
      obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 h1 _ h2 (mem_connectedComponentIn (u2 hu))
      have h0 : pt 0 ∈ closure half := by have := N3_2.mapsTo_exchange N1_1.pole_mem_closure_half; rwa [N7_1C.exchange_pole] at this
      have hoP : pt 0 ∉ P.trace := fun h3 => by rw [N36_2Fin.sv_empty h3] at q2; exact q2
      have hc := exists_cell hPc h0 hoP
      refine disjoint_left.1 u3 hu ?_
      rw [hc.comp_eq q2, ← connectedComponentIn_eq q1]
      exact mem_connectedComponentIn (u2 hu)⟩
  obtain ⟨w, hw, rfl⟩ := ha
  have hxL : realPt x ∉ L.trace := fun h => (hX (hL h)).elim x2 x3
  -- the component of `a`
  set V := connectedComponentIn (half \ L.trace) (pt w) with hV
  have haV : pt w ∈ half \ L.trace := ⟨⟨w, hw, rfl⟩, hn⟩
  have hUV : U ⊆ V := by
    have hop : IsOpen V := (N1_1.isOpen_half.sdiff hLc).connectedComponentIn
    obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 u4 V hop (mem_connectedComponentIn haV)
    rw [hV, connectedComponentIn_eq q1]
    exact u1.subset_connectedComponentIn q2 hU
  have hind : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hVs : V ⊆ half \ L.trace := connectedComponentIn_subset _ _
  have h1 : pt ⁻¹' V ⊆ connectedComponentIn (H \ L.finiteTrace) w := by
    refine IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn haV) fun v hv => ?_
    · exact isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective hind.isOpenMap fun q hq => by
        obtain ⟨v, -, e⟩ := (hVs hq).1; exact ⟨v, e⟩
    · exact ⟨N36_2Fin.half_mem.1 (hVs hv).1, (hVs hv).2⟩
  have h2 : (x : ℂ) ∈ closure (pt ⁻¹' V) := by
    rw [← hind.isOpenMap.preimage_closure_eq_closure_preimage hind.continuous]
    exact closure_mono hUV x1
  have h3 : w ∈ X.finiteTrace ∩ InteractingSLE.leftSideOf L.finiteTrace := ⟨haX, ⟨hw, hn⟩, x, hx, hxL, closure_mono h1 h2⟩
  rw [hoff] at h3
  exact h3

/-- **An arc on the left side with the same order is a part of it.** `X` runs both backwards. -/
theorem sub_arc {X L B : Curve} (hL : L.Simple) (hB : B.Simple) (hLX : BackwardsOn X L) (hBL : B.trace ⊆ L.trace)
    (ho : ∀ x ∈ B.trace, ∀ y ∈ B.trace, B.precedes x y ↔ X.precedes y x) :
    L.firstTime {B.start} < L.firstTime {B.finish} ∧ L.part (L.firstTime {B.start}) (L.firstTime {B.finish}) = B := by
  have hs := N15_8Fin.start_mem B
  have hf := N15_8Fin.finish_mem B
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hord : ∀ x ∈ B.trace, ∀ y ∈ B.trace, B.precedes x y → L.firstTime {x} ≤ L.firstTime {y} := fun x hx y hy h =>
    ((hLX.2 x (hBL hx) y (hBL hy)).2 ((ho x hx y hy).1 h)).2.2
  have hfB : ∀ {t}, t ∈ I → B.firstTime {B.run t} = t := fun ht => N6_5Fin.first_run hB ht
  have hB0 : B.firstTime {B.start} = 0 := hfB h0
  have hB1 : B.firstTime {B.finish} = 1 := hfB h1
  have hin : ∀ x ∈ B.trace, L.firstTime {x} ∈ Icc (L.firstTime {B.start}) (L.firstTime {B.finish}) := fun x hx =>
    ⟨hord _ hs _ hx ⟨hs, hx, by rw [hB0]; exact (N4_1.firstTime_mem B _).1⟩, hord _ hx _ hf ⟨hx, hf, by rw [hB1]; exact (N4_1.firstTime_mem B _).2⟩⟩
  have ha := N4_1.firstTime_mem L {B.start}
  have hb := N4_1.firstTime_mem L {B.finish}
  have hne : L.firstTime {B.start} < L.firstTime {B.finish} := by
    refine lt_of_le_of_ne (hin _ hf).1 fun e => ?_
    have h2 : B.start = B.finish := by rw [← ft_run (hBL hs), e, ft_run (hBL hf)]
    exact zero_ne_one (hB h0 h1 h2)
  refine ⟨hne, N15_8Fin.ext_trace (N4_5B.simple_part hL ha.1 hne hb.2) hB ?_ ?_⟩
  · rw [N31_6.start_part, ft_run (hBL hs)]
  · rw [N15_1.trace_part L ha.1 hne.le hb.2]
    refine Subset.antisymm ?_ fun x hx => ⟨_, hin x hx, ft_run (hBL hx)⟩
    refine N6_4Fin.arc_sub hL ?_ hBL ha hb ?_ ?_
    · exact isPreconnected_Icc.image _ (N15_8Fin.run_cont B)
    · rw [ft_run (hBL hs)]; exact hs
    · rw [ft_run (hBL hf)]; exact hf

/-- **The left side of the chord** starts in the small set and contains the arc. -/
theorem top {L R Y B : Curve} {N : Set Sph} (h : Tri L R Y) (hB : B.Simple) {σ : ℝ} (hσ : σ ∈ I) (hp : Pic ((Y.part 0 σ).map exchange) N B) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∃ c₀ ∈ Ico (0 : ℝ) c, (L.part 0 c).trace ⊆ N ∧ L.part c₀ c = B := by
  have hex : Continuous exchange := N17_2Rev.continuous_exchange
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨θ, hθ⟩ := N47_2Fin.exists_seen (c := Y) hex.continuousOn N7_1C.exchange_injective.injOn
  set X := Y.map exchange with hXd
  have hω : θ σ ∈ I := hθ.mem hσ
  have hP : (Y.part 0 σ).map exchange = X.part 0 (θ σ) := by rw [← hθ.part h0 hσ hσ.1, hθ.zero]
  rw [hP] at hp
  set ω := θ σ with hωd
  set P := X.part 0 ω with hPd
  have hPt : P.trace = X.run '' Icc 0 ω := N15_1.trace_part X le_rfl hω.1 hω.2
  have hPX : P.trace ⊆ X.trace := by rw [hPt]; exact image_mono (Icc_subset_Icc le_rfl hω.2)
  have hPe : P.trace = exchange '' Past Y σ := by
    rw [← hP, (N47_2Fin.exists_seen (c := Y.part 0 σ) hex.continuousOn N7_1C.exchange_injective.injOn).choose_spec.trace, N15_1.trace_part Y le_rfl hσ.1 hσ.2]; rfl
  have hs := N15_8Fin.start_mem B
  have hf := N15_8Fin.finish_mem B
  -- the path is not a point
  have hω0 : 0 < ω := by
    refine lt_of_le_of_ne hω.1 fun e => ?_
    have h2 : ∀ z ∈ B.trace, z = X.run 0 := fun z hz => by
      have h3 := hp.back.1 hz
      rw [hPt, ← e, Icc_self, image_singleton] at h3
      exact h3
    exact zero_ne_one (hB h0 h1 ((h2 _ hs).trans (h2 _ hf).symm))
  -- the future
  have hfu : ∀ r ∈ Icc ω 1, X.run r ∈ closure (Sv P.trace (pt 0)) := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := hθ.surj ⟨hω.1.trans hr.1, hr.2⟩
    rw [hθ.run u hu]
    obtain ⟨a, ha, haY⟩ := h.nice
    have h3 := hp.off
    rw [hPe] at h3 ⊢
    rw [← haY] at h3 ⊢
    exact fut_out ha hσ hu ((hθ.mono.le_iff_le hσ hu).1 hr.1) h3
  have hXs : X.trace ⊆ P.trace ∪ closure (Sv P.trace (pt 0)) := by
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r ω with h2 | h2
    · left; rw [hPt]; exact ⟨r, ⟨hr.1, h2⟩, rfl⟩
    · right; exact hfu r ⟨h2, hr.2⟩
  have hBL : B.trace ⊆ L.trace := by
    refine hp.dense.trans (closure_minimal (fun a ha => ?_) (cl_trace L))
    exact side hXs h.backL.1 h.offL (hPX (hp.back.1 ha.1)) ha.2 (hp.left a ha)
  have hft : ∀ {z}, z ∈ P.trace → X.firstTime {z} = ω * P.firstTime {z} := fun hz => ft_part hω0 hω.2 hz
  have ho : ∀ x ∈ B.trace, ∀ y ∈ B.trace, B.precedes x y ↔ X.precedes y x := fun x hx y hy => by
    have hx' := hp.back.1 hx
    have hy' := hp.back.1 hy
    rw [hp.back.2 x hx y hy]
    unfold Curve.precedes
    rw [hft hx', hft hy', mul_le_mul_iff_right₀ hω0]
    simp only [hx', hy', hPX hx', hPX hy', true_and]
  obtain ⟨k1, k2⟩ := sub_arc h.sL hB h.backL hBL ho
  have ha := N4_1.firstTime_mem L {B.start}
  have hb := N4_1.firstTime_mem L {B.finish}
  refine ⟨_, ⟨ha.1.trans_lt k1, hb.2⟩, _, ⟨ha.1, k1⟩, ?_, k2⟩
  rw [N15_1.trace_part L le_rfl hb.1 hb.2]
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : u ∈ I := ⟨hu.1, hu.2.trans hb.2⟩
  have hz : L.run u ∈ L.trace := ⟨u, hu1, rfl⟩
  have h2 : X.firstTime {B.finish} ≤ X.firstTime {L.run u} :=
    ((h.backL.2 _ hz _ (hBL hf)).1 ⟨hz, hBL hf, by rw [N6_5Fin.first_run h.sL hu1]; exact hu.2⟩).2.2
  have hzX := h.backL.1 hz
  have h3 := N4_1.firstTime_mem X {L.run u}
  rcases le_total (X.firstTime {L.run u}) ω with h4 | h4
  · have h5 : L.run u ∈ P.trace := by rw [hPt]; exact ⟨_, ⟨h3.1, h4⟩, ft_run hzX⟩
    rw [hft (hp.back.1 hf), hft h5, mul_le_mul_iff_right₀ hω0] at h2
    exact hp.late ⟨_, ⟨h2, (N4_1.firstTime_mem P _).2⟩, ft_run h5⟩
  · have h5 := hfu _ ⟨h4, h3.2⟩
    rw [ft_run hzX] at h5
    exact hp.pocket h5

end IGBlueprint.Lib.N72_7Fin.Abk
