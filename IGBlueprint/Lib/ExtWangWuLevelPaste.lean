import IGBlueprint.Lib.ExtWangWuLevelFollow
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N3_2FreeShore

/-! # The partner curve is pasted along the holder

`Scene` lists the pathwise facts about two ordered curves `A`, `B` read in one chamber chart, and
the charts of the smaller chambers between `A` and the wall on the side `s`. From them the reading
of `B` is pasted along the reading of `A` (`Scene.pasted`), and in each pocket its branch is its
scaled reading in a chart of a smaller chamber (`Scene.branch`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint
open QuantumZipper (H Hbar)
open InteractingSLE
open IGBlueprint.Lib.N15_1 (chordOf)

/-- The pathwise facts. -/
structure Scene (s : Side) {ι : Type} (m : ℂ → ℂ) (C : Set ℂ) (A B A' B' : ℝ≥0 → ℂ)
    (M : ι → ℂ → ℂ) (D : ι → ℝ≥0 → ℂ) : Prop where
  room : Room m C
  rA : Reads m A A'
  rB : Reads m B B'
  injB : Function.Injective B
  goodA : N4_5I.Good (chordOf rA.proper)
  goodB : N4_5I.Good (chordOf rB.proper)
  contact : ∀ x : ℝ, 0 < s.sign * x → m x ∈ range A → m x ∈ range B
  off : ∀ p : Pocket, p.ofChord (chordOf rA.proper) → p.side ≠ s →
    Disjoint (m '' points p.dom) (range B)
  dense : ∀ u, B' u ∈ closure {z | z ∈ range B' ∧ z ∈ H ∧ z ∉ range A'}
  inner : ∀ p : Pocket, p.ofChord (chordOf rA.proper) → p.side = s →
    ∃ i, Room (M i) (m '' points p.dom) ∧ (∀ x : ℝ, 0 < s.sign * x → M i x ∉ range A) ∧
      (∀ x : ℝ, ¬ 0 < s.sign * x → M i x ∈ range A) ∧ Reads (M i) B (D i)

/-- An end of a pocket on the holder, away from the two ends of the holder, is a real point of the
side of the pocket. -/
theorem end_real {X : Curve} (hX : N4_5I.Good X) {p : Pocket} (hp : p.ofChord X) {q : Sph}
    (hq : q ∈ closure p.side.physicalRay) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : p.chart q = X.run t) : X.run t ∈ p.side.physicalRay := by
  have hsub : p.side.physicalRay ⊆ closure half := by
    rintro _ ⟨x, -, rfl⟩
    exact N9_8.realPt_mem_closure_half x
  have h1 : p.chart q ∈ closure p.side.physicalRay := by
    have h2 := (((hp.2.2.2.2.1.1.1.2 q (closure_minimal hsub isClosed_closure hq)).mono hsub)
      |>.mem_closure_image hq)
    exact closure_mono hp.2.2.2.2.2.1 h2
  rw [he] at h1
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  rcases N14_1.closure_physicalRay _ h1 with h | ⟨x, hx, hxt⟩
  · have := hX.1 htI ⟨zero_le_one, le_rfl⟩ (h.trans hX.2.2.1.symm)
    exact absurd this ht.2.ne
  · rcases (show 0 ≤ p.side.sign * x from hx).lt_or_eq with h | h
    · exact ⟨x, h, hxt⟩
    · have hx0 : x = 0 := (mul_eq_zero.1 h.symm).resolve_left (N6_6Pocket.sign_ne_zero _)
      rw [hx0] at hxt
      have := hX.1 htI ⟨le_rfl, zero_le_one⟩ (hxt.symm.trans hX.2.1.symm)
      exact absurd this ht.1.ne'

namespace Scene

variable {s : Side} {ι : Type} {m : ℂ → ℂ} {C : Set ℂ} {A B A' B' : ℝ≥0 → ℂ}
  {M : ι → ℂ → ℂ} {D : ι → ℝ≥0 → ℂ}

/-- The branch in each pocket on the side `s`. -/
theorem branch (S : Scene s m C A B A' B' M D) {p : Pocket}
    (hp : p.ofChord (chordOf S.rA.proper)) (hs : p.side = s) :
    p.follows (chordOf S.rB.proper) ∧
      (∀ z ∈ Hbar, m (localCoord p.chart z) ∈ range B →
        p.chart (pt z) ∈ ((chordOf S.rB.proper).between p.entry p.exit).trace) ∧
      ∃ (i : ι) (a : ℝ), 0 < a ∧ (∀ z ∈ Hbar, m (localCoord p.chart z) = M i (a * z)) ∧
        p.branch (chordOf S.rB.proper) = (completedTrace (D i) ⊤).map (dilation a⁻¹) := by
  obtain ⟨i, hr, h1, h2, h3⟩ := S.inner p hp hs
  obtain ⟨a, ha, hcmp⟩ := chart_compare S.room S.rA rfl hp hr (by rwa [hs]) (by rwa [hs])
  obtain ⟨hf, hb, ht⟩ := follow_pocket S.rA hp S.injB S.rB h3 ha hcmp
  exact ⟨hf, ht, i, a, ha, hcmp, by rw [hb, chordOf_eq]⟩

/-- **The partner is pasted along the holder.** -/
theorem pasted (S : Scene s m C A B A' B' M D) :
    Pasted (chordOf S.rA.proper) (chordOf S.rB.proper) s := by
  set X := chordOf S.rA.proper with hX
  set Y := chordOf S.rB.proper with hY
  have hcon : ∀ x ∈ X.trace ∩ s.physicalRay, x ∈ Y.trace := by
    rintro _ ⟨hx, x, hxs, rfl⟩
    obtain ⟨u, hu⟩ := (mem_trace_chordOf S.rA.proper).1 hx
    obtain ⟨k, -, hk⟩ := S.rA.time
    have h1 : m x ∈ range A := by rw [← hu, hk]; exact mem_range_self _
    exact (mem_trace_chordOf S.rB.proper).2 (S.rB.full _ (real_mem_Hbar x) (S.contact x hxs h1))
  refine ⟨N15_1.chordOf_halfChord _ S.rB.zero, S.goodB.1, hcon,
    fun p hp hs => (S.branch hp hs).1, ?_, ?_⟩
  · -- the order of the pockets
    intro p q hp hps hq hqs hpq
    have hp0 : 0 < p.last := hp.1.trans_lt hp.2.1
    have hq1 : q.first < 1 := hq.2.1.trans_le hq.2.2.1
    have hp1 : p.last < 1 := hpq.trans_lt hq1
    have hq0 : 0 < q.first := hp0.trans_le hpq
    have ep : p.exit = X.run p.last := hp.2.2.2.2.1.1.2.2
    have eq : q.entry = X.run q.first := hq.2.2.2.2.1.1.2.1
    have h1 := end_real S.goodA hp (N14_1.pole_mem_closure_ray _) ⟨hp0, hp1⟩ ep
    have h2 := end_real S.goodA hq (N14_1.zero_mem_closure_ray _) ⟨hq0, hq1⟩ (by
      rw [show realPt 0 = pt 0 by simp [realPt]]; exact eq)
    rw [hps] at h1
    rw [hqs] at h2
    have t1 := hcon _ ⟨N9_8.run_mem_trace X _, h1⟩
    have t2 := hcon _ ⟨N9_8.run_mem_trace X _, h2⟩
    rw [ep, eq]
    refine ⟨t1, t2, ?_⟩
    obtain ⟨u1, r1⟩ := N17_2Step.firstTime_spec t1
    obtain ⟨u2, r2⟩ := N17_2Step.firstTime_spec t2
    obtain ⟨x, hx, hxe⟩ := h1
    obtain ⟨y, hy, hye⟩ := h2
    set τ1 := Y.firstTime {X.run p.last}
    set τ2 := Y.firstTime {X.run q.first}
    by_contra hlt
    push Not at hlt
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
    have h20 : 0 < τ2 := by
      refine lt_of_le_of_ne u2.1 fun h => hy0 ?_
      rw [← h, S.goodB.2.1, ← hye] at r2
      exact_mod_cast (OnePoint.coe_injective r2).symm
    have h11 : τ1 < 1 := by
      refine lt_of_le_of_ne u1.2 fun h => ?_
      rw [h, S.goodB.2.2.1, ← hxe] at r1
      exact OnePoint.coe_ne_infty (x : ℂ) r1.symm
    have hxy : ∀ {x y : ℝ}, 0 < s.sign * x → 0 < s.sign * y → 0 < x * y := by
      intro x y h h'
      have := mul_pos h h'
      have e : s.sign * x * (s.sign * y) = (s.sign * s.sign) * (x * y) := by ring
      rwa [e, N6_6Pocket.sign_mul_self, one_mul] at this
    have a1 := S.goodB.2.2.2.2 τ2 τ1 y x h20 hlt h11 (r2.trans hye.symm) (r1.trans hxe.symm)
      (hxy hy hx)
    rcases hpq.lt_or_eq with h | h
    · have a2 := S.goodA.2.2.2.2 p.last q.first x y hp0 h hq1 hxe.symm hye.symm (hxy hx hy)
      linarith
    · have : x = y := by
        have h' : realPt x = realPt y := by rw [hxe, hye, h]
        exact_mod_cast OnePoint.coe_injective h'
      rw [this] at a1
      exact lt_irrefl _ a1
  · -- density
    set T : Set ℂ := {z | z ∈ range B' ∧ z ∈ H ∧ z ∉ range A'} with hT
    set U := ⋃ p : Pocket, ⋃ (_ : p.ofChord X ∧ p.side = s), (Y.between p.entry p.exit).trace
      with hU
    have hTU : pt '' T ⊆ U := by
      rintro _ ⟨z, ⟨⟨v, hv⟩, hzH, hzA⟩, rfl⟩
      have hz : z ∈ IGBlueprint.H \ X.finiteTrace := by
        rw [hX, N15_1.chordOf_finiteTrace]; exact ⟨hzH, hzA⟩
      obtain ⟨p, hp, hpe⟩ := N4_5H.all_pocket S.goodA.1 S.goodA.2.1 S.goodA.2.2.1 S.goodA.2.2.2.1
        S.goodA.2.2.2.2 ⟨z, hz, rfl⟩
      have hzp : z ∈ points p.dom := hpe ▸ mem_connectedComponentIn hz
      obtain ⟨k, -, hk⟩ := S.rB.time
      have hmz : m z ∈ range B := by rw [← hv, hk]; exact mem_range_self _
      have hs : p.side = s := by
        by_contra hs
        exact disjoint_left.1 (S.off p hp hs) (mem_image_of_mem m hzp) hmz
      obtain ⟨w, hw, hwz⟩ := (coord_conformal hp).2.surjOn hzp
      refine mem_iUnion₂.2 ⟨p, ⟨hp, hs⟩, ?_⟩
      have h1 := (S.branch hp hs).2.1 w (Hbar_sub_H hw) (by rw [hwz]; exact hmz)
      rwa [← chart_pt' hp S.goodA.1 S.goodA.2.2.1 (Hbar_sub_H hw), hwz] at h1
    have hfin : ∀ u, pt (B' u) ∈ closure U := fun u =>
      closure_mono hTU (mem_closure_image OnePoint.continuous_coe.continuousAt (S.dense u))
    show Y.trace ⊆ closure U
    rw [hY, N15_1.chordOf_trace]
    rintro _ ⟨t, rfl⟩
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with h | h
    · have hne : (𝓝[<] (1 : unitInterval)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [closure_Iio' ⟨0, zero_lt_one⟩]
        exact self_mem_Iic
      rw [h]
      exact isClosed_closure.mem_of_tendsto
        ((N15_1.chordRaw S.rB.proper).continuous.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio 1)))
        (eventually_nhdsWithin_of_forall fun t ht => by rw [chordRaw_lt _ ht]; exact hfin _)
    · rw [chordRaw_lt _ h]; exact hfin _

end Scene

end IGBlueprint.Lib.ExtWangWuLevel
