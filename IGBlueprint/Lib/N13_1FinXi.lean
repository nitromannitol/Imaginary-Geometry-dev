import IGBlueprint.Lib.N13_1FinRev

/-!
# Node 13.1: the path read off the middle piece

For two cut charts of `e` and a middle curve `C`: `yy b h₂ C` is the path after the first end segment in the first
chart. `Two.xi_eq`: the attachment of the image of `C` is the first end segment followed by the image of `yy`.
`Two.xi_adm`: it is an admitted path. `Two.weight_xi`: the weight and the density of the attachment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N9_3Fin (openTrace_simple trace_split)
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)
open IGBlueprint.Lib.N31_6 (start_part finish_part start_rev finish_rev start_join finish_join)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The reversal of a simple join. -/
theorem rev_join {a b : Curve} (h : a.finish = b.start) (ha : a.Simple) (hb : b.Simple)
    (hd : ∀ p ∈ a.trace, p ∈ b.trace → p = b.start) : (a.join b).rev = b.rev.join a.rev := by
  have h' : b.rev.finish = a.rev.start := by rw [finish_rev, start_rev, h]
  refine N15_8Fin.ext_trace (N14_1.simple_rev (simple_join h ha hb hd))
    (simple_join h' (N14_1.simple_rev hb) (N14_1.simple_rev ha) fun p hp hp' => ?_) ?_ ?_
  · rw [N10_7Fin.rev_trace] at hp hp'
    rw [start_rev, h]; exact hd p hp' hp
  · rw [start_rev, finish_join h, start_join h', start_rev]
  · rw [N10_7Fin.rev_trace, trace_join h, trace_join h', N10_7Fin.rev_trace, N10_7Fin.rev_trace, union_comm]

/-- The image of a middle curve. -/
theorem Fine.path {f : SphereMap} (hf : Fine f) {c : Curve} (hc : Middle c) :
    (c.map f).Simple ∧ (c.map f).start = f (pt 0) ∧ (c.map f).finish = f pole ∧ (c.map f).trace = f '' c.trace ∧
      (c.map f).openTrace ⊆ f '' half := by
  obtain ⟨m1, m2, m3⟩ := map_facts hc.1.2.2 hf.cont
  rw [hc.1.1] at m1
  rw [hc.1.2.1] at m2
  have hck := middle_kor hc
  have ys : (c.map f).Simple := by
    rw [N17_2Chart.map_eq isClosed_closure.isCompact hc.1.2.2 hf.cont]
    refine N4_5B.simple_ofRaw fun u v huv => ?_
    rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply] at huv
    have h := hf.sg _ (kor_shut (hck (N17_2Chart.rep_mem_trace c u))) _ (hck (N17_2Chart.rep_mem_trace c v)) huv
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
    exact Subtype.ext (hc.2.1 u.2 v.2 h)
  refine ⟨ys, m1, m2, m3, ?_⟩
  rw [openTrace_simple ys, m1, m2, m3]
  rintro _ ⟨⟨p, hp, rfl⟩, hn⟩
  rcases hck hp with rfl | rfl | h
  · exact absurd (.inl rfl) hn
  · exact absurd (.inr rfl) hn
  · exact ⟨p, h, rfl⟩

/-- The path after a stub, joined to the stub. -/
def zz (b : Curve) (h : SphereMap) (C : Curve) : Curve := b.join (C.map h)

/-- The path after the first end segment, in the first chart. -/
def yy (b : Curve) (h : SphereMap) (C : Curve) : Curve := changeEnds (zz b h C)

theorem zz_facts {b : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (sb : Stub b) (hs : Slit b h r) {C : Curve}
    (hC : Middle C) : b.finish = (C.map h).start ∧ (C.map h).Simple ∧
      (∀ p ∈ b.trace, p ∈ (C.map h).trace → p = (C.map h).start) ∧ Middle (zz b h C) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := (hs.fine sb).path hC
  rw [hs.chart.2.1] at p2
  rw [hs.chart.2.2] at p3
  rw [hs.chart.1.1.2.2.1.image_eq] at p5
  have hd : ∀ p ∈ b.trace, p ∈ (C.map h).trace → p = (C.map h).start := fun p hp hp' => by
    rcases trace_split _ hp' with h1 | h1 | h1
    · exact absurd hp (p5 h1).2
    · exact h1
    · rw [h1, p3] at hp
      rcases hp with ⟨u, hu, e⟩
      rcases hu.1.eq_or_lt with h2 | h2
      · rw [← h2] at e
        have : b.start = pole := e
        rw [sb.start] at this
        exact absurd this (OnePoint.coe_ne_infty _)
      · exact absurd (sb.sub ⟨u, ⟨h2, hu.2⟩, e⟩) pole_half
  have hz : (zz b h C).Simple := simple_join p2.symm sb.simple p1 hd
  have z0 : (zz b h C).start = pt 0 := (start_join p2.symm).trans sb.start
  have z1 : (zz b h C).finish = pole := (finish_join p2.symm).trans p3
  have zt : (zz b h C).trace = b.trace ∪ (C.map h).trace := trace_join p2.symm
  have key : (zz b h C).trace ⊆ kor := by
    rw [zt]
    refine union_subset sb.kor fun p hp => ?_
    rcases trace_split _ hp with h1 | h1 | h1
    · exact kor_half (p5 h1).1
    · rw [h1, p2]; exact kor_half sb.finish_mem
    · rw [h1, p3]; exact kor_pole
  refine ⟨p2.symm, p1, hd, ⟨z0, z1, key.trans kor_shut⟩, hz, ?_⟩
  rw [openTrace_simple hz, z0, z1]
  rintro p ⟨hp, hn⟩
  rcases key hp with h1 | h1 | h1
  · exact absurd (.inl h1) hn
  · exact absurd (.inr h1) hn
  · exact h1

theorem yy_mid {b : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (sb : Stub b) (hs : Slit b h r) {C : Curve}
    (hC : Middle C) : Middle (yy b h C) := N9_4Fin.middle_ends (zz_facts sb hs hC).2.2.2

namespace Two

variable {F A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}

/-- The image of the path after the first end segment. -/
theorem yy_map (T : Two F e A B a b h₁ h₂ r₁ r₂) {C : Curve} (hC : Middle C) :
    (yy b h₂ C).map A = (C.map B).rev.join e.2.rev := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  obtain ⟨z1, z2, z3, z4⟩ := zz_facts T.sb T.s₂ hC
  have w1 : (C.map h₂).trace ⊆ closure half := by
    rw [(map_facts hC.1.2.2 (T.s₂.fine T.sb).cont).2.2]
    exact image_subset_iff.2 fun p hp => (T.s₂.fine T.sb).maps (hC.1.2.2 hp)
  have w2 : (zz b h₂ C).rev.trace ⊆ closure half := by rw [N10_7Fin.rev_trace]; exact z4.1.2.2
  have fF1 : Fine (F ∘ h₁) := T.fF.comp (T.s₁.fine T.sa)
  have y1 : (yy b h₂ C).trace ⊆ closure half := (yy_mid T.sb T.s₂ hC).1.2.2
  rw [N17_2Chart.map_congr y1 T.hA]
  show ((zz b h₂ C).rev.map exchange).map (F ∘ h₁) = _
  rw [N17_2Chart.map_map hK hK w2 Fine.exch.cont Fine.exch.maps fF1.cont]
  show ((b.join (C.map h₂)).rev).map (F ∘ h₁ ∘ exchange) = _
  rw [rev_join z1 T.sb.simple z2 z3, N8_2Fin.map_join' (by rw [finish_rev, start_rev, z1])
    (by rw [N10_7Fin.rev_trace]; exact w1) (by rw [N10_7Fin.rev_trace]; exact T.sb.trace_shut) T.fM.cont,
    ← N3_2.rev_map hK w1 T.fM.cont, ← N3_2.rev_map hK T.sb.trace_shut T.fM.cont, T.eb,
    N17_2Chart.map_map hK hK hC.1.2.2 (T.s₂.fine T.sb).cont (T.s₂.fine T.sb).maps T.fM.cont,
    N17_2Chart.map_congr hC.1.2.2 (f := (F ∘ h₁ ∘ exchange) ∘ h₂) (g := B) fun p hp => (T.hB hp).symm]

theorem finB (T : Two F e A B a b h₁ h₂ r₁ r₂) {C : Curve} (hC : Middle C) :
    e.1.finish = (C.map B).rev.start ∧ (C.map B).rev.finish = e.2.rev.start := by
  obtain ⟨-, q2, q3, -, -⟩ := T.fB.path hC
  rw [start_rev, finish_rev, start_rev, q2, q3, T.B0, T.B1]
  exact ⟨rfl, rfl⟩

/-- **The attachment is the first end segment followed by the path after it.** -/
theorem xi_eq (T : Two F e A B a b h₁ h₂ r₁ r₂) {C : Curve} (hC : Middle C) :
    e.attach (C.map B) = e.1.join ((yy b h₂ C).map A) := by
  obtain ⟨f1, f2⟩ := T.finB hC
  rw [T.yy_map hC]
  exact N8_2Fin.join_assoc' f1 f2

/-- The attachment as a path in the frame. -/
theorem xi_frame (T : Two F e A B a b h₁ h₂ r₁ r₂) {C : Curve} (hC : Middle C) :
    e.attach (C.map B) = (a.join ((yy b h₂ C).map h₁)).map F := by
  have hy := yy_mid T.sb T.s₂ hC
  have f1 := T.s₁.fine T.sa
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  rw [T.xi_eq hC, ← T.ea, N17_2Chart.map_congr hy.1.2.2 T.hA, ← N17_2Chart.map_map hK hK hy.1.2.2 f1.cont f1.maps
    T.fF.cont, N8_2Fin.map_join' ?_ T.sa.trace_shut ?_ T.fF.cont]
  · rw [(f1.path hy).2.1, T.s₁.chart.2.1]
  · rw [(f1.path hy).2.2.2.1]; exact image_subset_iff.2 fun p hp => f1.maps (hy.1.2.2 hp)

/-- **The attachment is admitted, and its two pieces.** -/
theorem xi_adm {G : Channel} (hG : G.good) {n : ℝ} (he : e.inside G.region n) (hF : F '' half = G.region)
    (T : Two F e A B a b h₁ h₂ r₁ r₂) {C : Curve} (hC : Middle C) : G.admitted e n (e.attach (C.map B)) ∧
      (∃ α : ℝ, 0 < α ∧ EqOn (G.chartA e) (A ∘ aff α 0) (closure half) ∧
        G.fromA e (e.attach (C.map B)) = (yy b h₂ C).map (aff α⁻¹ 0)) ∧
      ∃ β : ℝ, 0 < β ∧ EqOn (G.chartB e) (B ∘ aff β 0) (closure half) ∧
        G.betweenStubs e (e.attach (C.map B)) = C.map (aff β⁻¹ 0) := by
  obtain ⟨⟨α, hα, eA⟩, β, hβ, eB⟩ := charts_rel hG he T hF
  have hβi := inv_pos.2 hβ
  have hC' := middle_aff hβi hC
  have hBc : ContinuousOn (G.chartB e) (closure half) :=
    (T.fB.cont.comp (Emb.aff hβ 0).cont (Emb.aff hβ 0).maps).congr eB
  have h1 : (C.map (aff β⁻¹ 0)).map (G.chartB e) = C.map B := by
    rw [map_aff_map hC.1.2.2 hβi hBc]
    refine N17_2Chart.map_congr hC.1.2.2 fun p hp => ?_
    rw [Function.comp_apply, eB ((Emb.aff hβi 0).maps hp), Function.comp_apply]
    exact congrArg B (congrFun (aff_inv' hβ.ne') p)
  obtain ⟨h2, h3⟩ := adm_of hG he hC'
  rw [h1] at h2 h3
  refine ⟨h2, ⟨α, hα, eA, ?_⟩, β, hβ, eB, h3⟩
  -- the part after the first end segment
  have hy := yy_mid T.sb T.s₂ hC
  obtain ⟨p1, p2, -, -, -⟩ := T.fA.path hy
  have h4 : (e.attach (C.map B)).after e.1 = (yy b h₂ C).map A := by
    have hx := T.xi_eq hC
    have hab : e.1.finish = ((yy b h₂ C).map A).start := by rw [p2, T.A0]
    have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    obtain ⟨θ, a0, a1, a2, a3⟩ := N1_1J.join_parts hab
      ⟨1, i1, fun h => one_ne_zero (he.2.1 i1 i0 h)⟩ (fun h => zero_ne_one (p1 i0 i1 h))
    rw [← hx] at a2 a3
    conv_lhs => rw [← a2]
    rw [N10_7Fin.after_part h2.2.2.1.2.1 ⟨a0.le, a1.le⟩, a3]
  have hαi := inv_pos.2 hα
  have hAc : ContinuousOn (G.chartA e) (closure half) :=
    (T.fA.cont.comp (Emb.aff hα 0).cont (Emb.aff hα 0).maps).congr eA
  have h5 : ((yy b h₂ C).map (aff α⁻¹ 0)).map (G.chartA e) = (yy b h₂ C).map A := by
    rw [map_aff_map hy.1.2.2 hαi hAc]
    refine N17_2Chart.map_congr hy.1.2.2 fun p hp => ?_
    rw [Function.comp_apply, eA ((Emb.aff hαi 0).maps hp), Function.comp_apply]
    exact congrArg A (congrFun (aff_inv' hα.ne') p)
  unfold Channel.fromA
  rw [h4, ← h5]
  exact ((T.fA.comp (Fine.of_aff hα)).congr eA).lift_map (middle_kor (middle_aff hαi hy))

/-- **The weights of the attachment.** -/
theorem weight_xi {G : Channel} (hG : G.good) {n : ℝ} (he : e.inside G.region n) (hF : F '' half = G.region)
    (T : Two F e A B a b h₁ h₂ r₁ r₂) {p : Profile} {k : ℝ} {S : N7_2Fin.Shp} {σ : N7_2Fin.Vals S}
    (hD : Dat F k (G.data p k) S σ) {C : Curve} (hC : Middle C) :
    G.W p k e (e.attach (C.map B)) = G.tilt p k (e.attach (C.map B)) *
        Real.exp (-N7_2Fin.resB k (yy b h₂ C) (T.S₁ S) (T.σ₁ σ)) ∧
      G.density p k e (e.attach (C.map B)) = G.W p k e (e.attach (C.map B)) *
        ∏ s ∈ ({.left, .right} : Finset Side),
          Real.exp (N7_2Fin.lamE k C ((T.S₂ S).x s) (T.σ₂ σ s) + N7_2Fin.upsE k C s ((T.S₂ S).x s) (T.σ₂ σ s)) := by
  obtain ⟨-, ⟨α, hα, eA, e1⟩, β, hβ, eB, e2⟩ := T.xi_adm hG he hF hC
  have hy := yy_mid T.sb T.s₂ hC
  constructor
  · rw [W_eq, e1, slF_scale (T.okA hD) hα eA hy]
    unfold slF
    rw [T.slit hD _ hy, T.slit hD _ hy, ← Real.exp_add]
    congr 2
    unfold N7_2Fin.resB; ring
  · rw [density_eq', e2, flF_scale (T.okB hD) hβ eB hC]
    unfold flF
    rw [T.full hD _ hC, T.full hD _ hC, Finset.prod_pair (by decide)]

end Two

end IGBlueprint.Lib.N13_1Fin
