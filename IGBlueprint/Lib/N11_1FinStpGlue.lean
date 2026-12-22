import IGBlueprint.Lib.N11_1FinStpCtx
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6LiftDense

/-! # Node 11.1, `Step`: the restarted curves and the original curves -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7 InteractingSLE.HalfPlaneSep
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd)
open scoped Classical
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpRim IGBlueprint.Lib.N11_1FinStpDefs
open IGBlueprint.Lib.N11_1FinStpHit

variable {k : ℝ} {s : Twin} {A B : Bool → Stage} {Θ : Bool → ℝ≥0} {P : Set ℂ} {l r x : ℝ}

/-- The tip identity at the interior times. -/
theorem tip_int {w : Word} {a b : Stage} {T : ℝ≥0} (ha : Nice k w a) (hT : 0 < T) (hTl : (T : ℝ≥0∞) < a.life)
    (hR : RestartOf a T b) {u : ℝ≥0} (hu : b.η u ∈ H) : a.η (T + u) = a.unzip T (b.η u) := by
  have hb := N4_6Gen.generated_of_mem hR.gen
  have h1 := N4_6PathTip.tip_eq_all ha.generated hb ha.contW hR.gen.1.1.1 ha.gen.1.2.1 hR.gen.1.2.1 hT hTl hR.life
    hR.drv u
  have h2 := (N4_6PostPhys.zipChart_geom ha.generated ha.contW ha.gen.1.2.1 hT hTl).2.2.1 _ hu
  exact OnePoint.coe_injective (h1.symm.trans h2)

/-- Interior times are dense from below. -/
theorem int_below {b : Stage} (hb : b ∈ N4_6Gen.Gen) {v : ℝ≥0} (h0 : 0 < v) (hv : (v : ℝ≥0∞) < b.life) :
    v ∈ closure {u : ℝ≥0 | u < v ∧ b.η u ∈ H} := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨e, he, hN'⟩ := exists_Ioc_subset_of_mem_nhds hN ⟨0, h0⟩
  obtain ⟨u, hu, hu'⟩ := N4_6LiftDense.exists_interior_between (N4_6Gen.generated_of_mem hb) hb.1.1.1 hb.1.2.1 he hv
  exact ⟨u, hN' ⟨hu.1, hu.2.le⟩, hu.2, hu'⟩

/-- The part in the common domain can be prolonged. -/
theorem prolong (h : s.Ok k) {w : Word} {t : Bool} {a : Stage} (ha : Nice k w a) {S : ℝ≥0}
    (hS : (S : ℝ≥0∞) < a.life) (ht : a.track S ⊆ s.E t '' s.dom) :
    ∃ S₁, S < S₁ ∧ (S₁ : ℝ≥0∞) < a.life ∧ a.track S₁ ⊆ s.E t '' s.dom := by
  obtain ⟨O, hO, hO'⟩ := exists_open h t
  have h1 : a.η ⁻¹' O ∈ 𝓝 S := (hO.preimage ha.cont).mem_nhds ((hO' _ (ha.im S)).2 (ht ⟨S, ⟨zero_le, le_rfl⟩, rfl⟩))
  obtain ⟨S₀, hS₀, hS₀'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hS
  have hS₀ : S < S₀ := by exact_mod_cast hS₀
  obtain ⟨e, he, hN⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨S₀, hS₀⟩
  obtain ⟨S₁, h2, h3⟩ := exists_between (lt_min he hS₀)
  refine ⟨S₁, h2, (ENNReal.coe_lt_coe.2 (h3.trans_le (min_le_right _ _))).trans hS₀', ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rcases le_or_gt u S with h4 | h4
  · exact ht ⟨u, ⟨zero_le, h4⟩, rfl⟩
  · exact (hO' _ (ha.im u)).1 (hN ⟨h4.le, hu.2.trans_lt (h3.trans_le (min_le_left _ _))⟩)

/-- The continuous lift of a curve to the common coordinate. -/
theorem exists_path (h : s.Ok k) {w : Word} {t : Bool} {a : Stage} (ha : Nice k w a) {S : ℝ≥0}
    (ht : a.track S ⊆ s.E t '' s.dom) : ∃ z : ℝ≥0 → ℂ, ContinuousOn z (Icc 0 S) ∧
      ∀ u ≤ S, z u ∈ s.dom ∧ s.E t (z u) = a.η u := by
  have h1 : ∀ u ≤ S, ∃ z ∈ s.dom, s.E t z = a.η u := fun u hu => ht ⟨u, ⟨zero_le, hu⟩, rfl⟩
  choose! z hzd hz1 using h1
  obtain ⟨K, hK, hKd, hKt⟩ := exists_compact h (isCompact_Icc.image ha.cont) ht
  have hzK : MapsTo z (Icc 0 S) K := fun u hu => by
    obtain ⟨y, hy, hye⟩ := hKt ⟨u, hu, rfl⟩
    rwa [← injE h (hKd hy) (hzd u hu.2) (hye.trans (hz1 u hu.2).symm)]
  exact ⟨z, cont_lift hK ((contE (t := t) h).mono hKd) ((injE h).mono hKd) hzK
    (ha.cont.continuousOn.congr fun u hu => hz1 u hu.2), fun u hu => ⟨hzd u hu, hz1 u hu⟩⟩

namespace Ctx

variable (h : Ctx k s A Θ P l r x)
include h

omit h in
/-- The new launches at the interior points. -/
theorem twin_E (t : Bool) {w : ℂ} (hw : w ∈ H) : (twin s A Θ P l r x).E t w =
    mapOut (Kt s P t) (s.f t (inv (Kc P) (w + pt0 P l r x))) - (A t).W (Θ t) := E_up (s := twin s A Θ P l r x) hw

theorem inv_mem {w : ℂ} (hw : w ∈ H) : inv (Kc P) (w + pt0 P l r x) ∈ H \ Kc P :=
  (inv_spec h.blob.edge.hull (shift_mem hw)).1

/-- An interior point of the restarted curve in the new common domain. -/
theorem point {t : Bool} (hR : RestartOf (A t) (Θ t) (B t)) {u : ℝ≥0} {w : ℂ} (hw : w ∈ (twin s A Θ P l r x).dom)
    (hu : (B t).η u ∈ H) (e : (twin s A Θ P l r x).E t w = (B t).η u) :
    w ∈ H ∧ (A t).η (Θ t + u) = s.E t (inv (Kc P) (w + pt0 P l r x)) := by
  have hwH : w ∈ H := by
    rcases dom_cases hw with h1 | ⟨y, -, rfl⟩
    · exact h1
    · rw [← e, E_real] at hu
      exact absurd (show 0 < (((twin s A Θ P l r x).b t y : ℝ) : ℂ).im from hu) (by simp)
  have h1 := h.inv_mem hwH
  refine ⟨hwH, ?_⟩
  rw [tip_int (h.nice t) (h.lands t).pos (h.lands t).lt hR hu, ← e, twin_E t hwH,
    h.unzip_mapOut t (maps h.ok h.blob h.sub t h1), E_up (s := s) h1.1]

/-- An interior point of the restarted curve from the original curve. -/
theorem point' {t : Bool} (hR : RestartOf (A t) (Θ t) (B t)) {u : ℝ≥0} (hu : (B t).η u ∈ H) :
    (A t).η (Θ t + u) ∈ H \ Kt s P t ∧
    (B t).η u = mapOut (Kt s P t) ((A t).η (Θ t + u)) - (A t).W (Θ t) := by
  have h1 := tip_int (h.nice t) (h.lands t).pos (h.lands t).lt hR hu
  have h2 := (h.unzip_facts t).1 hu
  rw [← h1] at h2
  refine ⟨h2, (h.unzip_facts t).2.2 hu ?_ ?_⟩
  · have h3 := mapOut_mem (N11_1FinStpLeg.blob h.ok h.blob h.sub t).edge.hull h2
    show 0 < (mapOut (Kt s P t) ((A t).η (Θ t + u)) - (A t).W (Θ t)).im
    rw [sub_im, ofReal_im, sub_zero]; exact h3
  · rw [h.unzip_mapOut t h2, h1]

/-- **The restarted curve stays in the new common domain.** -/
theorem stays {t : Bool} (hR : RestartOf (A t) (Θ t) (B t)) {S : ℝ≥0} (hS : ((Θ t + S : ℝ≥0) : ℝ≥0∞) < (A t).life)
    (hin : (A t).track (Θ t + S) ⊆ s.E t '' s.dom) : (B t).track S ⊆ (twin s A Θ P l r x).E t '' (twin s A Θ P l r x).dom := by
  obtain ⟨S₁, hS₁, hS₁l, hS₁t⟩ := prolong h.ok (h.nice t) hS hin
  obtain ⟨z, hzc, hz⟩ := exists_path h.ok (h.nice t) hS₁t
  obtain ⟨O, hO, hO'⟩ := exists_open h.twin_ok t
  have hbc : Continuous (B t).η := hR.gen.1.1.2.2
  have hbi := gen_im hR.gen
  have hB := N11_1FinStpLeg.blob h.ok h.blob h.sub t
  have hlife : ∀ u : ℝ≥0, Θ t + u ≤ S₁ → (u : ℝ≥0∞) < (B t).life := fun u hu => by
    rw [hR.life]
    refine lt_tsub_iff_left.2 (lt_of_le_of_lt ?_ hS₁l)
    exact_mod_cast hu
  suffices hh : Icc 0 S ⊆ (B t).η ⁻¹' O by
    rintro _ ⟨u, hu, rfl⟩
    exact (hO' _ (hbi u)).1 (hh hu)
  refine isPreconnected_Icc.subset_of_closure_inter_subset (hO.preimage hbc)
    ⟨0, ⟨le_rfl, zero_le⟩, (hO' _ (hbi 0)).2 ?_⟩ ?_
  · rw [hR.gen.2.1.1]
    exact ⟨0, zero_mem h.twin_ok, E_zero h.twin_ok⟩
  rintro v ⟨hv, hvS⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · refine (hO' _ (hbi 0)).2 ?_
    rw [hR.gen.2.1.1]
    exact ⟨0, zero_mem h.twin_ok, E_zero h.twin_ok⟩
  -- the approach along interior times in the open set
  set V : Set ℝ≥0 := {u | (B t).η u ∈ O ∧ (B t).η u ∈ H ∧ Θ t + u < S₁} with hV
  have hvS₁ : Θ t + v < S₁ := lt_of_le_of_lt (by gcongr; exact hvS.2) hS₁
  have hvV : v ∈ closure V := by
    refine mem_closure_iff.2 fun N hN hvN => ?_
    have hN' : IsOpen (N ∩ {u : ℝ≥0 | Θ t + u < S₁}) :=
      hN.inter (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := mem_closure_iff.1 hv _ hN' ⟨hvN, hvS₁⟩
    have hu4 := N4_6LiftDense.mem_closure_interior_times (N4_6Gen.generated_of_mem hR.gen) hR.gen.1.1.1 hR.gen.1.2.1
      (hlife u (le_of_lt hu2))
    obtain ⟨u', ⟨⟨h1, h2⟩, h3⟩, h4, -⟩ := mem_closure_iff.1 hu4 _ (hN'.inter (hO.preimage hbc)) ⟨⟨hu1, hu2⟩, hu3⟩
    exact ⟨u', h1, h3, h4, h2⟩
  have hne : (𝓝[V] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hvV
  have hzv := hz (Θ t + v) hvS₁.le
  -- the points on the way
  have hway : ∀ u ∈ V, z (Θ t + u) ∈ H \ Kc P := fun u hu => by
    obtain ⟨w, hw, hwe⟩ := (hO' _ (hbi u)).1 hu.1
    obtain ⟨h1, h2⟩ := h.point hR hw hu.2.1 hwe
    have h3 := hz (Θ t + u) hu.2.2.le
    have h4 := h.inv_mem h1
    rwa [injE h.ok h3.1 (Or.inl h4.1) (h3.2.trans h2)]
  have hlim : Tendsto (fun u => z (Θ t + u)) (𝓝[V] v) (𝓝[H] (z (Θ t + v))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => (hway u hu).1⟩
    refine ((hzc (Θ t + v) ⟨zero_le, hvS₁.le⟩).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.add continuous_id).tendsto v).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun u hu => ⟨zero_le, hu.2.2.le⟩
  have hηv : Tendsto (fun u => mapOut (Kt s P t) (s.f t (z (Θ t + u))) - (A t).W (Θ t)) (𝓝[V] v) (𝓝 ((B t).η v)) := by
    refine ((hbc.tendsto v).mono_left nhdsWithin_le_nhds).congr' ?_
    refine eventually_nhdsWithin_of_forall fun u hu => ?_
    show (B t).η u = _
    rw [(h.point' hR hu.2.1).2, ← (hz (Θ t + u) hu.2.2.le).2, E_up (s := s) (hway u hu).1]
  -- the limit is not on the trace, and it is free
  have hzP : z (Θ t + v) ∉ P := fun hh => by
    rw [h.mem_iff (t := t) hzv.1, hzv.2] at hh
    obtain ⟨u, hu, hue⟩ := hh
    have h1 : (u : ℝ≥0∞) < (A t).life := lt_of_le_of_lt (by exact_mod_cast hu.2) (h.lands t).lt
    have h2 : ((Θ t + v : ℝ≥0) : ℝ≥0∞) < (A t).life := lt_of_le_of_lt (by exact_mod_cast hvS₁.le) hS₁l
    have h3 := (h.nice t).inj h1 h2 hue
    have h4 : Θ t + v ≤ Θ t + 0 := by rw [← h3, add_zero]; exact hu.2
    exact hv0 (le_antisymm (by simpa using h4) zero_le)
  have hfree : IsFreeAt P (z (Θ t + v)) := by
    rcases isFreeAt_or_isTrappedAt h.blob.comp.isClosed hzP with h1 | ⟨ε, hε, h1⟩
    · exact h1
    · have h2 : ∀ᶠ u in 𝓝[V] v, z (Θ t + u) ∈ ball (z (Θ t + v)) ε :=
        (tendsto_nhdsWithin_iff.1 hlim).1 (ball_mem_nhds _ hε)
      have h3 : ∀ᶠ u in 𝓝[V] v, u ∈ V := self_mem_nhdsWithin
      obtain ⟨u, h4, h5⟩ := (h2.and h3).exists
      exact absurd (hway u h5) (disjoint_left.1 h1 h4)
  refine (hO' _ (hbi v)).2 ?_
  have hE := h.blob.edge
  rcases dom_cases hzv.1 with h1 | ⟨y, hy, hye⟩
  · -- an interior point
    obtain ⟨ε, hε, h2⟩ := hfree
    have h3 : z (Θ t + v) ∈ H \ Kc P := h2 ⟨mem_ball_self hε, h1⟩
    have h4 : mapOut (Kc P) (z (Θ t + v)) - pt0 P l r x ∈ H := by
      have := mapOut_mem hE.hull h3
      show 0 < (mapOut (Kc P) (z (Θ t + v)) - pt0 P l r x).im
      rw [sub_im, ofReal_im, sub_zero]; exact this
    refine ⟨_, Or.inl h4, ?_⟩
    rw [twin_E t h4, sub_add_cancel, inv_mapOut hE.hull h3]
    have h5 := maps h.ok h.blob h.sub t h3
    have hc : ContinuousAt (fun q => mapOut (Kt s P t) (s.f t q) - ((A t).W (Θ t) : ℂ)) (z (Θ t + v)) := by
      have c1 : ContinuousAt (s.f t) (z (Θ t + v)) :=
        ((h.ok.diff t).differentiableAt (N11_1FinStpRim.isOpen_H.mem_nhds h1)).continuousAt
      have c2 : ContinuousAt (mapOut (Kt s P t)) (s.f t (z (Θ t + v))) :=
        ((isMapOut_mapOut hB.edge.hull).1.1.differentiableAt (hB.edge.hull.isOpen.mem_nhds h5)).continuousAt
      exact (ContinuousAt.comp (f := s.f t) c2 c1).sub continuousAt_const
    exact tendsto_nhds_unique (hc.tendsto.comp (tendsto_nhdsWithin_iff.1 hlim).1) hηv
  · -- a real point beyond the trace
    rw [hye] at hfree hzP hlim
    have ho : Out l r y := by
      by_contra hh
      simp only [Out, not_or, not_lt] at hh
      exact mid h.ok h.blob h.sub h.cut.mid hh.1 hh.2 hzP hfree
    have h4 : bv (Kc P) y - pt0 P l r x ∈ (twin s A Θ P l r x).G := by
      show bv (Kc P) y - pt0 P l r x + pt0 P l r x ∈ J s P l r
      rw [sub_add_cancel]; exact (mem_J_iff h.blob ho).2 hy
    refine ⟨_, Or.inr ⟨_, h4, rfl⟩, ?_⟩
    rw [E_real]
    have e1 : (twin s A Θ P l r x).b t (bv (Kc P) y - pt0 P l r x) = bv (Kt s P t) (s.b t y) - (A t).W (Θ t) := by
      show bd (F s P t) (bv (Kc P) y - pt0 P l r x + pt0 P l r x) - (A t).W (Θ t) = _
      rw [sub_add_cancel, bd_out h.ok h.blob h.sub t hy ho]
    rw [e1, ofReal_sub]
    have h5 := ((tendsto_bv hB.edge.hull (hB.edge.free _ ((out_iff h.ok h.blob h.sub t hy).2 ho))).comp
      ((ext_in h.ok t hy).comp hlim)).sub_const ((A t).W (Θ t) : ℂ)
    exact tendsto_nhds_unique h5 hηv

end Ctx

end IGBlueprint.Lib.N11_1FinStpLeg
