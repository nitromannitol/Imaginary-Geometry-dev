import IGBlueprint.Lib.N46_1ReadoutDefs
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N1_1Stop
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N17_2Window

/-! Node 46.1, piece 11: the sampled curves of an arm fill its packed path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N34_3 IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

theorem clock_rep_ofRaw (p : RawCurve) :
    Curve.clock (Curve.ofRaw p).rep 1 = Curve.clock p 1 := by
  by_cases hL : 0 < Curve.clock p 1
  · rw [N1_1.rep_ofRaw hL]
    have h := clock_q_Phi p hL 1
    rwa [Phi_one p hL] at h
  · have h0 : Curve.clock p 1 = 0 := le_antisymm (not_lt.1 hL) (clock_nonneg p 1)
    have hp : ∀ u : I, p u = p 0 := fun u => by
      have h1 := clock_mono p (show (0:I) ≤ u from u.2.1)
      have h2 := clock_mono p (show u ≤ (1:I) from u.2.2)
      rw [h0] at h2
      exact (eq_of_clock_eq p (show (0:I) ≤ u from u.2.1)
        (le_antisymm h1 (h2.trans (by rw [clock_zero])))).symm
    have hr : ∀ u : I, (Curve.ofRaw p).rep u = p 0 := fun u => by
      have h1 : (Curve.ofRaw p).rep u ∈ (Curve.ofRaw (Curve.ofRaw p).rep).trace := by
        rw [N15_3G1Cut.trace_ofRaw]; exact mem_range_self u
      rw [N17_2Chart.ofRaw_rep, N15_3G1Cut.trace_ofRaw] at h1
      obtain ⟨v, hv⟩ := h1
      rw [← hv, hp v]
    have h3 := N1_1.clock_eq_of_const (Curve.ofRaw p).rep (a := 0) (b := 1)
      (show (0:I) ≤ 1 from zero_le_one' ℝ) (fun t _ _ => by rw [hr t, hr 0])
    rw [← h3, clock_zero, h0]

def armRaw (a : OffRay) (ha : Continuous a.u) (T : ℝ) : RawCurve :=
  ⟨fun v => pt (a.u (T * v)),
    continuous_pt.comp (ha.comp (continuous_const.mul continuous_subtype_val))⟩

theorem size_eq (a : OffRay) (ha : Continuous a.u) (t : ℝ) :
    a.size t = Curve.clock (armRaw a ha t) 1 := by
  have h : a.liftedPart t = Curve.ofRaw (armRaw a ha t) :=
    N17_2Chart.ofFun_eq (p := armRaw a ha t) fun _ => rfl
  unfold OffRay.size
  rw [h, clock_rep_ofRaw]

theorem size_scale (a : OffRay) (ha : Continuous a.u) {T : ℝ} (hT : 0 < T) (s : I) :
    a.size (T * s) = Curve.clock (armRaw a ha T) s := by
  have h : armRaw a ha (T * s) = N1_1.scaleRaw (armRaw a ha T) s := by
    refine ContinuousMap.ext fun v => ?_
    show pt (a.u (T * s * v)) = pt (a.u (T * ((s:ℝ) * v)))
    rw [mul_assoc]
  rw [size_eq a ha, h, N1_1.clock_scale, N1_1.scaleI_one]

theorem trace_liftedPart (a : OffRay) (ha : Continuous a.u) {t : ℝ} (ht : 0 ≤ t) :
    (a.liftedPart t).trace = pt '' (a.u '' Icc 0 t) := by
  have hc : Continuous fun v : ℝ => pt (a.u (t * v)) :=
    continuous_pt.comp (ha.comp (continuous_const.mul continuous_id))
  unfold OffRay.liftedPart
  rw [N5_2.trace_ofFun hc.continuousOn]
  have h : (fun v : ℝ => t * v) '' unitInterval = Icc 0 t := by
    rw [show (unitInterval : Set ℝ) = Icc 0 1 from rfl,
      image_mul_left_Icc ht zero_le_one, mul_zero, mul_one]
  rw [← h, image_image, image_image]

theorem closure_armPts (u : ℂ) (a : OffRay) (ha : Continuous a.u) (h0 : a.u 0 = u) :
    closure (range (armPts u a.sample)) = closure (packedC '' (a.u '' Ici 0)) := by
  set A := closure (range (armPts u a.sample)) with hA
  have hmem : ∀ (q : ℚ) (t : ℝ), 0 ≤ t → a.sample q = some (a.liftedPart t) →
      ∀ v ∈ Icc 0 t, packedC (a.u v) ∈ A := by
    intro q t ht hq v hv
    set c := a.liftedPart t with hc
    have htr : c.trace = pt '' (a.u '' Icc 0 t) := trace_liftedPart a ha ht
    have hrun : ∀ s, c.run s = pt (value (c.run s)) := fun s => by
      have h1 : c.run s ∈ c.trace := by
        unfold Curve.run
        split_ifs <;> exact N17_2Chart.rep_mem_trace c _
      rw [htr] at h1
      obtain ⟨w, -, hw⟩ := h1
      rw [← hw]; rfl
    have hg : Continuous fun s => value (c.run s) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
      have h1 := N17_2Window.continuous_run c
      rwa [funext hrun] at h1
    have h2 : pt (a.u v) ∈ c.trace := by
      rw [htr]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨s, -, hs⟩ := h2
    have h3 := (continuous_packedC.comp hg).range_subset_closure_image_dense
      (Rat.denseRange_cast (𝕜 := ℝ)) (mem_range_self s)
    have h4 : packedC (value (c.run s)) = packedC (a.u v) := by rw [hs]; rfl
    rw [← h4]
    refine closure_mono ?_ h3
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨(q, r), by simp only [armPts, hq, Option.elim_some, Function.comp_apply]⟩
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨⟨q, s⟩, rfl⟩
    refine subset_closure ?_
    unfold armPts
    rcases h : a.sample q with _ | c
    · exact ⟨_, ⟨0, self_mem_Ici, h0⟩, rfl⟩
    · have hc : ∃ t, 0 ≤ t ∧ c = a.liftedPart t := by
        unfold OffRay.sample at h
        split_ifs at h with hex
        exact ⟨_, Real.sInf_nonneg (fun x hx => hx.1), (Option.some.inj h).symm⟩
      obtain ⟨t, ht, rfl⟩ := hc
      have h1 : (a.liftedPart t).run s ∈ (a.liftedPart t).trace := by
        unfold Curve.run
        split_ifs <;> exact N17_2Chart.rep_mem_trace _ _
      rw [trace_liftedPart a ha ht] at h1
      obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := h1
      refine ⟨_, ⟨v, hv.1, rfl⟩, ?_⟩
      show packedC (a.u v) = packedC (value ((a.liftedPart t).run s))
      rw [← e]; rfl
  · rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    have hT0 : (0:ℝ) ≤ T := hT
    set T' : ℝ := T + 1 with hT'
    have hT'0 : 0 < T' := by linarith
    set p := armRaw a ha T' with hp
    set t0 : I := ⟨T / T', div_nonneg hT0 hT'0.le, (div_le_one hT'0).2 (by linarith)⟩ with ht0
    have hTt : T' * (t0 : ℝ) = T := by
      show T' * (T / T') = T
      field_simp
    have hsample : ∀ (q : ℚ) (s : I), Curve.clock p s = q →
        ∃ s' : I, Curve.clock p s' = q ∧ a.sample q = some (a.liftedPart (T' * s')) := by
      intro q s hs
      set S : Set ℝ := Icc 0 T' ∩ (fun t => Curve.clock p (projIcc 0 1 zero_le_one (t / T'))) ⁻¹'
        {(q:ℝ)} with hS
      have hsize : ∀ t ∈ Icc 0 T',
          a.size t = Curve.clock p (projIcc 0 1 zero_le_one (t / T')) := by
        intro t ht
        have hm : t / T' ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hT'0.le, (div_le_one hT'0).2 ht.2⟩
        rw [projIcc_of_mem _ hm, ← size_scale a ha hT'0]
        congr 1
        show t = T' * (t / T')
        field_simp
      have hSc : IsCompact S := by
        refine isCompact_Icc.inter_right (isClosed_singleton.preimage ?_)
        exact (continuous_clock p).comp (continuous_projIcc.comp (continuous_id.div_const _))
      have hsS : T' * (s:ℝ) ∈ S := by
        have h1 : T' * (s:ℝ) ∈ Icc 0 T' :=
          ⟨mul_nonneg hT'0.le s.2.1, mul_le_of_le_one_right hT'0.le s.2.2⟩
        refine ⟨h1, ?_⟩
        show Curve.clock p (projIcc 0 1 zero_le_one (T' * s / T')) = q
        rw [← hsize _ h1, size_scale a ha hT'0, hs]
      have hmin := hSc.sInf_mem ⟨_, hsS⟩
      set F : Set ℝ := {t | 0 ≤ t ∧ a.size t = q} with hF
      have hSF : S ⊆ F := fun t ht => ⟨ht.1.1, (hsize t ht.1).trans ht.2⟩
      have hFb : BddBelow F := ⟨0, fun t ht => ht.1⟩
      have hinf : sInf F = sInf S := by
        refine le_antisymm (csInf_le_csInf hFb ⟨_, hsS⟩ hSF) (le_csInf ⟨_, hSF hsS⟩ ?_)
        intro t ht
        by_cases htT : t ≤ T'
        · exact csInf_le hSc.bddBelow ⟨⟨ht.1, htT⟩, (hsize t ⟨ht.1, htT⟩).symm.trans ht.2⟩
        · exact hmin.1.2.trans (not_le.1 htT).le
      have he : T' * (sInf S / T') = sInf S := by field_simp
      refine ⟨⟨sInf S / T', div_nonneg hmin.1.1 hT'0.le, (div_le_one hT'0).2 hmin.1.2⟩, ?_, ?_⟩
      · rw [← size_scale a ha hT'0]
        show a.size (T' * (sInf S / T')) = q
        rw [he, hsize _ hmin.1]
        exact hmin.2
      · show a.sample q = some (a.liftedPart (T' * (sInf S / T')))
        have hex : ∃ t : ℝ, 0 ≤ t ∧ a.size t = q := ⟨_, hSF hsS⟩
        unfold OffRay.sample
        rw [if_pos hex, he, ← hinf]
    have hend : ∀ (q : ℚ) (s' : I), a.sample q = some (a.liftedPart (T' * s')) →
        packedC (a.u (T' * s')) ∈ A := by
      intro q s' h
      have h1 : 0 ≤ T' * (s':ℝ) := mul_nonneg hT'0.le s'.2.1
      exact hmem q _ h1 h _ ⟨h1, le_rfl⟩
    have hsame : ∀ s s' : I, s ≤ s' → Curve.clock p s = Curve.clock p s' →
        a.u (T' * s) = a.u (T' * s') := fun s s' h h' =>
      pt_injective (eq_of_clock_eq p h h')
    rcases (clock_nonneg p t0).eq_or_lt with hM | hM
    · obtain ⟨s', -, hq⟩ := hsample 0 0 (by rw [clock_zero]; simp)
      have h1 : 0 ≤ T' * (s':ℝ) := mul_nonneg hT'0.le s'.2.1
      have h2 := hmem 0 _ h1 hq 0 ⟨le_rfl, h1⟩
      have h3 := hsame 0 t0 t0.2.1 (by rw [clock_zero, hM])
      rw [hTt] at h3
      simp only [Set.Icc.coe_zero, mul_zero] at h3
      rwa [h3] at h2
    · set M := Curve.clock p t0 with hMd
      have hKc : IsCompact {s : I | Curve.clock p s = M} :=
        (isClosed_singleton.preimage (continuous_clock p)).isCompact
      obtain ⟨τ, hτ, hτmin⟩ := hKc.exists_isLeast ⟨t0, rfl⟩
      have hτM : Curve.clock p τ = M := hτ
      have h3 := hsame τ t0 (hτmin rfl) hτM
      rw [hTt] at h3
      rw [← h3]
      have hτ0 : (0:ℝ) < τ := by
        refine lt_of_le_of_ne τ.2.1 fun h => ?_
        have : τ = 0 := Subtype.ext h.symm
        rw [this, clock_zero] at hτM
        exact hM.ne hτM
      have hcont : Continuous fun s : I => packedC (a.u (T' * s)) :=
        continuous_packedC.comp (ha.comp (continuous_const.mul continuous_subtype_val))
      have hclo : packedC (a.u (T' * τ)) ∈ closure A := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hcont τ ε hε
        set s1 : I := ⟨max ((τ:ℝ) - δ/2) 0, le_max_right _ _,
          max_le (by linarith [τ.2.2]) zero_le_one⟩ with hs1
        have hs1τ : s1 < τ := by
          show max ((τ:ℝ) - δ/2) 0 < τ
          exact max_lt (by linarith) hτ0
        have hc1 : Curve.clock p s1 < M := by
          refine lt_of_le_of_ne (hτM ▸ clock_mono p hs1τ.le) fun h => ?_
          exact absurd (hτmin h) (not_le.2 hs1τ)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc1
        obtain ⟨s, hs⟩ := intermediate_value_univ s1 τ (continuous_clock p)
          (show (q:ℝ) ∈ Icc (Curve.clock p s1) (Curve.clock p τ) from
            ⟨hq1.le, hτM ▸ hq2.le⟩)
        obtain ⟨s', hs', hsm⟩ := hsample q s hs
        have h4 : s' < τ := by
          by_contra h
          have := clock_mono p (not_lt.1 h)
          rw [hτM, hs'] at this
          exact absurd this (not_le.2 hq2)
        have h5 : s1 < s' := by
          by_contra h
          have := clock_mono p (not_lt.1 h)
          rw [hs'] at this
          exact absurd this (not_le.2 hq1)
        refine ⟨_, hend q s' hsm, ?_⟩
        rw [dist_comm]
        refine hd s' ?_
        show dist (s':ℝ) (τ:ℝ) < δ
        have h6 : (τ:ℝ) - δ/2 < s' := lt_of_le_of_lt (le_max_left _ _) h5
        have h7 : (s':ℝ) < τ := h4
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      rwa [hA, closure_closure] at hclo

theorem trace_packedArc (a : OffRay) (ha : Continuous a.u) (hi : a.toInfinity) :
    a.packedArc.trace = pt '' closure (packedC '' (a.u '' Ici 0)) ∧
      closure (packedC '' (a.u '' Ici 0)) ⊆ range packedC ∪ {1} ∧
      (1 : ℂ) ∈ closure (packedC '' (a.u '' Ici 0)) := by
  set F : ℝ → Sph := fun t => if t < 1 then packed (a.u (t/(1-t))) else pt 1 with hFd
  set A := packedC '' (a.u '' Ici 0) with hAd
  have hsq : Tendsto squeeze atTop (𝓝 1) := by
    have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2).div_const π
    rwa [show 2 * (π/2) / π = 1 by field_simp] at h
  have hlim : ∀ {α : Type} {l : Filter α} {w : α → ℝ}, Tendsto w l atTop →
      Tendsto (fun x => packed (a.u (w x))) l (𝓝 (pt 1)) := by
    intro α l w hw
    have h := tendsto_packed (l := l) (w := fun x => a.u (w x)) (s := 1) (by simp) hsq
      (Tendsto.comp (g := fun v => (a.u v).re) (f := w) hi hw)
    simpa using h
  have hF : ContinuousOn F unitInterval := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h | h
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun s => packed (a.u (s/(1-s)))) t :=
        continuous_packed.continuousAt.comp (ha.continuousAt.comp
          (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 h.ne')))
      refine h1.congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (if_pos hs).symm
    · subst h
      rw [← continuousWithinAt_diff_self]
      have h1 : F 1 = pt 1 := if_neg (lt_irrefl _)
      unfold ContinuousWithinAt
      rw [h1]
      have h2 : Tendsto (fun s : ℝ => 1 - s) (𝓝[unitInterval \ {1}] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs => ?_⟩
        · have h3 := ((continuous_const.sub continuous_id).tendsto (1:ℝ)).mono_left
            (nhdsWithin_le_nhds (s := unitInterval \ {1}))
            (f := fun s : ℝ => (1:ℝ) - s)
          simpa using h3
        · exact sub_pos.2 (lt_of_le_of_ne hs.1.2 hs.2)
      have h4 : Tendsto (fun s : ℝ => s/(1-s)) (𝓝[unitInterval \ {1}] 1) atTop := by
        refine Tendsto.pos_mul_atTop one_pos ?_ (tendsto_inv_nhdsGT_zero.comp h2)
        exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      refine (hlim h4).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (if_pos (lt_of_le_of_ne hs.1.2 hs.2)).symm
  have htr : a.packedArc.trace = F '' unitInterval := N5_2.trace_ofFun hF
  have himg : F '' unitInterval = pt '' (A ∪ {1}) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t < 1
      · refine ⟨packedC (a.u (t/(1-t))),
          Or.inl ⟨_, ⟨_, div_nonneg ht.1 (sub_nonneg.2 ht.2), rfl⟩, rfl⟩, ?_⟩
        exact (if_pos h).symm
      · exact ⟨1, Or.inr rfl, (if_neg h).symm⟩
    · rintro ⟨w, (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | rfl), rfl⟩
      · have hs0 : (0:ℝ) ≤ s := hs
        have h1 : (0:ℝ) < 1 + s := by linarith
        have h2 : s/(1+s) < 1 := (div_lt_one h1).2 (by linarith)
        refine ⟨s/(1+s), ⟨div_nonneg hs0 h1.le, h2.le⟩, ?_⟩
        have h3 : s/(1+s)/(1 - s/(1+s)) = s := by
          field_simp
          ring
        simp only [hFd, if_pos h2, h3]
        rfl
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, if_neg (lt_irrefl _)⟩
  have hcl : IsClosed (A ∪ {1}) := by
    have h1 : IsCompact (F '' unitInterval) := isCompact_Icc.image_of_continuousOn hF
    have h2 := h1.isClosed.preimage continuous_pt
    rwa [himg, preimage_image_eq _ pt_injective] at h2
  have h1 : (1:ℂ) ∈ closure A := by
    have h2 : Tendsto (fun s => packedC (a.u s)) atTop (𝓝 1) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (hlim tendsto_id)
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have he : closure A = A ∪ {1} :=
    Subset.antisymm (closure_minimal subset_union_left hcl)
      (union_subset subset_closure (singleton_subset_iff.2 h1))
  refine ⟨by rw [htr, himg, he], ?_, h1⟩
  rw [he]
  refine union_subset_union_left _ ?_
  rintro _ ⟨w, -, rfl⟩
  exact mem_range_self w

end IGBlueprint.Lib.N46_1
