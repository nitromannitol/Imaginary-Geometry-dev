import IGBlueprint.Lib.N7_4FinAH
import IGBlueprint.Lib.N12_1FinLc

/-!
# Node 7.4: transition charts

`exists_trans`: a chart whose image lies in the image of another one is the composition of this one with a
chart. `disc_in`: a pocket contains half-discs at its free real points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Walk near realPt_mem realPt_inj sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N8_1Fin (ret)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {s : Side} {χ Ψ : SphereMap}

theorem emb_strict (h : Emb χ) {z : ℂ} (hz : 0 < z.im) :
    HasStrictDerivAt (localCoord χ) (deriv (localCoord χ) z) z ∧ deriv (localCoord χ) z ≠ 0 := by
  have ho : IsOpen H := QuantumZipper.isOpen_H
  have hzH : z ∈ H := hz
  have h1 : AnalyticAt ℂ (localCoord χ) z :=
    (h.diff.analyticOnNhd ho) z hzH
  exact ⟨h1.hasStrictDerivAt, QuantumZipper.CA.deriv_ne_zero_of_injOn ho h.diff h.pre.injH hzH⟩

/-- **The transition chart.** -/
theorem exists_trans (hχ : Emb χ) (hΨ : Emb Ψ) (h1 : MapsTo Ψ half (χ '' half))
    (h2 : MapsTo Ψ (closure half) (χ '' closure half)) :
    ∃ F : SphereMap, Emb F ∧ EqOn Ψ (χ ∘ F) (closure half) := by
  set K := closure half with hK
  have hKc : IsCompact K := isClosed_closure.isCompact
  let F : SphereMap := fun p => InverseOn χ K (Ψ p)
  have hF : ∀ p ∈ K, F p ∈ K ∧ χ (F p) = Ψ p := fun p hp => N14_1.inverseOn_spec (h2 hp)
  have hFc : ContinuousOn F K := (N14_1.continuousOn_inverseOn hKc hχ.cont hχ.inj).comp hΨ.cont h2
  have hFh : MapsTo F half half := fun p hp => by
    obtain ⟨q, hq, e⟩ := h1 hp
    obtain ⟨f1, f2⟩ := hF p (subset_closure hp)
    rw [hχ.inj f1 (subset_closure hq) (f2.trans e.symm)]; exact hq
  refine ⟨F, ⟨hFc, fun p hp q hq e => ?_, ?_, hFh, ?_⟩, fun p hp => (hF p hp).2.symm⟩
  · refine hΨ.inj hp hq ?_
    rw [← (hF p hp).2, ← (hF q hq).2, e]
  · obtain ⟨f1, f2⟩ := hF pole N17_2Chart.pole_mem
    exact hχ.inj f1 N17_2Chart.pole_mem (f2.trans (hΨ.inf.trans hχ.inf.symm))
  · intro z hz
    have hzH : 0 < z.im := hz
    have ho : IsOpen H := QuantumZipper.isOpen_H
    have hp : pt z ∈ half := ⟨z, hz, rfl⟩
    have hw : ∀ w ∈ H, F (pt w) = pt (localCoord F w) ∧ localCoord F w ∈ H := fun w hw => by
      obtain ⟨v, hv, e⟩ := hFh ⟨w, hw, rfl⟩
      have e1 : localCoord F w = v := by
        show value (F (pt w)) = v
        rw [← e]; rfl
      rw [e1]; exact ⟨e.symm, hv⟩
    obtain ⟨s1, s2⟩ := emb_strict hχ (hw z hz).2
    have hc : ContinuousAt (localCoord F) z := by
      have h3 : ContinuousAt F (pt z) :=
        hFc.continuousAt (mem_of_superset (N1_1.isOpen_half.mem_nhds hp) subset_closure)
      have h4 : ContinuousAt (fun w : ℂ => F (pt w)) z :=
        ContinuousAt.comp (g := F) (f := pt) h3 OnePoint.continuous_coe.continuousAt
      have h5 : ContinuousAt value (F (pt z)) := by
        rw [(hw z hz).1]; exact N1_1.continuousAt_value _
      exact ContinuousAt.comp (g := value) (f := fun w : ℂ => F (pt w)) h5 h4
    have h6 := N12_1Fin.hasDerivAt_lift (F := localCoord Ψ) s1 s2
      ((hΨ.diff z hz).differentiableAt (ho.mem_nhds hz)).hasDerivAt hc (by
        filter_upwards [ho.mem_nhds hz] with w hwH
        show value (χ (pt (localCoord F w))) = value (Ψ (pt w))
        rw [← (hw w hwH).1, (hF _ (subset_closure ⟨w, hwH, rfl⟩)).2])
    exact h6.differentiableAt.differentiableWithinAt

theorem isOpen_up (h : Emb χ) : IsOpen (χ '' half) := by
  rw [h.pre.image_half]
  refine OnePoint.isOpenMap_coe _ ?_
  have ho : IsOpen H := QuantumZipper.isOpen_H
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := emb_strict h hz
  rw [← h1.map_nhds_eq h2]
  exact image_mem_map (ho.mem_nhds hz)

variable {A M : Curve} {r r' : Pocket}

/-- The pocket of a line is cut out by this line. -/
theorem Side1.rgn (h : Side1 s A r) : Rgn r.chart A.trace where
  emb := h.emb
  off := fun p hp hA => by
    have h1 : r.chart p ∈ onSphere r.dom := h.image ▸ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, e⟩ := h1
    exact (h.dom_sub hz).2 (show pt z ∈ A.trace from e ▸ hA)
  edge := fun p hp hn hf => by
    rcases N7_3Fin.closed_cases hp with h1 | h1 | ⟨x, rfl⟩
    · exact absurd h1 hn
    · rw [h1, h.ends.2] at hf
      obtain ⟨z, -, hz⟩ := hf
      exact absurd hz (OnePoint.coe_ne_infty _)
    · rcases le_or_gt 0 (s.sign * x) with h2 | h2
      · exact h.right h2
      · obtain ⟨v, -, hv⟩ := h.to_opp (show 0 < s.opp.sign * x by rw [sign_opp]; linarith)
        exact absurd (hv ▸ hf) (N7_3Fin.realPt_not_half v)

/-- The chart of a pocket covers the free ray. -/
theorem Side1.free (h : Side1 s A r) {v : ℝ} (hv : 0 < s.opp.sign * v) :
    ∃ x : ℝ, 0 < s.opp.sign * x ∧ r.chart (realPt x) = realPt v := by
  obtain ⟨Θ, h0, hΘ⟩ := N8_1Fin.exists_theta h
  have h0' : Θ.symm 0 = 0 := by rw [← h0, Θ.symm_apply_apply, h0]
  have h1 : 0 ≤ s.opp.sign * Θ.symm v := (N8_1Fin.sign_mv0 h0' _ _).2 hv.le
  have h2 : r.chart (realPt (Θ.symm v)) = realPt v := by rw [hΘ _ h1, Θ.apply_symm_apply]
  refine ⟨_, h1.lt_of_ne fun e => ?_, h2⟩
  have h3 : Θ.symm v = 0 := (mul_eq_zero.1 e.symm).resolve_left (sign_ne _)
  have h4 : v = 0 := by rw [← Θ.apply_symm_apply v, h3, h0]
  rw [h4, mul_zero] at hv
  exact lt_irrefl _ hv

/-- A connected set off the line that comes near a free real point lies in the pocket. -/
theorem Side1.disc (h : Side1 s A r) {v : ℝ} (hv : 0 < s.opp.sign * v) :
    ∃ U ∈ 𝓝 (realPt v), U ∩ half ⊆ r.chart '' half := by
  have hK : realPt v ∉ A.trace := fun hA => disjoint_left.1 h.walk.off hA ⟨v, hv, rfl⟩
  obtain ⟨x, -, hx⟩ := Side1.free h hv
  obtain ⟨D, hD, hDh, hDK, U, hU, hUD⟩ := exists_disc (N9_8.isClosed_trace A) hK
  have h1 := (Side1.rgn h).sub_of_meet hD hDh hDK
    (((Side1.rgn h).meets hx hU).mono fun z hz => ⟨hUD hz.1, hz.2⟩)
  exact ⟨U, hU, hUD.trans h1⟩

theorem not_edge (h : Side1 s A r) : A.run 0 = pt 0 ∧ A.run 1 = pole ∧ ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pt 0 ∧
    A.run t ≠ pole := by
  have h0 : A.run 0 = pt 0 := h.walk.start
  have h1 : A.run 1 = pole := h.fin
  refine ⟨h0, h1, fun t ht => ⟨fun e => ?_, fun e => ?_⟩⟩
  · exact ht.1.ne' (h.simple ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm))
  · exact ht.2.ne (h.simple ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))

theorem preconnected_up (h : Emb χ) : IsPreconnected (χ '' half) := by
  refine IsPreconnected.image ?_ _ (h.cont.mono subset_closure)
  exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

/-- The two pockets of a line that avoids both rays are disjoint. -/
theorem pockets_disj (hA : Side1 s A r) (hC : Side1 s.opp A r') : Disjoint (r'.chart '' half) (r.chart '' half) := by
  by_contra hcon
  obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.1 hcon
  have h1 : ∀ {t : Side} {q : Pocket}, Side1 t A q → Disjoint (q.chart '' half) A.trace := fun h => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hz'
    exact (Side1.rgn h).off z hz hz'
  have h2 : ∀ {t : Side} {q : Pocket}, Side1 t A q → q.chart '' half ⊆ half := fun h => by
    rintro _ ⟨z, hz, rfl⟩; exact h.emb.up hz
  have he : r.chart '' half = r'.chart '' half := subset_antisymm
    ((Side1.rgn hC).sub_of_meet (preconnected_up hA.emb) (h2 hA) (h1 hA) ⟨p, hp', hp⟩)
    ((Side1.rgn hA).sub_of_meet (preconnected_up hC.emb) (h2 hC) (h1 hC) ⟨p, hp, hp'⟩)
  obtain ⟨a, b, ha, hE⟩ := N7_3Fin.aff_of_range hA.emb.pre hC.emb he
  have hb : b = 0 := by
    have h3 := hE (realPt_mem 0)
    rw [Function.comp_apply, N7_3Fin.aff_realPt, mul_zero, zero_add, realPt_zero, hA.ends.1] at h3
    have h4 := hC.emb.inj (realPt_mem 0) (realPt_mem b) (by rw [realPt_zero, hC.ends.1]; exact h3)
    exact (realPt_inj h4).symm
  have h5 := hE (realPt_mem s.sign)
  rw [Function.comp_apply, N7_3Fin.aff_realPt, hb, add_zero] at h5
  have h6 : r.chart (realPt s.sign) ∈ A.trace := hA.right (by rw [N7_3Fin.sign_sq]; exact zero_le_one)
  have h7 : r'.chart (realPt (a * s.sign)) ∈ s.opp.opp.physicalRay := hC.to_opp (by
    show 0 < s.opp.opp.sign * (a * s.sign)
    rw [opp_opp, mul_left_comm, N7_3Fin.sign_sq, mul_one]; exact ha)
  rw [h5] at h6
  exact disjoint_left.1 hC.walk.off h6 h7

/-- **A line lies in the pocket of a line beyond it.** -/
theorem line_in (hA : Side1 s A r) (hM : Side1 s.opp M r') (hd : ∀ p ∈ A.trace, p ∈ M.trace → p = pt 0 ∨ p = pole)
    (hN : ∀ p ∈ M.trace, p ∈ half → p ∈ r.chart '' half) : A.trace ⊆ r'.chart '' closure half := by
  have hE := hM.emb
  have hoo := opp_opp s
  set V := r'.chart '' closure half with hV
  have hVc : IsClosed V := (isClosed_closure.isCompact.image_of_continuousOn hE.cont).isClosed
  have hPV : r'.chart '' half ⊆ V := image_mono subset_closure
  have hray : ∀ v : ℝ, 0 < s.sign * v → realPt v ∈ V := fun v hv => by
    obtain ⟨x, -, hx⟩ := Side1.free hM (v := v) (by rw [hoo]; exact hv)
    exact ⟨_, realPt_mem x, hx⟩
  obtain ⟨a0, a1, a2⟩ := not_edge hA
  -- the real points of the open line are on the ray `s`
  have hreal : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ half ∨ ∃ v, 0 < s.sign * v ∧ A.run t = realPt v := fun t ht => by
    have hmem : A.run t ∈ A.trace := ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    rcases N7_3Fin.closed_cases (hA.walk.sub hmem) with h | h | ⟨v, h⟩
    · exact Or.inl h
    · exact absurd h (a2 t ht).2
    · refine Or.inr ⟨v, ?_, h⟩
      rcases lt_trichotomy (s.sign * v) 0 with h1 | h1 | h1
      · exact absurd ⟨v, by show 0 < s.opp.sign * v; rw [sign_opp]; linarith, h.symm⟩
          (disjoint_left.1 hA.walk.off hmem)
      · have : v = 0 := (mul_eq_zero.1 h1).resolve_left (sign_ne s)
        rw [this, realPt_zero] at h
        exact absurd h (a2 t ht).1
      · exact h1
  have hin : ∀ p ∈ V, p ∈ half → p ∉ M.trace → p ∈ r'.chart '' half := by
    rintro _ ⟨p, hp, rfl⟩ h1 h2
    by_cases h3 : p ∈ half
    · exact ⟨p, h3, rfl⟩
    · exact absurd ((Side1.rgn hM).edge p hp h3 h1) h2
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∉ M.trace := fun t ht h => by
    rcases hd _ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ h with h | h
    · exact (a2 t ht).1 h
    · exact (a2 t ht).2 h
  have hcont : Continuous fun t : Ioo (0 : ℝ) 1 => A.run t :=
    (continuousOn_runI A).comp_continuous continuous_subtype_val fun t => ⟨t.2.1.le, t.2.2.le⟩
  let T : Set (Ioo (0 : ℝ) 1) := {t | A.run t ∈ V}
  have hTc : IsClosed T := hVc.preimage hcont
  have hTo : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have ht : A.run t ∈ V := ht
    rcases hreal t t.2 with h | ⟨v, hv, h⟩
    · filter_upwards [hcont.continuousAt.preimage_mem_nhds
        ((isOpen_up hE).mem_nhds (hin _ ht h (hoff t t.2)))] with t' ht' using hPV ht'
    · obtain ⟨U, hU, hU'⟩ := Side1.disc hM (v := v) (by rw [hoo]; exact hv)
      rw [← h] at hU
      filter_upwards [hcont.continuousAt.preimage_mem_nhds hU] with t' ht'
      rcases hreal t' t'.2 with h1 | ⟨v', hv', h1⟩
      · exact hPV (hU' ⟨ht', h1⟩)
      · show A.run t' ∈ V
        rw [h1]; exact hray v' hv'
  have hTn : T.Nonempty := by
    by_cases hc : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v, 0 < s.sign * v ∧ A.run t = realPt v
    · obtain ⟨t, ht, v, hv, h⟩ := hc
      exact ⟨⟨t, ht⟩, by show A.run t ∈ V; rw [h]; exact hray v hv⟩
    · have hoff' : Disjoint A.trace s.opp.opp.physicalRay := by
        rw [hoo]
        refine disjoint_left.2 ?_
        rintro _ ⟨t, ht, rfl⟩ ⟨v, hv, h⟩
        rcases ht.1.eq_or_lt with h1 | h1
        · rw [← h1, a0, ← realPt_zero] at h
          have hv : 0 < s.sign * v := hv
          rw [realPt_inj h, mul_zero] at hv
          exact lt_irrefl _ hv
        rcases ht.2.eq_or_lt with h2 | h2
        · rw [h2, a1] at h
          exact OnePoint.coe_ne_infty _ h
        · exact hc ⟨t, ⟨h1, h2⟩, v, hv, h.symm⟩
      obtain ⟨-, hC⟩ := N7_3Fin.side1_incident (s := s.opp) ⟨hA.walk.start, hA.walk.sub, hoff'⟩ hA.simple hA.fin
      set r₁ := incident A s.opp.opp.sign
      have hdis := pockets_disj hA hC
      have hCM : Disjoint (r₁.chart '' half) M.trace := by
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ hz'
        exact disjoint_left.1 hdis ⟨z, hz, rfl⟩ (hN _ hz' (hC.emb.up hz))
      have hs1 : 0 < s.opp.opp.sign * s.sign := by rw [hoo, N7_3Fin.sign_sq]; exact one_pos
      obtain ⟨U, hU, hU'⟩ := Side1.disc hM hs1
      obtain ⟨x, -, hx⟩ := Side1.free hC hs1
      obtain ⟨z, ⟨z1, z2⟩, z3⟩ := (Side1.rgn hC).meets hx hU
      have hsub : r₁.chart '' half ⊆ r'.chart '' half :=
        (Side1.rgn hM).sub_of_meet (preconnected_up hC.emb) (by rintro _ ⟨z, hz, rfl⟩; exact hC.emb.up hz) hCM
          ⟨z, z3, hU' ⟨z1, z2⟩⟩
      have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      obtain ⟨y, hy⟩ := hC.onto (p := A.run (1 / 2)) ⟨1 / 2, ⟨ht.1.le, ht.2.le⟩, rfl⟩ (a2 _ ht).2
      refine ⟨⟨1 / 2, ht⟩, ?_⟩
      show A.run (1 / 2) ∈ V
      rw [← hy]
      have h1 := hC.emb.cont.image_closure ⟨_, realPt_mem y, rfl⟩
      exact hVc.closure_subset_iff.2 (hsub.trans hPV) h1
  have hTu : T = univ := by
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    exact (isClopen_iff.1 ⟨hTc, hTo⟩).resolve_left hTn.ne_empty
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, a0]
    exact ⟨pt 0, by rw [← realPt_zero]; exact realPt_mem 0, hM.ends.1⟩
  rcases ht.2.eq_or_lt with h' | h'
  · rw [h', a1]
    exact ⟨pole, N17_2Chart.pole_mem, hM.ends.2⟩
  · exact (hTu ▸ mem_univ (⟨t, h, h'⟩ : Ioo (0 : ℝ) 1) : (⟨t, h, h'⟩ : Ioo (0 : ℝ) 1) ∈ T)

end IGBlueprint.Lib.N7_4Fin
