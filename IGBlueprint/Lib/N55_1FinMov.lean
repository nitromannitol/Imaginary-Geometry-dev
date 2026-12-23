import IGBlueprint.Lib.N55_1FinMss

/-!
# Node 55.1: from the strip path to the law of the plane ray

`visits_homeo`: the visits of a curve with two different ends do not change under an injective continuous map of the sphere. `moveStep`: the
step 7. The projection of the strip path, inverted, has the law of the curve of the plane ray (the second clause of 53.5); the set of finite
nonzero points is invariant under the inversion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Ck stp i0 i1)
open IGBlueprint.Lib.N29_5Fin (Diam pk_mem Icc_cases)

variable {K : ℝ} {p : Seed} {g : PlaneField}

/-- **The visits under an injective continuous map.** -/
theorem visits_homeo {c : Curve} (hne : c.run 0 ≠ c.run 1) {f : SphereMap} (hf : Continuous f) (hi : Function.Injective f) (z : Sph) :
    (c.map f).visits (f z) = c.visits z := by
  have hc : ContinuousOn (fun v => f (c.run v)) (Icc 0 1) := (hf.comp (N17_2Window.continuous_run c)).continuousOn
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hc
  have hs : StrictMonoOn ψ (Icc 0 1) := hψ.strict fun α β hα hαβ hβ => by
    by_contra hn
    push Not at hn
    exact hne (N47_2Fin.no_rest c ⟨hα, hαβ.le.trans hβ⟩ ⟨hα.trans hαβ.le, hβ⟩ hαβ (fun r hr => hi (hn r hr)) 1 i1).symm
  have hC : Ck (Curve.ofFun fun v => f (c.run v)) (fun v => f (c.run v)) ψ :=
    ⟨hc, hs, hψ.maps, hψ.surj, hψ.toClk.cont, hψ.toClk.zero, hψ.toClk.one, hψ.run⟩
  show (Curve.ofFun fun v => f (c.run v)).visits (f z) = _
  rw [ck_visits hC]
  exact congrArg encard (Set.ext fun v => and_congr_right fun _ => hi.eq_iff)

/-- The points of the closed strip. -/
def Dc : Set ℂ := {w | w ∈ Diam ∨ w = 1 ∨ w = -1}

theorem expPacked_on : ContinuousOn expPacked (pt '' Dc) := by
  rintro _ ⟨w, hw, rfl⟩
  have h1 : ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) Dc w := N42_4Fin.expPacked_cont w hw
  show Tendsto expPacked (𝓝[pt '' Dc] (pt w)) _
  rw [show 𝓝[pt '' Dc] (pt w) = map pt (𝓝[Dc] w) from (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
  exact h1

/-- The strip path is in the closed strip and runs from one end to the other. -/
theorem sec_path (hK : 4 < K) (G : Sec K p g) : (conicalPath K p g).trace ⊆ pt '' Dc ∧ (conicalPath K p g).run 0 = pt 1 ∧
    (conicalPath K p g).run 1 = pt (-1) := by
  rcases lt_or_ge K 8 with h | h
  · obtain ⟨T, φ, S, hT, R, hS⟩ := low_path ⟨hK, h⟩ G
    have h0 : conicalPath K p g = N48_4Fin.strip S := by
      have := hS 0
      rw [shift_zero] at this
      rw [this]; exact congrArg N48_4Fin.strip (deck0f S)
    obtain ⟨χ, hX⟩ := R.exists_ck
    rw [h0]
    refine ⟨?_, ?_, ?_⟩
    · rw [hX.trace]
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rcases Icc_cases hu with rfl | rfl | h
      · exact .inr (.inl (N48_4Fin.stp_zero S))
      · exact .inr (.inr (N48_4Fin.stp_one S))
      · rw [N48_4Fin.stp_mid S h]; exact .inl (pk_mem _)
    · have := hX.run 0 i0
      rw [hX.zero] at this
      exact this.trans (congrArg pt (N48_4Fin.stp_zero S))
    · have := hX.run 1 i1
      rw [hX.one] at this
      exact this.trans (congrArg pt (N48_4Fin.stp_one S))
  · have H := high_hi h G.two
    obtain ⟨χ, hX⟩ := H.exists_ck
    refine ⟨?_, ?_, ?_⟩
    · rw [show conicalPath K p g = highStrip K p g from ite_eq_right (not_lt.2 h), G.two.trace h]
      exact image_mono fun w hw => hw.1
    · have := hX.run 0 i0
      rw [hX.zero] at this
      rw [high_path h]; exact this.trans H.zero
    · have := hX.run 1 i1
      rw [hX.one] at this
      rw [high_path h]; exact this.trans H.one

theorem invert_zero : invert (pt 0) = pole := by show (if (0:ℂ) = 0 then pole else _) = pole; rw [ite_eq_left rfl]

theorem invert_pole : invert pole = pt 0 := rfl

theorem invert_mem {x : Sph} (hx : x ∈ (({pt 0, pole} : Region)ᶜ)) : invert x ∈ (({pt 0, pole} : Region)ᶜ) := by
  rintro (h | h)
  · refine hx (.inr ?_)
    rw [mem_singleton_iff, ← SphereTopology.invert_invert x, h, invert_zero]
  · refine hx (.inl ?_)
    rw [← SphereTopology.invert_invert x, mem_singleton_iff.1 h, invert_pole]

/-- **The projection and its inversion have the same counts.** -/
theorem max_invert (hK : 4 < K) (G : Sec K p g) {m : ℕ} (h : (Pj K p g).maxVisits (({pt 0, pole} : Region)ᶜ) m) :
    ((conicalPath K p g).map (invert ∘ expPacked)).maxVisits (({pt 0, pole} : Region)ᶜ) m := by
  obtain ⟨h1, h2, h3⟩ := sec_path hK G
  have hc : IsCompact (conicalPath K p g).trace := isCompact_Icc.image (N17_2Window.continuous_run _)
  have hE := expPacked_on.mono h1
  have e : (conicalPath K p g).map (invert ∘ expPacked) = (Pj K p g).map invert :=
    (N17_2Chart.map_map hc isCompact_univ subset_rfl hE (mapsTo_univ _ _) SphereTopology.continuous_invert.continuousOn).symm
  have hne : (Pj K p g).run 0 ≠ (Pj K p g).run 1 := by
    have hF : ContinuousOn (fun v => expPacked ((conicalPath K p g).run v)) (Icc 0 1) :=
      hE.comp (N17_2Window.continuous_run _).continuousOn fun v hv => ⟨v, hv, rfl⟩
    obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hF
    have e0 := hψ.run 0 i0
    have e1 := hψ.run 1 i1
    rw [hψ.toClk.zero, h2] at e0
    rw [hψ.toClk.one, h3] at e1
    have g0 : expPacked (pt 1) = pole := by simpa [N48_4Fin.stp_zero, N48_4Fin.estp] using N48_4Fin.estp_zero fun _ => 0
    have g1 : expPacked (pt (-1)) = pt 0 := by simpa [N48_4Fin.stp_one, N48_4Fin.estp] using N48_4Fin.estp_one fun _ => 0
    show (Curve.ofFun fun v => expPacked ((conicalPath K p g).run v)).run 0 ≠ (Curve.ofFun fun v => expPacked ((conicalPath K p g).run v)).run 1
    rw [e0, e1, g0, g1]
    exact (OnePoint.coe_ne_infty _).symm
  have key : ∀ x, ((Pj K p g).map invert).visits (invert x) = (Pj K p g).visits x :=
    visits_homeo hne SphereTopology.continuous_invert (Function.LeftInverse.injective SphereTopology.invert_invert)
  rw [e]
  obtain ⟨a1, x, hx, a2⟩ := h
  refine ⟨fun y hy => ?_, invert x, invert_mem hx, (key x).trans a2⟩
  rw [← SphereTopology.invert_invert y, key]
  exact a1 _ (invert_mem hy)

/-- **Step 7.** -/
theorem moveStep : MoveStep := by
  intro K p m hp hT h
  have hr := N21_2.seed_r_pos hp.2.2.1
  have hprob := N42_4Fin.prob_wp hp
  have h1 : ∀ᵐ x ∂wpField p.r, ((conicalPath K p x.rep).map (invert ∘ expPacked)).maxVisits (({pt 0, pole} : Region)ᶜ) m := by
    filter_upwards [h, sec_ae hp] with x a1 a2 using max_invert hp.1 a2 a1
  have h2 := N30_4Fin.ae_map_std (N40_4Fin.stdAe_wp hr) hT.1 (N24_2Fin.stdAe_std _)
    (p := fun c : Curve => c.maxVisits (({pt 0, pole} : Region)ᶜ) m) h1
  rw [hT.2] at h2
  unfold wpTrace at h2
  have hq : (p.exteriorSeed K).good := ⟨by show 0 < K; linarith [hp.1], by
    show -2 < p.r / lam K - 2
    linarith [div_pos hr (lam_pos hp.1)]⟩
  have hreg : ∀ᵐ e ∂(p.exteriorSeed K).rayLaw, e.path = N24_5.pathM e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hq).2.1, (N20_1.n20_1_from_planeLaw _ _ _ hq.1 hq.2 (N20_0.exists_planeLaw hq.1 hq.2)).2] with e he ht
    exact N24_5.path_eq_pathM (N24_5.mem_regSet he.1 (N24_5.tendsto_cobounded_of_pt ht))
  have hm : AEMeasurable PlaneRay.path (wpLaw K (p.r / lam K - 2) (-p.b / Real.sqrt K)) :=
    N24_5.measurable_pathM.aemeasurable.congr (hreg.mono fun _ h => h.symm)
  exact ae_of_ae_map hm h2

end IGBlueprint.Lib.N55_1Fin
