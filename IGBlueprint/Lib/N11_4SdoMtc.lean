import IGBlueprint.Lib.N11_4SdoCut
import IGBlueprint.Lib.N11_4RmtChd

/-! # Node 11.4, the walk side: `MatchStepV`

`path_order`: along each half of the line the path of a chord is met in its own order (`N11_4RmtChd.path_order`, at any shape; the path may start at the pole).
`cutv_of`: a chord `OKV` with `TidyX`, `ReadsV`, `Thin` gives `Cutv`. `matchStepV`: **part 4**, in the words of `N11_4SdoTxt`; taken over from `N11_4SdaMtc`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Sdo

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdr IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Rmt hiding Tidy path_order unzoomed_good unzoomed_goal region_cut tip_one cutd_of Tidy.apart'
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)
open IGBlueprint.Lib.N11_4Awc (Low low_sub low_off low_conn)

variable {J : Junction} {κ : Shape} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

theorem unzoomed_good (ok : OKV J κ x r N₀ B₀) : x.d.good := by
  have h := N11_4ProtectedStroke.good_zoom ok.good J.e (-(x.height J κ))
  have e := N11_4ProtectedStroke.zoomData_cancel J.e (-(x.height J κ)) x.d
  rw [neg_neg] at e
  exact e ▸ h

theorem unzoomed_goal (ok : OKV J κ x r N₀ B₀) : x.d.f pole ∉ half := by
  have ha : (0 : ℝ) < Real.exp (-(J.e.sign * x.height J κ)) := Real.exp_pos _
  intro h
  have h1 := (dilationHomeo_mem_half ha (x.d.f pole)).2 h
  exact N11_4FrC.turn_ne J.e (ok.goal ▸ h1)

theorem region_cut (ok : OKV J κ x r N₀ B₀) : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
  obtain ⟨z, -, e⟩ := ok.region
  rw [e]; exact connectedComponentIn_subset _ _

/-- The tip has one preimage. -/
theorem tip_one (ok : OKV J κ x r N₀ B₀) {t : ℝ} (h : x.d.f (realPt t) = x.P.finish) : t = 0 := by
  have h1 : (x.zoomed J κ).f (realPt t) = (x.zoomed J κ).f (pt 0) :=
    congrArg (dilation (Real.exp (-(J.e.sign * x.height J κ)))) (h.trans (show x.d.f (pt 0) = x.P.finish from ok.tip).symm)
  have h2 := N11_4Rot.tip_inj (x := bare x) ok.bare _ (real_closed t) h1
  exact_mod_cast OnePoint.coe_injective h2

/-- **The path is met in its own order along each half of the line.** -/
theorem path_order (ok : OKV J κ x r N₀ B₀) (T : TidyX J x) {s : Side} {a b : ℝ} (ha : a ∈ s.ray) (hb : b ∈ s.ray) (hab : |b| < |a|)
    {τ σ : ℝ} (hτ : τ ∈ unitInterval) (hσ : σ ∈ unitInterval) (hp : x.d.f (realPt a) ≠ pole) (h1 : x.d.f (realPt a) = x.P.run τ) (h2 : x.d.f (realPt b) = x.P.run σ) : τ ≤ σ := by
  by_contra hlt
  have hlt : σ < τ := not_le.1 hlt
  have hg := unzoomed_good ok
  have hcut := region_cut ok
  have m1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have m0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτ.2 fun e => ?_
    have h3 := tip_one ok (h1.trans (by rw [e]; rfl))
    rw [h3] at ha
    simp [Side.ray] at ha
  have hP : ContinuousOn x.P.run unitInterval := N1_2.continuousOn_run _
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, τ + (1 - τ) * t ∈ Icc τ 1 := fun t ht =>
    ⟨by nlinarith [ht.1, hτ1], by nlinarith [ht.2, hτ1]⟩
  have hsub : Icc τ 1 ⊆ unitInterval := Icc_subset_Icc_left hτ.1
  have hval : ∀ t ∈ Icc τ 1, pt (value (x.P.run t)) = x.P.run t := fun t ht => pt_value fun e => by
    rcases (hτ.1.trans ht.1).eq_or_lt with h0 | h0
    · have h3 : τ = t := le_antisymm ht.1 (h0 ▸ hτ.1)
      exact hp (h1.trans (h3 ▸ e))
    · exact T.start t ⟨h0, ht.2⟩ e
  set γ : ℝ → ℂ := fun t => value (x.P.run (τ + (1 - τ) * t)) with hγ
  have hγv : ∀ t ∈ Icc (0 : ℝ) 1, pt (γ t) = x.P.run (τ + (1 - τ) * t) := fun t ht => hval _ (hmem t ht)
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    exact (hP.comp (by fun_prop) fun t ht => hsub (hmem t ht)).congr hγv
  have hγi : InjOn γ (Icc 0 1) := by
    intro t ht u hu e
    have e1 : x.P.run (τ + (1 - τ) * t) = x.P.run (τ + (1 - τ) * u) := by rw [← hγv t ht, ← hγv u hu, e]
    have e2 := ok.path_simple (hsub (hmem t ht)) (hsub (hmem u hu)) e1
    have : (1 - τ) * t = (1 - τ) * u := by linarith
    exact mul_left_cancel₀ (by linarith) this
  -- what joins the point of `b` to the goal
  set A : Set Sph := halfᶜ \ (x.P.run '' Icc τ 1) with hA
  have hAc : IsPreconnected A := by
    refine low_conn (fun p hp => ⟨low_sub hp, ?_⟩) sdiff_subset
    rintro ⟨t, ht, rfl⟩
    exact disjoint_left.1 low_off hp (T.tidy.half (mem_image_of_mem _ (hsub ht)))
  have hBc : IsPreconnected (x.P.run '' Icc 0 σ) := isPreconnected_Icc.image _ (hP.mono (Icc_subset_Icc_right hσ.2))
  have hoff : ∀ t ∈ Icc (0 : ℝ) σ, x.P.run t ∉ x.P.run '' Icc τ 1 := by
    rintro t ht ⟨u, hu, e⟩
    have := ok.path_simple (hsub hu) ⟨ht.1, ht.2.trans hσ.2⟩ e
    linarith [hu.1, ht.2]
  have h0A : x.P.run 0 ∈ A := ⟨ok.path_base, hoff 0 ⟨le_rfl, hσ.1⟩⟩
  have hN : IsPreconnected (x.P.run '' Icc 0 σ ∪ A) :=
    hBc.union _ (mem_image_of_mem _ ⟨le_rfl, hσ.1⟩) h0A hAc
  refine R11w.Rrd.crosscut' hg.2.1 (V := x.d.region) (fun h => pole_not (hg.2.2 h)) (a := a) (b := b) (c := 0) ?_ hγc hγi ?_ ?_ ?_ hN ?_ ?_ ?_ ?_
  · rw [abs_ray ha, abs_ray hb] at hab
    rw [ray_mem] at ha hb
    cases s <;> simp only [Side.sign] at ha hb hab
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rw [hγv 0 ⟨le_rfl, zero_le_one⟩, h1, mul_zero, add_zero]
  · rw [hγv 1 ⟨zero_le_one, le_rfl⟩, mul_one, add_sub_cancel]
    have h3 : realPt 0 = pt 0 := by simp [realPt]
    rw [h3]
    exact ok.tip
  · intro t ht h
    rw [hγv t ht] at h
    exact (hcut h).2 (Or.inr (mem_image_of_mem _ (hsub (hmem t ht))))
  · refine disjoint_union_left.2 ⟨disjoint_left.2 ?_, disjoint_left.2 fun p h3 h4 => h3.1 (hg.2.2 h4)⟩
    rintro _ ⟨t, ht, rfl⟩ h
    exact (hcut h).2 (Or.inr (mem_image_of_mem _ ⟨ht.1, ht.2.trans hσ.2⟩))
  · intro t ht h
    rw [hγv t ht] at h
    rcases h with ⟨u, hu, e⟩ | h
    · exact hoff u hu ⟨_, hmem t ht, e.symm⟩
    · exact h.2 (mem_image_of_mem _ (hmem t ht))
  · exact Or.inl ⟨σ, ⟨hσ.1, le_rfl⟩, h2.symm⟩
  · refine Or.inr ⟨unzoomed_goal ok, ?_⟩
    rintro ⟨t, ht, e⟩
    exact ok.far_off ⟨t, hsub ht, e⟩

/-! ### The cut of a chord -/

theorem Tidy.apart' (T : Tidy J x) (t : Side) {p : Sph} (h1 : p ∈ (x.c t).trace) (h2 : p ∈ (x.c t.opp).trace) : p = pt 0 ∨ p = pole := by
  cases t
  · exact T.apart p h1 h2
  · exact T.apart p h2 h1

theorem cutv_of (ok : OKV J κ x r N₀ B₀) (T : TidyX J x) {Z Z' : Set Sph} {s₀ : Side} {a b : Side → ℝ} (R : ReadsV Z' s₀ a b x) (hT : Thin Z' s₀ x)
    (hZ : Z ⊆ Z') (h0 : pt 0 ∉ Z) (h1 : pole ∉ Z) : Cutv x.d (fun s => (x.c (arriveSide J.e s)).trace) x.P (closure s₀.physicalRay) a b Z where
  good := unzoomed_good ok
  closed s := N11_4Avc.trace_closed _
  region := by rw [flanks_union]; exact ok.region
  banks := ok.banks
  tip := by rw [show x.d.f (pt 0) = x.P.finish from ok.tip]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  goal h := by
    have h2 : dilation (Real.exp (-(J.e.sign * x.height J κ))) (x.d.f pole) = J.e.turn (pt 0) := ok.goal
    have h3 : x.d.f pole = J.e.turn (pt 0) := by
      refine N6_5.dilation_inj (Real.exp_pos (-(J.e.sign * x.height J κ))).ne' (h2.trans ?_)
      rcases N11_4Rba.ends_line J.e with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k]
      · show _ = pt _
        simp
      · rfl
    rcases N11_4Rba.ends_line J.e with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [h3, k] at h
    · exact h0 h
    · exact h1 h
  apart s p hp h2 h3 := by
    rw [arrive_opp] at h3
    rcases Tidy.apart' T.tidy _ h2 h3 with rfl | rfl
    · exact h0 hp
    · exact h1 hp
  order s u hu v hv huv hz τ σ e1 e2 :=
    path_order ok T hu hv huv τ.2 σ.2 (fun e => h1 (e ▸ hz)) (e1.trans (N17_2Chart.run_coe _ _).symm) (e2.trans (N17_2Chart.run_coe _ _).symm)
  off t v hv hz := R.off t v hv (hZ hz)
  wall t v hv hz := R.wall t v hv (hZ hz)
  path t v hv hz := R.path t v hv (hZ hz)
  thin u v huv hz := hT u v huv fun w hw => hZ (hz w hw)

/-! ### The step -/

/-- **Part 4**, with the corrected words. -/
theorem matchStepV : MatchStepV := by
  intro J s hJ _ _ r hr a b N₀ B₀ N B δ H hB hδ hH R hR
  refine ⟨H + R + 1, by positivity, fun x y okx oky Tx Ty hM hD A D hA hE eA eD _ hpl i => ?_⟩
  have hc := hM.flanks
  have hP := hM.paths
  set h := x.height J (.walk s) with hh
  have hy : y.height J (.walk s) = h := by rw [hh]; unfold ArrChord.height; rw [hD]
  set dil : SphereMap := dilation (Real.exp (-(J.e.sign * h))) with hdil
  have hi : Function.Injective dil := N6_5.dilation_inj (Real.exp_pos _).ne'
  have hcen : rCenter ∈ rect := by simp [rCenter, rect]; norm_num
  have hcen' : rCenter ∈ withRails := by simp [rCenter, withRails]; norm_num
  have gA : A.before.gate i rCenter ∈ half := ((hA.1.2.2.2.1 false).2.2.1 i).2.2.1 hcen
  have gD : D.before.gate i rCenter ∈ half := ((hE.1.2.2.2.1 false).2.2.1 i).2.2.1 hcen
  set q := x.d.f (A.before.gate i rCenter) with hq
  have e1 : A.before.place i rCenter = dil q := by
    show A.before.d.f _ = _
    rw [eA]; rfl
  have e2 : D.before.place i rCenter = dil (y.d.f (D.before.gate i rCenter)) := by
    show D.before.d.f _ = _
    rw [eD]
    show dilation (Real.exp (-(J.e.sign * y.height J (.walk s)))) _ = _
    rw [hy]
  have e3 : y.d.f (D.before.gate i rCenter) = q := hi (by rw [← e2, ← e1]; exact (hpl i hcen').symm)
  have qx : q ∈ x.d.region := mem_image_of_mem _ gA
  have qy : q ∈ y.d.region := e3 ▸ mem_image_of_mem _ gD
  set Z : Set Sph := band (level (A.before.place i rCenter)) R with hZ
  have hl : |level (A.before.place i rCenter)| ≤ H := hA.2.1 i
  have z0 : pt 0 ∉ dil ⁻¹' Z := fun k => (band_mem k).1 (by show dilation _ (pt 0) = _; rw [N6_5.dilation_pt]; simp)
  have z1 : pole ∉ dil ⁻¹' Z := fun k => (band_mem k).2.1 rfl
  have hsub : dil ⁻¹' Z ⊆ J.e.near (h - (H + R + 1)) := fun p hp =>
    (N11_4.zoom_mem_near J.e h (-(H + R + 1)) p).1 (band_near J.e hl (by linarith) hp)
  have hcl : IsClosed (dil ⁻¹' Z) := (N10_9Fin.isClosed_band _ _).preimage (N17_2Rev.continuous_dilation (Real.exp_pos _))
  have hF : ∀ s, ∀ p ∈ dil ⁻¹' Z, p ∈ (x.c (arriveSide J.e s)).trace ↔ p ∈ (y.c (arriveSide J.e s)).trace := fun s p hp =>
    ⟨fun k => N11_4Rdp.trace_match (N11_4Rdp.match_symm (hc _)) k (hsub hp), fun k => N11_4Rdp.trace_match (hc _) k (hsub hp)⟩
  have H1 := Cutv.agreeAt (cutv_of okx Tx hM.reads hM.thin hsub z0 z1) (cutv_of oky Ty hM.reads' hM.thin' hsub z0 z1) hcl hF (N11_4Rdd2.ordered_anti hsub hP) qx qy
  have H2 := zoom_agreeAt J.e h (Z := Z) qx qy ?_ H1
  · show AgreeAt A.before.d D.before.d Z _
    rw [e1, eA, eD]
    show AgreeAt (zoomData J.e h x.d) (zoomData J.e (y.height J (.walk s)) y.d) Z _
    rw [hy]
    exact H2
  · show dil q ∈ Z
    rw [hZ, e1]
    have h3 : dil q ∈ half := (dilationHomeo_mem_half (Real.exp_pos (-(J.e.sign * h))) q).2 ((unzoomed_good okx).2.2 qx)
    refine band_self (fun e => ?_) (fun e => pole_not (e ▸ h3)) hR
    exact real_not 0 (by rw [e] at h3; simpa [realPt] using h3)

end IGBlueprint.Lib.N11_4Sdo
