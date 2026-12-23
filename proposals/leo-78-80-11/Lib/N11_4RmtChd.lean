import IGBlueprint.Lib.N11_4RmtCor
import IGBlueprint.Lib.N11_4AwcChd
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N11_4RotChd
import IGBlueprint.Lib.N11_4RdpKey
import IGBlueprint.Lib.S2_N11_4ProtectedPieces

/-!
# Node 11.4: `MatchStep` for tidy chords

`Tidy x`: the path drawn so far is finite and stays in the closed half plane, and the flanks meet only at the two ends. `ArrChord.OK` does not
say this, and without it nothing keeps the two banks of the path apart in the window.
`path_order`: along each half of the line the path is met in its own order. `matchStepT`: `MatchStep` for tidy chords.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Rmt

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdr
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)
open IGBlueprint.Lib.N11_4Awc (Low low_sub low_off low_conn)

/-- What `ArrChord.OK` does not say on the flanks and the path. -/
structure Tidy (x : ArrChord) : Prop where
  low : x.P.trace ⊆ closure half
  fin : pole ∉ x.P.trace
  apart : ∀ p ∈ (x.c .left).trace, p ∈ (x.c .right).trace → p = pt 0 ∨ p = pole

variable {J : Junction} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

theorem unzoomed_good (ok : x.OK J .redraw r N₀ B₀) : x.d.good := by
  have h := N11_4ProtectedStroke.good_zoom ok.good J.e (-(x.height J .redraw))
  have e := N11_4ProtectedStroke.zoomData_cancel J.e (-(x.height J .redraw)) x.d
  rw [neg_neg] at e
  exact e ▸ h

theorem unzoomed_goal (ok : x.OK J .redraw r N₀ B₀) : x.d.f pole ∉ half := by
  have ha : (0 : ℝ) < Real.exp (-(J.e.sign * x.height J .redraw)) := Real.exp_pos _
  intro h
  have h1 := (dilationHomeo_mem_half ha (x.d.f pole)).2 h
  exact N11_4FrC.turn_ne J.e (ok.goal ▸ h1)

theorem region_cut (ok : x.OK J .redraw r N₀ B₀) : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
  obtain ⟨z, -, e⟩ := ok.region
  rw [e]; exact connectedComponentIn_subset _ _

/-- The tip has one preimage. -/
theorem tip_one (ok : x.OK J .redraw r N₀ B₀) {t : ℝ} (h : x.d.f (realPt t) = x.P.finish) : t = 0 := by
  have h1 : (x.zoomed J .redraw).f (realPt t) = (x.zoomed J .redraw).f (pt 0) :=
    congrArg (dilation (Real.exp (-(J.e.sign * x.height J .redraw)))) (h.trans (show x.d.f (pt 0) = x.P.finish from ok.tip).symm)
  have h2 := N11_4Rot.tip_inj ok _ (real_closed t) h1
  exact_mod_cast OnePoint.coe_injective h2

/-- **The path is met in its own order along each half of the line.** -/
theorem path_order (ok : x.OK J .redraw r N₀ B₀) (T : Tidy x) {s : Side} {a b : ℝ} (ha : a ∈ s.ray) (hb : b ∈ s.ray) (hab : |b| < |a|)
    {τ σ : ℝ} (hτ : τ ∈ unitInterval) (hσ : σ ∈ unitInterval) (h1 : x.d.f (realPt a) = x.P.run τ) (h2 : x.d.f (realPt b) = x.P.run σ) : τ ≤ σ := by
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
  have hval : ∀ t ∈ unitInterval, pt (value (x.P.run t)) = x.P.run t := fun t ht =>
    pt_value fun e => T.fin (e ▸ mem_image_of_mem _ ht)
  set γ : ℝ → ℂ := fun t => value (x.P.run (τ + (1 - τ) * t)) with hγ
  have hγv : ∀ t ∈ Icc (0 : ℝ) 1, pt (γ t) = x.P.run (τ + (1 - τ) * t) := fun t ht => hval _ (hsub (hmem t ht))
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
    exact disjoint_left.1 low_off hp (T.low (mem_image_of_mem _ (hsub ht)))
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

/-! ### The cut of a tidy chord -/

theorem arrive_opp (e : End) (s : Side) : arriveSide e s.opp = (arriveSide e s).opp := by
  unfold arriveSide; split <;> rfl

theorem arrive_inv (e : End) (s : Side) : arriveSide e (arriveSide e s) = s := by
  unfold arriveSide; split <;> cases s <;> rfl

theorem flanks_union (e : End) (x : ArrChord) : ⋃ t, (x.c (arriveSide e t)).trace = ⋃ t, (x.c t).trace :=
  (Function.Involutive.surjective (arrive_inv e)).iUnion_comp fun t => (x.c t).trace

theorem Tidy.apart' (T : Tidy x) (t : Side) {p : Sph} (h1 : p ∈ (x.c t).trace) (h2 : p ∈ (x.c t.opp).trace) : p = pt 0 ∨ p = pole := by
  cases t
  · exact T.apart p h1 h2
  · exact T.apart p h2 h1

theorem cutd_of (ok : x.OK J .redraw r N₀ B₀) (T : Tidy x) (W : Whole x r) {Z : Set Sph} (h0 : pt 0 ∉ Z) (h1 : pole ∉ Z) :
    Cutd x.d (fun s => (x.c (arriveSide J.e s)).trace) x.P r Z where
  good := unzoomed_good ok
  closed s := N11_4Avc.trace_closed _
  region := by rw [flanks_union]; exact ok.region
  banks := ok.banks
  tip := by rw [show x.d.f (pt 0) = x.P.finish from ok.tip]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  goal h := by
    have h2 : dilation (Real.exp (-(J.e.sign * x.height J .redraw))) (x.d.f pole) = J.e.turn (pt 0) := ok.goal
    have h3 : x.d.f pole = J.e.turn (pt 0) := by
      refine N6_5.dilation_inj (Real.exp_pos (-(J.e.sign * x.height J .redraw))).ne' (h2.trans ?_)
      rcases N11_4Rba.ends_line J.e with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k]
      · show _ = pt _
        simp
      · rfl
    rcases N11_4Rba.ends_line J.e with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [h3, k] at h
    · exact h0 h
    · exact h1 h
  apart s p hp h2 h3 := by
    rw [arrive_opp] at h3
    rcases T.apart' _ h2 h3 with rfl | rfl
    · exact h0 hp
    · exact h1 hp
  order s a ha b hb hab τ σ e1 e2 :=
    path_order ok T ha hb hab τ.2 σ.2 (e1.trans (N17_2Chart.run_coe _ _).symm) (e2.trans (N17_2Chart.run_coe _ _).symm)
  flank := W.flank
  path s u hu h := W.path s u hu (by rwa [flanks_union] at h)
  thin a b hab := by rw [flanks_union]; exact W.thin a b hab

/-! ### The zoom -/

theorem band_mem {l R : ℝ} {z : Sph} (h : z ∈ band l R) : z ≠ pt 0 ∧ z ≠ pole ∧ l - R ≤ level z ∧ level z ≤ l + R := by
  obtain ⟨h1, h2⟩ := h
  unfold high at h1
  unfold low at h2
  push Not at h1 h2
  exact ⟨h2.1, h1.1, h2.2 h1.1, h1.2 h2.1⟩

theorem band_self {z : Sph} {R : ℝ} (h0 : z ≠ pt 0) (h1 : z ≠ pole) (hR : 0 < R) : z ∈ band (level z) R := by
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨-, h⟩)
    · exact h1 h
    · linarith
  · rintro (h | ⟨-, h⟩)
    · exact h0 h
    · linarith

theorem band_near (e : End) {l R H S : ℝ} (hl : |l| ≤ H) (hS : H + R < S) {z : Sph} (h : z ∈ band l R) : z ∈ e.near (-S) := by
  obtain ⟨h1, h2, h3, h4⟩ := band_mem h
  cases e
  · show low (-(-S)) z
    exact Or.inr ⟨h2, by linarith [(abs_le.1 hl).2]⟩
  · exact N11_4.near_top.2 (Or.inr ⟨h1, by linarith [(abs_le.1 hl).1]⟩)

theorem zoom_piece (e : End) (h : ℝ) (a : ChordData) {Z : Set Sph} {q : Sph} (hq : q ∈ a.region)
    (hZ : dilation (Real.exp (-(e.sign * h))) q ∈ Z) :
    piece (zoomData e h a) Z (dilation (Real.exp (-(e.sign * h))) q) =
      dilation (Real.exp (-(e.sign * h))) '' piece a (dilation (Real.exp (-(e.sign * h))) ⁻¹' Z) q := by
  set δ := dilationHomeo (Real.exp_pos (-(e.sign * h))).ne' with hδ
  have h1 : (zoomData e h a).region ∩ Z = δ '' (a.region ∩ δ ⁻¹' Z) := by
    rw [image_inter_preimage]
    congr 1
    show (δ ∘ a.f) '' half = δ '' (a.f '' half)
    rw [image_comp]
  show connectedComponentIn ((zoomData e h a).region ∩ Z) (δ q) = δ '' connectedComponentIn (a.region ∩ δ ⁻¹' Z) q
  rw [h1]
  have hx : q ∈ a.region ∩ δ ⁻¹' Z := ⟨hq, hZ⟩
  exact (δ.image_connectedComponentIn hx).symm

theorem zoom_agreeAt (e : End) (h : ℝ) {a b : ChordData} {Z : Set Sph} {q : Sph} (ha : q ∈ a.region) (hb : q ∈ b.region)
    (hZ : dilation (Real.exp (-(e.sign * h))) q ∈ Z) (H : AgreeAt a b (dilation (Real.exp (-(e.sign * h))) ⁻¹' Z) q) :
    AgreeAt (zoomData e h a) (zoomData e h b) Z (dilation (Real.exp (-(e.sign * h))) q) := by
  have hi : Function.Injective (dilation (Real.exp (-(e.sign * h)))) := N6_5.dilation_inj (Real.exp_pos _).ne'
  have back : ∀ (d : ChordData) (u : Sph), q ∈ d.region →
      (∀ᶠ z in 𝓝[half] u, (zoomData e h d).f z ∈ piece (zoomData e h d) Z (dilation (Real.exp (-(e.sign * h))) q)) →
      ∀ᶠ z in 𝓝[half] u, d.f z ∈ piece d (dilation (Real.exp (-(e.sign * h))) ⁻¹' Z) q := by
    intro d u hd hu
    filter_upwards [hu] with z hz
    rw [zoom_piece e h d hd hZ] at hz
    obtain ⟨p, hp, he⟩ := hz
    rwa [← hi he]
  refine ⟨by rw [zoom_piece e h a ha hZ, zoom_piece e h b hb hZ, H.same], fun u hu h1 h2 => ?_, fun u hu h1 h2 => ?_⟩
  · exact N11_4Rdp.matches_zoom e h (H.left u hu h1 (back a u ha h2))
  · exact N11_4Rdp.matches_zoom e h (H.right u hu h1 (back b u hb h2))

/-! ### The step -/

/-- `MatchStep` for tidy chords. -/
def MatchStepT : Prop :=
  ∀ J : Junction, J.OK → (∃ c, Uses (J.box .redraw).X J.e c) → ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ), 0 < B → 0 < δ → 0 < H →
    ∀ R : ℝ, 0 < R → ∃ R' : ℝ, 0 < R' ∧ ∀ x y : ArrChord, x.OK J .redraw r N₀ B₀ → y.OK J .redraw r N₀ B₀ → Whole x r → Whole y r →
      Tidy x → Tidy y →
      x.D = y.D → (∀ t, OrderedMatch (J.e.near (x.height J .redraw - R')) (x.c t) (y.c t)) →
      OrderedMatch (J.e.near (x.height J .redraw - R')) x.P y.P →
      ∀ A D : Comparison 2, arrivalW (J.box .redraw).F A r N B δ H → arrivalW (J.box .redraw).F D r N B δ H →
        A.before.d = x.zoomed J .redraw → D.before.d = y.zoomed J .redraw → A.alt.d = D.alt.d →
        (∀ i, EqOn (A.before.place i) (D.before.place i) withRails) → NearAt A D R

theorem matchStepT : MatchStepT := by
  intro J hJ _ r hr N₀ B₀ N B δ H hB hδ hH R hR
  refine ⟨H + R + 1, by positivity, fun x y okx oky Wx Wy Tx Ty hD hc hP A D hA hE eA eD _ hpl i => ?_⟩
  set h := x.height J .redraw with hh
  have hy : y.height J .redraw = h := by rw [hh]; unfold ArrChord.height; rw [hD]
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
    show dilation (Real.exp (-(J.e.sign * y.height J .redraw))) _ = _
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
  have H1 := Cutd.agreeAt (cutd_of okx Tx Wx z0 z1) (cutd_of oky Ty Wy z0 z1) hcl hF (N11_4Rdd2.ordered_anti hsub hP) qx qy
  have H2 := zoom_agreeAt J.e h (Z := Z) qx qy ?_ H1
  · show AgreeAt A.before.d D.before.d Z _
    rw [e1, eA, eD]
    show AgreeAt (zoomData J.e h x.d) (zoomData J.e (y.height J .redraw) y.d) Z _
    rw [hy]
    exact H2
  · show dil q ∈ Z
    rw [hZ, e1]
    have h3 : dil q ∈ half := (dilationHomeo_mem_half (Real.exp_pos (-(J.e.sign * h))) q).2 ((unzoomed_good okx).2.2 qx)
    refine band_self (fun e => ?_) (fun e => pole_not (e ▸ h3)) hR
    exact real_not 0 (by rw [e] at h3; simpa [realPt] using h3)

end IGBlueprint.Lib.N11_4Rmt
