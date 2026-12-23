import IGBlueprint.Lib.N50_2FinOvd
import IGBlueprint.Lib.N50_2FinBdo

/-!
# Node 50.2: the two bands meet at one point

`one_map`: on the lens of the lower disk the map `lamMap` of the late band is the chart of the common disk. `late_meet`: hence the late band
meets the closed common disk in the entry of this lens only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lt pk Icc_cases)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N59_2Fin (wc continuousAt_wc)
open IGBlueprint.Lib.N60_2Fin (up_wc)
open IGBlueprint.Lib.N62_7Fin (up up_ne exchange_up)
open IGBlueprint.Lib.N48_4Fin (stp stp_mid stp_one exch_closure lens_point lens_cont)

local notation "I" => unitInterval

theorem clos_up {t : ℂ} (h : up t ∈ closure half) : t.re ≤ 0 := by
  have h1 := exch_closure h
  rw [exchange_up] at h1
  have h2 : 0 ≤ (-Complex.I * t).im := N1_1.mem_closure_half h1
  simpa using h2

variable {d : Host} {F : SphereMap} {C : Chamber} {Λ : ℂ → ℂ} {j : ℤ}

/-- The point of the lens of the lower disk over a point of the half-plane. -/
def qV' (d : Host) (y : Sph) : Sph := d.V.chart (exchange (toV d y))

theorem lam_cover (hc : d.clean) (S : Site d) (h : Lam (Mh d) Λ) (j : ℤ) {w : ℂ} (hw : Complex.exp w ∈ Mh d '' closedBall 0 1) :
    d.inC (coverIn d.q (lamMap h j (pt (pk w)))) = pt (Complex.exp w + d.u) ∧ coverIn d.q (lamMap h j (pt (pk w))) ∈ closure half := by
  obtain ⟨h1, h2⟩ := h.ri_mem (over_img h (Mh_zero hc S) hw j)
  set t := h.ri (w + j * (2 * π * Complex.I)) with ht
  have h3 : Complex.exp t ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_exp]; exact Real.exp_le_one_iff.2 h1
  rw [lamMap_pk, ← ht, coverIn_up]
  refine ⟨?_, toHalf_cl S.q_mem h3⟩
  rw [Mh_eq hc S h3, ← h.ex t h1, h2, show Complex.exp (w + j * (2 * π * Complex.I)) = Complex.exp w from Complex.exp_eq_exp_iff_exists_int.2 ⟨j, rfl⟩]

theorem qV_facts (hc : d.clean) (S : Site d) (R : resolved d) (hF : Fra d F C) {y : Sph} (hy : y ∈ closure half) :
    ∃ w, qV' d y = pt (pk w) ∧ Complex.exp w ∈ Mh d '' closedBall 0 1 ∧ d.inC (coverIn d.q (F y)) = pt (Complex.exp w + d.u) := by
  have h1 := exch_closure ((toV_cont S R).2.1 hy)
  obtain ⟨h2, -⟩ := lens_point S.walls.1.1 S.cpt h1
  set w := unpack (d.V.chart (exchange (toV d y))) with hw
  have h3 : d.inC (coverIn d.q (F y)) = pt (Complex.exp w + d.u) := (hF.eq hy).trans (chart_cl S.walls.1.1 S.cpt d.u h1)
  refine ⟨w, h2.symm, ?_, h3⟩
  have h4 : F y ∈ closure half := by
    have h5 : MapsTo F half C.U := hF.strip.1.1.1.2.2.1.mapsTo
    exact closure_mono hF.sub (h5.closure_of_continuousOn hF.strip.1.1.2 hy)
  have hne := lift_ne hc S R hF hy
  have h5 : Complex.exp (Complex.I * wc (F y)) ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    exact Real.exp_le_one_iff.2 (clos_up (by rw [up_wc hne]; exact h4))
  refine ⟨_, h5, ?_⟩
  rw [← up_wc hne, coverIn_up, Mh_eq hc S h5] at h3
  exact add_right_cancel (OnePoint.coe_injective h3)

theorem qV_cont (S : Site d) (R : resolved d) : ContinuousOn (qV' d) (closure half) :=
  S.walls.1.1.2.2.1.comp (N17_2Rev.continuous_exchange.comp_continuousOn (toV_cont S R).1) fun _ hy => exch_closure ((toV_cont S R).2.1 hy)

/-- **The map of the late band is the chart of the common disk.** -/
theorem one_map (hc : d.clean) (S : Site d) (R : resolved d) (hF : Fra d F C) (h : Lam (Mh d) Λ) (h0 : lamMap h j (qV' d pole) = F pole)
    {y : Sph} (hy : y ∈ closure half) : lamMap h j (qV' d y) = F y := by
  have hO : OverD (Mh d) (qV' d '' closure half) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, h1, h2, -⟩ := qV_facts hc S R hF hz
    exact .inr ⟨w, h1, h2⟩
  have hc1 : ContinuousOn (fun z => lamMap h j (qV' d z)) (closure half) :=
    (lamMap_cont h (Mh_zero hc S) j hO).comp (qV_cont S R) fun z hz => mem_image_of_mem _ hz
  have hn1 : ∀ z ∈ closure half, lamMap h j (qV' d z) ≠ pt 0 := fun z hz => by
    obtain ⟨w, h1, -⟩ := qV_facts hc S R hF hz
    rw [h1, lamMap_pk]; exact up_ne _
  have hn2 : ∀ z ∈ closure half, F z ≠ pt 0 := fun z hz => lift_ne hc S R hF hz
  -- the same projection
  have key : ∀ z ∈ closure half, Complex.exp (Complex.I * wc (F z)) = Complex.exp (Complex.I * wc (lamMap h j (qV' d z))) := fun z hz => by
    obtain ⟨w, h1, h2, h3⟩ := qV_facts hc S R hF hz
    obtain ⟨h4, h5⟩ := lam_cover hc S h j h2
    rw [← h1] at h4 h5
    have h6 := hc.2.2.2.1 (lift_cl hc S R hF hz) h5 (h3.trans h4.symm)
    rw [← up_wc (hn2 z hz), ← up_wc (hn1 z hz), coverIn_up, coverIn_up] at h6
    have h7 := mul_left_cancel₀ (trn_ne d) (OnePoint.coe_injective (N36_2Fin.inj_toHalf S.q_mem h6))
    exact h7
  -- a path from `pole`
  have mp : pole ∈ closure half := N1_1.pole_mem_closure_half
  set z₀ := N5_3Fin.toRound pole with hz₀
  set z₁ := N5_3Fin.toRound y with hz₁
  have b0 : z₀ ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound mp)
  have b1 : z₁ ∈ closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound hy)
  set g : ℝ → Sph := fun t => N5_3Fin.ofRound ((1 - t) • z₀ + t • z₁) with hg
  have hb : ∀ t ∈ Icc (0:ℝ) 1, (1 - t) • z₀ + t • z₁ ∈ closedBall (0:ℂ) 1 := fun t ht =>
    (convex_closedBall (0:ℂ) 1) b0 b1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  have gm : ∀ t ∈ Icc (0:ℝ) 1, g t ∈ closure half := fun t ht => N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 (hb t ht))
  have gc : ContinuousOn g (Icc 0 1) := N5_3Fin.continuousOn_ofRound.comp (by fun_prop) hb
  have g0 : g 0 = pole := by simp only [hg, sub_zero, one_smul, zero_smul, add_zero]; exact N5_3Fin.ofRound_toRound mp
  have g1 : g 1 = y := by simp only [hg, sub_self, one_smul, zero_smul, zero_add]; exact N5_3Fin.ofRound_toRound hy
  have c1 : ContinuousOn (fun t => Complex.I * wc (F (g t))) (Icc 0 1) := continuousOn_const.mul fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := wc) (f := fun t => F (g t)) (continuousAt_wc (hn2 _ (gm t ht))) ((hF.strip.1.1.2.comp gc gm) t ht)
  have c2 : ContinuousOn (fun t => Complex.I * wc (lamMap h j (qV' d (g t)))) (Icc 0 1) := continuousOn_const.mul fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := wc) (f := fun t => lamMap h j (qV' d (g t))) (continuousAt_wc (hn1 _ (gm t ht))) ((hc1.comp gc gm) t ht)
  have h2 := N49_3Fin.lift_const zero_le_one c1 c2 (fun t ht => key _ (gm t ht)) (t := 1) ⟨zero_le_one, le_rfl⟩
  simp only [g0, g1, h0, sub_self] at h2
  have h3 := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h2)
  rw [← up_wc (hn1 y hy), ← up_wc (hn2 y hy), h3]

section Late
variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ} (H : Wls a c T B φ S Z u w P) {V : Lens}
include H

theorem Wls.one_lens' {l l' : Lens} (hl : l ∈ T) (hl' : l' ∈ T) {p : Sph} (hp : p ∈ closure l.room) (hp' : p ∈ closure l'.room)
    (hn : p ∉ a.packedLine.trace ∩ c.packedLine.trace) : l = l' :=
  H.run.one l hl l' hl' (H.run.str.meet (H.run.inc l hl) (H.run.inc l' hl') hp hp' hn)

/-- Open lenses do not meet the walls. -/
theorem Wls.room_off' {l : Lens} (hl : l ∈ T) {p : Sph} (hp : p ∈ l.room) : p ∉ a.packedLine.trace ∩ c.packedLine.trace := by
  rintro ⟨h1, -⟩
  obtain ⟨y, hy, rfl⟩ := N29_5Fin.packed_point H.run.str.la h1
  obtain ⟨x, hx, e⟩ := hp
  have e : pk x = N29_5Fin.lineArc a.pos y := OnePoint.coe_injective e
  have hy' : y ∈ Ioo (0:ℝ) 1 := N29_5Fin.mem_Ioo_of_Diam hy (e ▸ N29_5Fin.pk_mem x)
  rw [N29_5Fin.lineArc_mid hy'] at e
  have h3 := N29_5Fin.pk_injective e
  obtain ⟨z₀, -, h1⟩ := (H.run.inc l hl).2.1
  have h2 : x ∈ N29_1.upSet a.pos ∩ N29_1.downSet c.pos := connectedComponentIn_subset _ _ (h1 ▸ hx)
  exact (N29_5Fin.range_notMem_sides H.run.str.la _).1 (h3 ▸ h2.1)

/-- The closed lens and the late band have one common point. -/
theorem Wls.late_entry (hV : V ∈ T) {p : Sph} (hp : p ∈ closure V.room) (hq : p ∈ H.lateK V) : p = V.entry := by
  rcases hq with hq | hq
  · obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hq
    have W := H.wal s
    have hyI : y ∈ I := ⟨hy.1, hy.2.trans (H.uI hV s).2⟩
    by_cases hZ : y ∈ Z s
    · rcases W.ends V hV y hZ hp with e | e
      · show pt _ = _; rw [e, W.en V hV]
      · exact absurd hy.2 (not_le.2 (e ▸ W.uw V hV))
    · obtain ⟨l, hl, h1⟩ := W.gap y hyI hZ
      have h2 := H.wall_cl hl (Ioo_subset_Icc_self h1)
      have h3 : pt (N29_5Fin.lineArc (wl a c s).pos y) ∉ a.packedLine.trace ∩ c.packedLine.trace := fun h => hZ ((W.kon y hyI).1 h)
      have := H.one_lens' hV hl hp h2 h3
      subst this
      exact absurd hy.2 (not_le.2 h1.1)
  · obtain ⟨l, hl, h1⟩ := mem_iUnion₂.1 hq
    have h3 := H.room_off' hl.1 h1
    have := H.one_lens' hV hl.1 hp (subset_closure h1) h3
    subst this
    exact absurd hl.2 (not_le.2 (H.run.mono V hV N48_4Fin.i0 N48_4Fin.i1 one_pos))

end Late

/-- **The late band meets the closed common disk in one point.** -/
theorem late_meet {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S' : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ} (H : Wls a c T B φ S' Z u w P) (hV : d.V ∈ T)
    (hc : d.clean) (S : Site d) (R : resolved d) (hF : Fra d F C) (h : Lam (Mh d) Λ) (h0 : lamMap h j (qV' d pole) = F pole)
    (hO : OverD (Mh d) (H.lateK d.V)) {p : Sph} (hp : p ∈ H.lateK d.V) (hq : lamMap h j p ∈ closure C.U) : p = d.V.entry := by
  obtain ⟨y, hy, e⟩ := ((N38_1Fin.frontier_strip hF.strip).2.1 ▸ hq : lamMap h j p ∈ F '' closure half)
  have hO' : OverD (Mh d) (H.lateK d.V ∪ qV' d '' closure half) := by
    rintro _ (h1 | ⟨z, hz, rfl⟩)
    · exact hO _ h1
    · obtain ⟨w, h1, h2, -⟩ := qV_facts hc S R hF hz
      exact .inr ⟨w, h1, h2⟩
  rw [← one_map hc S R hF h h0 hy] at e
  have h1 := lamMap_inj h (Mh_zero hc S) j hO' (.inr ⟨y, hy, rfl⟩) (.inl hp) e
  refine H.late_entry hV ?_ hp
  rw [← h1]
  exact S.walls.1.1.2.2.2.1.mapsTo (exch_closure ((toV_cont S R).2.1 hy))

end IGBlueprint.Lib.N50_2Fin
