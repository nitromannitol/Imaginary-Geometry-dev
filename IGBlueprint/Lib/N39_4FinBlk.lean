import IGBlueprint.Lib.N39_4FinFam
import IGBlueprint.Lib.N39_4FinScl
import IGBlueprint.Lib.N39_4FinPth
import IGBlueprint.Lib.N39_3FinRead

/-!
# Node 39.4: a successful test keeps the ray out

`pocket_sub`: the pocket of a fork in the ring `V` lies in the disc of radius `V.hi`. `blk`: if the test in the ring around `x` succeeds
for the seed `s`, then no reading of the ray of `z` meets the disc of radius `r` around `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N28_2Fin
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N39_2Fin (fl2 tst pick buf_le mem_base)

theorem outer_conn {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {w : ℂ | R ≤ ‖w‖} := by
  have h1 : IsPreconnected ((Ici R ×ˢ (univ : Set ℝ)) : Set (ℝ × ℝ)) := isPreconnected_Ici.prod isPreconnected_univ
  have h2 := h1.image (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) (by fun_prop)
  convert h2 using 1
  ext w
  constructor
  · intro h
    exact ⟨(‖w‖, w.arg), ⟨h, trivial⟩, Complex.norm_mul_exp_arg_mul_I w⟩
  · rintro ⟨⟨t, φ⟩, ⟨ht, -⟩, rfl⟩
    have h0 : (0 : ℝ) ≤ t := hR.trans ht
    simp only [mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
    exact ht

theorem pocket_sub {Y : Fork} {R : ℝ} (hR : 0 ≤ R) (hY : Y.union ⊆ ball 0 R) (hb : Bornology.IsBounded Y.pocket) :
    closure Y.pocket ⊆ closedBall 0 R := by
  refine closure_minimal (fun p hp => ?_) isClosed_closedBall
  by_contra hc
  rw [mem_closedBall, dist_zero_right, not_le] at hc
  have h1 : {w : ℂ | R ≤ ‖w‖} ⊆ Y.pocket := by
    have h2 : {w : ℂ | R ≤ ‖w‖} ⊆ connectedComponentIn Y.unionᶜ p := (outer_conn hR).subset_connectedComponentIn hc.le fun w hw h3 => by
      have := hY h3
      rw [mem_ball, dist_zero_right] at this
      exact absurd hw (not_le.2 this)
    rwa [← connectedComponentIn_eq (show p ∈ connectedComponentIn Y.unionᶜ 0 from hp)] at h2
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have h3 := hM ((|M| + R + 1 : ℝ) : ℂ) (h1 (by
    show R ≤ ‖_‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [abs_nonneg M]))
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  linarith [le_abs_self M]

/-- In the coordinate of the ring. -/
theorem blk0 {U : Window} {c θ : ℝ} (hm : properMean U fun _ => c) {d : AnnularTrial} (hd : d.setup θ) {w : ℂ} (hw : w ∈ points U)
    (hwV : d.V.hi < ‖w‖) {W : Window} (hWU : W ≤ U) (hWV : W ≤ d.V.base) {s : ℂ} (hs : s ∈ d.seeds) (e : ℝ)
    (G : Finset (ℕ × ℕ) → Window) : ∀ᵐ h ∂gffLaw U fun _ => c, (s, tst d.observe W s h) ∈ d.geometric →
      ∀ (T : ℚ) (t : Finset (ℕ × ℕ)), G t ≤ U → ∀ Y, rdg θ (T - e) (G t) w h = some Y → Disjoint Y.union (closedBall 0 1) := by
  obtain ⟨hfit, -, -, -, -, -, -, hoff, -, -, -, hgeo, hact⟩ := hd
  by_cases hsU : s ∈ points U
  swap
  · refine .of_forall fun h h1 => ?_
    have h2 : tst d.observe W s h = none := by
      have h3 : ∀ n, d.observe (s, ⟨AnnularTrial.buffered W n, restrictField (AnnularTrial.buffered W n) h⟩) = none := fun n =>
        hoff s _ fun h4 => hsU (hWU (buf_le W n h4))
      unfold tst pick
      exact ite_eq_right fun ⟨n, hn⟩ => hn (h3 n)
    obtain ⟨-, a, h3, -⟩ := hgeo _ h1
    exact absurd (h2.symm.trans h3) (Option.some_ne_none _).symm
  let zs : ℕ → ℂ := fun i => if i < 2 then s else w
  let φ : ℕ → ℝ := fun i => if h : i < 2 then d.angle θ ⟨i, h⟩ else θ
  obtain ⟨Λ, hΛ, -⟩ := exists_fam fl2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 zs (fun i => by unfold zs; split_ifs; exacts [hsU, hw]) φ
  have hP : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hlaw : HasLawOn Λ Prod.fst (gffLaw U fun _ => c) := by
    have := hΛ.2.2.2.1
    rwa [show (Background.proper U fun _ => c).law = _ from ite_eq_right hm.2.1] at this
  have hS : SameField (.proper U fun _ => c) 2 Λ (fun _ : Fin 2 => s) (d.angle θ) Prod.fst fun e (i : Fin 2) => decR (e.2 i) := by
    refine ⟨hΛ.1, hΛ.2.1, hP, hΛ.2.2.2.1, fun i => ?_⟩
    have h1 := hΛ.2.2.2.2.1 i
    have e1 : zs i = s := ite_eq_left i.2
    have e2 : φ i = d.angle θ i := dite_eq_left i.2
    rwa [e1, e2] at h1
  have hA : ordinarySample Λ (.proper U fun _ => c) 2 w θ Prod.fst fun e => decR (e.2 2) := by
    refine ⟨hΛ.2.1, hΛ.2.2.2.1, ?_⟩
    have h1 := hΛ.2.2.2.2.1 2
    have e1 : zs 2 = w := ite_eq_right (by norm_num)
    have e2 : φ 2 = θ := dite_eq_right (by norm_num)
    rwa [e1, e2] at h1
  have h1 := fun n => hact U (AnnularTrial.buffered W n) ((buf_le W n).trans hWU) ((buf_le W n).trans hWV) s ⟨hs, hsU⟩ _ hm Λ _ _ hS
  have h2 : ∀ᵐ x ∂Λ, ∀ (T : ℚ) (t : Finset (ℕ × ℕ)), G t ≤ U → _ := ae_all_iff.2 fun T => ae_all_iff.2 fun t => by
    by_cases hW : G t ≤ U
    · exact (N39_2Fin.right_proper hm hlaw ((T : ℝ) - e) hA.2.2 hW).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ hx => absurd hx hW
  have h3 : ∀ᵐ x ∂Λ, (s, tst d.observe W s x.1) ∈ d.geometric →
      ∀ (T : ℚ) (t : Finset (ℕ × ℕ)), G t ≤ U → ∀ Y, rdg θ (T - e) (G t) w x.1 = some Y → Disjoint Y.union (closedBall 0 1) := by
    filter_upwards [ae_all_iff.2 fun n => (h1 n).1, ae_all_iff.2 fun n => (h1 n).2 w _ hA, h2, ae_tr hm hlaw hA.2.2] with x k1 k2 k3 H hg T t ht Y hY
    obtain ⟨-, a, ha, hae, haV⟩ := hgeo _ hg
    change tst d.observe W s x.1 = some a at ha
    -- the test is one of the readings
    obtain ⟨n, hn⟩ : ∃ n, d.observe (s, ⟨AnnularTrial.buffered W n, restrictField (AnnularTrial.buffered W n) x.1⟩) = some a := by
      unfold tst pick at ha
      split_ifs at ha
      exact ⟨_, ha⟩
    have hn' := (k1 n).symm.trans hn
    split_ifs at hn' with hst
    have hj := Option.some_injective _ hn'
    have h4 := k2 n hst (by rw [hj, ← ha]; exact hg)
    rw [hj] at h4
    have hV0 : 0 ≤ d.V.hi := (hfit.1.1.trans hfit.1.2).le
    have h5 : a.union ⊆ ball 0 d.V.hi := fun v hv => by rw [mem_ball, dist_zero_right]; exact (mem_base.1 (haV hv)).2
    have h6 := h4 fun h7 => by
      have := pocket_sub hV0 h5 hae.2.1 h7
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    -- the reading of the ray
    obtain ⟨h8, h9⟩ := k3 T t ht
    change N39_2Fin.rdr _ _ _ = _ at hY
    rw [N39_2Fin.rdr_eq fun _ => h8] at hY
    split_ifs at hY with h10
    have h11 := Option.some_injective _ hY
    have h12 : Y.union ⊆ Ray.rangeAt U w (decR (x.2 2)) := by
      rw [← h11, union_const]
      obtain ⟨N, hN⟩ := N30_5FinMov.cut_geo H.rg (h10.1 0)
      exact (hN N le_rfl).trans (N30_5FinMov.geo_range N)
    refine (h6.mono_left h12).mono_right ?_
    have h13 : closure D ⊆ a.pocket := hae.1
    rwa [show closure D = closedBall (0 : ℂ) 1 from closure_ball (0 : ℂ) one_ne_zero] at h13
  have h4 : Λ = gffLaw U (fun _ => c) ⊗ₘ Λ.condKernel := by rw [← hlaw.2]; exact (Λ.disintegrate Λ.condKernel).symm
  have : IsProbabilityMeasure (gffLaw U fun _ => c) := by
    rw [← hlaw.2]; exact (Measure.isProbabilityMeasure_map_iff hlaw.1).2 hP
  rw [h4] at h3
  filter_upwards [Measure.ae_ae_of_ae_compProd h3] with h h5
  exact h5.exists.choose_spec

/-- **A successful test keeps the ray out.** -/
theorem blk {U : Window} {θ : ℝ} (hb : Bornology.IsBounded (points U)) (hU : properMean U 0) {d : AnnularTrial} (hd : d.setup θ) {z : ℂ}
    (hz : z ∈ points U) {x : ℂ} {r : ℝ} (hr : 0 < r) (hzr : r * d.V.hi < ‖z - x‖) {W : Window} (hWU : W ≤ zoom x r U) (hWV : W ≤ d.V.base)
    {s : ℂ} (hs : s ∈ d.seeds) (n : ℤ) : ∀ᵐ h ∂gffLaw U 0, (s, tst d.observe W s (pw U x r (n * (sd 2).r) h)) ∈ d.geometric →
      ∀ K, Seen θ U z h K → Disjoint K (closedBall x r) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hw : (z - x) / r ∈ points (zoom x r U) := mem_zoom.2 (by rw [aff_inv hr]; exact hz)
  have hwV : d.V.hi < ‖(z - x) / r‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, lt_div_iff₀ hr, mul_comm]; exact hzr
  have h1 := blk0 (zoom_proper (x := x) hb hU hr (n * (sd 2).r)) hd hw hwV hWU hWV hs (Real.log r) fun t => zoom x r (cw t)
  obtain ⟨hm, hl⟩ := pull_gff (x := x) hb hr (n * (sd 2).r)
  rw [← hl] at h1
  have h2 : ∀ᵐ h ∂gffLaw U 0, ∀ (T : ℚ) (t : Finset (ℕ × ℕ)), insideCompactly (cw t) U → _ := ae_all_iff.2 fun T => ae_all_iff.2 fun t => by
    by_cases hW : insideCompactly (cw t) U
    · exact (scl (x := x) (z := z) hU hr n θ T t hW).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ hx => absurd hx hW
  filter_upwards [ae_of_ae_map hm.aemeasurable h1, h2] with h h3 h4 hg K ⟨T, t, ht, Y, hY, hK⟩
  obtain ⟨Y', h5, h6⟩ := h4 T t ht Y hY
  have h7 := h3 hg T t (zoom_le fun w hw => ht.2 (subset_closure hw)) Y' h5
  rw [disjoint_left] at h7 ⊢
  intro v hv hvb
  refine h7 (by rw [h6, hK]; exact ⟨v, hv, rfl⟩) ?_
  rw [mem_closedBall, dist_eq_norm] at hvb
  rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]
  exact hvb

end IGBlueprint.Lib.N39_4Fin
