import IGBlueprint.Lib.N72_7FinFljJor
import IGBlueprint.Lib.N72_7FinFlkDefs
import IGBlueprint.Lib.N23_1FinFold
import IGBlueprint.Lib.N21_3Kern

/-!
# Node 72.7, `InjStep`: at a landing the map of the cover is injective on the closed half-plane

Two real points with the same image `q` give a pocket `G` (`pocket`). No copy of the past is in `G`: if `q` is a copy of the tip, because `y` is visited first at `t` and only in
one copy; else by `Thru`, at times `v ↑ t`. So the boundary values between the two points are all `q`, which is impossible.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Flk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_zero radialCoverInv_bijOn radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen traceSet_disjoint tip_mem_traceSet continuous_coverTip)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_bij em_off)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)

variable {r : Radial}

theorem full_ne : (fullTurn : ℂ) ≠ 0 := by unfold fullTurn; push_cast; simp [Real.pi_ne_zero]

theorem tip_cv (t : ℝ≥0) : radialCoverTip r.W t = r.W 0 + 2 * π * cv r t := by
  have h : cv r t * fullTurn = radialCoverTip r.W t - r.W 0 := div_mul_cancel₀ _ full_ne
  unfold fullTurn at h; push_cast at h; linear_combination -h

theorem cv_of_tip {s t : ℝ≥0} {n : ℤ} (h : radialCoverTip r.W s = radialCoverTip r.W t + 2 * π * n) : cv r s = cv r t + n := by
  rw [tip_cv, tip_cv] at h
  have h2 : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine mul_left_cancel₀ h2 ?_
  linear_combination h

/-- Before the landing no copy of the path is at `y`. -/
theorem not_before (h : Nic r) {t : ℝ≥0} {y : ℝ} (hN : New r t y) {s : ℝ≥0} (hs : s < t) (n : ℤ) : cv r s ≠ y + n := fun e => by
  have h0 := h.apart t s y n hN.1 hN.2.1 e
  subst h0
  exact lt_irrefl _ (hN.2.2 s hs y (by simpa using e))

theorem exp_turn (W₀ w : ℂ) (m : ℤ) : Complex.exp (Complex.I * (W₀ + 2 * π * (w + m))) = Complex.exp (Complex.I * W₀) * Complex.exp (2 * π * Complex.I * w) := by
  rw [show Complex.I * (W₀ + 2 * π * (w + m)) = Complex.I * W₀ + 2 * π * Complex.I * w + m * (2 * π * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

theorem tip_nmem (h : Nic r) {s t : ℝ≥0} (hs : s ≤ t) (m : ℤ) : Complex.exp (Complex.I * (radialCoverTip r.W s + 2 * π * m)) ∉ radialDomain r.W t := fun hd => by
  rw [show Complex.I * (radialCoverTip r.W s + 2 * π * m) = Complex.I * radialCoverTip r.W s + m * (2 * π * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, radialCoverTip_exp h.gen.cont (h.gen.gen0 s)] at hd
  exact traceSet_disjoint (h.gen.gen0 t) (tip_mem_traceSet hs) hd

/-- **Before the landing the points near `y` are free.** -/
theorem free_near (h : Nic r) {t : ℝ≥0} {y : ℝ} (hN : New r t y) {s : ℝ≥0} (hs : s < t) :
    ∃ ε > 0, ∀ φ : ℝ, |φ - y| < ε → Free r s φ := by
  have hA := h.gen
  have hp : cis (r.W 0 + 2 * π * y) = r.tip t := by
    show _ = radialTip r.W t
    rw [← radialCoverTip_exp hA.cont (hA.gen0 t), tip_cv, hN.2.1, N23_1Fin.cis_eq_exp]; push_cast; rfl
  have h1 : r.tip t ∈ closure (r.dom s) := by
    refine closure_mono (N23_1.radialDomain_mono_of_generated (hA.gen0 s) (hA.gen0 t) hs.le) ?_
    exact frontier_subset_closure (N23_1.radialInv_circle_mem_frontier hA.cont (hA.gen0 t) (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)))
  have hK : IsClosed (r.trace s) := (isCompact_Icc.image hA.tip0).isClosed
  have h2 : r.tip t ∉ r.trace s := by
    rintro ⟨u, hu, e⟩
    have hu' : u < t := hu.2.trans_lt hs
    have e' : radialTip r.W u = radialTip r.W t := e
    rw [← radialCoverTip_exp hA.cont (hA.gen0 u), ← radialCoverTip_exp hA.cont (hA.gen0 t)] at e'
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq e'
    refine not_before h hN hu' n ?_
    rw [cv_of_tip hn, hN.2.1]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ h2
  have hD : r.dom s = connectedComponentIn (D \ r.trace s) 0 := (hA.gen0 s).2.2.2.2.2
  have h3 : ball (r.tip t) δ ∩ D ⊆ r.dom s := by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h1 _ isOpen_ball (mem_ball_self hδ)
    have hwD : w ∈ D := RadSew.radialDomain_subset_D hw'
    have h4 : IsPreconnected (ball (r.tip t) δ ∩ D) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have h5 := h4.subset_connectedComponentIn (F := D \ r.trace s) ⟨hw, hwD⟩ fun z hz => ⟨hz.2, hb hz.1⟩
    rw [hD] at hw' ⊢
    rwa [connectedComponentIn_eq hw']
  have hc : Continuous fun φ : ℝ => cis (r.W 0 + 2 * π * φ) := by unfold cis; fun_prop
  obtain ⟨ε, hε, he⟩ := Metric.continuous_iff.1 hc y δ hδ
  refine ⟨ε, hε, fun φ hφ => ⟨?_, ?_⟩⟩
  · have h6 := he φ (by rwa [Real.dist_eq])
    rw [hp] at h6
    have h7 : cis (r.W 0 + 2 * π * φ) ∈ closure D := RadSew.mem_closure_D_cis _
    refine closure_mono h3 (mem_closure_iff.2 fun U hU hφU => ?_)
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h7 _ (hU.inter isOpen_ball) ⟨hφU, h6⟩
    exact ⟨w, hw.1, hw.2, hw'⟩
  · have h6 := he φ (by rwa [Real.dist_eq])
    rw [hp] at h6
    exact hb h6

theorem free_rat (h : Nic r) {t : ℝ≥0} {y : ℝ} (hN : New r t y) {s : ℝ≥0} (hs : s < t) : ∃ φ : ℚ, (φ : ℝ) ∈ Ioo (-1 : ℝ) 0 ∧ Free r s φ := by
  obtain ⟨ε, hε, he⟩ := free_near h hN hs
  have hy := h.low t y hN.2.1
  obtain ⟨φ, h1, h2⟩ := exists_rat_btwn (show max (-1) (y - ε) < y from max_lt hy (by linarith))
  have h3 := (le_max_left _ _).trans_lt h1
  have h4 := (le_max_right _ _).trans_lt h1
  exact ⟨φ, ⟨h3, h2.trans hN.1⟩, he _ (by rw [abs_lt]; constructor <;> linarith)⟩

/-- **No copy of the past in the pocket.** -/
theorem past_off (h : Nic r) (hD : Dense r) {t : ℝ≥0} {y : ℝ} (hN : New r t y) {G : Set ℂ} {q : ℂ} (hGo : IsOpen G) (hGb : Bornology.IsBounded G)
    (hGH : ∀ z ∈ G, 0 < z.im) (hfr : ∀ w ∈ frontier G, w = q ∨ Complex.exp (Complex.I * w) ∈ radialDomain r.W t) (m : ℤ) {s : ℝ≥0} (hs : s ≤ t) :
    radialCoverTip r.W s + 2 * π * m ∉ G := by
  have hA := h.gen
  have hreal : ∀ x : ℝ, (r.W 0 + 2 * π * (x + m) : ℂ) ∉ G := fun x hx => by
    have := hGH _ hx
    rw [show (r.W 0 + 2 * π * (x + m) : ℂ) = ((r.W 0 + 2 * π * (x + m) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im] at this
    exact lt_irrefl _ this
  have hcop : ∀ u, radialCoverTip r.W u + 2 * π * m = r.W 0 + 2 * π * (cv r u + m) := fun u => by rw [tip_cv]; ring
  have htip : radialCoverTip r.W t + 2 * π * m ∉ G := by rw [hcop, hN.2.1]; exact hreal y
  rcases hs.eq_or_lt with rfl | hs
  · exact htip
  have hcc : Continuous fun u => radialCoverTip r.W u + 2 * π * m := (continuous_coverTip hA).add continuous_const
  by_cases hq : ∃ n : ℤ, q = radialCoverTip r.W t + 2 * π * n
  · obtain ⟨n, hn⟩ := hq
    intro hsG
    have hpre : IsPreconnected ((fun u => radialCoverTip r.W u + 2 * π * m) '' Iio t) := isPreconnected_Iio.image _ hcc.continuousOn
    have h0 : radialCoverTip r.W 0 + 2 * π * m ∉ G := by
      rw [radialCoverTip_zero hA.cont (hA.gen0 0)]
      have := hreal 0
      simpa using this
    obtain ⟨_, ⟨u, hu, rfl⟩, hf⟩ := N21_3.inter_frontier_nonempty_of_isPreconnected hpre ⟨s, hs, rfl⟩ hsG ⟨0, bot_le.trans_lt hs, rfl⟩ h0
    have hu : u < t := hu
    rcases hfr _ hf with e | e
    · refine not_before h hN hu (n - m) ?_
      rw [cv_of_tip (n := n - m) (t := t), hN.2.1]
      have e : radialCoverTip r.W u + 2 * π * m = q := e
      rw [hn] at e; push_cast; linear_combination e
    · exact tip_nmem h hu.le m e
  · have hcl : radialCoverTip r.W t + 2 * π * m ∉ closure G := fun hc => by
      rcases hfr _ ⟨hc, by rwa [hGo.interior_eq]⟩ with e | e
      · exact hq ⟨m, e.symm⟩
      · exact tip_nmem h le_rfl m e
    have hev : ∀ᶠ u in 𝓝 t, radialCoverTip r.W u + 2 * π * m ∉ closure G := hcc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hcl)
    obtain ⟨a, ha, hav⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hs).1 (mem_nhdsWithin_of_mem_nhds hev)
    obtain ⟨t', h1, h2⟩ := exists_between (max_lt ha hs)
    obtain ⟨φ, hφ, hf⟩ := free_rat h hN h2
    obtain ⟨v, hv, hT⟩ := hD φ hφ (max a s) t' h1 hf
    have hvt : v ≤ t := hv.2.le.trans h2.le
    have hvcl : radialCoverTip r.W v + 2 * π * m ∉ closure G := hav ⟨(le_max_left _ _).trans_lt hv.1, hvt⟩
    let A : ℂ → ℂ := fun w => r.W 0 + 2 * π * (w + m)
    have hAc : Continuous A := by fun_prop
    have h2p : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hAi : ∀ w, (A w - r.W 0) / (2 * π) - m = w := fun w => by simp only [A]; field_simp; ring
    have hbd : Bornology.IsBounded (A ⁻¹' G) := by
      refine (((LipschitzWith.isBounded_image (K := ‖((2 * π : ℂ))⁻¹‖₊) (f := fun z : ℂ => (z - r.W 0) / (2 * π) - m) ?_ hGb))).subset fun w hw => ⟨A w, hw, hAi w⟩
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [dist_eq_norm, dist_eq_norm, show (a - r.W 0) / (2 * π) - m - ((b - r.W 0) / (2 * π) - m) = (2 * π : ℂ)⁻¹ * (a - b) by ring, norm_mul]; rfl
    have hr := hT (A ⁻¹' G) ((q - r.W 0) / (2 * π) - m) (hGo.preimage hAc) hbd (fun w hw => ?_) (fun h0 => hreal 0 (by simpa [A] using h0))
      (fun hc => hvcl (by rw [hcop]; exact map_mem_closure (f := A) hAc hc fun z hz => hz)) s ((le_max_right _ _).trans hv.1.le)
    · rw [hcop]; exact hr
    · rcases hfr _ (hAc.frontier_preimage_subset _ hw) with e | e
      · left; rw [← e, hAi]
      · right
        have e' : Complex.exp (Complex.I * (r.W 0 + 2 * π * (w + m))) ∈ radialDomain r.W t := e
        rw [exp_turn, ← N23_1Fin.cis_eq_exp] at e'
        exact N23_1.radialDomain_mono_of_generated (hA.gen0 v) (hA.gen0 t) hvt e'

/-- Two real points have different images. -/
theorem real_ne (h : Nic r) (hD : Dense r) {t : ℝ≥0} {y : ℝ} (hN : New r t y) {a b : ℝ} (hab : a < b) : em r.W t a ≠ em r.W t b := fun he => by
  have hA := h.gen
  obtain ⟨G, hGo, hGb, hGH, hfr, hin⟩ := pocket hA hab he
  refine QuantumZipper.CA.Car.not_forall_eq_const_Ioo (em_diff (T := t) hA) (em_bij hA).injOn (fun _ _ => rfl) (em_cont hA) hab (em r.W t a) fun τ hτ => ?_
  have h1 := N23_1Fin.real_mem_liftSet hA.cont (hA.gen0 t) hA.tip0.continuousOn (r.W t + 2 * π * τ)
  have e1 : N23_1.radialCoverInv r.W t ((r.W t + 2 * π * τ : ℝ) : ℂ) = em r.W t τ := by unfold Lap.em; push_cast; rfl
  rw [e1] at h1
  have h2 : em r.W t τ ∉ G := by
    rcases h1 with h1 | ⟨s, hs, e⟩
    · intro h3; have := hGH _ h3; rw [N23_1Fin.exp_mem_circle_iff.1 h1] at this; exact lt_irrefl _ this
    · rw [← radialCoverTip_exp hA.cont (hA.gen0 s)] at e
      obtain ⟨m, hm⟩ := N23_1.deck_eq_of_cover_exp_eq e.symm
      rw [hm]; exact past_off h hD hN hGo hGb hGH hfr m hs.2
  rcases hfr _ ⟨hin τ hτ, by rwa [hGo.interior_eq]⟩ with e | e
  · exact e
  · exact (traceSet_disjoint (hA.gen0 t) h1 e).elim

/-- **Part 2 of `FlankStep`: at a landing the map of the cover is injective on the closed half-plane.** -/
theorem injStep : InjStep := by
  intro r h hD t y hN
  have hA := h.gen
  have hr : ∀ {z : ℂ}, 0 = z.im → z = (z.re : ℂ) := fun h => Complex.ext (by simp) (by simp [← h])
  intro z hz w hw e
  rcases (show 0 ≤ z.im from hz).eq_or_lt with hz0 | hz0 <;> rcases (show 0 ≤ w.im from hw).eq_or_lt with hw0 | hw0
  · rw [hr hz0, hr hw0] at e ⊢
    rcases lt_trichotomy z.re w.re with h1 | h1 | h1
    · exact (real_ne h hD hN h1 e).elim
    · rw [h1]
    · exact (real_ne h hD hN h1 e.symm).elim
  · rw [hr hz0] at e; exact (em_off hA hw0 _ e.symm).elim
  · rw [hr hw0] at e; exact (em_off hA hz0 _ e).elim
  · exact (em_bij hA).injOn hz0 hw0 e

end IGBlueprint.Lib.N72_7Fin.Flk
