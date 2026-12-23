import IGBlueprint.Lib.N49_5FinOcc
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N60_1FinScrDet

/-!
# Node 49.5: the late bands and paths converge

`mv_unif`: `mv u (v n)` is uniformly close to the identity off the target. `bank_lim`, `path_lim`: the walks and the paths converge in `fd`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N62_7Fin (up)
open IGBlueprint.Lib.N59_2Fin (ex)
open IGBlueprint.Lib.N57_2Fin (of_rim rim_of prec_trans)

local notation "I" => unitInterval

/-- The distance from one change of clock. -/
theorem fd_clock {c d : Curve} {r : ℝ → ℝ} {ε : ℝ} (hm : StrictMonoOn r (Icc 0 1)) (hc : ContinuousOn r (Icc 0 1)) (h0 : r 0 = 0) (h1 : r 1 = 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, sdist (c.run t) (d.run (r t)) ≤ ε) : c.fd d ≤ ε := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨h0 ▸ hm.monotoneOn m0 ht ht.1, h1 ▸ hm.monotoneOn ht m1 ht.2⟩
  let e₀ : I → I := fun t => ⟨r t, hI t t.2⟩
  have hs : StrictMono e₀ := fun a b hab => hm a.2 b.2 hab
  have hsur : Function.Surjective e₀ := fun y => by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc (show (y : ℝ) ∈ Icc (r 0) (r 1) by rw [h0, h1]; exact y.2)
    exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  let e := StrictMono.orderIsoOfSurjective e₀ hs hsur
  have hfd : c.fd d = matchCost c.rep d.rep := by
    conv_lhs => rw [← N17_2Chart.ofRaw_rep c, ← N17_2Chart.ofRaw_rep d]
    exact CurveBorel.fd_ofRaw _ _
  rw [hfd]
  refine IGBlueprint.Lib.matchCost_le c.rep d.rep e ε fun t => ?_
  have h2 := h t t.2
  rwa [N17_2Chart.run_coe c t, show d.run (r t) = d.rep (e t) from N17_2Chart.run_coe d (e₀ t)] at h2

/-- Two clocks one after the other. -/
theorem fd_glue {c d : Curve} {r₁ r₂ : ℝ → ℝ} {a ε : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hm : StrictMonoOn r₁ (Icc 0 a)) (hm' : StrictMonoOn r₂ (Icc a 1))
    (hc : ContinuousOn r₁ (Icc 0 a)) (hc' : ContinuousOn r₂ (Icc a 1)) (h0 : r₁ 0 = 0) (h1 : r₂ 1 = 1) (he : r₁ a = r₂ a)
    (h : ∀ t ∈ Icc 0 a, sdist (c.run t) (d.run (r₁ t)) ≤ ε) (h' : ∀ t ∈ Icc a 1, sdist (c.run t) (d.run (r₂ t)) ≤ ε) : c.fd d ≤ ε := by
  set r : ℝ → ℝ := fun t => if t ≤ a then r₁ t else r₂ t with hr
  have r1 : ∀ t ≤ a, r t = r₁ t := fun t ht => ite_eq_left ht
  have r2 : ∀ t, a ≤ t → r t = r₂ t := fun t ht => by
    rcases ht.eq_or_lt with e | e
    · rw [← e, r1 a le_rfl, he]
    · exact ite_eq_right (not_le.2 e)
  have hu : Icc (0 : ℝ) 1 = Icc 0 a ∪ Icc a 1 := (Icc_union_Icc_eq_Icc ha.1 ha.2).symm
  have g1 : StrictMonoOn r (Icc 0 a) := hm.congr fun t ht => (r1 t ht.2).symm
  have g2 : StrictMonoOn r (Icc a 1) := hm'.congr fun t ht => (r2 t ht.1).symm
  have k1 : ContinuousOn r (Icc 0 a) := hc.congr fun t ht => r1 t ht.2
  have k2 : ContinuousOn r (Icc a 1) := hc'.congr fun t ht => r2 t ht.1
  refine fd_clock (r := r) ?_ ?_ ((r1 0 ha.1).trans h0) ((r2 1 ha.2).trans h1) fun t ht => ?_
  · rw [hu]; exact g1.union g2 (isGreatest_Icc ha.1) (isLeast_Icc ha.2)
  · rw [hu]; exact k1.union_of_isClosed k2 isClosed_Icc isClosed_Icc
  · rcases le_total t a with h2 | h2
    · rw [r1 t h2]; exact h t ⟨ht.1, h2⟩
    · rw [r2 t h2]; exact h' t ⟨h2, ht.2⟩

theorem sdist_add (z w : ℂ) : sdist (pt z) (pt w) ≤ π * ‖z - w‖ := by
  rw [N1_2.sdist_pt_pt]
  have h1 : 1 ≤ N1_2.gf z * N1_2.gf w := by
    have : ∀ z, 1 ≤ N1_2.gf z := fun z => Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖z‖])
    nlinarith [this z, this w]
  have h2 : ‖z - w‖ / (N1_2.gf z * N1_2.gf w) ≤ ‖z - w‖ := div_le_self (norm_nonneg _) h1
  have h3 : ∀ x : ℝ, 0 ≤ x → 2 * Real.arcsin x ≤ π * x := fun x hx => by
    rcases le_total x 1 with h | h
    · have h4 := Real.mul_le_sin (Real.arcsin_nonneg.2 hx) (Real.arcsin_le_pi_div_two x)
      rw [Real.sin_arcsin (by linarith) h] at h4
      have hp := Real.pi_pos
      have : 2 * Real.arcsin x = π * (2 / π * Real.arcsin x) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left h4 hp.le
    · have := Real.arcsin_le_pi_div_two x
      nlinarith [Real.pi_pos]
  exact (h3 _ (div_nonneg (norm_nonneg _) (by linarith))).trans (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le)

/-- **`mv` is uniformly close to the identity.** -/
theorem mv_unif {u : ℂ} {v : ℕ → ℂ} (hu : u ∈ H) (hv : Tendsto v atTop (𝓝 u)) {η ε : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Reg η, sdist x (mv u (v n) x) ≤ ε := by
  have hi := dual_im hu
  have h2 := inv_tendsto hu hv
  have h3 : Tendsto (fun n => π * (3 / 2 * (3 * ‖(-u⁻¹) - (-(v n)⁻¹)‖ / (η * (-u⁻¹).im)))) atTop (𝓝 0) := by
    have : Tendsto (fun n => ‖(-u⁻¹) - (-(v n)⁻¹)‖) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := -u⁻¹)).sub h2
      rw [sub_self] at this
      simpa using this.norm
    have h4 := (((this.const_mul 3).div_const (η * (-u⁻¹).im)).const_mul (3 / 2)).const_mul π
    simpa using h4
  filter_upwards [near_ev hu hv hη h1, h3.eventually (gt_mem_nhds hε)] with n ⟨hN, _⟩ hn x hx
  obtain ⟨r1, r2⟩ := rat_near hu hx.2.2 (norm_ex_le hx.1 hx.2.1) hN
  set ρ := rat u (v n) (ex x) with hρ
  have h5 : ‖Complex.log ρ‖ ≤ 3 / 2 * ‖ρ - 1‖ := by
    have := Complex.norm_log_one_add_half_le_self (z := ρ - 1) (by linarith)
    rwa [add_sub_cancel] at this
  have h7 : sdist x (mv u (v n) x) = sdist (up (lg x)) (up (lg x + Complex.log ρ)) := by rw [up_lg hx.2.1, mv_def hx.2.1]
  rw [h7]
  unfold up
  rw [N6_3.iso_exchange]
  refine (sdist_add _ _).trans (le_trans ?_ hn.le)
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  have h6 : ‖-Complex.I * lg x - -Complex.I * (lg x + Complex.log ρ)‖ = ‖Complex.log ρ‖ := by
    rw [← mul_sub, sub_add_cancel_left, norm_mul, norm_neg, norm_neg, Complex.norm_I, one_mul]
  rw [h6]
  exact h5.trans (mul_le_mul_of_nonneg_left r1 (by norm_num))

/-- Points of small size are close to each other. -/
theorem small_close {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0, ∀ x ∈ closure half, ∀ y ∈ closure half, siz x ≤ κ → siz y ≤ κ → sdist x y ≤ ε := by
  obtain ⟨κ, hκ, h⟩ := siz_seed (N60_1Fin.sBall_nhds (x := pt 0) (half_pos hε))
  refine ⟨κ, hκ, fun x hx y hy h1 h2 => ?_⟩
  have a : sdist (pt 0) x < ε / 2 := h x hx h1
  have b : sdist (pt 0) y < ε / 2 := h y hy h2
  have := CurveBorel.sdist_triangle x (pt 0) y
  rw [N1_2.sdist_comm x (pt 0)] at this
  linarith

namespace Seq

variable {u : ℂ} {v : ℕ → ℂ} {Z : BankPair} {X : Curve} {B : ℕ → BankPair} {X' : ℕ → Curve} (h : Seq u v Z X B X')
include h

theorem mem_z (s : Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (Z s).run t ∈ closure half := by
  rcases ht.1.eq_or_lt with e | e
  · rw [← e, show (Z s).run 0 = pt 0 from h.start s]; exact N17_2Chart.pt_zero_mem
  · rcases ht.2.eq_or_lt with e' | e'
    · rw [e', show (Z s).run 1 = pole from h.finish s]; exact N17_2Chart.pole_mem
    · obtain ⟨η, -, -, h1, -⟩ := h.far s t ⟨e, e'⟩
      exact (h1 t ⟨le_rfl, ht.2⟩).1

theorem mem_b (n : ℕ) (s : Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (B n s).run t ∈ closure half := (h.bd n).sub (walk_closed s ⟨t, ht, rfl⟩)

/-- Before a common time the late walks are small. -/
theorem early_b (s : Side) {κ : ℝ} (hκ : 0 < κ) : ∃ a ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Icc 0 a, siz ((Z s).run t) ≤ κ) ∧
    ∀ b ∈ Ioo (0 : ℝ) a, ∀ᶠ n in atTop, ∀ r : ℝ → ℝ, Fol (mv u (v n)) (Z s) (B n s) r b 1 → r 1 = 1 → ∀ ρ ∈ Icc 0 (r b), siz ((B n s).run ρ) ≤ κ := by
  obtain ⟨a, ha, h1, h2⟩ := h.near s _ hκ
  refine ⟨a, ha, h1, fun b hb => h2.mono fun n hn r hr hr1 ρ hρ => ?_⟩
  have hbm : b ∈ Icc b 1 := ⟨le_rfl, (hb.2.trans ha.2).le⟩
  have hρ1 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1, hρ.2.trans (hr.maps b hbm).2⟩
  refine (hn ρ hρ1).resolve_right fun ⟨t, ht, e⟩ => ?_
  have htm : t ∈ Icc b 1 := ⟨hb.2.le.trans ht.1, ht.2⟩
  have h3 : ρ = r t := ((h.bd n).ord.1 s).1 hρ1 (hr.maps t htm) (e.trans (hr.run t htm).symm)
  have h4 := hr.mono hbm htm (hb.2.trans_le ht.1)
  rw [← h3] at h4; exact absurd h4 (not_lt.2 hρ.2)

/-- **The late walks converge.** -/
theorem bank_lim (s : Side) : Tendsto (fun n => (B n s).fd (Z s)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  suffices hs : ∀ᶠ n in atTop, (Z s).fd (B n s) ≤ ε / 2 by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (IGBlueprint.Lib.fd_nonneg _ _), IGBlueprint.Lib.fd_comm]
    linarith [hN n hn.le]
  obtain ⟨κ, hκ, hcl⟩ := small_close (half_pos hε)
  obtain ⟨a, ha, h1, h2⟩ := h.early_b s hκ
  have hb : a / 2 ∈ Ioo (0 : ℝ) a := ⟨half_pos ha.1, half_lt_self ha.1⟩
  have hb1 : a / 2 ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, hb.2.trans ha.2⟩
  obtain ⟨η, hη, hη1, hr, h3⟩ := h.far s _ hb1
  filter_upwards [h2 _ hb, h3, mv_unif h.hu h.lim hη hη1 (half_pos hε)] with n h4 ⟨_, _, r, h5, h6, h7⟩ h8
  have h4 := h4 r h5 h6
  have hm : a / 2 ∈ Icc (a / 2) 1 := ⟨le_rfl, hb1.2.le⟩
  have hlin : ∀ t ∈ Icc 0 (a / 2), t / (a / 2) * r (a / 2) ∈ Icc 0 (r (a / 2)) := fun t ht =>
    ⟨mul_nonneg (div_nonneg ht.1 hb.1.le) h7.le, mul_le_of_le_one_left h7.le ((div_le_one hb.1).2 ht.2)⟩
  refine fd_glue (r₁ := fun t => t / (a / 2) * r (a / 2)) (r₂ := r) ⟨hb1.1.le, hb1.2.le⟩ (fun x _ y _ hxy =>
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hxy hb.1) h7) h5.mono (by fun_prop) h5.cont (by simp) h6 (by rw [div_self hb.1.ne', one_mul]) ?_ ?_
  · intro t ht
    have h9 := hlin t ht
    exact hcl _ (h.mem_z s ⟨ht.1, ht.2.trans hb1.2.le⟩) _ (h.mem_b n s ⟨h9.1, h9.2.trans (h5.maps _ hm).2⟩) (h1 t ⟨ht.1, ht.2.trans hb.2.le⟩) (h4 _ h9)
  · intro t ht
    rw [h5.run t ht]; exact h8 _ (hr t ht)

/-- **Behind a contact near the target the late paths are small.** -/
theorem late_tail (hF : Fof Z X) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) : ∃ c ∈ Z.contacts, c ≠ pt 0 ∧ c ≠ pole ∧ c ∈ X.trace ∧ (∀ t ∈ Icc (X.firstTime {c}) 1, siz (X.run t) ≤ κ₀) ∧
    ∀ᶠ n in atTop, ∀ t ∈ Icc ((X' n).firstTime {mv u (v n) c}) 1, siz ((X' n).run t) ≤ κ₀ := by
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ > 0, κ < 1 ∧ κ ≤ κ₀ := ⟨min κ₀ (1 / 2), lt_min hκ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num), min_le_left _ _⟩
  choose a ha _ hev using fun s => h.early_b s hκ
  obtain ⟨t₁, ht₁, hX⟩ := h.up.small hκ₀
  obtain ⟨c, hc, c0, c1, hct, hcX, hcv⟩ := h.front hF (ε := min (1 - t₁) (min (a .left) (a .right))) (lt_min (by linarith [ht₁.2]) (lt_min (ha _).1 (ha _).1))
  have hca : ∀ s, (Z s).firstTime {c} < a s := by
    rintro (_ | _)
    · exact (hct _).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact (hct _).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, hc, c0, c1, hcv, fun t ht => hX t ⟨?_, ht.2⟩, ?_⟩
  · have := min_le_left (1 - t₁) (min (a .left) (a .right)); linarith [ht.1]
  obtain ⟨μ, hμ, hμ1, hL⟩ := h.late_c hc c0 c1
  filter_upwards [hL, hev .left _ ⟨h.time_pos hc.1 c0, hca _⟩, hev .right _ ⟨h.time_pos hc.2 c0, hca _⟩] with n L e1 e2
  set c' := mv u (v n) c with hc'
  have hO := pre_of_ordered (h.bd n).ord
  have T := two_of hO
  have hb : ∀ s w, (B n s).precedes w c' → siz w ≤ κ := fun s w hw => by
    obtain ⟨r, r1, r2, r3⟩ := L.walk s
    rw [← first_run hw.1]
    have h1 : (B n s).firstTime {w} ∈ Icc 0 (r ((Z s).firstTime {c})) := ⟨(first_mem _ _).1, by rw [r3]; exact hw.2.2⟩
    cases s; exacts [e1 r r1 r2 _ h1, e2 r r1 r2 _ h1]
  have hcv' : c' ∈ (X' n).trace := rim_trace hO (Or.inl L.mem.1)
  intro t ht
  refine le_trans ?_ hκ2
  have htI : t ∈ I := ⟨(first_mem _ _).1.trans ht.1, ht.2⟩
  have hc'κ : siz c' ≤ κ := hb .left _ ⟨L.mem.1, L.mem.1, le_rfl⟩
  rcases ht.1.eq_or_lt with e | hlt
  · rw [← e, first_run hcv']; exact hc'κ
  set w := (X' n).run t with hw
  by_cases hwc : w ∈ (B n).contacts
  · have h1 : (X' n).firstTime {w} = t := by
      obtain ⟨y, hy⟩ := encard_eq_one.1 (hO.once w hwc)
      have m1 : t ∈ (X' n).times w := ⟨htI, rfl⟩
      have m2 : (X' n).firstTime {w} ∈ (X' n).times w := ⟨first_mem _ _, first_run ⟨t, htI, rfl⟩⟩
      rw [hy] at m1 m2
      rw [mem_singleton_iff.1 m1, mem_singleton_iff.1 m2]
    refine hb .left w ((hO.back .left).2 w hwc.1 c' L.mem.1 |>.2 ⟨hcv', ⟨t, htI, rfl⟩, by rw [h1]; exact hlt.le⟩)
  · obtain ⟨C, ⟨hC, hwC, hint⟩, -⟩ := hO.inside w ⟨⟨t, htI, rfl⟩, hwc⟩
    have h1 : t ∈ C.interval (X' n) := hint ⟨htI, rfl⟩
    rcases time_dich hO L.mem hC with h2 | h2
    · exact absurd (h1.2.trans h2.2) (not_le.2 hlt)
    · refine dom_le (N57_2Fin.disk_open hC) ((h.bd n).disk C hC) hκ hκ1 (fun x hx => ?_) w hwC
      rcases front_cases hC hx with rfl | rfl | ⟨s, h3⟩
      · exact hb .left _ (prec_trans (hC.2.2.1 _) (h2.1 _))
      · exact hb .left _ (h2.1 _)
      · exact hb s _ (prec_trans ((mem_arc ((h.bd n).ord.1 s).1 (hC.2.2.1 s)).1 (open_sub _ h3)).2 (h2.1 s))

/-- **The late paths converge.** -/
theorem path_lim (hF : Fof Z X) : Tendsto (fun n => (X' n).fd X) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  suffices hs : ∀ᶠ n in atTop, X.fd (X' n) ≤ ε / 2 by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (IGBlueprint.Lib.fd_nonneg _ _), IGBlueprint.Lib.fd_comm]
    linarith [hN n hn.le]
  obtain ⟨κ, hκ, hcl⟩ := small_close (half_pos hε)
  obtain ⟨c, hc, c0, c1, hcv, h1, h2⟩ := h.late_tail hF hκ
  set a := X.firstTime {c} with ha
  have ha0 : 0 < a := lt_of_le_of_ne (first_mem _ _).1 fun e => c1 (by rw [← first_run hcv, ← ha, ← e]; exact h.up.start)
  have ha1 : a < 1 := lt_of_le_of_ne (first_mem _ _).2 fun e => c0 (by rw [← first_run hcv, ← ha, e]; exact h.up.finish)
  obtain ⟨η, hη, hη1, hr, h3⟩ := follow h.up h.ups h.lim h.split ⟨ha0, ha1⟩
  obtain ⟨μ, -, -, h5⟩ := h.late_c hc c0 c1
  filter_upwards [h2, h3, h5, mv_unif h.hu h.lim hη hη1 (half_pos hε)] with n h2 ⟨_, _, r, hrF, hr0, hrlt⟩ L h8
  have hm : a ∈ Icc 0 a := ⟨ha0.le, le_rfl⟩
  have hra : r a = (X' n).firstTime {mv u (v n) c} := by
    have e := hrF.run a hm
    rw [ha, first_run hcv] at e
    obtain ⟨y, hy⟩ := encard_eq_one.1 ((pre_of_ordered (h.bd n).ord).once _ L.mem)
    have m1 : r a ∈ (X' n).times (mv u (v n) c) := ⟨hrF.maps a hm, e⟩
    have m2 : (X' n).firstTime {mv u (v n) c} ∈ (X' n).times (mv u (v n) c) := ⟨first_mem _ _, first_run ⟨_, hrF.maps a hm, e⟩⟩
    rw [hy] at m1 m2
    rw [mem_singleton_iff.1 m1, mem_singleton_iff.1 m2]
  have ha1' : 0 < 1 - a := by linarith
  have hr1' : 0 < 1 - r a := by linarith
  have hlin : ∀ t ∈ Icc a 1, r a + (t - a) / (1 - a) * (1 - r a) ∈ Icc (r a) 1 := fun t ht => by
    have g1 : 0 ≤ (t - a) / (1 - a) := div_nonneg (by linarith [ht.1]) ha1'.le
    have g2 : (t - a) / (1 - a) ≤ 1 := (div_le_one ha1').2 (by linarith [ht.2])
    constructor <;> nlinarith
  refine fd_glue (r₁ := r) (r₂ := fun t => r a + (t - a) / (1 - a) * (1 - r a)) ⟨ha0.le, ha1.le⟩ hrF.mono (fun x _ y _ hxy => ?_) hrF.cont (by fun_prop) hr0
    (by show r a + (1 - a) / (1 - a) * (1 - r a) = 1; rw [div_self ha1'.ne']; ring) (by simp) ?_ ?_
  · have : (x - a) / (1 - a) < (y - a) / (1 - a) := div_lt_div_of_pos_right (by linarith) ha1'
    show r a + _ < r a + _
    nlinarith
  · intro t ht
    rw [hrF.run t ht]; exact h8 _ (hr t ht)
  · intro t ht
    have h9 := hlin t ht
    exact hcl _ (h.up.mem ⟨ha0.le.trans ht.1, ht.2⟩) _ ((h.ups n).mem ⟨(hrF.maps a hm).1.trans h9.1, h9.2⟩) (h1 t ht) (h2 _ ⟨by rw [← hra]; exact h9.1, h9.2⟩)

end Seq

end IGBlueprint.Lib.N49_5Fin
