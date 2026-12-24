import IGBlueprint.Lib.N49_5FinLog

/-!
# Node 49.5: the lift of an arm

One side. `A` is the arm at `u`, from `-u⁻¹` to infinity; `B n` is the bank for the label `v n`. The image of `B n` below agrees with `A`
off a small ball about `u` (`Side`). `lift_side`: the lift `F` of `A` to the cover at `u`, and its comparison with `B n` by `mv u (v n)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up bb bb_pt bb_pole bb_inj bb_cont bb_norm_lt bb_norm_real bb_seed bb_eq_zero up_ne up_inj up_cont ex_up dual_seed)
open IGBlueprint.Lib.N59_2Fin (ex wc wc_pole continuousAt_wc)
open IGBlueprint.Lib.N60_2Fin (up_closure)
open IGBlueprint.Lib.N49_3Fin (lift_const)

local notation "I" => unitInterval

variable {u : ℂ} {v : ℕ → ℂ} {ε : ℕ → ℝ} {A : Curve} {B : ℕ → Curve}

/-- What is known of one side. -/
structure Side1 (u : ℂ) (v : ℕ → ℂ) (ε : ℕ → ℝ) (A : Curve) (B : ℕ → Curve) : Prop where
  hu : u ∈ H
  hv : ∀ n, v n ∈ H
  lim : Tendsto v atTop (𝓝 u)
  eps : Tendsto ε atTop (𝓝 0)
  start : A.start = pt (-u⁻¹)
  finish : A.finish = pole
  simple : ∀ n, (B n).Simple
  startB : ∀ n, (B n).start = pt 0
  finishB : ∀ n, (B n).finish = pole
  subB : ∀ n, (B n).trace ⊆ closure half
  contB : ∀ n, ContinuousOn (coverOut (v n)) (B n).trace
  miss : ∀ n, ∀ r ∈ Ioc (0 : ℝ) 1, coverOut (v n) ((B n).run r) ≠ pt (-u⁻¹)
  merge : ∀ᶠ n in atTop, ∃ p ∈ Ioo (0 : ℝ) 1, ∃ q ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Icc 0 p, exchange (A.run t) ∈ pt '' ball u (ε n)) ∧
    (∀ t ∈ Icc 0 q, exchange (((B n).map (coverOut (v n))).run t) ∈ pt '' ball u (ε n)) ∧
      A.part p 1 = ((B n).map (coverOut (v n))).part q 1

theorem bb_norm_le {z : ℂ} (hz : z ∈ H) {q : Sph} (hq : q ∈ closure half) : ‖bb z q‖ ≤ 1 := by
  rcases N5_2Fin.closure_half_cases' hq with ⟨w, hw, e⟩ | e | ⟨t, e⟩
  · rw [← e]; exact (bb_norm_lt hz hw).le
  · rw [e]; show ‖bb _ pole‖ ≤ 1; rw [bb_pole]; simp
  · rw [e]; exact (bb_norm_real hz t).le

theorem lg_at {x : Sph} (hx : x ≠ pt 0) : ContinuousAt lg x := continuousAt_const.mul (continuousAt_wc hx)

theorem lg_pole : lg pole = 0 := by unfold lg; rw [wc_pole, mul_zero]

namespace Side1

variable (h : Side1 u v ε A B)
include h

theorem runB_ne (n : ℕ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : (B n).run r ≠ pt 0 := fun e => by
  have := h.simple n ⟨hr.1.le, hr.2⟩ (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩) (e.trans (h.startB n).symm)
  exact hr.1.ne' this

theorem runB_mem (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (B n).run r ∈ closure half := h.subB n ⟨r, hr, rfl⟩

/-- The projection of a bank is constant on no interval. -/
theorem moves (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Icc a b, coverOut (v n) ((B n).run c) ≠ coverOut (v n) ((B n).run a) := by
  by_contra hn
  push Not at hn
  set a' := (a + b) / 2 with ha'
  have h1 : a < a' ∧ a' < b := ⟨by linarith, by linarith⟩
  have hm : ∀ s ∈ Icc 0 (b - a'), a' + s ∈ Ioc (0 : ℝ) 1 ∧ a' + s ∈ Icc a b := fun s hs =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
  have hc : ContinuousOn (fun s => lg ((B n).run (a' + s))) (Icc 0 (b - a')) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (h.runB_ne n (hm s hs).1))
      ((N17_2Window.continuous_run (B n)).comp (by fun_prop)).continuousWithinAt
  have hp : (0 : ℝ) ≤ b - a' := by linarith
  have h2 := lift_const (θ := fun s => lg ((B n).run (a' + s))) (θ' := fun _ => lg ((B n).run a')) hp hc continuousOn_const
    (fun s hs => by
      rw [exp_lg, exp_lg, ex_bb (h.hv n) (h.runB_ne n (hm s hs).1), ex_bb (h.hv n) (h.runB_ne n ⟨by linarith, by linarith⟩),
        hn _ (hm s hs).2, hn a' ⟨h1.1.le, h1.2.le⟩]) (t := b - a') ⟨hp, le_rfl⟩
  simp only [add_sub_cancel, add_zero, sub_self] at h2
  have h3 := sub_eq_zero.1 h2
  have h4 : (B n).run a' = (B n).run b := by
    rw [← up_lg (h.runB_ne n (r := a') ⟨by linarith, by linarith⟩), h3, up_lg (h.runB_ne n ⟨by linarith, hb⟩)]
  exact h1.2.ne (h.simple n ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ h4)

/-- **The change of clock between the arm and the bank.** -/
theorem tail (n : ℕ) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) (he : A.part p 1 = ((B n).map (coverOut (v n))).part q 1) :
    ∃ r : ℝ → ℝ, StrictMonoOn r (Icc p 1) ∧ ContinuousOn r (Icc p 1) ∧ (∀ t ∈ Icc p 1, r t ∈ Ioc (0 : ℝ) 1) ∧ r 1 = 1 ∧
      (∀ t ∈ Icc p 1, coverOut (v n) ((B n).run (r t)) = A.run t) ∧
      ∀ ρ ∈ Icc 0 (r p), ∃ y ∈ Icc 0 q, coverOut (v n) ((B n).run ρ) = ((B n).map (coverOut (v n))).run y := by
  set Y := (B n).map (coverOut (v n)) with hY
  have hF : ContinuousOn (coverOut (v n) ∘ (B n).run) (Icc 0 1) :=
    (h.contB n).comp (N17_2Window.continuous_run _).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hF
  have hψs := hψ.strict fun a b ha hab hb => h.moves n ha hab hb
  have hYr : ∀ t ∈ Icc (0 : ℝ) 1, Y.run (ψ t) = coverOut (v n) ((B n).run t) := hψ.run
  have hpole : ∀ w ∈ H, coverOut w pole = pole := fun w hw => by
    exact N59_2Fin.coverOut_of_eq (x := pole) hw (OnePoint.infty_ne_coe 0) N59_2Fin.ex_pole
  have hY1 : Y.finish = pole := by
    have : Y.run (ψ 1) = _ := hYr 1 ⟨zero_le_one, le_rfl⟩
    rw [hψ.toClk.one] at this
    exact this.trans (by rw [show (B n).run 1 = pole from h.finishB n]; exact hpole _ (h.hv n))
  have hY0 : Y.start = pt (-(v n)⁻¹) := by
    have : Y.run (ψ 0) = _ := hYr 0 ⟨le_rfl, zero_le_one⟩
    rw [hψ.toClk.zero] at this
    refine this.trans ?_
    rw [show (B n).run 0 = pt 0 from h.startB n]
    have h0 := N62_7Fin.cover_zero (dual_seed (h.hv n)).1
    rwa [(dual_seed (h.hv n)).2] at h0
  have hYn : Y.start ≠ Y.finish := by rw [hY0, hY1]; exact OnePoint.coe_ne_infty _
  have hAn : A.start ≠ A.finish := by rw [h.start, h.finish]; exact OnePoint.coe_ne_infty _
  obtain ⟨g, hg, hg0, hg1⟩ := fol_part hAn hp.1.le hp.2 le_rfl
  obtain ⟨k, hk, hk0, hk1⟩ := fol_part hYn hq.1.le hq.2 le_rfl
  obtain ⟨k', hk', -, hk0', hk1'⟩ := hk.symm hq.2.le (Ψ := id) fun _ _ => rfl
  rw [hk0] at hk' hk0'
  rw [hk1] at hk' hk1'
  obtain ⟨ψ', c1, c2, c3, c4⟩ := inv_clock zero_le_one hψs hψ.toClk.cont
  rw [hψ.toClk.zero, hψ.toClk.one] at c1 c2 c4
  have hk'm : ∀ x ∈ Icc (0 : ℝ) 1, k' x ∈ Icc q 1 := fun x hx =>
    ⟨hk0' ▸ hk'.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1, hk1' ▸ hk'.mono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
  have hq1 : Icc q 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hq.1.le le_rfl
  have hm : ∀ t ∈ Icc p 1, k' (g t) ∈ Icc q 1 := fun t ht => hk'm _ (hg.maps t ht)
  have hrm : ∀ t ∈ Icc p 1, ψ' (k' (g t)) ∈ Ioc (0 : ℝ) 1 := fun t ht => by
    have h1 := c4 _ (hq1 (hm t ht))
    refine ⟨lt_of_le_of_ne h1.1.1 fun e => ?_, h1.1.2⟩
    have h2 := h1.2
    rw [← e, hψ.toClk.zero] at h2
    have := (hm t ht).1; rw [← h2] at this; exact absurd hq.1 (not_lt.2 this)
  refine ⟨fun t => ψ' (k' (g t)), fun a ha b hb hab => c1 (hq1 (hm a ha)) (hq1 (hm b hb)) (hk'.mono (hg.maps a ha) (hg.maps b hb) (hg.mono ha hb hab)),
    c2.comp (hk'.cont.comp hg.cont hg.maps) fun t ht => hq1 (hm t ht), hrm, ?_, fun t ht => ?_, fun ρ hρ => ?_⟩
  · show ψ' (k' (g 1)) = 1
    rw [hg1, hk1']
    have := c3 1 ⟨zero_le_one, le_rfl⟩
    rwa [hψ.toClk.one] at this
  · have h1 := c4 _ (hq1 (hm t ht))
    rw [← hYr _ h1.1, h1.2]
    have h2 := hk'.run _ (hg.maps t ht)
    refine h2.trans ?_
    show (Y.part q 1).run (g t) = _
    rw [← he]; exact hg.run t ht
  · have hpm : p ∈ Icc p 1 := ⟨le_rfl, hp.2.le⟩
    have hρ1 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1, hρ.2.trans (hrm p hpm).2⟩
    refine ⟨ψ ρ, ⟨(hψ.maps hρ1).1, ?_⟩, (hYr ρ hρ1).symm⟩
    have h1 := hψs.monotoneOn hρ1 ⟨(hrm p hpm).1.le, (hrm p hpm).2⟩ hρ.2
    have h2 := (c4 _ (hq1 (hm p hpm))).2
    rw [h2, hg0, hk0'] at h1; exact h1

/-- The merging points tend to the start. -/
theorem early {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : ∀ᶠ n in atTop, ∀ p, (∀ s ∈ Icc 0 p, exchange (A.run s) ∈ pt '' ball u (ε n)) → p < t := by
  have hAn : A.start ≠ A.finish := by rw [h.start, h.finish]; exact OnePoint.coe_ne_infty _
  obtain ⟨r, hr, hne⟩ := run_moves hAn (a := 0) (b := t / 2) le_rfl (half_pos ht.1) (by linarith [ht.2, ht.1])
  have hu0 : -u⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (N59_2Fin.ne_zero_of_H h.hu))
  have h1 : exchange (A.run r) ≠ pt u := fun e => hne (by
    rw [show A.run 0 = pt (-u⁻¹) from h.start, ← N3_2.exchange_exchange (A.run r), e, N59_2Fin.exchange_of_ne (N59_2Fin.ne_zero_of_H h.hu)])
  have h2 : ∀ᶠ n in atTop, exchange (A.run r) ∉ pt '' ball u (ε n) := by
    generalize exchange (A.run r) = q at h1
    induction q using OnePoint.rec with
    | infty => exact Eventually.of_forall fun n ⟨w, _, e⟩ => OnePoint.coe_ne_infty _ e
    | coe w =>
      have h3 : 0 < dist w u := dist_pos.2 fun e => h1 (congrArg pt e)
      filter_upwards [h.eps.eventually (gt_mem_nhds h3)] with n hn
      rintro ⟨w', hw', e⟩
      obtain rfl : w' = w := OnePoint.coe_injective e
      exact absurd hw' (not_lt.2 (le_of_lt hn))
  filter_upwards [h2] with n hn p hp
  by_contra hc
  exact hn (hp r ⟨hr.1, by linarith [hr.2, not_lt.1 hc, ht.1]⟩)

/-- The arm stays in the closed half-plane and does not return to its start. -/
theorem armA {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : A.run t ∈ closure half ∧ A.run t ≠ pt (-u⁻¹) := by
  obtain ⟨n, ⟨p, hp, q, hq, h1, -, h3⟩, h4⟩ := (h.merge.and (h.early ht)).exists
  obtain ⟨r, -, -, r3, -, r5, -⟩ := h.tail n hp hq h3
  have ht' : t ∈ Icc p 1 := ⟨(h4 p h1).le, ht.2⟩
  rw [← r5 t ht']
  exact ⟨cover_mem (h.hv n) (h.runB_mem n ⟨(r3 t ht').1.le, (r3 t ht').2⟩) (h.runB_ne n (r3 t ht')), h.miss n _ (r3 t ht')⟩

/-- **The lift of the arm.** -/
theorem lift : ∃ F : ℝ → Sph, ContinuousOn F (Icc 0 1) ∧ F 0 = pt 0 ∧ F 1 = pole ∧ (∀ t ∈ Ioc (0 : ℝ) 1, F t ∈ closure half ∧ F t ≠ pt 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, coverOut u (F t) = A.run t) ∧ (∀ κ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 a, siz (F t) ≤ κ) ∧
    ∀ a ∈ Ioo (0 : ℝ) 1, ∃ η, 0 < η ∧ η ≤ 1 ∧ (∀ t ∈ Icc a 1, F t ∈ Reg η) ∧ ∀ᶠ n in atTop, Near u (v n) η ∧ Near (v n) u (η / 2) ∧
      ∃ r : ℝ → ℝ, StrictMonoOn r (Icc a 1) ∧ ContinuousOn r (Icc a 1) ∧ (∀ t ∈ Icc a 1, r t ∈ Ioc (0 : ℝ) 1) ∧ r 1 = 1 ∧
        (∀ t ∈ Icc a 1, (B n).run (r t) = mv u (v n) (F t)) ∧
        ∀ ρ ∈ Icc 0 (r a), exchange (coverOut (v n) ((B n).run ρ)) ∈ pt '' ball u (ε n) ∨ ∃ t ∈ Icc 0 a, coverOut (v n) ((B n).run ρ) = A.run t := by
  have hz := (dual_seed h.hu).1
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, A.run t ∈ closure half := fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, show A.run 0 = _ from h.start]; exact N62_7Fin.seed_mem_closure hz
    · exact (h.armA ⟨e, ht.2⟩).1
  set f : ℝ → ℂ := fun t => bb (-u⁻¹) (A.run t) with hf
  have hfc : ContinuousOn f (Icc 0 1) := (bb_cont hz).comp (N17_2Window.continuous_run A).continuousOn hmem
  have hf0 : ∀ t ∈ Ioc (0 : ℝ) 1, f t ≠ 0 := fun t ht e => (h.armA ht).2 (bb_eq_zero hz (h.armA ht).1 e)
  have hA1 : A.run 1 = pole := h.finish
  have hf1 : f 1 = 1 := by show bb _ (A.run 1) = 1; rw [hA1, bb_pole]
  obtain ⟨E, hE, hE1, hEe⟩ := exists_log (hfc.mono Ioc_subset_Icc_self) hf0 hf1
  set F : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else up (E t) with hFd
  have hF : ∀ t : ℝ, 0 < t → F t = up (E t) := fun t ht => ite_eq_right (not_le.2 ht)
  have hF0 : F 0 = pt 0 := ite_eq_left le_rfl
  have hFm : ∀ t ∈ Ioc (0 : ℝ) 1, F t ∈ closure half ∧ F t ≠ pt 0 := fun t ht => by
    rw [hF t ht.1]
    refine ⟨up_closure ?_, up_ne _⟩
    have h1 := bb_norm_le hz (hmem t ⟨ht.1.le, ht.2⟩)
    rw [show bb (-u⁻¹) (A.run t) = f t from rfl, ← hEe t ht, Complex.norm_exp] at h1
    exact Real.exp_le_one_iff.1 h1
  have hFs : ∀ t ∈ Icc (0 : ℝ) 1, siz (F t) = ‖f t‖ := fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, hF0, siz_zero]; show 0 = ‖bb _ (A.run 0)‖; rw [show A.run 0 = _ from h.start, bb_seed, norm_zero]
    · rw [hF t e, siz_eq (up_ne _), ex_up, hEe t ⟨e, ht.2⟩]
  have hsmall : ∀ κ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 a, siz (F t) ≤ κ := fun κ hκ => by
    have h1 : f 0 = 0 := by show bb _ (A.run 0) = 0; rw [show A.run 0 = _ from h.start, bb_seed]
    have h2 := Metric.continuousOn_iff.1 hfc 0 ⟨le_rfl, zero_le_one⟩ κ hκ
    obtain ⟨δ, hδ, h3⟩ := h2
    refine ⟨min (δ / 2) (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ht => ?_⟩
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (by norm_num))⟩
    have h4 := h3 t ht1 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact (ht.2.trans (min_le_left _ _)).trans_lt (by linarith))
    rw [h1, dist_zero_right] at h4
    rw [hFs t ht1]; exact h4.le
  have hFc : ContinuousOn F (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · subst e
      rw [ContinuousWithinAt, hF0]
      intro O hO
      obtain ⟨κ, hκ, h1⟩ := siz_seed hO
      obtain ⟨a, ha, h2⟩ := hsmall κ hκ
      refine mem_map.2 (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ha.1)) fun s hs => h1 _ ?_ (h2 s ⟨hs.1.1, le_of_lt hs.2⟩))
      rcases hs.1.1.eq_or_lt with e | e
      · rw [← e, hF0]; exact N17_2Chart.pt_zero_mem
      · exact (hFm s ⟨e, hs.1.2⟩).1
    · have h1 : ContinuousWithinAt (fun t => up (E t)) (Icc 0 1) t := by
        refine up_cont.continuousAt.comp_continuousWithinAt ((hE t ⟨e, ht.2⟩).mono_of_mem_nhdsWithin ?_)
        exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds e)) fun s hs => ⟨hs.2, hs.1.2⟩
      refine h1.congr_of_eventuallyEq ?_ (hF t e)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds e)] with s hs using hF s hs
  have hFA : ∀ t ∈ Icc (0 : ℝ) 1, coverOut u (F t) = A.run t := fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, hF0, show A.run 0 = _ from h.start]
      have h0 := N62_7Fin.cover_zero hz
      rwa [(dual_seed h.hu).2] at h0
    · have h1 := hFm t ⟨e, ht.2⟩
      refine bb_inj hz (cover_mem h.hu h1.1 h1.2) (hmem t ht) ?_
      rw [← ex_bb h.hu h1.2, hF t e, ex_up, hEe t ⟨e, ht.2⟩]
  refine ⟨F, hFc, hF0, by rw [hF 1 zero_lt_one, hE1]; exact N60_2Fin.up_zero, hFm, hFA, hsmall, fun a ha => ?_⟩
  have ha1 : Icc a 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1.le le_rfl
  have ha2 : ∀ t ∈ Icc a 1, t ∈ Ioc (0 : ℝ) 1 := fun t ht => ⟨ha.1.trans_le ht.1, ht.2⟩
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ha.2.le) (hfc.mono ha1).norm
  have hη : 0 < ‖f m‖ := norm_pos_iff.2 (hf0 m (ha2 m hm))
  have hη1 : ‖f m‖ ≤ 1 := bb_norm_le hz (hmem m (ha1 hm))
  have hreg : ∀ t ∈ Icc a 1, F t ∈ Reg ‖f m‖ := fun t ht => (reg_iff hη).2 ⟨(hFm t (ha2 t ht)).1, by rw [hFs t (ha1 ht)]; exact hmin ht⟩
  refine ⟨‖f m‖, hη, hη1, hreg, ?_⟩
  filter_upwards [h.merge, h.early (ha2 a ⟨le_rfl, ha.2.le⟩), near_ev h.hu h.lim hη hη1, near_ev h.hu h.lim (half_pos hη) (by linarith)] with n h1 h2 h3 h3'
  refine ⟨h3.1, h3'.2, ?_⟩
  have h3 := h3.1
  obtain ⟨p, hp, q, hq, h4, h5, h6⟩ := h1
  obtain ⟨r, r1, r2, r3, r4, r5, r6⟩ := h.tail n hp hq h6
  have hpa := h2 p h4
  have hs : Icc a 1 ⊆ Icc p 1 := Icc_subset_Icc hpa.le le_rfl
  refine ⟨r, r1.mono hs, r2.mono hs, fun t ht => r3 t (hs ht), r4, ?_, fun ρ hρ => ?_⟩
  · have hθ : ContinuousOn (fun t => lg ((B n).run (r t))) (Icc a 1) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (h.runB_ne n (r3 t (hs ht))))
        ((N17_2Window.continuous_run (B n)).continuousAt.comp_continuousWithinAt ((r2.mono hs) t ht))
    have hθ' : ContinuousOn (fun t => lg (mv u (v n) (F t))) (Icc a 1) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (mv_ne (hreg t ht).2.1))
        (ContinuousAt.comp_continuousWithinAt (g := mv u (v n)) (mv_at (hreg t ht).2.1 (slit_at h.hu h3 (hreg t ht)).1)
          ((hFc t (ha1 ht)).mono ha1))
    have h7 := log_uniq ha.2.le hθ hθ' (fun t ht => by
      rw [exp_lg, exp_lg, ex_bb (h.hv n) (h.runB_ne n (r3 t (hs ht))), r5 t (hs ht), ex_mv' h.hu (h.hv n) h3 (hreg t ht), hFA t (ha1 ht)]) (by
      rw [r4, show (B n).run 1 = pole from h.finishB n, show F 1 = pole by rw [hF 1 zero_lt_one, hE1]; exact N60_2Fin.up_zero,
        mv_pole h.hu (h.hv n) h3])
    intro t ht
    rw [← up_lg (h.runB_ne n (r3 t (hs ht))), h7 t ht, up_lg (mv_ne (hreg t ht).2.1)]
  · by_cases hc : ρ ≤ r p
    · obtain ⟨y, hy, e⟩ := r6 ρ ⟨hρ.1, hc⟩
      left; rw [e]; exact h5 y hy
    · right
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hpa.le (r2.mono (Icc_subset_Icc le_rfl ha.2.le)) ⟨(not_le.1 hc).le, hρ.2⟩
      exact ⟨t, ⟨hp.1.le.trans ht.1, ht.2⟩, r5 t ⟨ht.1, ht.2.trans ha.2.le⟩⟩

/-- **The lift of the arm, as a curve.** -/
theorem lift_side : ∃ Z : Curve, Z.Simple ∧ Z.start = pt 0 ∧ Z.finish = pole ∧ (∀ t ∈ Ioc (0 : ℝ) 1, Z.run t ∈ closure half ∧ Z.run t ≠ pt 0) ∧
    ContinuousOn (coverOut u) Z.trace ∧ Z.map (coverOut u) = A ∧
    (∀ κ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Icc 0 a, siz (Z.run t) ≤ κ) ∧ ∀ᶠ n in atTop, ∀ ρ ∈ Icc (0 : ℝ) 1, siz ((B n).run ρ) ≤ κ ∨
      ∃ t ∈ Icc a 1, (B n).run ρ = mv u (v n) (Z.run t)) ∧
    ∀ a ∈ Ioo (0 : ℝ) 1, ∃ η, 0 < η ∧ η ≤ 1 ∧ (∀ t ∈ Icc a 1, Z.run t ∈ Reg η) ∧ ∀ᶠ n in atTop, Near u (v n) η ∧ Near (v n) u (η / 2) ∧
      ∃ r : ℝ → ℝ, Fol (mv u (v n)) Z (B n) r a 1 ∧ r 1 = 1 ∧ 0 < r a := by
  obtain ⟨F, hF, hF0, hF1, hFm, hFA, hsm, hT⟩ := h.lift
  have hinj : InjOn F (Icc 0 1) := by
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → F s ≠ F t := fun s hs t ht hst e => by
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0, hF0] at e; exact (hFm t ⟨hs.1.trans_lt hst, ht.2⟩).2 e.symm
      · obtain ⟨η, -, -, -, h3⟩ := hT s ⟨h0, hst.trans_le ht.2⟩
        obtain ⟨n, -, -, r, h4, -, h5, -, h6, -⟩ := h3.exists
        have hs' : s ∈ Icc s 1 := ⟨le_rfl, hs.2⟩
        have ht' : t ∈ Icc s 1 := ⟨hst.le, ht.2⟩
        have h7 := h.simple n ⟨(h5 s hs').1.le, (h5 s hs').2⟩ ⟨(h5 t ht').1.le, (h5 t ht').2⟩ (by rw [h6 s hs', h6 t ht', e])
        exact (h4 hs' ht' hst).ne h7
    intro s hs t ht e
    rcases lt_trichotomy s t with h1 | h1 | h1
    · exact absurd e (key s hs t ht h1)
    · exact h1
    · exact absurd e.symm (key t ht s hs h1)
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hφs := hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e => hab.ne' (hinj ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ e)⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨ψ, c1, c2, c3, c4⟩ := inv_clock zero_le_one hφs hφ.toClk.cont
  rw [hφ.toClk.zero, hφ.toClk.one] at c1 c2 c4
  have hZ : ∀ t ∈ Icc (0 : ℝ) 1, (Curve.ofFun F).run t = F (ψ t) := fun t ht => by
    conv_lhs => rw [← (c4 t ht).2]
    exact hφ.run _ (c4 t ht).1
  have hψ0 : ψ 0 = 0 := by have := c3 0 m0; rwa [hφ.toClk.zero] at this
  have hψ1 : ψ 1 = 1 := by have := c3 1 m1; rwa [hφ.toClk.one] at this
  have hψI : ∀ t ∈ Ioo (0 : ℝ) 1, ψ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by have := c1 m0 ⟨ht.1.le, ht.2.le⟩ ht.1; rwa [hψ0] at this, by have := c1 ⟨ht.1.le, ht.2.le⟩ m1 ht.2; rwa [hψ1] at this⟩
  have hφI : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by have := hφs m0 ⟨ht.1.le, ht.2.le⟩ ht.1; rwa [hφ.toClk.zero] at this,
      by have := hφs ⟨ht.1.le, ht.2.le⟩ m1 ht.2; rwa [hφ.toClk.one] at this⟩
  have hP : ContinuousOn (fun t => coverOut u (F t)) (Icc 0 1) := (N17_2Window.continuous_run A).continuousOn.congr hFA
  refine ⟨Curve.ofFun F, hφ.simple hinj, by rw [hφ.start, hF0], by rw [hφ.finish, hF1], fun t ht => ?_, ?_, ?_, fun κ hκ => ?_, fun a ha => ?_⟩
  · rw [hZ t ⟨ht.1.le, ht.2⟩]
    refine hFm _ ⟨?_, (c4 t ⟨ht.1.le, ht.2⟩).1.2⟩
    have := c1 m0 ⟨ht.1.le, ht.2⟩ ht.1; rwa [hψ0] at this
  · rw [hφ.trace]; exact N62_7Fin.contOn_image hF hP
  · rw [N62_7Fin.map_ofFun hF hP]
    exact (N62_7Fin.ofFun_congr (g := A.run) (N17_2Window.continuous_run A).continuousOn fun t ht => (hFA t ht).symm).trans (N62_7Fin.ofFun_run A)
  · obtain ⟨O, hO, h1⟩ := siz_of_near h.hu h.hv h.lim hκ
    obtain ⟨a₁, ha₁, h2⟩ := hsm κ hκ
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), A.run t ∈ O := (N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds (by
      rw [show A.run 0 = _ from h.start]; exact hO)
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    set b := min a₁ (δ / 2) with hb
    have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨lt_min ha₁.1 (half_pos hδ), (min_le_left _ _).trans_lt ha₁.2⟩
    have hu0 := N59_2Fin.ne_zero_of_H h.hu
    have h5 : exchange ⁻¹' O ∈ 𝓝 (pt u) := N17_2Rev.continuous_exchange.continuousAt.preimage_mem_nhds (by
      rw [N59_2Fin.exchange_of_ne hu0]; exact hO)
    obtain ⟨ρ₀, hρ₀, h6⟩ := Metric.mem_nhds_iff.1 (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.preimage_mem_nhds h5)
    obtain ⟨η, -, -, -, h7⟩ := hT b hbI
    refine ⟨φ b, hφI b hbI, fun t ht => ?_, ?_⟩
    · have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hφI b hbI).2.le⟩
      rw [hZ t ht1]
      refine h2 _ ⟨(c4 t ht1).1.1, ?_⟩
      have := c1.monotoneOn ht1 ⟨(hφI b hbI).1.le, (hφI b hbI).2.le⟩ ht.2
      rw [c3 b ⟨hbI.1.le, hbI.2.le⟩] at this
      exact this.trans (min_le_left _ _)
    · filter_upwards [h7, h1, h.eps.eventually (gt_mem_nhds hρ₀)] with n h8 h9 h10 ρ hρ
      obtain ⟨-, -, r, r1, r2, r3, r4, r5, r6⟩ := h8
      by_cases hc : ρ ≤ r b
      · left
        refine h9 _ (h.runB_mem n hρ) ?_
        rcases r6 ρ ⟨hρ.1, hc⟩ with ⟨w, hw, e⟩ | ⟨t, ht, e⟩
        · have h11 := h6 (ball_subset_ball (le_of_lt h10) hw)
          have h11 : exchange (pt w) ∈ O := h11
          rwa [e, N3_2.exchange_exchange] at h11
        · rw [e]
          refine h4 ?_
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
      · right
        obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hbI.2.le r2 ⟨(not_le.1 hc).le, by rw [r4]; exact hρ.2⟩
        have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨hbI.1.le.trans ht.1, ht.2⟩
        exact ⟨φ t, ⟨hφs.monotoneOn ⟨hbI.1.le, hbI.2.le⟩ ht1 ht.1, (hφ.maps ht1).2⟩, by rw [r5 t ht, hφ.run t ht1]⟩
  · have hψa := hψI a ha
    obtain ⟨η, h1, h2, h3, h4⟩ := hT (ψ a) hψa
    have hm : ∀ t ∈ Icc a 1, ψ t ∈ Icc (ψ a) 1 := fun t ht =>
      ⟨c1.monotoneOn ⟨ha.1.le, ha.2.le⟩ ⟨ha.1.le.trans ht.1, ht.2⟩ ht.1, (c4 t ⟨ha.1.le.trans ht.1, ht.2⟩).1.2⟩
    have hs : Icc a 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1.le le_rfl
    refine ⟨η, h1, h2, fun t ht => by rw [hZ t (hs ht)]; exact h3 _ (hm t ht), ?_⟩
    filter_upwards [h4] with n h5
    obtain ⟨n1, n2, r, r1, r2, r3, r4, r5, -⟩ := h5
    refine ⟨n1, n2, fun t => r (ψ t), ⟨hs, fun x hx y hy hxy => r1 (hm x hx) (hm y hy) (c1 (hs hx) (hs hy) hxy),
      r2.comp (c2.mono hs) hm, fun t ht => ⟨(r3 _ (hm t ht)).1.le, (r3 _ (hm t ht)).2⟩, fun t ht => ?_⟩, by show r (ψ 1) = 1; rw [hψ1, r4],
      (r3 _ (hm a ⟨le_rfl, ha.2.le⟩)).1⟩
    rw [r5 _ (hm t ht), hZ t (hs ht)]

end Side1

end IGBlueprint.Lib.N49_5Fin
