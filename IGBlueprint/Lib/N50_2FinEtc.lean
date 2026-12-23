import IGBlueprint.Lib.N50_2FinEct

/-!
# Node 50.2, `TailStep`: the banks of the late labels have a common tail

`cov_moves`, `cov_tail`: a bank seen below, and its tail behind a point. `common_tail`: with a common cut of the lifted paths, the banks of all late labels,
seen below, end with one curve `R s`, and the part before stays in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N49_5Fin
open IGBlueprint.Lib.N62_7Fin (up_ne dual_seed)
open IGBlueprint.Lib.N49_3Fin (lift_const)

local notation "I" => unitInterval

variable {u v : ℂ} {b : Curve}

theorem cov_zero_out (hv : v ∈ H) : coverOut v (pt 0) = pt (-v⁻¹) := by
  have h0 := N62_7Fin.cover_zero (dual_seed hv).1
  rwa [(dual_seed hv).2] at h0

theorem bank_ne (hb : b.Simple) (h0 : b.start = pt 0) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : b.run r ≠ pt 0 := fun e =>
  hr.1.ne' (hb ⟨hr.1.le, hr.2⟩ (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩) (e.trans h0.symm))

/-- The projection of a bank is constant on no interval. -/
theorem cov_moves (hv : v ∈ H) (hb : b.Simple) (h0 : b.start = pt 0) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) :
    ∃ x ∈ Icc a c, coverOut v (b.run x) ≠ coverOut v (b.run a) := by
  by_contra hn
  push Not at hn
  set a' := (a + c) / 2 with ha'
  have h1 : a < a' ∧ a' < c := ⟨by linarith, by linarith⟩
  have hm : ∀ s ∈ Icc 0 (c - a'), a' + s ∈ Ioc (0 : ℝ) 1 ∧ a' + s ∈ Icc a c := fun s hs =>
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
  have hcc : ContinuousOn (fun s => lg (b.run (a' + s))) (Icc 0 (c - a')) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := lg) (lg_at (bank_ne hb h0 (hm s hs).1))
      ((N17_2Window.continuous_run b).comp (by fun_prop)).continuousWithinAt
  have hp : (0 : ℝ) ≤ c - a' := by linarith
  have h2 := lift_const (θ := fun s => lg (b.run (a' + s))) (θ' := fun _ => lg (b.run a')) hp hcc continuousOn_const
    (fun s hs => by
      rw [exp_lg, exp_lg, ex_bb hv (bank_ne hb h0 (hm s hs).1), ex_bb hv (bank_ne hb h0 ⟨by linarith, by linarith⟩),
        hn _ (hm s hs).2, hn a' ⟨h1.1.le, h1.2.le⟩]) (t := c - a') ⟨hp, le_rfl⟩
  simp only [add_sub_cancel, add_zero, sub_self] at h2
  have h3 := sub_eq_zero.1 h2
  have h4 : b.run a' = b.run c := by
    rw [← up_lg (bank_ne hb h0 (r := a') ⟨by linarith, by linarith⟩), h3, up_lg (bank_ne hb h0 ⟨by linarith, hc⟩)]
  exact h1.2.ne (hb ⟨by linarith, by linarith⟩ ⟨by linarith, hc⟩ h4)

/-- The tail of the bank below behind a time of the bank. -/
theorem cov_tail (hv : v ∈ H) (hb : b.Simple) (h0 : b.start = pt 0) (hc : ContinuousOn (coverOut v) b.trace) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ q ∈ Ioo (0 : ℝ) 1, (b.map (coverOut v)).part q 1 = (b.part τ 1).map (coverOut v) ∧
      ((b.map (coverOut v)).part 0 q).trace ⊆ (fun x => coverOut v (b.run x)) '' Icc 0 τ := by
  have hr := (N17_2Window.continuous_run b).continuousOn (s := Icc (0 : ℝ) 1)
  have hF : ContinuousOn (fun x => coverOut v (b.run x)) (Icc 0 1) := hc.comp hr fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hs := hφ.strict fun a c ha hac hc => cov_moves hv hb h0 ha hac hc
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨h1, h2⟩ := N62_7Fin.part_ofFun hφ hs ⟨hτ.1.le, hτ.2⟩
  have hq0 : 0 < φ τ := by have := hs m0 hτI hτ.1; rwa [hφ.toClk.zero] at this
  have hmap : b.map (coverOut v) = Curve.ofFun fun x => coverOut v (b.run x) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run b]
    exact N62_7Fin.map_ofFun hr hF
  have hg : ∀ r ∈ Icc (0 : ℝ) 1, τ + (1 - τ) * r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨by nlinarith [hr.1, hτ.1, hτ.2], by nlinarith [hr.2, hτ.2]⟩
  refine ⟨φ τ, ⟨hq0, h1.2⟩, ?_, ?_⟩
  · rw [hmap, h2]
    exact (N62_7Fin.map_ofFun (F := fun r => b.run (τ + (1 - τ) * r)) ((N17_2Window.continuous_run b).comp (by fun_prop)).continuousOn
      (hF.comp (by fun_prop) hg)).symm
  · rw [hmap, N15_1.trace_part _ le_rfl hq0.le h1.2.le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hφ.surj ⟨hy.1, hy.2.trans h1.2.le⟩
    exact ⟨x, ⟨hx.1, (hs.le_iff_le hx hτI).1 hy.2⟩, (hφ.run x hx).symm⟩

/-- **The common tail.** -/
theorem common_tail {X : Curve} {v : ℕ → ℂ} {X' : ℕ → Curve} {B : ℕ → BankPair} {κ δ : ℕ → ℝ} (h : Up u X) (h' : ∀ n, Up (v n) (X' n))
    (hs : ∀ n, agreeToSplit half (pt u) (pt (v n)) (X.map (coverIn u)) ((X' n).map (coverIn (v n)))) (hv : Tendsto v atTop (𝓝 u))
    (hκ : ∀ n, 0 < κ n ∧ κ n < 1) (hκ0 : Tendsto κ atTop (𝓝 0)) (hδ0 : Tendsto δ atTop (𝓝 0)) (hN : ∀ᶠ n in atTop, Near u (v n) (κ n))
    (hR : ∀ᶠ n in atTop, NoRet (2 * κ n) (δ n) (X' n)) (hW : ∃ d > 0, ∃ᶠ n in atTop, Win d (1 / 16) (X' n))
    (hB : ∀ n, Bd (B n) (X' n)) (hc : ∀ n s, ContinuousOn (coverOut (v n)) (B n s).trace) :
    ∃ R : Side → Curve, ∀ᶠ n in atTop, ∀ s, ∃ q ∈ Ioo (0 : ℝ) 1, ((B n s).map (coverOut (v n))).part q 1 = R s ∧
      (((B n s).map (coverOut (v n))).part 0 q).trace ⊆ half := by
  obtain ⟨t₀, ht₀, -, hev⟩ := common_cut h h' hs hκ hκ0 hδ0 hN hR hW
  obtain ⟨η, hη, hη1, hreg⟩ := h.reg (t := t₀) ⟨ht₀.1.le, ht₀.2⟩
  set μ := η / 2 with hμ
  have hm : 0 < μ := half_pos hη
  have hm1 : μ ≤ 1 := by linarith
  -- one late label
  have one : ∀ᶠ n in atTop, ∃ c ∈ (B n).contacts, c ≠ pt 0 ∧ c ≠ pole ∧ (∀ t ∈ Icc 0 ((X' n).firstTime {c}), (X' n).run t ∈ Reg μ) ∧
      Near u (v n) (μ / 8) ∧ Near (v n) u (μ / 8) ∧ (Xo (X' n) c).map (mv (v n) u) = X.part 0 t₀ ∧
      ∀ s ∈ Icc ((X' n).firstTime {c}) 1, siz ((X' n).run s) < 1 := by
    filter_upwards [hev, near_ev h.hu hv (show 0 < μ / 8 by linarith) (by linarith)] with n ⟨r, hf, hr0, hr1, hr2, hcut, hsm⟩ ⟨n1, n2⟩
    have hP := pre_of_ordered (hB n).ord
    have hm0 : t₀ ∈ Icc 0 t₀ := ⟨ht₀.1.le, le_rfl⟩
    have n3 := n1.mono h.hu (show μ / 8 ≤ η by linarith) hη1
    have n4 := n2.mono (h' n).hu (show μ / 8 ≤ μ by linarith) hm1
    have hcon := cut_contact hP ⟨hr2, hr1⟩ hcut
    have hft : (X' n).firstTime {(X' n).run (r t₀)} = r t₀ := N47_2Fin.once_first (hP.once _ hcon) ⟨hr2.le, hr1.le⟩ rfl
    have hreg' : ∀ t ∈ Icc 0 (r t₀), (X' n).run t ∈ Reg μ := fun t ht => by
      obtain ⟨a, ha, rfl⟩ : t ∈ r '' Icc 0 t₀ := by rw [hf.image ht₀.1.le, hr0]; exact ht
      rw [hf.run a ha]; exact mv_reg h.hu (h' n).hu n3 (hreg a ha)
    refine ⟨_, hcon, (h' n).ne ⟨hr2.le, hr1⟩, fun e => ?_, by rw [hft]; exact hreg', n1, n2, ?_, by rw [hft]; exact hsm⟩
    · have := hsm (r t₀) ⟨le_rfl, hr1.le⟩
      rw [e, siz_pole] at this; exact lt_irrefl _ this
    · obtain ⟨r', h1, h2, h3, h4⟩ := hf.symm ht₀.1.le (Ψ := mv (v n) u) fun y hy => mv_inv h.hu (h' n).hu n3 (hreg y hy)
      rw [hr0] at h1 h3
      show ((X' n).part 0 _).map _ = _
      rw [hft, h1.part hr2 ((mv_cont (h' n).hu n4).mono (by rintro _ ⟨t, ht, rfl⟩; exact hreg' t ht)), h3, h4]
  obtain ⟨N, hN'⟩ := eventually_atTop.1 one
  obtain ⟨c₀, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hN' N le_rfl
  refine ⟨fun s => (Zo (B N) c₀ s).map (coverOut (v N)), eventually_atTop.2 ⟨N, fun n hn s => ?_⟩⟩
  obtain ⟨c, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hN' n hn
  have hbd := hB n
  have hP := pre_of_ordered hbd.ord
  have hsim : (B n s).Simple := (hbd.ord.1 s).1
  have hst : (B n s).start = pt 0 := (hbd.ord.1 s).2.1.trans hbd.finish
  have hcs := contact_on s b1
  have hrun := first_run hcs
  have hτ : (B n s).firstTime {c} ∈ Ioo (0 : ℝ) 1 := by
    have h1 := first_mem (B n s) c
    refine ⟨lt_of_le_of_ne h1.1 fun e => b2 ?_, lt_of_le_of_ne h1.2 fun e => hbd.hf b3 s ?_⟩
    · rw [← hrun, ← e]; exact hst
    · rw [← hrun, e]; rfl
  obtain ⟨q, hq, h1, h2⟩ := cov_tail (h' n).hu hsim hst (hc n s) hτ
  refine ⟨q, hq, ?_, h2.trans ?_⟩
  · rw [h1]
    exact outer_eq hbd (hB N) b1 a1 b2 b3 a2 a3 h.hu (h' n).hu (h' N).hu hm hm1 b4 a4 b5 b6 a5 a6 (b7.trans a7.symm) s
  · rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with rfl | hx0
    · show coverOut (v n) (B n s).start ∈ half
      rw [hst, cov_zero_out (h' n).hu]; exact ⟨_, (dual_seed (h' n).hu).1, rfl⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hτ.2.le⟩
    have hp0 := bank_ne hsim hst (r := x) ⟨hx0, hxI.2⟩
    have hpt : (B n s).run x ∈ (B n s).trace := ⟨x, hxI, rfl⟩
    have hprec : (B n s).precedes ((B n s).run x) c := ⟨hpt, hcs, by rw [N15_1.firstTime_run hsim hxI]; exact hx.2⟩
    have h3 := ((hP.back s).2 _ hpt _ hcs).1 hprec
    have h4 := b8 _ ⟨h3.2.2, (first_mem _ _).2⟩
    rw [first_run h3.2.1] at h4
    have h5 : (B n s).run x ∈ closure half := hbd.sub (walk_closed s hpt)
    refine (cover_half (h' n).hu h5 hp0).2 ((half_iff h5 hp0).2 ?_)
    rwa [← siz_eq hp0]

end IGBlueprint.Lib.N50_2Fin.TailE
