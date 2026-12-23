import IGBlueprint.Lib.N53_1FinWLop
import IGBlueprint.Lib.N29_13FinLin
import IGBlueprint.Lib.N29_13FinPas

/-!
# Node 53.1, landing of the arms: every flow path is unbounded

`no_rec`: a flow path has no common incoming arc at two times. Otherwise it is periodic, and at a point of maximal real part the
consecutive loops have decreasing outsides, which are then equal (`no_exit`, `no_equal`). `unb`: hence it leaves every compact set, by the finite nets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N31_2Fin (dy Sub Exit)

namespace Rcv

variable {z : ℝ → ℂ} (R : Rcv z) {q q' m : ℝ} {σ : ℝ → ℝ}

include R

/-- The clock moves forwards. -/
theorem clock_lt (hq : q < q') (h0 : σ q = q') (h : ∀ B, Fol z z q B σ) {r : ℝ} (hr : q ≤ r) : r < σ r := by
  by_contra hcon
  have hc : ContinuousOn (fun r => σ r - r) (Icc q r) := (h r).cont.sub continuousOn_id
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hr hc (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by rw [h0]; linarith⟩)
  -- the first fixed point
  let S : Set ℝ := Icc q r ∩ {t | σ t - t = 0}
  have hS : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSb : BddBelow S := ⟨q, fun t ht => ht.1.1⟩
  have hm := hS.csInf_mem ⟨c, hc1, hc2⟩ hSb
  set c₀ := sInf S
  have hqc : q < c₀ := lt_of_le_of_ne hm.1.1 fun h' => by
    have := hm.2; rw [← h'] at this
    have : σ q - q = 0 := this
    linarith
  have hfix : σ c₀ = c₀ := sub_eq_zero.1 hm.2
  obtain ⟨ε, hε, hi⟩ := R.inj_near c₀
  have h1 : Tendsto σ (𝓝[Icc q c₀] c₀) (𝓝 c₀) := by
    have := (h c₀).cont c₀ ⟨hqc.le, le_rfl⟩
    rwa [ContinuousWithinAt, hfix] at this
  have hle : 𝓝[<] c₀ ≤ 𝓝[Icc q c₀] c₀ := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hqc]; exact nhdsWithin_mono _ Ico_subset_Icc_self
  obtain ⟨t, h2, h3⟩ := (((h1.mono_left hle).eventually (Icc_mem_nhds (show c₀ - ε < c₀ by linarith) (show c₀ < c₀ + ε by linarith))).and
    (Ioo_mem_nhdsLT (show max q (c₀ - ε) < c₀ from max_lt hqc (by linarith)))).exists
  have hqt : q ≤ t := (le_max_left _ _).trans h3.1.le
  have h4 : σ t = t := hi h2 ⟨(le_max_right _ _).trans h3.1.le, by linarith [h3.2]⟩ ((h t).pos t ⟨hqt, le_rfl⟩)
  have : c₀ ≤ t := csInf_le hSb ⟨⟨hqt, h3.2.le.trans hm.1.2⟩, by show σ t - t = 0; rw [h4, sub_self]⟩
  linarith [h3.2]

/-- The clock runs to infinity. -/
theorem clock_top (h : ∀ B, Fol z z q B σ) (M : ℝ) : ∃ r ≥ q, M ≤ σ r := by
  by_contra hcon
  push Not at hcon
  let τ : ℝ → ℝ := fun r => σ (max q r)
  have hm : Monotone τ := fun a b hab =>
    (h (max q b)).mono.monotoneOn ⟨le_max_left _ _, max_le_max le_rfl hab⟩ ⟨le_max_left _ _, le_rfl⟩ (max_le_max le_rfl hab)
  have hb : BddAbove (range τ) := ⟨M, by rintro _ ⟨r, rfl⟩; exact (hcon _ (le_max_left _ _)).le⟩
  refine R.nolim (z (⨆ r, τ r)) (Tendsto.congr' ?_ ((R.cont.tendsto _).comp (tendsto_atTop_ciSup hm hb)))
  filter_upwards [eventually_ge_atTop q] with r hr
  show z (σ (max q r)) = z r
  rw [max_eq_right hr]; exact (h r).pos r ⟨hr, le_rfl⟩

/-- Every late time is a time of the clock. -/
theorem clock_surj (h0 : σ q = q') (h : ∀ B, Fol z z q B σ) {t : ℝ} (ht : q' ≤ t) : ∃ r ≥ q, σ r = t := by
  obtain ⟨B, hB, h1⟩ := R.clock_top h t
  obtain ⟨r, hr, h2⟩ := intermediate_value_Icc hB (h B).cont ⟨by rw [h0]; exact ht, h1⟩
  exact ⟨r, hr.1, h2⟩

/-- The path stays in the half-plane of its first period. -/
theorem half_plane (hq : q < q') (h0 : σ q = q') (h : ∀ B, Fol z z q B σ) (hm : ∀ t ∈ Icc q q', (z t).re ≤ m) :
    ∀ t ≥ q, (z t).re ≤ m := by
  by_contra hcon
  push Not at hcon
  let S : Set ℝ := {t | q ≤ t ∧ m < (z t).re}
  have hSn : S.Nonempty := hcon
  have hSb : BddBelow S := ⟨q, fun t ht => ht.1⟩
  have hge : q' ≤ sInf S := le_csInf hSn fun t ht => not_lt.1 fun h' => absurd (hm t ⟨ht.1, h'.le⟩) (not_le.2 ht.2)
  obtain ⟨r, hr, h1⟩ := R.clock_surj h0 h hge
  have h2 : r < sInf S := h1 ▸ R.clock_lt hq h0 h hr
  set r' := (r + sInf S) / 2
  have h3 : r < r' := by simp only [r']; linarith
  have h3' : r' < sInf S := by simp only [r']; linarith
  have h4 : sInf S < σ r' := h1 ▸ (h r').mono ⟨hr, h3.le⟩ ⟨hr.trans h3.le, le_rfl⟩ h3
  obtain ⟨t, ht, h5⟩ := exists_lt_of_csInf_lt hSn h4
  obtain ⟨ρ, hρ, h6⟩ := intermediate_value_Icc h3.le ((h r').cont.mono (Icc_subset_Icc hr le_rfl))
    (show t ∈ Icc (σ r) (σ r') from ⟨h1 ▸ csInf_le hSb ht, h5.le⟩)
  have h7 : z t = z ρ := by rw [← h6]; exact (h r').pos ρ ⟨hr.trans hρ.1, hρ.2⟩
  have : sInf S ≤ ρ := csInf_le hSb ⟨hr.trans hρ.1, h7 ▸ ht.2⟩
  linarith [hρ.2]

/-- **No common incoming arc at two times.** -/
theorem no_rec (hq : q < q') (he : z q = z q') : ¬ Co (neg (ex z)) (neg (ex z)) (-q) (-q') := by
  intro hin
  obtain ⟨σ, h0, h⟩ := R.fol (Co.log R.cont.continuousAt R.cont.continuousAt he ((R.cr q q' he).keep hin))
  have hpos : ∀ r ≥ q, z (σ r) = z r := fun r hr => (h r).pos r ⟨hr, le_rfl⟩
  have hmon : ∀ r ≥ q, ∀ r' > r, σ r < σ r' := fun r hr r' hr' => (h r').mono ⟨hr, le_of_lt hr'⟩ ⟨hr.trans (le_of_lt hr'), le_rfl⟩ hr'
  -- the extreme point
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨q, le_rfl, hq.le⟩ (Complex.continuous_re.comp R.cont).continuousOn
  set y := z t₀ with hy
  have hP : ∀ t ≥ q, (z t).re ≤ y.re := R.half_plane hq h0 h fun t ht => hmax ht
  have hHc : IsPreconnected {w : ℂ | y.re < w.re} := (convex_halfSpace_re_gt y.re).isPreconnected
  have hHu : ¬ Bornology.IsBounded {w : ℂ | y.re < w.re} := fun hb => by
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    have h1 := hM ((y.re + |M| + 1 + |y.re| : ℝ) : ℂ) (by
      show y.re < (Complex.ofReal _).re
      rw [Complex.ofReal_re]; linarith [abs_nonneg M, abs_nonneg y.re])
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [abs_nonneg M, neg_abs_le y.re])] at h1
    linarith [le_abs_self M, neg_abs_le y.re]
  have hycl : y ∈ closure {w : ℂ | y.re < w.re} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨y + ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · show y.re < (y + _).re
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hHout : ∀ a b, q ≤ a → {w : ℂ | y.re < w.re} ⊆ outer (z '' Icc a b) := fun a b ha w hw =>
    ⟨_, fun x hx ⟨r, hr, h1⟩ => absurd (hP r (ha.trans hr.1)) (not_le.2 (h1 ▸ hx)), hHc, hw, hHu⟩
  -- the next visit
  have hnext : ∀ a : {a : ℝ // q ≤ a ∧ z a = y}, ∃ b : {b : ℝ // q ≤ b ∧ z b = y}, a.1 < b.1 ∧ InjOn z (Ico a.1 b.1) := by
    rintro ⟨a, ha, hay⟩
    have h1 : ¬ InjOn z (Ici a) := fun hi =>
      absurd (hi (mem_Ici.2 le_rfl) (mem_Ici.2 (R.clock_lt hq h0 h ha).le) (hpos a ha).symm) (R.clock_lt hq h0 h ha).ne
    obtain ⟨a', b, h2, h3, h4, h5⟩ := first_loop R.cont (fun t => by
      obtain ⟨ε, hε, hi⟩ := R.inj_near t
      exact ⟨ε, hε, hi.mono (by rw [← Real.closedBall_eq_Icc]; exact ball_subset_closedBall)⟩) h1
    rcases h2.eq_or_lt with h6 | h6
    · subst h6
      exact ⟨⟨b, ha.trans h3.le, h4 ▸ hay⟩, h3, h5⟩
    · exfalso
      refine R.loop a' b h3 h4 (h5.mono (Ico_subset_Ico h2 le_rfl)) (Eventually.frequently ?_)
      filter_upwards [Ioo_mem_nhdsLT h6] with r hr
      have hc1 : IsPreconnected (insert y {w : ℂ | y.re < w.re}) :=
        hHc.subset_closure (subset_insert _ _) (insert_subset hycl subset_closure)
      refine ⟨insert y {w : ℂ | y.re < w.re} ∪ z '' Icc a r, union_subset (insert_subset ?_ fun x hx => ?_) ?_,
        hc1.union y (mem_insert _ _) ⟨a, ⟨le_rfl, hr.1.le⟩, hay⟩ (isPreconnected_Icc.image z R.cont.continuousOn),
        Or.inr ⟨r, ⟨hr.1.le, le_rfl⟩, rfl⟩, fun hb => hHu (hb.subset ((subset_insert _ _).trans subset_union_left))⟩
      · have h7 : ∀ t ∈ Icc a r, z t ∉ z '' Icc a' b := by
          rintro t ht ⟨t', ht', h8⟩
          rcases ht'.2.lt_or_eq with h9 | h9
          · have := h5 ⟨h2.trans ht'.1, h9⟩ ⟨ht.1, by linarith [ht.2, hr.2]⟩ h8
            linarith [ht.2, hr.2, ht'.1]
          · rw [h9, ← h4] at h8
            have := h5 ⟨h2, h3⟩ ⟨ht.1, by linarith [ht.2, hr.2]⟩ h8
            linarith [ht.2, hr.2]
        exact hay ▸ h7 a ⟨le_rfl, hr.1.le⟩
      · exact outer_off (hHout a' b (ha.trans h2) hx)
      · rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h8⟩
        rcases ht'.2.lt_or_eq with h9 | h9
        · have := h5 ⟨h2.trans ht'.1, h9⟩ ⟨ht.1, by linarith [ht.2, hr.2]⟩ h8
          linarith [ht.2, hr.2, ht'.1]
        · rw [h9, ← h4] at h8
          have := h5 ⟨h2, h3⟩ ⟨ht.1, by linarith [ht.2, hr.2]⟩ h8
          linarith [ht.2, hr.2]
  choose nx hnx hni using hnext
  let A : ℕ → {a : ℝ // q ≤ a ∧ z a = y} := fun n => nx^[n] ⟨t₀, ht₀.1, rfl⟩
  let a : ℕ → ℝ := fun n => (A n).1
  have ha1 : ∀ n, a n < a (n + 1) := fun n => by
    show (nx^[n] _).1 < (nx^[n + 1] _).1
    rw [Function.iterate_succ_apply']; exact hnx _
  have ha2 : ∀ n, InjOn z (Ico (a n) (a (n + 1))) := fun n => by
    show InjOn z (Ico (nx^[n] _).1 (nx^[n + 1] _).1)
    rw [Function.iterate_succ_apply']; exact hni _
  have ha3 : ∀ n, z (a n) = y := fun n => (A n).2.2
  have ha4 : ∀ n, q ≤ a n := fun n => (A n).2.1
  have hmono : StrictMono a := strictMono_nat_of_lt_succ ha1
  have hycO : ∀ n, z (a n) ∈ closure (outer (z '' Icc (a n) (a (n + 1)))) := fun n => by
    rw [ha3]; exact closure_mono (hHout _ _ (ha4 n)) hycl
  -- the outsides decrease
  have hO : ∀ n, outer (z '' Icc (a (n + 1)) (a (n + 2))) ⊆ outer (z '' Icc (a n) (a (n + 1))) := fun n w hw => by
    obtain ⟨U, u1, u2, u3, u4⟩ := id hw
    refine ⟨U, fun x hx ⟨r, hr, h1⟩ => ?_, u2, u3, u4⟩
    refine R.no_exit (ha1 n) ((ha3 _).trans (ha3 _).symm) (ha2 n) (ha1 (n + 1)) ((ha3 _).trans (ha3 _).symm) (ha2 _) (hycO _) r hr ?_
    rw [h1]; exact outer_conn u2 u1 u3 hw hx
  have hO' : ∀ n, outer (z '' Icc (a (n + 1)) (a (n + 2))) ⊆ outer (z '' Icc (a 1) (a 2)) := fun n => by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih => exact (hO (n + 1)).trans ih
  -- the visits are unbounded
  have hub : ∃ n, σ (a 0) ≤ a n := by
    by_contra hcon
    push Not at hcon
    have h1 := tendsto_atTop_ciSup hmono.monotone ⟨σ (a 0), by rintro _ ⟨n, rfl⟩; exact (hcon n).le⟩
    obtain ⟨ε, hε, hi⟩ := R.inj_near (⨆ n, a n)
    have h2 := h1.eventually (Icc_mem_nhds (show _ - ε < _ by linarith) (show _ < (⨆ n, a n) + ε by linarith))
    obtain ⟨n, h3⟩ := eventually_atTop.1 h2
    exact (ha1 n).ne (hi (h3 n le_rfl) (h3 (n + 1) (Nat.le_succ n)) ((ha3 _).trans (ha3 _).symm))
  classical
  have hn := Nat.find_spec hub
  have hmin := fun k => Nat.find_min hub (m := k)
  set n := Nat.find hub
  have hn0 : n ≠ 0 := fun h' => by
    rw [h'] at hn; exact absurd (R.clock_lt hq h0 h (ha4 0)) (not_lt.2 hn)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hzσ : ∀ j, z (σ (a j)) = y := fun j => (hpos _ (ha4 j)).trans (ha3 j)
  have e1 : σ (a 0) = a (k + 1) := by
    have h1 : a k < σ (a 0) := not_le.1 (hmin k (by omega))
    have h2 : σ (a 0) ≤ a (k + 1) := by rw [hk] at hn; exact hn
    refine h2.eq_or_lt.resolve_right fun h3 => ?_
    exact h1.ne' (ha2 k ⟨h1.le, h3⟩ ⟨le_rfl, ha1 k⟩ ((hzσ 0).trans (ha3 k).symm))
  have hF := h (a 1)
  have h01 : a 0 < a 1 := ha1 0
  have hFI : ∀ r ∈ Icc (a 0) (a 1), r ∈ Icc q (a 1) := fun r hr => ⟨(ha4 0).trans hr.1, hr.2⟩
  have himg : ∀ t ∈ Icc (σ (a 0)) (σ (a 1)), ∃ r ∈ Icc (a 0) (a 1), σ r = t := fun t ht =>
    intermediate_value_Icc h01.le (hF.cont.mono hFI) ht
  have e2 : InjOn z (Ico (σ (a 0)) (σ (a 1))) := by
    intro t ht t' ht' htt
    obtain ⟨r, hr, rfl⟩ := himg t (Ico_subset_Icc_self ht)
    obtain ⟨r', hr', rfl⟩ := himg t' (Ico_subset_Icc_self ht')
    rw [hpos r (hFI r hr).1, hpos r' (hFI r' hr').1] at htt
    have g1 : r < a 1 := lt_of_le_of_ne hr.2 fun h' => by rw [h'] at ht; exact lt_irrefl _ ht.2
    have g2 : r' < a 1 := lt_of_le_of_ne hr'.2 fun h' => by rw [h'] at ht'; exact lt_irrefl _ ht'.2
    rw [ha2 0 ⟨hr.1, g1⟩ ⟨hr'.1, g2⟩ htt]
  have e3 : σ (a 1) = a (k + 2) := by
    have h1 : a (k + 1) < σ (a 1) := e1 ▸ hmon _ (ha4 0) _ h01
    rcases lt_trichotomy (σ (a 1)) (a (k + 2)) with h2 | h2 | h2
    · exact absurd (ha2 (k + 1) ⟨h1.le, h2⟩ ⟨le_rfl, ha1 _⟩ ((hzσ 1).trans (ha3 _).symm)) h1.ne'
    · exact h2
    · exact absurd (e2 ⟨e1 ▸ (ha1 (k + 1)).le, h2⟩ ⟨le_rfl, hmon _ (ha4 0) _ h01⟩ ((ha3 _).trans (hzσ 0).symm)) (e1 ▸ (ha1 (k + 1)).ne')
  have e4 : z '' Icc (a (k + 1)) (a (k + 2)) = z '' Icc (a 0) (a 1) := by
    rw [← e1, ← e3]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, hr, rfl⟩ := himg t ht
      exact ⟨r, hr, (hpos r (hFI r hr).1).symm⟩
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨σ r, ⟨hF.mono.monotoneOn (hFI _ ⟨le_rfl, h01.le⟩) (hFI r hr) hr.1, hF.mono.monotoneOn (hFI r hr) (hFI _ ⟨h01.le, le_rfl⟩) hr.2⟩,
        hpos r (hFI r hr).1⟩
  refine R.no_equal h01 ((ha3 0).trans (ha3 1).symm) (ha2 0) (ha1 1) ((ha3 1).trans (ha3 2).symm) (ha2 1) (hycO 1) ?_
  exact Subset.antisymm (by rw [← e4]; exact hO' k) (hO 0)

end Rcv

end IGBlueprint.Lib.N53_1Fin
