import IGBlueprint.Lib.N39_2FinTurn
import IGBlueprint.Lib.N43_2FinBar
import IGBlueprint.Lib.N36_1FinGate

/-!
# Node 39.2: after a contact the second path is not on the blocked side

`no_return`: if the rule `Tn` holds at all contacts near `x s = y t` and `y` may only cross from the side `e` to the other side,
then `y` is not on the side `e` at times just after `t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {k D : ℝ} {x y : ℝ → ℂ} {s t : ℝ}

/-- A path which stays on an arc near a time runs along it. -/
theorem no_run {a b : ℝ} (hβ : ContinuousOn x (Icc a b)) (hβi : InjOn x (Icc a b)) (hy : LocArc y t)
    (hs : s ∈ Icc a b) (hst : x s = y t) (h1 : ¬ Co x y s t) (h2 : ¬ Co x (neg y) s (-t)) :
    ¬ ∀ᶠ u in 𝓝 t, y u ∈ x '' Icc a b := by
  intro h
  obtain ⟨d, hd, hxc, hxi⟩ := hy
  obtain ⟨e, he, h3⟩ := Metric.eventually_nhds_iff_ball.1 h
  set c := min d (e / 2)
  have hc : 0 < c := lt_min hd (by linarith)
  have hsub : Icc (t - c) (t + c) ⊆ Icc (t - d) (t + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (e / 2)]) (by linarith [min_le_left d (e / 2)])
  have h4 : ∀ r ∈ Icc (t - c) (t + c), y r ∈ x '' Icc a b := fun r hr => h3 r (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, min_le_right d (e / 2)])
  let R := Function.invFunOn x (Icc a b) ∘ y
  have hR : ∀ r ∈ Icc (t - c) (t + c), x (R r) = y r := fun r hr => Function.invFunOn_eq (h4 r hr)
  have hRc : ContinuousOn R (Icc (t - c) (t + c)) :=
    ContinuousOn.comp (g := Function.invFunOn x (Icc a b)) (f := y) (t := x '' Icc a b)
      (N43_2Fin.continuousOn_inv isCompact_Icc hβ hβi) (hxc.mono hsub) fun r hr => h4 r hr
  have hRi : InjOn R (Icc (t - c) (t + c)) := fun p hp q hq he =>
    hxi (hsub hp) (hsub hq) (by rw [← hR p hp, ← hR q hq, he])
  have ht : t ∈ Icc (t - c) (t + c) := ⟨by linarith, by linarith⟩
  have hRt : R t = s := hβi (Function.invFunOn_mem (h4 t ht)) hs ((hR t ht).trans hst.symm)
  rcases hRc.strictMonoOn_of_injOn_Icc' (by linarith) hRi with hm | hm
  · refine h1 (N28_2Fin.Co.symm ⟨t + c, by linarith, R, hRt, ?_⟩)
    have h5 : Icc t (t + c) ⊆ Icc (t - c) (t + c) := Icc_subset_Icc (by linarith) le_rfl
    exact ⟨hRc.mono h5, hm.mono h5, fun r hr => hR r (h5 hr)⟩
  · refine h2 (N28_2Fin.Co.symm ⟨-t + c, by linarith, fun r => R (-r), by simpa using hRt, ?_⟩)
    have hn : ∀ r ∈ Icc (-t) (-t + c), -r ∈ Icc (t - c) (t + c) := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact ⟨hRc.comp continuousOn_neg hn, fun p hp q hq hpq => hm (hn q hq) (hn p hp) (by linarith),
      fun r hr => hR _ (hn r hr)⟩

/-- The line of a flattening is covered by the path. -/
theorem line_near {f : Flattening} (hf : f.straight (pass x) s) {d : ℝ} (hd : 0 < d)
    (hc : ContinuousOn x (Icc (s - d) (s + d)))
    (hm : StrictMonoOn (fun r => (f.F (x r)).re) (Icc (s - d) (s + d)))
    (hr : ∀ r ∈ Icc (s - d) (s + d), (f.F (x r)).im = 0) :
    ∀ᶠ v in 𝓝 (x s), (f.F v).im = 0 → v ∈ x '' Icc (s - d) (s + d) := by
  have h0 : f.F (x s) = 0 := hf.2.1
  have m0 : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have m1 : s - d ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
  have m2 : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  have ha : (f.F (x (s - d))).re < (f.F (x s)).re := hm m1 m0 (by linarith)
  have hb : (f.F (x s)).re < (f.F (x (s + d))).re := hm m0 m2 (by linarith)
  have hcR : Continuous fun v => (f.F v).re := Complex.continuous_re.comp f.F.continuous
  filter_upwards [hcR.continuousAt.eventually (Ioo_mem_nhds ha hb)] with v hv hv0
  have hgc : ContinuousOn (fun r => (f.F (x r)).re) (Icc (s - d) (s + d)) := hcR.comp_continuousOn hc
  obtain ⟨r, hr1, hr2⟩ := intermediate_value_Icc (by linarith : s - d ≤ s + d) hgc ⟨hv.1.le, hv.2.le⟩
  exact ⟨r, hr1, f.F.injective (Complex.ext hr2 (by rw [hr r hr1, hv0]))⟩

theorem height_op (f : Flattening) (e : Side) (b : Passage) (u : ℝ) : f.height e.opp b u = -f.height e b u := by
  unfold Flattening.height; rw [opp_sign]; ring

/-- **After a contact the second path is not on the blocked side.** -/
theorem no_return {e : Side} (hD : Dir k D e) (hst : x s = y t) (hx : ∀ᶠ r in 𝓝 s, ContinuousAt x r)
    (hy : ∀ᶠ u in 𝓝 t, LocArc y u)
    {N M : Set ℝ} (hN : N ∈ 𝓝 s) (hM : M ∈ 𝓝 t)
    (hT : ∀ r ∈ N, ∀ u ∈ M, x r = y u → Tn k D x y r u) :
    ∃ f : Flattening, f.straight (pass x) s ∧ ¬ ∃ᶠ u in 𝓝[>] t, 0 < f.height e (pass y) u := by
  obtain ⟨-, e₀, f, hf, h1, h2⟩ := hT s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hM) hst
  refine ⟨f, hf, fun hfr => ?_⟩
  have h3 : ∃ᶠ u in 𝓝[>] t, 0 < f.height e.opp (pass y) u := by
    rcases eq_or_ne e₀ e with rfl | hne
    · exact h1 hD
    · have he : e = e₀.opp := by cases e <;> cases e₀ <;> simp_all [Side.opp]
      refine absurd (h2 (he ▸ hD)) fun h4 => hfr (h4.mono fun u hu hu' => ?_)
      rw [he, height_op] at hu'
      linarith
  -- a short arc of `x`
  obtain ⟨-, hf0, N₁, hN₁, hmono, hreal⟩ := id hf
  obtain ⟨d, hd, hdN⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem (inter_mem hN hN₁) hx) (N36_1Fin.straight_near hf))
  rw [Real.closedBall_eq_Icc] at hdN
  have hxc : ContinuousOn x (Icc (s - d) (s + d)) := fun r hr => (hdN hr).1.2.continuousWithinAt
  have hxm : StrictMonoOn (fun r => (f.F (x r)).re) (Icc (s - d) (s + d)) := fun a ha b hb hab =>
    hmono (hdN ha).1.1.2 (hdN hb).1.1.2 hab
  have hxi : InjOn x (Icc (s - d) (s + d)) := fun a ha b hb hab => hxm.injOn ha hb (by
    show (f.F (x a)).re = (f.F (x b)).re
    rw [hab])
  have hline := line_near hf hd hxc hxm fun r hr => hreal r (hdN hr).1.1.2
  rw [hst] at hline
  -- a short time interval of `y`
  have hyt : ContinuousAt y t := hy.self_of_nhds.contAt
  obtain ⟨c, hc, hcM⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hM hy) (hyt.eventually hline))
  rw [Real.closedBall_eq_Icc] at hcM
  have hI : Ioo t (t + c) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (by linarith)
  obtain ⟨b, hb, hbI⟩ := (hfr.and_eventually hI).exists
  obtain ⟨a, ha, haI⟩ := (h3.and_eventually (Ioo_mem_nhdsGT hbI.1)).exists
  rw [height_op] at ha
  set g : ℝ → ℝ := fun u => f.height e (pass y) u with hg
  have hsubI : Icc a b ⊆ Icc (t - c) (t + c) := Icc_subset_Icc (by linarith [haI.1]) hbI.2.le
  have hgc : ContinuousOn g (Icc (t - c) (t + c)) := fun u hu =>
    (((Complex.continuous_im.comp f.F.continuous).continuousAt.comp (hcM hu).1.2.contAt).const_mul
      (-e.sign)).continuousWithinAt
  have hab : a < b := haI.2
  -- the last time on the free side
  let S := {u ∈ Icc a b | g u < 0}
  have haS : a ∈ S := ⟨⟨le_rfl, hab.le⟩, by show g a < 0; linarith⟩
  have hSb : BddAbove S := ⟨b, fun u hu => hu.1.2⟩
  set τ := sSup S with hτ
  have hτI : τ ∈ Icc a b := ⟨le_csSup hSb haS, csSup_le ⟨a, haS⟩ fun u hu => hu.1.2⟩
  have hafter : ∀ u ∈ Icc a b, τ < u → 0 ≤ g u := fun u hu h5 => by
    by_contra h6
    exact absurd (le_csSup hSb ⟨hu, not_le.1 h6⟩) (not_le.2 h5)
  have hgτ : ContinuousWithinAt g (Icc a b) τ := (hgc.mono hsubI) τ hτI
  have h5 : g τ ≤ 0 := by
    have h6 : τ ∈ closure S := csSup_mem_closure ⟨a, haS⟩ hSb
    exact closure_minimal (t := {u ∈ Icc a b | g u ≤ 0}) (fun u hu => ⟨hu.1, hu.2.le⟩)
      ((hgc.mono hsubI).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) h6 |>.2
  have hτb : τ < b := lt_of_le_of_ne hτI.2 fun h6 => by rw [h6] at h5; exact absurd hb (not_lt.2 h5)
  have h6 : g τ = 0 := by
    refine le_antisymm h5 ?_
    have h7 : Tendsto g (𝓝[Ioc τ b] τ) (𝓝 (g τ)) := hgτ.mono fun u hu => ⟨hτI.1.trans hu.1.le, hu.2⟩
    have h8 : (𝓝[Ioc τ b] τ).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hτb]; infer_instance
    exact ge_of_tendsto h7 (eventually_mem_nhdsWithin.mono fun u hu =>
      hafter u ⟨hτI.1.trans hu.1.le, hu.2⟩ hu.1)
  have hbefore : ∃ᶠ u in 𝓝[<] τ, 0 < f.height e.opp (pass y) u := by
    refine frequently_nhdsWithin_iff.2 (Filter.frequently_iff.2 fun {W} hW => ?_)
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 (csSup_mem_closure ⟨a, haS⟩ hSb) W hW
    refine ⟨u, hu, ?_, lt_of_le_of_ne (le_csSup hSb hu') fun h7 => ?_⟩
    · rw [height_op]; have := hu'.2; show 0 < -g u; linarith
    · have := hu'.2; rw [h7, h6] at this; exact lt_irrefl _ this
  -- zeros are contacts
  have hzero : ∀ u ∈ Icc a b, g u = 0 → y u ∈ x '' Icc (s - d) (s + d) := fun u hu h7 => by
    refine (hcM (hsubI hu)).2 ?_
    have h8 : -e.sign * (f.F (y u)).im = 0 := h7
    rcases sign_or e with h9 | h9 <;> rw [h9] at h8 <;> linarith
  have hright : ∃ᶠ u in 𝓝[>] τ, 0 < f.height e (pass y) u := by
    by_contra h7
    have h8 : ∀ᶠ u in 𝓝[>] τ, u ∈ Ioo τ b ∧ g u ≤ 0 :=
      (show ∀ᶠ u in 𝓝[>] τ, u ∈ Ioo τ b from Ioo_mem_nhdsGT hτb).and
        ((not_frequently.1 h7).mono fun u hu => not_lt.1 hu)
    obtain ⟨q, hq, h9⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h8
    have hq : τ < q := hq
    have h10 : ∀ u ∈ Ioo τ q, u ∈ Icc a b ∧ y u ∈ x '' Icc (s - d) (s + d) := fun u hu => by
      have h11 := h9 hu
      have h12 : u ∈ Icc a b := ⟨hτI.1.trans hu.1.le, h11.1.2.le⟩
      exact ⟨h12, hzero u h12 (le_antisymm h11.2 (hafter u h12 hu.1))⟩
    set u₀ := (τ + q) / 2
    have hu₀ : u₀ ∈ Ioo τ q := ⟨by simp only [u₀]; linarith, by simp only [u₀]; linarith⟩
    obtain ⟨h11, r, hr, hru⟩ := h10 u₀ hu₀
    have h12 := (hT r (hdN hr).1.1.1 u₀ (hcM (hsubI h11)).1.1 hru).nr
    exact no_run hxc hxi (hcM (hsubI h11)).1.2 hr hru h12.out h12.rev
      (mem_of_superset (Ioo_mem_nhds hu₀.1 hu₀.2) fun u hu => (h10 u hu).2)
  obtain ⟨r, hr, hrτ⟩ := hzero τ hτI h6
  obtain ⟨f', hf', hh⟩ := (hdN hr).2
  have h7 := (hT r (hdN hr).1.1.1 τ (hcM (hsubI hτI)).1.1 hrτ).nr.dir e.opp f' hf' ⟨?_, ?_⟩
  · have h8 := Dir.unique hD h7
    cases e <;> simp [Side.opp] at h8
  · exact hbefore.mono fun u hu => by rw [hh]; exact hu
  · have he : e.opp.opp = e := by cases e <;> rfl
    rw [he]
    exact hright.mono fun u hu => by rw [hh]; exact hu

end IGBlueprint.Lib.N39_2Fin
