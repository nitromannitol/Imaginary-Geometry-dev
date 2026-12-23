import IGBlueprint.Lib.N43_3FinRstSec

/-!
# Node 44.2, step `EdgeStep`: the argument of the derivative at two real points

`two_lifts`: a univalent self-map `ζ` of the half-plane with real values `a`, `b` near the real points `u`, `v`. Along a continuous
argument of `ζ'` the limits at `u` and `v` differ by a full turn times `[b < a] - [v < u]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_3Fin.Rst

/-- The argument of a real number. -/
def sg (t : ℝ) : ℝ := if t < 0 then π else 0

theorem sg_arg (t : ℝ) : ((t : ℝ) : ℂ).arg = sg t := by
  unfold sg
  split_ifs with h
  · exact Complex.arg_ofReal_of_neg h
  · exact Complex.arg_ofReal_of_nonneg (not_lt.1 h)

/-- The map with its values at two real points. -/
def upd (ζ : ℂ → ℂ) (u v a b : ℝ) (w : ℂ) : ℂ := if w = u then a else if w = v then b else ζ w

section Pair

variable {ζ : ℂ → ℂ} {u v a b : ℝ}

theorem upd_H {w : ℂ} (hw : w ∈ H) : upd ζ u v a b w = ζ w := by
  have h : 0 < w.im := hw
  unfold upd
  rw [ite_eq_right (fun e => by rw [e] at h; simp at h), ite_eq_right (fun e => by rw [e] at h; simp at h)]

theorem upd_ev {w : ℂ} (hw : w ∈ H) : upd ζ u v a b =ᶠ[𝓝 w] ζ := by
  filter_upwards [H_open.mem_nhds hw] with y hy using upd_H hy

theorem upd_ds {p : ℂ × ℂ} (hp : p ∈ H ×ˢ H) : dslope (upd ζ u v a b) p.1 p.2 = dslope ζ p.1 p.2 := by
  by_cases h : p.2 = p.1
  · rw [h, dslope_same, dslope_same, (upd_ev hp.1).deriv_eq]
  · rw [dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field, upd_H hp.1, upd_H hp.2]

/-- The half-plane with two real points. -/
def T1 (u v : ℝ) : Set ℂ := insert (u : ℂ) (insert (v : ℂ) H)

def T2 (u v : ℝ) : Set (ℂ × ℂ) := {p | p.1 ∈ T1 u v ∧ p.2 ∈ T1 u v ∧ (p.1 = p.2 → p.1 ∈ H)}

theorem T1_cl {w : ℂ} (h : w ∈ T1 u v) : 0 ≤ w.im := by
  rcases h with rfl | rfl | h
  · simp
  · simp
  · exact le_of_lt (show 0 < w.im from h)

theorem T2_H : H ×ˢ H ⊆ T2 u v := fun _ hp => ⟨.inr (.inr hp.1), .inr (.inr hp.2), fun _ => hp.1⟩

theorem T2_swap {p : ℂ × ℂ} (h : p ∈ T2 u v) : p.swap ∈ T2 u v := ⟨h.2.1, h.1, fun e => e ▸ h.2.2 e.symm⟩

theorem T2_cl : T2 u v ⊆ closure (H ×ˢ H) := fun p hp => by
  rw [closure_prod_eq]; exact ⟨H_mem_closure (T1_cl hp.1), H_mem_closure (T1_cl hp.2.1)⟩

/-- What is assumed of the map at two different real points. -/
structure At (ζ : ℂ → ℂ) (u v a b : ℝ) : Prop where
  diff : DifferentiableOn ℂ ζ H
  maps : MapsTo ζ H H
  inj : InjOn ζ H
  ne : u ≠ v
  ne' : a ≠ b
  limu : Tendsto ζ (𝓝[H] (u : ℂ)) (𝓝 (a : ℂ))
  limv : Tendsto ζ (𝓝[H] (v : ℂ)) (𝓝 (b : ℂ))
  slu : ∃ c : ℝ, 0 < c ∧ Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] ((u : ℂ), (u : ℂ))) (𝓝 (c : ℂ))
  slv : ∃ c : ℝ, 0 < c ∧ Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (𝓝[H ×ˢ H] ((v : ℂ), (v : ℂ))) (𝓝 (c : ℂ))

theorem At.symm (h : At ζ u v a b) : At ζ v u b a := ⟨h.diff, h.maps, h.inj, h.ne.symm, h.ne'.symm, h.limv, h.limu, h.slv, h.slu⟩

theorem upd_u : upd ζ u v a b u = a := by unfold upd; rw [ite_eq_left rfl]

theorem upd_v (h : u ≠ v) : upd ζ u v a b v = b := by
  unfold upd; rw [ite_eq_right (fun e => h (Complex.ofReal_injective e).symm), ite_eq_left rfl]

theorem At.lim_upd (h : At ζ u v a b) {w : ℂ} (hw : w ∈ T1 u v) : ContinuousWithinAt (upd ζ u v a b) H w := by
  have h1 : ∀ y : ℝ, ∀ x : ℝ, upd ζ u v a b y = x → Tendsto ζ (𝓝[H] (y : ℂ)) (𝓝 (x : ℂ)) → ContinuousWithinAt (upd ζ u v a b) H y :=
    fun y x e hl => by
      show Tendsto _ _ (𝓝 _)
      rw [e]
      refine hl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using (upd_H hz).symm
  rcases hw with rfl | rfl | hw
  · exact h1 _ _ upd_u h.limu
  · exact h1 _ _ (upd_v h.ne) h.limv
  · exact ((h.diff.continuousOn.continuousAt (H_open.mem_nhds hw)).congr (upd_ev hw).symm).continuousWithinAt

theorem At.cont_upd (h : At ζ u v a b) : ContinuousOn (upd ζ u v a b) (T1 u v) := by
  intro w hw
  have h1 := h.lim_upd hw
  have e : T1 u v = H ∪ ({(u : ℂ)} ∪ {(v : ℂ)}) := by
    unfold T1; ext y; simp only [mem_insert_iff, mem_union, mem_singleton_iff]; tauto
  rw [e]
  refine h1.union (ContinuousWithinAt.union ?_ ?_)
  · by_cases hwu : w = u
    · rw [hwu]; exact continuousWithinAt_singleton
    · exact continuousWithinAt_of_notMem_closure (by rw [closure_singleton]; exact hwu)
  · by_cases hwu : w = v
    · rw [hwu]; exact continuousWithinAt_singleton
    · exact continuousWithinAt_of_notMem_closure (by rw [closure_singleton]; exact hwu)

theorem At.upd_im (h : At ζ u v a b) {w : ℂ} (hw : w ∈ T1 u v) : 0 ≤ (upd ζ u v a b w).im := by
  rcases hw with rfl | rfl | hw
  · rw [upd_u]; simp
  · rw [upd_v h.ne]; simp
  · rw [upd_H hw]; exact le_of_lt (show 0 < (ζ w).im from h.maps hw)

theorem At.inj_upd (h : At ζ u v a b) : InjOn (upd ζ u v a b) (T1 u v) := by
  have hr : ∀ w ∈ H, ∀ x : ℝ, upd ζ u v a b w ≠ x := fun w hw x e => by
    have h1 : 0 < (ζ w).im := h.maps hw
    rw [upd_H hw] at e; rw [e] at h1; simp at h1
  have hab : ((a : ℝ) : ℂ) ≠ b := fun e => h.ne' (Complex.ofReal_injective e)
  rintro w hw y hy e
  rcases hw with rfl | rfl | hw <;> rcases hy with rfl | rfl | hy
  · rfl
  · rw [upd_u, upd_v h.ne] at e; exact absurd e hab
  · rw [upd_u] at e; exact absurd e.symm (hr y hy a)
  · rw [upd_u, upd_v h.ne] at e; exact absurd e.symm hab
  · rfl
  · rw [upd_v h.ne] at e; exact absurd e.symm (hr y hy b)
  · rw [upd_u] at e; exact absurd e (hr w hw a)
  · rw [upd_v h.ne] at e; exact absurd e (hr w hw b)
  · rw [upd_H hw, upd_H hy] at e; exact h.inj hw hy e

/-- **The argument of the secants**, also from the two real points. -/
theorem At.exists_sec (h : At ζ u v a b) : ∃ A : ℂ × ℂ → ℝ, ContinuousOn A (T2 u v) ∧
    (∀ p ∈ T2 u v, ArgOf (A p) (dslope (upd ζ u v a b) p.1 p.2)) ∧ ∀ p ∈ T2 u v, A p = A p.swap := by
  set g := upd ζ u v a b with hg
  have hne : ∀ p ∈ T2 u v, dslope g p.1 p.2 ≠ 0 := fun p hp => by
    by_cases e : p.2 = p.1
    · have h1 := hp.2.2 e.symm
      have h2 : p ∈ H ×ˢ H := ⟨h1, e ▸ h1⟩
      rw [upd_ds h2]
      exact N29_5Fin.dslope_ne_zero H_open h.diff h.inj h2.1 h2.2
    · rw [dslope_of_ne _ e, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun e' => e (h.inj_upd hp.2.1 hp.1 e')) (sub_ne_zero.2 e)
  have hdH : DifferentiableOn ℂ g H := h.diff.congr fun w hw => upd_H hw
  have hcont : ContinuousOn (fun p : ℂ × ℂ => dslope g p.1 p.2) (T2 u v) := fun p hp => by
    by_cases e : p.2 = p.1
    · have h1 := hp.2.2 e.symm
      have h2 : p ∈ H ×ˢ H := ⟨h1, e ▸ h1⟩
      exact ((N29_5Fin.continuousOn_dslope H_open hdH).continuousAt ((H_open.prod H_open).mem_nhds h2)).continuousWithinAt
    · have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => (g q.2 - g q.1) / (q.2 - q.1)) (T2 u v) p := by
        refine ContinuousWithinAt.div ?_ (continuous_snd.sub continuous_fst).continuousWithinAt (sub_ne_zero.2 e)
        exact ((h.cont_upd p.2 hp.2.1).comp continuousWithinAt_snd fun q hq => hq.2.1).sub
          ((h.cont_upd p.1 hp.1).comp continuousWithinAt_fst fun q hq => hq.1)
      refine h1.congr_of_eventuallyEq ?_ (by rw [dslope_of_ne _ e, slope_def_field])
      have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.2 ≠ q.1 :=
        (continuous_snd.sub continuous_fst).continuousAt.eventually_ne (sub_ne_zero.2 e) |>.mono fun q hq => sub_ne_zero.1 hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with q hq
      rw [dslope_of_ne _ hq, slope_def_field]
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (convex_H.prod convex_H) (H_open.prod H_open) (H_nonempty.prod H_nonempty)
    (hcont.mono T2_H) (fun p hp => hne p (T2_H hp))
  obtain ⟨m, hmc, hme, -⟩ := N29_5Fin.extend_log (ℓ := ℓ) T2_H T2_cl hcont hne hℓ he (by
    intro b _ U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ball b ε, ball_mem_nhds b hε, hεU, ((convex_ball b ε).inter (convex_H.prod convex_H)).isPreconnected⟩)
  have hma : ∀ p ∈ T2 u v, ArgOf (m p).im (dslope g p.1 p.2) := fun p hp => by
    rw [← hme _ hp]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hmi : ContinuousOn (fun p => (m p).im) (T2 u v) := Complex.continuous_im.comp_continuousOn hmc
  have hpre : IsPreconnected (T2 u v) := (convex_H.prod convex_H).isPreconnected.subset_closure T2_H T2_cl
  obtain ⟨j, hj⟩ := arg_const hpre hmi (y := fun p => (m p.swap).im) (hmi.comp continuous_swap.continuousOn fun p hp => T2_swap hp)
    hma fun p hp => by rw [N29_5Fin.dslope_symm]; exact hma _ (T2_swap hp)
  refine ⟨fun p => (m p).im, hmi, hma, fun p hp => ?_⟩
  obtain ⟨w, hw⟩ := H_nonempty
  have h1 := hj (w, w) (T2_H ⟨hw, hw⟩)
  have h2 : (j : ℝ) * (2 * π) = 0 := by simp only [Prod.swap_prod_mk] at h1; linarith
  have h3 := hj p hp
  rwa [h2, add_zero] at h3

theorem arg_real {t : ℝ} (ht : t ≠ 0) {l : Filter ℂ} {f : ℂ → ℂ} (hf : Tendsto f l (𝓝 (t : ℂ))) (hi : ∀ᶠ w in l, 0 ≤ (f w).im) :
    Tendsto (fun w => (f w).arg) l (𝓝 (sg t)) := by
  rw [← sg_arg]
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  refine (contOn_arg (t : ℂ) ⟨by simp, h0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hf, ?_⟩)
  filter_upwards [hi, hf.eventually_ne h0] with w h1 h2 using ⟨h1, h2⟩

/-- **The secants from the point `u`.** -/
theorem At.from_u (h : At ζ u v a b) {A : ℂ × ℂ → ℝ} (hA : ContinuousOn A (T2 u v))
    (ha : ∀ p ∈ T2 u v, ArgOf (A p) (dslope (upd ζ u v a b) p.1 p.2)) :
    ∃ k : ℤ, Tendsto (fun w => A (w, w)) (𝓝[H] (u : ℂ)) (𝓝 (k * (2 * π))) ∧ A ((u : ℂ), (v : ℂ)) = sg (b - a) - sg (v - u) + k * (2 * π) := by
  set g := upd ζ u v a b with hg
  obtain ⟨c, hc, hs⟩ := h.slu
  have h1 : ∀ᶠ p in 𝓝[H ×ˢ H] ((u : ℂ), (u : ℂ)), 0 < (dslope ζ p.1 p.2).re :=
    ((Complex.continuous_re.tendsto _).comp hs).eventually (lt_mem_nhds (by simpa using hc))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set N : Set (ℂ × ℂ) := ball ((u : ℂ), (u : ℂ)) ε ∩ H ×ˢ H with hN
  have hNp : ∀ p ∈ N, 0 < (dslope g p.1 p.2).re := fun p hp => by rw [upd_ds hp.2]; exact hεs hp
  have hNc : IsPreconnected N := ((convex_ball _ _).inter (convex_H.prod convex_H)).isPreconnected
  have hdc : ContinuousOn (fun p : ℂ × ℂ => dslope g p.1 p.2) N :=
    ((N29_5Fin.continuousOn_dslope H_open h.diff).congr fun p hp => upd_ds hp).mono inter_subset_right
  obtain ⟨k, hk⟩ := arg_const hNc (hA.mono fun p hp => T2_H hp.2) (y := fun p => (dslope g p.1 p.2).arg)
    (fun p hp => ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope g p.1 p.2) (x := p)
      (Complex.continuousAt_arg (Or.inl (hNp p hp))) (hdc p hp)) (fun p hp => ha p (T2_H hp.2))
    (fun p hp => argOf_principal fun e => by have := hNp p hp; rw [e] at this; simp at this)
  have hNb : ∀ w ∈ H, dist w (u : ℂ) < ε → ∀ w' ∈ H, dist w' (u : ℂ) < ε → (w, w') ∈ N := fun w hw h1 w' hw' h2 =>
    ⟨by rw [mem_ball, Prod.dist_eq]; exact max_lt h1 h2, hw, hw'⟩
  refine ⟨k, ?_, ?_⟩
  · have h2 : Tendsto (fun w : ℂ => (w, w)) (𝓝[H] (u : ℂ)) (𝓝[H ×ˢ H] ((u : ℂ), (u : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw using ⟨hw, hw⟩
    have h3 : Tendsto (fun w : ℂ => (dslope ζ w w).arg) (𝓝[H] (u : ℂ)) (𝓝 0) := by
      have h4 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto.comp (hs.comp h2)
      rwa [Complex.arg_ofReal_of_nonneg hc.le] at h4
    have h4 := h3.add_const ((k : ℝ) * (2 * π))
    rw [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (u : ℂ) hε)] with w hw hw'
    have h5 := hNb w hw hw' w hw hw'
    rw [hk _ h5, upd_ds h5.2]
  · -- the secants from `u`
    have hT : ∀ w ∈ insert (v : ℂ) H, ((u : ℂ), w) ∈ T2 u v ∧ w ≠ u := fun w hw => by
      have hne : w ≠ u := by
        rcases hw with rfl | hw
        · exact fun e => h.ne (Complex.ofReal_injective e).symm
        · intro e; have h1 : 0 < w.im := hw; rw [e] at h1; simp at h1
      exact ⟨⟨.inl rfl, .inr hw, fun e => absurd e.symm hne⟩, hne⟩
    set B : ℂ → ℝ := fun w => (g w - a).arg - (w - u).arg with hB
    have hin : ∀ w ∈ insert (v : ℂ) H, g w - a ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} ∧ w - u ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun w hw => by
      have h1 := hT w hw
      have h2 := h.upd_im h1.1.2.1
      have h3 := T1_cl h1.1.2.1
      refine ⟨⟨by simpa using h2, sub_ne_zero.2 fun e => h1.2 (h.inj_upd h1.1.2.1 (.inl rfl) (e.trans upd_u.symm))⟩, by simpa using h3, sub_ne_zero.2 h1.2⟩
    have hBc : ContinuousOn B (insert (v : ℂ) H) :=
      (contOn_arg.comp ((h.cont_upd.mono fun w hw => .inr hw).sub continuousOn_const) fun w hw => (hin w hw).1).sub
        (contOn_arg.comp (f := fun w : ℂ => w - u) (by fun_prop) fun w hw => (hin w hw).2)
    have hpre : IsPreconnected (insert (v : ℂ) H) := convex_H.isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset (H_mem_closure (by simp)) subset_closure)
    obtain ⟨k', hk'⟩ := arg_const hpre (x := fun w => A ((u : ℂ), w)) (hA.comp (f := fun w : ℂ => ((u : ℂ), w)) (by fun_prop) fun w hw => (hT w hw).1)
      hBc (fun w hw => ha _ (hT w hw).1) (fun w hw => by
        have h2 : dslope g ((u : ℂ), w).1 ((u : ℂ), w).2 = (g w - a) / (w - u) := by
          show dslope g (u : ℂ) w = _
          rw [dslope_of_ne _ (hT w hw).2, slope_def_field, hg, upd_u]
        rw [h2]
        exact argOf_div (argOf_principal (hin w hw).1.2) (argOf_principal (hin w hw).2.2))
    have hv := hk' v (mem_insert _ _)
    have e1 : B v = sg (b - a) - sg (v - u) := by
      simp only [hB]
      rw [hg, upd_v h.ne, ← Complex.ofReal_sub, ← Complex.ofReal_sub, sg_arg, sg_arg]
    -- a point near `u`
    obtain ⟨w', hw', hw'H⟩ := mem_closure_iff_nhds.1 (H_mem_closure (y := (u : ℂ)) (by simp)) _ (ball_mem_nhds (u : ℂ) hε)
    have hw'T : w' ∈ insert (v : ℂ) H := .inr hw'H
    have h5 := hk' w' hw'T
    have hlim : Tendsto (fun w : ℂ => A (w, w')) (𝓝[H] (u : ℂ)) (𝓝 (A ((u : ℂ), w'))) := by
      refine (hA _ (hT w' hw'T).1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using T2_H ⟨hw, hw'H⟩
    have hbd : |A ((u : ℂ), w') - k * (2 * π)| ≤ π / 2 := by
      have hnb : (𝓝[H] (u : ℂ)).NeBot := nhds_H_neBot (by simp)
      refine le_of_tendsto (hlim.sub_const _).abs ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (u : ℂ) hε)] with w hw hwb
      have h6 := hNb w hw hwb w' hw'H hw'
      rw [hk _ h6, add_sub_cancel_right]
      exact (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hNp _ h6))).le
    have hBb : |B w'| ≤ π := by
      have h7 := arg_mem (hin w' hw'T).1.1
      have h8 := arg_mem (hin w' hw'T).2.1
      rw [abs_le]; constructor <;> simp only [hB] <;> linarith [h7.1, h7.2, h8.1, h8.2]
    have hkk : k' = k := by
      have hpi := Real.pi_pos
      rw [h5] at hbd
      have h9 : |((k' : ℝ) - k) * (2 * π)| < 2 * π := by
        rw [abs_le] at hbd hBb
        rw [abs_lt]; constructor <;> linarith [hbd.1, hbd.2, hBb.1, hBb.2]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h9
      have h10 : |(k' : ℝ) - k| < 1 := by
        by_contra hcon
        nlinarith [not_lt.1 hcon]
      have h11 : |k' - k| < 1 := by exact_mod_cast h10
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h11)
    rw [← hkk, ← e1]; exact hv

/-- **Two real points.** -/
theorem two_lifts (h : At ζ u v a b) {Λ : ℂ → ℝ} (hΛ : Lift H ζ Λ) {l : ℝ} (hu : Tendsto Λ (𝓝[H] (u : ℂ)) (𝓝 l)) :
    Tendsto Λ (𝓝[H] (v : ℂ)) (𝓝 (l + 2 * (sg (b - a) - sg (v - u)))) := by
  obtain ⟨A, h1, h2, h3⟩ := h.exists_sec
  obtain ⟨k, hk, hk'⟩ := h.from_u h1 h2
  have hT : T2 v u = T2 u v := by
    have : T1 v u = T1 u v := by unfold T1; exact insert_comm _ _ _
    unfold T2; rw [this]
  have hup : upd ζ v u b a = upd ζ u v a b := by
    funext w
    unfold upd
    have hne : ((u : ℝ) : ℂ) ≠ v := fun e => h.ne (Complex.ofReal_injective e)
    by_cases e : w = u
    · rw [e, ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e, ite_eq_right e]
  obtain ⟨j, hj, hj'⟩ := h.symm.from_u (A := A) (by rw [hT]; exact h1) (by rw [hT, hup]; exact h2)
  obtain ⟨m, hm⟩ := arg_const convex_H.isPreconnected (x := Λ) (y := fun w => A (w, w)) (z := deriv ζ) hΛ.1
    (h1.comp (f := fun w : ℂ => (w, w)) (by fun_prop) fun w hw => T2_H ⟨hw, hw⟩) hΛ.2 (fun w hw => by
      have := h2 (w, w) (T2_H ⟨hw, hw⟩)
      rwa [upd_ds (p := (w, w)) ⟨hw, hw⟩, dslope_same] at this)
  have hnu : (𝓝[H] (u : ℂ)).NeBot := nhds_H_neBot (by simp)
  have e1 : l = k * (2 * π) + m * (2 * π) := tendsto_nhds_unique hu ((hk.add_const _).congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw using (hm w hw).symm))
  have e2 : A ((u : ℂ), (v : ℂ)) = A ((v : ℂ), (u : ℂ)) :=
    h3 _ ⟨.inl rfl, .inr (.inl rfl), fun e => absurd (Complex.ofReal_injective e) h.ne⟩
  rw [hk', hj'] at e2
  have e3 : ∀ t : ℝ, t ≠ 0 → sg (-t) = π - sg t := fun t ht => by
    unfold sg
    rcases lt_or_gt_of_ne ht with h4 | h4
    · rw [ite_eq_left h4, ite_eq_right (by linarith)]; ring
    · rw [ite_eq_right (not_lt.2 h4.le), ite_eq_left (by linarith)]; ring
  have e4 := e3 (b - a) (sub_ne_zero.2 h.ne'.symm)
  have e5 := e3 (v - u) (sub_ne_zero.2 h.ne.symm)
  rw [neg_sub] at e4 e5
  rw [e4, e5] at e2
  have e6 : l + 2 * (sg (b - a) - sg (v - u)) = j * (2 * π) + m * (2 * π) := by rw [e1]; linarith
  rw [e6]
  refine (hj.add_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using (hm w hw).symm

end Pair

end IGBlueprint.Lib.N44_2Fin
