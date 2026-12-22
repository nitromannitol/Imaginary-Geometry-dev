import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N24_3FinStrip

/-!
# Node 27.1: arguments of divided differences, and of the chords of an arc

`lift_lim`: a continuous argument on a convex set has a limit wherever its complex number does.
`exists_pair`: a continuous argument of the divided differences of a conformal map, with prescribed
values on the diagonal. `chord_lift`: the argument of the chords of an arc that crosses the
half-plane from `0` to a real point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1

theorem lift_lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S)
    {a : E → ℝ} (ha : ContinuousOn a S)
    {q : E → ℂ} (hq : ContinuousOn q S) (hl : ∀ z ∈ S, ArgOf (a z) (q z)) {z₀ : E} {q₀ : ℂ}
    (hz₀ : z₀ ∈ closure S) (h0 : q₀ ≠ 0) (ht : Tendsto q (𝓝[S] z₀) (𝓝 q₀)) :
    ∃ a₀, ArgOf a₀ q₀ ∧ Tendsto a (𝓝[S] z₀) (𝓝 a₀) := by
  have h1 : Tendsto (fun z => q z / q₀) (𝓝[S] z₀) (𝓝 1) := by
    have := ht.div_const q₀
    rwa [div_self h0] at this
  have h2 : ∀ᶠ z in 𝓝[S] z₀, q z / q₀ ∈ Complex.slitPlane :=
    h1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 h2
  have hSr : Convex ℝ (Metric.ball z₀ r ∩ S) := (convex_ball z₀ r).inter hS
  have hne : (Metric.ball z₀ r ∩ S).Nonempty := by
    rw [Metric.mem_closure_iff] at hz₀
    obtain ⟨b, hb, hd⟩ := hz₀ r hr
    exact ⟨b, by rwa [Metric.mem_ball, dist_comm], hb⟩
  obtain ⟨z₁, hz₁⟩ := hne
  have hint : ∀ z ∈ Metric.ball z₀ r ∩ S,
      ∃ j : ℤ, a z - ((q z / q₀).arg + q₀.arg) = j * fullTurn := fun z hz => by
    have h3 : q z / q₀ ≠ 0 := div_ne_zero (hl z hz.2).1 h0
    have h4 := N27_2.arg_mul (argOf_arg h3) (argOf_arg h0)
    rw [div_mul_cancel₀ _ h0] at h4
    exact argOf_diff (hl z hz.2) h4
  have hc : ContinuousOn (fun z => a z - ((q z / q₀).arg + q₀.arg)) (Metric.ball z₀ r ∩ S) := by
    refine (ha.mono inter_subset_right).sub (ContinuousOn.add (fun z hz => ?_) continuousOn_const)
    have h5 : ContinuousWithinAt (fun z => q z / q₀) (Metric.ball z₀ r ∩ S) z :=
      (hq.mono inter_subset_right).div_const q₀ z hz
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => q z / q₀) (g := Complex.arg)
      (Complex.continuousAt_arg (hr' hz)) h5
  obtain ⟨n, hn⟩ := hint z₁ hz₁
  refine ⟨q₀.arg + n * fullTurn, (argOf_add_int_mul n).2 (argOf_arg h0), ?_⟩
  have h5 : Tendsto (fun z => (q z / q₀).arg + (q₀.arg + n * fullTurn)) (𝓝[S] z₀)
      (𝓝 (q₀.arg + n * fullTurn)) := by
    have h6 := ((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1).add_const
      (q₀.arg + n * fullTurn)
    rwa [Complex.arg_one, zero_add] at h6
  refine h5.congr' ?_
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨r, hr, Subset.rfl⟩] with z hz
  have h7 := connected_turn_constant hSr.isPreconnected hc hint hz hz₁
  beta_reduce at h7
  rw [hn] at h7
  linarith

theorem dd_ne {S : Set ℂ} (hS : IsOpen S) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g S) (hi : InjOn g S)
    {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) : N4_2.dd g z w ≠ 0 := by
  unfold N4_2.dd
  split_ifs with he
  · exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hS hg hi hw
  · exact div_ne_zero (sub_ne_zero.2 (hi.ne hz hw he)) (sub_ne_zero.2 he)

theorem dd_self (g : ℂ → ℂ) (z : ℂ) : N4_2.dd g z z = deriv g z := by unfold N4_2.dd; simp

theorem exists_pair {S : Set ℂ} (hS : IsOpen S) (hv : Convex ℝ S) (hne : S.Nonempty) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g S) (hi : InjOn g S) {a : ℂ → ℝ} (ha : ContinuousOn a S)
    (hl : ∀ z ∈ S, ArgOf (a z) (deriv g z)) :
    ∃ A : ℂ × ℂ → ℝ, ContinuousOn A (S ×ˢ S) ∧ (∀ p ∈ S ×ˢ S, ArgOf (A p) (N4_2.dd g p.1 p.2)) ∧
      ∀ z ∈ S, A (z, z) = a z := by
  have ho : IsOpen (S ×ˢ S : Set (ℂ × ℂ)) := hS.prod hS
  have hvv : Convex ℝ (S ×ˢ S : Set (ℂ × ℂ)) := hv.prod hv
  have hc : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd g p.1 p.2) (S ×ˢ S) := N4_2.continuousOn_dd hS hg
  obtain ⟨z₀, hz₀⟩ := hne
  have : ContractibleSpace (S ×ˢ S : Set (ℂ × ℂ)) := hvv.contractibleSpace ⟨(z₀, z₀), hz₀, hz₀⟩
  obtain ⟨l, hlc, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := (S ×ˢ S : Set (ℂ × ℂ)))
    (show SimplyConnectedSpace (S ×ˢ S : Set (ℂ × ℂ)) from inferInstance) ho hc (by
      rintro ⟨p, hp, h⟩; exact dd_ne hS hg hi hp.1 hp.2 h)
  have harg : ∀ p ∈ (S ×ˢ S : Set (ℂ × ℂ)), ArgOf (l p).im (N4_2.dd g p.1 p.2) :=
    fun p hp => argOf_im (he hp)
  have hint : ∀ z ∈ S, ∃ j : ℤ, (l (z, z)).im - a z = j * fullTurn := fun z hz => by
    have := harg (z, z) ⟨hz, hz⟩
    rw [dd_self] at this
    exact argOf_diff this (hl z hz)
  have hdc : ContinuousOn (fun z => (l (z, z)).im - a z) S :=
    (Complex.continuous_im.comp_continuousOn (hlc.comp (f := fun z : ℂ => (z, z)) (by fun_prop)
      fun z hz => ⟨hz, hz⟩)).sub ha
  obtain ⟨n, hn⟩ := hint z₀ hz₀
  refine ⟨fun p => (l p).im + ((-n : ℤ) : ℝ) * fullTurn,
    (Complex.continuous_im.comp_continuousOn hlc).add continuousOn_const,
    fun p hp => (argOf_add_int_mul _).2 (harg p hp), fun z hz => ?_⟩
  have h7 := connected_turn_constant hv.isPreconnected hdc hint hz hz₀
  beta_reduce at h7
  rw [hn] at h7
  push_cast
  linarith

/-! ### Chords of an arc -/

section Chord

variable {c : ℝ → ℂ} {b x : ℝ}

/-- The arc prolonged below the real line at both ends. -/
def prol (c : ℝ → ℂ) (b x t : ℝ) : ℂ :=
  if t < 0 then t * Complex.I else if t ≤ b then c t else x - (t - b : ℝ) * Complex.I

variable (hb : 0 < b) (hc : ContinuousOn c (Icc 0 b)) (hi : InjOn c (Icc 0 b)) (h0 : c 0 = 0)
  (h1 : c b = x) (hx : x ≠ 0) (hH : ∀ t ∈ Ioo 0 b, c t ∈ H)

theorem prol_neg {t : ℝ} (ht : t < 0) : prol c b x t = t * Complex.I := by
  unfold prol; rw [ite_eq_left ht]

theorem prol_mid {t : ℝ} (ht : t ∈ Icc 0 b) : prol c b x t = c t := by
  unfold prol; rw [ite_eq_right (not_lt.2 ht.1), ite_eq_left ht.2]

theorem prol_big (hb : 0 < b) {t : ℝ} (ht : b < t) :
    prol c b x t = x - (t - b : ℝ) * Complex.I := by
  unfold prol; rw [ite_eq_right (not_lt.2 (hb.trans ht).le), ite_eq_right (not_le.2 ht)]

include hb hc h0 h1 in
theorem prol_cont : Continuous (prol c b x) := by
  have e : prol c b x = fun t => if t ≤ 0 then ((min t 0 : ℝ) : ℂ) * Complex.I else
      if t ≤ b then c (min (max t 0) b) else x - ((max t b) - b : ℝ) * Complex.I := by
    funext t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · rw [prol_neg ht, ite_eq_left ht.le, min_eq_left ht.le]
    · subst ht
      rw [prol_mid ⟨le_rfl, hb.le⟩, h0]; simp
    · rw [ite_eq_right (not_le.2 ht)]
      by_cases htb : t ≤ b
      · rw [prol_mid ⟨ht.le, htb⟩, ite_eq_left htb, max_eq_left ht.le, min_eq_left htb]
      · rw [prol_big hb (not_le.1 htb), ite_eq_right htb, max_eq_left (not_le.1 htb).le]
  rw [e]
  have hcl : Continuous fun t : ℝ => c (min (max t 0) b) :=
    hc.comp_continuous (by fun_prop) fun t => ⟨le_min (le_max_right _ _) hb.le, min_le_right _ _⟩
  refine Continuous.if_le (by fun_prop) (Continuous.if_le hcl (by fun_prop) continuous_id
    continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
  · have : t = b := ht
    subst this
    rw [max_eq_left hb.le, min_self, h1]; simp
  · have : t = 0 := ht
    subst this
    rw [ite_eq_left hb.le]; simp [h0, hb.le]

include hH h0 h1 in
theorem arc_im {t : ℝ} (ht : t ∈ Icc 0 b) : 0 ≤ (c t).im := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, h0]; simp
  · rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', h1]; simp
    · exact (hH t ⟨h, h'⟩).le

include hb hi h0 h1 hx hH in
theorem prol_inj : Function.Injective (prol c b x) := by
  have key : ∀ s t : ℝ, s < t → prol c b x s ≠ prol c b x t := by
    intro s t hst he
    rcases lt_or_ge s 0 with hs | hs
    · rw [prol_neg hs] at he
      rcases lt_or_ge t 0 with ht | ht
      · rw [prol_neg ht] at he
        have := congrArg Complex.im he
        simp at this; exact hst.ne this
      · rcases le_or_gt t b with htb | htb
        · rw [prol_mid ⟨ht, htb⟩] at he
          have := congrArg Complex.im he
          have h2 := arc_im h0 h1 hH ⟨ht, htb⟩
          simp at this; linarith
        · rw [prol_big hb htb] at he
          have := congrArg Complex.re he
          simp at this; exact hx this.symm
    · have ht : 0 < t := hs.trans_lt hst
      rcases le_or_gt t b with htb | htb
      · rw [prol_mid ⟨hs, hst.le.trans htb⟩, prol_mid ⟨ht.le, htb⟩] at he
        exact hst.ne (hi ⟨hs, hst.le.trans htb⟩ ⟨ht.le, htb⟩ he)
      · rw [prol_big hb htb] at he
        have h3 := congrArg Complex.im he
        rcases le_or_gt s b with hsb | hsb
        · rw [prol_mid ⟨hs, hsb⟩] at h3
          have h2 := arc_im h0 h1 hH ⟨hs, hsb⟩
          simp at h3; linarith
        · rw [prol_big hb hsb] at h3
          simp at h3; exact hst.ne h3
  intro s t he
  rcases lt_trichotomy s t with h | h | h
  · exact absurd he (key s t h)
  · exact h
  · exact absurd he.symm (key t s h)

include hb hc hi h0 h1 hx hH in
/-- **The argument of the chords.** -/
theorem chord_lift : ∃ l : ℝ × ℝ → ℝ, ContinuousOn l {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < b} ∧
    (∀ p : ℝ × ℝ, 0 < p.1 → p.1 < p.2 → p.2 < b → ArgOf (l p) (c p.2 - c p.1)) ∧
    (∀ t ∈ Ioo 0 b, Tendsto (fun u => l (u, t)) (𝓝[>] 0) (𝓝 (c t).arg)) ∧
    ∀ u ∈ Ioo 0 b, Tendsto (fun t => l (u, t)) (𝓝[<] b)
      (𝓝 ((x - c u).arg + if x < 0 then fullTurn else 0)) := by
  set C := prol c b x with hC
  have hCc : Continuous C := prol_cont hb hc h0 h1
  have hCi : Function.Injective C := prol_inj hb hi h0 h1 hx hH
  let D : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hDo : IsOpen D := isOpen_lt continuous_fst continuous_snd
  have hDv : Convex ℝ D := by
    have h3 : D = (fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' Ioi 0 := by ext p; simp [D]
    rw [h3]
    exact (convex_Ioi (0 : ℝ)).is_linear_preimage
      ⟨fun p q => by simp; ring, fun r p => by simp; ring⟩
  have hB : ContinuousOn (fun p : ℝ × ℝ => C p.2 - C p.1) D := by fun_prop
  have hB0 : ∀ p ∈ D, C p.2 - C p.1 ≠ 0 := fun p hp => sub_ne_zero.2 (hCi.ne (ne_of_gt hp))
  obtain ⟨L, hLc, hLe⟩ := exists_lift hDo hDv ⟨(0, 1), show (0 : ℝ) < 1 from one_pos⟩ hB hB0
  have hlift : ∀ p ∈ D, ArgOf (L p).im (C p.2 - C p.1) := fun p hp => argOf_im (hLe p hp)
  have hLi : ContinuousOn (fun p => (L p).im) D := Complex.continuous_im.comp_continuousOn hLc
  have ho : ((-2, -1) : ℝ × ℝ) ∈ D := by show (-2 : ℝ) < -1; norm_num
  obtain ⟨n, hn⟩ := argOf_diff (hlift _ ho) (argOf_arg (hB0 _ ho))
  let l : ℝ × ℝ → ℝ := fun p => (L p).im + ((-n : ℤ) : ℝ) * fullTurn
  have hlc : ContinuousOn l D := hLi.add continuousOn_const
  have hla : ∀ p ∈ D, ArgOf (l p) (C p.2 - C p.1) := fun p hp => (argOf_add_int_mul _).2 (hlift p hp)
  have hl0 : l (-2, -1) = (C (-1) - C (-2)).arg := by
    show (L (-2, -1)).im + ((-n : ℤ) : ℝ) * fullTurn = _
    push_cast; beta_reduce at hn; linarith
  have hD : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < p.2 → p.2 < b → p ∈ D := fun p _ h _ => h
  -- chords from below the line
  let R : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.1 < p.2 ∧ p.2 ≤ b}
  have hRv : Convex ℝ R := by
    have h3 : R = (Iio (0 : ℝ) ×ˢ Iic b) ∩ D := by
      ext p; simp only [R, D, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Iio, mem_Iic]; tauto
    rw [h3]; exact ((convex_Iio 0).prod (convex_Iic b)).inter hDv
  have hRim : ∀ p ∈ R, 0 < (C p.2 - C p.1).im := by
    rintro ⟨u, t⟩ ⟨h2, h3, h4⟩
    have h2' : u < 0 := h2
    have h3' : u < t := h3
    show 0 < (C t - C u).im
    rw [hC, prol_neg h2', Complex.sub_im]
    rcases lt_or_ge t 0 with ht | ht
    · rw [prol_neg ht]; simp; exact h3'
    · rw [prol_mid ⟨ht, h4⟩]
      have := arc_im h0 h1 hH ⟨ht, h4⟩
      simp; linarith
  have hprin : ∀ p ∈ R, l p = (C p.2 - C p.1).arg := by
    refine lift_unique hRv.isPreconnected (hlc.mono fun p hp => hp.2.1) (fun p hp => ?_)
      (fun p hp => hla p hp.2.1) (fun p hp => argOf_arg (hB0 p hp.2.1))
      (x₀ := (-2, -1)) ⟨by norm_num, by norm_num, by show (-1 : ℝ) ≤ b; linarith⟩ hl0
    exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × ℝ => C p.2 - C p.1) (g := Complex.arg)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (hRim p hp).ne')))
      (hB.mono (fun p hp => hp.2.1) p hp)
  -- the chords from the start
  have hstart : ∀ t ∈ Ioc 0 b, l (0, t) = (c t).arg := by
    intro t ht
    have h2 : Tendsto (fun u => l (u, t)) (𝓝[<] 0) (𝓝 (l (0, t))) :=
      ((hlc.continuousAt (hDo.mem_nhds (show ((0 : ℝ), t) ∈ D from ht.1))).tendsto.comp
        (Continuous.tendsto (by fun_prop : Continuous fun u : ℝ => (u, t)) 0)).mono_left
          nhdsWithin_le_nhds
    have h3 : Tendsto (fun u : ℝ => (c t - u * Complex.I).arg) (𝓝[<] 0) (𝓝 (c t).arg) := by
      have h4 : Tendsto (fun u : ℝ => c t - u * Complex.I) (𝓝[<] 0) (𝓝[{z | 0 ≤ z.im}] (c t)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun u : ℝ => c t - u * Complex.I := by fun_prop
          simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
        · filter_upwards [self_mem_nhdsWithin] with u hu
          have h5 := arc_im h0 h1 hH ⟨ht.1.le, ht.2⟩
          have hu' : u < 0 := hu
          show 0 ≤ (c t - u * Complex.I).im
          simp; linarith
      have h6 : ContinuousWithinAt Complex.arg {z | 0 ≤ z.im} (c t) := by
        rcases eq_or_lt_of_le ht.2 with h | h
        · rw [h, h1]
          rcases lt_or_gt_of_ne hx with h7 | h7
          · exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using h7) (by simp)
          · exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
              (Or.inl (by simpa using h7)))).continuousWithinAt
        · exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
            (Or.inr (ne_of_gt (hH t ⟨ht.1, h⟩))))).continuousWithinAt
      exact h6.tendsto.comp h4
    refine tendsto_nhds_unique h2 (h3.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u < 0 := hu
    rw [hprin (u, t) ⟨hu', hu'.trans ht.1, ht.2⟩, hC]
    show _ = (prol c b x t - prol c b x u).arg
    rw [prol_neg hu', prol_mid ⟨ht.1.le, ht.2⟩]
  refine ⟨l, hlc.mono fun p hp => hp.2.1, fun p h2 h3 h4 => ?_, fun t ht => ?_, fun u hu => ?_⟩
  · have h5 := hla p h3
    rwa [hC, prol_mid ⟨(h2.trans h3).le, h4.le⟩, prol_mid ⟨h2.le, (h3.trans h4).le⟩] at h5
  · rw [← hstart t ⟨ht.1, ht.2.le⟩]
    exact ((hlc.continuousAt (hDo.mem_nhds (show ((0 : ℝ), t) ∈ D from ht.1))).tendsto.comp
      (Continuous.tendsto (by fun_prop : Continuous fun u : ℝ => (u, t)) 0)).mono_left
        nhdsWithin_le_nhds
  · have h2 : l (u, b) = (x - c u).arg + if x < 0 then fullTurn else 0 := by
      have hsub : ∀ v ∈ Ioo 0 b, ((x : ℂ) - c v).im < 0 := fun v hv => by
        have : 0 < (c v).im := hH v hv
        simp; exact this
      have hD' : ∀ v ∈ Ioo 0 b, ((v, b) : ℝ × ℝ) ∈ D := fun v hv => hv.2
      have hla' : ∀ v ∈ Ioo 0 b, ArgOf (l (v, b)) (x - c v) := fun v hv => by
        have := hla (v, b) hv.2
        rwa [hC, prol_mid ⟨hb.le, le_rfl⟩, prol_mid ⟨hv.1.le, hv.2.le⟩, h1] at this
      have hint : ∀ v ∈ Ioo 0 b, ∃ j : ℤ, l (v, b) - ((x : ℂ) - c v).arg = j * fullTurn := fun v hv =>
        argOf_diff (hla' v hv) (argOf_arg fun h => by have := hsub v hv; rw [h] at this; simp at this)
      have hcont : ContinuousOn (fun v => l (v, b) - ((x : ℂ) - c v).arg) (Ioo 0 b) := by
        refine (hlc.comp (f := fun v : ℝ => (v, b)) (by fun_prop) hD').sub fun v hv => ?_
        have h5 : ContinuousWithinAt (fun v => (x : ℂ) - c v) (Ioo 0 b) v :=
          continuousWithinAt_const.sub ((hc.mono Ioo_subset_Icc_self) v hv)
        exact ContinuousAt.comp_continuousWithinAt (f := fun v => (x : ℂ) - c v) (g := Complex.arg)
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (hsub v hv).ne))) h5
      have hconst : ∀ v ∈ Ioo 0 b, l (v, b) - ((x : ℂ) - c v).arg = l (u, b) - ((x : ℂ) - c u).arg :=
        fun v hv => connected_turn_constant (convex_Ioo 0 b).isPreconnected hcont hint hv hu
      have h3 : Tendsto (fun v => l (v, b)) (𝓝[>] 0) (𝓝 (x : ℂ).arg) := by
        have h4 := hstart b ⟨hb, le_rfl⟩
        rw [h1] at h4
        rw [← h4]
        exact ((hlc.continuousAt (hDo.mem_nhds (show ((0 : ℝ), b) ∈ D from hb))).tendsto.comp
          (Continuous.tendsto (by fun_prop : Continuous fun u : ℝ => (u, b)) 0)).mono_left
            nhdsWithin_le_nhds
      have hev : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
      have h5 : Tendsto (fun v => (x : ℂ) - c v) (𝓝[>] 0) (𝓝[{z | z.im < 0}] (x : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun v hv => hsub v hv⟩
        have h6 : Tendsto c (𝓝[>] 0) (𝓝 0) := by
          have := (hc 0 ⟨le_rfl, hb.le⟩).tendsto
          rw [h0] at this
          exact this.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hb)
            Ioo_subset_Icc_self))
        simpa using h6.const_sub (x : ℂ)
      have h6 : Tendsto (fun v => ((x : ℂ) - c v).arg) (𝓝[>] 0)
          (𝓝 ((x : ℂ).arg - if x < 0 then fullTurn else 0)) := by
        rcases lt_or_gt_of_ne hx with h7 | h7
        · rw [ite_eq_left h7, Complex.arg_ofReal_of_neg h7]
          have h8 := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := (x : ℂ))
            (by simpa using h7) (by simp)
          have e : π - fullTurn = -π := by unfold fullTurn; ring
          rw [e]; exact h8.comp h5
        · rw [ite_eq_right (not_lt.2 h7.le), sub_zero]
          exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
            (Or.inl (by simpa using h7)))).tendsto.mono_left nhdsWithin_le_nhds).comp h5
      have h9 := (h3.sub h6).congr' (hev.mono fun v hv => hconst v hv)
      have := tendsto_nhds_unique h9 tendsto_const_nhds
      linarith
    rw [← h2]
    exact ((hlc.continuousAt (hDo.mem_nhds (show (u, b) ∈ D from hu.2))).tendsto.comp
      (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ => (u, t)) b)).mono_left
        nhdsWithin_le_nhds

end Chord

end IGBlueprint.Lib.N27_1Fin
