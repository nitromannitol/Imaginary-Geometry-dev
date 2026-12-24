import IGBlueprint.Lib.N78_MzxLft
import IGBlueprint.Lib.N78_MzxStp
import IGBlueprint.Lib.N79_1FedMrgLin
import IGBlueprint.Lib.N79_1FedMrgTwn

/-!
# Node 78.1, `FactF`: the gap is the same at all contacts of one arc from one side

`Held a L κ`: the ray `a` with its curve `L` and the clock `κ`. `Arr`: the line `X` comes to `L` for the first time. `Sd`: it comes from the side `e` of the strip.
`arc_turn`: the number of turns between the secants of `a` and the flattening is one along the arc. `side_turn`: so is the number of turns between the turn function `Θ` and the
flattening on the side `e`. **`gap_same`**: one number `D` is the gap of all lines which come to the arc from the side `e`, for all fields.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass path_of)

/-- The ray `a` with its closed curve `L`: `L` ends on the wall and misses `0`. -/
structure Held (a : Passage) (L : Curve) (κ : ℝ → ℝ) : Prop where
  path : IsPath a
  off : a.offset = 0
  cont : ContinuousOn κ (Ioo 0 1)
  mono : StrictMonoOn κ (Ioo 0 1)
  run : ∀ r ∈ Ioo (0:ℝ) 1, κ r ∈ a.I ∧ L.run r = pt (a.pos (κ r))
  up : ∀ t ∈ a.I, 0 < (a.pos t).im
  zero : pt 0 ∉ L.trace
  wall : (value (L.run 1)).im = 0

/-- The line `X` comes to `L` for the first time at its time `t`, at the point `L(s)`. -/
structure Arr (k : ℝ) (G : HField) (X L : Curve) (S : ℝ → ℝ → ℝ) (t s : ℝ) : Prop where
  turns : Turns k G X 0 S
  time : t ∈ Ioo (0:ℝ) 1
  hit : X.run t = L.run s
  early : ∀ r ∈ Ico (0:ℝ) t, X.run r ∉ L.trace

/-- Just before `t` the line `X` is in the rectangle, on the side `e` of the arc. -/
def Sd (f : Flattening) (ρ₁ ρ₂ η : ℝ) (e : Side) (X : Curve) (t : ℝ) : Prop :=
  ∀ᶠ u in 𝓝[<] t, (f.F (value (X.run u))).re ∈ Ioo ρ₁ ρ₂ ∧ |(f.F (value (X.run u))).im| < η ∧ 0 < -e.sign * (f.F (value (X.run u))).im

variable {a : Passage} {L X : Curve} {κ : ℝ → ℝ} {f : Flattening} {s₁ s₂ α β ρ₁ ρ₂ η k t s : ℝ} {e : Side} {G : HField} {S : ℝ → ℝ → ℝ}

theorem Held.val (h : Held a L κ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : value (L.run r) = a.pos (κ r) := by rw [(h.run r hr).2]; rfl

/-- The times of the ray near a time of the curve are times of the curve. -/
theorem Held.near (h : Held a L κ) (h0 : 0 ≤ α) (h1 : β ≤ 1) (hs : s ∈ Ioo α β) : ∃ N ∈ 𝓝 (κ s), ∀ v ∈ N, ∃ r ∈ Ioo α β, κ r = v := by
  have hI : ∀ r ∈ Ioo α β, r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨h0.trans_lt hr.1, hr.2.trans_le h1⟩
  have m1 : (α + s) / 2 ∈ Ioo α β := ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  have m2 : (s + β) / 2 ∈ Ioo α β := ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
  have hsub : Icc ((α + s) / 2) ((s + β) / 2) ⊆ Ioo α β := fun r hr => ⟨m1.1.trans_le hr.1, hr.2.trans_lt m2.2⟩
  refine ⟨Ioo (κ ((α + s) / 2)) (κ ((s + β) / 2)), Ioo_mem_nhds (h.mono (hI _ m1) (hI _ hs) (by linarith [hs.1]))
    (h.mono (hI _ hs) (hI _ m2) (by linarith [hs.2])), fun v hv => ?_⟩
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (by linarith [hs.1, hs.2]) (h.cont.mono fun r hr => hI r (hsub hr)) (Ioo_subset_Icc_self hv)
  exact ⟨r, hsub hr, hr'⟩

/-- The flattening moved to the point `L(s)`. -/
def fls (f : Flattening) (c : ℂ) : Flattening := ⟨f.F.trans (Homeomorph.addRight (-f.F c)), f.L⟩

theorem fls_F (c z : ℂ) : (fls f c).F z = f.F z - f.F c := (sub_eq_add_neg _ _).symm

theorem fls_lift (h : PairLift univ f.F f.L) (c : ℂ) : PairLift univ (fls f c).F (fls f c).L :=
  ⟨h.1, fun z hz w hw hzw => by rw [fls_F, fls_F, sub_sub_sub_cancel_right]; exact h.2 z hz w hw hzw⟩

theorem Strip.unit (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) {r : ℝ} (hr : r ∈ Ioo α β) : r ∈ Ioo (0:ℝ) 1 := ⟨Q.lo.1.trans hr.1, hr.2.trans Q.hi.2⟩

theorem Strip.sub (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) {r : ℝ} (hr : r ∈ Icc s₁ s₂) : r ∈ Ioo α β := ⟨Q.lo.2.trans_le hr.1, hr.2.trans_lt Q.hi.1⟩

/-- The flattening is straight at each time of the arc. -/
theorem straight_at (h : Held a L κ) (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) (hs : s ∈ Ioo α β) : (fls f (value (L.run s))).straight a (κ s) := by
  obtain ⟨N, hN, hN'⟩ := h.near Q.lo.1.le Q.hi.2.le hs
  have hv : ∀ v ∈ N, ∃ r ∈ Ioo α β, κ r = v ∧ a.pos v = value (L.run r) := fun v hv => by
    obtain ⟨r, hr, e⟩ := hN' v hv
    exact ⟨r, hr, e, by rw [← e, h.val (Q.unit hr)]⟩
  refine ⟨fls_lift Q.lift _, by rw [fls_F, h.val (Q.unit hs), sub_self], N, hN, fun v h1 v' h2 h3 => ?_, fun v h1 => ?_⟩
  · obtain ⟨r, hr, e1, e2⟩ := hv v h1
    obtain ⟨r', hr', e3, e4⟩ := hv v' h2
    have h4 : r < r' := (h.mono.lt_iff_lt (Q.unit hr) (Q.unit hr')).1 (by rw [e1, e3]; exact h3)
    have := Q.mono hr hr' h4
    show ((fls f _).F (a.pos v)).re < ((fls f _).F (a.pos v')).re
    rw [fls_F, fls_F, e2, e4, Complex.sub_re, Complex.sub_re]
    exact sub_lt_sub_right this _
  · obtain ⟨r, hr, -, e2⟩ := hv v h1
    show ((fls f _).F (a.pos v)).im = 0
    rw [fls_F, e2, Complex.sub_im, Q.real r hr, Q.real s hs, sub_zero]

/-- **One number of turns along the arc.** -/
theorem arc_turn (h : Held a L κ) (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) :
    ∃ m : ℤ, ∀ s ∈ Icc s₁ s₂, ∀ᶠ u in 𝓝[>] (κ s), f.angle a (κ s) u = fullTurn * m := by
  let P : ℤ → ℝ → Prop := fun m s => ∀ᶠ u in 𝓝[>] (κ s), f.angle a (κ s) u = fullTurn * m
  have hloc : ∀ s ∈ Icc s₁ s₂, ∃ m : ℤ, ∀ᶠ s' in 𝓝[Icc s₁ s₂] s, P m s' := fun s hs => by
    have hs' := Q.sub hs
    obtain ⟨N, hN, hN'⟩ := h.near Q.lo.1.le Q.hi.2.le hs'
    obtain ⟨d, hd, hdI, dc, di, dl⟩ := h.path.arc _ (h.run s (Q.unit hs')).1
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (Icc_mem_nhds (show κ s - d < κ s by linarith) (show κ s < κ s + d by linarith)))
    rw [Real.ball_eq_Ioo] at hεN
    set J := Ioo (κ s - ε) (κ s + ε) with hJ
    have hint : ∀ p ∈ secantDomain J, ∃ j : ℤ, f.angle a p.1 p.2 = j * fullTurn := fun p hp => by
      obtain ⟨r, hr, e1⟩ := hN' _ (hεN hp.1).1
      obtain ⟨r', hr', e2⟩ := hN' _ (hεN hp.2.1).1
      have h1 := N27_3Fin.pairLift_add Q.lift (mem_univ _) (mem_univ _) (dl.2 p ⟨(hεN hp.1).2, (hεN hp.2.1).2, hp.2.2⟩)
      have h2 : r < r' := (h.mono.lt_iff_lt (Q.unit hr) (Q.unit hr')).1 (by rw [e1, e2]; exact hp.2.2)
      have h3 := Q.mono hr hr' h2
      have h4 : f.F (a.pos p.2) - f.F (a.pos p.1) = (((f.F (a.pos p.2)).re - (f.F (a.pos p.1)).re : ℝ) : ℂ) := by
        rw [← e1, ← e2, ← h.val (Q.unit hr), ← h.val (Q.unit hr')]
        refine Complex.ext (by simp) ?_
        rw [Complex.sub_im, Q.real r hr, Q.real r' hr']; simp
      have h5 : 0 < (f.F (a.pos p.2)).re - (f.F (a.pos p.1)).re := by
        rw [← e1, ← e2, ← h.val (Q.unit hr), ← h.val (Q.unit hr')]; exact sub_pos.2 h3
      have h6 : ArgOf 0 (f.F (a.pos p.2) - f.F (a.pos p.1)) := by
        have h7 := N27_1Fin.argOf_arg (w := f.F (a.pos p.2) - f.F (a.pos p.1)) h1.1
        rwa [h4, Complex.arg_ofReal_of_nonneg h5.le, ← h4] at h7
      obtain ⟨j, hj⟩ := N27_1Fin.argOf_diff h1 h6
      exact ⟨j, by rw [← hj, sub_zero]; rfl⟩
    have hcont : ContinuousOn (fun p : ℝ × ℝ => f.angle a p.1 p.2) (secantDomain J) := by
      have hac : ContinuousOn a.pos J := dc.mono fun v hv => (hεN hv).2
      refine (dl.1.mono fun p hp => ⟨(hεN hp.1).2, (hεN hp.2.1).2, hp.2.2⟩).add ?_
      refine Q.lift.1.comp (f := fun p : ℝ × ℝ => (a.pos p.1, a.pos p.2)) ((hac.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hac.comp continuousOn_snd fun p hp => hp.2.1)) fun p hp => ⟨mem_univ _, mem_univ _, fun e => ?_⟩
      exact hp.2.2.ne (di (hεN hp.1).2 (hεN hp.2.1).2 e)
    have p0 : (κ s, κ s + ε / 2) ∈ secantDomain J := ⟨⟨by linarith, by linarith⟩, ⟨by show κ s - ε < _; linarith, by show _ < κ s + ε; linarith⟩, by show κ s < κ s + ε / 2; linarith⟩
    obtain ⟨m, hm⟩ := hint _ p0
    have hall : ∀ p ∈ secantDomain J, f.angle a p.1 p.2 = fullTurn * m := fun p hp => by
      have h1 := N29_1.connected_turn_constant (N27_5.convex_secantDomain_Ioo _ _).isPreconnected hcont hint hp p0
      rw [mul_comm]; exact h1.trans hm
    refine ⟨m, ?_⟩
    have h1 : ∀ᶠ s' in 𝓝 s, κ s' ∈ J := (h.cont.continuousAt (Ioo_mem_nhds (Q.unit hs').1 (Q.unit hs').2)).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with s' hs''
    filter_upwards [Ioo_mem_nhdsGT hs''.2] with u hu
    exact hall (κ s', u) ⟨hs'', ⟨hs''.1.trans hu.1, hu.2⟩, hu.1⟩
  choose! M hM using hloc
  have hself : ∀ s ∈ Icc s₁ s₂, P (M s) s := fun s hs => (hM s hs).self_of_nhdsWithin hs
  have hu : ∀ {m m' : ℤ} {s : ℝ}, P m s → P m' s → m = m' := fun {m m' s} h1 h2 => by
    obtain ⟨u, h3, h4⟩ := (h1.and h2).exists
    have h5 : (m : ℝ) = m' := mul_left_cancel₀ Real.two_pi_pos.ne' (h3.symm.trans h4)
    exact_mod_cast h5
  have hMc : ContinuousOn M (Icc s₁ s₂) := fun s hs => by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hM s hs, self_mem_nhdsWithin] with s' h1 h2 using hu (hself s' h2) h1
  rcases (Icc s₁ s₂).eq_empty_or_nonempty with h0 | ⟨s₀, hs₀⟩
  · exact ⟨0, fun s hs => by rw [h0] at hs; exact hs.elim⟩
  · exact ⟨M s₀, fun s hs => by rw [isPreconnected_Icc.constant hMc hs₀ hs]; exact hself s hs⟩

/-- The points of the closed half-plane off `L`. -/
def Off (L : Curve) : Set ℂ := {w | 0 ≤ w.im ∧ pt w ∉ L.trace}

/-- **One number of turns on the side `e` of the arc.** -/
theorem side_turn (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) {Θ : ℝ → ℂ → ℝ} (hc : ContinuousOn (Function.uncurry Θ) (Icc s₁ 1 ×ˢ Off L))
    (hΘ : ∀ s ∈ Icc s₁ 1, ∀ w ∈ Off L, ArgOf (Θ s w) (1 - w * rcp (L.run s))) (hl : ∀ r ∈ Ioo α β, 0 < (value (L.run r)).im) (e : Side) :
    ∃ n : ℤ, ∀ s ∈ Icc s₁ s₂, ∀ w, (f.F w).re ∈ Ioo ρ₁ ρ₂ → |(f.F w).im| < η → 0 < -e.sign * (f.F w).im →
      Θ s w + (value (L.run s)).arg + f.L w (value (L.run s)) = Flattening.halfArg e (-(f.F w - f.F (value (L.run s)))) + fullTurn * n := by
  set l : ℝ → ℂ := fun s => value (L.run s) with hldef
  set B : Set ℂ := {ζ | ζ.re ∈ Ioo ρ₁ ρ₂ ∧ |ζ.im| < η ∧ 0 < -e.sign * ζ.im} with hB
  have hBc : Convex ℝ B := by
    have h1 : B = Complex.reLm ⁻¹' Ioo ρ₁ ρ₂ ∩ (Complex.imLm ⁻¹' Ioo (-η) η ∩ Complex.imLm ⁻¹' {y | 0 < -e.sign * y}) := by
      ext ζ; simp [hB, abs_lt]
    rw [h1]
    refine ((convex_Ioo _ _).linear_preimage _).inter (((convex_Ioo _ _).linear_preimage _).inter (Convex.linear_preimage ?_ _))
    intro x hx y hy u v hu hv huv
    show 0 < -e.sign * (u * x + v * y)
    have hx : 0 < -e.sign * x := hx
    have hy : 0 < -e.sign * y := hy
    rcases hu.eq_or_lt with h2 | h2
    · have : v = 1 := by linarith
      rw [← h2, this]; simpa using hy
    · nlinarith [mul_pos h2 hx, mul_nonneg hv hy.le]
  set W : Set ℂ := f.F.symm '' B with hW
  have hWm : ∀ w, w ∈ W ↔ f.F w ∈ B := fun w => by rw [hW, f.F.symm.image_eq_preimage_symm]; rfl
  have hWc : IsPreconnected W := hBc.isPreconnected.image _ f.F.symm.continuous.continuousOn
  have hWA : W ⊆ Off L := fun w hw => by
    obtain ⟨h1, h2, h3⟩ := (hWm w).1 hw
    refine ⟨(Q.up w h1 h2).le, fun h4 => ?_⟩
    rw [Q.only w h1 h2 h4, mul_zero] at h3; exact lt_irrefl _ h3
  have hne : ∀ s ∈ Icc s₁ s₂, ∀ w ∈ W, w ≠ l s := fun s hs w hw h => by
    obtain ⟨-, -, h3⟩ := (hWm w).1 hw
    rw [h, Q.real s (Q.sub hs), mul_zero] at h3; exact lt_irrefl _ h3
  have hsub : Icc s₁ s₂ ⊆ Icc s₁ 1 := Icc_subset_Icc_right (Q.hi.1.trans Q.hi.2).le
  have hlc : ContinuousOn l (Icc s₁ s₂) := fun s hs =>
    ((N4_5.continuousAt_value (by rw [Q.fin s (Q.sub hs)]; exact OnePoint.coe_ne_infty _)).comp (N17_2Window.continuous_run L).continuousAt).continuousWithinAt
  have him : ∀ s ∈ Icc s₁ s₂, ∀ w, -(f.F w - f.F (l s)) = f.F (l s) - f.F w ∧ (-(f.F w - f.F (l s))).im = -(f.F w).im := fun s hs w => by
    refine ⟨neg_sub _ _, ?_⟩
    rw [neg_sub, Complex.sub_im, Q.real s (Q.sub hs), zero_sub]
  let d : ℝ × ℂ → ℝ := fun q => Θ q.1 q.2 + (l q.1).arg + f.L q.2 (l q.1) - Flattening.halfArg e (-(f.F q.2 - f.F (l q.1)))
  have hdc : ContinuousOn d (Icc s₁ s₂ ×ˢ W) := by
    have h1 : ContinuousOn (fun q : ℝ × ℂ => l q.1) (Icc s₁ s₂ ×ˢ W) := hlc.comp continuousOn_fst fun q hq => hq.1
    refine (((hc.mono (prod_mono hsub hWA)).add ?_).add ?_).sub ?_
    · exact fun q hq => (Complex.continuousAt_arg (Or.inr (hl _ (Q.sub hq.1)).ne')).comp_continuousWithinAt (f := fun q : ℝ × ℂ => l q.1) (h1 q hq)
    · exact Q.lift.1.comp (f := fun q : ℝ × ℂ => (q.2, l q.1)) (continuousOn_snd.prodMk h1) fun q hq => ⟨mem_univ _, mem_univ _, hne _ hq.1 _ hq.2⟩
    · refine (N27_1Q13.halfArg_cont e).comp (f := fun q : ℝ × ℂ => -(f.F q.2 - f.F (l q.1)))
        ((f.F.continuous.comp_continuousOn continuousOn_snd).sub (f.F.continuous.comp_continuousOn h1)).neg fun q hq => ⟨?_, fun h => ?_⟩
      · rw [(him _ hq.1 _).2]
        have := ((hWm _).1 hq.2).2.2
        linarith
      · replace h : -(f.F q.2 - f.F (l q.1)) = 0 := h
        rw [(him _ hq.1 _).1, sub_eq_zero] at h
        exact hne _ hq.1 _ hq.2 (f.F.injective h).symm
  have hdi : ∀ q ∈ Icc s₁ s₂ ×ˢ W, ∃ j : ℤ, d q = j * fullTurn := fun q hq => by
    have hl0 : l q.1 ≠ 0 := fun h => by have := hl _ (Q.sub hq.1); change 0 < (l q.1).im at this; rw [h] at this; exact lt_irrefl _ this
    have h1 := N27_3Fin.argOf_mul (hΘ _ (hsub hq.1) _ (hWA hq.2)) (N27_1Fin.argOf_arg hl0)
    have h2 : (1 - q.2 * rcp (L.run q.1)) * l q.1 = l q.1 - q.2 := by
      show (1 - q.2 * (l q.1)⁻¹) * l q.1 = _
      field_simp
    rw [h2] at h1
    have h3 := N27_3Fin.pairLift_add Q.lift (mem_univ _) (mem_univ _) h1
    rw [← (him _ hq.1 _).1] at h3
    exact N27_1Fin.argOf_diff h3 (N27_1Q13.argOf_halfArg e h3.1)
  rcases (Icc s₁ s₂ ×ˢ W).eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · exact ⟨0, fun s hs w h1 h2 h3 => absurd (show (s, w) ∈ Icc s₁ s₂ ×ˢ W from ⟨hs, (hWm w).2 ⟨h1, h2, h3⟩⟩) (by rw [h0]; exact notMem_empty _)⟩
  · obtain ⟨n, hn⟩ := hdi q₀ hq₀
    refine ⟨n, fun s hs w h1 h2 h3 => ?_⟩
    have h4 := N29_1.connected_turn_constant (isPreconnected_Icc.prod hWc) hdc hdi (x := (s, w)) (y := q₀) ⟨hs, (hWm w).2 ⟨h1, h2, h3⟩⟩ hq₀
    have h5 : Θ s w + (l s).arg + f.L w (l s) - Flattening.halfArg e (-(f.F w - f.F (l s))) = n * fullTurn := h4.trans hn
    linear_combination h5

/-- **The gap is one number for all lines which come to the arc from the side `e`.** -/
theorem gap_same (h : Held a L κ) (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) (k : ℝ) (e : Side) :
    ∃ D : ℤ, ∀ (G : HField) (X : Curve) (S : ℝ → ℝ → ℝ) (t s : ℝ), s ∈ Icc s₁ s₂ → Arr k G X L S t s → Sd f ρ₁ ρ₂ η e X t →
      a.signed (linePass X S) k (κ s) t e (D * period k) := by
  by_cases h12 : s₁ ≤ s₂
  swap
  · exact ⟨0, fun G X S t s hs => absurd (hs.1.trans hs.2) h12⟩
  have hs1 : s₁ ∈ Icc (0:ℝ) 1 := ⟨(Q.lo.1.trans Q.lo.2).le, h12.trans (Q.hi.1.trans Q.hi.2).le⟩
  have hl : ∀ r ∈ Ioo α β, 0 < (value (L.run r)).im := fun r hr => by rw [h.val (Q.unit hr)]; exact h.up _ (h.run r (Q.unit hr)).1
  obtain ⟨Θ, t1, t2, t3⟩ := exists_turn (A := Off L) hs1 h.zero h.wall fun w hw => hw
  obtain ⟨m, hm⟩ := arc_turn h Q
  obtain ⟨n, hn⟩ := side_turn Q t1 t2 hl e
  refine ⟨n - m, fun G X S t s hs A hSd => ?_⟩
  have hs' := Q.sub hs
  set c := value (L.run s) with hc
  have hsI : s ∈ Icc s₁ 1 := ⟨hs.1, hs.2.trans (Q.hi.1.trans Q.hi.2).le⟩
  have hXt : value (X.run t) = c := by rw [A.hit]
  have px : IsPath (linePass X S) := path_of (A.turns.cont.mono Ioo_subset_Ico_self) (N27_5.liftedSecants_mono Ioo_subset_Ico_self A.turns.secants)
  have hIco : Ico 0 t ⊆ Ico 0 1 := Ico_subset_Ico_right A.time.2.le
  have t0 : t ∈ Ico (0:ℝ) 1 := ⟨A.time.1.le, A.time.2⟩
  have hx0 : value (X.run 0) = 0 := by rw [A.turns.start]; simp [value]
  have hpt : ∀ u ∈ Ico (0:ℝ) 1, pt (value (X.run u)) = X.run u := fun u hu => N79_1Cross.pt_value (A.turns.finite u hu)
  have hsec := secants_turn t1 t2 t3 (s := s) (t := t) hsI (c := c) (Q.fin s hs') (fun h0 => by have := hl s hs'; rw [← hc, h0] at this; exact lt_irrefl _ this)
    (x := fun u => value (X.run u)) (S := S) A.time.1 (A.turns.cont.mono hIco)
    (fun u hu => ⟨A.turns.upper u (hIco hu), by rw [hpt u (hIco hu)]; exact A.early u hu⟩) hx0
    (A.turns.secants.1.comp (f := fun u : ℝ => (u, t)) (by fun_prop) fun u hu => ⟨hIco hu, t0, hu.2⟩)
    (fun u hu => by have := A.turns.secants.2 (u, t) ⟨hIco hu, t0, hu.2⟩; rw [← hXt]; exact this)
    (by rw [A.turns.norm t A.time, hXt]; simp)
  refine ⟨⟨h.path.arc _ (h.run s (Q.unit hs')).1, px.arc t A.time, by rw [← h.val (Q.unit hs')]; exact hXt.symm⟩, fls f c, straight_at h Q hs', ?_, m, n, ⟨hm s hs, ?_⟩, ?_⟩
  · have hpos : ∀ᶠ u in 𝓝[<] t, 0 < (fls f c).height e (linePass X S) u := hSd.mono fun u hu => by
      show 0 < -e.sign * ((fls f c).F (value (X.run u))).im
      rw [fls_F, Complex.sub_im, Q.real s hs', sub_zero]; exact hu.2.2
    exact ⟨hpos.mono fun u hu => hu.le, hpos.frequently⟩
  · filter_upwards [hSd, Ioo_mem_nhdsLT A.time.1] with u hu hu'
    show S u t + f.L (value (X.run u)) (value (X.run t)) = Flattening.halfArg e (-(fls f c).F (value (X.run u))) + fullTurn * n
    rw [hsec u ⟨hu'.1.le, hu'.2⟩, hXt, fls_F]
    exact hn s hs _ hu.1 hu.2.1 hu.2.2
  · show _ = (0:ℝ) - a.offset + _
    rw [h.off, sub_zero, zero_add]

end IGBlueprint.Lib.N78_Mzx
