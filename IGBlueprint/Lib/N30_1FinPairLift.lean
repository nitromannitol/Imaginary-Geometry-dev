import IGBlueprint.Meetings
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N30_1ArcSphereChart

/-!
# Node 30.1: argument lifts of divided differences of plane homeomorphisms

For a homeomorphism `G` of the plane the map `(z, ζ) ↦ G (z + exp ζ) - G z` has a continuous
logarithm `g` on the plane of pairs, and `g (z, ζ + 2πi) = g (z, ζ) + 2πi n` for one integer `n`.
The integers of `G` and of its inverse have product one, so `n = 1` for `G` or for its complex
conjugate. In that case the divided difference has a symmetric continuous argument, that is, a
`PairLift`. So every interior point of a simple arc has a genuine directed `Flattening`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint

/-- One full turn as a complex number. -/
def turnI : ℂ := 2 * Real.pi * Complex.I

theorem exp_int_turnI (n : ℤ) : Complex.exp (n * turnI) = 1 :=
  Complex.exp_int_mul_two_pi_mul_I n

theorem turnI_ne : turnI ≠ 0 := Complex.two_pi_I_ne_zero

theorem turnI_im : turnI.im = fullTurn := by simp [turnI, fullTurn]

theorem im_int_turnI (n : ℤ) : ((n : ℂ) * turnI).im = n * fullTurn := by
  rw [← turnI_im, ← Complex.ofReal_intCast, Complex.im_ofReal_mul]

/-- A continuous function with exponential one on a connected space is one integer turn. -/
theorem exists_const_turn {X : Type} [TopologicalSpace X] [ConnectedSpace X] {d : X → ℂ}
    (hd : Continuous d) (he : ∀ x, Complex.exp (d x) = 1) : ∃ n : ℤ, ∀ x, d x = n * turnI := by
  have h (x : X) : ∃ n : ℤ, d x = n * turnI := Complex.exp_eq_one_iff.1 (he x)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨n, hn⟩ := h x₀
  refine ⟨n, fun x => ?_⟩
  obtain ⟨m, hm⟩ := h x
  have hc := N29_1.connected_turn_constant (U := (univ : Set X)) isPreconnected_univ
    (d := fun x => (d x).im) (Complex.continuous_im.comp hd).continuousOn (fun x _ => by
      obtain ⟨j, hj⟩ := h x
      refine ⟨j, ?_⟩
      rw [hj, im_int_turnI]) (mem_univ x) (mem_univ x₀)
  change (d x).im = (d x₀).im at hc
  rw [hn, hm, im_int_turnI, im_int_turnI] at hc
  have ht : fullTurn ≠ 0 := by unfold fullTurn; positivity
  rw [hm, show (m : ℂ) = n by exact_mod_cast mul_right_cancel₀ ht hc]

/-- The logarithm of the increments of a plane homeomorphism. -/
theorem exists_pair_log (G : ℂ ≃ₜ ℂ) : ∃ g : ℂ × ℂ → ℂ, Continuous g ∧
    ∀ z ζ, Complex.exp (g (z, ζ)) = G (z + Complex.exp ζ) - G z := by
  have hs : IsSimplyConnected (univ : Set (ℂ × ℂ)) := by
    have : ContractibleSpace (univ : Set (ℂ × ℂ)) :=
      convex_univ.contractibleSpace ⟨0, mem_univ _⟩
    exact (inferInstance : SimplyConnectedSpace (univ : Set (ℂ × ℂ)))
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ
    (g := fun p : ℂ × ℂ => G (p.1 + Complex.exp p.2) - G p.1)
    (by fun_prop) (by
      rintro ⟨p, -, hp⟩
      have := G.injective (sub_eq_zero.1 hp)
      simp at this)
  exact ⟨g, continuousOn_univ.1 hg, fun z ζ => he (mem_univ (z, ζ))⟩

/-- The increments turn an integer number of times. -/
def Turns (g : ℂ × ℂ → ℂ) (n : ℤ) := ∀ z ζ, g (z, ζ + turnI) = g (z, ζ) + n * turnI

theorem exists_turns {G : ℂ → ℂ} {g : ℂ × ℂ → ℂ} (hc : Continuous g)
    (he : ∀ z ζ, Complex.exp (g (z, ζ)) = G (z + Complex.exp ζ) - G z) : ∃ n, Turns g n := by
  obtain ⟨n, hn⟩ := exists_const_turn (d := fun p : ℂ × ℂ => g (p.1, p.2 + turnI) - g (p.1, p.2))
    (by fun_prop) (fun p => by
      have h1 : Complex.exp (p.2 + turnI) = Complex.exp p.2 := by
        have := exp_int_turnI 1
        rw [Int.cast_one, one_mul] at this
        rw [Complex.exp_add, this, mul_one]
      have h0 : Complex.exp (g (p.1, p.2)) ≠ 0 := Complex.exp_ne_zero _
      rw [Complex.exp_sub, he, h1, ← he, div_self h0])
  exact ⟨n, fun z ζ => by rw [← hn (z, ζ)]; ring⟩

theorem Turns.int {g : ℂ × ℂ → ℂ} {n : ℤ} (h : Turns g n) (k : ℤ) (z ζ : ℂ) :
    g (z, ζ + k * turnI) = g (z, ζ) + k * n * turnI := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i hi =>
    rw [show ζ + ((i + 1 : ℤ) : ℂ) * turnI = (ζ + (i : ℤ) * turnI) + turnI by push_cast; ring,
      h, hi]
    push_cast; ring
  | pred i hi =>
    have := h z (ζ + ((-i - 1 : ℤ) : ℂ) * turnI)
    rw [show ζ + ((-i - 1 : ℤ) : ℂ) * turnI + turnI = ζ + ((-i : ℤ) : ℂ) * turnI by
      push_cast; ring, hi] at this
    rw [eq_sub_of_add_eq this.symm]
    push_cast; ring

/-- The turning numbers of a homeomorphism and of its inverse are inverse integers. -/
theorem turns_mul (G : ℂ ≃ₜ ℂ) {g h : ℂ × ℂ → ℂ} (hg : Continuous g) (hh : Continuous h)
    (eg : ∀ z ζ, Complex.exp (g (z, ζ)) = G (z + Complex.exp ζ) - G z)
    (eh : ∀ z ζ, Complex.exp (h (z, ζ)) = G.symm (z + Complex.exp ζ) - G.symm z)
    {n m : ℤ} (hn : Turns g n) (hm : Turns h m) : n * m = 1 := by
  obtain ⟨c, hc⟩ := exists_const_turn (d := fun ζ : ℂ => h (G 0, g (0, ζ)) - ζ) (by fun_prop)
    (fun ζ => by
      rw [Complex.exp_sub, eh, eg, add_sub_cancel, G.symm_apply_apply, G.symm_apply_apply,
        zero_add, sub_zero, div_self (Complex.exp_ne_zero _)])
  have h1 := hc (0 + turnI)
  have h0 := hc 0
  rw [hn 0 0, hm.int] at h1
  have h2 : ((n * m : ℤ) : ℂ) * turnI = 1 * turnI := by
    push_cast
    linear_combination h1 - h0
  exact_mod_cast mul_right_cancel₀ turnI_ne h2

/-- Increments turning once have a symmetric continuous argument quotient. -/
theorem pairLift_of_turns {G : ℂ → ℂ} {g : ℂ × ℂ → ℂ} (hc : Continuous g)
    (he : ∀ z ζ, Complex.exp (g (z, ζ)) = G (z + Complex.exp ζ) - G z) (h1 : Turns g 1) :
    ∃ L, PairLift univ G L := by
  let L (z w : ℂ) : ℝ := (g (z, Complex.log (w - z)) - Complex.log (w - z)).im
  have hexp {z w : ℂ} (hzw : z ≠ w) :
      Complex.exp (g (z, Complex.log (w - z)) - Complex.log (w - z)) = (G w - G z) / (w - z) := by
    rw [Complex.exp_sub, he, Complex.exp_log (sub_ne_zero.2 hzw.symm), add_sub_cancel]
  have harg {z w : ℂ} (hzw : z ≠ w) : ArgOf (L z w) ((G w - G z) / (w - z)) := by
    rw [← hexp hzw]
    exact N29_1.argOf_exp_im _
  have hcont : ContinuousOn (Function.uncurry L) {p | p.1 ≠ p.2} := by
    rintro ⟨z₀, w₀⟩ (h0 : z₀ ≠ w₀)
    have hb : w₀ - z₀ ≠ 0 := sub_ne_zero.2 h0.symm
    let l (p : ℂ × ℂ) := Complex.log ((p.2 - p.1) / (w₀ - z₀)) + Complex.log (w₀ - z₀)
    have hl : ContinuousAt l (z₀, w₀) := by
      refine ContinuousAt.add (ContinuousAt.clog (by fun_prop) ?_) continuousAt_const
      change (w₀ - z₀) / (w₀ - z₀) ∈ Complex.slitPlane
      rw [div_self hb]
      exact Complex.one_mem_slitPlane
    have hL : ContinuousAt (fun p : ℂ × ℂ => (g (p.1, l p) - l p).im) (z₀, w₀) := by
      have : ContinuousAt (fun p : ℂ × ℂ => (p.1, l p)) (z₀, w₀) := continuousAt_fst.prodMk hl
      exact Complex.continuous_im.continuousAt.comp ((hc.continuousAt.comp this).sub hl)
    refine ContinuousAt.continuousWithinAt (hL.congr ?_)
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h0] with p hp
    have hp' : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hp)
    have : Complex.exp (l p) = Complex.exp (Complex.log (p.2 - p.1)) := by
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hp' hb), Complex.exp_log hb,
        Complex.exp_log hp', div_mul_cancel₀ _ hb]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
    change (g (p.1, l p) - l p).im = (g (p.1, _) - _).im
    rw [hk]
    have := h1.int k p.1 (Complex.log (p.2 - p.1))
    unfold turnI at this
    rw [this]
    push_cast
    ring_nf
  have hpre : IsPreconnected {p : ℂ × ℂ | p.1 ≠ p.2} := by
    have : {p : ℂ × ℂ | p.1 ≠ p.2} = range fun q : ℂ × ℂ => (q.1, q.1 + Complex.exp q.2) := by
      ext p
      constructor
      · intro hp
        exact ⟨(p.1, Complex.log (p.2 - p.1)), Prod.ext rfl (by
          change p.1 + _ = _
          rw [Complex.exp_log (sub_ne_zero.2 (Ne.symm hp)), add_sub_cancel])⟩
      · rintro ⟨q, rfl⟩ hq
        simp at hq
    rw [this]
    exact isPreconnected_range (by fun_prop)
  have hsym {z w : ℂ} (hzw : z ≠ w) : L z w = L w z := by
    have hcs : ContinuousOn (fun p : ℂ × ℂ => L p.1 p.2 - L p.2 p.1) {p | p.1 ≠ p.2} :=
      hcont.sub (hcont.comp (continuous_swap.continuousOn) (fun p hp => Ne.symm hp))
    have hint : ∀ p ∈ {p : ℂ × ℂ | p.1 ≠ p.2}, ∃ j : ℤ, L p.1 p.2 - L p.2 p.1 = j * fullTurn := by
      intro p hp
      have h : Complex.exp (g (p.1, Complex.log (p.2 - p.1)) - Complex.log (p.2 - p.1)) =
          Complex.exp (g (p.2, Complex.log (p.1 - p.2)) - Complex.log (p.1 - p.2)) := by
        rw [hexp hp, hexp (Ne.symm hp), ← neg_div_neg_eq, neg_sub, neg_sub]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
      refine ⟨k, ?_⟩
      change (_ : ℂ).im - (_ : ℂ).im = _
      rw [hk, Complex.add_im, add_sub_cancel_left]
      exact im_int_turnI k
    have h := N29_1.connected_turn_constant hpre hcs hint (x := (z, w)) (y := (w, z)) hzw hzw.symm
    dsimp at h
    linarith
  refine ⟨L, ?_, fun z _ w _ hzw => ⟨harg hzw, hsym hzw⟩⟩
  exact hcont.mono fun p hp => hp.2.2

/-- A plane homeomorphism or its complex conjugate has a symmetric argument quotient. -/
theorem pairLift_or_conj (G : ℂ ≃ₜ ℂ) :
    (∃ L, PairLift univ G L) ∨ ∃ L, PairLift univ (star ∘ G) L := by
  obtain ⟨g, hg, eg⟩ := exists_pair_log G
  obtain ⟨h, hh, eh⟩ := exists_pair_log G.symm
  obtain ⟨n, hn⟩ := exists_turns hg eg
  obtain ⟨m, hm⟩ := exists_turns hh eh
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (turns_mul G hg hh eg eh hn hm) with rfl | rfl
  · exact Or.inl (pairLift_of_turns hg eg hn)
  · refine Or.inr (pairLift_of_turns (G := star ∘ G) (g := fun p => star (g p)) (by fun_prop) ?_ ?_)
    · intro z ζ
      change Complex.exp ((starRingEnd ℂ) (g (z, ζ))) = _
      rw [Complex.exp_conj, eg, map_sub]
      rfl
    · intro z ζ
      change star (g (z, ζ + turnI)) = star (g (z, ζ)) + _
      rw [hn z ζ]
      simp [turnI]

/-- Every interior point of a simple arc has a directed flattening. -/
theorem exists_flattening_arc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ f : Flattening, PairLift univ f.F f.L ∧ f.F (w t) = 0 ∧ ∃ N ∈ 𝓝 t,
      StrictMonoOn (fun u => (f.F (w u)).re) N ∧ ∀ u ∈ N, (f.F (w u)).im = 0 := by
  obtain ⟨F, hF0, hF⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi
    (p := w t) ⟨t, ht, rfl⟩
  have him {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : (F.symm (w u)).im = 0 := by
    have : w u ∈ F '' (Complex.ofReal '' Ioo (-1) 1) := hF ▸ ⟨u, hu, rfl⟩
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := this
    rw [← hx, F.symm_apply_apply, Complex.ofReal_im]
  let r (u : ℝ) := (F.symm (w u)).re
  have hrc : ContinuousOn r (Ioo 0 1) := Complex.continuous_re.comp_continuousOn
    (F.symm.continuous.comp_continuousOn (hwc.mono Ioo_subset_Icc_self))
  have hri : InjOn r (Ioo 0 1) := by
    intro a ha b hb hab
    refine hwi (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) (F.symm.injective ?_)
    exact Complex.ext hab ((him ha).trans (him hb).symm)
  have hN : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have key : ∃ G : ℂ ≃ₜ ℂ, G (w t) = 0 ∧ StrictMonoOn (fun u => (G (w u)).re) (Ioo 0 1) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, (G (w u)).im = 0 := by
    have h0 : F.symm (w t) = 0 := by rw [← hF0, F.symm_apply_apply]
    rcases hrc.strictMonoOn_of_injOn_Ioo zero_lt_one hri with hm | hm
    · exact ⟨F.symm, h0, hm, fun u hu => him hu⟩
    · refine ⟨F.symm.trans (Homeomorph.neg ℂ), ?_, ?_, fun u hu => ?_⟩
      · change -F.symm (w t) = 0
        rw [h0, neg_zero]
      · intro a ha b hb hab
        change (-F.symm (w a)).re < (-F.symm (w b)).re
        rw [Complex.neg_re, Complex.neg_re]
        exact neg_lt_neg (hm ha hb hab)
      · change (-F.symm (w u)).im = 0
        rw [Complex.neg_im, him hu, neg_zero]
  obtain ⟨G, hG0, hGm, hGi⟩ := key
  rcases pairLift_or_conj G with ⟨L, hL⟩ | ⟨L, hL⟩
  · exact ⟨⟨G, L⟩, hL, hG0, _, hN, hGm, hGi⟩
  · refine ⟨⟨G.trans Complex.conjCLE.toHomeomorph, L⟩, hL, ?_, _, hN, hGm, fun u hu => ?_⟩
    · change star (G (w t)) = 0
      rw [hG0, star_zero]
    · change (star (G (w u))).im = 0
      change ((starRingEnd ℂ) (G (w u))).im = 0
      rw [Complex.conj_im, hGi u hu, neg_zero]

end IGBlueprint.Lib.N30_1Fin
