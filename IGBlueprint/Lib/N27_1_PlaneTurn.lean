import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Meetings
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-! Node 27.1, piece 11c: a plane homeomorphism or its conjugate has a pair lift. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib

/-- Two continuous logarithms of one function differ by a fixed number of turns. -/
theorem int_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Complex.exp (f x) = Complex.exp (g x)) :
    ∃ n : ℤ, ∀ x, f x = g x + n * (2 * π * Complex.I) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x₀)
  have hg' : Continuous fun x => g x + n * (2 * π * Complex.I) := hg.add continuous_const
  have key := Complex.isCoveringMap_exp.eq_of_comp_eq hf hg'
    (funext fun x => Subtype.ext (by
      show Complex.exp (f x) = Complex.exp (g x + n * (2 * π * Complex.I))
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, h x])) x₀ hn
  exact ⟨n, fun x => congrFun key x⟩

/-- A continuous logarithm of the increments of a plane homeomorphism. -/
theorem exists_incrementLog (F : ℂ ≃ₜ ℂ) : ∃ A : ℂ × ℂ → ℂ, Continuous A ∧
    ∀ u l, Complex.exp (A (u, l)) = F (u + Complex.exp l) - F u := by
  let f : C(ℂ × ℂ, ℂ) := ⟨fun p => F (p.1 + Complex.exp p.2) - F p.1,
    (F.continuous.comp (continuous_fst.add (Complex.continuous_exp.comp continuous_snd))).sub
      (F.continuous.comp continuous_fst)⟩
  have hf : ∀ p, f p ≠ 0 := fun p => sub_ne_zero.2 (F.injective.ne (by
    rw [Ne, add_eq_left]
    exact Complex.exp_ne_zero _))
  obtain ⟨A, ⟨-, hA⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (a₀ := ((0, 0) : ℂ × ℂ)) (e₀ := Complex.log (f (0, 0))) (Complex.exp_log (hf _))
    (fun p => mem_compl_singleton_iff.2 (hf p))
  exact ⟨A, A.continuous, fun u l => congrFun hA (u, l)⟩

theorem exists_turn {F : ℂ ≃ₜ ℂ} {A : ℂ × ℂ → ℂ} (hc : Continuous A)
    (he : ∀ u l, Complex.exp (A (u, l)) = F (u + Complex.exp l) - F u) :
    ∃ n : ℤ, ∀ u l, A (u, l + 2 * π * Complex.I) = A (u, l) + n * (2 * π * Complex.I) := by
  obtain ⟨n, hn⟩ := int_of_exp_eq (X := ℂ × ℂ)
    (f := fun p => A (p.1, p.2 + 2 * π * Complex.I)) (g := A)
    (hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))) hc (fun p => by
      show Complex.exp (A (p.1, p.2 + 2 * π * Complex.I)) = Complex.exp (A (p.1, p.2))
      rw [he, he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  exact ⟨n, fun u l => hn (u, l)⟩

theorem turn_mul {A : ℂ × ℂ → ℂ} {n : ℤ}
    (h : ∀ u l, A (u, l + 2 * π * Complex.I) = A (u, l) + n * (2 * π * Complex.I))
    (m : ℤ) (u l : ℂ) :
    A (u, l + m * (2 * π * Complex.I)) = A (u, l) + (m * n : ℤ) * (2 * π * Complex.I) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : l + (((i:ℤ) + 1 : ℤ) : ℂ) * (2 * π * Complex.I) =
        (l + ((i:ℤ) : ℂ) * (2 * π * Complex.I)) + 2 * π * Complex.I := by
      push_cast
      ring
    rw [e, h, ih]
    push_cast
    ring
  | pred i ih =>
    have e : (l + ((-(i:ℤ) - 1 : ℤ) : ℂ) * (2 * π * Complex.I)) + 2 * π * Complex.I =
        l + ((-(i:ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    have h1 := h u (l + ((-(i:ℤ) - 1 : ℤ) : ℂ) * (2 * π * Complex.I))
    rw [e, ih] at h1
    rw [eq_sub_of_add_eq h1.symm]
    push_cast
    ring

/-- The turn number of a homeomorphism is a unit. -/
theorem turn_unit {F : ℂ ≃ₜ ℂ} {A B : ℂ × ℂ → ℂ} (hA : Continuous A) (hB : Continuous B)
    (ha : ∀ u l, Complex.exp (A (u, l)) = F (u + Complex.exp l) - F u)
    (hb : ∀ u l, Complex.exp (B (u, l)) = F.symm (u + Complex.exp l) - F.symm u) {n m : ℤ}
    (hn : ∀ u l, A (u, l + 2 * π * Complex.I) = A (u, l) + n * (2 * π * Complex.I))
    (hm : ∀ u l, B (u, l + 2 * π * Complex.I) = B (u, l) + m * (2 * π * Complex.I)) :
    n = 1 ∨ n = -1 := by
  obtain ⟨j, hj⟩ := int_of_exp_eq (X := ℂ × ℂ) (f := fun p => B (F p.1, A p)) (g := Prod.snd)
    (hB.comp ((F.continuous.comp continuous_fst).prodMk hA)) continuous_snd (fun p => by
      obtain ⟨u, l⟩ := p
      show Complex.exp (B (F u, A (u, l))) = Complex.exp l
      rw [hb, ha, add_sub_cancel, F.symm_apply_apply, F.symm_apply_apply, add_sub_cancel_left])
  have h0 : B (F 0, A (0, 0)) = 0 + j * (2 * π * Complex.I) := hj (0, 0)
  have h1 : B (F 0, A (0, 0 + 2 * π * Complex.I)) =
    (0 + 2 * π * Complex.I) + j * (2 * π * Complex.I) := hj (0, 0 + 2 * π * Complex.I)
  rw [hn, turn_mul hm, h0] at h1
  have hp : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h2 : ((n * m : ℤ) : ℂ) * (2 * π * Complex.I) = 1 * (2 * π * Complex.I) := by
    linear_combination h1
  have h3 : ((n * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    rw [mul_right_cancel₀ hp h2, Int.cast_one]
  exact Int.eq_one_or_neg_one_of_mul_eq_one (Int.cast_injective h3)

theorem argOf_exp_im (z : ℂ) : ArgOf z.im (Complex.exp z) := by
  refine ⟨Complex.exp_ne_zero z, ?_⟩
  rw [Complex.norm_exp, Complex.ofReal_exp, cis, ← Complex.exp_add, Complex.re_add_im]

/-- A homeomorphism with turn number one has a pair lift. -/
theorem pairLift_of_turn_one {F : ℂ ≃ₜ ℂ} {A : ℂ × ℂ → ℂ} (hA : Continuous A)
    (ha : ∀ u l, Complex.exp (A (u, l)) = F (u + Complex.exp l) - F u)
    (h1 : ∀ u l, A (u, l + 2 * π * Complex.I) = A (u, l) + 2 * π * Complex.I) :
    ∃ L, PairLift univ F L := by
  let C : ℂ × ℂ → ℂ := fun p => A p - p.2
  have hC : Continuous C := hA.sub continuous_snd
  have hCe : ∀ u l, Complex.exp (C (u, l)) = (F (u + Complex.exp l) - F u) / Complex.exp l :=
    fun u l => by
      show Complex.exp (A (u, l) - l) = _
      rw [Complex.exp_sub, ha]
  have hCp : ∀ u l l', Complex.exp l = Complex.exp l' → C (u, l) = C (u, l') := by
    intro u l l' h
    obtain ⟨m, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h2 := turn_mul (A := A) (n := 1) (fun u l => by rw [h1]; push_cast; ring) m u l'
    show A (u, l' + m * (2 * π * Complex.I)) - (l' + m * (2 * π * Complex.I)) = A (u, l') - l'
    rw [h2]
    push_cast
    ring
  have hlog : ∀ z w : ℂ, z ≠ w → Complex.exp (Complex.log (w - z)) = w - z := fun z w h =>
    Complex.exp_log (sub_ne_zero.2 h.symm)
  -- exchanging the two points does not change the logarithm of the ratio
  have hswap : ∀ u l, C (u, l) = C (u + Complex.exp l, l + π * Complex.I) := by
    have hpi : ∀ l : ℂ, Complex.exp (l + π * Complex.I) = -Complex.exp l := fun l => by
      rw [Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    obtain ⟨k, hk⟩ := int_of_exp_eq (X := ℂ × ℂ) (f := C)
      (g := fun p => C (p.1 + Complex.exp p.2, p.2 + π * Complex.I)) hC
      (hC.comp ((continuous_fst.add (Complex.continuous_exp.comp continuous_snd)).prodMk
        (continuous_snd.add continuous_const))) (fun p => by
        obtain ⟨u, l⟩ := p
        show Complex.exp (C (u, l)) = Complex.exp (C (u + Complex.exp l, l + π * Complex.I))
        rw [hCe, hCe, hpi, add_neg_cancel_right, div_neg, ← neg_div, neg_sub])
    have hk0 : ∀ u l, C (u, l) =
        C (u + Complex.exp l, l + π * Complex.I) + k * (2 * π * Complex.I) :=
      fun u l => hk (u, l)
    have h2 := hk0 0 0
    have h3 := hk0 (0 + Complex.exp 0) (0 + π * Complex.I)
    rw [hpi, add_neg_cancel_right, hCp 0 (0 + π * Complex.I + π * Complex.I) 0 (by
      rw [hpi, hpi, neg_neg])] at h3
    have h4 : (k : ℂ) * (2 * π * Complex.I) = 0 := by
      have h5 : (2:ℂ) * (k * (2 * π * Complex.I)) = 0 := by linear_combination -h2 - h3
      exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
    intro u l
    rw [hk0 u l, h4, add_zero]
  refine ⟨fun z w => (C (z, Complex.log (w - z))).im, ?_, ?_⟩
  · intro p hp
    obtain ⟨z₀, w₀⟩ := p
    have hn : z₀ ≠ w₀ := hp.2.2
    have hd : w₀ - z₀ ≠ 0 := sub_ne_zero.2 hn.symm
    let l : ℂ × ℂ → ℂ := fun q =>
      Complex.log (w₀ - z₀) + Complex.log ((q.2 - q.1) / (w₀ - z₀))
    have hl : ContinuousAt l (z₀, w₀) := by
      refine continuousAt_const.add (ContinuousAt.clog ?_ ?_)
      · exact ((continuous_snd.sub continuous_fst).div_const _).continuousAt
      · show (w₀ - z₀) / (w₀ - z₀) ∈ Complex.slitPlane
        rw [div_self hd]
        exact Complex.one_mem_slitPlane
    have hcont : ContinuousAt (fun q : ℂ × ℂ => (C (q.1, l q)).im) (z₀, w₀) :=
      Complex.continuous_im.continuousAt.comp
        (hC.continuousAt.comp (continuousAt_fst.prodMk hl))
    have heq : ∀ q ∈ {q : ℂ × ℂ | q.1 ∈ univ ∧ q.2 ∈ univ ∧ q.1 ≠ q.2},
        (C (q.1, Complex.log (q.2 - q.1))).im = (C (q.1, l q)).im := fun q hq => by
      have hq' : q.2 - q.1 ≠ 0 := sub_ne_zero.2 hq.2.2.symm
      rw [hCp q.1 (Complex.log (q.2 - q.1)) (l q) (by
        show _ = Complex.exp (Complex.log (w₀ - z₀) + Complex.log ((q.2 - q.1) / (w₀ - z₀)))
        rw [Complex.exp_add, Complex.exp_log hd, Complex.exp_log hq',
          Complex.exp_log (div_ne_zero hq' hd), mul_div_cancel₀ _ hd])]
    exact hcont.continuousWithinAt.congr heq (heq _ hp)
  · intro z _ w _ hn
    constructor
    · have h := argOf_exp_im (C (z, Complex.log (w - z)))
      rwa [hCe, hlog z w hn, add_sub_cancel] at h
    · show (C (z, Complex.log (w - z))).im = (C (w, Complex.log (z - w))).im
      rw [hswap z (Complex.log (w - z)), hlog z w hn, add_sub_cancel,
        hCp w (Complex.log (w - z) + π * Complex.I) (Complex.log (z - w)) (by
          rw [Complex.exp_add, Complex.exp_pi_mul_I, hlog z w hn, hlog w z hn.symm]
          ring)]

/-- A plane homeomorphism, or its conjugate, has a pair lift. -/
theorem pairLift_or_conj (F : ℂ ≃ₜ ℂ) : ∃ (G : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ), PairLift univ G L ∧
    (∀ z, (G z).re = (F z).re) ∧ ∀ z, (F z).im = 0 → (G z).im = 0 := by
  obtain ⟨A, hA, ha⟩ := exists_incrementLog F
  obtain ⟨B, hB, hb⟩ := exists_incrementLog F.symm
  obtain ⟨n, hn⟩ := exists_turn hA ha
  obtain ⟨m, hm⟩ := exists_turn hB hb
  rcases turn_unit hA hB ha hb hn hm with rfl | rfl
  · obtain ⟨L, hL⟩ := pairLift_of_turn_one hA ha fun u l => by rw [hn]; push_cast; ring
    exact ⟨F, L, hL, fun _ => rfl, fun _ h => h⟩
  · let G : ℂ ≃ₜ ℂ := F.trans Complex.conjLIE.toHomeomorph
    have hG : ∀ z, G z = (starRingEnd ℂ) (F z) := fun _ => rfl
    have hpi : (starRingEnd ℂ) (2 * π * Complex.I) = -(2 * π * Complex.I) := by
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    obtain ⟨L, hL⟩ := pairLift_of_turn_one (F := G) (A := fun p => (starRingEnd ℂ) (A p))
      (Complex.continuous_conj.comp hA)
      (fun u l => by
        show Complex.exp ((starRingEnd ℂ) (A (u, l))) = _
        rw [Complex.exp_conj, ha, map_sub, hG, hG])
      (fun u l => by
        show (starRingEnd ℂ) (A (u, l + 2 * π * Complex.I)) =
          (starRingEnd ℂ) (A (u, l)) + 2 * π * Complex.I
        rw [hn, map_add, map_mul, hpi, map_intCast]
        push_cast
        ring)
    refine ⟨G, L, hL, fun z => ?_, fun z h => ?_⟩
    · rw [hG, Complex.conj_re]
    · rw [hG, Complex.conj_im, h, neg_zero]

end IGBlueprint.Lib.N27_1
