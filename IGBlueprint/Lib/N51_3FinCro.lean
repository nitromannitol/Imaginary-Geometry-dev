import IGBlueprint.Lib.N51_3FinLgo
import IGBlueprint.Lib.N51_3FinSep
import IGBlueprint.Lib.N49_2FinOrd

/-!
# Node 51.3: a curve to infinity separates each point from infinity

`cross`: a connected compact set in the closed half-plane which contains real points on both sides of `u` separates `u` from infinity (`log (z - u)`
on the set and on its mirror image). `pole_split`: if a curve to infinity separates boundary points on both sides, arbitrarily far away, from
infinity before its end, then it separates each interior point from infinity before its end.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N51_3Fin

open QuantumZipper.CA.Topo
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv isClosed_past exists_cell past_mono)

local notation "I" => unitInterval

/-- Two logarithms of one function on a connected set differ by a constant. -/
theorem log_const {M : Set ℂ} (hc : IsPreconnected M) {F : ℂ → ℂ} (hF : ContinuousOn F M) (h1 : ∀ z ∈ M, exp (F z) = 1) {a b : ℂ} (ha : a ∈ M)
    (hb : b ∈ M) : F a = F b := by
  have h2 : ∀ z ∈ M, ∃ n : ℤ, F z = n * (2 * π * Complex.I) := fun z hz => Complex.exp_eq_one_iff.1 (h1 z hz)
  have h3 : IsPreconnected ((fun z => (F z / (2 * π * Complex.I)).re) '' M) :=
    hc.image _ (Complex.continuous_re.comp_continuousOn (hF.div_const _))
  have h4 : ∀ z ∈ M, ∀ n : ℤ, F z = n * (2 * π * Complex.I) → (F z / (2 * π * Complex.I)).re = n := fun z _ n e => by
    rw [e, mul_div_assoc, div_self two_pi_I_ne_zero', mul_one]; simp
  obtain ⟨n, hn⟩ := h2 a ha
  obtain ⟨m, hm⟩ := h2 b hb
  have ea := h4 a ha n hn
  have eb := h4 b hb m hm
  suffices n = m by rw [hn, hm, this]
  by_contra hne
  have key : ∀ i j : ℤ, i < j → ((i : ℝ) ∈ (fun z => (F z / (2 * π * Complex.I)).re) '' M) → ((j : ℝ) ∈ (fun z => (F z / (2 * π * Complex.I)).re) '' M) → False := by
    intro i j hij hi hj
    have h5 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    obtain ⟨z, hz, e⟩ := h3.ordConnected.out hi hj (show (i : ℝ) + 1/2 ∈ _ from ⟨by linarith, by linarith⟩)
    obtain ⟨k, hk⟩ := h2 z hz
    have e2 := (h4 z hz k hk).symm.trans e
    have e3 : (2 * k : ℤ) = 2 * i + 1 := by
      have : (2 * k : ℝ) = 2 * i + 1 := by linarith
      exact_mod_cast this
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key n m h ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
  · exact key m n h ⟨b, hb, eb⟩ ⟨a, ha, ea⟩

/-- **A connected set over a real point separates it from infinity** in the closed half-plane. -/
theorem cross {M : Set ℂ} (hM : IsCompact M) (hc : IsPreconnected M) (h0 : ∀ z ∈ M, 0 ≤ z.im) {a u b : ℝ} (ha : (a : ℂ) ∈ M) (hb : (b : ℂ) ∈ M)
    (hau : a < u) (hub : u < b) {S : Set ℂ} (hS : IsPreconnected S) (hS0 : ∀ z ∈ S, 0 ≤ z.im) (hu : (u : ℂ) ∈ S) (hd : Disjoint S M) {R : ℝ}
    (hR : ∀ z ∈ M, ‖z‖ < R) {w : ℂ} (hw : w ∈ S) : ‖w‖ < R := by
  by_contra! hwR
  set X := M ∪ conj '' M with hX
  have hXc : IsCompact X := hM.union (hM.image Complex.continuous_conj)
  have hSX : S ⊆ Xᶜ := by
    rintro z hz (h | ⟨z', h, e⟩)
    · exact disjoint_left.1 hd hz h
    · have h1 := hS0 z hz
      have h2 := h0 z' h
      rw [← e, Complex.conj_im] at h1
      have h3 : z'.im = 0 := by linarith
      have h4 : z = z' := by rw [← e]; exact Complex.conj_eq_iff_im.2 h3
      exact disjoint_left.1 hd hz (h4 ▸ h)
  obtain ⟨g, hg, hge⟩ := hasLogOn_of_not_separates hXc (hS.subset_connectedComponentIn hu hSX hw)
  obtain ⟨l, hl, hle⟩ := log_ball (a := 0) (w := w) (r := R) (by rwa [sub_zero])
  have hXb : X ⊆ ball 0 R := by
    rintro z (h | ⟨z', h, rfl⟩)
    · rw [mem_ball_zero_iff]; exact hR z h
    · rw [mem_ball_zero_iff, Complex.norm_conj]; exact hR z' h
  have hnu : ∀ z ∈ M, z - u ≠ 0 := fun z hz e => disjoint_left.1 hd hu (sub_eq_zero.1 e ▸ hz)
  have hL : ∀ z ∈ X, exp (g z + l z) = z - u := fun z hz => by
    have h1 : z - w ≠ 0 := fun e => by
      have := hXb hz
      rw [mem_ball_zero_iff, sub_eq_zero.1 e] at this
      exact absurd this (not_lt.2 hwR)
    rw [Complex.exp_add, hge z hz, hle z (hXb hz), div_mul_cancel₀ _ h1]
  have hLc : ContinuousOn (fun z => g z + l z) X := hg.add (hl.mono hXb)
  -- the logarithm in the upper half-plane
  have hlog : ContinuousOn (fun z : ℂ => Complex.log (z - u)) M := fun z hz => by
    have h1 := hnu z hz
    have h2 : 0 ≤ (z - u).im := by simpa using h0 z hz
    have h3 : ContinuousWithinAt Complex.log {y : ℂ | 0 ≤ y.im} (z - u) := by
      by_cases h4 : z - u ∈ Complex.slitPlane
      · exact (continuousAt_clog h4).continuousWithinAt
      · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h4
        exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero (lt_of_le_of_ne h4.1 fun e => h1 (Complex.ext e h4.2)) h4.2
    exact ContinuousWithinAt.comp (f := fun y : ℂ => y - u) (g := Complex.log) h3 (by fun_prop) fun y hy => by simpa using h0 y hy
  have e1 := log_const hc (F := fun z => g z + l z - Complex.log (z - u)) ((hLc.mono subset_union_left).sub hlog)
    (fun z hz => by rw [Complex.exp_sub, hL z (Or.inl hz), Complex.exp_log (hnu z hz), div_self (hnu z hz)]) ha hb
  have hcM : MapsTo conj M X := fun z hz => Or.inr ⟨z, hz, rfl⟩
  have e2 := log_const hc (F := fun z => g (conj z) + l (conj z) - conj (Complex.log (z - u)))
    ((hLc.comp Complex.continuous_conj.continuousOn hcM).sub (Complex.continuous_conj.comp_continuousOn hlog))
    (fun z hz => by
      have h1 := hnu z hz
      have h2 : conj z - (u : ℂ) = conj (z - u) := by rw [map_sub, Complex.conj_ofReal]
      rw [Complex.exp_sub, hL _ (hcM hz), Complex.exp_conj, Complex.exp_log h1, h2, div_self ((map_ne_zero _).2 h1)]) ha hb
  simp only [Complex.conj_ofReal] at e1 e2
  have e3 : Complex.log ((a : ℂ) - u) - conj (Complex.log ((a : ℂ) - u)) = Complex.log ((b : ℂ) - u) - conj (Complex.log ((b : ℂ) - u)) := by
    linear_combination e2 - e1
  have e4 := congrArg Complex.im e3
  have a1 : (Complex.log ((a : ℂ) - u)).im = π := by
    rw [Complex.log_im, ← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (sub_neg.2 hau)
  have a2 : (Complex.log ((b : ℂ) - u)).im = 0 := by
    rw [Complex.log_im, ← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (sub_pos.2 hub).le
  rw [Complex.sub_im, Complex.sub_im, Complex.conj_im, Complex.conj_im, a1, a2] at e4
  linarith [Real.pi_pos]

/-- The component is the same along a connected set of the closed half-plane. -/
theorem cell_const {P J : Set Sph} (hP : IsClosed P) (hJ : IsPreconnected J) (hJc : J ⊆ closure half) (hJP : Disjoint J P) {x y : Sph} (hx : x ∈ J)
    (hy : y ∈ J) : Sv P x = Sv P y := by
  have hcell : ∀ p ∈ J, N36_2Fin.Cell P p (Sv P p) := fun p hp => exists_cell hP (hJc hp) (disjoint_left.1 hJP hp)
  choose! N n1 n2 n3 using fun p hp => (hcell p hp).near
  have hloc : ∀ p ∈ J, ∀ q ∈ J, q ∈ N p → Sv P q = Sv P p := fun p hp q hq hqN => by
    refine (hcell p hp).eq_of hP (hJc hq) (disjoint_left.1 hJP hq) (mem_closure_iff.2 fun O hO hqO => ?_)
    obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 (hJc hq) _ (hO.inter (n1 p hp)) ⟨hqO, hqN⟩
    exact ⟨r, hr.1, n3 p hp ⟨hr.2, hr'⟩⟩
  by_contra hne
  obtain ⟨p, hp, h1, h2⟩ := hJ (⋃ q ∈ {q ∈ J | Sv P q = Sv P y}, N q) (⋃ q ∈ {q ∈ J | Sv P q ≠ Sv P y}, N q)
    (isOpen_biUnion fun q hq => n1 q hq.1) (isOpen_biUnion fun q hq => n1 q hq.1)
    (fun q hq => (em (Sv P q = Sv P y)).elim (fun h => Or.inl (mem_biUnion (show q ∈ {q ∈ J | _} from ⟨hq, h⟩) (n2 q hq)))
      fun h => Or.inr (mem_biUnion (show q ∈ {q ∈ J | _} from ⟨hq, h⟩) (n2 q hq)))
    ⟨y, hy, mem_biUnion (show y ∈ {q ∈ J | _} from ⟨hy, rfl⟩) (n2 y hy)⟩ ⟨x, hx, mem_biUnion (show x ∈ {q ∈ J | _} from ⟨hx, hne⟩) (n2 x hx)⟩
  simp only [mem_iUnion] at h1 h2
  obtain ⟨q, hq, h1⟩ := h1
  obtain ⟨q', hq', h2⟩ := h2
  exact hq'.2 ((hloc q' hq'.1 p hp h2).symm.trans ((hloc q hq.1 p hp h1).trans hq.2))

end IGBlueprint.Lib.N51_3Fin
