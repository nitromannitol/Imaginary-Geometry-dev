import InteractingSLE.Foundations.Topology.SimplyConnected
import IGBlueprint.Lib.N27_1FinChart

/-!
# Node 27.1: cutting a ring domain in the half-plane

`L` is a compact connected subset of `H` with connected complement in `H`. The vertical segment
from the real line up to the first point of `L` above it turns `H \ L` into a simply connected
domain (`slit_domain`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint

/-- The closed vertical segment above the real point `c`, up to height `y`. -/
def vcut (c y : ℝ) : Set ℂ := {z | z.re = c ∧ 0 ≤ z.im ∧ z.im ≤ y}

theorem isClosed_vcut (c y : ℝ) : IsClosed (vcut c y) :=
  (isClosed_eq Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

theorem convex_vcut (c y : ℝ) : Convex ℝ (vcut c y) :=
  ((convex_singleton c).is_linear_preimage Complex.reLm.isLinear).inter
    ((convex_Icc (0 : ℝ) y).is_linear_preimage Complex.imLm.isLinear)

theorem const_convex {U A : Set ℂ} {f : ℂ → Bool} (hf : ContinuousOn f U) (hA : Convex ℝ A)
    (hAU : A ⊆ U) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : f x = f y :=
  hA.isPreconnected.constant (hf.mono hAU) hx hy

theorem slit_preconnected {L : Set ℂ} (hLc : IsCompact L) (hLH : L ⊆ H)
    (hW : IsPreconnected (H \ L)) {c y₁ : ℝ} (hy₁ : 0 < y₁)
    (hfree : ∀ y : ℝ, 0 < y → y < y₁ → (⟨c, y⟩ : ℂ) ∉ L) (htop : (⟨c, y₁⟩ : ℂ) ∈ L) :
    IsPreconnected (H \ (L ∪ vcut c y₁)) := by
  set U := H \ (L ∪ vcut c y₁) with hU
  refine isPreconnected_of_forall_constant fun f hf => ?_
  -- bounds of L
  obtain ⟨ε, hε, hLε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ L, ε ≤ z.im := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun z hz => hz.elim⟩
    · obtain ⟨w, hw, hmin⟩ := hLc.exists_isMinOn hne Complex.continuous_im.continuousOn
      exact ⟨w.im, hLH hw, fun z hz => hmin hz⟩
  obtain ⟨M₀, hM₀⟩ := hLc.isBounded.exists_norm_le
  set M : ℝ := max (max M₀ 0) (max |c| y₁) + 1 with hM
  have hMc : |c| < M := by
    have := le_max_left |c| y₁
    have := le_max_right (max M₀ 0) (max |c| y₁)
    linarith
  have hMy : y₁ < M := by
    have := le_max_right |c| y₁
    have := le_max_right (max M₀ 0) (max |c| y₁)
    linarith
  have hML : ∀ z ∈ L, ‖z‖ < M := fun z hz => by
    have h1 := hM₀ z hz
    have h2 := le_max_left M₀ (0 : ℝ)
    have h3 := le_max_left (max M₀ 0) (max |c| y₁)
    linarith
  have hM0 : 0 < M := (abs_nonneg c).trans_lt hMc
  have mU : ∀ z : ℂ, 0 < z.im → z ∉ L → ¬ (z.re = c ∧ z.im ≤ y₁) → z ∈ U := fun z h1 h2 h3 =>
    ⟨h1, fun h => h.elim h2 fun h => h3 ⟨h.1, h.2.2⟩⟩
  -- the chain of convex pieces near the boundary of the half-plane
  let A₁ : Set ℂ := {z | 0 < z.im ∧ z.im < ε ∧ z.re < c}
  let A₂ : Set ℂ := {z | 0 < z.im ∧ z.re < -M}
  let A₃ : Set ℂ := {z | M < z.im}
  let A₄ : Set ℂ := {z | 0 < z.im ∧ M < z.re}
  let A₅ : Set ℂ := {z | 0 < z.im ∧ z.im < ε ∧ c < z.re}
  have cI : ∀ s : Set ℝ, Convex ℝ s → Convex ℝ {z : ℂ | z.im ∈ s} := fun s hs =>
    hs.is_linear_preimage Complex.imLm.isLinear
  have cR : ∀ s : Set ℝ, Convex ℝ s → Convex ℝ {z : ℂ | z.re ∈ s} := fun s hs =>
    hs.is_linear_preimage Complex.reLm.isLinear
  have c₁ : Convex ℝ A₁ := (cI _ (convex_Ioi 0)).inter ((cI _ (convex_Iio ε)).inter (cR _ (convex_Iio c)))
  have c₂ : Convex ℝ A₂ := (cI _ (convex_Ioi 0)).inter (cR _ (convex_Iio (-M)))
  have c₃ : Convex ℝ A₃ := cI _ (convex_Ioi M)
  have c₄ : Convex ℝ A₄ := (cI _ (convex_Ioi 0)).inter (cR _ (convex_Ioi M))
  have c₅ : Convex ℝ A₅ := (cI _ (convex_Ioi 0)).inter ((cI _ (convex_Iio ε)).inter (cR _ (convex_Ioi c)))
  have nre : ∀ z : ℂ, M ≤ |z.re| → z ∉ L := fun z hz hL =>
    absurd (hML z hL) (not_lt.2 (hz.trans (Complex.abs_re_le_norm z)))
  have nim : ∀ z : ℂ, M ≤ |z.im| → z ∉ L := fun z hz hL =>
    absurd (hML z hL) (not_lt.2 (hz.trans (Complex.abs_im_le_norm z)))
  have hc' := abs_lt.1 hMc
  have u₁ : A₁ ⊆ U := fun z hz => mU z hz.1 (fun h => absurd (hLε z h) (not_le.2 hz.2.1))
    fun h => absurd h.1 hz.2.2.ne
  have u₂ : A₂ ⊆ U := fun z hz => mU z hz.1 (nre z (by
    have h2 : z.re < -M := hz.2
    rw [abs_of_neg (by linarith)]; linarith)) fun h => by
      have h2 : z.re < -M := hz.2
      rw [h.1] at h2; linarith
  have u₃ : A₃ ⊆ U := fun z hz => by
    have h2 : M < z.im := hz
    exact mU z (hM0.trans h2) (nim z (by rw [abs_of_pos (hM0.trans h2)]; exact h2.le))
      fun h => by linarith [h.2]
  have u₄ : A₄ ⊆ U := fun z hz => mU z hz.1 (nre z (by
    have h2 : M < z.re := hz.2
    rw [abs_of_pos (hM0.trans h2)]; exact h2.le)) fun h => by
      have h2 : M < z.re := hz.2
      rw [h.1] at h2; linarith
  have u₅ : A₅ ⊆ U := fun z hz => mU z hz.1 (fun h => absurd (hLε z h) (not_le.2 hz.2.1))
    fun h => absurd h.1 hz.2.2.ne'
  let p₂ : ℂ := ⟨-M - 1, ε / 2⟩
  let p₃ : ℂ := ⟨-M - 1, M + 1⟩
  let p₄ : ℂ := ⟨M + 1, M + 1⟩
  let p₅ : ℂ := ⟨M + 1, ε / 2⟩
  have h12 : p₂ ∈ A₁ := ⟨half_pos hε, half_lt_self hε, show -M - 1 < c by linarith⟩
  have h22 : p₂ ∈ A₂ := ⟨half_pos hε, show -M - 1 < -M by linarith⟩
  have h23 : p₃ ∈ A₂ := ⟨show 0 < M + 1 by linarith, show -M - 1 < -M by linarith⟩
  have h33 : p₃ ∈ A₃ := show M < M + 1 by linarith
  have h34 : p₄ ∈ A₃ := show M < M + 1 by linarith
  have h44 : p₄ ∈ A₄ := ⟨show 0 < M + 1 by linarith, show M < M + 1 by linarith⟩
  have h45 : p₅ ∈ A₄ := ⟨half_pos hε, show M < M + 1 by linarith⟩
  have h55 : p₅ ∈ A₅ := ⟨half_pos hε, half_lt_self hε, show c < M + 1 by linarith⟩
  set a := f p₂ with ha
  have ea : f p₅ = a := by
    rw [ha, const_convex hf c₂ u₂ h22 h23, const_convex hf c₃ u₃ h33 h34,
      const_convex hf c₄ u₄ h44 h45]
  -- the two sides of the cut carry the value a
  have side : ∀ y : ℝ, 0 < y → y < y₁ → ∃ r > 0, ∀ z : ℂ, dist z ⟨c, y⟩ < r → 0 < z.im →
      z ∉ L ∧ (z.re ≠ c → f z = a) := by
    intro y hy hyy
    let s : Set ℂ := segment ℝ (⟨c, 0⟩ : ℂ) ⟨c, y⟩
    have hs : ∀ z ∈ s, z.re = c ∧ 0 ≤ z.im ∧ z.im ≤ y := by
      rintro z ⟨α, β, hα, hβ, hab, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rw [← add_mul, hab, one_mul]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, mul_zero, zero_add]
        positivity
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, mul_zero, zero_add]
        nlinarith
    have hdis : Disjoint s L := Set.disjoint_left.2 fun z hz hzL => by
      obtain ⟨h1, h2, h3⟩ := hs z hz
      have h4 : z = ⟨c, z.im⟩ := by rw [← h1]
      have h5 : 0 < z.im := hLH hzL
      rw [h4] at hzL
      exact hfree z.im h5 (h3.trans_lt hyy) hzL
    have hsc : IsCompact s := by
      have : s = (fun t : ℝ => (⟨c, 0⟩ : ℂ) + t • ((⟨c, y⟩ : ℂ) - ⟨c, 0⟩)) '' Icc 0 1 :=
        segment_eq_image' ℝ _ _
      rw [this]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨r, hr, hrd⟩ := hdis.exists_thickenings hsc hLc.isClosed
    have hrL : Disjoint (thickening r s) L := hrd.mono_right (self_subset_thickening hr L)
    have hcv : Convex ℝ (thickening r s) := (convex_segment _ _).thickening r
    have hy_s : (⟨c, y⟩ : ℂ) ∈ s := right_mem_segment ℝ _ _
    have h0_s : (⟨c, 0⟩ : ℂ) ∈ s := left_mem_segment ℝ _ _
    let η : ℝ := min (r / 4) (ε / 2)
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ r / 4 := min_le_left _ _
    have hη2 : η ≤ ε / 2 := min_le_right _ _
    have near : ∀ x : ℝ, |x| = η → (⟨c + x, η⟩ : ℂ) ∈ thickening r s := fun x hx => by
      refine mem_thickening_iff.2 ⟨_, h0_s, ?_⟩
      rw [dist_eq_norm]
      calc ‖(⟨c + x, η⟩ : ℂ) - ⟨c, 0⟩‖ ≤ |((⟨c + x, η⟩ : ℂ) - ⟨c, 0⟩).re| +
            |((⟨c + x, η⟩ : ℂ) - ⟨c, 0⟩).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = η + η := by simp [hx, abs_of_pos hη]
        _ < r := by linarith
    refine ⟨r, hr, fun z hz him => ?_⟩
    have hzT : z ∈ thickening r s := mem_thickening_iff.2 ⟨_, hy_s, hz⟩
    refine ⟨fun h => Set.disjoint_left.1 hrL hzT h, fun hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let B : Set ℂ := thickening r s ∩ ({z | 0 < z.im} ∩ {z | z.re < c})
      have hB : Convex ℝ B := hcv.inter ((cI _ (convex_Ioi 0)).inter (cR _ (convex_Iio c)))
      have hBU : B ⊆ U := fun w hw => mU w hw.2.1 (fun h => Set.disjoint_left.1 hrL hw.1 h)
        fun h => absurd h.1 hw.2.2.ne
      have hq : (⟨c + -η, η⟩ : ℂ) ∈ B :=
        ⟨near (-η) (by rw [abs_neg, abs_of_pos hη]), hη, show c + -η < c by linarith⟩
      have hq' : (⟨c + -η, η⟩ : ℂ) ∈ A₁ := ⟨hη, show η < ε by linarith, show c + -η < c by linarith⟩
      rw [const_convex hf hB hBU ⟨hzT, him, hlt⟩ hq, const_convex hf c₁ u₁ hq' h12]
    · let B : Set ℂ := thickening r s ∩ ({z | 0 < z.im} ∩ {z | c < z.re})
      have hB : Convex ℝ B := hcv.inter ((cI _ (convex_Ioi 0)).inter (cR _ (convex_Ioi c)))
      have hBU : B ⊆ U := fun w hw => mU w hw.2.1 (fun h => Set.disjoint_left.1 hrL hw.1 h)
        fun h => absurd h.1 hw.2.2.ne'
      have hq : (⟨c + η, η⟩ : ℂ) ∈ B :=
        ⟨near η (abs_of_pos hη), hη, show c < c + η by linarith⟩
      have hq' : (⟨c + η, η⟩ : ℂ) ∈ A₅ := ⟨hη, show η < ε by linarith, show c < c + η by linarith⟩
      rw [const_convex hf hB hBU ⟨hzT, him, hgt⟩ hq, const_convex hf c₅ u₅ hq' h55, ea]
  -- extend f across the cut
  have hUo : IsOpen U := by
    have : U = H ∩ (L ∪ vcut c y₁)ᶜ := rfl
    rw [this]
    exact isOpen_H.inter (hLc.isClosed.union (isClosed_vcut c y₁)).isOpen_compl
  let g : ℂ → Bool := fun z => if z ∈ vcut c y₁ then a else f z
  have hg : ContinuousOn g (H \ L) := by
    intro z hz
    by_cases hv : z ∈ vcut c y₁
    · have h1 : z.im < y₁ := lt_of_le_of_ne hv.2.2 fun e => hz.2 (by
        have : z = ⟨c, y₁⟩ := Complex.ext hv.1 e
        rw [this]; exact htop)
      have hz' : z = ⟨c, z.im⟩ := Complex.ext hv.1 rfl
      obtain ⟨r, hr, hs⟩ := side z.im hz.1 h1
      have h2 : ∀ᶠ w in 𝓝[H \ L] z, g w = a := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)]
          with w hw hwr
        show (if w ∈ vcut c y₁ then a else f w) = a
        split_ifs with h
        · rfl
        · rw [← hz'] at hs
          by_cases hc : w.re = c
          · exfalso
            refine h ⟨hc, le_of_lt hw.1, ?_⟩
            by_contra h3
            exact h ⟨hc, le_of_lt hw.1, not_lt.1 fun h4 => by
              have h5 : (⟨c, y₁⟩ : ℂ) ∉ L := by
                refine (hs ⟨c, y₁⟩ ?_ hy₁).1
                have h6 : dist (⟨c, y₁⟩ : ℂ) z ≤ dist w z := by
                  have e1 : dist (⟨c, y₁⟩ : ℂ) z = dist y₁ z.im := Complex.dist_of_re_eq hv.1.symm
                  have e2 : dist w z = dist w.im z.im := Complex.dist_of_re_eq (hc.trans hv.1.symm)
                  rw [e1, e2]
                  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith), abs_of_pos (by linarith)]
                  linarith
                exact h6.trans_lt hwr
              exact h5 htop⟩
          · exact (hs w hwr hw.1).2 hc
      have h3 : g z = a := by show (if z ∈ vcut c y₁ then a else f z) = a; rw [ite_eq_left hv]
      show Tendsto g _ (𝓝 (g z))
      rw [h3]
      exact tendsto_const_nhds.congr' (h2.mono fun w hw => hw.symm)
    · have hzU : z ∈ U := ⟨hz.1, fun h => h.elim hz.2 hv⟩
      have h1 : ContinuousAt f z := hf.continuousAt (hUo.mem_nhds hzU)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [hUo.mem_nhds hzU] with w hw
      show f w = if w ∈ vcut c y₁ then a else f w
      rw [ite_eq_right fun h => hw.2 (Or.inr h)]
  intro x hx y hy
  have h := hW.constant hg (x := x) (y := y) ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
    ⟨hy.1, fun h => hy.2 (Or.inl h)⟩
  have e : ∀ w ∈ U, g w = f w := fun w hw => by
    show (if w ∈ vcut c y₁ then a else f w) = f w
    rw [ite_eq_right fun h => hw.2 (Or.inr h)]
  rw [e x hx, e y hy] at h
  exact h

/-- **The slit ring domain is simply connected.** -/
theorem slit_domain {L : Set ℂ} (hLc : IsCompact L) (hLH : L ⊆ H) (hL : IsConnected L)
    (hW : IsPreconnected (H \ L)) {z₀ : ℂ} (hz₀ : z₀ ∈ L) :
    ∃ y₁ : ℝ, 0 < y₁ ∧ IsOpen (H \ (L ∪ vcut z₀.re y₁)) ∧ IsConnected (H \ (L ∪ vcut z₀.re y₁)) ∧
      IsSimplyConnected (H \ (L ∪ vcut z₀.re y₁)) := by
  set c := z₀.re
  -- the first point of L on the vertical line
  have hT : IsCompact (L ∩ {z | z.re = c}) :=
    hLc.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  obtain ⟨p, ⟨hpL, hpc⟩, hmin⟩ := hT.exists_isMinOn ⟨z₀, hz₀, rfl⟩ Complex.continuous_im.continuousOn
  have hp : (⟨c, p.im⟩ : ℂ) = p := Complex.ext (Eq.symm hpc) rfl
  have hp0 : 0 < p.im := hLH hpL
  have hfree : ∀ y : ℝ, 0 < y → y < p.im → (⟨c, y⟩ : ℂ) ∉ L := fun y _ hy h =>
    absurd (hmin (a := (⟨c, y⟩ : ℂ)) ⟨h, rfl⟩) (not_le.2 hy)
  have hpre := slit_preconnected hLc hLH hW hp0 hfree (by rw [hp]; exact hpL)
  have hopen : IsOpen (H \ (L ∪ vcut c p.im)) :=
    isOpen_H.inter (hLc.isClosed.union (isClosed_vcut c p.im)).isOpen_compl
  have hne : (H \ (L ∪ vcut c p.im)).Nonempty := by
    obtain ⟨M, hM⟩ := hLc.isBounded.exists_norm_le
    refine ⟨⟨c, max M p.im + 1⟩, ?_, ?_⟩
    · show 0 < max M p.im + 1
      have := le_max_right M p.im; linarith
    · rintro (h | h)
      · have h1 := hM _ h
        have h2 := (le_abs_self _).trans (Complex.abs_im_le_norm (⟨c, max M p.im + 1⟩ : ℂ))
        have h3 : max M p.im + 1 ≤ M := h2.trans h1
        have := le_max_left M p.im; linarith
      · have h3 : max M p.im + 1 ≤ p.im := h.2.2
        have := le_max_right M p.im; linarith
  refine ⟨p.im, hp0, hopen, ⟨hne, hpre⟩, ?_⟩
  refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded hopen ⟨hne, hpre⟩ fun a ha => ?_
  -- the complement is connected and contains the lower half-plane
  have hlow : IsPreconnected {z : ℂ | z.im ≤ 0} :=
    ((convex_Iic (0 : ℝ)).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  have hcomp : (H \ (L ∪ vcut c p.im))ᶜ = ({z : ℂ | z.im ≤ 0} ∪ vcut c p.im) ∪ L := by
    ext z
    constructor
    · intro h
      by_cases h0 : z.im ≤ 0
      · exact Or.inl (Or.inl h0)
      · by_contra h1
        exact h ⟨not_le.1 h0, fun h2 => h1 (h2.elim Or.inr fun h3 => Or.inl (Or.inr h3))⟩
    · rintro ((h | h) | h) h'
      · exact absurd (show 0 < z.im from h'.1) (not_lt.2 h)
      · exact h'.2 (Or.inr h)
      · exact h'.2 (Or.inl h)
  have hconn : IsPreconnected (H \ (L ∪ vcut c p.im))ᶜ := by
    rw [hcomp]
    refine IsPreconnected.union p ?_ hpL ?_ hL.isPreconnected
    · exact Or.inr ⟨hpc, hp0.le, le_rfl⟩
    · exact IsPreconnected.union (⟨c, 0⟩ : ℂ) (show (0 : ℝ) ≤ 0 from le_rfl)
        ⟨rfl, le_rfl, hp0.le⟩ hlow (convex_vcut c p.im).isPreconnected
  rw [hconn.connectedComponentIn ha]
  intro hb
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hmem : (⟨0, -(|M| + 1)⟩ : ℂ) ∈ (H \ (L ∪ vcut c p.im))ᶜ := by
    rw [hcomp]
    refine Or.inl (Or.inl ?_)
    show -(|M| + 1) ≤ 0
    have := abs_nonneg M; linarith
  have h1 := hM _ hmem
  have h2 := Complex.abs_im_le_norm (⟨0, -(|M| + 1)⟩ : ℂ)
  have h3 : |(-(|M| + 1) : ℝ)| = |M| + 1 := by
    rw [abs_neg, abs_of_pos (by have := abs_nonneg M; linarith)]
  have h4 : |M| + 1 ≤ M := by rw [← h3]; exact h2.trans h1
  have := le_abs_self M
  linarith

end IGBlueprint.Lib.N27_1Fin
