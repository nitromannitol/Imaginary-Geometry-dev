import IGBlueprint.Lib.N79_1FedPtrCrs
import IGBlueprint.Lib.N79_1FedConFld
import IGBlueprint.Lib.N79_1FedRwfMov
import IGBlueprint.Lib.N79_1CloEdg

/-!
# Two chords with a common arc at a real contact have their roots on the same side

`same_side`: let a piece of the chord `K` (root 0) about a contact `p`, read by the chart `Υ`, be an arc of the chord `N` (root `-y`), in the same direction. Then
`p` and `Υ p + y` have the same sign: both roots are on the left of the contact, or both on the right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPtr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Cht)
open IGBlueprint.Lib.N79_1FedRwf (tr_cont tr_inj)
open IGBlueprint.Lib.N18_1Fin (rch im_real)

/-- The round coordinate of the plane and its inverse. -/
def rc (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)
def rci (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

theorem rci_rc {z : ℂ} (h : z ≠ -Complex.I) : rci (rc z) = z := by
  have h1 : z + Complex.I ≠ 0 := fun h' => h (eq_neg_of_add_eq_zero_left h')
  have h2 : (1 - (z - Complex.I) / (z + Complex.I)) = 2 * Complex.I / (z + Complex.I) := by field_simp; ring
  rw [rci, rc, h2]
  field_simp
  ring

theorem ne_neg {z : ℂ} (h : -1 < z.im) : z ≠ -Complex.I := fun e => by rw [e] at h; simp at h

theorem rc_im (x : ℝ) : (rc x).im = -(2 * x) / (x ^ 2 + 1) := im_real x

/-- The points below the real line are outside the disc. -/
theorem rc_out {z : ℂ} (h : z.im < 0) (h1 : -1 < z.im) : 1 < ‖rc z‖ := by
  have h2 : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 fun h' => ne_neg h1 (eq_neg_of_add_eq_zero_left h')
  rw [rc, norm_div, one_lt_div h2]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

theorem rc_deriv {z : ℂ} (h : z ≠ -Complex.I) : ∃ m, m ≠ 0 ∧ HasStrictDerivAt rc m z := by
  have h1 : z + Complex.I ≠ 0 := fun h' => h (eq_neg_of_add_eq_zero_left h')
  have a : HasStrictDerivAt (fun z : ℂ => z - Complex.I) 1 z := by
    simpa only [sub_eq_add_neg, id] using HasStrictDerivAt.add_const (-Complex.I) (hasStrictDerivAt_id z)
  have b : HasStrictDerivAt (fun z : ℂ => z + Complex.I) 1 z := HasStrictDerivAt.add_const Complex.I (hasStrictDerivAt_id z)
  refine ⟨_, ?_, HasStrictDerivAt.div a b h1⟩
  refine div_ne_zero ?_ (pow_ne_zero _ h1)
  have : 1 * (z + Complex.I) - (z - Complex.I) * 1 = 2 * Complex.I := by ring
  rw [this]; simp

theorem rci_deriv {w : ℂ} (h : w ≠ 1) : ∃ m, m ≠ 0 ∧ HasStrictDerivAt rci m w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.2 h.symm
  refine ⟨_, ?_, (((hasStrictDerivAt_id w).const_add 1).const_mul Complex.I).div ((hasStrictDerivAt_id w).const_sub 1) h1⟩
  refine div_ne_zero ?_ (pow_ne_zero _ h1)
  simp only [id]
  have : Complex.I * 1 * (1 - w) - Complex.I * (1 + w) * -1 = 2 * Complex.I := by ring
  rw [this]; simp

theorem rc_ne {z : ℂ} (h : z ≠ -Complex.I) : rc z ≠ 1 := fun e => by
  have h1 : z + Complex.I ≠ 0 := fun h' => h (eq_neg_of_add_eq_zero_left h')
  rw [rc, div_eq_one_iff_eq h1] at e
  have h2 : 2 * Complex.I = 0 := by linear_combination -e
  simp at h2

/-- A function with a derivative is nearly affine. -/
theorem affine_near {f : ℂ → ℂ} {m x : ℂ} (h : HasStrictDerivAt f m x) {c : ℝ} (hc : 0 < c) : ∃ B ∈ 𝓝 x, ∀ z ∈ B, ∀ ζ ∈ B, ‖f ζ - f z - m * (ζ - z)‖ ≤ c * ‖ζ - z‖ := by
  have h1 := h.hasStrictFDerivAt.isLittleO.def hc
  obtain ⟨U, hU, V, hV, hs⟩ := mem_nhds_prod_iff.1 h1
  refine ⟨U ∩ V, inter_mem hU hV, fun z hz ζ hζ => ?_⟩
  have := hs (Set.mk_mem_prod hζ.1 hz.2)
  simpa [mul_comm] using this

variable {Υ : ℂ → ℂ} {x₀ δ : ℝ}

theorem same_side (hC : Cht Υ x₀ δ) {K N : Curve} (hK : K.Simple) (K0 : K.run 0 = pt 0) (K1 : K.run 1 = pole) (Kh : K.trace ⊆ closure half) (Kp : realPt 1 ∉ K.trace)
    (Kn : realPt (-1) ∉ K.trace) {y : ℝ} (hN : N.Simple) (N0 : N.run 0 = pt ((-y : ℝ) : ℂ)) (N1 : N.run 1 = pole) (Nh : N.trace ⊆ closure half)
    (Np : realPt (-y + 1) ∉ N.trace) (Nn : realPt (-y - 1) ∉ N.trace) {u v σ p x₁ : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (hσ : σ ∈ Ioo u v)
    (hr : N79_1Fed.Runs Υ x₀ δ K N u v) (hp : K.run σ = pt p) (hpb : |p - x₀| < δ) (hx : Υ p = x₁) : 0 < p * (x₁ + y) := by
  have hσ01 : σ ∈ Ioo (0:ℝ) 1 := ⟨hu.trans_lt hσ.1, hσ.2.trans_le hv⟩
  have hpB : (p : ℂ) ∈ ball (x₀ : ℂ) δ := by rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  set m : Sph → Sph := fun x => pt (Υ (value x)) with hm
  have hKb : K.run '' Icc u v ⊆ pt '' ball (x₀ : ℂ) δ := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, -, e⟩ := hr.1 s hs
    exact ⟨z, hz, e.symm⟩
  obtain ⟨a, ha, b, hb, φ, φc, φ0, φ1, φm, φe, φi⟩ := clock_of hK hN hu hv hσ (m := m) ((N79_1FedRwl.read_cont isOpen_ball hC.diff.continuousOn).mono hKb)
    (fun q hq q' hq' h => by
      obtain ⟨z, hz, rfl⟩ := hKb hq
      obtain ⟨z', hz', rfl⟩ := hKb hq'
      rw [hC.inj hz hz' (OnePoint.coe_injective h)]) hr.2
  -- the chord `N`, moved to the root 0
  obtain ⟨κ, hκ, κe⟩ := N62_7Fin.map_clock hN (tr_cont y).continuousOn
  set M := N.map (translate (y : ℂ)) with hM
  have Mt : M.trace = translate (y : ℂ) '' N.trace := N6_3Fin.map_trace_of (tr_cont y) N
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hMs : M.Simple := (ExtWangWuLevel.map_simple hN (tr_cont y) (tr_inj y)).1
  have hoff : ∀ x : ℝ, realPt (-y + x) ∉ N.trace → realPt x ∉ M.trace := fun x h h1 => by
    rw [Mt] at h1
    obtain ⟨q, hq, e⟩ := h1
    have h2 : q = realPt (-y + x) := tr_inj y (e.trans (by
      show pt (x : ℂ) = pt (((-y + x : ℝ) : ℂ) + y); push_cast; congr 1; ring))
    exact h (h2 ▸ hq)
  have cN : Crs (rch M) := by
    refine crs_of hMs ?_ ?_ ?_ (hoff 1 Np) (hoff (-1) (by rwa [← sub_eq_add_neg]))
    · have := κe 0 i0
      rw [hκ.zero, N0] at this
      rw [this]; show pt _ = pt _; push_cast; congr 1; ring
    · have := κe 1 i1
      rw [hκ.one, N1] at this
      rw [this]; rfl
    · rw [Mt]; rintro _ ⟨q, hq, rfl⟩
      by_cases h : q = pole
      · rw [h]; exact N17_2Chart.pole_mem
      · obtain ⟨z, rfl, hz⟩ := N79_1Clo.half_mem (Nh hq) h
        exact N6_1.pt_mem_closure_half' (show 0 ≤ (z + y).im by simpa using hz)
  have cK : Crs (rch K) := crs_of hK K0 K1 Kh Kp Kn
  -- the two signs are not 0
  have hσI := Ioo_subset_Icc_self hσ01
  have eσ : N.run (φ σ) = pt (x₁ : ℂ) := by rw [φe σ ⟨ha.2.le, hb.1.le⟩, hp, hm, ← hx]; rfl
  have p0 : p ≠ 0 := fun h => by
    rw [h, Complex.ofReal_zero, ← K0] at hp
    exact hσ01.1.ne' (hK hσI i0 hp)
  have q0 : x₁ + y ≠ 0 := fun h => by
    have h1 : x₁ = -y := by linarith
    rw [h1, ← N0] at eσ
    have h2 := hN (φm hσI) i0 eσ
    exact hσ01.1.ne (φi 0 i0 (by rw [φ0, h2]))
  -- the chart in round coordinates
  set T : ℂ → ℂ := fun w => rc (Υ (rci w) + y) with hT
  have pn : (p : ℂ) ≠ -Complex.I := ne_neg (by simp)
  have Tz : ∀ {z : ℂ}, z ≠ -Complex.I → T (rc z) = rc (Υ z + y) := fun h => by simp only [hT, rci_rc h]
  have Tp : T (rc p) = rc ((x₁ + y : ℝ) : ℂ) := by rw [Tz pn, hx]; push_cast; rfl
  obtain ⟨m₁, h1, d1⟩ := rci_deriv (rc_ne pn)
  have d2 : HasStrictDerivAt Υ (deriv Υ p) p := (hC.diff.analyticAt (isOpen_ball.mem_nhds hpB)).hasStrictDerivAt
  have h2 : deriv Υ p ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hC.diff hC.inj hpB
  obtain ⟨m₃, h3, d3⟩ := rc_deriv (z := Υ p + y) (by rw [hx]; exact ne_neg (by simp))
  have dT : HasStrictDerivAt T (m₃ * (deriv Υ p * m₁)) (rc p) := by
    have e2 : HasStrictDerivAt Υ (deriv Υ p) (rci (rc p)) := by rw [rci_rc pn]; exact d2
    have e3 : HasStrictDerivAt rc m₃ (Υ (rci (rc p)) + y) := by rw [rci_rc pn]; exact d3
    have e4 : HasStrictDerivAt (fun w => Υ (rci w) + y) (deriv Υ p * m₁) (rc p) := HasStrictDerivAt.add_const _ (HasStrictDerivAt.comp (rc p) e2 d1)
    exact HasStrictDerivAt.comp (rc p) (h₂ := rc) e3 e4
  have m0 : m₃ * (deriv Υ p * m₁) ≠ 0 := mul_ne_zero h3 (mul_ne_zero h2 h1)
  obtain ⟨B, hB, hBe⟩ := affine_near dT (c := ‖m₃ * (deriv Υ p * m₁)‖ / 4) (by have := norm_pos_iff.2 m0; positivity)
  have aσ : rch K σ = rc p := by show IGBlueprint.cayley (K.run σ) = _; rw [hp]; rfl
  have hex : ∀ r > 0, ∃ z ∈ ball (rch K σ) r, 1 < ‖z‖ ∧ 1 < ‖T z‖ := fun r hr' => by
    rw [aσ]
    obtain ⟨_, _, dr⟩ := rc_deriv pn
    have cΥ : ContinuousAt Υ p := hC.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hpB)
    have ev : ∀ᶠ z in 𝓝 (p : ℂ), rc z ∈ ball (rc p) r ∧ z ∈ ball (x₀ : ℂ) δ ∧ -1 < z.im ∧ -1 < (Υ z).im := by
      have w1 : ∀ᶠ z in 𝓝 (p : ℂ), rc z ∈ ball (rc p) r := dr.hasDerivAt.continuousAt.eventually (ball_mem_nhds _ hr')
      have w2 : ∀ᶠ z in 𝓝 (p : ℂ), z ∈ ball (x₀ : ℂ) δ := isOpen_ball.mem_nhds hpB
      have w3 : ∀ᶠ z in 𝓝 (p : ℂ), -1 < z.im := (Complex.continuous_im.continuousAt).eventually (lt_mem_nhds (by simp))
      have w4 : ∀ᶠ z in 𝓝 (p : ℂ), -1 < (Υ z).im := (Complex.continuous_im.continuousAt.comp cΥ).eventually (lt_mem_nhds (by
        show -1 < (Υ p).im
        rw [hx]; simp))
      exact w1.and (w2.and (w3.and w4))
    obtain ⟨η, hη, hb'⟩ := Metric.eventually_nhds_iff.1 ev
    obtain ⟨e1, e2, e3, e4⟩ := hb' (y := (p : ℂ) - ((η / 2 : ℝ) : ℂ) * Complex.I) (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
    set z := (p : ℂ) - ((η / 2 : ℝ) : ℂ) * Complex.I with hz
    have zi : z.im < 0 := by rw [hz]; simp; linarith
    have wi := N79_1FedCon.low hC e2 zi
    exact ⟨rc z, e1, rc_out zi e3, by rw [Tz (ne_neg e3)]; exact rc_out (by simpa using wi) (by simpa using e4)⟩
  -- the common clock of the round paths
  set ψ : ℝ → ℝ := fun t => κ (φ t) with hψ
  have ψc : ContinuousOn ψ (Icc 0 1) := hκ.cont.comp φc φm
  have ψ0 : ψ 0 = 0 := by rw [hψ]; show κ (φ 0) = 0; rw [φ0, hκ.zero]
  have ψ1 : ψ 1 = 1 := by rw [hψ]; show κ (φ 1) = 1; rw [φ1, hκ.one]
  have ψm : MapsTo ψ (Icc 0 1) (Icc 0 1) := fun t ht => hκ.maps (φm ht)
  have ψi : ∀ t ∈ Icc (0:ℝ) 1, ψ t = ψ σ → t = σ := fun t ht e => φi t ht (hN (φm ht) (φm hσI) (tr_inj y (by
    rw [← κe _ (φm ht), ← κe _ (φm hσI)]; exact congrArg _ e)))
  have ψe : ∀ t ∈ Icc a b, rch M (ψ t) = T (rch K t) := fun t ht => by
    have ht' : t ∈ Icc u v := ⟨ha.1.le.trans ht.1, ht.2.trans hb.2.le⟩
    have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨hu.trans ht'.1, ht'.2.trans hv⟩
    obtain ⟨z, hz, zi, e⟩ := hr.1 t ht'
    show IGBlueprint.cayley (M.run (κ (φ t))) = T (IGBlueprint.cayley (K.run t))
    rw [κe _ (φm ht1), φe t ht, e]
    show rc (Υ z + y) = T (rc z)
    rw [Tz (ne_neg (by linarith))]
  -- the interval of the times near the contact
  have hnear : ∀ D ∈ 𝓝 (rc (p : ℂ)), ∃ s₀ s₁ : ℝ, σ ∈ Ioo s₀ s₁ ∧ s₁ ≤ 1 ∧ ∀ t ∈ Icc s₀ s₁, t ∈ Icc (0:ℝ) 1 → rch K t ∈ D ∧ rch M (ψ t) = T (rch K t) := fun D hD => by
    have h4 : ContinuousAt (rch K) σ := cK.cont.continuousAt (Icc_mem_nhds hσ01.1 hσ01.2)
    obtain ⟨η, hη, h5⟩ := Metric.eventually_nhds_iff.1 (h4.eventually (show ∀ᶠ w in 𝓝 (rch K σ), w ∈ D from aσ ▸ hD))
    refine ⟨max a (σ - η / 2), min b (σ + η / 2), ⟨max_lt ha.2 (by linarith), lt_min hb.1 (by linarith)⟩, (min_le_left _ _).trans (hb.2.le.trans hv), fun t ht _ => ⟨h5 ?_, ψe t
      ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩⟩⟩
    have h6 := (le_max_right _ _).trans ht.1
    have h7 := ht.2.trans (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have cT : ContinuousAt T (rc p) := dT.hasDerivAt.continuousAt
  by_contra hneg
  rcases lt_or_gt_of_ne p0 with h | h
  · have h' : 0 < x₁ + y := lt_of_le_of_ne (not_lt.1 fun h' => hneg (mul_pos_of_neg_of_neg h h')) q0.symm
    have hD : B ∩ {w | 0 < w.im ∧ (T w).im < 0} ∈ 𝓝 (rc (p : ℂ)) := inter_mem hB (((Complex.continuous_im.continuousAt).eventually (lt_mem_nhds (by
      rw [rc_im]; exact div_pos (by linarith) (by positivity)))).and ((Complex.continuous_im.continuousAt.comp cT).eventually (gt_mem_nhds (by
      show (T (rc p)).im < 0; rw [Tp, rc_im]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)))))
    obtain ⟨s₀, s₁, g1, g2, g3⟩ := hnear _ hD
    exact apart_up cK cN ψc ψ0 ψ1 ψm hσ01 g1 g2 (fun t ht e => ψi t ht e ▸ g1) m0 (aσ ▸ hD) (fun z hz => hz.2) (fun z hz ζ hζ => hBe z hz.1 ζ hζ.1) g3 hex
  · have h' : x₁ + y < 0 := lt_of_le_of_ne (not_lt.1 fun h' => hneg (mul_pos h h')) q0
    have hD : B ∩ {w | w.im < 0 ∧ 0 < (T w).im} ∈ 𝓝 (rc (p : ℂ)) := inter_mem hB (((Complex.continuous_im.continuousAt).eventually (gt_mem_nhds (by
      rw [rc_im]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)))).and ((Complex.continuous_im.continuousAt.comp cT).eventually (lt_mem_nhds (by
      show 0 < (T (rc p)).im; rw [Tp, rc_im]; exact div_pos (by linarith) (by positivity)))))
    obtain ⟨s₀, s₁, g1, g2, g3⟩ := hnear _ hD
    exact apart_low cK cN ψc ψ0 ψ1 ψm hσ01 g1 g2 (fun t ht e => ψi t ht e ▸ g1) m0 (aσ ▸ hD) (fun z hz => hz.2) (fun z hz ζ hζ => hBe z hz.1 ζ hζ.1) g3 hex

end IGBlueprint.Lib.N79_1FedPtr
