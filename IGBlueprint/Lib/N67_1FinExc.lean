import IGBlueprint.Lib.N67_1FinCrs

/-!
# Node 67.1: the coordinate change between two charts with exchanged targets

`exists_cross`: `fA`, `fB` are charts of slit domains with the tips `x` and `-1/x`; the slits agree under `ζ ↦ -1/ζ` in the disc of radius `ρ` around `y`.
Then on `zone fA y ρ` there is a coordinate change `P` with `fB ∘ P = -1/fA`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

/-- `P` is a coordinate change on `U` with `fB ∘ P = -1/fA`. -/
structure Cross (σ : Side) (fA fB : ℂ → ℂ) (U : Set ℂ) (P : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ P U
  inj : InjOn P U
  zero : P 0 = 0
  pos : 0 < deriv P 0
  symm : ∀ z ∈ U, P (conj z) = conj (P z)
  up : ∀ z ∈ U, z ∈ H → P z ∈ H
  im : ∀ z ∈ U, (P z).im = 0 → z.im = 0
  bar : ∀ z ∈ U, z ∈ Hbar → P z ∈ Hbar
  eq : ∀ z ∈ U, z ∈ Hbar → fA z ≠ 0 ∧ fB (P z) = -(fA z)⁻¹
  ray : ∀ w ∈ σ.ray, (w : ℂ) ∈ U → P w = ((P w).re : ℂ) ∧ (P w).re ∈ σ.ray

theorem np_conj (p : ℝ) (z : ℂ) : np p (conj z) = conj (np p z) := by unfold np; simp [map_div₀]

theorem np_fold {p : ℝ} (hp : p ≠ 0) (z : ℂ) : np p (fold z) = fold (np p z) := by
  rcases le_total 0 z.im with h | h
  · rw [fold_of h, fold_of (np_hbar hp h)]
  · have h1 : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    have h2 : 0 ≤ (np p (conj z)).im := np_hbar hp h1
    rw [np_conj, Complex.conj_im] at h2
    rw [fold_neg h, fold_neg (by linarith), np_conj]

variable {r r' x y ρ : ℝ} {σ : Side} {T T' : Set ℂ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ}

theorem exists_cross (tA : Tip r σ T x fA θA) (tB : Tip r' σ T' (-x⁻¹) fB θB) (hρ : 0 < ρ) (hy : ρ < |y|) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ ζ ∈ ball (y : ℂ) ρ, ζ ∈ T ↔ -ζ⁻¹ ∈ T') (hs : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (-v⁻¹ - r')) :
    ∃ P, Cross σ fA fB (zone fA y ρ) P := by
  -- the point at infinity of the common plane
  obtain ⟨δ, hδ₁, hδ₂⟩ := exists_between hy
  have hy0 : y ≠ 0 := fun h => by rw [h, abs_zero] at hy; linarith
  have hσ1 : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]
  have hδ0 : 0 < δ := hρ.trans hδ₁
  obtain ⟨q, hq⟩ : ∃ q, q = y + σ.sign * δ := ⟨_, rfl⟩
  have hqy : q - y = σ.sign * δ := by rw [hq]; ring
  have hD : ρ < |q - y| := by rw [hqy, abs_mul, hσ1, one_mul, abs_of_pos hδ0]; exact hδ₁
  have ball_real : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → |v - y| < ρ := fun v hv => by
    rwa [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hv
  have hahead : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (q - v) := fun v hv => by
    have h1 := abs_lt.1 (ball_real v hv)
    rw [hq]
    cases σ <;> simp only [Side.sign] <;> linarith [h1.1, h1.2]
  have hyy : 0 < y * y := mul_self_pos.2 hy0
  have same : ∀ v : ℝ, |v - y| < |y| → 0 < y * v := fun v hv => by
    have h1 : -(|y| * |v - y|) ≤ y * (v - y) := by rw [← abs_mul]; exact neg_abs_le _
    have h2 : |y| * |v - y| < |y| * |y| := mul_lt_mul_of_pos_left hv (abs_pos.2 hy0)
    rw [abs_mul_abs_self] at h2
    nlinarith
  have hyq : 0 < y * q := same q (by rw [hqy, abs_mul, hσ1, one_mul, abs_of_pos hδ0]; exact hδ₂)
  have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hyq; exact lt_irrefl _ hyq
  have hv0 : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < v * q := fun v hv => by
    have h1 := same v ((ball_real v hv).trans hy)
    have h2 : 0 < y * v * (y * q) := mul_pos h1 hyq
    have h3 : y * v * (y * q) = y * y * (v * q) := by ring
    rw [h3] at h2; exact (mul_pos_iff_of_pos_left hyy).1 h2
  have hahead' : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (-q⁻¹ - -v⁻¹) := fun v hv => by
    have h1 := hv0 v hv
    have h2 : v ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl _ h1
    have h3 : σ.sign * (-q⁻¹ - -v⁻¹) = σ.sign * (q - v) / (v * q) := by field_simp; ring
    rw [h3]; exact div_pos (hahead v hv) h1
  obtain ⟨pA, hpA, hfA, -, -, hpA0⟩ := Tip.exists_pre tA (hahead x hx)
  obtain ⟨pB, hpB, hfB, -, -, hpB0⟩ := Tip.exists_pre tB (hahead' x hx)
  have hd1 : (0 : ℝ) < 1 := one_pos
  have hd2 : 0 < (q⁻¹) ^ 2 := by positivity
  have uA := Tip.mob tA (c := 0) (d := 1) (hahead x hx) hpA hfA hd1 (newSet_closed tA.closed) (newSet_iff hd1.ne')
  have uB := Tip.mob tB (c := q⁻¹) (d := (q⁻¹) ^ 2) (hahead' x hx) hpB hfB hd2 (newSet_closed tB.closed) (newSet_iff hd2.ne')
  set gA := mf 0 1 q pA fA with hgA
  set gB := mf q⁻¹ ((q⁻¹) ^ 2) (-q⁻¹) pB fB with hgB
  -- the relation of the two planes
  have hjj : ∀ ζ : ℂ, ζ ≠ 0 → ζ ≠ q → jp q⁻¹ ((q⁻¹) ^ 2) (-q⁻¹) (-ζ⁻¹) = jp 0 1 q ζ := fun ζ h1 h2 => by
    have h3 := sub_ne_zero.2 h2
    have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0
    have h4 : -ζ⁻¹ - ((-q⁻¹ : ℝ) : ℂ) = (ζ - q) / (q * ζ) := by push_cast; field_simp; ring
    unfold jp
    rw [h4]; push_cast; field_simp; ring
  have hjr : ∀ v : ℝ, v ≠ 0 → v ≠ q → q⁻¹ - (q⁻¹) ^ 2 / (-v⁻¹ - -q⁻¹) = 0 - 1 / (v - q) := fun v h1 h2 => by
    have h3 := hjj v (Complex.ofReal_ne_zero.2 h1) (fun h => h2 (Complex.ofReal_injective h))
    have h4 : (-(v : ℂ)⁻¹) = ((-v⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h4, jp_real, jp_real] at h3
    exact Complex.ofReal_injective h3
  have hball0 : (0 : ℂ) ∉ ball (y : ℂ) ρ := fun h => by
    rw [mem_ball, Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h; linarith
  have hballq : ((q : ℝ) : ℂ) ∉ ball (y : ℂ) ρ := fun h => by have := ball_real q h; linarith
  have hneq : ∀ ζ ∈ ball (y : ℂ) ρ, ζ ≠ 0 ∧ ζ ≠ q := fun ζ hζ => ⟨fun h => hball0 (h ▸ hζ), fun h => hballq (h ▸ hζ)⟩
  have hxr : x ≠ 0 ∧ x ≠ q := ⟨fun h => (hneq _ hx).1 (by rw [h]; simp), fun h => (hneq _ hx).2 (by rw [h])⟩
  rw [hjr x hxr.1 hxr.2] at uB
  set Y : ℝ := (q - y) / ((q - y) ^ 2 - ρ ^ 2) with hY
  set R : ℝ := ρ / ((q - y) ^ 2 - ρ ^ 2) with hR
  have hE : 0 < (q - y) ^ 2 - ρ ^ 2 := by
    have := sq_lt_sq.2 (show |ρ| < |q - y| by rwa [abs_of_pos hρ]); linarith
  have hjb : ∀ {ζ : ℂ}, ζ ≠ q → (jp 0 1 q ζ ∈ ball (Y : ℂ) R ↔ ζ ∈ ball (y : ℂ) ρ) := fun h => jp_ball hρ hD h
  have hx' : ((0 - 1 / (x - q) : ℝ) : ℂ) ∈ ball (Y : ℂ) R := by rw [← jp_real]; exact (hjb (hneq _ hx).2).2 hx
  have hnY : ((0 : ℝ) : ℂ) ∉ ball (Y : ℂ) R := fun h => by
    rw [mem_ball, Complex.dist_eq, Complex.ofReal_zero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, hY, hR, abs_div, abs_of_pos hE,
      div_lt_div_iff_of_pos_right hE] at h
    linarith
  -- a point of the disc comes from the disc
  have hsurj : ∀ z ∈ ball (Y : ℂ) R, ∃ ζ ∈ ball (y : ℂ) ρ, jp 0 1 q ζ = z := by
    intro z hz
    have h1 : z ≠ 0 := fun h => hnY (by rw [Complex.ofReal_zero]; exact h ▸ hz)
    have h2 : (q : ℂ) - z⁻¹ ≠ q := fun h => inv_ne_zero h1 (by linear_combination -h)
    have h3 : jp 0 1 q (q - z⁻¹) = z := by unfold jp; push_cast; field_simp; ring
    exact ⟨_, (hjb h2).1 (by rw [h3]; exact hz), h3⟩
  have hTT : ∀ z ∈ ball (Y : ℂ) R, z ∈ newSet 0 1 q T ↔ z ∈ newSet q⁻¹ ((q⁻¹) ^ 2) (-q⁻¹) T' := by
    intro z hz
    obtain ⟨ζ, hζ, rfl⟩ := hsurj z hz
    obtain ⟨h1, h2⟩ := hneq ζ hζ
    have h3 : -ζ⁻¹ ≠ ((-q⁻¹ : ℝ) : ℂ) := fun h => h2 (by
      push_cast at h; have h4 := neg_injective h; exact inv_injective h4)
    rw [newSet_iff hd1.ne' ζ h2, ← hjj ζ h1 h2, newSet_iff hd2.ne' _ h3]
    exact hT ζ hζ
  have hrr : ∀ v : ℝ, (v : ℂ) ∈ ball (Y : ℂ) R → 0 < σ.sign * (v - (q⁻¹ - (q⁻¹) ^ 2 / (r' - -q⁻¹))) := by
    intro v hv
    obtain ⟨ζ, hζ, h1⟩ := hsurj v hv
    have h2 : ζ.im = 0 := by
      have h3 := jp_im (c := 0) (d := 1) (q := q) ζ
      rw [h1, Complex.ofReal_im, one_mul] at h3
      have h4 : Complex.normSq (ζ - q) ≠ 0 := (Complex.normSq_pos.2 (sub_ne_zero.2 (hneq ζ hζ).2)).ne'
      exact (div_eq_zero_iff.1 h3.symm).resolve_right h4
    rw [real_of h2] at h1 hζ
    set v₀ := ζ.re
    obtain ⟨h3, h4⟩ := hneq _ hζ
    have h5 : v₀ ≠ 0 := fun h => h3 (by rw [h]; simp)
    have h6 : v₀ ≠ q := fun h => h4 (by rw [h])
    have h7 : v = 0 - 1 / (v₀ - q) := by rw [jp_real] at h1; exact (Complex.ofReal_injective h1).symm
    rw [h7, ← hjr v₀ h5 h6]
    exact jp_side hd2 (hahead' v₀ hζ) (hs v₀ hζ)
  have hO := over_zone uA uB hx' hTT
  set V := zone gA Y R with hV
  set U := zone fA y ρ with hU
  set tr := trans gA gB with htr
  -- the points of `U`
  have hpA' : pA = -(-pA) := (neg_neg pA).symm
  have hUA : ∀ z ∈ U, z ≠ (pA : ℂ) := fun z hz h => hballq (by have h1 := zone_sub hz; rwa [h, fold_real, hfA] at h1)
  have hUA' : ∀ z ∈ U, z ≠ ((-(-pA) : ℝ) : ℂ) := fun z hz => by rw [neg_neg]; exact hUA z hz
  have hback : ∀ z ∈ U, np (-pA) z ≠ ((-pA : ℝ) : ℂ) ∧ np pA (np (-pA) z) = z := fun z hz =>
    ⟨np_ne (neg_ne_zero.2 hpA0) (hUA' z hz), by have := np_np (neg_ne_zero.2 hpA0) (hUA' z hz); rwa [neg_neg] at this⟩
  have hgAe : ∀ z ∈ U, gA (np (-pA) z) = jp 0 1 q (fA z) := fun z hz => by
    obtain ⟨h1, h2⟩ := hback z hz
    rw [hgA, mf_of h1, h2]
  have hUo : IsOpen U := zone_open tA.plate
  have h0U : (0 : ℂ) ∈ U := zone_zero (by rw [tA.tip]; exact hx)
  have hUV : ∀ z ∈ U, np (-pA) z ∈ V := by
    have h1 : IsPreconnected (np (-pA) '' U) := isPreconnected_connectedComponentIn.image _ fun z hz => (np_cont (hUA' z hz)).continuousWithinAt
    have h2 := sub_zone (fA := gA) (y := Y) (ρ := R) h1 ⟨0, h0U, np_zero _⟩ (by
      rintro _ ⟨z, hz, rfl⟩
      have h3 : fold z ∈ U := by
        rcases le_total 0 z.im with h | h
        · rwa [fold_of h]
        · rw [fold_neg h]; exact zone_symm hz
      rw [← np_fold (neg_ne_zero.2 hpA0), hgAe _ h3]
      have h4 := zone_sub hz
      exact (hjb (hneq _ h4).2).2 h4)
    exact fun z hz => h2 (mem_image_of_mem _ hz)
  -- the values of the middle map
  have hbar : ∀ n ∈ V, n ∈ Hbar → tr n ∈ Hbar := fun n hn h => by
    by_contra h1
    have h2 := (im_sign uA.plate uB.plate hO hn).2.2 (not_le.1 h1)
    exact absurd h (not_le.2 h2)
  have htB : ∀ n ∈ V, tr n ≠ ((-pB : ℝ) : ℂ) := by
    intro n hn h
    have h1 : n.im = 0 := by
      obtain ⟨i1, i2⟩ := im_sign uA.plate uB.plate hO hn
      have h2 : (trans gA gB n).im = 0 := by rw [show trans gA gB n = _ from h, Complex.ofReal_im]
      rcases lt_trichotomy n.im 0 with h3 | h3 | h3
      · have := i2.1 h3; linarith
      · exact h3
      · have := i1.1 h3; linarith
    have h2 := trans_eq uA.plate uB.plate hO hn (show (0 : ℝ) ≤ n.im from h1.ge)
    have h3 : gB ((-pB : ℝ) : ℂ) = ((q⁻¹ : ℝ) : ℂ) := mf_pole
    rw [show trans gA gB n = _ from h, h3] at h2
    have h4 := zone_up hn (show (0 : ℝ) ≤ n.im from h1.ge)
    rw [← h2] at h4
    obtain ⟨ζ, hζ, h5⟩ := hsurj _ h4
    have h6 : jp 0 1 q ((0 : ℝ) : ℂ) = ((q⁻¹ : ℝ) : ℂ) := by rw [jp_real]; congr 1; field_simp; ring
    have h7 := jp_inj (c := 0) (d := 1) (q := q) one_ne_zero (hneq ζ hζ).2 (fun h => hq0 (Complex.ofReal_injective h).symm) (h5.trans h6.symm)
    exact (hneq ζ hζ).1 (by rw [h7, Complex.ofReal_zero])
  have hdiff := trans_diff uA.plate uB.plate hO
  have hdA : ∀ z ∈ U, HasDerivAt (np (-pA)) ((((-pA) ^ 2 : ℝ) : ℂ) / (z + ((-pA : ℝ) : ℂ)) ^ 2) z := fun z hz => np_deriv (hUA' z hz)
  have h00 : np (-pA) 0 = 0 := np_zero _
  have htz : tr 0 = 0 := trans_zero uA uB hx' hTT hrr
  have h0V : (0 : ℂ) ∈ V := h00 ▸ hUV 0 h0U
  refine ⟨fun z => np pB (tr (np (-pA) z)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 := (hdiff.differentiableAt (hO.isOpen.mem_nhds (hUV z hz))).hasDerivAt
    exact ((np_deriv (htB _ (hUV z hz))).comp z (h1.comp z (hdA z hz))).differentiableAt.differentiableWithinAt
  · intro z hz w hw h
    have h1 := np_inj hpB0 (htB _ (hUV z hz)) (htB _ (hUV w hw)) h
    have h2 := trans_inj uA.plate uB.plate hO (hUV z hz) (hUV w hw) h1
    exact np_inj (neg_ne_zero.2 hpA0) (hUA' z hz) (hUA' w hw) h2
  · show np pB (tr (np (-pA) 0)) = 0
    rw [h00, htz, np_zero]
  · have h1 := (hdiff.differentiableAt (hO.isOpen.mem_nhds (hUV 0 h0U))).hasDerivAt
    have h3 := (np_deriv (htB _ (hUV 0 h0U))).comp 0 (h1.comp 0 (hdA 0 h0U))
    have h4 : deriv (fun z => np pB (tr (np (-pA) z))) 0 = deriv tr 0 := by
      refine (h3.congr_deriv ?_).deriv
      have hB : (pB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpB0
      have hA : (pA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpA0
      show ((pB ^ 2 : ℝ) : ℂ) / (tr (np (-pA) 0) + pB) ^ 2 * (deriv tr (np (-pA) 0) * (((-pA) ^ 2 : ℝ) / (0 + ((-pA : ℝ) : ℂ)) ^ 2)) = _
      rw [h00, htz, zero_add, zero_add]; push_cast; field_simp
    rw [h4]
    have h5 := trans_deriv uA.plate uB.plate hO (x := 0) (by rwa [Complex.ofReal_zero])
    rwa [Complex.ofReal_zero] at h5
  · intro z hz
    show np pB (tr (np (-pA) (conj z))) = conj (np pB (tr (np (-pA) z)))
    rw [np_conj, htr, trans_conj uA.plate uB.plate hO (hUV z hz), np_conj]
  · exact fun z hz h => np_up hpB0 (trans_mem hO (hUV z hz) (np_up (neg_ne_zero.2 hpA0) h))
  · intro z hz h
    have h1 : (tr (np (-pA) z)).im = 0 := by
      have h2 : (np pB (tr (np (-pA) z))).im = 0 := h
      rw [np_im] at h2
      have h3 : Complex.normSq (tr (np (-pA) z) + pB) ≠ 0 := (Complex.normSq_pos.2 (add_ne (htB _ (hUV z hz)))).ne'
      have h4 : pB ^ 2 ≠ 0 := pow_ne_zero 2 hpB0
      exact (mul_eq_zero.1 ((div_eq_zero_iff.1 h2).resolve_right h3)).resolve_left h4
    have h5 : (np (-pA) z).im = 0 := by
      obtain ⟨i1, i2⟩ := im_sign uA.plate uB.plate hO (hUV z hz)
      rcases lt_trichotomy (np (-pA) z).im 0 with h3 | h3 | h3
      · have h6 : (tr (np (-pA) z)).im < 0 := i2.1 h3; linarith
      · exact h3
      · have h6 : 0 < (tr (np (-pA) z)).im := i1.1 h3; linarith
    rw [np_im] at h5
    have h3 : Complex.normSq (z + ((-pA : ℝ) : ℂ)) ≠ 0 := (Complex.normSq_pos.2 (add_ne (hUA' z hz))).ne'
    exact (mul_eq_zero.1 ((div_eq_zero_iff.1 h5).resolve_right h3)).resolve_left (pow_ne_zero 2 (neg_ne_zero.2 hpA0))
  · exact fun z hz h => np_hbar hpB0 (hbar _ (hUV z hz) (np_hbar (neg_ne_zero.2 hpA0) h))
  · intro z hz h
    have hn := np_hbar (neg_ne_zero.2 hpA0) h
    have h1 := zone_up hz h
    obtain ⟨h2, h3⟩ := hneq _ h1
    refine ⟨h2, ?_⟩
    have h4 : gB (tr (np (-pA) z)) = gA (np (-pA) z) := trans_eq uA.plate uB.plate hO (hUV z hz) hn
    have h5 := htB _ (hUV z hz)
    have h6 := out_ne tB.toSlit hfB (hfB ▸ tB.free pB hpB) hpB0 (hbar _ (hUV z hz) hn) h5
    rw [hgAe z hz, hgB, mf_of h5, ← hjj _ h2 h3] at h4
    exact jp_inj hd2.ne' h6 (fun h => h3 (by push_cast at h; exact inv_injective (neg_injective h))) h4
  · intro w hw hwU
    have hw' : 0 < σ.sign * w := hw
    have hpA'' : 0 < σ.sign * pA := hpA
    have hpB'' : 0 < σ.sign * pB := hpB
    -- `w` is before `pA`
    have h1 : 0 < σ.sign * (pA - w) := by
      have h2 := hahead _ (show (((fA w).re : ℝ) : ℂ) ∈ ball (y : ℂ) ρ by rw [← real_of (tA.im_ray hw)]; exact zone_up hwU (real_mem w))
      by_contra h3
      have h4 : w ≠ pA := fun h => hUA w hwU (by rw [h])
      have h5 : 0 < σ.sign * (w - pA) := lt_of_le_of_ne (by linarith) fun h => h4 (by
        rcases mul_eq_zero.1 h.symm with h | h
        · cases σ <;> simp [Side.sign] at h
        · linarith)
      cases σ <;> simp only [Side.sign, neg_one_mul, one_mul] at h2 h5
      · have h6 := free_mono tA.toSlit (show w < pA by linarith) (tA.free w hw) (tA.free pA hpA)
        rw [hfA, Complex.ofReal_re] at h6; linarith
      · have h6 := free_mono tA.toSlit (show pA < w by linarith) (tA.free pA hpA) (tA.free w hw)
        rw [hfA, Complex.ofReal_re] at h6; linarith
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = -pA * w / (w + -pA) := ⟨_, rfl⟩
    have h2 : np (-pA) w = (n : ℂ) := by rw [np_real, hn]
    have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
    have h3 : n ∈ σ.ray := by
      show 0 < σ.sign * n
      have h4 : σ.sign * n = σ.sign * pA * (σ.sign * w) / (σ.sign * (pA - w)) := by
        have h5 : w + -pA ≠ 0 := fun h => by rw [show pA - w = 0 by linarith, mul_zero] at h1; exact lt_irrefl _ h1
        have h6 : pA - w ≠ 0 := fun h => h5 (by linarith)
        rw [hn]
        have h7 : w + -pA = -(pA - w) := by ring
        rw [h7]; field_simp
      rw [h4]; positivity
    have h4 := trans_ray uA uB hx' hTT hrr h3 (h2 ▸ hUV _ hwU)
    set m : ℝ := (trans gA gB n).re with hm
    have h5 : 0 < σ.sign * m := h4.2
    have h6 : np pB (tr (np (-pA) w)) = ((pB * m / (m + pB) : ℝ) : ℂ) := by rw [h2, show tr n = (m : ℂ) from h4.1, np_real]
    refine ⟨by rw [h6, Complex.ofReal_re], ?_⟩
    rw [h6, Complex.ofReal_re]
    show 0 < σ.sign * (pB * m / (m + pB))
    have h7 : 0 < σ.sign * (m + pB) := by linarith
    have h8 : m + pB ≠ 0 := fun h => by rw [h, mul_zero] at h7; exact lt_irrefl _ h7
    have h9 : σ.sign * (pB * m / (m + pB)) = (σ.sign * pB) * (σ.sign * m) / (σ.sign * (m + pB)) := by field_simp
    rw [h9]; positivity

end IGBlueprint.Lib.N67_1Fin
