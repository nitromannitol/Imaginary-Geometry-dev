import IGBlueprint.Lib.N34_4AtlasDefs

/-! Node 34.4, what the fixed disk readers compute. For a code `c` and a compact obstacle whose
clipped image in the half-plane is connected to the lower half-plane, `map44` is the mapping-out
function on the complement, `inv44` is its inverse, `policy44` is conformal, and `tip44` is the
boundary value of the mapping-out function at the tip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-- The tip point, sent to the half-plane of the code. -/
def tipH44 (c : Code44) (z : ℂ) : ℂ :=
  rotMobiusDiskToH c.D.1 (pythUnit c.u) (z + (c.n : ℂ) * Complex.I)

/-- The complement in the half-plane of the filled clipped obstacle. -/
def dom44 (c : Code44) (K : Set ℂ) : Set ℂ := H \ InteractingSLE.fillH (pre44 c K)

variable {c : Code44} {K : Set ℂ}

theorem hull44 (hb : Bornology.IsBounded (pre44 c K))
    (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) :
    IsHPHull (InteractingSLE.fillH (pre44 c K)) :=
  isHPHull_fillH_of_isPreconnected hb hc

theorem isOpen_dom44 (hb : Bornology.IsBounded (pre44 c K))
    (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) : IsOpen (dom44 c K) :=
  (hull44 hb hc).2.2.1

theorem mapOut_bij44 (hb : Bornology.IsBounded (pre44 c K))
    (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) :
    SupercriticalConformalCovariance.IsConformalBijection
      (ConformalImage.mapOut (InteractingSLE.fillH (pre44 c K))) (dom44 c K) H :=
  (ConformalImage.isMapOut_mapOut (hull44 hb hc)).1

theorem map44_eq (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) {ζ : ℂ}
    (hζ : ζ ∈ dom44 c K) :
    map44 c K ζ = ConformalImage.mapOut (InteractingSLE.fillH (pre44 c K)) ζ := by
  have hs : safe44 c K = pre44 c K := if_pos hc
  have hζ' : ζ ∈ H \ InteractingSLE.fillH (pre44 c K) := hζ
  unfold map44
  rw [hs, if_pos hζ']

theorem map44_ne_zero (hb : Bornology.IsBounded (pre44 c K))
    (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) (ζ : ℂ) :
    map44 c K ζ ≠ 0 ↔ ζ ∈ dom44 c K := by
  constructor
  · intro h
    by_contra hζ
    refine h ?_
    have hs : safe44 c K = pre44 c K := if_pos hc
    have hζ' : ζ ∉ H \ InteractingSLE.fillH (pre44 c K) := hζ
    unfold map44
    rw [hs, if_neg hζ']
  · intro hζ h0
    rw [map44_eq hc hζ] at h0
    have h := (mapOut_bij44 hb hc).2.mapsTo hζ
    rw [h0] at h
    have h' : (0 : ℝ) < (0 : ℂ).im := h
    simp at h'

/-- `tip44` is the boundary value of the mapping-out function at the tip. -/
theorem tip44_eq (hb : Bornology.IsBounded (pre44 c K))
    (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) {z : ℂ} {x : ℝ}
    (hH : tipH44 c z ∈ H) (hcl : tipH44 c z ∈ closure (dom44 c K))
    (hlim : Tendsto (ConformalImage.mapOut (InteractingSLE.fillH (pre44 c K)))
      (𝓝[dom44 c K] tipH44 c z) (𝓝 (x : ℂ))) :
    tip44 c K z = x := by
  have hex : ∀ m : ℕ, ∃ idx : ℕ, ‖denseHPt idx - tipH44 c z‖ < 1 / ((m : ℝ) + 1) ∧
      map44 c K (denseHPt idx) ≠ 0 := by
    intro m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.1 hcl _ hm
    have hU : IsOpen (dom44 c K ∩ Metric.ball (tipH44 c z) (1 / ((m : ℝ) + 1))) :=
      (isOpen_dom44 hb hc).inter Metric.isOpen_ball
    have hyU : y ∈ dom44 c K ∩ Metric.ball (tipH44 c z) (1 / ((m : ℝ) + 1)) :=
      ⟨hy, Metric.mem_ball'.2 hyd⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU y hyU
    obtain ⟨idx, hidx⟩ := dense_range_denseHPt y hy.1 δ hδ
    have h := hsub (show denseHPt idx ∈ Metric.ball y δ by rwa [Metric.mem_ball, dist_eq_norm])
    exact ⟨idx, by simpa [Metric.mem_ball, dist_eq_norm] using h.2,
      (map44_ne_zero hb hc _).2 h.1⟩
  set ζ : ℕ → ℂ := fun m => denseHPt (Nat.find (hex m)) with hζ
  have hmem : ∀ m, ζ m ∈ dom44 c K := fun m =>
    (map44_ne_zero hb hc _).1 (Nat.find_spec (hex m)).2
  have htend : Tendsto ζ atTop (𝓝 (tipH44 c z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => (Nat.find_spec (hex m)).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun m => (map44 c K (ζ m)).re) atTop (𝓝 x) := by
    have h := hlim.comp (tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hmem⟩)
    have h' := (Complex.continuous_re.tendsto _).comp h
    rw [Complex.ofReal_re] at h'
    refine h'.congr fun m => ?_
    simp only [Function.comp_apply, map44_eq hc (hmem m)]
  have he : (fun m : ℕ =>
      if hx : ∃ idx : ℕ, ‖denseHPt idx - tipH44 c z‖ < 1 / ((m : ℝ) + 1) ∧
          map44 c K (denseHPt idx) ≠ 0
      then (map44 c K (denseHPt (Nat.find hx))).re else 0)
      = fun m => (map44 c K (ζ m)).re := by
    funext m
    rw [dif_pos (hex m)]
  refine Tendsto.limUnder_eq ?_
  change Tendsto (fun m : ℕ =>
      if hx : ∃ idx : ℕ, ‖denseHPt idx - tipH44 c z‖ < 1 / ((m : ℝ) + 1) ∧
          map44 c K (denseHPt idx) ≠ 0
      then (map44 c K (denseHPt (Nat.find hx))).re else 0) atTop (𝓝 x)
  rw [he]
  exact h1

theorem target44 {w : ℂ} (hw : w ∈ H) (c : Code44) (x : ℝ) :
    (((c.q.1 : ℚ) : ℂ) * w + (x : ℂ)) ∈ H := by
  have hq : (0 : ℝ) < ((c.q.1 : ℚ) : ℝ) := by exact_mod_cast c.q.2
  have hw' : 0 < w.im := hw
  change 0 < (((c.q.1 : ℚ) : ℂ) * w + (x : ℂ)).im
  rw [← Complex.ofReal_ratCast, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im,
    add_zero]
  exact mul_pos hq hw'

/-- `inv44` is the inverse of the mapping-out function. -/
theorem inv44_eq (hb : Bornology.IsBounded (pre44 c K))
    (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) (tip : ℂ) {w : ℂ} (hw : w ∈ H) :
    inv44 c K tip w =
      Function.invFunOn (ConformalImage.mapOut (InteractingSLE.fillH (pre44 c K))) (dom44 c K)
        (((c.q.1 : ℚ) : ℂ) * w + (tip44 c K tip : ℂ)) := by
  set g := ConformalImage.mapOut (InteractingSLE.fillH (pre44 c K)) with hg
  set τ : ℂ := ((c.q.1 : ℚ) : ℂ) * w + (tip44 c K tip : ℂ) with hτ
  have hτH : τ ∈ H := target44 hw c _
  have hbij : SupercriticalConformalCovariance.IsConformalBijection g (dom44 c K) H :=
    mapOut_bij44 hb hc
  have hD : IsOpen (dom44 c K) := isOpen_dom44 hb hc
  have hinv := InteractingSLE.isConformalBijection_invFunOn hD hbij
  have hex0 : ∃ y ∈ dom44 c K, g y = τ := hbij.2.surjOn hτH
  set y := Function.invFunOn g (dom44 c K) τ with hy
  have hyD : y ∈ dom44 c K := Function.invFunOn_mem hex0
  have hgy : g y = τ := Function.invFunOn_eq hex0
  have hex : ∀ m : ℕ, ∃ idx : ℕ, map44 c K (denseHPt idx) ≠ 0 ∧
      ‖map44 c K (denseHPt idx) - τ‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hgc : ContinuousAt g y :=
      (hbij.1.differentiableAt (hD.mem_nhds hyD)).continuousAt
    have hU : dom44 c K ∩ g ⁻¹' Metric.ball τ (1 / ((m : ℝ) + 1)) ∈ 𝓝 y :=
      inter_mem (hD.mem_nhds hyD)
        (hgc.preimage_mem_nhds (by rw [hgy]; exact Metric.ball_mem_nhds _ hm))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨idx, hidx⟩ := dense_range_denseHPt y hyD.1 δ hδ
    have h := hsub (show denseHPt idx ∈ Metric.ball y δ by rwa [Metric.mem_ball, dist_eq_norm])
    refine ⟨idx, (map44_ne_zero hb hc _).2 h.1, ?_⟩
    rw [map44_eq hc h.1, ← hg]
    simpa [Metric.mem_ball, dist_eq_norm] using h.2
  set ζ : ℕ → ℂ := fun m => denseHPt (Nat.find (hex m)) with hζ
  have hmem : ∀ m, ζ m ∈ dom44 c K := fun m =>
    (map44_ne_zero hb hc _).1 (Nat.find_spec (hex m)).1
  have hgζ : Tendsto (fun m => g (ζ m)) atTop (𝓝 τ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := (Nat.find_spec (hex m)).2
    rw [map44_eq hc (hmem m), ← hg] at h
    exact h.le
  have htend : Tendsto ζ atTop (𝓝 y) := by
    have hcont : ContinuousAt (Function.invFunOn g (dom44 c K)) τ :=
      (hinv.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hτH)).continuousAt
    refine (hcont.tendsto.comp hgζ).congr fun m => ?_
    exact hbij.2.injOn.leftInvOn_invFunOn (hmem m)
  have he : (fun m : ℕ =>
      if hx : ∃ idx : ℕ, map44 c K (denseHPt idx) ≠ 0 ∧
          ‖map44 c K (denseHPt idx) - τ‖ < 1 / ((m : ℝ) + 1)
      then denseHPt (Nat.find hx) else Complex.I) = ζ := by
    funext m
    rw [dif_pos (hex m)]
  refine Tendsto.limUnder_eq ?_
  change Tendsto (fun m : ℕ =>
      if hx : ∃ idx : ℕ, map44 c K (denseHPt idx) ≠ 0 ∧
          ‖map44 c K (denseHPt idx) - τ‖ < 1 / ((m : ℝ) + 1)
      then denseHPt (Nat.find hx) else Complex.I) atTop (𝓝 y)
  rw [he]
  exact htend

/-- A point of the complement which the mapping-out function sends to the target is the value of
`inv44`. -/
theorem inv44_unique (hb : Bornology.IsBounded (pre44 c K))
    (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) (tip : ℂ) {w ζ : ℂ} (hw : w ∈ H)
    (hζ : ζ ∈ dom44 c K)
    (h : ConformalImage.mapOut (InteractingSLE.fillH (pre44 c K)) ζ
      = ((c.q.1 : ℚ) : ℂ) * w + (tip44 c K tip : ℂ)) :
    inv44 c K tip w = ζ := by
  rw [inv44_eq hb hc tip hw, ← h]
  exact (mapOut_bij44 hb hc).2.injOn.leftInvOn_invFunOn hζ

theorem inv44_conformal (hb : Bornology.IsBounded (pre44 c K))
    (hc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf)) (tip : ℂ) :
    DifferentiableOn ℂ (inv44 c K tip) H ∧ InjOn (inv44 c K tip) H ∧
      MapsTo (inv44 c K tip) H (dom44 c K) := by
  set g := ConformalImage.mapOut (InteractingSLE.fillH (pre44 c K)) with hg
  have hinv := InteractingSLE.isConformalBijection_invFunOn (isOpen_dom44 hb hc)
    (mapOut_bij44 hb hc)
  set A : ℂ → ℂ := fun w => ((c.q.1 : ℚ) : ℂ) * w + (tip44 c K tip : ℂ) with hA
  have hAm : MapsTo A H H := fun w hw => target44 hw c _
  have hAd : DifferentiableOn ℂ A H :=
    ((differentiable_id.const_mul _).add_const _).differentiableOn
  have hq : (((c.q.1 : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast c.q.2.ne'
  have hAi : InjOn A H := fun a _ b _ hab => mul_left_cancel₀ hq (add_right_cancel hab)
  have he : EqOn (inv44 c K tip) (Function.invFunOn g (dom44 c K) ∘ A) H :=
    fun w hw => inv44_eq hb hc tip hw
  exact ⟨(hinv.1.comp hAd hAm).congr he, ((hinv.2.injOn.comp hAi hAm)).congr he.symm,
    (hinv.2.mapsTo.comp hAm).congr he.symm⟩

private theorem moebius_conformal44 {q r u : ℂ} (hr : r ≠ 0) (hu : u ≠ 0) (f : ℂ → ℂ)
    (hf : ∀ ζ, f ζ = q + u * (q + r * ((ζ - Complex.I) / (ζ + Complex.I)) - q)) :
    DifferentiableOn ℂ f H ∧ InjOn f H := by
  have hden : ∀ ζ ∈ (H : Set ℂ), ζ + Complex.I ≠ 0 := by
    intro ζ hζ h0
    have h1 : 0 < ζ.im := hζ
    have h2 := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h2
    linarith
  rw [show f = _ from funext hf]
  constructor
  · intro ζ hζ
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ => (ζ - Complex.I) / (ζ + Complex.I)) ζ :=
      (differentiableAt_id.sub_const _).div (differentiableAt_id.add_const _) (hden ζ hζ)
    exact ((((h1.const_mul r).const_add q).sub_const q |>.const_mul u).const_add q
      ).differentiableWithinAt
  · intro a ha b hb h
    have h1 := mul_left_cancel₀ hu (add_left_cancel h)
    have h2 := mul_left_cancel₀ hr (add_left_cancel (sub_left_inj.1 h1))
    rw [div_eq_div_iff (hden a ha) (hden b hb)] at h2
    have h3 : (2 * Complex.I) * (a - b) = 0 := by linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero))

theorem rotMobiusHToDisk_conformal (c : Code44) :
    DifferentiableOn ℂ (rotMobiusHToDisk c.D.1 (pythUnit c.u)) H ∧
      InjOn (rotMobiusHToDisk c.D.1 (pythUnit c.u)) H := by
  have hr : ((c.D.1.rad : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast c.D.2.1.ne') Complex.I_ne_zero
  have hu : -Complex.I * pythUnit c.u ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (norm_pos_iff.1 ?_)
    rw [norm_pythUnit]
    exact one_pos
  exact moebius_conformal44 (q := c.D.1.center) hr hu _ fun ζ => by
    simp only [rotMobiusHToDisk, rotFromNorth, mobiusHToDisk]

theorem policy44_of {i : ℕ} (hi : code44 i = c) (tip w : ℂ) :
    policy44 i K tip w
      = rotMobiusHToDisk c.D.1 (pythUnit c.u) (inv44 c K tip w) - (c.n : ℂ) * Complex.I := by
  subst hi
  rfl

/-- The reader is conformal on the half-plane. -/
theorem policy44_conformal (i : ℕ) (hb : Bornology.IsBounded (pre44 (code44 i) K))
    (hc : IsPreconnected (pre44 (code44 i) K ∪ Restart.lowerHalf)) (tip : ℂ) :
    DifferentiableOn ℂ (policy44 i K tip) H ∧ InjOn (policy44 i K tip) H := by
  have hinv := inv44_conformal hb hc tip
  have hrot := rotMobiusHToDisk_conformal (code44 i)
  have hm : MapsTo (inv44 (code44 i) K tip) H H := fun w hw => (hinv.2.2 hw).1
  have he : policy44 i K tip = fun w =>
      rotMobiusHToDisk (code44 i).D.1 (pythUnit (code44 i).u) (inv44 (code44 i) K tip w)
        - ((code44 i).n : ℂ) * Complex.I := funext fun w => policy44_of rfl tip w
  rw [he]
  refine ⟨(hrot.1.comp hinv.1 hm).sub_const _, fun a ha b hb' h => ?_⟩
  exact hinv.2.1 ha hb' (hrot.2 (hm ha) (hm hb') (sub_left_inj.1 h))

/-- The clipped obstacle of every set is bounded. -/
theorem bounded_pre44 (c : Code44) (K : Set ℂ) : Bornology.IsBounded (pre44 c K) := by
  have hu : ‖pythUnit c.u‖ = 1 := norm_pythUnit c.u
  have hC : IsCompact (rotCompactBase c.D.1 (pythUnit c.u)) :=
    (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hcont : ContinuousOn (rotMobiusDiskToH c.D.1 (pythUnit c.u))
      (rotCompactBase c.D.1 (pythUnit c.u)) := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have hr : (((c.D.1.rad : ℝ)) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast c.D.2.1.ne') Complex.I_ne_zero
    have hden : 1 - (rotToNorth c.D.1 (pythUnit c.u) z - c.D.1.center)
        / (((c.D.1.rad : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have h1 := (div_eq_one_iff_eq hr).1 (sub_eq_zero.1 h0).symm
      have h2 : Complex.I * (pythUnit c.u)⁻¹ * (z - c.D.1.center)
          = ((c.D.1.rad : ℝ) : ℂ) * Complex.I := by
        rw [← h1]
        unfold rotToNorth
        ring
      have hu0 : pythUnit c.u ≠ 0 := norm_pos_iff.1 (hu ▸ one_pos)
      have h3 : z - c.D.1.center = ((c.D.1.rad : ℝ) : ℂ) * pythUnit c.u := by
        refine mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (inv_ne_zero hu0)) ?_
        rw [h2]
        field_simp
      have h4 : z = rotPole c.D.1 (pythUnit c.u) := by
        unfold rotPole
        have h5 : ((c.D.1.rad : ℝ) : ℂ) = (c.D.1.rad : ℂ) := Complex.ofReal_ratCast _
        rw [← h5, ← h3]
        ring
      exact hz.2 (by rw [h4]; exact Metric.mem_ball_self c.D.2.2.1)
    have hw : ContinuousAt (fun z => (rotToNorth c.D.1 (pythUnit c.u) z - c.D.1.center)
        / (((c.D.1.rad : ℝ) : ℂ) * Complex.I)) z := by
      unfold rotToNorth
      fun_prop
    unfold rotMobiusDiskToH mobiusDiskToH
    exact continuousAt_const.mul ((continuousAt_const.add hw).div (continuousAt_const.sub hw) hden)
  exact (hC.image_of_continuousOn hcont).isBounded.subset (image_mono inter_subset_right)

end IGBlueprint.Lib.N34_4
