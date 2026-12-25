import MoT.S08S1B
import MoT.S13C0B
import MoT.S13C0E
import MoT.SrfGroup

/-!
# Piece 8.S1, part C: every piece of the slit plane has a code, and only one
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE
open scoped Real ComplexConjugate ComplexOrder

namespace MoT.S08S1

open MoT.S13C0 MoT.S05M2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem mul_mem_H {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : z ∈ H) : (β : ℂ) * z ∈ H := by
  rw [mem_H]; simpa using mul_pos hβ (mem_H.1 hz)

/-- A curve for which times of points visited once are dense has a finite point. -/
theorem exists_finite {c : Curve} (hc : OnceDense c) : ∃ z, z ∉ points (off c) := by
  obtain ⟨t, ht, hu⟩ := hc 0 1 le_rfl one_pos le_rfl
  obtain ⟨t', ht', -⟩ := hc 0 t le_rfl ht.1 ht.2.le
  have h1 : c.run t' ≠ c.run t := fun h => ht'.2.ne (hu t' ⟨ht'.1.le, (ht'.2.trans ht.2).le⟩ h)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, c.run s ≠ pole → ∃ z, z ∉ points (off c) := fun s hs h => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
    exact ⟨z, fun h3 => mem_off.1 h3 ⟨s, hs, hz.symm⟩⟩
  by_cases h3 : c.run t = pole
  · exact h2 t' ⟨ht'.1.le, (ht'.2.trans ht.2).le⟩ (h3 ▸ h1)
  · exact h2 t (Ioo_subset_Icc_self ht) h3

/-- A bijection of `(0, ∞)` onto an interval of times as a continuous function on `[0, 1]`. -/
theorem exists_time {a b : ℝ} {u : ℝ → ℝ} (hab : a < b) (hm : StrictMonoOn u (Ioi 0)) (hi : u '' Ioi 0 = Ioo a b) :
    ∃ v : C(unitInterval, ℝ), Monotone v ∧ v 0 = a ∧ v 1 = b ∧ ∀ x > 0, v (tm x) = u x := by
  have hmem : ∀ x > 0, u x ∈ Ioo a b := fun x hx => hi ▸ mem_image_of_mem u hx
  let y : unitInterval → ℝ := fun t => t / (1 - t)
  have hy : ∀ x > 0, y (tm x) = x := fun x hx => by
    show (tm x : ℝ) / (1 - tm x) = x
    rw [tm_coe (le_of_lt hx)]
    have : 1 + x ≠ 0 := by have : (0 : ℝ) < x := hx; positivity
    field_simp; simp
  let f : unitInterval → ℝ := fun t => if t = 0 then a else if t = 1 then b else u (y t)
  have f0 : f 0 = a := ite_eq_left rfl
  have f1 : f 1 = b := by show (if (1 : unitInterval) = 0 then a else _) = b; rw [ite_eq_right one_ne_zero, ite_eq_left rfl]
  have ft : ∀ x > 0, f (tm x) = u x := fun x hx => by
    show (if _ then a else if _ then b else _) = _
    rw [ite_eq_right (tm_mem hx).1.ne', ite_eq_right (tm_mem hx).2.ne, hy x hx]
  have cases3 : ∀ t : unitInterval, t = 0 ∨ t = 1 ∨ ∃ x > 0, tm x = t := fun t => by
    rcases eq_or_ne t 0 with h | h
    · exact Or.inl h
    rcases eq_or_ne t 1 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (tm_surj (lt_of_le_of_ne unitInterval.nonneg' h.symm) (lt_of_le_of_ne unitInterval.le_one' h')))
  have hfI : ∀ t, f t ∈ Icc a b := fun t => by
    rcases cases3 t with rfl | rfl | ⟨x, hx, rfl⟩
    · rw [f0]; exact ⟨le_rfl, hab.le⟩
    · rw [f1]; exact ⟨hab.le, le_rfl⟩
    · rw [ft x hx]; exact Ioo_subset_Icc_self (hmem x hx)
  have hmono : Monotone f := fun s t hst => by
    rcases cases3 s with rfl | rfl | ⟨x, hx, rfl⟩
    · rw [f0]; exact (hfI t).1
    · rw [le_antisymm unitInterval.le_one' hst]
    rcases cases3 t with rfl | rfl | ⟨x', hx', rfl⟩
    · exact absurd hst (not_le.2 (tm_mem hx).1)
    · rw [f1]; exact (hfI _).2
    · rw [ft x hx, ft x' hx']
      refine hm.monotoneOn hx hx' (not_lt.1 fun h => ?_)
      exact absurd hst (not_le.2 (tm_lt hx' h))
  let g : unitInterval → Icc a b := fun t => ⟨f t, hfI t⟩
  have hg : Continuous g := by
    refine Monotone.continuous_of_surjective (fun s t h => hmono h) fun ⟨r, hr⟩ => ?_
    rcases eq_or_ne r a with rfl | h
    · exact ⟨0, Subtype.ext f0⟩
    rcases eq_or_ne r b with rfl | h'
    · exact ⟨1, Subtype.ext f1⟩
    · obtain ⟨x, hx, rfl⟩ : r ∈ u '' Ioi 0 := hi ▸ ⟨lt_of_le_of_ne hr.1 h.symm, lt_of_le_of_ne hr.2 h'⟩
      exact ⟨tm x, Subtype.ext (ft x hx)⟩
  exact ⟨⟨f, continuous_subtype_val.comp hg⟩, hmono, f0, f1, ft⟩

/-- **Every piece has a code**, for the first point of the sequence in its component. -/
theorem exists_code {e : ℕ → ℂ} {n : ℕ} {c : Curve} (hc : OnceDense c) {p : Piece} (hp : IsPiece planeRegion (slitWalls fun _ => c) p)
    (hl : Lead e (off c) n) (hU : p.U = pt '' points (cpt (off c) (e n))) : ∃ d, Codes e n c d := by
  have hop : IsOpen H := QuantumZipper.isOpen_H
  have hUp : pole ∉ p.U := by rw [hU]; rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  obtain ⟨l1, d1, b1⟩ := chart_fin (hp.2 .left).1 hUp
  have hU' : pt ⁻¹' p.U = points (cpt (off c) (e n)) := by
    rw [hU]; exact preimage_image_eq _ OnePoint.coe_injective
  rw [hU'] at b1
  set f := localCoord p.F
  -- the normalized base point
  obtain ⟨z₀, hz₀, hfz⟩ := b1.surjOn (mem_cpt hl.1)
  have hz0 : z₀ ≠ 0 := fun h => by rw [h] at hz₀; exact lt_irrefl _ (mem_H.1 hz₀)
  set α : ℝ := ‖z₀‖ with hα
  have hα0 : 0 < α := norm_pos_iff.2 hz0
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  set w : ℂ := (α : ℂ)⁻¹ * z₀ with hw
  have hαw : (α : ℂ) * w = z₀ := mul_inv_cancel_left₀ hαc _
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα0.le, ← hα]; exact inv_mul_cancel₀ hα0.ne'
  have hmulH : ∀ {β : ℝ}, 0 < β → ∀ z ∈ H, (β : ℂ) * z ∈ H := fun hβ z hz => mul_mem_H hβ hz
  have hwi : 0 < w.im := by
    have := hmulH (inv_pos.2 hα0) z₀ hz₀
    rwa [Complex.ofReal_inv] at this
  have hdil : BijOn (fun z : ℂ => (α : ℂ) * z) H H := by
    refine ⟨fun z hz => hmulH hα0 z hz, (mul_right_injective₀ hαc).injOn, fun z hz => ⟨(α : ℂ)⁻¹ * z, ?_, mul_inv_cancel_left₀ hαc _⟩⟩
    have := hmulH (inv_pos.2 hα0) z hz
    rwa [Complex.ofReal_inv] at this
  have him : BijOn (imob w) (ball 0 1) H :=
    ⟨fun ζ hζ => imob_mem hwi hζ, fun ζ hζ ζ' hζ' h => by rw [← mob_imob hwi hζ, h, mob_imob hwi hζ'],
      fun z hz => ⟨_, mob_mem hwi norm_one hz, imob_mob hwi hz⟩⟩
  have himd : DifferentiableOn ℂ (imob w) (ball 0 1) := fun ζ hζ =>
    (((differentiableAt_const _).sub (differentiableAt_id.const_mul _)).div ((differentiableAt_const _).sub differentiableAt_id)
      (one_sub_ne hζ)).differentiableWithinAt
  let f1 : ℂ → ℂ := fun ζ => f (α * imob w ζ)
  have f1b : BijOn f1 (ball 0 1) (points (cpt (off c) (e n))) := b1.comp (hdil.comp him)
  have f1d : DifferentiableOn ℂ f1 (ball 0 1) :=
    d1.comp (himd.const_mul (α : ℂ)) fun ζ hζ => hdil.mapsTo (him.mapsTo hζ)
  have f10 : f1 0 = e n := by
    show f (α * imob w 0) = e n
    rw [show imob w 0 = w by simp [imob], hαw, hfz]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the rotation
  have hd0 : deriv f1 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball f1d f1b.injOn h0
  set δ := deriv f1 0
  have hδ : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd0)
  set ω : ℂ := δ / ‖δ‖ with hω
  have hωn : ‖ω‖ = 1 := by
    rw [hω, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hd0)]
  have hω0 : ω ≠ 0 := div_ne_zero hd0 hδ
  have hrot : BijOn (fun ζ : ℂ => ω⁻¹ * ζ) (ball 0 1) (ball 0 1) := by
    refine ⟨fun ζ hζ => ?_, (mul_right_injective₀ (inv_ne_zero hω0)).injOn, fun ζ hζ => ⟨ω * ζ, ?_, inv_mul_cancel_left₀ hω0 _⟩⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_inv, hωn, inv_one, one_mul]; exact mem_ball_zero_iff.1 hζ
    · rw [mem_ball_zero_iff, norm_mul, hωn, one_mul]; exact mem_ball_zero_iff.1 hζ
  have hGb : IsConformalBijection (fun ζ => f1 (ω⁻¹ * ζ)) (ball 0 1) (points (cpt (off c) (e n))) :=
    ⟨f1d.comp (by fun_prop) hrot.mapsTo, f1b.comp hrot⟩
  have hnorm : IsNorm (off c) (e n) fun ζ => f1 (ω⁻¹ * ζ) := by
    refine ⟨hGb, by simp only [mul_zero, f10], ?_⟩
    have h1 : HasDerivAt f1 δ (ω⁻¹ * 0) := by
      rw [mul_zero]; exact (f1d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h2 : HasDerivAt (fun ζ : ℂ => ω⁻¹ * ζ) ω⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul ω⁻¹
    have h3 : deriv (fun ζ => f1 (ω⁻¹ * ζ)) 0 = ‖δ‖ := by
      refine (h1.comp (0 : ℂ) h2).deriv.trans ?_
      rw [hω, inv_div]; exact mul_div_cancel₀ _ hd0
    rw [h3]; exact_mod_cast norm_pos_iff.2 hd0
  have hdisk : Disky (off c) (e n) := by
    refine ⟨hl.1, isSimplyConnected_of_isConformalBijection isOpen_ball hGb
      (isSimplyConnected_ball 0 one_pos), fun h => ?_⟩
    obtain ⟨z, hz⟩ := exists_finite hc
    exact hz (cpt_sub _ _ (h ▸ mem_univ z))
  have hrm := rmap_unique hdisk hnorm
  -- the chart on the closed half-plane
  have hdc : Continuous (atInfinity (mulChart (α : ℂ))) := continuous_mulSph hαc
  have hdm : MapsTo (atInfinity (mulChart (α : ℂ))) (closure half) (closure half) := by
    refine MapsTo.closure ?_ hdc
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hmulH hα0 z hz, rfl⟩
  let g : C(Kh, Sph) := ⟨fun x => p.F (atInfinity (mulChart (α : ℂ)) x),
    (hp.2 .left).1.1.2.comp_continuous (hdc.comp continuous_subtype_val) fun x => hdm x.2⟩
  have hv : ∀ s : Side, ∃ v : C(unitInterval, ℝ), Monotone v ∧ v 0 = p.a s ∧ v 1 = p.b s ∧ ∀ x > 0, v (tm x) = p.u s (α * x) := fun s => by
    obtain ⟨-, -, hab, -, -, lm, li, -⟩ := hp.2 s
    refine exists_time hab (fun x hx y hy hxy => lm (mul_pos hα0 hx) (mul_pos hα0 hy) (mul_lt_mul_of_pos_left hxy hα0)) ?_
    rw [← li]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨α * x, mul_pos hα0 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨α⁻¹ * x, mul_pos (inv_pos.2 hα0) hx, by show p.u s (α * (α⁻¹ * x)) = _; rw [mul_inv_cancel_left₀ hα0.ne']⟩
  choose v v1 v2 v3 v4 using hv
  refine ⟨((w, ω), g, v), hl, hdisk, hwn, hwi, hωn, fun q hq => ?_, v1, fun s q r hq hqr => ?_, fun s => ?_, fun s q hq => ?_⟩
  · show p.F (pt ((α : ℂ) * rpt q)) = pt (rmap (off c) (e n) (mob w ω (rpt q)))
    rw [l1 _ (hmulH hα0 _ hq), ← hrm (mob_mem hwi hωn hq)]
    show _ = pt (f (α * imob w (ω⁻¹ * mob w ω (rpt q))))
    rw [mob_eq w ω, inv_mul_cancel_left₀ hω0, imob_mob hwi hq]
  · obtain ⟨-, -, -, -, -, lm, -, -⟩ := hp.2 s
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hqr' : (q : ℝ) < r := by exact_mod_cast hqr
    show v s (tm q) < v s (tm r)
    rw [v4 s _ hq', v4 s _ (hq'.trans hqr')]
    exact lm (mul_pos hα0 hq') (mul_pos hα0 (hq'.trans hqr')) (mul_lt_mul_of_pos_left hqr' hα0)
  · obtain ⟨-, l0, -, l1, -⟩ := hp.2 s
    show 0 ≤ v s 0 ∧ v s 1 ≤ 1
    rw [v2, v3]; exact ⟨l0, l1⟩
  · obtain ⟨-, -, -, -, -, -, -, lf⟩ := hp.2 s
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    show p.F (pt ((α : ℂ) * ((s.sign * q : ℝ) : ℂ))) = c.run (v s (tm q))
    rw [v4 s _ hq', ← show _ = c.run (p.u s (α * q)) from lf _ (mul_pos hα0 hq')]
    congr 2; push_cast; ring

/-- **The code is unique.** -/
theorem code_unique {e : ℕ → ℂ} {n : ℕ} {c : Curve} (hc : OnceDense c) {d d' : Code} (h : Codes e n c d) (h' : Codes e n c d') : d = d' := by
  have hK : pole ∉ planeRegion := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  obtain ⟨α, hα, k1, k2, k3, k4, k5⟩ := determined (goodWalls_slit (c := fun _ => c) hc) h.isPiece h'.isPiece rfl hK
  have k1' : ∀ z ∈ H, rmap (off c) (e n) (mob d.1.1 d.1.2 z) = rmap (off c) (e n) (mob d'.1.1 d'.1.2 (α * z)) := fun z hz => by
    have h1 : ext d.2.1 (pt z) = ext d'.2.1 (pt (α * z)) := k1 z hz
    have h2 : (α : ℂ) * z ∈ H := mul_mem_H hα hz
    rw [h.chart_all hz, h'.chart_all h2] at h1
    exact OnePoint.coe_injective h1
  have hr := (rmap_isNorm h.disky).1.2.injOn
  have hαm : ∀ z ∈ H, (α : ℂ) * z ∈ H := fun z hz => mul_mem_H hα hz
  have k6 : ∀ z ∈ H, mob d.1.1 d.1.2 z = mob d'.1.1 d'.1.2 (α * z) := fun z hz =>
    hr (mob_mem h.im_w h.norm_ω hz) (mob_mem h'.im_w h'.norm_ω (hαm z hz)) (k1' z hz)
  -- the base points agree
  have k7 : (α : ℂ) * d.1.1 = d'.1.1 := by
    have h1 := k6 _ h.im_w
    rw [mob_self, ← mob_self (w := d'.1.1) (ω := d'.1.2)] at h1
    exact ((mob_bij h'.im_w h'.norm_ω).injOn h'.im_w (hαm _ h.im_w) h1).symm
  have hα1 : α = 1 := by
    have h1 := congrArg norm k7
    rwa [norm_mul, h.norm_w, h'.norm_w, mul_one, Complex.norm_real, Real.norm_of_nonneg hα.le] at h1
  subst hα1
  have e1 : d.1.1 = d'.1.1 := by rw [← k7, Complex.ofReal_one, one_mul]
  have e2 : d.1.2 = d'.1.2 := by
    have hz : (2 : ℂ) * d.1.1 ∈ H := by
      have h1 := h.im_w
      rw [mem_H]; simpa using h1
    have h1 := k6 _ hz
    rw [Complex.ofReal_one, one_mul, ← e1, mob_eq _ d.1.2, mob_eq _ d'.1.2] at h1
    refine mul_right_cancel₀ (fun h2 => ?_) h1
    rw [← mob_self (w := d.1.1) (ω := 1)] at h2
    have h3 := (mob_bij h.im_w norm_one).injOn hz h.im_w h2
    have h4 : d.1.1 = 0 := by linear_combination h3
    have h5 := h.im_w
    rw [h4] at h5; exact lt_irrefl _ h5
  have e3 : d.2.1 = d'.2.1 := by
    refine ContinuousMap.ext fun x => ?_
    rw [← ext_eq, ← ext_eq]
    refine EqOn.of_subset_closure (s := half) ?_ (ext_cont _) (ext_cont _) subset_closure Subset.rfl x.2
    rintro _ ⟨z, hz, rfl⟩
    have := k1 z hz
    rwa [Complex.ofReal_one, one_mul] at this
  have e4 : d.2.2 = d'.2.2 := by
    funext s
    refine ContinuousMap.ext fun t => ?_
    rcases eq_or_ne t 0 with rfl | h0
    · exact congrFun k4 s
    rcases eq_or_ne t 1 with rfl | h1
    · exact congrFun k5 s
    obtain ⟨x, hx, rfl⟩ := tm_surj (lt_of_le_of_ne unitInterval.nonneg' h0.symm) (lt_of_le_of_ne unitInterval.le_one' h1)
    have := k3 s x hx
    rwa [one_mul] at this
  exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)

end MoT.S08S1
