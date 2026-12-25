import MoT.S13C2C
import MoT.S13C0B

/-!
# 13.C2: every piece has a code, and between good walls only one
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib.CurveBorel
open MoT.S05M2 (cpt Disky rmap)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S13C2

attribute [local instance] sphMetric sph_secondCountable

variable {V : Window} {A : Side → Curve} {z : ℂ}

/-- The times on a wall, as a continuous function on `[0,1]`. -/
theorem exists_time {u : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hm : StrictMonoOn u (Ioi 0)) (hi : u '' Ioi 0 = Ioo a b) :
    ∃ g : C(unitInterval, ℝ), StrictMono g ∧ g 0 = a ∧ g 1 = b ∧ ∀ x > 0, g (tm x) = u x := by
  let f : unitInterval → ℝ := fun t => if (t : ℝ) ≤ 0 then a else if 1 ≤ (t : ℝ) then b else u (t / (1 - t))
  have f0 : f 0 = a := by simp [f]
  have f1 : f 1 = b := by simp [f]
  have fx : ∀ x > 0, f (tm x) = u x := fun x hx => by
    obtain ⟨e, h1, h2⟩ := tm_val hx
    show (if (tm x : ℝ) ≤ 0 then a else if 1 ≤ (tm x : ℝ) then b else u (tm x / (1 - tm x))) = u x
    rw [ite_eq_right h1.not_ge, ite_eq_right h2.not_ge, e]
    congr 1
    have hx' : 0 < x := hx
    field_simp
    ring
  have hu : ∀ x > 0, u x ∈ Ioo a b := fun x hx => hi ▸ mem_image_of_mem u hx
  have cas : ∀ t : unitInterval, t = 0 ∨ t = 1 ∨ ∃ x > 0, tm x = t := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · exact Or.inl (Subtype.ext h.symm)
    · rcases t.2.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl (Subtype.ext h'))
      · exact Or.inr (Or.inr ⟨_, tm_surj h h'⟩)
  have hf : StrictMono f := by
    intro s t hst
    rcases cas s with rfl | rfl | ⟨x, hx, rfl⟩
    · rcases cas t with rfl | rfl | ⟨y, hy, rfl⟩
      · exact absurd hst (lt_irrefl _)
      · rw [f0, f1]; exact hab
      · rw [f0, fx y hy]; exact (hu y hy).1
    · exact absurd hst t.2.2.not_gt
    · rcases cas t with rfl | rfl | ⟨y, hy, rfl⟩
      · exact absurd hst (tm x).2.1.not_gt
      · rw [f1, fx x hx]; exact (hu x hx).2
      · rw [fx x hx, fx y hy]; exact hm hx hy ((tm_mono.lt_iff_lt hx hy).1 hst)
  have hr : ∀ t, f t ∈ Icc a b := fun t =>
    ⟨f0 ▸ hf.monotone t.2.1, f1 ▸ hf.monotone t.2.2⟩
  have hc : Continuous fun t => (⟨f t, hr t⟩ : Icc a b) := by
    refine Monotone.continuous_of_surjective (fun s t h => hf.monotone h) ?_
    rintro ⟨y, h1, h2⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨0, Subtype.ext f0⟩
    · rcases h2.eq_or_lt with rfl | h2
      · exact ⟨1, Subtype.ext f1⟩
      · obtain ⟨x, hx, e⟩ : y ∈ u '' Ioi 0 := hi ▸ ⟨h1, h2⟩
        exact ⟨tm x, Subtype.ext ((fx x hx).trans e)⟩
  exact ⟨⟨f, continuous_subtype_val.comp hc⟩, hf, f0, f1, fx⟩

/-- Dilations of the half-plane. -/
theorem mul_conf {α : ℝ} (hα : 0 < α) : IsConformalBijection (fun v : ℂ => (α : ℂ) * v) H H := by
  have h0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
  have hm : ∀ β : ℝ, 0 < β → ∀ v ∈ H, (β : ℂ) * v ∈ H := fun β hβ v hv => by
    have : 0 < v.im := hv
    show 0 < ((β : ℂ) * v).im
    simpa using mul_pos hβ this
  refine ⟨(differentiable_id.const_mul _).differentiableOn, hm α hα, fun v _ v' _ e => mul_left_cancel₀ h0 e,
    fun v hv => ⟨((α⁻¹ : ℝ) : ℂ) * v, hm _ (inv_pos.2 hα) v hv, ?_⟩⟩
  show (α : ℂ) * (((α⁻¹ : ℝ) : ℂ) * v) = v
  rw [Complex.ofReal_inv, mul_inv_cancel_left₀ h0]

theorem piece_dom {p : Piece} (hp : IsPiece (onSphere V) A p) (hz : pt z ∈ p.U) :
    p.U = onSphere (cpt (gap V A) z) := by
  obtain ⟨y, -, e⟩ := hp.1
  rw [comp_sphere, e, connectedComponentIn_eq (e ▸ hz)]

/-- **Every piece whose domain contains `z` has a code.** -/
theorem exists_code {p : Piece} (hp : IsPiece (onSphere V) A p) (hz : pt z ∈ p.U)
    (hne : points (gap V A) ≠ univ) : ∃ q, IsCode V A z q := by
  have hU := piece_dom hp hz
  have hpole : pole ∉ p.U := fun h => Lib.N34_4.OfChordMeas.pole_not_mem _ (hU ▸ h)
  obtain ⟨l1, d1, b1⟩ := S13C0.chart_fin (hp.2 .left).1 hpole
  have eU : pt ⁻¹' p.U = points (cpt (gap V A) z) := by
    rw [hU]; exact preimage_image_eq _ OnePoint.coe_injective
  rw [eU] at b1
  have hzc : z ∈ points (cpt (gap V A) z) := eU ▸ hz
  have hzg : z ∈ points (gap V A) := S05M2.cpt_sub _ _ hzc
  obtain ⟨z₀, hz₀, e₀⟩ := b1.surjOn hzc
  have hα : 0 < ‖z₀‖ := norm_pos_iff.2 fun h => by
    have : 0 < z₀.im := hz₀
    simp [h] at this
  set α := ‖z₀‖
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
  have hG : IsConformalBijection (fun v => localCoord p.F ((α : ℂ) * v)) H (points (cpt (gap V A) z)) :=
    InteractingSLE.isConformalBijection_comp (g := localCoord p.F) ⟨d1, b1⟩ (mul_conf hα)
  obtain ⟨w, hw, ew⟩ := (mul_conf hα).2.surjOn hz₀
  have ew' : (α : ℂ) * w = z₀ := ew
  have hw1 : ‖w‖ = 1 := by
    have := congrArg norm ew'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le] at this
    exact mul_left_cancel₀ hα.ne' (this.trans (mul_one α).symm)
  have hD := disky_of_chart hG hzg hne
  obtain ⟨ζ, hζ, hζG⟩ := chart_data hG hD hw (by show localCoord p.F ((α : ℂ) * w) = z; rw [ew', e₀])
  have hcl : ContinuousOn p.F (closure half) := (hp.2 .left).1.1.2
  have hmul : Ioi (0 : ℝ) = (fun x => α * x) '' Ioi 0 := by
    ext x
    exact ⟨fun hx => ⟨x / α, div_pos hx hα, mul_div_cancel₀ x hα.ne'⟩, fun ⟨y, hy, e⟩ => e ▸ mul_pos hα hy⟩
  have ht : ∀ s, ∃ g : C(unitInterval, ℝ), StrictMono g ∧ g 0 = p.a s ∧ g 1 = p.b s ∧
      ∀ x > 0, g (tm x) = p.u s (α * x) := fun s => by
    obtain ⟨-, -, hab, -, -, hm, hi, -⟩ := hp.2 s
    refine exists_time hab (u := fun x => p.u s (α * x))
      (fun x hx y hy hxy => hm (mul_pos hα hx) (mul_pos hα hy) (mul_lt_mul_of_pos_left hxy hα)) ?_
    rw [← hi]
    nth_rewrite 2 [hmul]
    rw [image_image]
  choose g g1 g2 g3 g4 using ht
  let F : C(closure half, Sph) := ⟨fun y => p.F (dilation α y), hcl.comp_continuous
    ((Lib.N17_2Rev.continuous_dilation hα).comp continuous_subtype_val)
    fun y => Lib.N6_5.dilation_mapsTo_closure_half hα y.2⟩
  refine ⟨(w, ζ, F, g), hD, hw, hw1, hζ, fun v hv => ?_, fun s t => ?_, g1, fun s => ?_, fun s => ?_⟩
  · show p.F (pt ((α : ℂ) * v)) = _
    rw [l1 _ ((mul_conf hα).2.mapsTo hv)]
    exact congrArg pt (hζG v hv)
  · obtain ⟨⟨-, m1, m2⟩, r0, rab, r1, -, -, ri, rf⟩ := hp.2 s
    have hmem : g s t ∈ Icc (0 : ℝ) 1 :=
      ⟨r0.trans (g2 s ▸ (g1 s).monotone t.2.1), (g3 s ▸ (g1 s).monotone t.2.2 : g s t ≤ p.b s).trans r1⟩
    show p.F (dilation α (rayPt s t)) = (A s).rep (projIcc 0 1 zero_le_one (g s t))
    rw [rep_run _ hmem]
    rcases t.2.1.eq_or_lt with h | h
    · obtain rfl : t = 0 := Subtype.ext h.symm
      rw [rayPt_zero, g2, ← m1]
      exact congrArg p.F (congrArg pt (mul_zero _))
    · rcases t.2.2.eq_or_lt with h' | h'
      · obtain rfl : t = 1 := Subtype.ext h'
        rw [rayPt_one, g3, ← m2]; rfl
      · obtain ⟨hx, e⟩ := tm_surj h h'
        rw [← e, rayPt_tm s hx, g4 s _ hx, ← rf _ (mul_pos hα hx)]
        refine congrArg p.F (congrArg pt ?_)
        push_cast; ring
  · show 0 ≤ g s 0
    rw [g2]; exact (hp.2 s).2.1
  · show g s 1 ≤ 1
    rw [g3]; exact (hp.2 s).2.2.2.1

/-- **Between good walls the code is unique** (13.C0). -/
theorem code_unique (hA : S13C0.GoodWalls A) {q q' : Code} (h : IsCode V A z q) (h' : IsCode V A z q') : q = q' := by
  obtain ⟨α, hα, e1, e2, e3, e4, e5⟩ := S13C0.determined hA h.isPiece h'.isPiece rfl
    (Lib.N34_4.OfChordMeas.pole_not_mem V)
  have hbase : ∀ {r : Code}, IsCode V A z r → r.map (pt r.1) = pt z := fun {r} hr => by
    rw [hr.map_pt hr.base, chart_base hr.disky]
  -- the dilation is trivial
  have hw : (α : ℂ) * q.1 = q'.1 := by
    have hm := (mul_conf hα).2.mapsTo h.base
    have e : q'.map (pt ((α : ℂ) * q.1)) = q'.map (pt q'.1) := by
      rw [hbase h', ← hbase h]; exact (e1 _ h.base).symm
    exact h'.conf.2.injOn hm h'.base (congrArg value e)
  have hα1 : α = 1 := by
    have := congrArg norm hw
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, h.unit, h'.unit, mul_one] at this
  subst hα1
  have hw' : q.1 = q'.1 := by rw [← hw, Complex.ofReal_one, one_mul]
  have hF : ∀ v ∈ H, q.map (pt v) = q'.map (pt v) := fun v hv => by
    have := e1 v hv
    rwa [Complex.ofReal_one, one_mul] at this
  have hζ : q.2.1 = q'.2.1 := by
    refine rot_unique h.disky h.base h.rot h'.rot fun v hv => ?_
    have := hF v hv
    rw [h.map_pt hv, h'.map_pt hv, ← hw'] at this
    exact OnePoint.coe_injective this
  have hC : q.2.2.1 = q'.2.2.1 := by
    refine ContinuousMap.ext fun y => ?_
    have := (show EqOn q.map q'.map half by rintro _ ⟨v, hv, rfl⟩; exact hF v hv).of_subset_closure
      h.cont h'.cont subset_closure Subset.rfl y.2
    rwa [q.map_eq y.2, q'.map_eq y.2] at this
  have hu : q.2.2.2 = q'.2.2.2 := by
    refine funext fun s => ContinuousMap.ext fun t => ?_
    rcases t.2.1.eq_or_lt with h1 | h1
    · obtain rfl : t = 0 := Subtype.ext h1.symm
      exact congrFun e4 s
    · rcases t.2.2.eq_or_lt with h2 | h2
      · obtain rfl : t = 1 := Subtype.ext h2
        exact congrFun e5 s
      · obtain ⟨hx, e⟩ := tm_surj h1 h2
        have := e3 s _ hx
        rw [one_mul] at this
        rw [← e]; exact this
  exact Prod.ext hw' (Prod.ext hζ (Prod.ext hC hu))

end MoT.S13C2
