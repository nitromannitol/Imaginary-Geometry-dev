import IGBlueprint.Lib.N43_5FinInH

/-!
# Node 43.5: the slit chart of a curve

The construction of `N43_3FinSliCrv`, `N43_3FinSliGeo` and `N43_3FinSli` for a curve `cc` from `zz` to `xx` which need not be the first
arc of an input. `exists_good`: the slit chart exists.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin

/-- A simple curve from a point of the half-plane to a positive real point. -/
structure ArcC (cc : Curve) (zz : ℂ) (xx : ℝ) : Prop where
  seed : zz ∈ H
  start : cc.start = pt zz
  finish : cc.finish = realPt xx
  simple : cc.Simple
  inside : cc.openTrace ⊆ half
  pos : 0 < xx

variable {cc : Curve} {zz : ℂ} {xx : ℝ}

theorem ArcC.cases (h : ArcC cc zz xx) {p : Sph} (hp : p ∈ cc.trace) : p = realPt xx ∨ p ∈ half := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.eq_or_lt with h0 | h0
  · right; rw [← h0, show cc.run 0 = _ from h.start]; exact ⟨_, h.seed, rfl⟩
  rcases ht.2.eq_or_lt with h1 | h1
  · left; rw [h1]; exact h.finish
  · exact .inr (h.inside ⟨t, ⟨h0, h1⟩, rfl⟩)

/-- The reversed arc, moved to `0`. -/
def backC (cc : Curve) (xx : ℝ) : Curve := cc.rev.map (translate (-(xx : ℂ)))

theorem back_factsC (h : ArcC cc zz xx) : N59_2Fin.Stem (backC cc xx) ∧ (backC cc xx).finish = pt (zz - xx) ∧
    ∀ w : ℂ, w ∈ (backC cc xx).finiteTrace ↔ w + xx ∈ cc.finiteTrace := by
  obtain ⟨m1, m2, m3⟩ := N59_2Fin.map_facts' (c := cc.rev) isCompact_univ (subset_univ _)
    (continuous_translate (-(xx : ℂ))).continuousOn
  have hs : (backC cc xx).Simple := N59_2Fin.simple_map' isCompact_univ (N14_1.simple_rev h.simple) (subset_univ _)
    (continuous_translate _).continuousOn (translate_injective _).injOn
  have hf : (backC cc xx).finish = pt (zz - xx) := by
    show (Curve.map _ _).finish = _
    rw [m2, N31_6.finish_rev, h.start]
    show pt (zz + -(xx : ℂ)) = _
    rw [sub_eq_add_neg]
  have ht : (backC cc xx).trace = translate (-(xx : ℂ)) '' cc.trace := by
    show (Curve.map _ _).trace = _
    rw [m3, N14_1.trace_rev_eq]
  refine ⟨⟨hs, ?_, ?_, ?_⟩, hf, fun w => ?_⟩
  · show (Curve.map _ _).start = _
    rw [m1, N31_6.start_rev, h.finish]
    show pt ((xx : ℂ) + -(xx : ℂ)) = _
    rw [add_neg_cancel]
  · rw [ht]
    rintro _ ⟨p, hp, rfl⟩
    rcases h.cases hp with rfl | ⟨z, hz, rfl⟩
    · left; show pt ((xx : ℂ) + -(xx : ℂ)) = _; rw [add_neg_cancel]
    · right; exact ⟨z + -(xx : ℂ), by show 0 < (z + -(xx : ℂ)).im; simpa using (show 0 < z.im from hz), rfl⟩
  · rw [hf]; exact ⟨_, by show 0 < (zz - xx).im; simpa using (show 0 < zz.im from h.seed), rfl⟩
  · show pt w ∈ (backC cc xx).trace ↔ pt (w + xx) ∈ cc.trace
    rw [ht]
    constructor
    · rintro ⟨p, hp, e⟩
      have : p = translate (xx : ℂ) (pt w) := translate_injective (-(xx : ℂ)) (by
        rw [e]; show pt w = pt (w + xx + -(xx : ℂ)); congr 1; ring)
      rw [this] at hp; exact hp
    · intro hp
      exact ⟨_, hp, by show pt (w + xx + -(xx : ℂ)) = pt w; congr 1; ring⟩

structure PlnC (cc : Curve) (zz : ℂ) (xx : ℝ) (Φ : ℂ → ℂ) (τ : ℂ → ℝ) (op sd ot : ℝ) : Prop where
  conf : IsConformalBijection Φ H (H \ cc.finiteTrace)
  cont : ContinuousOn Φ Hbar
  inf : Tendsto Φ (cobounded ℂ ⊓ 𝓟 Hbar) (cobounded ℂ)
  near : ∃ c : ℝ, Tendsto (fun z => Φ z - z) (cobounded ℂ ⊓ 𝓟 H) (𝓝 (c : ℂ))
  bdd : ∃ M : ℝ, ∀ z ∈ H, ‖Φ z - z‖ ≤ M
  lift : Lift H Φ τ
  zero : Tendsto τ (cobounded ℂ ⊓ 𝓟 H) (𝓝 0)
  opn : op < 0
  sdp : 0 < sd
  otp : sd < ot
  atO : Φ op = 0
  at0 : Φ (0 : ℝ) = xx
  atS : Φ sd = zz
  atT : Φ ot = xx
  realL : ∀ r : ℝ, r ≤ 0 → (Φ r).im = 0 ∧ (Φ r).re ≤ xx
  realR : ∀ r : ℝ, ot ≤ r → (Φ r).im = 0 ∧ xx ≤ (Φ r).re
  ltL : ∀ r : ℝ, r < 0 → (Φ r).re < xx
  ltR : ∀ r : ℝ, ot < r → xx < (Φ r).re
  top : Tendsto (fun r : ℝ => (Φ r).re) atTop atTop
  bot : Tendsto (fun r : ℝ => (Φ r).re) atBot atBot
  mid : ∀ r ∈ Icc 0 ot, Φ r ∈ cc.finiteTrace
  injL : InjOn (fun r : ℝ => Φ r) (Icc 0 sd)
  injR : InjOn (fun r : ℝ => Φ r) (Icc sd ot)
  injO : ∀ p : ℂ, p.im = 0 → p ≠ xx → ∀ r r' : ℝ, Φ r = p → Φ r' = p → r = r'

/-- The parametrized arc from `0`. -/
theorem gam_factsC (h : ArcC cc zz xx) : ContinuousOn (fun u => value ((backC cc xx).run u)) (Icc 0 1) ∧
    InjOn (fun u => value ((backC cc xx).run u)) (Icc 0 1) ∧ value ((backC cc xx).run 0) = 0 ∧
    value ((backC cc xx).run 1) = zz - xx ∧
    (∀ u ∈ Ioc (0 : ℝ) 1, value ((backC cc xx).run u) ∈ H) ∧
    (fun u => value ((backC cc xx).run u)) '' Ioc 0 1 = (backC cc xx).finiteTrace \ {0} := by
  obtain ⟨hB, hf, -⟩ := back_factsC h
  have hv : ∀ t, pt (value ((backC cc xx).run t)) = (backC cc xx).run t := fun t =>
    N59_2Fin.pt_value (N59_2Fin.run_ne_pole hB.trace_sub t)
  have hi : InjOn (fun u => value ((backC cc xx).run u)) (Icc 0 1) := fun u hu v hv' e =>
    hB.simple hu hv' (by rw [← hv u, ← hv v]; exact congrArg pt e)
  have h0 : value ((backC cc xx).run 0) = 0 := by
    rw [show (backC cc xx).run 0 = pt 0 from hB.start]; rfl
  refine ⟨fun u _ => ((N59_2Fin.continuousAt_value' (N59_2Fin.run_ne_pole hB.trace_sub u)).comp
    (N59_2Fin.continuous_run _).continuousAt).continuousWithinAt, hi, h0, ?_, fun u hu => hB.im_pos hu, ?_⟩
  · rw [show (backC cc xx).run 1 = _ from hf]; rfl
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, ⟨hu.1.le, hu.2⟩, (hv u).symm⟩, fun e => ?_⟩
      have h1 : (0 : ℝ) < (value ((backC cc xx).run u)).im := hB.im_pos hu
      rw [show value ((backC cc xx).run u) = 0 from e] at h1
      simp at h1
    · rintro ⟨⟨u, hu, e⟩, hw⟩
      have e' : value ((backC cc xx).run u) = w := by rw [e]; rfl
      refine ⟨u, ⟨hu.1.lt_of_ne ?_, hu.2⟩, e'⟩
      rintro rfl
      exact hw (e'.symm.trans h0)

theorem exists_plnC (h : ArcC cc zz xx) : ∃ Φ τ op sd ot, PlnC cc zz xx Φ τ op sd ot := by
  obtain ⟨hB, -, hT⟩ := back_factsC h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gam_factsC h
  obtain ⟨F, A, B, hF⟩ := N13_1Fin.exists_ext g1 g2 g3 g5
  obtain ⟨φ, τ, hφ⟩ := nor_of_stem hB
  have hD : H \ (fun u => value ((backC cc xx).run u)) '' Ioc 0 1 = H \ (backC cc xx).finiteTrace := by
    rw [g6]
    ext z
    refine ⟨fun hz => ⟨hz.1, fun h' => hz.2 ⟨h', fun e => ?_⟩⟩, fun hz => ⟨hz.1, fun h' => hz.2 h'.1⟩⟩
    have h1 : 0 < z.im := hz.1
    rw [show z = 0 from e] at h1; simp at h1
  have hFb : IsConformalBijection F H (H \ (backC cc xx).finiteTrace) := ⟨hF.diff, by rw [← hD]; exact hF.bij⟩
  have hsub : (H : Set ℂ) ⊆ Hbar := fun z hz => le_of_lt (show 0 < z.im from hz)
  obtain ⟨α, β, hα, hαβ⟩ := exists_aff hφ.conf hφ.bdd hFb
    (hF.inf.mono_left (inf_le_inf_left _ (principal_mono.2 hsub)))
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  set s : ℝ := α * A + β with hs
  set Φ : ℂ → ℂ := fun z => F ((α⁻¹ : ℝ) * z + A) + xx with hΦ
  have hi := inv_pos.2 hα
  -- the map in terms of the normalized map
  have hΦφ : ∀ z ∈ H, Φ z = φ (z + s) + xx := fun z hz => by
    have h1 := (hαβ _ (aff_H hi A z hz)).1
    simp only [hΦ]
    rw [← h1]
    congr 2
    rw [hs]; push_cast; field_simp; ring
  have hsH : ∀ z ∈ H, (z + s : ℂ) ∈ H := fun z hz => by
    show 0 < (z + s : ℂ).im
    simpa using (show 0 < z.im from hz)
  have hts : Tendsto (fun z : ℂ => z + s) (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ ⊓ 𝓟 H) := by
    have := tendsto_aff one_pos s (aff_H one_pos s)
    simpa using this
  have hre : ∀ r : ℝ, Φ r = F ((α⁻¹ * r + A : ℝ) : ℂ) + xx := fun r => by simp only [hΦ]; push_cast; rfl
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀ < A, F (r₀ : ℂ) = ((-xx : ℝ) : ℂ) := by
    have hc : Continuous fun r : ℝ => (F r).re :=
      Complex.continuous_re.comp (hF.cont.comp_continuous Complex.continuous_ofReal ofReal_Hbar)
    obtain ⟨y, hy1, hy2⟩ := ((hF.bot.eventually (eventually_le_atBot (-xx))).and (eventually_le_atBot A)).exists
    obtain ⟨r₀, hr, e⟩ := intermediate_value_Icc hy2 hc.continuousOn
      (show -xx ∈ Icc _ _ from ⟨hy1, by rw [hF.left]; simpa using h.pos.le⟩)
    have hne : r₀ ≠ A := by
      rintro rfl
      have := h.pos
      simp only [hF.left, Complex.zero_re] at e
      linarith
    have hlt := lt_of_le_of_ne hr.2 hne
    exact ⟨r₀, hlt, Complex.ext (by simpa using e) (by simpa using (hF.low r₀ hlt).1)⟩
  have hx0 : (xx : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hr1 : ∀ r : ℝ, α⁻¹ * (α * (r - A)) + A = r := fun r => by field_simp; ring
  refine ⟨Φ, fun z => τ (z + s), α * (r₀ - A), α * (0 - A), α * (B - A), ?_⟩
  have hA := hF.neg
  have hB' := hF.pos
  have key : ∀ r : ℝ, ∀ q, F q = Φ r - xx ↔ F q = F ((α⁻¹ * r + A : ℝ) : ℂ) := fun r q => by
    rw [hre, add_sub_cancel_right]
  have hcv : ∀ {r t : ℝ}, α⁻¹ * r + A = α⁻¹ * t + A → r = t := fun e => mul_left_cancel₀ hi.ne' (add_right_cancel e)
  refine
    { conf := ?_, cont := ?_, inf := ?_, near := ⟨s + xx, ?_⟩, bdd := ?_, lift := ⟨?_, ?_⟩, zero := hφ.zero.comp hts
      opn := mul_neg_of_pos_of_neg hα (by linarith), sdp := mul_pos hα (by linarith)
      otp := mul_lt_mul_of_pos_left (by linarith) hα
      atO := ?_, at0 := ?_, atS := ?_, atT := ?_, realL := ?_, realR := ?_, ltL := ?_, ltR := ?_, top := ?_, bot := ?_, mid := ?_
      injL := ?_, injR := ?_, injO := ?_ }
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((hF.diff.comp (by fun_prop) (aff_H hi A)).add_const _)
    · intro z hz
      have h1 := hFb.2.mapsTo (aff_H hi A z hz)
      refine ⟨?_, fun h2 => h1.2 ((hT _).2 h2)⟩
      show 0 < (F _ + (xx : ℂ)).im
      simpa using (show 0 < (F _).im from h1.1)
    · intro z hz w hw e
      have h1 := hFb.2.injOn (aff_H hi A z hz) (aff_H hi A w hw) (add_right_cancel e)
      exact mul_left_cancel₀ (by exact_mod_cast hi.ne') (add_right_cancel h1)
    · intro w hw
      obtain ⟨v, hv, e⟩ := hFb.2.surjOn (show w - xx ∈ H \ (backC cc xx).finiteTrace from
        ⟨by show 0 < (w - (xx : ℂ)).im; simpa using (show 0 < w.im from hw.1),
          fun h' => hw.2 (by have := (hT _).1 h'; rwa [sub_add_cancel] at this)⟩)
      refine ⟨α * v + (-(α * A) : ℝ), aff_H hα _ v hv, ?_⟩
      simp only [hΦ]
      rw [show ((α⁻¹ : ℝ) : ℂ) * (α * v + (-(α * A) : ℝ)) + A = v by push_cast; field_simp; ring, e, sub_add_cancel]
  · exact (hF.cont.comp (by fun_prop) (aff_Hbar hi A)).add continuousOn_const
  · have h1 := hF.inf.comp (tendsto_aff hi A (aff_Hbar hi A))
    rw [← tendsto_norm_atTop_iff_cobounded] at h1 ⊢
    refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right _ (-‖(xx : ℂ)‖) h1)
    have := norm_sub_le (F ((α⁻¹ : ℝ) * z + A) + (xx : ℂ)) (xx : ℂ)
    rw [add_sub_cancel_right] at this
    show ‖F _‖ + -‖(xx : ℂ)‖ ≤ ‖F _ + (xx : ℂ)‖
    simp only [] at this ⊢
    linarith
  · have h1 := (hφ.near.comp hts).add_const ((s : ℂ) + xx)
    rw [zero_add] at h1
    push_cast
    refine h1.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    rw [hΦφ z hz, Function.comp_apply]; ring
  · obtain ⟨M, hM⟩ := hφ.bdd
    refine ⟨M + ‖(s : ℂ) + xx‖, fun z hz => ?_⟩
    rw [hΦφ z hz, show φ (z + s) + xx - z = (φ (z + s) - (z + s)) + (s + xx) by ring]
    exact (norm_add_le _ _).trans (add_le_add_left (hM _ (hsH z hz)) _)
  · exact hφ.lift.1.comp (by fun_prop) hsH
  · intro z hz
    have h1 : Φ =ᶠ[𝓝 z] fun z => φ (z + s) + xx := by
      filter_upwards [N1_1.isOpen_H.mem_nhds hz] with v hv using hΦφ v hv
    rw [h1.deriv_eq, deriv_add_const, deriv_comp_add_const]
    exact hφ.lift.2 _ (hsH z hz)
  · rw [hre, hr1, hr₀']; push_cast; ring
  · rw [hre, mul_zero, zero_add, hF.left, zero_add]
  · rw [hre, hr1, Complex.ofReal_zero, hF.tip, g4, sub_add_cancel]
  · rw [hre, hr1, hF.right, zero_add]
  · intro r hr
    rw [hre]
    have h1 : α⁻¹ * r + A ≤ A := by nlinarith
    rcases h1.eq_or_lt with e | e
    · rw [e, hF.left]; simp
    · have := hF.low _ e
      exact ⟨by simpa using this.1, by simpa using this.2.le⟩
  · intro r hr
    rw [hre]
    have h1 : B ≤ α⁻¹ * r + A := by
      have := mul_le_mul_of_nonneg_left hr hi.le
      rw [inv_mul_cancel_left₀ hα.ne'] at this; linarith
    rcases h1.eq_or_lt with e | e
    · rw [← e, hF.right]; simp
    · have := hF.high _ e
      exact ⟨by simpa using this.1, by simpa using this.2.le⟩
  · intro r hr
    rw [hre]
    have h1 : α⁻¹ * r + A < A := by nlinarith
    simpa using (hF.low _ h1).2
  · intro r hr
    rw [hre]
    have h1 : B < α⁻¹ * r + A := by
      have := mul_lt_mul_of_pos_left hr hi
      rw [inv_mul_cancel_left₀ hα.ne'] at this; linarith
    simpa using (hF.high _ h1).2
  · have h1 : Tendsto (fun r : ℝ => α⁻¹ * r + A) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hi)
    refine (tendsto_atTop_add_const_right _ xx (hF.top.comp h1)).congr fun r => ?_
    rw [hre]; simp
  · have h1 : Tendsto (fun r : ℝ => α⁻¹ * r + A) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hi)
    refine (tendsto_atBot_add_const_right _ xx (hF.bot.comp h1)).congr fun r => ?_
    rw [hre]; simp
  · intro r hr
    have h1 : A ≤ α⁻¹ * r + A := by have := mul_nonneg hi.le hr.1; linarith
    have h2 : α⁻¹ * r + A ≤ B := by
      have := mul_le_mul_of_nonneg_left hr.2 hi.le
      rw [inv_mul_cancel_left₀ hα.ne'] at this; linarith
    rw [hre]
    refine (hT _).1 ?_
    have hz : (0 : ℂ) ∈ (backC cc xx).finiteTrace := ⟨0, ⟨le_rfl, zero_le_one⟩, hB.start⟩
    rcases h1.eq_or_lt with e | e
    · rw [← e, hF.left]; exact hz
    rcases h2.eq_or_lt with e' | e'
    · rw [e', hF.right]; exact hz
    · have := hF.mid _ ⟨e, e'⟩
      rw [g6] at this
      exact this.1
  · intro r hr t ht e
    simp only [hre] at e
    have k1 : ∀ r ∈ Icc 0 (α * (0 - A)), α⁻¹ * r + A ∈ Icc A 0 := fun r hr =>
      ⟨by have := mul_nonneg hi.le hr.1; linarith, by
        have := mul_le_mul_of_nonneg_left hr.2 hi.le
        rw [inv_mul_cancel_left₀ hα.ne'] at this; linarith⟩
    exact hcv (hF.injL (k1 r hr) (k1 t ht) (add_right_cancel e))
  · intro r hr t ht e
    simp only [hre] at e
    have k1 : ∀ r ∈ Icc (α * (0 - A)) (α * (B - A)), α⁻¹ * r + A ∈ Icc 0 B := fun r hr => by
      have h1 := mul_le_mul_of_nonneg_left hr.1 hi.le
      have h2 := mul_le_mul_of_nonneg_left hr.2 hi.le
      rw [inv_mul_cancel_left₀ hα.ne'] at h1 h2
      exact ⟨by linarith, by linarith⟩
    exact hcv (hF.injR (k1 r hr) (k1 t ht) (add_right_cancel e))
  · intro p hp hpx r t hr ht
    rw [hre] at hr ht
    exact hcv (hF.injO (p - xx) (by simpa using hp) (sub_ne_zero.2 hpx) _ _ (eq_sub_of_add_eq hr) (eq_sub_of_add_eq ht))

theorem half_diffC : half \ cc.trace = pt '' (H \ cc.finiteTrace) := by
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩; exact ⟨z, ⟨hz, hp⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hp⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, hp⟩

theorem good_of_plnC (h : ArcC cc zz xx) {Φ : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ} (P : PlnC cc zz xx Φ τ op sd ot) :
    Rst.Good (⟨atInfinity Φ, τ, op, sd, ot⟩ : ArmSlit) cc := by
  have hcont : ContinuousOn (atInfinity Φ) (closure half) := N13_1Fin.lift_cont P.cont P.inf
  have hbij : BijOn (atInfinity Φ) half (half \ cc.trace) := by
    rw [half_diffC]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨Φ z, P.conf.2.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      exact congrArg pt (P.conf.2.injOn hz hw (OnePoint.coe_injective e))
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := P.conf.2.surjOn hw
      exact ⟨pt z, ⟨z, hz, rfl⟩, congrArg pt e⟩
  have hreg : IsRegion (half \ cc.trace) := by
    refine ⟨N1_1.isOpen_half.sdiff (N13_1Fin.Stub.closed _), ?_⟩
    rw [← hbij.image_eq]
    exact N1_2.isRegion_half.2.image _ (hcont.mono subset_closure)
  have hm : ∀ {x y : ℝ}, realPt '' Icc x y ⊆ closure half := by
    rintro x y _ ⟨r, -, rfl⟩; exact N13_1Fin.realPt_mem r
  have hsd0 := P.sdp
  have hot := P.otp
  have hs0 : atInfinity Φ (realPt 0) = realPt xx := congrArg pt P.at0
  have hsS : atInfinity Φ (realPt sd) = pt zz := congrArg pt P.atS
  have hsT : atInfinity Φ (realPt ot) = realPt xx := congrArg pt P.atT
  have hin : ∀ {x y : ℝ}, InjOn (fun r : ℝ => Φ r) (Icc x y) → InjOn (fun r => atInfinity Φ (realPt r)) (Icc x y) :=
    fun hi r hr t ht e => hi hr ht (OnePoint.coe_injective e)
  obtain ⟨c, hc⟩ := P.near
  refine ⟨⟨⟨N1_2.isRegion_half, hreg, hbij, hcont.mono subset_closure, fun z hz _ => ?_⟩, hcont⟩, rfl, ⟨c, ?_⟩, P.lift, ?_,
    P.opn, P.sdp, P.otp, congrArg pt P.atO, ?_, ?_, ?_⟩
  · exact (P.conf.1 z (N17_2Chart.mem_half.1 hz)).differentiableAt (N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz))
  · rw [← Metric.cobounded_eq_cocompact]; exact hc
  · rw [← Metric.cobounded_eq_cocompact]; exact P.zero
  · rw [h.finish]; exact hs0
  · refine line_map_eq (N14_1.simple_rev h.simple) P.sdp (hcont.mono hm) (hin P.injL) ?_ ?_ fun r hr => ?_
    · exact hs0.trans (by rw [N31_6.start_rev, h.finish])
    · exact hsS.trans (by rw [N31_6.finish_rev, h.start])
    · rw [N14_1.trace_rev_eq]; exact P.mid r ⟨hr.1, hr.2.trans hot.le⟩
  · refine line_map_eq h.simple P.otp (hcont.mono hm) (hin P.injR) ?_ ?_ fun r hr => ?_
    · exact hsS.trans h.start.symm
    · exact hsT.trans h.finish.symm
    · exact P.mid r ⟨hsd0.le.trans hr.1, hr.2⟩

/-- **The slit chart exists.** -/
theorem exists_good (h : ArcC cc zz xx) : ∃ l, Rst.Good l cc := by
  obtain ⟨Φ, τ, op, sd, ot, P⟩ := exists_plnC h
  exact ⟨_, good_of_plnC h P⟩

end IGBlueprint.Lib.N43_5Fin
