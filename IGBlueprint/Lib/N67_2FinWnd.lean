import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N31_7FinWind
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 67.2: the winding of a loop closed below the real line

`loop_winds`: two curves with the same ends run from a time on in the closed lower half-plane. Cut them there and join the ends by a curve of the closed lower
half-plane. About a point of the upper half-plane the loop turns as the first curve and the reversed second one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ArcTurn (CTurns cturns_join cturns_rev cturns_ofRaw)

local notation "I" => unitInterval

theorem exists_arg {γ : ℝ → ℂ} (hc : ContinuousOn γ I) {v : ℂ} (h : ∀ t ∈ I, γ t ≠ v) : ∃ a : ℝ → ℝ, ContinuousOn a I ∧ ∀ t ∈ I, ArgOf (a t) (γ t - v) := by
  let P : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hP : ∀ t, P t ∈ I := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  obtain ⟨L, hL, he⟩ := N23_1.exists_logLift (f := fun t => γ (P t) - v) ((hc.comp_continuous hPc hP).sub continuous_const) fun t => sub_ne_zero.2 (h _ (hP t))
  refine ⟨fun t => (L t).im, (Complex.continuous_im.comp hL).continuousOn, fun t ht => ?_⟩
  have h2 := N31_7Fin.argOf_im (he t)
  rwa [show P t = t from congrArg Subtype.val (projIcc_of_mem zero_le_one ht)] at h2

theorem incr_eq {ζ : ℝ → ℂ} {a b : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (ha : ContinuousOn a (Icc p q)) (hb : ContinuousOn b (Icc p q))
    (hA : ∀ t ∈ Icc p q, ArgOf (a t) (ζ t)) (hB : ∀ t ∈ Icc p q, ArgOf (b t) (ζ t)) : a q - a p = b q - b p := by
  have hm : ∀ t : I, p + (q - p) * t ∈ Icc p q := fun t => ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  have hc : Continuous fun t : I => p + (q - p) * (t : ℝ) := by fun_prop
  have h := WindSwap.lift_incr_eq (ζ := fun t : I => ζ (p + (q - p) * t)) (a := fun t => a (p + (q - p) * t)) (b := fun t => b (p + (q - p) * t))
    (ha.comp_continuous hc hm) (hb.comp_continuous hc hm) (fun t => hA _ (hm t)) fun t => hB _ (hm t)
  simpa using h

theorem finish_ofFun {G : ℝ → Sph} (hG : ContinuousOn G I) : (Curve.ofFun G).finish = G 1 := by
  let p : RawCurve := ⟨fun t => G t, continuousOn_iff_continuous_domRestrict.1 hG⟩
  rw [N17_2Chart.ofFun_eq (p := p) fun _ => rfl, N4_3Rep.finish_ofRaw]; rfl

theorem argOf_arg {w : ℂ} (h : w ≠ 0) : ArgOf w.arg w := ⟨h, (Complex.norm_mul_exp_arg_mul_I w).symm⟩

theorem cturns_run {c : Curve} {v : ℂ} {a : ℝ → ℝ} (hp : pole ∉ c.trace) (ha : ContinuousOn a I) (hA : ∀ t ∈ I, ArgOf (a t) (value (c.run t) - v)) :
    CTurns c v (a 1 - a 0) := by
  have hr : ∀ t : I, c.run t = c.rep t := N1_2.run_eq_rep c
  refine ⟨fun t e => hp ⟨t, t.2, (hr t).trans e⟩, fun t => a t, continuousOn_iff_continuous_domRestrict.1 ha, fun t => ?_, rfl⟩
  rw [← hr]; exact hA t t.2

theorem cturns_ofFun {G : ℝ → Sph} {v : ℂ} {a : ℝ → ℝ} (hG : ContinuousOn G I) (hp : ∀ t ∈ I, G t ≠ pole) (ha : ContinuousOn a I)
    (hA : ∀ t ∈ I, ArgOf (a t) (value (G t) - v)) : CTurns (Curve.ofFun G) v (a 1 - a 0) := by
  let p : RawCurve := ⟨fun t => G t, continuousOn_iff_continuous_domRestrict.1 hG⟩
  rw [N17_2Chart.ofFun_eq (p := p) fun _ => rfl, cturns_ofRaw]
  exact ⟨fun t => hp t t.2, fun t => a t, continuousOn_iff_continuous_domRestrict.1 ha, fun t => hA t t.2, rfl⟩

/-- **The loop closed below the real line.** -/
theorem loop_winds {Z : BankPair} {F : SphereMap} {z : ℂ} (hF : ContinuousOn F Z.rim) (hz : z ∈ H) (hp : pole ∉ F '' Z.rim) (hzr : pt z ∉ F '' Z.rim)
    (h0 : F (Z .right).start = F (Z .left).start) (h1 : F (Z .right).finish = F (Z .left).finish) {τ : Side → ℝ} (hτ : ∀ s, τ s ∈ Ioo (0 : ℝ) 1)
    (hlow : ∀ s, ∀ t ∈ Icc (τ s) 1, (value (F ((Z s).run t))).im ≤ 0) {E : Curve} (e0 : E.start = F ((Z .right).run (τ .right)))
    (e1 : E.finish = F ((Z .left).run (τ .left))) (hE : E.trace ⊆ halfᶜ) (hEp : pole ∉ E.trace) {m : ℤ}
    (hm : ∀ a : Side → ℝ → ℝ, (∀ s, ContinuousOn (a s) I ∧ ∀ t ∈ I, ArgOf (a s t) (value (F ((Z s).run t)) - z)) →
      a .right 1 - a .right 0 - (a .left 1 - a .left 0) = m * fullTurn) :
    (((((Z .right).part 0 (τ .right)).map F).join E).join (((Z .left).part 0 (τ .left)).map F).rev).winds z m := by
  have hzi : 0 < z.im := hz
  have hsub : ∀ s, (Z s).trace ⊆ Z.rim := fun s x hx => by cases s <;> [exact Or.inl hx; exact Or.inr hx]
  have hmem : ∀ s, ∀ t ∈ I, (Z s).run t ∈ Z.rim := fun s t ht => hsub s ⟨t, ht, rfl⟩
  have hFs : ∀ s, ContinuousOn F (Z s).trace := fun s => hF.mono (hsub s)
  have hFr : ∀ s, ContinuousOn (fun t => F ((Z s).run t)) I := fun s =>
    (hFs s).comp (N17_2Window.continuous_run _).continuousOn fun t ht => ⟨t, ht, rfl⟩
  have hne : ∀ s, ∀ t ∈ I, F ((Z s).run t) ≠ pole := fun s t ht e => hp ⟨_, hmem s t ht, e⟩
  have hval : ∀ {x : Sph}, x ≠ pole → pt (value x) = x := fun {x} hx => by
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe y => rfl
  have hvc : ∀ s, ContinuousOn (fun t => value (F ((Z s).run t))) I := fun s t ht =>
    (WindSwap.continuousAt_value (hne s t ht)).comp_continuousWithinAt (f := fun t => F ((Z s).run t)) (hFr s t ht)
  have hex : ∀ s, ∃ a : ℝ → ℝ, ContinuousOn a I ∧ ∀ t ∈ I, ArgOf (a t) (value (F ((Z s).run t)) - z) := fun s =>
    exists_arg (hvc s) fun t ht e => hzr ⟨_, hmem s t ht, by rw [← hval (hne s t ht), e]⟩
  choose a ha hA using hex
  have hkey := hm a fun s => ⟨ha s, hA s⟩
  -- the argument below the real line
  have hlo : ∀ {ζ : ℂ}, ζ.im ≤ 0 → (ζ - z).im < 0 := fun {ζ} h => by rw [Complex.sub_im]; linarith
  have hlo0 : ∀ {ζ : ℂ}, ζ.im ≤ 0 → ζ - z ≠ 0 := fun h e => (hlo h).ne (by rw [e]; rfl)
  have hlc : ∀ {ζ : ℂ}, ζ.im ≤ 0 → ContinuousAt (fun y : ℂ => (y - z).arg) ζ := fun h =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (hlo h).ne))).comp (f := fun y : ℂ => y - z) (by fun_prop)
  have htail : ∀ s, a s 1 - a s (τ s) = (value (F ((Z s).run 1)) - z).arg - (value (F ((Z s).run (τ s))) - z).arg := fun s => by
    have hI : Icc (τ s) 1 ⊆ I := Icc_subset_Icc_left (hτ s).1.le
    exact incr_eq (ζ := fun t => value (F ((Z s).run t)) - z) (b := fun t => (value (F ((Z s).run t)) - z).arg) (hτ s).2.le ((ha s).mono hI)
      (fun t ht => (hlc (hlow s t ht)).comp_continuousWithinAt (f := fun t => value (F ((Z s).run t))) ((hvc s t (hI ht)).mono hI))
      (fun t ht => hA s t (hI ht)) fun t ht => argOf_arg (hlo0 (hlow s t ht))
  -- the arms
  have harm : ∀ s, CTurns (((Z s).part 0 (τ s)).map F) z (a s (τ s) - a s 0) := fun s => by
    have hlin : ∀ t ∈ I, 0 + (τ s - 0) * t ∈ I := fun t ht => by
      have := (hτ s).1; have := (hτ s).2
      constructor <;> nlinarith [ht.1, ht.2]
    have hl : ContinuousOn (fun t => 0 + (τ s - 0) * t) I := by fun_prop
    rw [N60_4Fin.part_map le_rfl (hτ s).1.le (hτ s).2.le (hFs s)]
    have h := cturns_ofFun (G := fun t => F ((Z s).run (0 + (τ s - 0) * t))) (v := z) (a := fun t => a s (0 + (τ s - 0) * t))
      ((hFr s).comp hl hlin) (fun t ht => hne s _ (hlin t ht)) ((ha s).comp hl hlin) fun t ht => hA s _ (hlin t ht)
    simpa using h
  have hst : ∀ s, (((Z s).part 0 (τ s)).map F).start = F (Z s).start ∧ (((Z s).part 0 (τ s)).map F).finish = F ((Z s).run (τ s)) := fun s => by
    have hlin : ∀ t ∈ I, 0 + (τ s - 0) * t ∈ I := fun t ht => by
      have := (hτ s).1; have := (hτ s).2
      constructor <;> nlinarith [ht.1, ht.2]
    have hl : ContinuousOn (fun t => 0 + (τ s - 0) * t) I := by fun_prop
    rw [N60_4Fin.part_map le_rfl (hτ s).1.le (hτ s).2.le (hFs s)]
    have hG : ContinuousOn (fun t => F ((Z s).run (0 + (τ s - 0) * t))) I := (hFr s).comp hl hlin
    refine ⟨(N4_3Rep.start_ofFun hG).trans ?_, (finish_ofFun hG).trans ?_⟩
    · show F ((Z s).run (0 + (τ s - 0) * 0)) = F ((Z s).run 0)
      rw [mul_zero, add_zero]
    · show F ((Z s).run (0 + (τ s - 0) * 1)) = _
      rw [mul_one, sub_zero, zero_add]
  -- the outer curve
  have hEne : ∀ t ∈ I, E.run t ≠ pole := fun t ht e => hEp ⟨t, ht, e⟩
  have hElow : ∀ t ∈ I, (value (E.run t)).im ≤ 0 := fun t ht => by
    by_contra h
    exact hE ⟨t, ht, rfl⟩ ⟨_, not_le.1 h, hval (hEne t ht)⟩
  have hEt : CTurns E z ((value E.finish - z).arg - (value E.start - z).arg) :=
    cturns_run (a := fun t => (value (E.run t) - z).arg) hEp (fun t ht => (hlc (hElow t ht)).comp_continuousWithinAt (f := fun t => value (E.run t))
      (N31_7Fin.continuousOn_value hEp t ht)) fun t ht => argOf_arg (hlo0 (hElow t ht))
  have j1 : (((Z .right).part 0 (τ .right)).map F).finish = E.start := (hst .right).2.trans e0.symm
  have j2 : ((((Z .right).part 0 (τ .right)).map F).join E).finish = (((Z .left).part 0 (τ .left)).map F).rev.start := by
    rw [N31_6.finish_join j1, N31_6.start_rev, e1, (hst .left).2]
  have hT := cturns_join j2 (cturns_join j1 (harm .right) hEt) (cturns_rev (harm .left))
  refine ArcTurn.winds_of_cturns ?_ ?_
  · rw [N31_6.start_join j2, N31_6.start_join j1, N31_6.finish_join j2, N31_6.finish_rev, (hst .right).1, (hst .left).1, h0]
  · have t1 := htail .right
    have t2 := htail .left
    rw [show F ((Z .right).run 1) = F ((Z .left).run 1) from h1] at t1
    rw [e0, e1] at hT
    have e : a .right (τ .right) - a .right 0 + ((value (F ((Z .left).run (τ .left))) - z).arg - (value (F ((Z .right).run (τ .right))) - z).arg) +
        -(a .left (τ .left) - a .left 0) = m * fullTurn := by linarith
    rwa [e] at hT

end IGBlueprint.Lib.N67_2Fin
