import IGBlueprint.Lib.N69_2FinOrdC
import IGBlueprint.Lib.N69_2FinUnf

/-!
# Node 69.2: the stem and its translate visit their common points in the same order

`stem_log`: the logarithm of the stem (the proof of `StemGood.exists_log`, which does not use the clauses `lap` and `order`).
**`stem_order`**: the clause `StemGood.order`, for a ray which does not cross its past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

variable {u : ℂ} {a : Arrival} {S : Curve}

theorem stem_log (hu : u ∈ H) (hs : S.Simple) (h0S : S.start = pt 0) (hcS : ContinuousOn (coverDisk u) S.trace) (him : S.map (coverOut u) = a.stem)
    (hsd : a.z = -u⁻¹) (hsl : Slit a.stem a.z a.x a.port a.seam) : ∃ T, LogLift a.z a.stem T ∧ S = Curve.ofFun (lm T 0) := by
  have hue : -a.z⁻¹ = u := by rw [hsd, inv_neg, inv_inv, neg_neg]
  have h0 : ∀ t ∈ Ioc (0:ℝ) 1, S.run t ≠ pt 0 := fun t ht h => by
    have h1 := hs ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans h0S.symm)
    exact ht.1.ne' h1
  have hg : ContinuousOn (fun t => coverOut u (S.run t)) (Icc 0 1) := by
    have h1 : ContinuousOn (coverOut u) S.trace :=
      (N17_2Rev.continuous_exchange.comp (continuous_diskToHalf u hu)).comp_continuousOn hcS
    exact h1.comp (continuous_run S).continuousOn fun t ht => ⟨t, ht, rfl⟩
  have hA : a.stem = Curve.ofFun fun t => coverOut u (S.run t) := him.symm
  have hz : coverOut u (S.run 0) = pt a.z := by
    rw [show S.run 0 = pt 0 from h0S, hsd]
    have := cover_zero (z := a.z) hsl.seed
    rw [hue, hsd] at this; exact this
  have hc : ContinuousOn (fun t => lg (S.run t)) (Ioc 0 1) := fun t ht =>
    (ContinuousAt.comp (f := S.run) (lg_cont (h0 t ht)) (continuous_run S).continuousAt).continuousWithinAt
  have hi : InjOn (fun t => lg (S.run t)) (Ioc 0 1) := fun t ht t' ht' h => by
    have h1 := congrArg up (show lg (S.run t) = lg (S.run t') from h)
    rw [up_lg (h0 t ht), up_lg (h0 t' ht')] at h1
    exact hs ⟨ht.1.le, ht.2⟩ ⟨ht'.1.le, ht'.2⟩ h1
  have he : ∀ t ∈ Ioc (0:ℝ) 1, Complex.exp (lg (S.run t)) = bb a.z (coverOut u (S.run t)) := fun t ht => by
    rw [exp_lg, hsd, bb_cover hu (h0 t ht)]
  obtain ⟨T, hT⟩ := logLift_of hg hz hc hi he
  rw [← hA] at hT
  obtain ⟨ψ, hψ⟩ := exists_clocked hg
  have hpos : ∀ t ∈ Ioc (0:ℝ) 1, ψ t ∈ Ioc (0:ℝ) 1 := fun t ht => by
    refine ⟨lt_of_le_of_ne (hψ.maps ⟨ht.1.le, ht.2⟩).1 fun h => ?_, (hψ.maps ⟨ht.1.le, ht.2⟩).2⟩
    have h1 := hψ.run t ⟨ht.1.le, ht.2⟩
    rw [← h, ← hA] at h1
    have h2 : a.stem.run 0 = pt a.z := hsl.start
    rw [h2] at h1
    have h3 := he t ht
    rw [← h1, bb_seed] at h3
    exact Complex.exp_ne_zero _ h3
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, a.stem.run (ψ t) = coverOut u (S.run t) := fun t ht => by rw [hA]; exact hψ.run t ht
  obtain ⟨n, hn⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq (isPreconnected_Ioc (a := (0:ℝ)) (b := 1))
    (f₁ := fun t => lg (S.run t)) (f₂ := fun t => T (ψ t)) hc
    (hT.cont.comp (hψ.cont.mono Ioc_subset_Icc_self) hpos) fun t ht => by
      rw [he t ht, hT.exp _ (hpos t ht), hrun t ⟨ht.1.le, ht.2⟩]
  let T' : ℝ → ℂ := fun s => T s + n * (2 * π * Complex.I)
  have hT' : LogLift a.z a.stem T' := ⟨hT.cont.add continuousOn_const, fun s hs t ht h => hT.inj hs ht (add_right_cancel h),
    fun s hs => (exp_sheet (T s) n).trans (hT.exp s hs)⟩
  refine ⟨T', hT', ?_⟩
  rw [← ofFun_run S]
  refine ofFun_reparam (lm_cont hsl hT' 0) hψ.toClk fun t ht => ?_
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, hψ.zero, lm_zero]; exact h0S.symm
  · rw [lm_pos 0 (hpos t ⟨h, ht.2⟩).1]
    have h1 := hn t ⟨h, ht.2⟩
    show up (T (ψ t) + n * (2 * π * Complex.I) + ((0:ℤ):ℂ) * (2 * π * Complex.I)) = _
    rw [← h1, Int.cast_zero, zero_mul, add_zero, up_lg (h0 t ⟨h, ht.2⟩)]

theorem stem_order (hu : u ∈ H) (hs : S.Simple) (h0S : S.start = pt 0) (hcS : ContinuousOn (coverDisk u) S.trace) (him : S.map (coverOut u) = a.stem)
    (hsd : a.z = -u⁻¹) (hsl : Slit a.stem a.z a.x a.port a.seam) (hF : CurveFree a.stem a.z) :
    ∀ x ∈ S.trace ∩ (S.map (coverShift 1)).trace, ∀ y ∈ S.trace ∩ (S.map (coverShift 1)).trace,
      S.precedes x y ↔ (S.map (coverShift 1)).precedes x y := by
  obtain ⟨T, hT, hST⟩ := stem_log hu hs h0S hcS him hsd hsl
  have hS1 : S.map (coverShift 1) = Curve.ofFun (lm T 1) := by rw [hST, lift_shift hsl hT, zero_add]
  have htr : ∀ m, (Curve.ofFun (lm T m)).trace = lm T m '' Icc 0 1 := fun m => by
    obtain ⟨φ, h1, -⟩ := lm_time hsl hT m; exact h1.trace
  have key : ∀ x ∈ S.trace ∩ (S.map (coverShift 1)).trace, ∃ r ∈ Icc (0 : ℝ) 1, ∃ r' ∈ Icc (0 : ℝ) 1, lm T 0 r = x ∧ lm T 1 r' = x ∧
      ((r = 0 ∧ r' = 0) ∨ (0 < r ∧ 0 < r' ∧ T r = T r' + 2 * π * Complex.I)) := fun x hx => by
    rw [hS1, hST, htr, htr] at hx
    obtain ⟨⟨r, hr, h1⟩, r', hr', h2⟩ := hx
    refine ⟨r, hr, r', hr', h1, h2, ?_⟩
    rcases hr.1.eq_or_lt with h3 | h3 <;> rcases hr'.1.eq_or_lt with h4 | h4
    · exact Or.inl ⟨h3.symm, h4.symm⟩
    · rw [← h1, ← h3, lm_zero, lm_pos _ h4] at h2; exact absurd h2 (up_ne _)
    · rw [← h2, ← h4, lm_zero, lm_pos _ h3] at h1; exact absurd h1 (up_ne _)
    · refine Or.inr ⟨h3, h4, ?_⟩
      have h5 := h1.trans h2.symm
      rw [lm_pos _ h3, lm_pos _ h4] at h5
      have := up_inj h5
      push_cast at this; linear_combination this
  intro x hx y hy
  obtain ⟨r, hr, r', hr', e1, e2, h1⟩ := key x hx
  obtain ⟨s, hs', s', hs'', e3, e4, h2⟩ := key y hy
  have k1 : S.precedes x y ↔ r ≤ s := by rw [hST, ← e1, ← e3]; exact lm_prec hsl hT 0 hr hs'
  have k2 : (S.map (coverShift 1)).precedes x y ↔ r' ≤ s' := by rw [hS1, ← e2, ← e4]; exact lm_prec hsl hT 1 hr' hs''
  rw [k1, k2]
  rcases h1 with ⟨rfl, rfl⟩ | ⟨a1, a2, a3⟩
  · exact ⟨fun _ => hs''.1, fun _ => hs'.1⟩
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨b1, b2, b3⟩
    · exact ⟨fun h => absurd h (not_le.2 a1), fun h => absurd h (not_le.2 a2)⟩
    · rw [← not_lt, ← not_lt, turn_order hsl hT hF ⟨b1, hs'.2⟩ ⟨b2, hs''.2⟩ ⟨a1, hr.2⟩ ⟨a2, hr'.2⟩ b3 a3]

end IGBlueprint.Lib.N69_2Fin
