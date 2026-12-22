import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4CapAngle

/-! The angle clause of the cut, up to one integer (Node 27.4, H3d).

Every lift of the chart `f` satisfies the angle clause after adding one multiple of `2π`, the same
for all contacts. The integer is zero as soon as the identity holds at one pair. -/

open Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.N27_4HeldCut
open N27_4LandingAngle
open IGBlueprint.Lib.N4_2 (dd)
open QuantumZipper (Hbar)

theorem argOf_shift {x : ℝ} {z : ℂ} (h : ArgOf x z) (n : ℤ) : ArgOf (x + n * (2 * π)) z := by
  refine ⟨h.1, ?_⟩
  have h1 : cis (x + n * (2 * π)) = cis x := by
    unfold cis
    rw [show (((x + n * (2 * π) : ℝ)) : ℂ) * I = (x : ℂ) * I + (n : ℂ) * (2 * π * I) by
      push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1]
  exact h.2

theorem argOf_mul_add {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) :
    ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  have h1 : cis (x + y) = cis x * cis y := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [norm_mul, h1, Complex.ofReal_mul, mul_mul_mul_comm, ← hz.2, ← hw.2]

theorem exists_int_of_argOf {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ m : ℤ, x = y + m * (2 * π) :=
  Circle.exp_eq_exp.1 ((N27_4LandingAngle.exp_eq_unit' hx).trans
    (N27_4LandingAngle.exp_eq_unit' hy).symm)

/-- **H3d.** The angle clause of the cut holds for the given lift of `f` shifted by one integer
multiple of `2π`, and the integer is read off at any pair. -/
theorem cutAngle_shift {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {α a₀ : ℂ → ℝ} {a b : ℝ → ℂ}
    {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ} {A : ℝ → ℝ → ℝ}
    (hc : PocketCut σ Q P f a b X φ s₁ t₀)
    (hPd : DifferentiableOn ℂ P QuantumZipper.H) (hα : Lift QuantumZipper.H P α)
    (hfd : DifferentiableOn ℂ f QuantumZipper.H) (ha₀ : Lift QuantumZipper.H f a₀)
    (hA : liftedSecants (Ico (0 : ℝ) 1) b A) :
    ∃ (n : ℤ) (Lf LP : ℂ × ℂ → ℝ) (M : ℝ × ℝ → ℝ),
      DiagLift (QuantumZipper.H ×ˢ QuantumZipper.H) QuantumZipper.H f a₀ Lf ∧
      (∀ z ∈ QuantumZipper.H, LP (z, z) = α z) ∧
      (∀ u v, t₀ < u → u < v → v < 1 →
        ArgOf (LP (Q.η (φ u), Q.η (φ v))) (dd P (Q.η (φ u)) (Q.η (φ v))) ∧
        ArgOf (M (φ u, φ v)) (Q.η (φ v) - Q.η (φ u)) ∧
        Lf (b u, b v) + A u v + n * (2 * π) = LP (Q.η (φ u), Q.η (φ v)) + M (φ u, φ v)) ∧
      CutAngle Q P f α (fun z => a₀ z + n * (2 * π)) b φ t₀ A ∧
      ContinuousOn LP {p : ℂ × ℂ | p.1 ∈ QuantumZipper.H ∪ Complex.ofReal '' {x | 1 < σ * x} ∧
        p.2 ∈ QuantumZipper.H ∪ Complex.ofReal '' {x | 1 < σ * x} ∧
        (p.1 = p.2 → p.1 ∈ QuantumZipper.H)} ∧
      (∀ p ∈ QuantumZipper.H ×ˢ QuantumZipper.H, ArgOf (LP p) (dd P p.1 p.2)) ∧
      ContinuousOn M {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2} ∧
      (∀ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2},
        ArgOf (M p) (Q.η p.2.toNNReal - Q.η p.1.toNNReal)) ∧
      (∀ r : ℝ, 0 < r → M (0, r) = (Q.η r.toNNReal).arg) := by
  set HH : Set ℂ := QuantumZipper.H with hHH
  have hHo : IsOpen HH := QuantumZipper.isOpen_H
  have hHv : Convex ℝ HH := convex_halfSpace_im_gt 0
  have hHcl : closure HH = Hbar := InteractingSLE.closure_H
  have hsub : HH ⊆ Hbar := QuantumZipper.H_subset_Hbar
  have hI : (I : ℂ) ∈ HH := by
    change (0 : ℝ) < I.im
    simp
  -- the set on which `P` is injective
  set S : Set ℂ := HH ∪ Complex.ofReal '' {x | 1 < σ * x} with hSdef
  have hSH : HH ⊆ S := subset_union_left
  have hSbar : S ⊆ Hbar := by
    rintro z (hz | ⟨x, -, rfl⟩)
    · exact hsub hz
    · change (0 : ℝ) ≤ (x : ℂ).im
      simp
  have hPi : InjOn P S := hc.P_inj
  have hPc : ContinuousOn P S := hc.P_cont.mono hSbar
  -- the pairs on which the divided difference of `P` is continuous
  set T : Set (ℂ × ℂ) := {p | p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 = p.2 → p.1 ∈ HH)} with hTdef
  have hTstar : StarConvex ℝ ((I : ℂ), (I : ℂ)) T := by
    rintro ⟨z, w⟩ ⟨hz, hw, hzw⟩ s t hs ht hst
    rcases hs.eq_or_lt with h0 | h0
    · have ht1 : t = 1 := by linarith
      subst h0
      subst ht1
      simp only [zero_smul, one_smul, zero_add]
      exact ⟨hz, hw, hzw⟩
    · have key : ∀ y : ℂ, y ∈ Hbar → s • I + t • y ∈ HH := by
        intro y hy
        change (0 : ℝ) < (s • I + t • y).im
        have h1 : (s • I + t • y).im = s + t * y.im := by
          simp [Complex.real_smul]
        rw [h1]
        have h2 : (0 : ℝ) ≤ y.im := hy
        have := mul_nonneg ht h2
        linarith
      have h1 := key z (hSbar hz)
      have h2 := key w (hSbar hw)
      exact ⟨hSH h1, hSH h2, fun _ => h1⟩
  have hTI : ((I : ℂ), (I : ℂ)) ∈ T := ⟨hSH hI, hSH hI, fun _ => hI⟩
  have hddc : ContinuousOn (fun p : ℂ × ℂ => dd P p.1 p.2) T := by
    rintro ⟨z, w⟩ ⟨hz, hw, hzw⟩
    by_cases h : z = w
    · have hzH : z ∈ HH := hzw h
      have h1 := N4_2.continuousOn_dd hHo hPd
      exact (h1.continuousAt ((hHo.prod hHo).mem_nhds ⟨hzH, h ▸ hzH⟩)).continuousWithinAt
    · have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => (P p.1 - P p.2) / (p.1 - p.2)) T (z, w) := by
        have h2 : ContinuousWithinAt (fun p : ℂ × ℂ => P p.1) T (z, w) :=
          ContinuousWithinAt.comp (t := S) (g := P) (f := Prod.fst) (hPc z hz)
            continuous_fst.continuousWithinAt fun p hp => hp.1
        have h3 : ContinuousWithinAt (fun p : ℂ × ℂ => P p.2) T (z, w) :=
          ContinuousWithinAt.comp (t := S) (g := P) (f := Prod.snd) (hPc w hw)
            continuous_snd.continuousWithinAt fun p hp => hp.2.1
        exact (h2.sub h3).div (continuous_fst.sub continuous_snd).continuousWithinAt
          (sub_ne_zero.2 h)
      have h4 : ∀ᶠ p in 𝓝[T] (z, w), p.1 ≠ p.2 :=
        nhdsWithin_le_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)
      refine h1.congr_of_eventuallyEq (h4.mono fun p hp => ?_) (dd_of_ne h)
      exact dd_of_ne hp
  have hddn : ∀ p ∈ T, dd P p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw, hzw⟩
    by_cases h : z = w
    · have hzH : z ∈ HH := hzw h
      have h1 := dd_ne_zero (K := ∅) (c := I) hHo hPd (hPi.mono hSH) (fun _ h' => absurd h' id)
      exact h1 (z, w) (Or.inl ⟨hzH, h ▸ hzH⟩)
    · change dd P z w ≠ 0
      rw [dd_of_ne h]
      exact div_ne_zero (sub_ne_zero.2 fun he => h (hPi hz hw he)) (sub_ne_zero.2 h)
  obtain ⟨LP, hLPc, hLPa, hLPI⟩ := exists_lift hTstar hTI hddc hddn (θ := α I)
    (by change ArgOf (α I) (dd P I I); rw [dd_self]; exact hα.2 I hI)
  have hLPd : ∀ z ∈ HH, LP (z, z) = α z := by
    refine N5_3LiftBase.arg_lifts_eqOn hHv.isPreconnected (f := deriv P)
      (a := fun z => LP (z, z)) ?_ hα.1 (fun z hz => ?_) hα.2 hI hLPI
    · exact hLPc.comp (continuousOn_id.prodMk continuousOn_id) fun z hz =>
        ⟨hSH hz, hSH hz, fun _ => hz⟩
    · have := hLPa (z, z) ⟨hSH hz, hSH hz, fun _ => hz⟩
      rwa [show dd P (z, z).1 (z, z).2 = deriv P z from dd_self z] at this
  -- the lift of the secants of `f`
  obtain ⟨Lf, hLf⟩ := exists_diagLift (f := f) (α := a₀) (U := HH) (K := ∅) (C := HH)
    (a := I) (c := I) hHo hHv hI (empty_subset _) (subset_closure hI) ha₀ hfd hc.f_inj
    hfd.continuousOn Subset.rfl (empty_subset _) hI (fun _ h => absurd h id)
  have hPHH : Pairs HH ∅ (I : ℂ) = HH ×ˢ HH := by
    unfold Pairs
    rw [empty_prod, union_empty]
  rw [hPHH] at hLf
  -- the secants of the curve of the cut stage
  have hηc : Continuous Q.η := by
    have h1 := hc.gen.1.2.1
    rw [hc.life] at h1
    simpa only [le_top, setOf_true, continuousOn_univ] using h1
  have hη0 : Q.η 0 = 0 := hc.gen.1.1
  have hηbar : ∀ t : ℝ≥0, Q.η t ∈ Hbar := fun t =>
    hc.gen.2.1 t (by rw [hc.life]; exact le_top)
  have hηinj : Function.Injective Q.η := fun s t hst =>
    hc.simple.1 (by rw [mem_setOf_eq, hc.life]; exact ENNReal.coe_lt_top)
      (by rw [mem_setOf_eq, hc.life]; exact ENNReal.coe_lt_top) hst
  set η' : ℝ → ℂ := fun r => Q.η r.toNNReal with hη'
  have hη'c : Continuous η' := hηc.comp continuous_real_toNNReal
  set Δ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < p.2} with hΔ
  have hΔv : Convex ℝ Δ := by
    have h1 : Δ = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
      ext p
      simp only [hΔ, mem_inter_iff, mem_setOf_eq, sub_neg]
    rw [h1]
    exact (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ Δ := ⟨le_rfl, zero_lt_one⟩
  have hηne : ∀ p ∈ Δ, η' p.2 - η' p.1 ≠ 0 := by
    intro p hp he
    have h1 := hηinj (sub_eq_zero.1 he)
    have h2 : p.1.toNNReal < p.2.toNNReal :=
      (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt hp.1 hp.2)).2 hp.2
    exact h2.ne' h1
  have hηpos : ∀ r : ℝ, 0 < r → η' r ≠ 0 := by
    intro r hr he
    have h1 := hηinj (he.trans hη0.symm)
    exact (Real.toNNReal_pos.2 hr).ne' h1
  have hη'0 : η' 0 = 0 := by
    change Q.η (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hη0
  obtain ⟨M, hMc, hMa, hM01⟩ := exists_lift (hΔv.starConvex h01) h01
    ((hη'c.comp continuous_snd).sub (hη'c.comp continuous_fst)).continuousOn hηne
    (θ := (η' 1).arg)
    (by
      change ArgOf _ (η' 1 - η' 0)
      rw [hη'0, sub_zero]
      exact N6_4.argOf_arg (hηpos 1 one_pos))
  have hM0 : ∀ r : ℝ, 0 < r → M (0, r) = (η' r).arg := by
    have h1 : EqOn (fun r => M (0, r)) (fun r => (η' r).arg) (Ioi 0) := by
      refine N5_3LiftBase.arg_lifts_eqOn isPreconnected_Ioi (f := η') ?_ ?_ (fun r hr => ?_)
        (fun r hr => N6_4.argOf_arg (hηpos r hr)) (z₀ := 1) (mem_Ioi.2 one_pos) hM01
      · exact hMc.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨le_rfl, hr⟩
      · exact continuousOn_arg.comp hη'c.continuousOn fun r hr => ⟨hηbar _, hηpos r hr⟩
      · have := hMa (0, r) ⟨le_rfl, hr⟩
        change ArgOf (M (0, r)) (η' r - η' 0) at this
        rwa [hη'0, sub_zero] at this
    exact fun r hr => h1 hr
  -- times after the cut
  have ht0 : 0 ≤ t₀ := hc.t_mem.1
  have ht1 : t₀ < 1 := hc.t_mem.2
  have hmem : ∀ u, t₀ < u → u < 1 → u ∈ Ioo (0 : ℝ) 1 := fun u h1 h2 =>
    ⟨lt_of_le_of_lt ht0 h1, h2⟩
  have hφpos : ∀ u, t₀ < u → u < 1 → 0 < φ u := by
    intro u h1 h2
    have h3 := hc.φ_mono (left_mem_Ico.2 ht1) ⟨h1.le, h2⟩ h1
    rwa [hc.φ_zero] at h3
  have hηS : ∀ u, t₀ < u → u < 1 → Q.η (φ u) ∈ S := by
    intro u h1 h2
    rcases (show (0 : ℝ) ≤ (Q.η (φ u)).im from hηbar _).eq_or_lt with h3 | h3
    · have h4 := hc.hits _ (hφpos u h1 h2) h3.symm
      exact Or.inr ⟨(Q.η (φ u)).re, h4, Complex.ext (by simp) (by simpa using h3)⟩
    · exact Or.inl h3
  have hφlt : ∀ u v, t₀ < u → u < v → v < 1 → φ u < φ v := fun u v h1 h2 h3 =>
    hc.φ_mono ⟨h1.le, h2.trans h3⟩ ⟨(h1.trans h2).le, h3⟩ h2
  have hηne' : ∀ u v, t₀ < u → u < v → v < 1 → Q.η (φ u) ≠ Q.η (φ v) := fun u v h1 h2 h3 he =>
    (hφlt u v h1 h2 h3).ne (hηinj he)
  -- the set of pairs of times after the cut
  set D : Set (ℝ × ℝ) := {p | t₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < 1} with hD
  have hDv : Convex ℝ D := by
    have h1 : D = ({p : ℝ × ℝ | t₀ < p.1} ∩ {p : ℝ × ℝ | p.1 - p.2 < 0}) ∩
        {p : ℝ × ℝ | p.2 < 1} := by
      ext p
      simp only [hD, mem_inter_iff, mem_setOf_eq, sub_neg, and_assoc]
    rw [h1]
    exact ((convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear t₀).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0)).inter
      (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 1)
  have hbH : ∀ u, t₀ < u → u < 1 → b u ∈ HH := fun u h1 h2 => hc.b_H u (hmem u h1 h2)
  have hfb : ∀ u, t₀ < u → u < 1 → f (b u) = P (Q.η (φ u)) := fun u h1 h2 => hc.φ_eq u ⟨h1, h2⟩
  have hPne : ∀ u v, t₀ < u → u < v → v < 1 → P (Q.η (φ v)) - P (Q.η (φ u)) ≠ 0 :=
    fun u v h1 h2 h3 he => hηne' u v h1 h2 h3
      (hPi (hηS v (h1.trans h2) h3) (hηS u h1 (h2.trans h3)) (sub_eq_zero.1 he)).symm
  have hbne : ∀ u v, t₀ < u → u < v → v < 1 → b u ≠ b v := by
    intro u v h1 h2 h3 he
    apply hPne u v h1 h2 h3
    rw [← hfb v (h1.trans h2) h3, ← hfb u h1 (h2.trans h3), he, sub_self]
  have hbc : ContinuousOn (fun p : ℝ × ℝ => (b p.1, b p.2)) D :=
    (hc.b_cont.comp continuous_fst.continuousOn fun p hp =>
        hmem _ hp.1 (hp.2.1.trans hp.2.2)).prodMk
      (hc.b_cont.comp continuous_snd.continuousOn fun p hp => hmem _ (hp.1.trans hp.2.1) hp.2.2)
  have hφc : ContinuousOn (fun u => (φ u : ℝ)) (Ico t₀ 1) :=
    NNReal.continuous_coe.comp_continuousOn hc.φ_cont
  have hφD : ContinuousOn (fun p : ℝ × ℝ => ((φ p.1 : ℝ), (φ p.2 : ℝ))) D :=
    (hφc.comp continuous_fst.continuousOn fun p hp => ⟨hp.1.le, hp.2.1.trans hp.2.2⟩).prodMk
      (hφc.comp continuous_snd.continuousOn fun p hp => ⟨(hp.1.trans hp.2.1).le, hp.2.2⟩)
  have hηD : ContinuousOn (fun p : ℝ × ℝ => (Q.η (φ p.1), Q.η (φ p.2))) D := by
    have h1 : Continuous fun q : ℝ × ℝ => (η' q.1, η' q.2) :=
      (hη'c.comp continuous_fst).prodMk (hη'c.comp continuous_snd)
    refine (h1.comp_continuousOn hφD).congr fun p _ => ?_
    simp only [hη', Function.comp_apply, Real.toNNReal_coe]
  have hφΔ : MapsTo (fun p : ℝ × ℝ => ((φ p.1 : ℝ), (φ p.2 : ℝ))) D Δ := fun p hp =>
    ⟨NNReal.coe_nonneg _, NNReal.coe_lt_coe.2 (hφlt _ _ hp.1 hp.2.1 hp.2.2)⟩
  have hηT : MapsTo (fun p : ℝ × ℝ => (Q.η (φ p.1), Q.η (φ p.2))) D T := fun p hp =>
    ⟨hηS _ hp.1 (hp.2.1.trans hp.2.2), hηS _ (hp.1.trans hp.2.1) hp.2.2,
      fun h => absurd h (hηne' _ _ hp.1 hp.2.1 hp.2.2)⟩
  have hbHH : MapsTo (fun p : ℝ × ℝ => (b p.1, b p.2)) D (HH ×ˢ HH) := fun p hp =>
    ⟨hbH _ hp.1 (hp.2.1.trans hp.2.2), hbH _ (hp.1.trans hp.2.1) hp.2.2⟩
  have hAD : D ⊆ secantDomain (Ico (0 : ℝ) 1) := fun p hp =>
    ⟨Ioo_subset_Ico_self (hmem _ hp.1 (hp.2.1.trans hp.2.2)),
      Ioo_subset_Ico_self (hmem _ (hp.1.trans hp.2.1) hp.2.2), hp.2.1⟩
  -- both sides are arguments of the same secant
  have hargL : ∀ p ∈ D, ArgOf (Lf (b p.1, b p.2) + A p.1 p.2)
      (P (Q.η (φ p.2)) - P (Q.η (φ p.1))) := by
    intro p hp
    have h1 := hLf.arg _ (hbHH hp)
    have h2 := hA.2 p (hAD hp)
    have h3 := argOf_mul_add h1 h2
    have hne := hbne _ _ hp.1 hp.2.1 hp.2.2
    change ArgOf _ (dd f (b p.1) (b p.2) * (b p.2 - b p.1)) at h3
    rw [dd_of_ne' hne, div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm),
      hfb _ (hp.1.trans hp.2.1) hp.2.2, hfb _ hp.1 (hp.2.1.trans hp.2.2)] at h3
    exact h3
  have hargR : ∀ p ∈ D, ArgOf (LP (Q.η (φ p.1), Q.η (φ p.2)) + M (φ p.1, φ p.2))
      (P (Q.η (φ p.2)) - P (Q.η (φ p.1))) := by
    intro p hp
    have h1 := hLPa _ (hηT hp)
    have h2 := hMa _ (hφΔ hp)
    change ArgOf _ (η' (φ p.2 : ℝ) - η' (φ p.1 : ℝ)) at h2
    simp only [hη', Real.toNNReal_coe] at h2
    have h3 := argOf_mul_add h1 h2
    have hne := hηne' _ _ hp.1 hp.2.1 hp.2.2
    change ArgOf _ (dd P (Q.η (φ p.1)) (Q.η (φ p.2)) * (Q.η (φ p.2) - Q.η (φ p.1))) at h3
    rwa [dd_of_ne' hne, div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm)] at h3
  -- the difference is one multiple of `2π`
  set p₀ : ℝ × ℝ := ((2 * t₀ + 1) / 3, (t₀ + 2) / 3) with hp₀
  have hp₀D : p₀ ∈ D := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hp₀] <;> linarith
  obtain ⟨m, hm⟩ := exists_int_of_argOf (hargR p₀ hp₀D) (hargL p₀ hp₀D)
  have hconst : ∀ p ∈ D, Lf (b p.1, b p.2) + A p.1 p.2 + m * (2 * π) =
      LP (Q.η (φ p.1), Q.η (φ p.2)) + M (φ p.1, φ p.2) := by
    have h1 : EqOn (fun p : ℝ × ℝ => Lf (b p.1, b p.2) + A p.1 p.2 + m * (2 * π))
        (fun p => LP (Q.η (φ p.1), Q.η (φ p.2)) + M (φ p.1, φ p.2)) D := by
      refine N5_3LiftBase.arg_lifts_eqOn hDv.isPreconnected
        (f := fun p => P (Q.η (φ p.2)) - P (Q.η (φ p.1))) ?_ ?_
        (fun p hp => argOf_shift (hargL p hp) m) hargR hp₀D hm.symm
      · exact ((hLf.cont.comp hbc hbHH).add (hA.1.mono hAD)).add continuousOn_const
      · exact (hLPc.comp hηD hηT).add (hMc.comp hφD hφΔ)
    exact fun p hp => h1 hp
  have hLf' : DiagLift (HH ×ˢ HH) HH f (fun z => a₀ z + m * (2 * π))
      (fun p => Lf p + m * (2 * π)) :=
    { cont := hLf.cont.add continuousOn_const
      arg := fun p hp => argOf_shift (hLf.arg p hp) m
      diag := fun z hz => by rw [hLf.diag z hz] }
  refine ⟨m, Lf, LP, M, hLf, hLPd, fun u v h1 h2 h3 => ?_, ⟨fun v hv him => ?_⟩,
    hLPc, fun p hp => hLPa p ⟨hSH hp.1, hSH hp.2, fun _ => hp.1⟩, hMc, hMa, hM0⟩
  · have hp : (u, v) ∈ D := ⟨h1, h2, h3⟩
    refine ⟨hLPa _ (hηT hp), ?_, hconst _ hp⟩
    have h4 := hMa _ (hφΔ hp)
    change ArgOf _ (η' (φ v : ℝ) - η' (φ u : ℝ)) at h4
    simpa only [hη', Real.toNNReal_coe] using h4
  · set c : ℂ := Q.η (φ v) with hcdef
    have hvS : c ∈ S := hηS v hv.1 hv.2
    set K : Set ℂ := {z | z ∈ Hbar ∧ P z ≠ P c} with hK
    obtain ⟨Lv, hLv⟩ := exists_diagLift (f := P) (α := α) (U := HH) (K := K) (C := Hbar)
      (a := I) (c := c) hHo hHv hI (fun z hz => hHcl.symm ▸ hz.1) (hHcl.symm ▸ hSbar hvS)
      hα hPd (hPi.mono hSH) hc.P_cont hsub (fun z hz => hz.1) (hSbar hvS) (fun z hz => hz.2)
    have hτ : (0 : ℝ) < φ v := NNReal.coe_pos.2 (hφpos v hv.1 hv.2)
    refine ⟨fun p => Lf p + m * (2 * π), Lv, fun r => M (r, φ v), hLf', hLv, ?_, ?_, ?_, ?_⟩
    · exact hMc.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hr.1, hr.2⟩
    · intro r hr
      have h4 := hMa (r, φ v) ⟨hr.1, hr.2⟩
      change ArgOf _ (η' (φ v : ℝ) - η' r) at h4
      simpa only [hη', Real.toNNReal_coe] using h4
    · change M (0, (φ v : ℝ)) = c.arg
      rw [hM0 _ hτ]
      simp only [hη', Real.toNNReal_coe, hcdef]
    · intro u hu
      have hp : (u, v) ∈ D := ⟨hu.1, hu.2, hv.2⟩
      -- the two lifts of the secants of `P` agree on the pairs with the contact
      set K' : Set ℂ := S \ {c} with hK'
      have hW : Pairs HH K' c ⊆ Pairs HH K c := union_subset_union_right _
        (prod_mono (fun z hz => ⟨hSbar hz.1, fun he => hz.2 (hPi hz.1 hvS he)⟩) Subset.rfl)
      have hWT : Pairs HH K' c ⊆ T := by
        rintro ⟨z, w⟩ (⟨hz, hw⟩ | ⟨hz, hw⟩)
        · exact ⟨hSH hz, hSH hw, fun _ => hz⟩
        · have hwc : w = c := hw
          subst hwc
          exact ⟨hz.1, hvS, fun h => absurd h hz.2⟩
      have hWc : IsPreconnected (Pairs HH K' c) :=
        ((starConvex_pairs hHo hHv hI (fun z hz => hHcl.symm ▸ hSbar hz.1)
          (hHcl.symm ▸ hSbar hvS)).isPathConnected (Or.inl ⟨hI, hI⟩)).isConnected.isPreconnected
      have heq : EqOn Lv LP (Pairs HH K' c) := by
        refine N5_3LiftBase.arg_lifts_eqOn hWc (f := fun p => dd P p.1 p.2) (hLv.cont.mono hW)
          (hLPc.mono hWT) (fun p hp' => hLv.arg p (hW hp')) (fun p hp' => hLPa p (hWT hp'))
          (z₀ := (I, I)) (Or.inl ⟨hI, hI⟩) ?_
        rw [hLv.diag I hI, hLPd I hI]
      have hmemW : (Q.η (φ u), c) ∈ Pairs HH K' c :=
        Or.inr ⟨⟨hηS u hu.1 (hu.2.trans hv.2), hηne' u v hu.1 hu.2 hv.2⟩, rfl⟩
      change Lf (b u, b v) + m * (2 * π) + A u v = Lv (Q.η (φ u), c) + M (φ u, φ v)
      rw [heq hmemW]
      have h5 := hconst _ hp
      change Lf (b u, b v) + A u v + m * (2 * π) = LP (Q.η (φ u), c) + M (φ u, φ v) at h5
      linarith

end IGBlueprint.Lib.N27_4
