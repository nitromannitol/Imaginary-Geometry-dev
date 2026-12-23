import IGBlueprint.Lib.S2_N11_4FrWBack
import IGBlueprint.Lib.S2_N11_4FrWJunk

/-!
# Node 11.4: room after the rear segments near a given one

`rear_local`: a route for ONE crossing `x` gives room, with one `δ`, after all rear segments whose crossing is near `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N11_4R (boxValid)

/-- Disjoint compact sets are apart in the disc coordinate. -/
theorem gap {A B : Set Sph} (hA : IsCompact A) (hB : IsClosed B) (hAh : A ⊆ closure half) (h : Disjoint A B) :
    ∃ m : ℝ, 0 < m ∧ ∀ q ∈ A, ∀ p ∈ closure half, p ∈ B → m < ‖mob I p - mob I q‖ := by
  obtain ⟨ε, hε, h1⟩ := sep hA hAh hB.isOpen_compl (disjoint_left.1 h)
  exact ⟨ε, hε, fun q hq p hp hpB => not_le.1 fun hle => h1 q hq p hp hle hpB⟩

/-- The first positive time of a division. -/
theorem first_time (n : ℕ) {al : ℕ → ℝ} (h : ∀ i < n, 0 ≤ al i) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ ∀ i < n, al i < τ → al i = 0 := by
  induction n with
  | zero => exact ⟨1 / 2, by norm_num, le_rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨τ, h1, h2, h3⟩ := ih fun i hi => h i (by omega)
    by_cases e : al n = 0
    · refine ⟨τ, h1, h2, fun i hi hlt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | rfl
      · exact h3 i k hlt
      · exact e
    · have hp : 0 < al n := lt_of_le_of_ne (h n (by omega)) (Ne.symm e)
      refine ⟨min τ (al n), lt_min h1 hp, (min_le_left _ _).trans h2, fun i hi hlt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | rfl
      · exact h3 i k (hlt.trans_le (min_le_left _ _))
      · exact (lt_irrefl _ (hlt.trans_le (min_le_right _ _))).elim

/-- An injective path does not come back to its start. -/
theorem leave {β : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 1)) (hi : InjOn β (Icc 0 1)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v ∈ Icc (0:ℝ) 1, ‖β v - β 0‖ < κ → v < τ := by
  have hc : IsCompact (β '' Icc τ 1) := isCompact_Icc.image_of_continuousOn (hβ.mono (Icc_subset_Icc_left hτ.le))
  have hn : β 0 ∈ (β '' Icc τ 1)ᶜ := by
    rintro ⟨u, hu, e⟩
    have := hi ⟨hτ.le.trans hu.1, hu.2⟩ ⟨le_rfl, zero_le_one⟩ e
    linarith [hu.1]
  obtain ⟨κ, hκ, h⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl _ hn
  refine ⟨κ, hκ, fun v hv hlt => not_le.1 fun hle => ?_⟩
  exact h (mem_ball.2 (by rwa [dist_eq_norm])) ⟨v, ⟨hle, hv.2⟩, rfl⟩

/-- The part of the box which a route avoids. -/
def zone (E : EndBox) : Set Sph := E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}

theorem zone_closed {E : EndBox} (hE : E.valid) : IsClosed (zone E) := by
  have h1 : IsClosed {z : ℂ | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2} :=
    (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_im.abs continuous_const)
  exact ((N11_3Fin.frame_compact.inter_right h1).image_of_continuousOn (hE.1.mono inter_subset_left)).isClosed

variable {F : BoxData} {N : ℕ} {H : ℝ}

/-- **Room after the rear segments near a given one.** -/
theorem rear_local (hv : boxValid F N H) (hn : F.small.n = 1) (hp0 : F.small.patch 0 ⊆ zone F.box) {T : Tube}
    {e : End} {δr : ℝ} (hδr : 0 < δr) {x ρ : Curve} (hx : x ∈ F.K) (hR : Route T e F.box δr x ρ)
    {d : ChordData} (hd : d.good) {K₁ : Set Sph} (hcomp : IsComp (halfᶜ ∪ K₁)ᶜ d.region) (hK₁ : IsClosed K₁)
    (hgoal : e.turn (pt 0) = d.f pole) (hρr : ρ.openTrace ⊆ d.region) (hρK : Disjoint ρ.trace K₁)
    (hbx : F.box.F '' rc 0 2 1 ⊆ d.region) (hinj : ∀ v ∈ closure half, ∀ v' ∈ closure half, d.f v ∉ K₁ → d.f v' = d.f v → v' = v)
    {r m M : Side → ℝ} (hword : ∃ p q : Side → ℝ, ∀ s, d.w.atSide s = [(0, p s), (s.sign * m s, q s)] ∧ p s + q s = r s)
    (hm : ∀ s, 0 < m s ∧ m s < M s)
    (hwall : ∀ s : Side, ∀ y : ℝ, M s ≤ y → ∀ u : Curve, F.rear u → d.f (realPt (s.sign * y)) ∉ u.trace) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ k ∈ F.K, x.fd k < η → ∀ u, F.rear u → F.segment u = k →
      ∀ δ, 0 < δ → δ ≤ δ0 → beyondC T d r δ u := by
  have hE := hv.1
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ih : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrh : d.region ⊆ half := hd.2.2
  have hline : ∀ x : ℝ, realPt x ∈ closure half ∧ realPt x ∉ half := fun x =>
    ⟨N2_9.realPt_mem_closure_half x, fun ⟨w, hw, e⟩ => by
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((x : ℂ)).im > 0 from hw)⟩
  have hpole : pole ∈ closure half := by
    have := Ez_mem (ζ := I) I_im_pos.le (x := 1) (by simp)
    rwa [Ez_one] at this
  have hxb := cross_sub hv hx
  have hxh := (cross_half hv hx).trans subset_closure
  -- the route
  have hρ0 : ρ.run 0 = x.run 0 := hR.start
  have hρ1 : ρ.run 1 = d.f pole := hR.finish.trans hgoal
  have hρ0r : ρ.run 0 ∈ d.region := hρ0 ▸ hbx (hxb ⟨0, i0, rfl⟩)
  have hρI : ∀ u ∈ Ico (0:ℝ) 1, ρ.run u ∈ d.region := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · exact hρ0r
    · exact hρr ⟨u, ⟨h, hu.2⟩, rfl⟩
  have hρh : ρ.trace ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.eq_or_lt with rfl | h
    · rw [hρ1]; exact f_closure hd hpole
    · exact subset_closure (hrh (hρI u ⟨hu.1, h⟩))
  have hρc : IsCompact ρ.trace := isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont ρ)
  have hxc : IsCompact x.trace := isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont x)
  set β := dpath ρ with hβ
  have hβc : ContinuousOn β (Icc 0 1) := dpath_cont hρh
  have hβi : InjOn β (Icc 0 1) := dpath_inj hρh hR.simple
  have hZc := zone_closed hE
  have hρZ : Disjoint ρ.trace (zone F.box) := by
    have := hR.out.2
    rwa [N14_1.trace_rev_eq] at this
  obtain ⟨m1, hm1, G1⟩ := gap hρc (hZc.union hK₁) hρh (disjoint_union_right.2 ⟨hρZ, hρK⟩)
  have hro : IsOpen d.region := by
    have := isOpen_image_uniform hd.2.1 hd.2.2 (Subset.refl half) N17_2Far.isOpen_half
    exact this
  obtain ⟨m2, hm2, G2⟩ := balls (A := {ρ.run 0}) isCompact_singleton hro hrh (singleton_subset_iff.2 hρ0r)
  replace G2 : ball (β 0) m2 ⊆ mob I '' d.region := G2 _ rfl
  have hoffx : ∀ u ∈ Ioc (0:ℝ) 1, ρ.run u ∉ x.trace := fun u hu h => by
    have h1 : ρ.run u = x.start := hR.off ⟨⟨u, Ioc_subset_Icc_self hu, rfl⟩, h⟩
    exact hu.1.ne (hR.simple i0 (Ioc_subset_Icc_self hu) (hρ0.trans h1.symm))
  obtain ⟨c, hc, G3⟩ := balls (A := {ρ.run (1 / 2)}) (O := d.region \ (zone F.box ∪ x.trace)) isCompact_singleton
    (hro.sdiff (hZc.union hxc.isClosed)) (diff_subset.trans hrh) (singleton_subset_iff.2
      ⟨hρI _ ⟨by norm_num, by norm_num⟩, fun h => h.elim (disjoint_left.1 hρZ ⟨_, ih, rfl⟩) (hoffx _ ⟨by norm_num, by norm_num⟩)⟩)
  replace G3 : ball (β (1 / 2)) c ⊆ mob I '' (d.region \ (zone F.box ∪ x.trace)) := G3 _ rfl
  have G3' : ∀ p ∈ closure half, p ∈ zone F.box ∪ x.trace → c ≤ ‖mob I p - β (1 / 2)‖ := fun p hp hpz => by
    by_contra hcon
    obtain ⟨p', hp', e'⟩ := G3 (mem_ball.2 (by rw [dist_eq_norm]; exact not_le.1 hcon))
    have e2 := dsc_inj (subset_closure (hrh hp'.1)) hp e'
    exact hp'.2 (e2 ▸ hpz)
  have hgi : ∀ v ∈ closure half, d.f v = d.f pole → v = pole := fun v hvc h =>
    hinj pole hpole v hvc (fun hk => disjoint_left.1 hρK ⟨1, i1, hρ1⟩ hk) h
  obtain ⟨m3, hm3, G4⟩ : ∃ m3 : ℝ, 0 < m3 ∧ ∀ s : Side, m3 ≤ ‖β 1 - mob I (d.f (realPt (s.sign * M s)))‖ := by
    have hne : ∀ s : Side, 0 < ‖β 1 - mob I (d.f (realPt (s.sign * M s)))‖ := fun s => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have h1 : β 1 = mob I (d.f pole) := congrArg (mob I) hρ1
      have h2 := dsc_inj (f_closure hd hpole) (f_closure hd (hline _).1) (h1.symm.trans h)
      exact OnePoint.coe_ne_infty _ (hgi _ (hline _).1 h2.symm)
    refine ⟨min ‖β 1 - mob I (d.f (realPt (Side.left.sign * M .left)))‖ ‖β 1 - mob I (d.f (realPt (Side.right.sign * M .right)))‖,
      lt_min (hne _) (hne _), fun s => ?_⟩
    cases s
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨al, hal, hpat⟩ := hR.room
  obtain ⟨e1, he1, U1⟩ := ez_unif hδr
  have hal01 := div_mem hal
  -- the numbers
  set ε := min (m2 / 4) (min (m3 / 2) (e1 / 2)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ε1 : ε ≤ m2 / 4 := min_le_left _ _
  have ε2 : ε ≤ m3 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ε3 : ε ≤ e1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ε' := min (ε / 2) (min (1 / 2) (c / 6)) with hε'
  have hε'0 : 0 < ε' := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have a1 : ε' ≤ ε / 2 := min_le_left _ _
  have a2 : ε' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : ε' ≤ c / 6 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ0, hρ0', hmod⟩ := N74_1Mod.arc_modulus' (K_compact hv.2.2.2.2.2.2.1) (fun A hA => (hv.2.2.2.2.2.2.2.1 A hA).1)
    (show (0:ℝ) < ε' / 72 by positivity)
  obtain ⟨ℓ1, hℓ1, L1⟩ := ez_unif hρ0'
  have hBc : IsCompact (F.box.F '' rc 0 2 1) :=
    (rc_compact _ _ _).image_of_continuousOn (hE.1.mono (rc_frame (by norm_num) (by norm_num) (by norm_num)))
  have hBh := hbx.trans hrh
  obtain ⟨m0, hm0, G5⟩ : ∃ m0 : ℝ, 0 < m0 ∧ ∀ p ∈ F.box.F '' rc 0 2 1, ‖mob I p‖ + m0 ≤ 1 := by
    obtain ⟨p, hp, hmax⟩ := hBc.exists_isMaxOn ⟨_, hxb ⟨0, i0, rfl⟩⟩
      ((dsc_cont.mono (hBh.trans subset_closure)).norm)
    refine ⟨1 - ‖mob I p‖, sub_pos.2 (dsc_lt (hBh hp)), fun q hq => ?_⟩
    have : ‖mob I q‖ ≤ ‖mob I p‖ := hmax hq
    linarith
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := first_time T.n fun i hi => (hal01 i hi.le).1
  obtain ⟨κ', hκ', G6⟩ := leave hβc hβi hτ
  set κ := min (κ' / 2) (min (m1 / 4) (min (m2 / 8) (e1 / 4))) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have b1 : κ ≤ κ' / 2 := min_le_left _ _
  have b2 : κ ≤ m1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have b3 : κ ≤ m2 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : κ ≤ e1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨κ₁, hκ₁, hκ₁κ, G7⟩ := tip_scale hv hκ0
  obtain ⟨s₁, hs0, hs1, hsβ⟩ : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧ ‖β s₁ - β 0‖ < κ₁ / 2 := by
    obtain ⟨σ, hσ, h⟩ := Metric.continuousWithinAt_iff.1 (hβc 0 i0) (κ₁ / 2) (by positivity)
    have h1 : 0 < min (σ / 2) 1 := lt_min (by positivity) one_pos
    refine ⟨min (σ / 2) 1, h1, min_le_right _ _, ?_⟩
    have := h (x := min (σ / 2) 1) ⟨h1.le, min_le_right _ _⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos h1]
      linarith [min_le_left (σ / 2) 1])
    rwa [dist_eq_norm] at this
  obtain ⟨g, hg, G8⟩ := gap (A := ρ.run '' Icc s₁ 1) (B := x.trace)
    (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont ρ).mono (Icc_subset_Icc_left hs0.le))) hxc.isClosed
    (by rintro _ ⟨u, hu, rfl⟩; exact hρh ⟨u, ⟨hs0.le.trans hu.1, hu.2⟩, rfl⟩)
    (disjoint_left.2 (by rintro _ ⟨u, hu, rfl⟩; exact hoffx u ⟨hs0.trans_le hu.1, hu.2⟩))
  set ℓ := min (ε' / 6) (min (ℓ1 / 2) (min (1 / 16) (min (m0 / 4) (m1 / 4)))) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity))))
  have c1 : ℓ ≤ ε' / 6 := min_le_left _ _
  have c2 : ℓ ≤ ℓ1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : ℓ ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have c4 : ℓ ≤ m0 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c5 : ℓ ≤ m1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set η := min (κ₁ / 18) (min (c / 18) (g / 18)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have d1 : η ≤ κ₁ / 18 := min_le_left _ _
  have d2 : η ≤ c / 18 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : η ≤ g / 18 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ0, hδ0, HT⟩ := room_of_trail (c₀ := c / 2) (ℓ := ℓ) (ε' := ε') (ε := ε) hℓ0 hε0 (by linarith) (by linarith) a2
    (by linarith) (by linarith)
  have RS : RearSet d T K₁ (zone F.box) β al M (c / 2) ℓ ε' ε κ m1 m2 := by
    refine ⟨hcomp, hK₁, hβc, hβi, fun u hu => ⟨_, hρI u hu, rfl⟩, congrArg (mob I) hρ1,
      fun u hu p hp hpZ => (G1 _ ⟨u, hu, rfl⟩ p hp hpZ).le, G2, fun y hy => ?_, fun p hp hpZ => ?_, hal, ?_, ?_,
      fun s => by linarith [G4 s], hgi, hκ0, by linarith, by linarith, hε0.le⟩
    · exact image_mono diff_subset (G3 (ball_subset_ball (by linarith) hy))
    · linarith [G3' p hp (Or.inl hpZ)]
    · intro i hi u hu z hz hzu
      have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨(hal01 i hi.le).1.trans hu.1, hu.2.trans (hal01 (i + 1) hi).2⟩
      refine hpat i hi (ρ.run u) ?_ ⟨?_, hz⟩
      · have h1 := N11_3Fin.seg_trace (N11_3Fin.run_cont ρ) (hal01 i hi.le) (hal01 (i + 1) hi)
        have h2 : (ρ.part (al i) (al (i + 1))).trace = ρ.run '' uIcc (al i) (al (i + 1)) := h1
        rw [h2, uIcc_of_le (hu.1.trans hu.2)]
        exact mem_image_of_mem _ hu
      · exact U1 _ (hρh ⟨u, hu1, rfl⟩) z hz (by rw [norm_sub_rev]; exact hzu.trans (by linarith))
    · intro v hvI hvb
      rw [mem_ball, dist_eq_norm] at hvb
      have h1 := G6 v hvI (hvb.trans_le (by linarith))
      exact ⟨h1.trans_le hτ1, fun i hi hiv => hτ2 i hi (hiv.trans_lt h1)⟩
  refine ⟨η, hη0, δ0, hδ0, fun k hk hxk u hu huk δ hδ hδδ st t hst hsl hc => ?_⟩
  obtain ⟨n1, n2⟩ := curve_near hxk
  obtain ⟨t1, t2, t3⟩ := rear_split hE hn hu
  rw [huk] at t1 t2 t3
  have hkh := (cross_half hv hk).trans subset_closure
  have hkb := cross_sub hv hk
  have hnear : ‖dpath k 0 - β 0‖ < κ₁ / 2 := by
    have h1 : ‖dpath k 0 - β 0‖ ≤ 9 * sdist (k.run 0) (ρ.run 0) := dsc_lip (hkh ⟨0, i0, rfl⟩) (hρh ⟨0, i0, rfl⟩)
    have h2 : sdist (k.run 0) (ρ.run 0) < η := by rw [hρ0, CurveBorel.sdist_comm]; exact n1
    linarith
  have hclose : ∀ p ∈ k.trace, ∃ q ∈ x.trace, ‖mob I p - mob I q‖ < 9 * η := fun p hp => by
    obtain ⟨q, hq, h1⟩ := n2 p hp
    refine ⟨q, hq, (dsc_lip (hkh hp) (hxh hq)).trans_lt ?_⟩
    rw [CurveBorel.sdist_comm]
    linarith
  obtain ⟨s, hs, h1, h2⟩ := G7 k hk
  have hkst : k.start ∈ d.region := hbx (hkb ⟨0, i0, rfl⟩)
  have hkK : k.start ∉ K₁ := fun h => by
    obtain ⟨z, hz, e'⟩ := hcomp
    have h1 : k.start ∈ (halfᶜ ∪ K₁)ᶜ := connectedComponentIn_subset _ _ (e' ▸ hkst)
    exact h1 (Or.inr h)
  obtain ⟨lam, HTr⟩ := rear_trail (k := k) RS hd (by positivity) hsl hst hword hm (hc ▸ t2)
    (hc ▸ t1.trans (union_subset_union_right _ hp0)) (hc ▸ t3) (hv.2.2.2.2.2.2.2.1 k hk).1 hkh
    (fun v hvc e2 v' hvc' e3 => hinj v' hvc' v hvc (e3 ▸ hkK) (e2.trans e3.symm))
    (fun σ y hy h => hwall σ y hy u hu (by
      rw [← hc, cut_trace hd hsl]
      exact mem_image_of_mem _ h))
    (hmod k hk) L1 (fun p hp => G5 p (hkb hp)) hℓ0 (by linarith) c2 c3 (by linarith) hκ₁ hκ₁κ hs h1 h2 hs0 hs1
    (by
      rw [mem_ball, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (β s₁) (β 0) (dpath k 0)
      rw [norm_sub_rev (β 0)] at this
      linarith)
    (by linarith) (fun w hw p hp e2 => by
      obtain ⟨q, hq, h3⟩ := hclose p hp
      have h4 := G8 _ ⟨w, hw, rfl⟩ q (hxh hq) hq
      rw [norm_sub_rev, e2] at h3
      have h5 : ‖mob I q - mob I (ρ.run w)‖ < 9 * η := h3
      linarith)
    (fun p hp => by
      obtain ⟨q, hq, h3⟩ := hclose p hp
      have h4 := G3' q (hxh hq) (Or.inr hq)
      have := norm_sub_le_norm_sub_add_norm_sub (mob I q) (mob I p) (β (1 / 2))
      rw [norm_sub_rev (mob I q) (mob I p)] at this
      linarith)
  exact HT δ hδ hδδ T d r st t m M lam al HTr

end IGBlueprint.Lib.N11_4FrW
