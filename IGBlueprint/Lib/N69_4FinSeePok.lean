import IGBlueprint.Lib.N69_4FinSeeWor
import IGBlueprint.Lib.N47_2FinEdgReg
import IGBlueprint.Lib.N69_1FinGrm

/-!
# Node 69.4, `SeedStep`: a pocket of the extreme line is a chamber of the banks

`Nr Z Θ A T σR σL`: up to the time `T` the right bank is the image under `Θ` of the positive reals, and the left bank is the image of the chord `A`.
**`pocket_fits`**: if a chamber `C` before the time `T` has the image of `1` on its open right edge, then the chart of the pocket of `A` at `1`, followed by
`Θ`, fits to `C`; the pocket has the same times as `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contact_order height_base height_not_base height_abs height_inj left_contacts shore shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf height_infty real_height_lt)
open IGBlueprint.Lib.N69_1Fin (Erl)

variable {Z : BankPair} {Θ : SphereMap} {A : Curve} {T : ℝ} {σR σL : ℝ → ℝ} {C : Chamber} {l e : Side → ℝ} {p : Pocket}

/-- **The two banks near the target in the chart.** -/
structure Nr (Z : BankPair) (Θ : SphereMap) (A : Curve) (T : ℝ) (σR σL : ℝ → ℝ) : Prop where
  T0 : 0 < T
  T1 : T ≤ 1
  mR : StrictMonoOn σR (Icc 0 T)
  zR : σR 0 = 0
  cR : ContinuousOn σR (Icc 0 T)
  rR : ∀ t ∈ Icc 0 T, Θ (realPt (σR t)) = (Z .right).run t
  mL : StrictMonoOn σL (Icc 0 T)
  zL : σL 0 = 0
  cL : ContinuousOn σL (Icc 0 T)
  oL : σL T ≤ 1
  rL : ∀ t ∈ Icc 0 T, Θ (A.run (σL t)) = (Z .left).run t

/-- `Θ` is a chart up to the boundary. -/
structure Up (Θ : SphereMap) : Prop where
  cont : ContinuousOn Θ (closure half)
  inj : InjOn Θ (closure half)
  hol : ∀ z ∈ H, Θ (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord Θ) z

theorem height_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : heightOf (realPt x) < heightOf (realPt y) ↔ x < y := by
  constructor
  · intro h
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with e | e
    · rw [e] at h; exact lt_irrefl _ h
    · exact lt_asymm h (height_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg hy]))
  · intro h; exact height_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])

theorem real_shore {x : ℝ} (hx : 0 ≤ x) : realPt x ∈ shore .right := by
  rcases hx.eq_or_lt with rfl | h
  · rw [N7_3Fin.realPt_zero]; exact N14_1.zero_mem_closure_ray _
  · exact subset_closure ⟨x, by show 0 < 1 * x; rwa [one_mul], rfl⟩

theorem sub_T (E : Erl Z C T l e) (s : Side) {t : ℝ} (ht : t ∈ Icc (l s) (e s)) : t ∈ Icc 0 T := ⟨(E.l0 s).le.trans ht.1, ht.2.trans (E.eT s).le⟩

/-- **The pocket at `1`** has the times of the chamber. -/
theorem pocket_times (hΘ : Up Θ) (hs : ∀ s, (Z s).Simple) (ho : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y)
    (hA : Good A) (N : Nr Z Θ A T σR σL) (E : Erl Z C T l e) (hp : p.ofChord A) (hps : p.side = .right) (hb : realPt 1 ∈ p.base)
    (h1 : ∃ t ∈ Ioo (l .right) (e .right), σR t = 1) :
    p.first = σL (l .left) ∧ p.last = σL (e .left) ∧ p.base = realPt '' Ioo (σR (l .right)) (σR (e .right)) := by
  obtain ⟨hAs, hA0, hA1, hAc⟩ : A.Simple ∧ A.run 0 = pt 0 ∧ A.run 1 = pole ∧ A.trace ⊆ closure half := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2⟩
  have lI : ∀ s, l s ∈ Icc 0 T := fun s => sub_T E s ⟨le_rfl, (E.le s).le⟩
  have eI : ∀ s, e s ∈ Icc 0 T := fun s => sub_T E s ⟨(E.le s).le, le_rfl⟩
  have T0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, N.T0.le⟩
  have TT : T ∈ Icc 0 T := ⟨N.T0.le, le_rfl⟩
  have pR : ∀ t ∈ Icc 0 T, 0 ≤ σR t := fun t ht => by
    have := N.mR.monotoneOn T0 ht ht.1; rwa [N.zR] at this
  have mI : ∀ t ∈ Icc 0 T, σL t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨by have := N.mL.monotoneOn T0 ht ht.1; rwa [N.zL] at this,
    (N.mL.monotoneOn ht TT ht.2).trans N.oL⟩
  have hAt : ∀ v ∈ Icc (0:ℝ) 1, A.run v ∈ closure half := fun v hv => hAc ⟨v, hv, rfl⟩
  have hrc : ∀ x : ℝ, realPt x ∈ closure half := fun x => N9_8.realPt_mem_closure_half x
  set a := σR (l .right) with ha
  set b := σR (e .right) with hb'
  set v₀ := σL (l .left) with hv₀
  set v₁ := σL (e .left) with hv₁
  have a0 : 0 ≤ a := pR _ (lI _)
  have b0 : 0 ≤ b := pR _ (eI _)
  obtain ⟨t₁, ht₁, et₁⟩ := h1
  have ht₁' : t₁ ∈ Icc 0 T := sub_T E .right (Ioo_subset_Icc_self ht₁)
  have a1 : a < 1 := et₁ ▸ N.mR (lI _) ht₁' ht₁.1
  have b1 : 1 < b := et₁ ▸ N.mR ht₁' (eI _) ht₁.2
  -- the ends of the edges
  have r0 : A.run v₀ = realPt a := hΘ.inj (hAt _ (mI _ (lI _))) (hrc _) (by rw [N.rL _ (lI _), N.rR _ (lI _), E.rl, E.rl])
  have r1 : A.run v₁ = realPt b := hΘ.inj (hAt _ (mI _ (eI _))) (hrc _) (by rw [N.rL _ (eI _), N.rR _ (eI _), E.re, E.re])
  have c0 : v₀ ∈ contacts .right A := ⟨mI _ (lI _), by show A.run v₀ ∈ shore .right; rw [r0]; exact real_shore a0⟩
  have c1 : v₁ ∈ contacts .right A := ⟨mI _ (eI _), by show A.run v₁ ∈ shore .right; rw [r1]; exact real_shore b0⟩
  have hord := contact_order (σ := .right) hA
  -- no point of the chord between the ends
  have free : ∀ v ∈ Icc (0:ℝ) 1, ∀ y ∈ Ioo a b, A.run v ≠ realPt y := fun v hv y hy he => by
    have y0 : 0 ≤ y := a0.trans hy.1.le
    have cv : v ∈ contacts .right A := ⟨hv, by show A.run v ∈ shore .right; rw [he]; exact real_shore y0⟩
    have d0 : v₀ < v := (hord.lt_iff_lt c0 cv).1 (by
      show heightOf (A.run v₀) < heightOf (A.run v); rw [r0, he]; exact (height_lt a0 y0).2 hy.1)
    have d1 : v < v₁ := (hord.lt_iff_lt cv c1).1 (by
      show heightOf (A.run v) < heightOf (A.run v₁); rw [r1, he]; exact (height_lt y0 b0).2 hy.2)
    have i1 : Icc (l .left) (e .left) ⊆ Icc 0 T := fun t ht => sub_T E .left ht
    have i2 : Icc (l .right) (e .right) ⊆ Icc 0 T := fun t ht => sub_T E .right ht
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc (E.le .left).le (N.cL.mono i1) ⟨d0.le, d1.le⟩
    obtain ⟨t', ht', et'⟩ := intermediate_value_Icc (E.le .right).le (N.cR.mono i2) ⟨hy.1.le, hy.2.le⟩
    have e1 : (Z .left).run t = (Z .right).run t' := by rw [← N.rL t (i1 ht), ← N.rR t' (i2 ht'), et, et', he]
    have ht2 : t' ∈ Ioo (l .right) (e .right) := by
      refine ⟨ht'.1.lt_of_ne fun h => ?_, ht'.2.lt_of_ne fun h => ?_⟩
      · rw [← h] at et'; exact hy.1.ne et'
      · rw [h] at et'; exact hy.2.ne et'.symm
    have hm : (Z .right).run t' ∈ (Z.across C .right).openTrace := by rw [E.op]; exact mem_image_of_mem _ ht2
    exact N47_2Fin.edge_free hs ho E.disk hm
      ⟨e1 ▸ N47_2Fin.run_mem _ ⟨(i1 ht).1, (i1 ht).2.trans N.T1⟩, N47_2Fin.run_mem _ ⟨(i2 ht').1, (i2 ht').2.trans N.T1⟩⟩
  -- the ends of the pocket
  obtain ⟨hf, hlc⟩ := left_contacts hp hps
  have hB := height_base hA hp hps
  have n0 := height_not_base hp hps c0
  have n1 := height_not_base hp hps c1
  rw [hB, r0] at n0
  rw [hB, r1] at n1
  have h11 : heightOf (realPt 1) ∈ Ioo (heightOf (A.run p.first)) (heightOf (A.run p.last)) := by rw [← hB]; exact mem_image_of_mem _ hb
  have efirst : A.run p.first = realPt a := by
    rcases shore_cases hf.2 with h | ⟨x, hx, h⟩
    · have := h11.1; rw [h, height_infty] at this; exact absurd this (not_lt.2 (real_height_lt 1).le)
    · have hx0 : 0 ≤ x := by have hx' : 0 ≤ 1 * x := hx; rwa [one_mul] at hx'
      rw [h] at h11 n0 ⊢
      have x1 := (height_lt hx0 zero_le_one).1 h11.1
      rcases lt_trichotomy x a with h2 | h2 | h2
      · exact absurd ⟨(height_lt hx0 a0).2 h2, ((height_lt a0 zero_le_one).2 a1).trans h11.2⟩ n0
      · rw [h2]
      · exact absurd h (free _ hf.1 x ⟨h2, x1.trans b1⟩)
  have elast : A.run p.last = realPt b := by
    rcases shore_cases hlc.2 with h | ⟨x, hx, h⟩
    · rw [h, height_infty] at n1
      exact absurd ⟨h11.1.trans ((height_lt zero_le_one b0).2 b1), real_height_lt b⟩ n1
    · have hx0 : 0 ≤ x := by have hx' : 0 ≤ 1 * x := hx; rwa [one_mul] at hx'
      rw [h] at h11 n1 ⊢
      have x1 := (height_lt zero_le_one hx0).1 h11.2
      rcases lt_trichotomy x b with h2 | h2 | h2
      · exact absurd h (free _ hlc.1 x ⟨a1.trans x1, h2⟩)
      · rw [h2]
      · exact absurd ⟨h11.1.trans ((height_lt zero_le_one b0).2 b1), (height_lt b0 hx0).2 h2⟩ n1
  refine ⟨hAs hf.1 (mI _ (lI _)) (efirst.trans r0.symm), hAs hlc.1 (mI _ (eI _)) (elast.trans r1.symm), ?_⟩
  have hsub := N5_3Fin.left_base hp hps
  rw [efirst, elast] at hB
  ext q
  constructor
  · intro hq
    have h2 : heightOf q ∈ Ioo (heightOf (realPt a)) (heightOf (realPt b)) := hB ▸ mem_image_of_mem _ hq
    rcases shore_cases (hsub hq) with rfl | ⟨x, hx, rfl⟩
    · rw [height_infty] at h2; exact absurd h2.2 (not_lt.2 (real_height_lt b).le)
    · have hx0 : 0 ≤ x := by have hx' : 0 ≤ 1 * x := hx; rwa [one_mul] at hx'
      exact ⟨x, ⟨(height_lt a0 hx0).1 h2.1, (height_lt hx0 b0).1 h2.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := a0.trans hx.1.le
    have h2 : heightOf (realPt x) ∈ heightOf '' p.base := by rw [hB]; exact ⟨(height_lt a0 hx0).2 hx.1, (height_lt hx0 b0).2 hx.2⟩
    obtain ⟨q, hq, hq'⟩ := h2
    rwa [← height_inj (hsub hq) (real_shore hx0) hq']

/-- **The chart of the pocket fits to the chamber.** -/
theorem pocket_fits (hΘ : Up Θ) (hs : ∀ s, (Z s).Simple) (ho : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y)
    (hA : Good A) (N : Nr Z Θ A T σR σL) (E : Erl Z C T l e) (hp : p.ofChord A) (hps : p.side = .right) (hb : realPt 1 ∈ p.base)
    (h1 : ∃ t ∈ Ioo (l .right) (e .right), σR t = 1) : Z.fits C (Θ ∘ p.chart) := by
  obtain ⟨e1, e2, e3⟩ := pocket_times hΘ hs ho hA N E hp hps hb h1
  have lI : ∀ s, l s ∈ Icc 0 T := fun s => sub_T E s ⟨le_rfl, (E.le s).le⟩
  have eI : ∀ s, e s ∈ Icc 0 T := fun s => sub_T E s ⟨(E.le s).le, le_rfl⟩
  have hsd : onSphere p.dom ⊆ half := by
    obtain ⟨-, h1, -, h2, -⟩ := N4_5J.pocket_facts hp
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ points p.dom := hz
    rw [← h2] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    exact ⟨_, h1 hw, rfl⟩
  have hstr := hp.2.2.2.2.1
  have h2 := N47_2Fin.strip_after hstr (fun h => N17_2Comp.pole_not_mem_half (hsd h)) (hΘ.cont.mono (closure_mono hsd)) (hΘ.inj.mono (closure_mono hsd))
    fun z hz => by
      obtain ⟨w, hw, e⟩ := hsd hz
      exact hΘ.hol z (OnePoint.coe_injective e ▸ hw)
  rw [e1, e2, N.rL _ (lI _), N.rL _ (eI _), E.rl, E.re] at h2
  obtain ⟨f, hf, hfb⟩ := E.disk.2.2.2
  have key : ∀ (σ : ℝ → ℝ) (s : Side), StrictMonoOn σ (Icc 0 T) → ContinuousOn σ (Icc 0 T) → σ '' Ioo (l s) (e s) = Ioo (σ (l s)) (σ (e s)) := fun σ s hm hc => by
    have hi : Icc (l s) (e s) ⊆ Icc 0 T := fun t ht => sub_T E s ht
    refine Subset.antisymm ?_ (intermediate_value_Ioo (E.le s).le (hc.mono hi))
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hm (lI s) (hi (Ioo_subset_Icc_self ht)) ht.1, hm (hi (Ioo_subset_Icc_self ht)) (eI s) ht.2⟩
  have hbk : ∀ s, bank (Θ ∘ p.chart) s = (Z.across C s).openTrace := fun s => by
    unfold bank
    rw [image_comp, E.op]
    cases s
    · have h3 : p.chart '' Side.left.physicalRay = (p.arc A).openTrace := by
        have := hp.2.2.2.2.2.2.2.1; rw [hps] at this; exact this
      have h4 : (p.arc A).openTrace = A.run '' Ioo p.first p.last := N15_1.openTrace_part' hA.1 hp.1 hp.2.1 hp.2.2.1
      rw [h3, h4, e1, e2, ← key σL .left N.mL N.cL, image_image, image_image]
      exact image_congr fun t ht => N.rL t (sub_T E .left (Ioo_subset_Icc_self ht))
    · have h3 : p.chart '' Side.right.physicalRay = p.base := by unfold Pocket.base bank; rw [hps]
      rw [h3, e3, ← key σR .right N.mR N.cR, image_image, image_image]
      exact image_congr fun t ht => N.rR t (sub_T E .right (Ioo_subset_Icc_self ht))
  have hU := N47_2Fin.region_eq h2 hf fun s => by rw [hbk s, hfb s]
  exact ⟨hU ▸ h2, hbk⟩

end IGBlueprint.Lib.N69_4Fin
