import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N11_4TrimWord
import IGBlueprint.Lib.N11_4TrimWordStep
import IGBlueprint.Lib.N35_3PolePush
import IGBlueprint.Lib.N14_1Cum

/-! # Node 11.4: the alternative word has no mark at a rail point

The weight along a side of the alternative chord is constant round every parameter at which its chart
shows a rail point.  The description of the side (the crossing, then the near window, then points of
the path's chord at a radius which does not go back) is taken as hypotheses. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4W

/-! ### Windows -/

theorem closure_near_subset (e : End) {d d' : ℝ} (h : d' < d) : closure (e.near d) ⊆ e.near d' := by
  have key : closure {p : Sph | low (-d) p} ⊆ {p : Sph | low (-d') p} := by
    have hc : IsClosed (pt '' Metric.closedBall (0 : ℂ) (Real.exp (-d))) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    refine (closure_minimal (fun p hp => ?_) hc).trans ?_
    · rcases hp with rfl | ⟨hp, hl⟩
      · exact ⟨0, Metric.mem_closedBall_self (Real.exp_pos _).le, rfl⟩
      · induction p using OnePoint.rec with
        | infty => exact absurd rfl hp
        | coe w =>
          refine ⟨w, mem_closedBall_zero_iff.2 ?_, rfl⟩
          have hl' : Real.log ‖w‖ < -d := hl
          rcases eq_or_ne w 0 with rfl | hw
          · simpa using (Real.exp_pos (-d)).le
          exact ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)).1 hl').le
    · rintro _ ⟨w, hw, rfl⟩
      rcases eq_or_ne w 0 with rfl | h0
      · exact Or.inl rfl
      refine Or.inr ⟨OnePoint.coe_ne_infty w, ?_⟩
      show Real.log ‖w‖ < -d'
      refine ((Real.log_le_iff_le_exp (norm_pos_iff.2 h0)).2 (mem_closedBall_zero_iff.1 hw)).trans_lt ?_
      linarith
  have hc : Continuous e.turn := by
    cases e
    · exact continuous_id
    · exact N17_2Rev.continuous_exchange
  exact (hc.closure_preimage_subset {p : Sph | low (-d) p}).trans (preimage_mono key)

/-- The windows of the two ends do not meet when their depths add up to something nonnegative. -/
theorem near_disjoint {d d' : ℝ} (hd : 0 ≤ d + d') {e e' : End} (h : e ≠ e') {y : Sph}
    (h1 : y ∈ e.near d) (h2 : y ∈ e'.near d') : False := by
  have key : ∀ a b : ℝ, 0 ≤ a + b → ∀ y : Sph, low (-a) y → low (-b) (exchange y) → False := by
    intro a b hab y h1 h2
    induction y using OnePoint.rec with
    | infty =>
      rcases h1 with h1 | ⟨h1, -⟩
      · exact OnePoint.infty_ne_coe _ h1
      · exact h1 rfl
    | coe w =>
      rcases eq_or_ne w 0 with rfl | hw
      · have e0 : exchange (pt 0) = pole := N35_3.exchange_zero
        change low (-b) (exchange (pt 0)) at h2
        rw [e0] at h2
        rcases h2 with h2 | ⟨h2, -⟩
        · exact OnePoint.infty_ne_coe _ h2
        · exact h2 rfl
      have ew : exchange (pt w) = pt (-w⁻¹) := N35_3.exchange_pt hw
      change low (-b) (exchange (pt w)) at h2
      rw [ew] at h2
      have l1 : Real.log ‖w‖ < -a := by
        rcases h1 with h1 | ⟨-, h1⟩
        · exact absurd (OnePoint.coe_injective h1) hw
        · exact h1
      have l2 : Real.log ‖-w⁻¹‖ < -b := by
        rcases h2 with h2 | ⟨-, h2⟩
        · exact absurd (OnePoint.coe_injective h2) (neg_ne_zero.2 (inv_ne_zero hw))
        · exact h2
      rw [norm_neg, norm_inv, Real.log_inv] at l2
      linarith
  cases e <;> cases e' <;> first
    | exact absurd rfl h
    | exact key d d' hd y h1 h2
    | exact key d' d (by linarith) y h2 h1

/-! ### Step weights -/

/-- A step weight which is constant off finitely many points round `r₁` is constant round `r₁`. -/
theorem cum_eventually (w : Word) (s : Side) (F : Finset ℝ) {c r₁ : ℝ} (hr : 0 < r₁)
    (h : ∀ᶠ r in 𝓝 r₁, r ∉ F → w.cum s r = c) : ∀ᶠ r in 𝓝 r₁, w.cum s r = c := by
  classical
  have H := steps_within (h := fun x => w.cum s x) (w.atSide s) fun x _ => cum_eq_within w s x
  set J := ((w.atSide s).map fun m => |m.1|).toFinset with hJ
  have h' := h.eventually_nhds
  filter_upwards [h', lt_mem_nhds hr] with r hrn hr0
  have h1 : ∀ᶠ t in 𝓝[>] r, t ∉ F → w.cum s t = c := hrn.filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] r, t ∉ F := by
    have : ∀ᶠ t in 𝓝[>] r, t ∈ (↑(F.erase r) : Set ℝ)ᶜ :=
      mem_nhdsWithin_of_mem_nhds ((F.erase r).finite_toSet.isClosed.compl_mem_nhds (by simp))
    filter_upwards [this, self_mem_nhdsWithin] with t ht htr hF
    exact ht (Finset.mem_erase.2 ⟨ne_of_gt htr, hF⟩)
  have h3 : ∀ᶠ t in 𝓝[>] r, ∀ j ∈ J, r < j → t < j := by
    refine (J.finite_toSet.eventually_all).2 fun j _ => ?_
    by_cases hj : r < j
    · have h4 : ∀ᶠ t in 𝓝[>] r, t < j := nhdsWithin_le_nhds (gt_mem_nhds hj)
      exact h4.mono fun t ht _ => ht
    · exact Eventually.of_forall fun t k => absurd k hj
  obtain ⟨t, ⟨⟨t1, t2⟩, t3⟩, t4⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  rw [← t1 t2]
  exact (H.flat r t hr0.le (le_of_lt t4) t3).symm

/-- A step weight is constant round a radius at which it has no mark. -/
theorem cum_const_at (w : Word) (s : Side) {v : ℝ} (hv : 0 < v)
    (h : ∀ m ∈ w.atSide s, |m.1| ≠ v) : ∀ᶠ r in 𝓝 v, w.cum s r = w.cum s v := by
  classical
  have H := steps_within (h := fun x => w.cum s x) (w.atSide s) fun x _ => cum_eq_within w s x
  set J := ((w.atSide s).map fun m => |m.1|).toFinset with hJ
  have vJ : v ∉ J := by
    intro hm
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
    exact h m hm e
  have h3 : ∀ᶠ t in 𝓝 v, ∀ j ∈ J, (v < j → t < j) ∧ (j < v → j < t) := by
    refine (J.finite_toSet.eventually_all).2 fun j _ => ?_
    by_cases hj : v < j
    · exact (gt_mem_nhds hj).mono fun t ht => ⟨fun _ => ht, fun k => absurd k (not_lt.2 hj.le)⟩
    by_cases hj' : j < v
    · exact (lt_mem_nhds hj').mono fun t ht => ⟨fun k => absurd k hj, fun _ => ht⟩
    · exact Eventually.of_forall fun t => ⟨fun k => absurd k hj, fun k => absurd k hj'⟩
  filter_upwards [h3, lt_mem_nhds hv] with t ht t0
  rcases le_total v t with hvt | htv
  · exact H.flat v t hv.le hvt fun j hj k => (ht j hj).1 k
  · refine (H.flat t v t0.le htv fun j hj k => ?_).symm
    rcases lt_trichotomy j v with hjv | hjv | hjv
    · exact absurd ((ht j hj).2 hjv) (not_lt.2 k.le)
    · exact absurd (hjv ▸ hj) vJ
    · exact hjv

/-- A function which does not go back on a set, approaching a point from the left in it. -/
theorem tendsto_left_of_monotoneOn {u : ℝ → ℝ} {S : Set ℝ} (hu : MonotoneOn u S) {r₁ : ℝ}
    (hne : (S ∩ Iio r₁).Nonempty) (hbd : BddAbove (u '' (S ∩ Iio r₁))) :
    Tendsto u (𝓝[S ∩ Iio r₁] r₁) (𝓝 (sSup (u '' (S ∩ Iio r₁)))) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := exists_lt_of_lt_csSup (hne.image u) ha
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds ht.2)] with r hr htr
    exact hat.trans_le (hu ht.1 hr.1 htr.le)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (le_csSup hbd (mem_image_of_mem u hr)).trans_lt hb

theorem tendsto_right_of_monotoneOn {u : ℝ → ℝ} {S : Set ℝ} (hu : MonotoneOn u S) {r₁ : ℝ}
    (hne : (S ∩ Ioi r₁).Nonempty) (hbd : BddBelow (u '' (S ∩ Ioi r₁))) :
    Tendsto u (𝓝[S ∩ Ioi r₁] r₁) (𝓝 (sInf (u '' (S ∩ Ioi r₁)))) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ha.trans_le (csInf_le hbd (mem_image_of_mem u hr))
  · obtain ⟨_, ⟨t, ht, rfl⟩, htb⟩ := exists_lt_of_csInf_lt (hne.image u) hb
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht.2)] with r hr htr
    exact (hu hr.1 ht.1 htr.le).trans_lt htb

/-- A point of a closed half line has, near it from the left, points off a finite set. -/
theorem neBot_Ioo_sdiff (F : Finset ℝ) {a r₁ : ℝ} (h : a < r₁) : NeBot (𝓝[(Ioi a \ ↑F) ∩ Iio r₁] r₁) := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have h1 : (Ioo (max a (r₁ - ε)) r₁).Infinite := Ioo_infinite (max_lt h (by linarith))
  obtain ⟨t, ht, htF⟩ := (h1.sdiff F.finite_toSet).nonempty
  refine ⟨t, ⟨⟨(le_max_left _ _).trans_lt ht.1, htF⟩, ht.2⟩, ?_⟩
  rw [Real.dist_eq, abs_of_pos (by linarith [ht.2])]
  linarith [(le_max_right a (r₁ - ε)).trans_lt ht.1]

theorem neBot_Ioi_sdiff (F : Finset ℝ) {a r₁ : ℝ} (h : a < r₁) : NeBot (𝓝[(Ioi a \ ↑F) ∩ Ioi r₁] r₁) := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have h1 : (Ioo r₁ (r₁ + ε)).Infinite := Ioo_infinite (by linarith)
  obtain ⟨t, ht, htF⟩ := (h1.sdiff F.finite_toSet).nonempty
  refine ⟨t, ⟨⟨h.trans ht.1, htF⟩, ht.1⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [ht.1])]
  linarith [ht.2]

/-! ### The crossing and the path before it -/

theorem mem_vSeg_self {B : EndBox} (hB : B.valid) {p : Sph} (hp : p ∈ B.v) (s : ℝ) :
    p ∈ vSeg B s (vHeight B p) := by
  obtain ⟨z, ⟨hz, hre⟩, rfl⟩ := hp
  have hh : vHeight B (B.F z) = z.im := by
    unfold vHeight
    rw [if_pos (show B.F z ∈ B.area from ⟨z, hz, rfl⟩), hB.2.1.leftInvOn_invFunOn hz]
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  have h4 := abs_le.1 hz.2
  unfold vPoint
  rw [hh, sub_self, zero_mul, zero_add, one_mul, min_eq_right h4.2, max_eq_right h4.1]
  congr 1
  exact Complex.ext hre.symm rfl

section
variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
  {x₀ : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap} {x : MidChord}

/-- The chart of the alternative chord is continuous on the closed half plane and keeps it there. -/
theorem midF_continuousOn (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) :
    ContinuousOn (midF J₁ κ Φ (trim J₀ J₁ κ x)) (closure half) ∧
      MapsTo (midF J₁ κ Φ (trim J₀ J₁ κ x)) (closure half) (closure half) := by
  set z := trim J₀ J₁ κ x with hz
  have hn := h.normal x ok hs
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  have hE : Extended (midF J₁ κ Φ z) half (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z) :=
    extended_dilation (Real.exp_pos _) hU hn.1 (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  refine ⟨hE.2, ?_⟩
  have hsub : dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z ⊆ half := by
    rintro _ ⟨y, hy, rfl⟩
    exact (dilation_exp_mem_half _ y).2 (hU hy)
  have hmaps : MapsTo (midF J₁ κ Φ z) half half := fun y hy =>
    hsub (hE.1.2.2.1.image_eq ▸ mem_image_of_mem _ hy)
  intro y hy
  have h1 := (hE.2 y hy).mono subset_closure
  have : NeBot (𝓝[half] y) := mem_closure_iff_nhdsWithin_neBot.1 hy
  exact mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun t ht => hmaps ht)

/-- A rail point at which the alternative chart is, and the weight round it.  The hypotheses from
`hc` to `hstart` describe the side `s` of the alternative chord. -/
theorem farG_const_at_rail (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (s : Side) {q : Sph}
    (hq1 : q ∈ (⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ∨
      q ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace)
    (hq3 : q ∉ completionSet J₀ J₁ κ R x)
    (hq4 : ∀ u, u = 0 ∨ u ∈ x.d.w.marks → q ≠ x.d.f (realPt u))
    {rc rg : ℝ} {u : ℝ → ℝ} {F : Finset ℝ} (hc : 0 < rc) (hcg : rc ≤ rg)
    (hcross : ∀ r, 0 ≤ r → r < rc → r ∉ F →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ movedCross J₀ κ (trim J₀ J₁ κ x) ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x) ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farWin J₁ (trim J₀ J₁ κ x) ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace)
    (hnear : ∀ r, rc < r → r < rg → r ∉ F →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x) ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farWin J₁ (trim J₀ J₁ κ x) ∧
      (midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ movedCross J₀ κ (trim J₀ J₁ κ x) →
        midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈
        J₀.e.near (x.height₀ J₀ κ - 10 * J₀.L))
    (hu : MonotoneOn u (Ioi rg \ ↑F))
    (hfar : ∀ r, rg < r → r ∉ F → 0 < u r ∧
      (midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) = x.d.f (realPt (s.sign * u r)) ∧
          midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ x.P.trace ∧
          midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ movedCross J₀ κ (trim J₀ J₁ κ x) ∧
          (midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ (⋃ t, (x.c t).trace) →
            midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farWin J₁ (trim J₀ J₁ κ x) ∨
            midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ∨
        midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farWin J₁ (trim J₀ J₁ κ x) ∧
          x.d.f (realPt (s.sign * u r)) ∈ farWin J₁ (trim J₀ J₁ κ x) ∨
        midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x) ∧
          midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farWin J₁ (trim J₀ J₁ κ x) ∧
          (midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ movedCross J₀ κ (trim J₀ J₁ κ x) →
            midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ∧
          x.d.w.cum s (u r) = r₀ s ∧
          midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈
            J₀.e.near (x.height₀ J₀ κ - 10 * J₀.L)))
    (hstart : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * rc)) =
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) (x.cross J₀ κ).start)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hpq : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * t₁)) = q) :
    ∃ (c : ℝ) (F' : Finset ℝ), ∀ᶠ r in 𝓝 t₁, r ∉ F' →
      farG J₀ J₁ κ ρ r₀ r₁ Φ (trim J₀ J₁ κ x) s r = c := by
  classical
  set z := trim J₀ J₁ κ x with hz
  set p : ℝ → Sph := fun r => midF J₁ κ Φ z (realPt (s.sign * r)) with hp
  have hpr : ∀ r, midF J₁ κ Φ z (realPt (s.sign * r)) = p r := fun _ => rfl
  simp only [hpr] at hcross hnear hfar hstart hpq
  obtain ⟨Fc, Fm⟩ := midF_continuousOn h ok hs
  have hreal : ∀ v : ℝ, realPt v ∈ closure half := fun v =>
    Lib.N4_5.pt_mem_closure_half (by simp)
  have rc_cont : Continuous fun r : ℝ => realPt (s.sign * r) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have pc : Continuous p := by
    have := Fc.comp_continuous rc_cont fun r => hreal _
    exact this
  have pt1 : Tendsto p (𝓝 t₁) (𝓝 q) := hpq ▸ pc.tendsto t₁
  have qH : q ∈ closure half := hpq ▸ Fm (hreal _)
  have mem_ev : ∀ S : Set Sph, IsOpen S → q ∈ S → ∀ᶠ r in 𝓝 t₁, p r ∈ S := fun S hS hqS =>
    pt1.eventually_mem (hS.mem_nhds hqS)
  -- the windows
  have hL := E.ok₀.pos
  have hLs : J₀.L = J₁.L := E.scale
  have off₁ : (J₁.box κ).off ≤ J₁.L := by
    have ha1 : (J₁.a : ℝ) ≤ 1 := by exact_mod_cast E.ok₁.small.1
    have hmax : ((max J₁.a J₁.b : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast max_le E.ok₁.small.1 E.ok₁.small.2.1
    cases κ with
    | walk s => exact mul_le_of_le_one_left E.ok₁.pos.le hmax
    | redraw => exact mul_le_of_le_one_left E.ok₁.pos.le ha1
    | free => exact mul_le_of_le_one_left E.ok₁.pos.le ha1
  set NW : Set Sph := nearWin J₀ κ z with hNW
  set FW : Set Sph := farWin J₁ z with hFW
  set W1 : Set Sph := J₁.e.near (x.height₁ J₁ κ - 20 * J₁.L) with hW1
  set N10 : Set Sph := J₀.e.near (x.height₀ J₀ κ - 10 * J₀.L) with hN10
  have eNW : NW = J₀.e.near (x.height₀ J₀ κ - 20 * J₀.L) := rfl
  have NWo : IsOpen NW := isOpen_endNear _ _
  have FWo : IsOpen FW := isOpen_endNear _ _
  have W1o : IsOpen W1 := isOpen_endNear _ _
  have FW1 : closure FW ⊆ W1 := by
    refine closure_near_subset J₁.e ?_
    show x.D₁ + (J₁.box κ).off - 20 * J₁.L < x.D₁ - 12 * J₁.L
    have := E.ok₁.pos
    linarith
  have N10W : closure N10 ⊆ NW := by
    rw [eNW]
    exact closure_near_subset J₀.e (by linarith)
  have disj : ∀ y ∈ NW, y ∉ W1 := by
    intro y h1 h2
    refine near_disjoint ?_ E.other h1 h2
    have := ok.apart
    have e : (trim J₀ J₁ κ x).1.1 + (J₀.box κ).off = x.height₀ J₀ κ := rfl
    rw [← hLs]
    linarith
  -- the crossing and the path before it are deep in the near window
  have hzoom : ∀ (y : Sph) (d : ℝ), y ∈ J₀.e.near d →
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) y ∈ J₀.e.near (x.height₀ J₀ κ + d) := by
    intro y d hy
    rw [← zoom_mem_near]
    have e : dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ)))
        (dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) y) = y := by
      rw [Real.exp_neg]
      exact N5_3Fin.dil_dil' (Real.exp_pos _).ne' y
    rw [e]
    exact hy
  obtain ⟨⟨n, -, hT⟩, -, hbox, hout, hA, hv, -, -⟩ := box_facts E.ok₀ hκ₀
  have hBv : (J₀.box κ).F.box.valid := hv.1
  have hCr := cross_crosses E.ok₀ hκ₀ ok
  have crossN : dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ⊆ N10 := by
    rintro _ ⟨y, hy, rfl⟩
    have hya : y ∈ (J₀.box κ).F.box.area := by
      obtain ⟨w, hw, e⟩ := hCr.2.2.2 hy
      exact ⟨w, hw.1.1, e⟩
    have hyh : y ∈ half := hBv.2.2 hya
    have hd := (depth_box J₀.e hBv (hbox ▸ hA) hya).1
    have hy' : y ∈ J₀.e.near (-(10 * J₀.L)) := (mem_near_iff _ _ hyh).2 (by linarith)
    exact hzoom y _ hy'
  have mcross : movedCross J₀ κ z =
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace := rfl
  have crossNW : movedCross J₀ κ z ⊆ NW := by
    rw [mcross]
    exact crossN.trans (subset_closure.trans N10W)
  have PNW : q ∈ x.P.trace → q ∈ NW := by
    intro hqP
    rw [cross_subset_path E.ok₀ hκ₀ ok] at hqP
    rcases hqP with ⟨y, hy, e⟩ | hqc
    swap
    · exact crossNW hqc
    have hout' := ok.front.2.2.2.1
    rw [hout] at hout'
    obtain ⟨i, hi, hyp⟩ := mem_patch (hout ▸ hv.2.2.1 : (J₀.box κ).X.broad.valid) hout'
      (q := y) (by rw [N14_1.trace_rev_eq]; exact hy)
    have hyH : y ∈ closure half := by
      have hc : Continuous (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ)))) :=
        N17_2Rev.continuous_dilation (Real.exp_pos _)
      have ey : dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) q = y := by
        rw [← e, Real.exp_neg]
        exact N5_3Fin.dil_dil' (Real.exp_pos _).ne' y
      rw [← ey]
      refine closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ qH))
      rintro _ ⟨w, hw, rfl⟩
      exact (dilation_exp_mem_half _ w).2 hw
    have h4 := hzoom y _ (hT.banks i hi ⟨hyp, hyH⟩)
    rw [e] at h4
    rw [eNW]
    exact closure_near_subset J₀.e (by linarith) (subset_closure h4)
  have qstart : q ≠ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) (x.cross J₀ κ).start := by
    intro e
    refine hq3 ⟨(x.cross J₀ κ).start, Or.inr ?_, e.symm⟩
    exact mem_vSeg_self hBv hCr.2.1 _
  have t_rc : t₁ ≠ rc := fun e => qstart (hpq.symm.trans (e ▸ hstart))
  have offF : ∀ᶠ r in 𝓝 t₁, r ∉ (insert rc (insert rg (insert t₁ F)) : Finset ℝ) → r ∉ F ∧ r ≠ rc ∧ r ≠ rg ∧ r ≠ t₁ := by
    refine Eventually.of_forall fun r hr => ?_
    simp only [Finset.mem_insert, not_or] at hr
    exact ⟨hr.2.2.2, hr.1, hr.2.1, hr.2.2.1⟩
  -- the three readings of the weight
  have gn : ∀ r, p r ∈ NW → p r ∉ FW → (p r ∈ movedCross J₀ κ z → p r ∈ ⋃ t, (z.2.1 t).trace) →
      farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = r₀ s := by
    intro r a c b
    unfold farG
    rw [hpr, if_neg c, if_pos a]
    by_cases hm : p r ∈ movedCross J₀ κ z
    · rw [if_neg (not_not.2 hm)]
      unfold midG
      exact if_pos (b hm)
    · exact if_pos hm
  have gfar : ∀ r, p r ∈ FW → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = r₁ s := by
    intro r hr
    unfold farG
    rw [hpr, if_pos hr]
  have ray : ∀ v : ℝ, 0 < v → s.sign * v ∈ s.ray ∧ |s.sign * v| = v := by
    intro v hv
    refine ⟨?_, ?_⟩
    · show 0 < s.sign * (s.sign * v)
      cases s <;> simpa [Side.sign] using hv
    · cases s <;> simp [Side.sign, abs_of_pos hv]
  have gpath : ∀ (r v : ℝ), 0 < v → p r = x.d.f (realPt (s.sign * v)) → p r ∉ FW → p r ∉ x.P.trace →
      p r ∉ movedCross J₀ κ z → (p r ∈ (⋃ t, (x.c t).trace) → p r ∈ FW ∨ p r ∈ ⋃ t, (z.2.1 t).trace) →
      farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = x.d.w.cum s v := by
    intro r v hv he hfw hP hm hflank
    obtain ⟨hsv, habs⟩ := ray v hv
    unfold farG
    rw [hpr, if_neg hfw]
    split_ifs with hnw
    · have h1 := (ok.readings₀ s _ hsv (by
        change dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) (x.d.f (realPt (s.sign * v))) ∈
          J₀.e.near (-(20 * J₀.L))
        rw [zoom_mem_near, ← he, ← sub_eq_add_neg]
        exact hnw)).1 (he ▸ hP)
      rw [habs] at h1
      exact h1.symm
    · unfold midG
      rw [hpr]
      split_ifs with htr
      · have h1 := ok.off_path s _ hsv (he ▸ hP)
        rw [habs, ← he] at h1
        exact h1.symm
      · have h1 := ok.off_flanks s _ hsv (fun hmem => by
          rcases hflank (he ▸ hmem) with h | h
          · exact hfw h
          · exact htr h)
        rw [habs] at h1
        exact h1.symm
  by_cases hFq : q ∈ FW
  · exact ⟨r₁ s, ∅, (mem_ev FW FWo hFq).mono fun r hr _ => gfar r hr⟩
  by_cases hCq : q ∈ closure FW
  · have hq1' : q ∈ W1 := FW1 hCq
    have hrg : rg < t₁ := by
      by_contra hle
      rw [not_lt] at hle
      have h1 : ∀ᶠ r in 𝓝[<] t₁, p r ∈ W1 := (mem_ev W1 W1o hq1').filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ r in 𝓝[<] t₁, r ∉ F ∧ r ≠ rc ∧ 0 < r := by
        have : ∀ᶠ r in 𝓝[<] t₁, r ∈ (↑((insert rc F).erase t₁) : Set ℝ)ᶜ :=
          mem_nhdsWithin_of_mem_nhds (((insert rc F).erase t₁).finite_toSet.isClosed.compl_mem_nhds (by simp))
        filter_upwards [this, self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds ht₁)] with r hr hlt h0
        have : r ∉ insert rc F := fun k => hr (Finset.mem_erase.2 ⟨ne_of_lt hlt, k⟩)
        rw [Finset.mem_insert, not_or] at this
        exact ⟨this.2, this.1, h0⟩
      obtain ⟨r, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      have h5' : r < rg := lt_of_lt_of_le h5 hle
      rcases lt_or_gt_of_ne h4.2.1 with h6 | h6
      · exact disj _ (hcross r h4.2.2.le h6 h4.1).2.1 h3
      · exact disj _ (hnear r h6 h5' h4.1).1 h3
    refine ⟨r₁ s, F, ?_⟩
    filter_upwards [mem_ev W1 W1o hq1', lt_mem_nhds hrg] with r h1 h2 hF
    by_cases hfw : p r ∈ FW
    · exact gfar r hfw
    obtain ⟨hu0, hcase⟩ := hfar r h2 hF
    rcases hcase with ⟨he, hP, hm, hflank⟩ | ⟨hp', -⟩ | ⟨a, -⟩
    · rw [gpath r _ hu0 he hfw hP hm hflank]
      obtain ⟨hsv, habs⟩ := ray _ hu0
      have h3 := ok.readings₁ s _ hsv (by
        change dilation (Real.exp (-(J₁.e.sign * x.height₁ J₁ κ))) (x.d.f (realPt (s.sign * u r))) ∈
          J₁.e.near (-(20 * J₁.L))
        rw [zoom_mem_near, ← he, ← sub_eq_add_neg]
        exact h1)
      rwa [habs] at h3
    · exact absurd hp' hfw
    · exact absurd h1 (disj _ a)
  have notFW : ∀ᶠ r in 𝓝 t₁, p r ∉ FW :=
    (mem_ev _ isClosed_closure.isOpen_compl hCq).mono fun r hr k => hr (subset_closure k)
  by_cases hNq : q ∈ NW
  · rcases lt_or_gt_of_ne t_rc with hlt | hgt
    · refine ⟨0, F, ?_⟩
      filter_upwards [gt_mem_nhds hlt, lt_mem_nhds ht₁] with r h1 h2 hF
      obtain ⟨a, b, c, d⟩ := hcross r h2.le h1 hF
      unfold farG
      rw [hpr, if_neg c, if_pos b, if_neg (not_not.2 a)]
      unfold midG
      rw [hpr]
      exact if_neg d
    · refine ⟨r₀ s, insert rg F, ?_⟩
      filter_upwards [lt_mem_nhds hgt, mem_ev NW NWo hNq, notFW] with r h1 h2 h3 hF
      rw [Finset.mem_insert, not_or] at hF
      rcases lt_or_gt_of_ne hF.1 with h4 | h4
      · exact gn r h2 h3 (hnear r h1 h4 hF.2).2.2.1
      obtain ⟨-, hcase⟩ := hfar r h4 hF.2
      rcases hcase with ⟨-, -, hm, -⟩ | ⟨hp', -⟩ | ⟨-, -, b, -⟩
      · exact gn r h2 h3 fun k => absurd k hm
      · exact absurd hp' h3
      · exact gn r h2 h3 b
  -- outside the near window: a point of a flank, off the path
  have hPq : q ∉ x.P.trace := fun k => hNq (PNW k)
  have hcrossq : q ∉ movedCross J₀ κ z := fun k => hNq (crossNW k)
  have crossc : IsClosed (movedCross J₀ κ z) := by
    rw [mcross]
    exact ((N4_1.isCompact_trace _).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed
  have hrc : rc < t₁ := by
    rcases lt_or_gt_of_ne t_rc with hlt | hgt
    swap
    · exact hgt
    refine absurd ?_ hcrossq
    have h1 : ∀ᶠ r in 𝓝[(Ioi (0 : ℝ) \ ↑F) ∩ Iio t₁] t₁, p r ∈ movedCross J₀ κ z := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hcross r (le_of_lt hr.1.1) (lt_trans hr.2 hlt) hr.1.2).1
    have := neBot_Ioo_sdiff F ht₁
    exact crossc.mem_of_tendsto (pt1.mono_left nhdsWithin_le_nhds) h1
  have N10q : q ∉ closure N10 := fun k => hNq (N10W k)
  have notN10 : ∀ᶠ r in 𝓝 t₁, p r ∉ N10 :=
    (mem_ev _ isClosed_closure.isOpen_compl N10q).mono fun r hr k => hr (subset_closure k)
  rcases lt_trichotomy t₁ rg with hlt | heq | hgt
  · refine ⟨r₀ s, F, ?_⟩
    filter_upwards [lt_mem_nhds hrc, gt_mem_nhds hlt] with r h1 h2 hF
    obtain ⟨a, c, b, -⟩ := hnear r h1 h2 hF
    exact gn r a c b
  · refine absurd ?_ N10q
    have h1 : ∀ᶠ r in 𝓝[(Ioi rc \ ↑F) ∩ Iio t₁] t₁, p r ∈ N10 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hnear r hr.1.1 (heq ▸ hr.2) hr.1.2).2.2.2
    have := neBot_Ioo_sdiff F hrc
    exact mem_closure_of_tendsto (pt1.mono_left nhdsWithin_le_nhds) h1
  -- beyond: the chart shows points of the path's chord on both sides
  set S : Set ℝ := Ioi rg \ ↑F with hS
  have path : ∀ᶠ r in 𝓝 t₁, r ∈ S → 0 < u r ∧ p r = x.d.f (realPt (s.sign * u r)) ∧
      farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = x.d.w.cum s (u r) := by
    filter_upwards [notFW, notN10] with r h1 h2 hr
    obtain ⟨hu0, hcase⟩ := hfar r hr.1 hr.2
    rcases hcase with ⟨he, hP, hm, hflank⟩ | ⟨hp', -⟩ | ⟨-, -, -, -, hn10⟩
    · exact ⟨hu0, he, gpath r _ hu0 he h1 hP hm hflank⟩
    · exact absurd hp' h1
    · exact absurd hn10 h2
  -- the weight near a limit radius at which the chart shows `q`
  have lim : ∀ (T : Set ℝ) (v : ℝ), T ⊆ S → NeBot (𝓝[T] t₁) → Tendsto u (𝓝[T] t₁) (𝓝 v) → 0 < v →
      ∀ᶠ r in 𝓝[T] t₁, x.d.w.cum s (u r) = ρ s q := by
    intro T v hTS hne hT hv
    have hrv : Tendsto (fun r => realPt (s.sign * u r)) (𝓝[T] t₁) (𝓝[closure half] realPt (s.sign * v)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => hreal _⟩
      exact (rc_cont.tendsto v).comp hT
    have h1 : Tendsto (fun r => x.d.f (realPt (s.sign * u r))) (𝓝[T] t₁)
        (𝓝 (x.d.f (realPt (s.sign * v)))) := (ok.good.2.1.2 _ (hreal _)).tendsto.comp hrv
    have h2 : Tendsto (fun r => x.d.f (realPt (s.sign * u r))) (𝓝[T] t₁) (𝓝 q) := by
      refine (pt1.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds path, self_mem_nhdsWithin] with r h3 h4
      exact (h3 (hTS h4)).2.1
    have hfq : x.d.f (realPt (s.sign * v)) = q := tendsto_nhds_unique h1 h2
    obtain ⟨hsv, habs⟩ := ray v hv
    have hcum : x.d.w.cum s v = ρ s q := by
      have h3 := ok.off_path s _ hsv (hfq.symm ▸ hPq)
      rwa [habs, hfq] at h3
    have hmk : ∀ m ∈ x.d.w.atSide s, |m.1| ≠ v := by
      intro m hm e
      have hmem : m.1 ∈ x.d.w.marks := by
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
        cases s
        · refine Or.inr (Or.inl ⟨i, ?_⟩)
          exact congrArg Prod.fst hi
        · refine Or.inr (Or.inr ⟨i, ?_⟩)
          exact congrArg Prod.fst hi
      have hsign : m.1 = s.sign * v := by
        have hord : x.d.w.ordered := ok.good.1.1
        cases s
        · have h4 : m.1 ≤ 0 := N14_1.left_nonpos hord hm
          rw [abs_of_nonpos h4] at e
          simp [Side.sign, ← e]
        · have h4 : 0 ≤ m.1 := N14_1.right_nonneg hord hm
          rw [abs_of_nonneg h4] at e
          simp [Side.sign, e]
      exact hq4 m.1 (Or.inr hmem) (hsign ▸ hfq.symm)
    filter_upwards [hT.eventually (cum_const_at x.d.w s hv hmk)] with r hr
    rw [hr, hcum]
  have neL := neBot_Ioo_sdiff F hgt
  have neR := neBot_Ioi_sdiff F hgt
  have neSL : (S ∩ Iio t₁).Nonempty := Filter.nonempty_of_mem (f := 𝓝[S ∩ Iio t₁] t₁) self_mem_nhdsWithin
  have neSR : (S ∩ Ioi t₁).Nonempty := Filter.nonempty_of_mem (f := 𝓝[S ∩ Ioi t₁] t₁) self_mem_nhdsWithin
  obtain ⟨a, ha⟩ := neSL
  obtain ⟨b, hb⟩ := neSR
  have bdL : BddAbove (u '' (S ∩ Iio t₁)) := by
    refine ⟨u b, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hu hr.1 hb.1 (le_of_lt (lt_trans hr.2 hb.2))
  have upos : ∀ r ∈ S, 0 < u r := fun r hr => (hfar r hr.1 hr.2).1
  have bdR : BddBelow (u '' (S ∩ Ioi t₁)) := by
    refine ⟨u a, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hu ha.1 hr.1 (le_of_lt (lt_trans ha.2 hr.2))
  have vL : 0 < sSup (u '' (S ∩ Iio t₁)) :=
    (upos a ha.1).trans_le (le_csSup bdL (mem_image_of_mem u ha))
  have vR : 0 < sInf (u '' (S ∩ Ioi t₁)) := by
    refine (upos a ha.1).trans_le (le_csInf ⟨u b, mem_image_of_mem u hb⟩ ?_)
    rintro _ ⟨r, hr, rfl⟩
    exact hu ha.1 hr.1 (le_of_lt (lt_trans ha.2 hr.2))
  have L1 := lim _ _ inter_subset_left neL (tendsto_left_of_monotoneOn hu ⟨a, ha⟩ bdL) vL
  have R1 := lim _ _ inter_subset_left neR (tendsto_right_of_monotoneOn hu ⟨b, hb⟩ bdR) vR
  refine ⟨ρ s q, insert t₁ F, ?_⟩
  rw [eventually_nhdsWithin_iff] at L1 R1
  filter_upwards [L1, R1, path, lt_mem_nhds hgt] with r h1 h2 h3 h4 hF
  rw [Finset.mem_insert, not_or] at hF
  have hrS : r ∈ S := ⟨h4, hF.2⟩
  rw [(h3 hrS).2.2]
  rcases lt_or_gt_of_ne hF.1 with h5 | h5
  · exact h1 ⟨hrS, h5⟩
  · exact h2 ⟨hrS, h5⟩

/-- The word of the alternative chord has no mark at a rail point, given that the weights are constant
round the parameters at which its chart shows the point. -/
theorem rail_ne_mark {N : ℕ} {B : ℝ} {z : MidRec} (hword : TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ z) {q : Sph}
    (hconst : ∀ (s : Side) (t₁ : ℝ), 0 < t₁ → midF J₁ κ Φ z (realPt (s.sign * t₁)) = q →
      ∃ (c : ℝ) (F : Finset ℝ), ∀ᶠ r in 𝓝 t₁, r ∉ F → farG J₀ J₁ κ ρ r₀ r₁ Φ z s r = c)
    {m : ℝ} (hm0 : m ≠ 0) (hm : m ∈ (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ z).w.marks) :
    q ≠ (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ z).f (realPt m) := by
  intro e
  obtain ⟨-, w, ⟨F', hF⟩, hN, -⟩ := hword
  have hG : ∀ s r, 0 ≤ r → fromRight (farG J₀ J₁ κ ρ r₀ r₁ Φ z s) r = w.cum s r :=
    fun s r hr => fromRight_eq w s _ (hF s) hr
  refine notMem_marks_stepWord N (fun s => fromRight (farG J₀ J₁ κ ρ r₀ r₁ Φ z s)) w hN hG hm0
    (fun s hsm => ?_) hm
  have hpos : 0 < |m| := abs_pos.2 hm0
  obtain ⟨c, F, hc⟩ := hconst s |m| hpos (by rw [hsm]; exact e.symm)
  have h1 : ∀ᶠ r in 𝓝 |m|, r ∉ F ∪ F' → w.cum s r = c := by
    filter_upwards [hc, lt_mem_nhds hpos] with r h1 h2 hr
    rw [Finset.mem_union, not_or] at hr
    rw [← hF s r h2.le hr.2]
    exact h1 hr.1
  have h2 := cum_eventually w s _ hpos h1
  have h3 : w.cum s |m| = c := h2.self_of_nhds
  filter_upwards [h2, lt_mem_nhds hpos] with r h4 h5
  show fromRight (farG J₀ J₁ κ ρ r₀ r₁ Φ z s) r = fromRight (farG J₀ J₁ κ ρ r₀ r₁ Φ z s) |m|
  rw [hG s r h5.le, hG s _ hpos.le, h4, h3]

/-- **The gates are clear for the alternative chord**, given its sides. -/
theorem trimRegion_clear (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) {N : ℕ} {B : ℝ} (hword : TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x))
    (side : ∀ s, TrimSideAt J₀ J₁ κ r₀ Φ x s) :
    ∀ i, ClearPic (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) (phys (x.key J₀ J₁ κ) i) := by
  intro i
  obtain ⟨cont, inj, maps, off, -⟩ := trimRegion_gates E hκ₀ hroom h ok hs N i
  have g := h.gates x ok hs
  have hd := h.done x ok hs
  refine ⟨cont, inj, maps, fun w hw => ⟨(off w hw).1, (off w hw).2.1, fun m hm => ?_⟩⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact (off w hw).2.2
  have hmk : m ∈ (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)).w.marks :=
    (Set.mem_insert_iff.1 hm).resolve_left hm0
  refine rail_ne_mark hword (fun s t₁ ht₁ hpq => ?_) hm0 hmk
  obtain ⟨rc, rg, u, F, hc, hcg, hstart, hcross, hnear, hu, hfar⟩ := side s
  exact farG_const_at_rail E hκ₀ h ok hs s (g.rails i w hw)
    (Set.disjoint_left.1 (hd.free i) (mem_image_of_mem _ hw.1))
    (fun v hv => ((g.clear i).off w hw).2.2 v (Set.mem_insert_iff.2 hv))
    hc hcg hcross hnear hu hfar hstart ht₁ hpq

end

end IGBlueprint.Lib.N11_4
