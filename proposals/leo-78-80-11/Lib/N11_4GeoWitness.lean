import IGBlueprint.Lib.N11_4Route
import IGBlueprint.Lib.N11_4Push
import IGBlueprint.Lib.N11_4GeoMember
import IGBlueprint.Lib.N11_4Model

/-!
# Node 11.4: a route along a chord pushed off the wall

A chord from an end of the half plane to the side `v` of a box may touch the wall on its way.  A small push
off the wall keeps it in the patches of a tube, away from the exterior side of the box and inside the box
where it arrives, so the pushed chord carries the reference completion of every crossing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Wi
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- A tube followed backwards gives a division of the curve from its finish. -/
theorem division_of_follows_rev {T : Tube} {g : Curve} (hg : g.Simple) (h : T.follows g.rev) :
    ∃ t : ℕ → ℝ, t 0 = 1 ∧ t T.n = 0 ∧ (∀ i < T.n, t (i + 1) ≤ t i) ∧
      ∀ i < T.n, g.run '' Icc (t (i + 1)) (t i) ⊆ T.patch i := by
  obtain ⟨a, ⟨a0, a1, amono⟩, hsub⟩ := h
  have hc : ContinuousOn (fun x : ℝ => g.run (1 - x)) I :=
    (N11_3Fin.run_cont g).comp (by fun_prop) fun x hx =>
      ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩
  have hi : InjOn (fun x : ℝ => g.run (1 - x)) I := fun x hx y hy h => by
    have := hg ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩ ⟨sub_nonneg.2 hy.2, sub_le_self _ hy.1⟩ h
    linarith
  obtain ⟨θ, θm, θc, θI, θ0, θ1, -, θr⟩ := N11_4Ar.run_ofFun_inj hc hi
  have hrev : g.rev = Curve.ofFun (fun x : ℝ => g.run (1 - x)) := by
    change g.part 1 0 = _
    refine N5_2.ofFun_congr fun x _ => ?_
    change g.run (1 + (0 - 1) * x) = g.run (1 - x)
    congr 1
    ring
  have haI : ∀ i ≤ T.n, a i ∈ I := by
    have hmono : ∀ j k, j ≤ k → k ≤ T.n → a j ≤ a k := by
      intro j k hjk hk
      induction k, hjk using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
          exact (ih (Nat.le_of_succ_le hk)).trans (amono m (Nat.lt_of_succ_le hk))
    intro i hi
    exact ⟨a0 ▸ hmono 0 i (Nat.zero_le _) hi, a1 ▸ hmono i T.n hi le_rfl⟩
  refine ⟨fun i => 1 - θ (a i), ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · change 1 - θ (a 0) = 1
    rw [a0, θ0, sub_zero]
  · change 1 - θ (a T.n) = 0
    rw [a1, θ1, sub_self]
  · exact sub_le_sub_left (θm.monotoneOn (haI i hi.le) (haI (i + 1) hi) (amono i hi)) _
  · rintro _ ⟨s, hs, rfl⟩
    have hA := haI i hi.le
    have hB := haI (i + 1) hi
    have hmem : 1 - s ∈ Icc (θ (a i)) (θ (a (i + 1))) := by
      have h1 : 1 - θ (a (i + 1)) ≤ s := hs.1
      have h2 : s ≤ 1 - θ (a i) := hs.2
      constructor <;> linarith
    obtain ⟨u, hu, hus⟩ : 1 - s ∈ θ '' Icc (a i) (a (i + 1)) :=
      intermediate_value_Icc (amono i hi) (θc.mono (Icc_subset_Icc hA.1 hB.2)) hmem
    have huI : u ∈ I := ⟨hA.1.trans hu.1, hu.2.trans hB.2⟩
    apply hsub i hi
    rw [N15_1.trace_part _ hA.1 (amono i hi) hB.2]
    refine ⟨u, hu, ?_⟩
    rw [hrev, θr u huI]
    change g.run (1 - θ u) = g.run s
    rw [hus, sub_sub_cancel]

/-- The exterior side can be taken a little larger. -/
theorem slack {B : EndBox} (hF : IsOpenEmbedding B.F) {g : Curve}
    (h : Disjoint g.trace (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2})) :
    ∃ ρ ∈ Ico (1 / 4 : ℝ) (1 / 2),
      Disjoint g.trace (B.F '' {z ∈ EndBox.frame | ρ ≤ z.re ∧ |z.im| ≤ 2}) := by
  have hg : IsCompact g.trace := by
    have : g.trace = g.run '' I := rfl
    exact this ▸ isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont g)
  set K : Set ℂ := {z ∈ EndBox.frame | (z.re ∈ Icc (1 / 4) 5 ∧ |z.im| ≤ 2) ∧ B.F z ∈ g.trace}
    with hK
  have hKc : IsCompact K := by
    have : K = (EndBox.frame ∩ {z | z.re ∈ Icc (1 / 4) 5 ∧ |z.im| ≤ 2}) ∩ B.F ⁻¹' g.trace := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [this]
    refine (N11_4Md.frame_compact.inter_right ?_).inter_right (hg.isClosed.preimage hF.continuous)
    exact (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hlt : ∀ z ∈ K, z.re < 1 / 2 := by
    rintro z ⟨hz, ⟨-, hzi⟩, hzg⟩
    refine lt_of_not_ge fun hc => ?_
    exact Set.disjoint_left.1 h hzg ⟨z, ⟨hz, hc, hzi⟩, rfl⟩
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ ∈ Ico (1 / 4 : ℝ) (1 / 2), ∀ z ∈ K, z.re < ρ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 4, ⟨le_rfl, by norm_num⟩, fun z hz => absurd hz (by rw [he]; exact notMem_empty _)⟩
    · obtain ⟨z0, hz0, hmax⟩ := hKc.exists_isMaxOn hne Complex.continuous_re.continuousOn
      have h1 := hlt z0 hz0
      have h2 : 1 / 4 ≤ z0.re := hz0.2.1.1.1
      refine ⟨(z0.re + 1 / 2) / 2, ⟨by linarith, by linarith⟩, fun z hz => ?_⟩
      have h3 : z.re ≤ z0.re := hmax hz
      linarith
  refine ⟨ρ, hρ, Set.disjoint_left.2 ?_⟩
  rintro _ hg' ⟨z, ⟨hz, hzr, hzi⟩, rfl⟩
  have hz5 : z.re ≤ 5 := hz.1.2
  exact not_lt.2 hzr (hρK z ⟨hz, ⟨⟨hρ.1.trans hzr, hz5⟩, hzi⟩, hg'⟩)

/-- Two levels apart, a curve from below the first to above the second has a time between them. -/
theorem level_point (c : Curve) {h h' : ℝ} (hh : h < h') (h0 : low h (c.run 0))
    (h1 : high h' (c.run 1)) : ∃ s ∈ Ioo (0 : ℝ) 1, high h (c.run s) ∧ low h' (c.run s) := by
  have hc : Continuous fun x : unitInterval => c.run x :=
    continuousOn_iff_continuous_restrict.1 (N11_3Fin.run_cont c)
  have hA : IsOpen {x : unitInterval | low h' (c.run x)} := (N14_1.isOpen_low h').preimage hc
  have hB : IsOpen {x : unitInterval | high h (c.run x)} := (N14_1.isOpen_high h).preimage hc
  have hcov : (univ : Set unitInterval) ⊆
      {x : unitInterval | low h' (c.run x)} ∪ {x : unitInterval | high h (c.run x)} := by
    intro x _
    by_cases hx : low h' (c.run x)
    · exact Or.inl hx
    · exact Or.inr (N11_4Me.high_of_not_low hx hh)
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_univ (α := unitInterval) _ _ hA hB hcov
    ⟨0, trivial, N11_4Md.low_mono hh.le h0⟩
    ⟨1, trivial, by
      rcases h1 with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hh.trans h2⟩⟩
  refine ⟨x, ⟨lt_of_le_of_ne x.2.1 fun e => ?_, lt_of_le_of_ne x.2.2 fun e => ?_⟩, hx2, hx1⟩
  · have hx2' : high h (c.run x) := hx2
    rw [← e] at hx2'
    exact N11_4Ar.not_low_high (p := c.run 0) (a := h) (d := 0) le_rfl (by rwa [add_zero])
      (by rwa [sub_zero])
  · have hx1' : low h' (c.run x) := hx1
    rw [e] at hx1'
    exact N11_4Ar.not_low_high (p := c.run 1) (a := h') (d := 0) le_rfl (by rwa [add_zero])
      (by rwa [sub_zero])

/-- Small pushes of a compact part of the closed half plane stay in an open set which contains it. -/
theorem push_into {K U : Set Sph} (hK : IsCompact K) (hU : IsOpen U) (hsub : K ⊆ U)
    (hh : K ⊆ closure half) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), MapsTo (N11_4Pu.push η) K U := by
  obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open hU hsub
  have hm : Ioo (0 : ℝ) (min 1 (ε / 2)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min one_pos (half_pos hε))
  filter_upwards [hm] with η hη x hx
  refine h (mem_thickening_iff.2 ⟨x, hx, ?_⟩)
  rw [dist_comm]
  refine (CurveBorel.dist_le_sdist x _).trans_lt ?_
  have h1 := N11_4Pu.sdist_push_le hη.1.le (hη.2.le.trans (min_le_left _ _)) (hh hx)
  have h2 := hη.2.trans_le (min_le_right _ _)
  linarith

/-- The reference completion along a pushed copy of `g`, for every small push. -/
theorem route_of_witness (B : EndBox) (hF : IsOpenEmbedding B.F) (T : Tube) (hT : T.valid)
    (hopen : ∀ i < T.n, IsOpen (T.patch i)) (g : Curve) (hg : g.Simple)
    (hh : g.trace ⊆ closure half) (hin : ∀ s ∈ Ioc (0 : ℝ) 1, g.run s ≠ pt 0 ∧ g.run s ≠ pole)
    (hstart : g.start = pt 0 ∨ g.start = pole) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2)
    (hext : Disjoint g.trace (B.F '' {z ∈ EndBox.frame | ρ ≤ z.re ∧ |z.im| ≤ 2}))
    (h1 : g.finish ∈ B.F '' interior (N11_4Ro.square ρ)) (harea : B.area ⊆ half)
    (t : ℕ → ℝ) (t0 : t 0 = 1) (tn : t T.n = 0) (hanti : ∀ i < T.n, t (i + 1) ≤ t i)
    (hsub : ∀ i < T.n, g.run '' Icc (t (i + 1)) (t i) ⊆ T.patch i)
    (hsq : B.F '' N11_4Ro.square ρ ⊆ T.patch 0)
    (hfar : ∀ i, 1 ≤ i → i < T.n → Disjoint (T.patch i) (B.F '' N11_4Ro.square ρ)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η < Real.pi / 2 ∧
      (g.map (N11_4Pu.push η)).trace ⊆ (⋃ i ∈ Iio T.n, T.patch i) ∧
      ∃ δ > 0, ∀ x : Curve, x.start ∈ B.v →
      x.trace ⊆ B.F '' {z ∈ EndBox.frame | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1 / 2} →
      ∃ r : Curve, r.start = x.start ∧ r.finish = g.start ∧ r.Simple ∧ r.openTrace ⊆ half ∧
        r.trace ∩ x.trace ⊆ {x.start} ∧ B.exterior r.rev ∧
        r.trace ⊆ B.F '' N11_4Ro.square ρ ∪ (g.map (N11_4Pu.push η)).trace ∧
        ∃ a, T.division a ∧ ∀ i, i < T.n → ∀ z ∈ (r.part (a i) (a (i + 1))).trace,
          sBall z δ ∩ closure half ⊆ T.patch i := by
  have hgc : ContinuousOn g.run I := N11_3Fin.run_cont g
  have hn : 0 < T.n := by
    rcases Nat.eq_zero_or_pos T.n with h | h
    · rw [h] at tn
      exact absurd (t0.symm.trans tn) one_ne_zero
    · exact h
  -- the division stays in the unit interval
  have htI : ∀ i ≤ T.n, t i ∈ I := by
    have hmono : ∀ j k, j ≤ k → k ≤ T.n → t k ≤ t j := by
      intro j k hjk hk
      induction k, hjk using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
          exact (hanti m (Nat.lt_of_succ_le hk)).trans (ih (Nat.le_of_succ_le hk))
    intro i hi
    exact ⟨tn ▸ hmono i T.n hi le_rfl, t0 ▸ hmono 0 i (Nat.zero_le _) hi⟩
  have hsubI : ∀ i < T.n, Icc (t (i + 1)) (t i) ⊆ I := fun i hi s hs =>
    ⟨(htI (i + 1) hi).1.trans hs.1, hs.2.trans (htI i hi.le).2⟩
  have hgt : ∀ s ∈ I, g.run s ∈ g.trace := fun s hs => ⟨s, hs, rfl⟩
  have hgcl : ∀ s ∈ I, g.run s ∈ closure half := fun s hs => hh (hgt s hs)
  -- the small push
  have hA : IsCompact (g.run '' I) := isCompact_Icc.image_of_continuousOn hgc
  have hAh : g.run '' I ⊆ closure half := image_subset_iff.2 hgcl
  have e1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i ∈ Iio T.n,
      MapsTo (N11_4Pu.push η) (g.run '' Icc (t (i + 1)) (t i)) (T.patch i) := by
    refine (finite_Iio T.n).eventually_all.2 fun i hi => ?_
    exact push_into (isCompact_Icc.image_of_continuousOn (hgc.mono (hsubI i hi))) (hopen i hi)
      (hsub i hi) ((image_mono (hsubI i hi)).trans hAh)
  set E : Set Sph := B.F '' {z ∈ EndBox.frame | ρ ≤ z.re ∧ |z.im| ≤ 2} with hE
  have hEc : IsCompact E := by
    refine IsCompact.image ?_ hF.continuous
    have hfr : IsCompact EndBox.frame := by
      have : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4 : ℝ) 4 := by
        ext z
        simp [EndBox.frame, Complex.mem_reProdIm, abs_le]
      rw [this]
      exact isCompact_Icc.reProdIm isCompact_Icc
    refine hfr.inter_right (IsClosed.inter (isClosed_le continuous_const Complex.continuous_re)
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have e2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), MapsTo (N11_4Pu.push η) (g.run '' I) Eᶜ := by
    refine push_into hA hEc.isClosed.isOpen_compl ?_ hAh
    rintro _ ⟨s, hs, rfl⟩ h
    exact Set.disjoint_left.1 hext (hgt s hs) h
  have hq : IsOpen (B.F '' interior (N11_4Ro.square ρ)) := hF.isOpenMap _ isOpen_interior
  have h1h : g.finish ∈ closure half := hh ⟨1, by simp [Curve.finish]⟩
  have e3 : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      MapsTo (N11_4Pu.push η) {g.finish} (B.F '' interior (N11_4Ro.square ρ)) :=
    push_into isCompact_singleton hq (singleton_subset_iff.2 h1) (singleton_subset_iff.2 h1h)
  have e4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    Ioo_mem_nhdsGT (half_pos Real.pi_pos)
  filter_upwards [e1, e2, e3, e4] with η m1 m2 m3 hη
  -- the pushed chord
  obtain ⟨hα, φ, φm, φc, φ0, φ1, φr⟩ := N11_4Pu.push_clock hη.1.le hη.2 hg hh
  set α : Curve := g.map (N11_4Pu.push η) with hαd
  have hsurj : ∀ a ∈ I, ∀ b ∈ I, ∀ u ∈ Icc (φ a) (φ b), a ≤ b → u ∈ φ '' Icc a b :=
    fun a _ b _ u hu hab => intermediate_value_Icc hab φc.continuousOn hu
  have hpre : ∀ u ∈ I, ∃ s ∈ I, φ s = u := by
    intro u hu
    obtain ⟨s, hs, e⟩ := hsurj 0 N11_3Fin.I0 1 N11_3Fin.I1 u (by rwa [φ0, φ1]) zero_le_one
    exact ⟨s, hs, e⟩
  have h01 : α.run 0 = g.start := by
    have e := φr 0 N11_3Fin.I0
    rw [φ0] at e
    rw [e]
    change N11_4Pu.push η g.start = g.start
    rcases hstart with h | h <;> rw [h]
    · exact N11_4Pu.push_zero η
    · exact N11_4Pu.push_pole η
  have h11 : α.run 1 = N11_4Pu.push η g.finish := by
    have e := φr 1 N11_3Fin.I1
    rw [φ1] at e
    rw [e]
    rfl
  have htr : ∀ y ∈ α.trace, ∃ s ∈ I, y = N11_4Pu.push η (g.run s) := by
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨s, hs, e⟩ := hpre u hu
    refine ⟨s, hs, ?_⟩
    rw [← φr s hs, e]
  have hin' : ∀ u ∈ Ioc (0 : ℝ) 1, α.run u ∈ half := by
    intro u hu
    obtain ⟨s, hs, e⟩ := hpre u ⟨hu.1.le, hu.2⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [φ0] at e
      exact hu.1.ne e
    have h := hin s ⟨lt_of_le_of_ne hs.1 hs0.symm, hs.2⟩
    rw [← e, φr s hs]
    exact N11_4Pu.push_half hη.1 hη.2 (hgcl s hs) h.1 h.2
  have hfr : N11_4Ro.square ρ ⊆ EndBox.frame := N11_4Ro.square_frame (by linarith)
  have h0α : α.run 0 ∉ B.F '' N11_4Ro.square ρ := by
    intro h
    have hhalf : α.run 0 ∈ half := harea (image_mono hfr h)
    rw [h01] at hhalf
    obtain ⟨z, hz, e⟩ := hhalf
    have hz' : 0 < z.im := hz
    rcases hstart with h' | h'
    · rw [h'] at e
      rw [OnePoint.coe_injective e, Complex.zero_im] at hz'
      exact lt_irrefl _ hz'
    · rw [h'] at e
      exact OnePoint.coe_ne_infty z e
  have hdiv : ∀ i < T.n, α.run '' Icc (φ (t (i + 1))) (φ (t i)) ⊆ T.patch i := by
    rintro i hi _ ⟨u, hu, rfl⟩
    obtain ⟨s, hs, e⟩ := hsurj _ (htI (i + 1) hi) _ (htI i hi.le) u hu (hanti i hi)
    rw [← e, φr s (hsubI i hi hs)]
    exact m1 i hi (mem_image_of_mem _ hs)
  have henter : ∀ s ∈ I, α.run s ∈ B.F '' N11_4Ro.square ρ → φ (t 1) ≤ s := by
    intro u hu hmem
    by_contra hc
    rw [not_le] at hc
    have key : ∀ k, 1 ≤ k → k ≤ T.n → φ (t k) ≤ u →
        ∃ i, 1 ≤ i ∧ i < T.n ∧ u ∈ Icc (φ (t (i + 1))) (φ (t i)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _ h; exact absurd h (not_le.2 hc)
      | succ m hm ih =>
          intro hmn h
          rcases le_or_gt (φ (t m)) u with h' | h'
          · exact ih (Nat.le_of_succ_le hmn) h'
          · exact ⟨m, hm, Nat.lt_of_succ_le hmn, h, h'.le⟩
    obtain ⟨i, hi1, hin2, hui⟩ := key T.n hn le_rfl (by rw [tn, φ0]; exact hu.1)
    exact Set.disjoint_left.1 (hfar i hi1 hin2) (hdiv i hin2 (mem_image_of_mem _ hui)) hmem
  have hcover : α.trace ⊆ ⋃ i ∈ Iio T.n, T.patch i := by
    rintro _ ⟨u, hu, rfl⟩
    have key : ∀ k ≤ T.n, φ (t k) ≤ u → ∃ i < T.n, u ∈ Icc (φ (t (i + 1))) (φ (t i)) := by
      intro k
      induction k with
      | zero =>
          intro _ h
          rw [t0, φ1] at h
          have hu1 : u = 1 := le_antisymm hu.2 h
          refine ⟨0, hn, ?_, ?_⟩
          · rw [hu1, ← φ1]
            exact φm ((hanti 0 hn).trans_eq t0)
          · rw [hu1, t0, φ1]
      | succ m ih =>
          intro hmn h
          rcases le_or_gt (φ (t m)) u with h' | h'
          · exact ih (Nat.le_of_succ_le hmn) h'
          · exact ⟨m, Nat.lt_of_succ_le hmn, h, h'.le⟩
    obtain ⟨i, hi, hui⟩ := key T.n le_rfl (by rw [tn, φ0]; exact hu.1)
    refine mem_iUnion₂.2 ⟨i, hi, hdiv i hi ⟨u, hui, ?_⟩⟩
    simp [Curve.run, hu]
  refine ⟨hη.2, hcover, ?_⟩
  obtain ⟨δ, hδ, H⟩ := N11_4Ro.exists_route B hF T hT α hα hin' hρ0 hρ (by
      refine Set.disjoint_left.2 fun y hy hyE => ?_
      obtain ⟨s, hs, rfl⟩ := htr y hy
      exact m2 (mem_image_of_mem _ hs) hyE) h0α (h11 ▸ m3 rfl) harea (fun i => φ (t i))
    (by rw [t0, φ1]) (by rw [tn, φ0]) (fun i hi => φm (hanti i hi)) hdiv henter hsq
  refine ⟨δ, hδ, fun x hx hxt => ?_⟩
  obtain ⟨r, r1, r2, r3, r4, r5, r6, r7, a, r8, r9⟩ := H x hx hxt
  have hs : α.start = g.start := by
    rw [← h01]
    rfl
  exact ⟨r, r1, r2.trans hs, r3, r4, r5, r6, r7, a, r8, r9⟩

end IGBlueprint.Lib.N11_4Wi
