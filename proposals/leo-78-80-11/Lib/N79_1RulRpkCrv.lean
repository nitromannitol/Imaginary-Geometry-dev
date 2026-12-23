import IGBlueprint.Lib.N79_1CloExt
import IGBlueprint.Lib.N79_1PosOpnPts

/-!
# `PickStep`, the curves

`go_on2`: a simple curve which follows rays near each of its times has a common piece with `S`. If these rays do not branch from `S`, and `S`
does not end where the curve runs, the curve goes on with `S`, from the same time of `S`.
`exists_time`: the clock of a common piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Rul.Rpk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Clo
open IGBlueprint.Lib.N79_1Pos (ApartRays further_of_rays run_common part_of_run part_subarc subarc_eq)
open IGBlueprint.Lib.N63_1Fin (subarc_trans)

attribute [-instance] curveTopology

/-- `go_prefix`, with the rays which `A` follows near its times in place of `NoBranch` for `A`. -/
theorem go_prefix2 {A S : Curve} (hA : A.Simple) (hS : LocSimple S) {y q : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) (hq : q ∈ Ioc (0:ℝ) 1)
    (he : A.part 0 y = S.part 0 q) (hn : ∀ t ∈ Ioo (0:ℝ) 1, ∃ a b Q, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ (A.part a b).subarc Q ∧ ApartRays Q S) {D : Set Sph}
    (hD : A.trace ⊆ D) (hf : S.finish ∉ D) : ∃ b ∈ Ioc (0:ℝ) 1, S.part 0 b = A := by
  set c := q / y with hc
  have hcp : 0 < c := div_pos hq.1 hy.1
  set M : Set ℝ := {t | t ∈ Icc y 1 ∧ c * t ≤ 1 ∧ ∀ s ∈ Icc (0:ℝ) t, A.run s = S.run (c * s)} with hM
  have hyM : y ∈ M := by
    refine ⟨⟨le_rfl, hy.2⟩, by rw [hc, div_mul_cancel₀ _ hy.1.ne']; exact hq.2, fun s hs => ?_⟩
    have h := run_common ⟨hy.1.le, hy.2⟩ ⟨hq.1.le, hq.2⟩ he (s := s / y) ⟨div_nonneg hs.1 hy.1.le, (div_le_one hy.1).2 hs.2⟩
    rw [mul_div_cancel₀ _ hy.1.ne'] at h
    rw [h]; congr 1; rw [hc]; field_simp
  have hbd : BddAbove M := ⟨1, fun t ht => ht.1.2⟩
  set τ := sSup M with hτ
  have hτ1 : τ ∈ Icc y 1 := ⟨le_csSup hbd hyM, csSup_le ⟨_, hyM⟩ fun t ht => ht.1.2⟩
  have hτp : 0 < τ := hy.1.trans_le hτ1.1
  have hlt : ∀ s ∈ Ico (0 : ℝ) τ, A.run s = S.run (c * s) := by
    intro s hs'
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨_, hyM⟩ hs'.2
    exact ht.2.2 s ⟨hs'.1, hst.le⟩
  have hcτ : c * τ ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hcp]
    exact csSup_le ⟨_, hyM⟩ fun t ht => by rw [le_div_iff₀ hcp, mul_comm]; exact ht.2.1
  have hAc := N17_2Window.continuous_run A
  have hSc := N17_2Window.continuous_run S
  have hτS : A.run τ = S.run (c * τ) := by
    have hcl : IsClosed {s : ℝ | A.run s = S.run (c * s)} := isClosed_eq hAc (hSc.comp (continuous_const.mul continuous_id))
    have : τ ∈ closure (Ico (0 : ℝ) τ) := by rw [closure_Ico hτp.ne]; exact ⟨hτp.le, le_rfl⟩
    exact closure_minimal hlt hcl this
  have hall : ∀ s ∈ Icc (0 : ℝ) τ, A.run s = S.run (c * s) := fun s hs => by
    rcases hs.2.eq_or_lt with h | h
    · rw [h]; exact hτS
    · exact hlt s ⟨hs.1, h⟩
  rcases hτ1.2.eq_or_lt with h1 | h1
  · -- the whole curve
    refine ⟨c, ⟨hcp, by rwa [h1, mul_one] at hcτ⟩, ?_⟩
    have h2 := part_of_run (A := A) (G := S) hτp.le hall
    rw [h1, mul_one, N1_1.part_zero_one] at h2
    exact h2.symm
  · exfalso
    set q₁ := c * τ with hq₁
    have hq1 : 0 < q₁ := mul_pos hcp hτp
    have hq2 : q₁ < 1 := by
      refine lt_of_le_of_ne hcτ fun e => hf ?_
      show S.run 1 ∈ D
      rw [← e, ← hτS]; exact hD ⟨τ, ⟨hτp.le, hτ1.2⟩, rfl⟩
    have hinj : InjOn S.run (Icc 0 q₁) := by
      have hs : ∀ v ∈ Icc (0:ℝ) q₁, v / c ∈ Icc (0:ℝ) τ ∧ c * (v / c) = v := fun v hv =>
        ⟨⟨div_nonneg hv.1 hcp.le, (div_le_iff₀ hcp).2 (by rw [mul_comm]; exact hv.2)⟩, mul_div_cancel₀ _ hcp.ne'⟩
      intro v hv w hw e
      obtain ⟨a1, a2⟩ := hs v hv
      obtain ⟨b1, b2⟩ := hs w hw
      rw [← a2, ← b2, ← hall _ a1, ← hall _ b1] at e
      have := hA ⟨a1.1, a1.2.trans hτ1.2⟩ ⟨b1.1, b1.2.trans hτ1.2⟩ e
      rw [← a2, ← b2, this]
    obtain ⟨b, hb1, hb2, hb⟩ := inj_more hS ⟨hq1, hq2⟩ hinj
    have hb0 : 0 < b := hq1.trans hb1
    have hbI : b ∈ Icc (0:ℝ) 1 := ⟨hb0.le, hb2.le⟩
    set S' := S.part 0 b with hS'
    have hrun : ∀ s ∈ Icc (0:ℝ) 1, S'.run s = S.run (b * s) := fun s hs => N48_3Fin.part_run S hbI hs
    have hSs : S'.Simple := fun v hv w hw e => by
      rw [hrun v hv, hrun w hw] at e
      exact mul_left_cancel₀ hb0.ne' (hb ⟨mul_nonneg hb0.le hv.1, mul_le_of_le_one_right hb0.le hv.2⟩
        ⟨mul_nonneg hb0.le hw.1, mul_le_of_le_one_right hb0.le hw.2⟩ e)
    set c' := c / b with hc'
    have hbc : b * c' = c := mul_div_cancel₀ _ hb0.ne'
    have hcp' : 0 < c' := div_pos hcp hb0
    have hu1 : c' * τ < 1 := by rw [hc', div_mul_eq_mul_div, div_lt_one hb0]; exact hb1
    have hrun' : ∀ s ∈ Icc (0:ℝ) τ, A.run s = S'.run (c' * s) := fun s hs => by
      rw [hrun _ ⟨mul_nonneg hcp'.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hcp'.le).trans hu1.le⟩, ← mul_assoc, hbc]
      exact hall s hs
    have hcom := part_of_run (A := A) (G := S') hτp.le hrun'
    obtain ⟨a₀, b₀, Q, n1, n2, n3, n4, n5, n6⟩ := hn τ ⟨hτp, h1⟩
    obtain ⟨t', ht', u', hu', h3⟩ := further_of_rays hA hSs ⟨hτp, h1⟩ ⟨mul_pos hcp' hτp, hu1⟩ hcom n1 n2 n3 n4 le_rfl
      (mul_pos hcp' hτp) hu1 le_rfl n5 (S := S) ⟨0, ⟨le_rfl, zero_le_one⟩, b, hbI, by rw [N1_1.part_zero_one]⟩ n6
    have ht0 : 0 < t' := hτp.trans ht'.1
    have hu0 : 0 < u' := (mul_pos hcp' hτp).trans hu'.1
    have hr : τ / t' ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hτp.le ht0.le, (div_le_one ht0).2 ht'.1.le⟩
    have h4 := run_common ⟨ht0.le, ht'.2⟩ ⟨hu0.le, hu'.2⟩ h3 hr
    rw [mul_div_cancel₀ _ ht0.ne', hrun' τ ⟨hτp.le, le_rfl⟩] at h4
    have h5 := hSs ⟨(mul_pos hcp' hτp).le, hu1.le⟩ ⟨mul_nonneg hu0.le hr.1, (mul_le_of_le_one_right hu0.le hr.2).trans hu'.2⟩ h4
    have h6 : u' = c' * t' := by
      field_simp at h5
      exact h5.symm
    have hmem : t' ∈ M := by
      refine ⟨⟨hτ1.1.trans ht'.1.le, ht'.2⟩, ?_, fun s hs => ?_⟩
      · rw [← hbc, mul_assoc, ← h6]
        exact (mul_le_of_le_one_right hb0.le hu'.2).trans hb2.le
      · have hs' : s / t' ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 ht0.le, (div_le_one ht0).2 hs.2⟩
        have h7 := run_common ⟨ht0.le, ht'.2⟩ ⟨hu0.le, hu'.2⟩ h3 hs'
        rw [mul_div_cancel₀ _ ht0.ne', h6, mul_assoc, mul_div_cancel₀ _ ht0.ne', hrun _ ⟨mul_nonneg hcp'.le hs.1, ?_⟩, ← mul_assoc, hbc] at h7
        · exact h7
        · exact (mul_le_mul_of_nonneg_left hs.2 hcp'.le).trans (h6 ▸ hu'.2)
    exact absurd (le_csSup hbd hmem) (not_le.2 ht'.1)

/-- **The curves go on together**, from the time `p` of `S`. -/
theorem go_on2 {A S : Curve} (hA : A.Simple) (hS : LocSimple S) {x y z p q : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y ≤ z) (hz : z ≤ 1)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (he : S.part p q = A.part x y)
    (hn : ∀ t ∈ Ioo x z, ∃ a b Q, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧ (A.part a b).subarc Q ∧ ApartRays Q S)
    {D : Set Sph} (hD : A.run '' Icc x z ⊆ D) (hf : S.finish ∉ D) : ∃ q', p < q' ∧ q' ≤ 1 ∧ S.part p q' = A.part x z := by
  have hxz : x < z := hxy.trans_le hyz
  have hp1 : p < 1 := hpq.trans_le hq
  obtain ⟨k, hk⟩ := part_clock (locSimple_of_simple hA) hx hxz hz
  obtain ⟨l, hl⟩ := part_clock hS hp hp1 le_rfl
  have mx : x ∈ Icc x z := ⟨le_rfl, hxz.le⟩
  have mz : z ∈ Icc x z := ⟨hxz.le, le_rfl⟩
  have my : y ∈ Icc x z := ⟨hxy.le, hyz⟩
  have mp : p ∈ Icc p 1 := ⟨le_rfl, hp1.le⟩
  have mq : q ∈ Icc p 1 := ⟨hpq.le, hq⟩
  have m1 : (1:ℝ) ∈ Icc p 1 := ⟨hp1.le, le_rfl⟩
  have h1 := hk.part x mx y my hxy.le
  have h2 := hl.part p mp q mq hpq.le
  rw [hk.left] at h1
  rw [hl.left] at h2
  have ky : k y ∈ Ioc (0:ℝ) 1 := ⟨by rw [← hk.left]; exact hk.mono mx my hxy, (hk.mem y my).2⟩
  have lq : l q ∈ Ioc (0:ℝ) 1 := ⟨by rw [← hl.left]; exact hl.mono mp mq hpq, (hl.mem q mq).2⟩
  obtain ⟨b, hb, e⟩ := go_prefix2 (A := A.part x z) (S := S.part p 1) (N4_5B.simple_part hA hx hxz hz) (hl.loc hS hp hp1 le_rfl) ky lq
    (by rw [h1, h2, he]) (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := hk.surj x mx z mz hxz.le t (by rw [hk.left, hk.right]; exact Ioo_subset_Icc_self ht)
      have s1 : x < s := (hk.mono.lt_iff_lt mx hs).1 (by rw [hk.left]; exact ht.1)
      have s2 : s < z := (hk.mono.lt_iff_lt hs mz).1 (by rw [hk.right]; exact ht.2)
      obtain ⟨a, b, Q, n1, n2, n3, n4, n5, n6⟩ := hn s ⟨s1, s2⟩
      have a1 : max a x < s := max_lt n2 s1
      have b1 : s < min b z := lt_min n3 s2
      have ma : max a x ∈ Icc x z := ⟨le_max_right _ _, (a1.trans s2).le⟩
      have mb : min b z ∈ Icc x z := ⟨(s1.trans b1).le, min_le_right _ _⟩
      refine ⟨k (max a x), k (min b z), Q, (hk.mem _ ma).1, hk.mono ma hs a1, hk.mono hs mb b1, (hk.mem _ mb).2, ?_, ?_⟩
      · rw [hk.part _ ma _ mb (a1.trans b1).le]
        exact subarc_trans (part_subarc A (le_max_left _ _) (a1.trans b1).le (min_le_left _ _) (n2.trans n3)) n5
      · intro u v u' v' c1 c2 c3 c4 c5 c6 c7 c8
        obtain ⟨r, hr, rfl⟩ := hl.surj p mp 1 m1 hp1.le u' (by rw [hl.left, hl.right]; exact ⟨c4, c5.le.trans c6⟩)
        obtain ⟨r', hr', rfl⟩ := hl.surj p mp 1 m1 hp1.le v' (by rw [hl.left, hl.right]; exact ⟨c4.trans c5.le, c6⟩)
        have hrr : r < r' := (hl.mono.lt_iff_lt hr hr').1 c5
        rw [hl.part r hr r' hr' hrr.le] at c8 ⊢
        exact n6 u v r r' c1 c2 c3 (hp.trans hr.1) hrr hr'.2 c7 c8)
    (D := D) (by rw [N15_1.trace_part A hx hxz.le hz]; exact hD) (by rw [N31_6.finish_part]; exact hf)
  obtain ⟨q', hq', rfl⟩ := hl.surj p mp 1 m1 hp1.le b (by rw [hl.left, hl.right]; exact Ioc_subset_Icc_self hb)
  have h3 := hl.part p mp q' hq' hq'.1
  rw [hl.left, e] at h3
  exact ⟨q', (hl.mono.lt_iff_lt mp hq').1 (by rw [hl.left]; exact hb.1), hq'.2, h3.symm⟩

/-- **The clock of a common piece**, and the ray has no double point there. -/
theorem exists_time {A R : Curve} (hA : A.Simple) (hR : LocSimple R) {x y p q : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (he : R.part p q = A.part x y) :
    InjOn R.run (Icc p q) ∧ ∃ τ : ℝ → ℝ, StrictMonoOn τ (Icc x y) ∧ ContinuousOn τ (Ioo x y) ∧ MapsTo τ (Icc x y) (Icc p q) ∧
      ∀ s ∈ Icc x y, A.run s = R.run (τ s) := by
  obtain ⟨k, hk⟩ := part_clock (locSimple_of_simple hA) hx hxy hy
  obtain ⟨l, hl⟩ := part_clock hR hp hpq hq
  have mx : x ∈ Icc x y := ⟨le_rfl, hxy.le⟩
  have my : y ∈ Icc x y := ⟨hxy.le, le_rfl⟩
  have mp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have mq : q ∈ Icc p q := ⟨hpq.le, le_rfl⟩
  have hs := N4_5B.simple_part hA hx hxy hy
  have h1 : ∀ s, ∃ r, s ∈ Icc x y → r ∈ Icc p q ∧ l r = k s := fun s => by
    by_cases h : s ∈ Icc x y
    · obtain ⟨r, hr, e⟩ := hl.surj p mp q mq hpq.le (k s) (by rw [hl.left, hl.right]; exact hk.mem s h)
      exact ⟨r, fun _ => ⟨hr, e⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose τ hτ using h1
  have hm : StrictMonoOn τ (Icc x y) := fun s hs t ht hst =>
    (hl.mono.lt_iff_lt (hτ s hs).1 (hτ t ht).1).1 (by rw [(hτ s hs).2, (hτ t ht).2]; exact hk.mono hs ht hst)
  have hsu : SurjOn τ (Icc x y) (Icc p q) := fun r hr => by
    obtain ⟨s, hs, e⟩ := hk.surj x mx y my hxy.le (l r) (by rw [hk.left, hk.right]; exact hl.mem r hr)
    exact ⟨s, hs, hl.mono.injOn (hτ s hs).1 hr ((hτ s hs).2.trans e)⟩
  refine ⟨fun r hr r' hr' e => ?_, τ, hm, fun s hs => ContinuousAt.continuousWithinAt ?_, fun s hs => (hτ s hs).1, fun s hs => ?_⟩
  · rw [← hl.run r hr, ← hl.run r' hr', he] at e
    exact hl.mono.injOn hr hr' (hs (hl.mem r hr) (hl.mem r' hr') e)
  · have ms := Ioo_subset_Icc_self hs
    refine continuousAt_of_monotoneOn_of_image_mem_nhds hm.monotoneOn (Icc_mem_nhds hs.1 hs.2) (mem_of_superset (Icc_mem_nhds ?_ ?_) hsu)
    · exact (hτ x mx).1.1.trans_lt (hm mx ms hs.1)
    · exact (hm ms my hs.2).trans_le (hτ y my).1.2
  · rw [← hk.run s hs, ← hl.run _ (hτ s hs).1, he, (hτ s hs).2]

end IGBlueprint.Lib.N79_1Rul.Rpk
