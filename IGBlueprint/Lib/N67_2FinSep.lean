import IGBlueprint.Lib.N51_3FinPol
import IGBlueprint.Lib.N64_5FinHal
import IGBlueprint.Lib.N64_5FinImg
import IGBlueprint.Lib.N64_5FinWek
import IGBlueprint.Lib.N67_2FinCel

/-!
# Node 67.2: the real points of a bank

`no_cross`: a connected set which joins a real point to infinity meets each compact connected set which contains real points on both sides of it.
`dir`: so a simple curve of the closed half-plane from `0` to infinity visits the points of a ray outwards.
`side_real`: if the rim of a band contains all real points near `x`, and `x` is on the ray of the side `s`, then `x` is on the bank `s`. Otherwise
the other bank runs along the ray near `x`, outwards by `dir`, and this is excluded by the sides (`side_agree`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N64_5Fin (Weak Trk side_agree half_chart)

local notation "I" => unitInterval

theorem ne_pole {S : Set Sph} (hp : pole ∉ S) {x : Sph} (hx : x ∈ S) : ∃ z : ℂ, pt z = x :=
  OnePoint.ne_infty_iff_exists.1 fun h => hp (by rw [show pole = x from h.symm]; exact hx)

theorem pre_conn {S : Set Sph} (hS : IsPreconnected S) (hp : pole ∉ S) : IsPreconnected (pt ⁻¹' S) :=
  hS.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap fun _ hx => ne_pole hp hx

theorem pre_comp {M : Set Sph} (hM : IsClosed M) (hp : pole ∉ M) : IsCompact (pt ⁻¹' M) := by
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_iff]
  have : (OnePoint.some : ℂ → Sph) '' (pt ⁻¹' M) = M := image_preimage_eq_iff.2 fun x hx => ne_pole hp hx
  rw [this]; exact hM.isCompact

/-- **A set between two real points separates.** -/
theorem no_cross {M S : Set Sph} (hM : IsClosed M) (hMc : IsPreconnected M) (hMh : M ⊆ closure half) (hMp : pole ∉ M) (hS : IsPreconnected S)
    (hSh : S ⊆ closure half) (hSp : pole ∉ S) (hSc : pole ∈ closure S) (hd : Disjoint S M) {a y b : ℝ} (ha : realPt a ∈ M) (hb : realPt b ∈ M)
    (hy : realPt y ∈ S) (hay : a < y) (hyb : y < b) : False := by
  obtain ⟨R, hR⟩ := (pre_comp hM hMp).isBounded.exists_norm_le
  obtain ⟨p, hp, hpS⟩ := mem_closure_iff_nhds.1 hSc _ (N15_3Acc.nhds_pole_of (R + 1))
  rcases hp with rfl | ⟨w, hw, rfl⟩
  · exact hSp hpS
  · have h1 := N51_3Fin.cross (pre_comp hM hMp) (pre_conn hMc hMp) (fun z hz => N1_1.mem_closure_half (hMh hz)) (a := a) (u := y) (b := b) ha hb hay hyb
      (pre_conn hS hSp) (fun z hz => N1_1.mem_closure_half (hSh hz)) hy (disjoint_left.2 fun z h1 h2 => disjoint_left.1 hd h1 h2)
      (R := R + 1) (fun z hz => by linarith [hR z hz]) (w := w) hpS
    exact hw (mem_closedBall_zero_iff.2 h1.le)

/-- The times of a simple curve are continuous. -/
theorem time_cont {c : Curve} (hc : c.Simple) : ContinuousOn (fun x => c.firstTime {x}) c.trace := by
  refine continuousOn_iff_isClosed.2 fun S hS => ?_
  refine ⟨c.run '' (S ∩ I), ((isCompact_Icc.inter_left hS).image (N17_2Window.continuous_run c)).isClosed, ?_⟩
  ext x; constructor
  · rintro ⟨h1, t, ht, rfl⟩
    refine ⟨⟨t, ⟨?_, ht⟩, rfl⟩, run_mem c ht⟩
    have := h1; rwa [mem_preimage, N15_1.firstTime_run hc ht] at this
  · rintro ⟨⟨t, ht, rfl⟩, h2⟩
    exact ⟨by rw [mem_preimage, N15_1.firstTime_run hc ht.2]; exact ht.1, h2⟩

variable {c : Curve} {s : Side} {t₁ t₂ y₁ y₂ : ℝ}

theorem real_pole (y : ℝ) : realPt y ≠ pole := OnePoint.coe_ne_infty _

/-- **A simple curve from `0` to infinity visits a ray outwards.** -/
theorem dir (hc : c.Simple) (h0 : c.start = pt 0) (h1 : c.finish = pole) (hh : c.trace ⊆ closure half) (hy₁ : 0 < s.sign * y₁)
    (hy : s.sign * y₁ < s.sign * y₂) (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (e₁ : c.run t₁ = realPt y₁) (e₂ : c.run t₂ = realPt y₂) : t₁ < t₂ := by
  by_contra! hle
  have hlt : t₂ < t₁ := hle.lt_of_ne fun e => by
    rw [← e, e₂] at e₁
    have := OnePoint.coe_injective e₁
    rw [Complex.ofReal_injective this] at hy; exact lt_irrefl _ hy
  have ht : t₁ < 1 := ht₁.2.lt_of_ne fun e => by rw [e] at e₁; exact real_pole _ (e₁.symm.trans h1)
  have hcr := N17_2Window.continuous_run c
  have h1' : c.run 1 = pole := h1
  have hsub : c.run '' Ico t₁ 1 ⊆ c.trace := image_mono fun x hx => ⟨ht₁.1.trans hx.1, hx.2.le⟩
  have hM0 : realPt 0 ∈ c.run '' Icc 0 t₂ := ⟨0, ⟨le_rfl, ht₂.1⟩, h0.trans N7_3Fin.realPt_zero.symm⟩
  have hM2 : realPt y₂ ∈ c.run '' Icc 0 t₂ := ⟨t₂, ⟨ht₂.1, le_rfl⟩, e₂⟩
  have key : ∀ {a b : ℝ}, realPt a ∈ c.run '' Icc 0 t₂ → realPt b ∈ c.run '' Icc 0 t₂ → a < y₁ → y₁ < b → False := fun ha hb h2 h3 =>
    no_cross (N64_5Fin.closed_run c 0 t₂) (N64_5Fin.conn_run c 0 t₂) ((image_mono (Icc_subset_Icc_right ht₂.2)).trans hh)
      (by rintro ⟨t, h4, e⟩
          have := hc ⟨h4.1, h4.2.trans ht₂.2⟩ mem1 (e.trans h1'.symm)
          linarith [h4.2])
      (isPreconnected_Ico.image c.run hcr.continuousOn) (hsub.trans hh)
      (by rintro ⟨t, h4, e⟩
          exact h4.2.ne (hc ⟨ht₁.1.trans h4.1, h4.2.le⟩ mem1 (e.trans h1'.symm)))
      (by rw [← h1']; exact image_closure_subset_closure_image hcr ⟨1, by rw [closure_Ico ht.ne]; exact ⟨ht.le, le_rfl⟩, rfl⟩)
      (disjoint_left.2 fun x hx hx' => by
        obtain ⟨t, h4, rfl⟩ := hx
        obtain ⟨t', h5, e⟩ := hx'
        have := hc ⟨h5.1, h5.2.trans ht₂.2⟩ ⟨ht₁.1.trans h4.1, h4.2.le⟩ e
        linarith [h4.1, h5.2])
      ha hb ⟨t₁, ⟨le_rfl, ht⟩, e₁⟩ h2 h3
  cases s
  · simp only [Side.sign] at hy₁ hy
    exact key hM2 hM0 (by linarith) (by linarith)
  · simp only [Side.sign] at hy₁ hy
    exact key hM0 hM2 (by linarith) (by linarith)

/-- The segment of the ray between two visited points. -/
theorem seg_run (hc : c.Simple) (h0 : c.start = pt 0) (h1 : c.finish = pole) (hh : c.trace ⊆ closure half) (hy₁ : 0 < y₁)
    (hs : ∀ y ∈ Icc y₁ y₂, realPt (s.sign * y) ∈ c.trace) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc y₁ y₂) ∧ StrictMonoOn τ (Icc y₁ y₂) ∧ ∀ y ∈ Icc y₁ y₂, τ y ∈ I ∧ c.run (τ y) = realPt (s.sign * y) := by
  have hrc : Continuous fun y : ℝ => realPt (s.sign * y) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
  have hss : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hrun : ∀ y ∈ Icc y₁ y₂, c.firstTime {realPt (s.sign * y)} ∈ I ∧ c.run (c.firstTime {realPt (s.sign * y)}) = realPt (s.sign * y) := fun y hy' => by
    obtain ⟨t, ht, e⟩ := hs y hy'
    rw [← e, N15_1.firstTime_run hc ht]; exact ⟨ht, rfl⟩
  refine ⟨fun y => c.firstTime {realPt (s.sign * y)}, (time_cont hc).comp hrc.continuousOn hs, fun a ha b hb hab => ?_, hrun⟩
  refine dir (s := s) hc h0 h1 hh (y₁ := s.sign * a) (y₂ := s.sign * b) ?_ ?_ (hrun a ha).1 (hrun b hb).1 (hrun a ha).2 (hrun b hb).2
  · rw [← mul_assoc, hss, one_mul]; exact hy₁.trans_le ha.1
  · rw [← mul_assoc, ← mul_assoc, hss, one_mul, one_mul]; exact hab

/-- **The points of a ray on the rim are on the bank of its side.** -/
theorem side_real {Z : BankPair} {X : Curve} (hZ : Z.ordered X) (hX₀ : X.start = pole) (hX₁ : X.finish = pt 0) (hr : Z.rim ⊆ closure half)
    (hU : ∀ C ∈ Z.disks, C.U ⊆ half) {x : ℝ} (hx : 0 < x) (h : ∀ᶠ y in 𝓝 x, realPt (s.sign * y) ∈ Z.rim) : realPt (s.sign * x) ∈ (Z s).trace := by
  by_contra hn
  have hrc : Continuous fun y : ℝ => realPt (s.sign * y) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
  have hw := N64_5Fin.weak_of hZ
  obtain ⟨hb, b0, b1⟩ := hZ.1 s.opp
  have b0 := b0.trans hX₁
  have b1 := b1.trans hX₀
  have hsub : ∀ s, (Z s).trace ⊆ Z.rim := fun s => by cases s; exacts [subset_union_left, subset_union_right]
  have hbh : (Z s.opp).trace ⊆ closure half := (hsub _).trans hr
  have hoff : ∀ᶠ y in 𝓝 x, realPt (s.sign * y) ∈ (Z s.opp).trace ∧ realPt (s.sign * y) ∉ (Z s).trace := by
    filter_upwards [h, hrc.continuousAt.eventually ((N4_1.isCompact_trace (Z s)).isClosed.isOpen_compl.mem_nhds hn)] with y h1 h2
    refine ⟨?_, h2⟩
    cases s
    · exact h1.resolve_left h2
    · exact h1.resolve_right h2
  obtain ⟨t, ht, e⟩ := hoff.self_of_nhds.1
  have hcon : (Z s.opp).run t ∉ Z.contacts := fun h1 => hn (by rw [← e]; cases s; exacts [h1.1, h1.2])
  obtain ⟨C, hC, hCt⟩ := hw.edge s.opp t ht hcon
  obtain ⟨l, hl, u, hu, hlu, el, eu, eo⟩ := N47_2Fin.edge_times hb hC
  rw [eo] at hCt
  have htl := (N64_5Fin.mem_run_Ioo hb hl hu ht).1 hCt
  -- a small interval
  have hcl : ∀ᶠ y in 𝓝 x, realPt (s.sign * y) ∈ (Z s.opp).run '' Ioo l u := by
    have h1 : ((Z s.opp).run '' (Icc 0 l ∪ Icc u 1))ᶜ ∈ 𝓝 (realPt (s.sign * x)) :=
      ((isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run _)).isClosed.isOpen_compl.mem_nhds (by
        rintro ⟨r, hr', e'⟩
        have h2 : r = t := hb (hr'.elim (fun h => ⟨h.1, h.2.trans hl.2⟩) fun h => ⟨hu.1.trans h.1, h.2⟩) ht (e'.trans e.symm)
        rw [h2] at hr'
        exact hr'.elim (fun h => absurd h.2 (not_le.2 htl.1)) fun h => absurd h.1 (not_le.2 htl.2))
    filter_upwards [hoff, hrc.continuousAt.eventually h1] with y h2 h3
    obtain ⟨r, hr', e'⟩ := h2.1
    refine ⟨r, ⟨?_, ?_⟩, e'⟩
    · by_contra! h4; exact h3 ⟨r, Or.inl ⟨hr'.1, h4⟩, e'⟩
    · by_contra! h4; exact h3 ⟨r, Or.inr ⟨h4, hr'.2⟩, e'⟩
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 hcl
  set y₁ := max (x / 2) (x - δ / 2) with hy₁
  set y₂ := x + δ / 2 with hy₂
  have h1 : 0 < y₁ := (by positivity : 0 < x / 2).trans_le (le_max_left _ _)
  have h2 : y₁ < y₂ := max_lt (by linarith) (by linarith)
  have h3 : ∀ y ∈ Icc y₁ y₂, realPt (s.sign * y) ∈ (Z s.opp).run '' Ioo l u := fun y hy => hd (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right (x / 2) (x - δ / 2)).trans hy.1, hy.2])
  obtain ⟨τ, a1, a2, a3⟩ := seg_run (s := s) (y₂ := y₂) hb b0 b1 hbh h1 fun y hy => by
    obtain ⟨r, hr, e'⟩ := h3 y hy
    exact ⟨r, ⟨hl.1.trans hr.1.le, hr.2.le.trans hu.2⟩, e'⟩
  obtain ⟨R, hR, r0, r1, rO⟩ := N64_5Fin.ray_curve s
  have rT : ∀ y : ℝ, 0 < y → realPt (s.sign * y) ∈ R.openTrace := fun y hy => by rw [rO]; exact ⟨_, N47_2Fin.sign_ray hy, rfl⟩
  have rh : R.trace ⊆ closure half := by
    rintro _ ⟨r, hr', rfl⟩
    rcases eq_or_lt_of_le hr'.1 with h4 | h4
    · rw [← h4]; rw [show R.run 0 = pt 0 from r0, ← N7_3Fin.realPt_zero]; exact N9_8.realPt_mem_closure_half 0
    rcases eq_or_lt_of_le hr'.2 with h5 | h5
    · rw [h5]; rw [show R.run 1 = pole from r1]; exact N17_2Chart.pole_mem
    · have : R.run r ∈ R.openTrace := ⟨r, ⟨h4, h5⟩, rfl⟩
      rw [rO] at this
      obtain ⟨y, -, e'⟩ := this
      rw [← e']; exact N9_8.realPt_mem_closure_half y
  obtain ⟨ρ, c1, c2, c3⟩ := seg_run (s := s) (y₂ := y₂) hR r0 r1 rh h1 fun y hy => by
    obtain ⟨r, hr', e'⟩ := rT y (h1.trans_le hy.1)
    exact ⟨r, ⟨hr'.1.le, hr'.2.le⟩, e'⟩
  have m1 : y₁ ∈ Icc y₁ y₂ := ⟨le_rfl, h2.le⟩
  have m2 : y₂ ∈ Icc y₁ y₂ := ⟨h2.le, le_rfl⟩
  have hsur : ∀ r ∈ Icc (ρ y₁) (ρ y₂), ∃ y ∈ Icc y₁ y₂, ρ y = r := fun r hr => intermediate_value_Icc h2.le c1 hr
  have htim : ∀ y ∈ Icc y₁ y₂, (Z s.opp).firstTime {R.run (ρ y)} = τ y := fun y hy => by
    rw [(c3 y hy).2, ← (a3 y hy).2, N15_1.firstTime_run hb (a3 y hy).1]
  have T : Trk id R (ρ y₁) (ρ y₂) (Z s.opp) (τ y₁) (τ y₂) fun r => (Z s.opp).firstTime {R.run r} := by
    refine ⟨c2 m1 m2 h2, (c3 _ m1).1, (c3 _ m2).1, (a3 _ m1).1, (a3 _ m2).1, ?_, ?_, htim _ m1, htim _ m2, ?_⟩
    · refine (time_cont hb).comp (N17_2Window.continuous_run R).continuousOn fun r hr => ?_
      obtain ⟨y, hy, rfl⟩ := hsur r hr
      rw [(c3 y hy).2, ← (a3 y hy).2]; exact run_mem _ (a3 y hy).1
    · intro r hr r' hr' hrr
      obtain ⟨y, hy, rfl⟩ := hsur r hr
      obtain ⟨y', hy', rfl⟩ := hsur r' hr'
      show (Z s.opp).firstTime {R.run (ρ y)} < (Z s.opp).firstTime {R.run (ρ y')}
      rw [htim y hy, htim y' hy']
      exact a2 hy hy' ((c2.lt_iff_lt hy hy').1 hrr)
    · intro r hr
      obtain ⟨y, hy, rfl⟩ := hsur r hr
      show (Z s.opp).run ((Z s.opp).firstTime {R.run (ρ y)}) = R.run (ρ y)
      rw [htim y hy, (a3 y hy).2, (c3 y hy).2]
  obtain ⟨ψ, P⟩ := Trk.of_part hb hl hu hlu
  have hlt : ∀ y ∈ Icc y₁ y₂, τ y ∈ Ioo l u := fun y hy => by
    have := h3 y hy
    rw [← (a3 y hy).2] at this
    exact (N64_5Fin.mem_run_Ioo hb hl hu (a3 y hy).1).1 this
  have hlt' := fun y hy => Ioo_subset_Icc_self (hlt y hy)
  obtain ⟨χ, T'⟩ := (T.comp (P.sub (hlt' _ m1) (hlt' _ m2) (a2 m1 m2 h2))).inv
  have ho := P.image
  rw [image_id] at ho
  have hCU := hU C hC
  obtain ⟨-, -, -, f, hf, hfb⟩ := hC
  have hR0 : ρ y₁ ≠ 0 := fun h4 => by
    have h5 := (c3 _ m1).2
    rw [h4, show R.run 0 = pt 0 from r0, ← N7_3Fin.realPt_zero] at h5
    have h6 := Complex.ofReal_injective (OnePoint.coe_injective h5)
    cases s <;> simp [Side.sign] at h6 <;> linarith
  have hR1 : ρ y₂ ≠ 1 := fun h4 => by
    have h5 := (c3 _ m2).2
    rw [h4, show R.run 1 = pole from r1] at h5
    exact real_pole _ h5.symm
  have key := side_agree (a := (Z s.opp).part l u) (b := R) (N4_5B.simple_part hb hl.1 hlu hu.2) hR (f := f) (h := id) (s := s.opp) (s' := s)
    (by rw [N60_4Fin.part_start, N60_4Fin.part_finish, el, eu]; exact hf) (by rw [hfb s.opp, eo]; exact ho.symm)
    (by rw [r0, r1]; exact half_chart.1) (by rw [half_chart.2, rO]) hCU (fun h4 => N17_2Comp.pole_not_mem_half h4) T'
    (P.mapsO (hlt _ m1)).1 (P.mapsO (hlt _ m2)).2 ((c3 _ m1).1.1.lt_of_ne' hR0) ((c3 _ m2).1.2.lt_of_ne hR1)
  cases s <;> exact absurd key (by decide)

end IGBlueprint.Lib.N67_2Fin
