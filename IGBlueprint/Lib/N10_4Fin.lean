import IGBlueprint.Lib.N10_4FinSum

/-!
# Node 10.4: uniform clearance in a physical band

`n10_4`: the frozen statement, with no hypotheses. A point of the curve close to the protected bank and far
from the other one is joined to the bank by a small connected set (`join`, `diam_small`). A cutoff of
bounded energy gives a cover of these sets by disks with `∑ r ^ (a / 2)` bounded (`exists_phys`,
`test_cover`). The sets covered by disks of radius below `t` are rarely entered, by the disk estimate of
node 10.1 and `N10_2.cover_bound`; the others lie near boundedly many unit segments of the bank, which the
curve rarely approaches by node 10.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_4Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N10_7Fin (Zp)

/-- The connected sets that join a point to the bank `s`: small, and with cutoff `1`. -/
structure Tie (Φ : SphereMap) (s : Side) (u : ℂ → ℝ) (η : ℝ) (K : Set ℂ) : Prop where
  sub : K ⊆ Sclosed
  conn : IsPreconnected K
  bank : ∃ y ∈ K, y.im = bankCoord s
  one : ∀ ζ ∈ K, rd u (Φ (logPoint ζ)) = 1
  small : ∀ p ∈ K, ∀ q ∈ K, ‖q - p‖ ≤ η

/-- **The part covered by small disks.** -/
theorem small_prob {μ : Measure Curve} [IsProbabilityMeasure μ] {Φ : SphereMap} {s : Side}
    {u : ℂ → ℝ} {η β C T t : ℝ} {S : Set ℂ} {r : ℂ → ℝ} (hβ : 0 < β) (hβ1 : β + β ≤ 1) (hC : 1 ≤ C)
    (hd : ∀ x : ℂ, x.im = bankCoord s → ∀ h ∈ Ioo (0 : ℝ) 1,
      μ.real {c | enters c (ball x h)} ≤ C * h ^ (β + β))
    (hS : S.Countable) (hr : ∀ y ∈ S, 0 < r y) (hsum : Summable fun y : S => r y ^ β)
    (hT : ∑' y : S, r y ^ β ≤ T) :
    μ {c | enters c (⋃₀ {K | Tie Φ s u η K ∧ K ⊆ ⋃ y ∈ {y ∈ S | r y < t}, ball y (r y)})} ≤
      ENNReal.ofReal (C * 3 ^ (β + β) * (t ^ β * T)) := by
  set A := ⋃₀ {K | Tie Φ s u η K ∧ K ⊆ ⋃ y ∈ {y ∈ S | r y < t}, ball y (r y)} with hA
  have h1 : 0 ≤ C * 3 ^ (β + β) := by positivity
  refine (N10_2.cover_bound (A := A) (b := bankCoord s) ?_ hC (by positivity) hβ1
    (fun x _ hx h hh => hd x hx h hh) (S := {y ∈ S | r y < t}) (r := r) (hS.mono (sep_subset _ _))
    (fun y hy => hr y hy.1) (sUnion_subset fun K hK => hK.2)).trans ?_
  · rintro z ⟨K, hK, hz⟩
    obtain ⟨y, hy, hyb⟩ := hK.1.bank
    have hKA : K ⊆ A := subset_sUnion_of_mem hK
    exact ⟨y, hKA hy, hyb, hK.1.conn.subset_connectedComponentIn hz hKA hy⟩
  · rw [ENNReal.ofReal_mul h1]
    gcongr
    exact small_part hr hβ hsum hT

/-- **Node 10.4.** Includes the continuation domain, with newly exposed bank images. -/
theorem n10_4 (k l r : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (b d ε : ℝ) (hb : 0 < b) (hd : 0 < d) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (w : Word) (s : Side) (h : ℝ) (f : SphereMap), w.single l r → w.protects k s →
      ContinuationChart f → (chordal k w).real {c | CloseToBank f s h b d δ c} < ε := by
  obtain ⟨a, C, ha0, ha1, hC1, hdisk⟩ := disk_single hk hl hr
  set β := a / 2 with hβd
  have hβ : 0 < β := by positivity
  have hββ : β + β = a := by rw [hβd]; ring
  obtain ⟨C', hC', hcov⟩ := test_cover hβ
  obtain ⟨M, hM, hphys⟩ := exists_phys hb hd
  set T := C' * M with hTd
  have hT0 : 0 < T := by positivity
  -- the threshold for the radii
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ C * 3 ^ (β + β) * (t ^ β * T) < ε / 2 := by
    have h1 : Tendsto (fun t : ℝ => C * 3 ^ (β + β) * (t ^ β * T)) (𝓝[>] 0) (𝓝 0) := by
      have h2 := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
      rw [Real.zero_rpow hβ.ne'] at h2
      simpa using (h2.mul_const T).const_mul (C * 3 ^ (β + β))
    obtain ⟨t, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (half_pos he))).and self_mem_nhdsWithin).exists
    exact ⟨t, h4, h3⟩
  set R := T ^ (1 / β) + 1 with hR
  have hR0 : 0 < R := by positivity
  set N := ⌈T / t ^ β⌉₊ with hN
  set m := ⌈2 * R⌉₊ + 1 with hm
  set ε' := ε / (2 * (N * m + 1)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨δ', hδ', hnear⟩ := N10_3Fin.clause_two hk hl hr hε0
  set η := min (δ' / 2) 1 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ρ, hρ0, -, hsm⟩ := diam_small hη0
  set δ := min (ρ * d) (min 1 (d / 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, fun w s h f hw hp hf => ?_⟩
  have hΦ := zp_cont hf
  have hP : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  obtain ⟨u, us, uc, u0, u1, uE⟩ := hphys (bankLog f s.opp) h
  obtain ⟨S, q, hS, hq, hsub, hsum, hbd⟩ := hcov hΦ us uc u0 uE
  obtain ⟨F, hF, hFS, hFc⟩ := few_large hq hβ hsum hbd ht0
  set A := ⋃₀ {K | Tie f s u η K ∧ K ⊆ ⋃ y ∈ {y ∈ S | q y < t}, ball y (q y)} with hA
  set G : ℂ × ℕ → Set Curve := fun x => nearUnit s (x.1.re - R + x.2) δ' with hG
  -- the event is covered
  have hev : ∀ c : Curve, c.trace ⊆ closure half → CloseToBank f s h b d δ c →
      c ∈ {c | enters c A} ∪ ⋃ x ∈ F ×ˢ Finset.range m, G x := by
    rintro c hc ⟨z, ⟨hzS, hz⟩, hzh, ⟨x, hx, hxz⟩, hopp⟩
    have hz' : logPoint z ∈ (c.map f).trace := hz
    rw [(N7_3Fin.map_facts hc hΦ.cont).2.2] at hz'
    obtain ⟨p, hpc, hpz⟩ := hz'
    have hδd : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨⟨hlS, hlp⟩, K, hKS, hKc, hKp, hKb, hKn⟩ :=
      join hΦ (hc hpc) hzS hpz hd (by linarith) hopp hx hxz
    have hKd := hsm hΦ hd hopp hKS hKc (fun ζ hζ => ⟨(hKn ζ hζ).1, (hKn ζ hζ).2.1,
      (hKn ζ hζ).2.2.trans_le (min_le_left _ _)⟩)
    have hKu : ∀ ζ ∈ K, rd u (f (logPoint ζ)) = 1 := fun ζ hζ => by
      obtain ⟨h1, h2, h3⟩ := hKn ζ hζ
      have hm' := (lg_spec (hΦ.maps (logPoint_mem (hKS hζ))) h1 h2).1
      rw [rd_eq h1 h2]
      refine u1 _ hm' ?_ fun y hy => ?_
      · have h4 := Complex.abs_re_le_norm (lg (f (logPoint ζ)) - z)
        rw [Complex.sub_re] at h4
        have h5 : |(lg (f (logPoint ζ))).re - h| ≤ |(lg (f (logPoint ζ))).re - z.re| + |z.re - h| :=
          abs_sub_le _ _ _
        linarith
      · have h4 := hopp y hy
        have h5 : ‖z - y‖ ≤ ‖lg (f (logPoint ζ)) - y‖ + ‖lg (f (logPoint ζ)) - z‖ := by
          calc ‖z - y‖ = ‖(lg (f (logPoint ζ)) - y) - (lg (f (logPoint ζ)) - z)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        linarith
    have htie : Tie f s u η K := ⟨hKS, hKc, hKb, hKu, hKd⟩
    have hin : lg p ∈ inStrip c := ⟨hlS, by show logPoint (lg p) ∈ c.trace; rw [hlp]; exact hpc⟩
    by_cases hKs : K ⊆ ⋃ y ∈ {y ∈ S | q y < t}, ball y (q y)
    · exact Or.inl ⟨lg p, hin, mem_sUnion.2 ⟨K, ⟨htie, hKs⟩, hKp⟩⟩
    · right
      obtain ⟨v, hvK, hv⟩ := not_subset.1 hKs
      obtain ⟨y, hyS, hvy⟩ := mem_iUnion₂.1 (hsub ⟨hKS hvK, hKu v hvK⟩)
      have hyt : t ≤ q y := by
        by_contra hn
        exact hv (mem_iUnion₂.2 ⟨y, ⟨hyS, not_le.1 hn⟩, hvy⟩)
      have hyR : q y + 1 ≤ R := by
        have := radius_le hq hβ hsum hbd hyS
        rw [hR]; linarith
      have hη1 : η ≤ 1 := min_le_right _ _
      have hηδ : η < δ' := (min_le_left _ _).trans_lt (by linarith)
      have hdist : ‖lg p - y‖ < R := by
        have h1 := hKd v hvK (lg p) hKp
        rw [mem_ball, dist_eq_norm] at hvy
        calc ‖lg p - y‖ = ‖(lg p - v) + (v - y)‖ := by congr 1; ring
          _ ≤ ‖lg p - v‖ + ‖v - y‖ := norm_add_le _ _
          _ < R := by linarith
      have hre := (Complex.abs_re_le_norm (lg p - y)).trans_lt hdist
      rw [Complex.sub_re, abs_lt] at hre
      set x₀ : ℝ := (lg p).re - (y.re - R) with hx₀
      have hx0 : 0 ≤ x₀ := by linarith [hre.1]
      have hx1 : x₀ < 2 * R := by linarith [hre.2]
      refine mem_iUnion₂.2 ⟨(y, ⌊x₀⌋₊), Finset.mem_product.2 ⟨hF y hyS hyt, Finset.mem_range.2 ?_⟩, ?_⟩
      · have h1 : ⌊x₀⌋₊ ≤ ⌈2 * R⌉₊ := Nat.floor_le_of_le (hx1.le.trans (Nat.le_ceil _))
        exact Nat.lt_succ_of_le h1
      · refine ⟨lg p, hin, (lg p).re, ⟨?_, ?_⟩, ?_⟩
        · have := Nat.floor_le hx0
          show y.re - R + (⌊x₀⌋₊ : ℝ) ≤ _
          linarith
        · have := Nat.lt_floor_add_one x₀
          show _ ≤ y.re - R + (⌊x₀⌋₊ : ℝ) + 1
          linarith
        · obtain ⟨v', hv'K, hv'b⟩ := hKb
          have h1 := (Complex.abs_im_le_norm _).trans (hKd v' hv'K (lg p) hKp)
          rw [Complex.sub_im, hv'b] at h1
          have h2 : lg p - (((lg p).re : ℂ) + (bankCoord s : ℂ) * Complex.I) =
              (((lg p).im - bankCoord s : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact h1.trans_lt hηδ
  -- the probabilities
  have p1 : (chordal k w).real {c | enters c A} ≤ C * 3 ^ (β + β) * (t ^ β * T) := by
    have h1 := small_prob (μ := chordal k w) (Φ := f) (u := u) (η := η) (t := t) hβ (by rw [hββ]; exact ha1)
      hC1 (fun x hx h' hh => by rw [hββ]; exact hdisk w s hw hp x hx h' hh) hS hq hsum hbd
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have p2 : (chordal k w).real (⋃ x ∈ F ×ˢ Finset.range m, G x) ≤ N * m * ε' := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _x ∈ F ×ˢ Finset.range m, ε' :=
          Finset.sum_le_sum fun x _ => (hnear w s _ hw hp).le
      _ = (F.card : ℝ) * m * ε' := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
      _ ≤ _ := by
          have h1 : (F.card : ℝ) ≤ N :=
            ((le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)).2 hFc).trans (Nat.le_ceil _)
          gcongr
  have p3 : (N : ℝ) * m * ε' < ε / 2 := by
    rw [hε', mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have p4 : (chordal k w).real {c | CloseToBank f s h b d δ c} ≤
      (chordal k w).real ({c | enters c A} ∪ ⋃ x ∈ F ×ˢ Finset.range m, G x) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [N3_2.ae_trace hk.1 hw.1] with c hc using hev c hc
  linarith [measureReal_union_le (μ := chordal k w) {c | enters c A} (⋃ x ∈ F ×ˢ Finset.range m, G x)]

end IGBlueprint.Lib.N10_4Fin
