import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Spec.Sec5.Aux61RestartInstChart

/-!
# A measurable chart of a random domain with two marked prime ends

For a random simply connected domain in the upper half plane there is a uniformizer onto the unit
disk that is measurable at every point.  Given two distinct measurable points of the circle, composing
with a Möbius map gives a chart onto the upper half plane that sends the first prime end to `0` and
the second to `∞`.
-/

open Complex Set Metric Filter Topology MeasureTheory Function
open QuantumZipper (H)
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ComplexConjugate

namespace IGBlueprint.P8a

open InteractingSLE InteractingSLE.Sec5.Aux61Restart

/-- The disk uniformizers of a measurable family of domains can be chosen measurably. -/
theorem exists_measurable_discUniformizer {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Set ℂ}
    (hDo : ∀ ω, IsOpen (D ω)) (hDc : ∀ ω, IsConnected (D ω))
    (hDs : ∀ ω, IsSimplyConnected (D ω)) (hDH : ∀ ω, D ω ⊆ H)
    (hDm : ∀ z ρ, MeasurableSet {ω | closedBall z ρ ⊆ D ω}) :
    ∃ Φ : Ω → ℂ → ℂ, (∀ ω, IsConformalBijection (Φ ω) (D ω) (ball 0 1)) ∧
      ∀ z, Measurable fun ω => Φ ω z := by
  classical
  set e : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with he
  have hex : ∀ ω, ∃ n, e n ∈ D ω := fun ω =>
    (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (hDo ω) (hDc ω).nonempty
  have hmem : ∀ n, MeasurableSet {ω | e n ∈ D ω} := fun n => by
    simpa only [closedBall_zero, singleton_subset_iff] using hDm (e n) 0
  set N : Ω → ℕ := fun ω => Nat.find (hex ω) with hN
  have hNm : Measurable N := measurable_find hex hmem
  have hsub : ∀ n, ∃ Φ : {ω // N ω = n} → ℂ → ℂ,
      (∀ ω, IsConformalBijection (Φ ω) (D ω.1) (ball 0 1)) ∧ ∀ z, Measurable fun ω => Φ ω z := by
    intro n
    have ha : ∀ ω : {ω // N ω = n}, e n ∈ D ω.1 := fun ω => by
      have h := Nat.find_spec (hex ω.1)
      have h' : Nat.find (hex ω.1) = n := ω.2
      rwa [h'] at h
    have hne : ∀ ω : {ω // N ω = n}, D ω.1 ≠ univ := fun ω h => by
      have h0 : (0 : ℂ) ∈ H := hDH ω.1 (h ▸ mem_univ _)
      exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : ℂ).im from h0)
    obtain ⟨Φ, hΦ, -, hm⟩ := exists_measurable_normalizedChart (U := fun ω : {ω // N ω = n} => D ω.1)
      (a := e n) (fun ω => hDo _) (fun ω => hDc _) (fun ω => hDs _) hne ha
      (fun c r => measurable_subtype_coe (hDm c r))
    exact ⟨Φ, fun ω => (hΦ ω).1, hm⟩
  choose Φ hΦ hm using hsub
  refine ⟨fun ω => Φ (N ω) ⟨ω, rfl⟩, fun ω => hΦ _ _, fun z => ?_⟩
  set f : ℕ → Ω → ℂ := fun n ω => if h : N ω = n then Φ n ⟨ω, h⟩ z else 0 with hf
  have hfm : ∀ n, Measurable (f n) := fun n =>
    Measurable.dite (s := {ω | N ω = n}) (hm n z) measurable_const (hNm (measurableSet_singleton n))
  have hfN : (fun ω => Φ (N ω) ⟨ω, rfl⟩ z) = fun ω => f (N ω) ω := by
    funext ω
    simp only [hf, dif_pos]
  rw [hfN]
  intro s hs
  have hpre : (fun ω => f (N ω) ω) ⁻¹' s = ⋃ n, N ⁻¹' {n} ∩ f n ⁻¹' s := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun n => (hNm (measurableSet_singleton n)).inter (hfm n hs)

/-- The Möbius map of the unit disk onto the upper half plane that sends `e` to `0`. -/
noncomputable def diskToH (e w : ℂ) : ℂ := I * (e - w) / (e + w)

/-- The inverse of `diskToH e`. -/
noncomputable def hToDisk (e z : ℂ) : ℂ := e * (I - z) / (I + z)

section Mob

variable {e w z : ℂ}

theorem add_ne_zero_of_mem_ball (he : ‖e‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) : e + w ≠ 0 := by
  intro h
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right h, norm_neg, he] at hw
  exact lt_irrefl _ hw

theorem I_add_ne_zero (hz : z ∈ H) : I + z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hz' : 0 < z.im := hz
  simp only [add_im, I_im, zero_im] at him
  linarith

theorem diskToH_mem (he : ‖e‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) : diskToH e w ∈ H := by
  have h0 := add_ne_zero_of_mem_ball he hw
  have hn : normSq w < normSq e := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, he]
    rw [mem_ball_zero_iff] at hw
    nlinarith [norm_nonneg w]
  have him : (diskToH e w).im = (normSq e - normSq w) / normSq (e + w) := by
    rw [diskToH, div_im]
    simp only [mul_re, mul_im, I_re, I_im, sub_re, sub_im, add_re, add_im, normSq_apply]
    ring
  show 0 < (diskToH e w).im
  rw [him]
  exact div_pos (sub_pos.2 hn) (normSq_pos.2 h0)

theorem hToDisk_mem (he : ‖e‖ = 1) (hz : z ∈ H) : hToDisk e z ∈ ball (0 : ℂ) 1 := by
  have h0 := I_add_ne_zero hz
  have hlt : ‖I - z‖ < ‖I + z‖ := by
    have hz' : 0 < z.im := hz
    have h : normSq (I - z) < normSq (I + z) := by
      simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
      nlinarith
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  rw [mem_ball_zero_iff, hToDisk, norm_div, norm_mul, he, one_mul]
  exact (div_lt_one (norm_pos_iff.2 h0)).2 hlt

theorem hToDisk_diskToH (he : ‖e‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) : hToDisk e (diskToH e w) = w := by
  have h0 := add_ne_zero_of_mem_ball he hw
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  have h1 : I + diskToH e w = 2 * I * e / (e + w) := by
    rw [diskToH]
    field_simp
    ring
  have h2 : I - diskToH e w = 2 * I * w / (e + w) := by
    rw [diskToH]
    field_simp
    ring
  rw [hToDisk, h1, h2]
  field_simp [I_ne_zero]

theorem diskToH_hToDisk (he : ‖e‖ = 1) (hz : z ∈ H) : diskToH e (hToDisk e z) = z := by
  have h0 := I_add_ne_zero hz
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  have h1 : e + hToDisk e z = 2 * I * e / (I + z) := by
    rw [hToDisk]
    field_simp
    ring
  have h2 : e - hToDisk e z = 2 * z * e / (I + z) := by
    rw [hToDisk]
    field_simp
    ring
  rw [diskToH, h1, h2]
  field_simp [I_ne_zero]

theorem isConformalBijection_diskToH_comp {Φ : ℂ → ℂ} {D : Set ℂ} (he : ‖e‖ = 1)
    (hΦ : IsConformalBijection Φ D (ball 0 1)) :
    IsConformalBijection (fun z => diskToH e (Φ z)) D H := by
  have hmob : BijOn (diskToH e) (ball 0 1) H :=
    InvOn.bijOn (f' := hToDisk e) ⟨fun w hw => hToDisk_diskToH he hw, fun z hz => diskToH_hToDisk he hz⟩
      (fun w hw => diskToH_mem he hw) (fun z hz => hToDisk_mem he hz)
  refine ⟨?_, hmob.comp hΦ.2⟩
  intro z hz
  have h0 := add_ne_zero_of_mem_ball he (hΦ.2.mapsTo hz)
  have hd := hΦ.1 z hz
  exact ((hd.const_sub e).const_mul I).div (hd.const_add e) h0

end Mob

/-- **A measurable chart with two marked prime ends.**  `Φ` uniformizes `D` onto the disk; `e₀` and
`e₁` are distinct measurable points of the circle.  The chart onto `H` sends the prime end at `e₀`
to `0` and the one at `e₁` to `∞`. -/
theorem exists_measurable_chart_of_discPoints {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Set ℂ}
    (hDo : ∀ ω, IsOpen (D ω)) (hDc : ∀ ω, IsConnected (D ω))
    (hDs : ∀ ω, IsSimplyConnected (D ω)) (hDH : ∀ ω, D ω ⊆ H)
    (hDm : ∀ z ρ, MeasurableSet {ω | closedBall z ρ ⊆ D ω})
    {Φ : Ω → ℂ → ℂ} (hΦ : ∀ ω, IsConformalBijection (Φ ω) (D ω) (ball 0 1))
    (hΦm : ∀ z, Measurable fun ω => Φ ω z)
    {e₀ e₁ : Ω → ℂ} (he₀ : Measurable e₀) (he₁ : Measurable e₁)
    (hn₀ : ∀ ω, ‖e₀ ω‖ = 1) (hn₁ : ∀ ω, ‖e₁ ω‖ = 1) (hne : ∀ ω, e₀ ω ≠ e₁ ω) :
    ∃ c : Ω → Chart,
      (∀ ω, (c ω).IsConformal) ∧ (∀ ω, ((c ω).dom : Set ℂ) = D ω) ∧
      (∀ ω, IsConformalBijection (c ω).1 (D ω) H) ∧
      (∀ z, MeasurableSet {ω | z ∈ (c ω).dom}) ∧
      (∀ z, Measurable ({ω | z ∈ (c ω).dom}.indicator fun ω => (c ω).1 z)) ∧
      (∀ z, Measurable ({ω | z ∈ (c ω).dom}.indicator fun ω => (c ω).2.2 z)) ∧
      (∀ ω, ContinuousOn (c ω).2.2 (c ω).dom) ∧
      (∀ ω, InnerProductSpace.HarmonicOnNhd (c ω).2.2 (c ω).dom) ∧
      (∀ ω, Tendsto ((c ω).1 ∘ fun w => invFunOn (Φ ω) (D ω) (hToDisk (e₀ ω) w)) (𝓝[H] 0) (𝓝 0) ∧
        Tendsto (fun w => ‖(c ω).1 (invFunOn (Φ ω) (D ω) (hToDisk (e₁ ω) w))‖) (𝓝[H] 0) atTop) := by
  classical
  set F : (Ω → ℂ) → Ω → ℂ → ℂ := fun e ω w => invFunOn (Φ ω) (D ω) (hToDisk (e ω) w) with hF
  have hg : ∀ e : Ω → ℂ, (∀ ω, ‖e ω‖ = 1) → ∀ ω,
      IsConformalBijection (fun z => diskToH (e ω) (Φ ω z)) (D ω) H :=
    fun e hn ω => isConformalBijection_diskToH_comp (hn ω) (hΦ ω)
  have hFmem : ∀ e : Ω → ℂ, (∀ ω, ‖e ω‖ = 1) → ∀ ω, ∀ w ∈ H, F e ω w ∈ D ω ∧
      Φ ω (F e ω w) = hToDisk (e ω) w := by
    intro e hn ω w hw
    have h := (hΦ ω).2.surjOn (hToDisk_mem (hn ω) hw)
    exact ⟨invFunOn_mem h, invFunOn_eq h⟩
  have hinv : ∀ e : Ω → ℂ, (∀ ω, ‖e ω‖ = 1) → ∀ ω w, w ∈ H → diskToH (e ω) (Φ ω (F e ω w)) = w := by
    intro e hn ω w hw
    rw [(hFmem e hn ω w hw).2, diskToH_hToDisk (hn ω) hw]
  have hback : ∀ e : Ω → ℂ, (∀ ω, ‖e ω‖ = 1) → ∀ ω z, z ∈ D ω →
      F e ω (diskToH (e ω) (Φ ω z)) = z := by
    intro e hn ω z hz
    simp only [hF]
    rw [hToDisk_diskToH (hn ω) ((hΦ ω).2.mapsTo hz)]
    exact (hΦ ω).2.injOn.leftInvOn_invFunOn hz
  have hcol : ∀ e : Ω → ℂ, (∀ ω, ‖e ω‖ = 1) → ∀ ω, ∃ δ > 0, MapsTo (F e ω) (ball 0 δ ∩ H) (D ω) :=
    fun e hn ω => ⟨1, one_pos, fun w hw => (hFmem e hn ω w hw.2).1⟩
  have hDz : ∀ z, MeasurableSet {ω | z ∈ D ω} := fun z => by
    simpa only [closedBall_zero, singleton_subset_iff] using hDm z 0
  have hgm : ∀ e : Ω → ℂ, Measurable e → ∀ z,
      Measurable ({ω | z ∈ D ω}.indicator fun ω => diskToH (e ω) (Φ ω z)) := fun e he z =>
    ((measurable_const.mul (he.sub (hΦm z))).div (he.add (hΦm z))).indicator (hDz z)
  have hcmp : ∀ ω, CollarPrimeEndComparison (D ω) (F e₀ ω) (F e₁ ω) := by
    intro ω
    have h01 : ∀ w ∈ H, diskToH (e₀ ω) (Φ ω (F e₁ ω w)) = diskToH (e₀ ω) (hToDisk (e₁ ω) w) :=
      fun w hw => by rw [(hFmem e₁ hn₁ ω w hw).2]
    have hp : Tendsto ((fun z => diskToH (e₀ ω) (Φ ω z)) ∘ F e₀ ω) (𝓝[H] 0)
        (PrimeEnd.approachH ((0 : ℝ) : OnePoint ℝ)) := by
      rw [PrimeEnd.approachH_coe, ofReal_zero]
      refine (tendsto_id (x := 𝓝[H] (0 : ℂ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hinv e₀ hn₀ ω w hw).symm
    have hI : (I : ℂ) + 0 ≠ 0 := by simp [I_ne_zero]
    have hS0 : hToDisk (e₁ ω) 0 = e₁ ω := by
      rw [hToDisk, sub_zero, add_zero, mul_div_assoc, div_self I_ne_zero, mul_one]
    have hScont : ContinuousAt (hToDisk (e₁ ω)) 0 :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) hI
    have he00 : e₀ ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hn₀]; exact one_ne_zero)
    by_cases hopp : e₀ ω + e₁ ω = 0
    · refine ⟨⟨_, hg e₀ hn₀ ω⟩, ((0 : ℝ) : OnePoint ℝ), OnePoint.infty, OnePoint.coe_ne_infty _, hp, ?_⟩
      rw [PrimeEnd.approachH_infty]
      have hval : ∀ w ∈ H, diskToH (e₀ ω) (Φ ω (F e₁ ω w)) = -w⁻¹ := by
        intro w hw
        have hw0 : w ≠ 0 := by
          rintro rfl
          exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : ℂ).im from hw)
        have hIw := I_add_ne_zero hw
        have he1 : e₁ ω = -e₀ ω := eq_neg_of_add_eq_zero_right hopp
        have h1 : e₀ ω + hToDisk (e₁ ω) w = 2 * w * e₀ ω / (I + w) := by
          rw [hToDisk, he1]
          field_simp
          ring
        have h2 : e₀ ω - hToDisk (e₁ ω) w = 2 * I * e₀ ω / (I + w) := by
          rw [hToDisk, he1]
          field_simp
          ring
        rw [h01 w hw, diskToH, h1, h2]
        field_simp
        rw [I_sq]
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · have h := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).mono_left
          (nhdsWithin_mono (0 : ℂ) (s := H) (t := {0}ᶜ) fun w hw h0 => by
            rw [mem_singleton_iff] at h0
            rw [h0] at hw
            exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : ℂ).im from hw))
        refine (tendsto_neg_cobounded.comp h).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hval w hw).symm
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hg e₀ hn₀ ω).2.mapsTo (hFmem e₁ hn₁ ω w hw).1
    · set q : ℂ := diskToH (e₀ ω) (e₁ ω) with hq
      have hqim : q.im = 0 := by
        rw [hq, diskToH, div_im]
        have h := congrArg (fun t : ℝ => t) (show normSq (e₀ ω) = normSq (e₁ ω) by
          rw [normSq_eq_norm_sq, normSq_eq_norm_sq, hn₀, hn₁])
        simp only [normSq_apply] at h
        simp only [mul_re, mul_im, I_re, I_im, sub_re, sub_im, add_re, add_im]
        rw [div_sub_div_same, div_eq_zero_iff]
        left
        nlinarith
      have hqr : ((q.re : ℝ) : ℂ) = q := Complex.ext rfl (by simp [hqim])
      have hq0 : q ≠ 0 := by
        rw [hq, diskToH]
        exact div_ne_zero (mul_ne_zero I_ne_zero (sub_ne_zero.2 (hne ω))) hopp
      refine ⟨⟨_, hg e₀ hn₀ ω⟩, ((0 : ℝ) : OnePoint ℝ), ((q.re : ℝ) : OnePoint ℝ), ?_, hp, ?_⟩
      · rw [Ne, OnePoint.coe_eq_coe]
        intro h
        exact hq0 (by rw [← hqr, ← h, ofReal_zero])
      rw [PrimeEnd.approachH_coe, hqr]
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hD : ContinuousAt (diskToH (e₀ ω)) (e₁ ω) :=
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
            (continuousAt_const.add continuousAt_id) hopp
        have h : Tendsto (fun w => diskToH (e₀ ω) (hToDisk (e₁ ω) w)) (𝓝 0) (𝓝 q) := by
          have h1 : Tendsto (hToDisk (e₁ ω)) (𝓝 0) (𝓝 (e₁ ω)) := by
            have h1' := hScont.tendsto
            rwa [hS0] at h1'
          exact hD.tendsto.comp h1
        refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (h01 w hw).symm
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hg e₀ hn₀ ω).2.mapsTo (hFmem e₁ hn₁ ω w hw).1
  obtain ⟨c, hc, hdom, hconf, hdm, h1m, h2m, h2c, hlog, hlim⟩ :=
    exists_measurable_chart_of_retained_collars hDo hDc hDs hDH hDm
      (TopologicalSpace.denseRange_denseSeq ℂ)
      (g₀ := fun ω z => diskToH (e₀ ω) (Φ ω z)) (F₀ := F e₀)
      (g₁ := fun ω z => diskToH (e₁ ω) (Φ ω z)) (F₁ := F e₁)
      (fun ω => (hg e₀ hn₀ ω).1.continuousOn) (fun ω => (hg e₁ hn₁ ω).1.continuousOn)
      (hgm e₀ he₀) (hgm e₁ he₁) (fun ω => (hg e₀ hn₀ ω).2.mapsTo) (fun ω => (hg e₁ hn₁ ω).2.mapsTo)
      (hinv e₀ hn₀) (hinv e₁ hn₁) (hback e₀ hn₀) (hback e₁ hn₁) (hcol e₀ hn₀) (hcol e₁ hn₁) hcmp
  refine ⟨c, hc, hdom, hconf, hdm, h1m, h2m, h2c, fun ω => ?_, hlim⟩
  obtain ⟨L, hL, heq⟩ := hlog ω
  intro z hz
  have hzD : z ∈ D ω := (hdom ω) ▸ hz
  have hn : D ω ∈ 𝓝 z := (hDo ω).mem_nhds hzD
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hL.1.analyticAt hn).harmonicAt_im
  filter_upwards [hn] with y hy
  exact heq y hy

end IGBlueprint.P8a
