import Mathlib
import IGBlueprint.Lib.PrintedSewCauchy

/-! # Sewing a sphere: counting preimages

For a value off the seam the two charts take it exactly once together: the argument principle on
both sides of the circle, with the pole at infinity. The open mapping theorem then gives
injectivity across the seam, and the two images are complementary. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory Asymptotics Bornology
open scoped Real Interval

namespace IGBlueprint.PrintedIV.Sew

/-- Finitely many zeros can be divided out, and the logarithmic derivative splits. -/
theorem exists_zero_decomp {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (s : Finset ℂ) :
    ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g U → (∃ x ∈ U, g x ≠ 0) → (∀ z ∈ U, g z = 0 ↔ z ∈ s) →
      (∀ z ∈ s, z ∈ U) →
      ∃ (m : ℂ → ℕ) (h : ℂ → ℂ), AnalyticOnNhd ℂ h U ∧ (∀ z ∈ U, h z ≠ 0) ∧
        (∀ c ∈ s, 1 ≤ m c) ∧
        ∀ z ∈ U, z ∉ s → logDeriv g z = (∑ c ∈ s, (m c : ℂ) * (z - c)⁻¹) + logDeriv h z := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _ hz _
    refine ⟨0, g, hg, fun z hzU h0 => by simpa using (hz z hzU).1 h0, by simp,
      fun z _ _ => by simp⟩
  | insert c s hc ih =>
    intro g hg hne hz hsU
    have hcU : c ∈ U := hsU c (Finset.mem_insert_self _ _)
    have hgc : g c = 0 := (hz c hcU).2 (Finset.mem_insert_self _ _)
    have hfin : analyticOrderAt g c ≠ ⊤ := by
      intro htop
      have h0 : g =ᶠ[𝓝 c] 0 := analyticOrderAt_eq_top.1 htop
      obtain ⟨x, hxU, hx⟩ := hne
      exact hx (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hcU h0 hxU)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hfin
    obtain ⟨g0, hg0a, hg0, hev⟩ := (hg c hcU).analyticOrderAt_eq_natCast.1 hn.symm
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · have h3 := hev.self_of_nhds
        rw [h, pow_zero, one_smul, hgc] at h3
        exact absurd h3.symm hg0
      · exact h
    set g1 : ℂ → ℂ := fun z => if z = c then g0 c else g z / (z - c) ^ n with hg1
    have hg1c : g1 c = g0 c := by simp [hg1]
    have hg1ne : ∀ z, z ≠ c → g1 z = g z / (z - c) ^ n := fun z h => by simp [hg1, h]
    have hmul : ∀ z, g z = (z - c) ^ n * g1 z := by
      intro z
      by_cases h : z = c
      · rw [h, hgc, sub_self, zero_pow (by omega), zero_mul]
      · rw [hg1ne z h, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 h))]
    have hg1a : AnalyticOnNhd ℂ g1 U := by
      intro z hzU
      by_cases h : z = c
      · rw [h]
        refine hg0a.congr ?_
        filter_upwards [hev] with w hw
        by_cases hwc : w = c
        · rw [hwc, hg1c]
        · rw [hg1ne w hwc, hw, smul_eq_mul, mul_div_cancel_left₀ _
            (pow_ne_zero _ (sub_ne_zero.2 hwc))]
      · have h3 : AnalyticAt ℂ (fun w => g w / (w - c) ^ n) z :=
          (hg z hzU).div ((analyticAt_id.sub analyticAt_const).pow n)
            (pow_ne_zero _ (sub_ne_zero.2 h))
        refine h3.congr ?_
        filter_upwards [isOpen_ne.mem_nhds h] with w hw
        exact (hg1ne w hw).symm
    have hz1 : ∀ z ∈ U, g1 z = 0 ↔ z ∈ s := by
      intro z hzU
      by_cases h : z = c
      · rw [h, hg1c]
        exact ⟨fun h0 => absurd h0 hg0, fun h0 => absurd h0 hc⟩
      · rw [hg1ne z h, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (sub_ne_zero.2 h)), hz z hzU,
          Finset.mem_insert, or_iff_right h]
    obtain ⟨m, k, hka, hk0, hm, hld⟩ := ih g1 hg1a ⟨c, hcU, by rw [hg1c]; exact hg0⟩ hz1
      (fun z h => hsU z (Finset.mem_insert_of_mem h))
    refine ⟨Function.update m c n, k, hka, hk0, fun d hd => ?_, fun z hzU hzs => ?_⟩
    · rcases Finset.mem_insert.1 hd with h | h
      · rw [h, Function.update_self]
        exact hn1
      · rw [Function.update_of_ne (fun e : d = c => hc (e ▸ h))]
        exact hm d h
    rw [Finset.mem_insert, not_or] at hzs
    have hzc : z - c ≠ 0 := sub_ne_zero.2 hzs.1
    have h1 : g1 z ≠ 0 := fun h => hzs.2 ((hz1 z hzU).1 h)
    have e : g = (fun w : ℂ => (w - c) ^ n) * g1 := funext hmul
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => (w - c) ^ n) z := by fun_prop
    have hl : logDeriv g z = (n : ℂ) * (z - c)⁻¹ + logDeriv g1 z := by
      have h3 := logDeriv_mul (f := fun w => (w - c) ^ n) (g := g1) z (pow_ne_zero n hzc) h1 hd1
        (hg1a z hzU).differentiableAt
      rw [← e] at h3
      rw [h3, logDeriv_fun_pow (by fun_prop)]
      congr 2
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [hl, hld z hzU hzs.2, Finset.sum_insert hc, Function.update_self, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Function.update_of_ne (fun e : d = c => hc (e ▸ hd))]

namespace Annular

variable {phi : ℂ → ℂ} {a b : ℝ} (A : Annular phi a b)
include A

/-- The sewing lemma. -/
theorem sew (hor : (inside phi).Nonempty) :
    ∃ (F G : ℂ → ℂ) (r' r1 : ℝ), a ≤ r' ∧ r' < 1 ∧ 1 < r1 ∧ r1 ≤ b ∧
      DifferentiableOn ℂ F {z | r' < ‖z‖} ∧ InjOn F {z | r' < ‖z‖} ∧
      DifferentiableOn ℂ G (inside phi ∪ phi '' {z | r' < ‖z‖ ∧ ‖z‖ < r1}) ∧
      InjOn G (inside phi ∪ phi '' {z | r' < ‖z‖ ∧ ‖z‖ < r1}) ∧
      (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) ∧
      (∀ z, r' < ‖z‖ → ‖z‖ < r1 → F z = G (phi z)) ∧
      IsCompl (F '' {z | 1 ≤ ‖z‖}) (G '' inside phi) := by
  set r1 := (max a 0 + 1) / 2 with hr1
  set r2 := (1 + b) / 2 with hr2
  have hmax : max a 0 < 1 := max_lt A.ha one_pos
  have h0 : 0 < r1 := by
    have := le_max_right a 0
    rw [hr1]; linarith
  have ha1 : a < r1 := by
    have := le_max_left a 0
    rw [hr1]; linarith
  have h1 : r1 < 1 := by rw [hr1]; linarith
  have h2 : 1 < r2 := by
    have := A.hb
    rw [hr2]; linarith
  have hb2 : r2 < b := by
    have := A.hb
    rw [hr2]; linarith
  obtain ⟨F, G, hFd, hGd, hO, hFG⟩ := A.exists_charts hor h0 ha1 h1 h2 hb2
  obtain ⟨hin, hout, -⟩ := A.sides hor
  have hinO : IsOpen (inside phi) := by
    have e : inside phi = {u | u ∉ curve phi ∧ wind phi u = 1} := by
      ext u
      exact mem_inside_iff phi u
    rw [e]
    exact A.isOpen_side 1
  have hinc : IsPreconnected (inside phi) := by
    have e : inside phi = {u | u ∉ curve phi ∧ wind phi u = 1} := by
      ext u
      exact mem_inside_iff phi u
    rw [e]
    exact (A.isPreconnected_side hor h0.le ha1.le h1 h2 hb2.le).1
  have hinsub : ∀ u ∈ inside phi, u ∉ curve phi := fun u hu => ((mem_inside_iff phi u).1 hu).1
  have hinw : ∀ w : ℂ, r1 < ‖w‖ → ‖w‖ < 1 → phi w ∈ inside phi := fun w hw hw1 =>
    hin w (ha1.trans hw) (norm_nonneg w) hw1
  have hannU : ∀ s t : ℝ, r1 ≤ s → t ≤ r2 → ann s t ⊆ ann a b := fun s t hs ht w hw =>
    ⟨ha1.trans_le (hs.trans hw.1.le), hw.2.trans_le (ht.trans hb2.le)⟩
  -- `G` is holomorphic on the inner side and across the seam
  have hr2U : sphere (0:ℂ) r2 ⊆ ann a b := by
    intro w hw
    have : ‖w‖ = r2 := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this.symm ▸ A.ha.trans h2, this.symm ▸ hb2⟩
  have hGin : ∀ u ∈ inside phi, DifferentiableAt ℂ G u := by
    intro u hu
    refine hGd u ?_
    rintro ⟨w, hw, rfl⟩
    have hwn : ‖w‖ = r2 := mem_sphere_zero_iff_norm.1 hw
    have h3 := hout w (by rw [hwn]; exact h2) (by rw [hwn]; exact hb2)
    exact one_ne_zero (((mem_inside_iff phi _).1 hu).2.symm.trans h3.2)
  have hGann : ∀ z : ℂ, r1 < ‖z‖ → ‖z‖ < r2 → DifferentiableAt ℂ G (phi z) := by
    intro z hz hz2
    refine hGd _ ?_
    rintro ⟨w, hw, he⟩
    have hwn : ‖w‖ = r2 := mem_sphere_zero_iff_norm.1 hw
    have := A.hi (hr2U hw) (hannU r1 r2 le_rfl le_rfl ⟨hz, hz2⟩) he
    exact hz2.ne (this ▸ hwn)
  -- `F` takes values arbitrarily far away, so neither chart is locally constant
  set E : Set ℂ := {z | r1 < ‖z‖} with hE
  have hEo : IsOpen E := isOpen_lt continuous_const continuous_norm
  have hEc : IsPreconnected E :=
    isPreconnected_norm_mem (S := Ioi r1) isPreconnected_Ioi fun x hx => h0.le.trans (le_of_lt hx)
  have hFa : AnalyticOnNhd ℂ F E :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hFd z hz).differentiableWithinAt) hEo
  have hq0 : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto tendsto_inv₀_cobounded
  have hFnc : ∀ c : ℂ, ¬ EqOn F (fun _ => c) E := by
    intro c hc
    have h3 : ∀ᶠ z in cobounded ℂ, ‖F z - z‖ < 1 := by
      have := (tendsto_zero_iff_norm_tendsto_zero.1 hq0).eventually (gt_mem_nhds one_pos)
      exact this
    have h4 : ∀ᶠ z in cobounded ℂ, ‖c‖ + 2 < ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop _
    have h5 : ∀ᶠ z in cobounded ℂ, r1 < ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop _
    obtain ⟨z, hz3, hz4, hz5⟩ := (h3.and (h4.and h5)).exists
    rw [hc hz5] at hz3
    have h6 := norm_sub_norm_le z c
    rw [norm_sub_rev] at h6
    linarith
  -- preimages of a value off the seam
  have count : ∀ v, v ∉ F '' sphere 0 1 → ∃ s t : Finset ℂ,
      (∀ z, z ∈ s ↔ 1 < ‖z‖ ∧ F z = v) ∧ (∀ u, u ∈ t ↔ u ∈ inside phi ∧ G u = v) ∧
      s.card + t.card = 1 := by
    intro v hv
    -- no preimage near the circle
    obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ∀ z : ℂ, 1 - ε < ‖z‖ → ‖z‖ < 1 + ε → F z ≠ v := by
      have hopen : IsOpen {z : ℂ | r1 < ‖z‖ ∧ F z ≠ v} := by
        refine isOpen_iff_mem_nhds.2 fun z hz => ?_
        exact inter_mem (hEo.mem_nhds hz.1) ((hFd z hz.1).continuousAt.eventually_ne hz.2)
      have hsub : sphere (0:ℂ) 1 ⊆ {z : ℂ | r1 < ‖z‖ ∧ F z ≠ v} := fun z hz =>
        ⟨(mem_sphere_zero_iff_norm.1 hz).symm ▸ h1, fun h => hv ⟨z, hz, h⟩⟩
      obtain ⟨δ, hδ, hδb⟩ := (isCompact_sphere (0:ℂ) 1).exists_thickening_subset_open hopen hsub
      refine ⟨min δ 1, lt_min hδ one_pos, fun z hz1 hz2 => ?_⟩
      have hzn : 0 < ‖z‖ := by
        have := min_le_right δ 1
        linarith
      refine (hδb (mem_thickening_iff.2 ⟨(‖z‖⁻¹ : ℝ) • z, ?_, ?_⟩)).2
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
      · have e : z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹ : ℝ) • z := by rw [sub_smul, one_smul]
        rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs]
        have e2 : |1 - ‖z‖⁻¹| * ‖z‖ = |‖z‖ - 1| := by
          rw [show ‖z‖ - 1 = (1 - ‖z‖⁻¹) * ‖z‖ by field_simp, abs_mul, abs_of_pos hzn]
        rw [e2, abs_lt]
        have := min_le_left δ 1
        exact ⟨by linarith, by linarith⟩
    set p1 := max (1 - ε / 2) ((r1 + 1) / 2) with hp1
    set p2 := min (1 + ε / 2) ((1 + r2) / 2) with hp2
    have hp1r : r1 < p1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hp11 : p1 < 1 := max_lt (by linarith) (by linarith)
    have hp21 : 1 < p2 := lt_min (by linarith) (by linarith)
    have hp2r : p2 < r2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hp10 : 0 < p1 := h0.trans hp1r
    have hnear : ∀ z : ℂ, p1 < ‖z‖ → ‖z‖ < p2 → F z ≠ v := fun z hz1 hz2 => by
      have h3 := le_max_left (1 - ε / 2) ((r1 + 1) / 2)
      have h4 := min_le_left (1 + ε / 2) ((1 + r2) / 2)
      exact hεb z (by linarith) (by linarith)
    -- the zeros outside the disk
    have hsfin : {z : ℂ | 1 < ‖z‖ ∧ F z = v}.Finite := by
      have h3 : ∀ᶠ z in cobounded ℂ, ‖F z - z‖ < 1 :=
        (tendsto_zero_iff_norm_tendsto_zero.1 hq0).eventually (gt_mem_nhds one_pos)
      obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h3
      set R' := max R (‖v‖ + 2) with hR'
      set K : Set ℂ := closedBall 0 R' ∩ {z | p2 ≤ ‖z‖} with hK
      have hKc : IsCompact K :=
        (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
      have hKE : K ⊆ E := fun z hz => h1.trans (hp21.trans_le hz.2)
      have hsub : {z : ℂ | 1 < ‖z‖ ∧ F z = v} ⊆ K := by
        intro z hz
        refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
        · by_contra hc
          rw [not_le] at hc
          have h4 : ‖F z - z‖ < 1 := hR (show R ≤ ‖z‖ from (le_max_left _ _).trans hc.le)
          rw [hz.2] at h4
          have h5 := norm_sub_norm_le z v
          rw [norm_sub_rev] at h5
          have := le_max_right R (‖v‖ + 2)
          linarith
        · by_contra hc
          exact hnear z (hp11.trans hz.1) (not_le.1 hc) hz.2
      by_contra hinf
      obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hKc hsub
      have h6 : ∃ᶠ w in 𝓝[≠] x, F w = v :=
        (accPt_iff_frequently_nhdsNE.1 hx).mono fun w hw => hw.2
      exact hFnc v (hFa.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hEc
        (hKE hxK) h6)
    -- the zeros inside the curve
    set V : Set ℂ := inside phi ∪ phi '' ann p1 p2 with hV
    have hpU : ann p1 p2 ⊆ ann a b := hannU p1 p2 hp1r.le hp2r.le
    have hVo : IsOpen V := hinO.union (A.isOpen_image (isOpen_ann p1 p2) hpU)
    have hVc : IsPreconnected V := by
      have hm : (((p1 + 1) / 2 : ℝ) : ℂ) ∈ ann p1 1 := by
        have h : ‖(((p1 + 1) / 2 : ℝ) : ℂ)‖ = (p1 + 1) / 2 := by
          rw [norm_real, Real.norm_of_nonneg (by linarith)]
        exact ⟨h.symm ▸ (by linarith), h.symm ▸ (by linarith)⟩
      refine IsPreconnected.union (phi (((p1 + 1) / 2 : ℝ) : ℂ))
        (hinw _ (hp1r.trans hm.1) hm.2) (mem_image_of_mem phi ⟨hm.1, hm.2.trans hp21⟩) hinc
        ((isPreconnected_ann hp10.le).image _ (A.continuousOn.mono hpU))
    have hVd : ∀ u ∈ V, DifferentiableAt ℂ G u := by
      rintro u (hu | ⟨z, hz, rfl⟩)
      · exact hGin u hu
      · exact hGann z (hp1r.trans hz.1) (hz.2.trans hp2r)
    have hGa : AnalyticOnNhd ℂ G V :=
      DifferentiableOn.analyticOnNhd (fun u hu => (hVd u hu).differentiableWithinAt) hVo
    have hGne : ∃ x ∈ V, G x ≠ v := by
      have hm : (((p1 + 1) / 2 : ℝ) : ℂ) ∈ ann p1 p2 := by
        have h : ‖(((p1 + 1) / 2 : ℝ) : ℂ)‖ = (p1 + 1) / 2 := by
          rw [norm_real, Real.norm_of_nonneg (by linarith)]
        exact ⟨h.symm ▸ (by linarith), h.symm ▸ (by linarith)⟩
      refine ⟨_, Or.inr (mem_image_of_mem phi hm), ?_⟩
      rw [← hFG _ ⟨hp1r.trans hm.1, hm.2.trans hp2r⟩]
      exact hnear _ hm.1 hm.2
    have htfin : {u : ℂ | u ∈ inside phi ∧ G u = v}.Finite := by
      set K : Set ℂ := closure (inside phi) \ phi '' ann p1 p2 with hK
      have hclin : closure (inside phi) ⊆ inside phi ∪ curve phi := by
        have e : inside phi = {u | u ∉ curve phi ∧ wind phi u = 1} := by
          ext u
          exact mem_inside_iff phi u
        rw [e]
        exact A.closure_side 1
      have hbdd : IsBounded (inside phi) := by
        obtain ⟨R, -, hR⟩ := A.exists_far
        refine isBounded_iff_forall_norm_le.2 ⟨R, fun u hu => ?_⟩
        by_contra h
        exact one_ne_zero (((mem_inside_iff phi u).1 hu).2.symm.trans (hR u (not_le.1 h)).2)
      have hKc : IsCompact K :=
        hbdd.isCompact_closure.diff (A.isOpen_image (isOpen_ann p1 p2) hpU)
      have hKV : K ⊆ V := by
        intro u hu
        rcases hclin hu.1 with h | ⟨w, hw, rfl⟩
        · exact Or.inl h
        · have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
          exact absurd (mem_image_of_mem phi
            (show w ∈ ann p1 p2 from ⟨hwn.symm ▸ hp11, hwn.symm ▸ hp21⟩)) hu.2
      have hsub : {u : ℂ | u ∈ inside phi ∧ G u = v} ⊆ K := by
        intro u hu
        refine ⟨subset_closure hu.1, ?_⟩
        rintro ⟨z, hz, rfl⟩
        refine hnear z hz.1 hz.2 ?_
        rw [hFG z ⟨hp1r.trans hz.1, hz.2.trans hp2r⟩]
        exact hu.2
      by_contra hinf
      obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hKc hsub
      have h6 : ∃ᶠ w in 𝓝[≠] x, G w = v :=
        (accPt_iff_frequently_nhdsNE.1 hx).mono fun w hw => hw.2
      have h7 := hGa.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hVc (hKV hxK) h6
      obtain ⟨y, hy, hyv⟩ := hGne
      exact hyv (h7 hy)
    set s := hsfin.toFinset with hsdef
    set t := htfin.toFinset with htdef
    have hs : ∀ z, z ∈ s ↔ 1 < ‖z‖ ∧ F z = v := fun z => hsfin.mem_toFinset
    have ht : ∀ u, u ∈ t ↔ u ∈ inside phi ∧ G u = v := fun u => htfin.mem_toFinset
    refine ⟨s, t, hs, ht, ?_⟩
    -- decompose on both sides
    set E' : Set ℂ := {z | p1 < ‖z‖} with hE'
    have hE'o : IsOpen E' := isOpen_lt continuous_const continuous_norm
    have hE'c : IsPreconnected E' :=
      isPreconnected_norm_mem (S := Ioi p1) isPreconnected_Ioi fun x hx =>
        hp10.le.trans (le_of_lt hx)
    have hE'E : E' ⊆ E := fun z hz => hp1r.trans hz
    have hsE : ∀ z ∈ E', F z = v → 1 < ‖z‖ := by
      intro z hz hzv
      by_contra hc
      exact hnear z hz (lt_of_le_of_lt (not_lt.1 hc) hp21) hzv
    obtain ⟨m, h, hha, hh0, hm, hld⟩ := exists_zero_decomp hE'o hE'c s (fun z => F z - v)
      ((hFa.mono hE'E).sub analyticOnNhd_const)
      (by
        have hmm : (1:ℂ) ∈ E' := show p1 < ‖(1:ℂ)‖ by rw [norm_one]; exact hp11
        exact ⟨1, hmm, sub_ne_zero.2 (hnear 1 (by rw [norm_one]; exact hp11)
          (by rw [norm_one]; exact hp21))⟩)
      (fun z hz => by
        rw [sub_eq_zero, hs]
        exact ⟨fun h => ⟨hsE z hz h, h⟩, fun h => h.2⟩)
      (fun z hz => hp11.trans ((hs z).1 hz).1)
    obtain ⟨n, k, hka, hk0, hn, hld'⟩ := exists_zero_decomp hVo hVc t (fun u => G u - v)
      (hGa.sub analyticOnNhd_const)
      (by
        obtain ⟨x, hx, hxv⟩ := hGne
        exact ⟨x, hx, sub_ne_zero.2 hxv⟩)
      (fun u hu => by
        rw [sub_eq_zero, ht]
        refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        rcases hu with hu | ⟨z, hz, rfl⟩
        · exact hu
        · refine absurd ?_ (hnear z hz.1 hz.2)
          rw [hFG z ⟨hp1r.trans hz.1, hz.2.trans hp2r⟩]
          exact h)
      (fun u hu => Or.inl ((ht u).1 hu).1)
    have h2pi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have hS1 : ∀ z ∈ sphere (0:ℂ) 1, z ∈ E' ∧ z ∈ ann p1 p2 ∧ z ∉ s ∧ F z ≠ v := by
      intro z hz
      have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      refine ⟨show p1 < ‖z‖ from hzn.symm ▸ hp11, ⟨hzn.symm ▸ hp11, hzn.symm ▸ hp21⟩,
        fun h => ?_, fun h => hv ⟨z, hz, h⟩⟩
      exact ((hs z).1 h).1.ne' hzn
    -- integrability of the simple poles
    have ipole : ∀ (R : ℝ) (c : ℂ) (k : ℂ), 0 ≤ R → ‖c‖ ≠ R →
        CircleIntegrable (fun z => k * (z - c)⁻¹) 0 R := by
      intro R c k hR hc
      refine (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        fun z hz => sub_ne_zero.2 fun he => hc ?_)).circleIntegrable hR
      have he' : z = c := he
      exact he' ▸ mem_sphere_zero_iff_norm.1 hz
    have hhd : DifferentiableOn ℂ (logDeriv h) E' :=
      (hha.deriv.div hha hh0).differentiableOn
    have hhc : ∀ R : ℝ, p1 < R → CircleIntegrable (logDeriv h) 0 R := by
      intro R hR
      refine (hhd.continuousOn.mono fun z hz => ?_).circleIntegrable (hp10.trans hR).le
      show p1 < ‖z‖
      rw [mem_sphere_zero_iff_norm.1 hz]
      exact hR
    have hsum : ∀ R : ℝ, 0 ≤ R → (∀ c ∈ s, ‖c‖ ≠ R) →
        CircleIntegrable (fun z => ∑ c ∈ s, (m c : ℂ) * (z - c)⁻¹) 0 R := by
      intro R hR hc
      have := CircleIntegrable.sum s (f := fun c z => (m c : ℂ) * (z - c)⁻¹)
        (c := 0) (R := R) fun c hcs => ipole R c (m c) hR (hc c hcs)
      have e : (∑ c ∈ s, fun z => (m c : ℂ) * (z - c)⁻¹)
          = fun z => ∑ c ∈ s, (m c : ℂ) * (z - c)⁻¹ := by
        funext z
        rw [Finset.sum_apply]
      rwa [e] at this
    have hsumint : ∀ R : ℝ, 0 ≤ R → (∀ c ∈ s, ‖c‖ ≠ R) →
        (∮ z in C(0, R), ∑ c ∈ s, (m c : ℂ) * (z - c)⁻¹)
          = ∑ c ∈ s, (m c : ℂ) * ∮ z in C(0, R), (z - c)⁻¹ := by
      intro R hR hc
      rw [circleIntegral.integral_fun_sum fun c hcs => ipole R c (m c) hR (hc c hcs)]
      exact Finset.sum_congr rfl fun c _ => circleIntegral.integral_const_mul _ _ _ _
    set W : ℂ := ∮ z in C(0, 1), logDeriv (fun z => F z - v) z with hW
    -- the outer side
    have hWF : W = 2 * π * I * (1 - ∑ c ∈ s, (m c : ℂ)) := by
      -- a large circle
      have h3 : ∀ᶠ z in cobounded ℂ, ‖F z - z‖ < 1 :=
        (tendsto_zero_iff_norm_tendsto_zero.1 hq0).eventually (gt_mem_nhds one_pos)
      obtain ⟨R0, -, hR0⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h3
      obtain ⟨M, hM⟩ := (s.finite_toSet.isBounded).exists_norm_le
      set R := max (max R0 M) (‖v‖ + 2) + 1 with hR
      have hRv : ‖v‖ + 2 < R := by
        have := le_max_right (max R0 M) (‖v‖ + 2)
        linarith
      have hRR0 : R0 ≤ R := by
        have := le_max_left (max R0 M) (‖v‖ + 2)
        have := le_max_left R0 M
        linarith
      have hRM : M < R := by
        have := le_max_left (max R0 M) (‖v‖ + 2)
        have := le_max_right R0 M
        linarith
      have hR1 : 1 ≤ R := by
        have := norm_nonneg v
        linarith
      have hcR : ∀ c ∈ s, ‖c‖ ≠ R := fun c hc =>
        ((hM c (Finset.mem_coe.2 hc)).trans_lt hRM).ne
      have hsR : ∀ z ∈ sphere (0:ℂ) R, z ∈ E' ∧ z ∉ s ∧ 1 < ‖z - v‖ ∧ ‖F z - z‖ < 1 := by
        intro z hz
        have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
        refine ⟨show p1 < ‖z‖ by rw [hzn]; linarith, fun h => hcR z h hzn, ?_,
          hR0 (show R0 ≤ ‖z‖ from hzn.symm ▸ hRR0)⟩
        have := norm_sub_norm_le z v
        linarith
      have hFR : ∀ z ∈ sphere (0:ℂ) R, F z - v ≠ 0 := by
        intro z hz h
        obtain ⟨-, -, h4, h5⟩ := hsR z hz
        rw [sub_eq_zero.1 h, norm_sub_rev] at h5
        linarith
      have hbig : (∮ z in C(0, R), logDeriv (fun z => F z - v) z) = 2 * π * I := by
        have hR0' : (0:ℝ) ≤ R := zero_le_one.trans hR1
        have hzv : ∀ z ∈ sphere (0:ℂ) R, z - v ≠ 0 := fun z hz h => by
          have h4 := (hsR z hz).2.2.1
          rw [h, norm_zero] at h4
          linarith
        have hlog : (∮ z in C(0, R), (logDeriv (fun z => F z - v) z - (z - v)⁻¹)) = 0 := by
          refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
            (f := fun z => log ((F z - v) / (z - v))) hR0' fun z hz => ?_
          obtain ⟨hzE, -, h4, h5⟩ := hsR z hz
          have hd1 : HasDerivAt (fun w => F w - v) (deriv F z) z :=
            ((hFd z (hE'E hzE)).hasDerivAt).sub_const v
          have hd2 : HasDerivAt (fun w => (F w - v) / (w - v))
              ((deriv F z * (z - v) - (F z - v) * 1) / (z - v) ^ 2) z :=
            hd1.div ((hasDerivAt_id z).sub_const v) (hzv z hz)
          have hslit : (F z - v) / (z - v) ∈ slitPlane := by
            have hlt : ‖(F z - z) / (z - v)‖ < 1 := by
              rw [norm_div, div_lt_one (zero_lt_one.trans h4)]
              exact h5.trans h4
            have e : (F z - v) / (z - v) = 1 + (F z - z) / (z - v) := by
              have := hzv z hz
              field_simp
              ring
            rw [e]
            exact mem_slitPlane_of_norm_lt_one hlt
          refine (hd2.clog hslit).hasDerivWithinAt.congr_deriv ?_
          have h6 := hzv z hz
          have h7 := hFR z hz
          rw [logDeriv_apply, deriv_sub_const]
          field_simp
        have hi1 : CircleIntegrable (logDeriv (fun z => F z - v)) 0 R := by
          have hFa' : AnalyticOnNhd ℂ (fun z => F z - v) E' :=
            (hFa.mono hE'E).sub analyticOnNhd_const
          refine ContinuousOn.circleIntegrable hR0' ?_
          refine ContinuousOn.div (fun z hz => ?_) (fun z hz => ?_) hFR
          · exact (hFa'.deriv z (hsR z hz).1).continuousAt.continuousWithinAt
          · exact (hFa' z (hsR z hz).1).continuousAt.continuousWithinAt
        have hi2 : CircleIntegrable (fun z => (z - v)⁻¹) 0 R :=
          ((continuousOn_id.sub continuousOn_const).inv₀ hzv).circleIntegrable hR0'
        rw [circleIntegral.integral_sub hi1 hi2,
          circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 (by linarith))] at hlog
        exact sub_eq_zero.1 hlog
      have hdec : ∀ T : ℝ, 0 ≤ T → p1 < T → (∀ z ∈ sphere (0:ℂ) T, z ∈ E' ∧ z ∉ s) →
          (∀ c ∈ s, ‖c‖ ≠ T) →
          (∮ z in C(0, T), logDeriv (fun z => F z - v) z)
            = (∑ c ∈ s, (m c : ℂ) * ∮ z in C(0, T), (z - c)⁻¹)
              + ∮ z in C(0, T), logDeriv h z := by
        intro T hT hpT hz hc
        rw [← hsumint T hT hc, ← circleIntegral.integral_add (hsum T hT hc) (hhc T hpT)]
        exact circleIntegral.integral_congr hT fun z hzs => hld z (hz z hzs).1 (hz z hzs).2
      have d1 := hdec 1 zero_le_one hp11 (fun z hz => ⟨(hS1 z hz).1, (hS1 z hz).2.2.1⟩)
        (fun c hc => ((hs c).1 hc).1.ne')
      have dR := hdec R (zero_le_one.trans hR1) (hp11.trans_le hR1)
        (fun z hz => ⟨(hsR z hz).1, (hsR z hz).2.1⟩) hcR
      have z1 : ∀ c ∈ s, (∮ z in C(0, 1), (z - c)⁻¹) = 0 := by
        intro c hc
        refine DiffContOnCl.circleIntegral_eq_zero zero_le_one (DifferentiableOn.diffContOnCl ?_)
        refine (differentiableOn_id.sub_const c).inv fun w hw => sub_ne_zero.2 fun h => ?_
        have h3 : w ∈ closedBall (0:ℂ) 1 := closure_ball_subset_closedBall hw
        rw [mem_closedBall_zero_iff] at h3
        have h4 : w = c := h
        exact absurd ((hs c).1 hc).1 (not_lt.2 (h4 ▸ h3))
      have zR : ∀ c ∈ s, (∮ z in C(0, R), (z - c)⁻¹) = 2 * π * I := fun c hc =>
        circleIntegral.integral_sub_inv_of_mem_ball
          (mem_ball_zero_iff.2 ((hM c (Finset.mem_coe.2 hc)).trans_lt hRM))
      have hhR : (∮ z in C(0, R), logDeriv h z) = ∮ z in C(0, 1), logDeriv h z := by
        have hsub : closedBall (0:ℂ) R \ ball 0 1 ⊆ E' := by
          rintro w ⟨-, hw⟩
          rw [mem_ball_zero_iff, not_lt] at hw
          exact hp11.trans_le hw
        refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable one_pos hR1
          countable_empty (hhd.continuousOn.mono hsub) fun w hw => ?_
        exact hhd.differentiableAt (hE'o.mem_nhds
          (hsub ⟨ball_subset_closedBall hw.1.1, fun h => hw.1.2 (ball_subset_closedBall h)⟩))
      rw [Finset.sum_congr rfl (fun c hc => (by rw [z1 c hc, mul_zero] : _ = (0:ℂ)))] at d1
      rw [Finset.sum_const_zero, zero_add] at d1
      rw [Finset.sum_congr rfl (fun c hc => (by rw [zR c hc] : _ = (m c : ℂ) * (2 * π * I))),
        hbig, hhR, ← d1, ← hW, ← Finset.sum_mul] at dR
      linear_combination -dR
    -- the inner side
    have hWG : W = 2 * π * I * ∑ c ∈ t, (n c : ℂ) := by
      have hkd : ∀ u ∈ inside phi ∪ phi '' ann p1 p2, DifferentiableAt ℂ (logDeriv k) u :=
        fun u hu => ((hka.deriv.div hka hk0) u hu).differentiableAt
      have hC := A.curve_cauchy hor hp10 (ha1.trans hp1r) hp11 hp21 (hp2r.trans hb2) hkd
      have hphiS : ∀ z ∈ sphere (0:ℂ) 1, phi z ∈ V ∧ phi z ∉ t := by
        intro z hz
        refine ⟨Or.inr (mem_image_of_mem phi (hS1 z hz).2.1), fun h => ?_⟩
        exact hinsub _ ((ht _).1 h).1 (mem_image_of_mem phi hz)
      have hS := A.sphere_subset A.ha A.hb
      have hpc : ContinuousOn phi (sphere 0 1) := A.continuousOn.mono hS
      have hdc : ContinuousOn (deriv phi) (sphere 0 1) := A.continuousOn_deriv.mono hS
      have iin : ∀ c ∈ t, CircleIntegrable
          (fun z => (n c : ℂ) * (deriv phi z / (phi z - c))) 0 1 := by
        intro c hc
        refine (continuousOn_const.mul (hdc.div (hpc.sub continuousOn_const)
          fun z hz => sub_ne_zero.2 fun h => ?_)).circleIntegrable zero_le_one
        exact (hphiS z hz).2 (h ▸ hc)
      have ik : CircleIntegrable (fun z => logDeriv k (phi z) * deriv phi z) 0 1 := by
        refine ContinuousOn.circleIntegrable zero_le_one (ContinuousOn.mul (fun z hz => ?_) hdc)
        exact (hkd _ (hphiS z hz).1).continuousAt.comp_continuousWithinAt (hpc z hz)
      have isum : CircleIntegrable
          (fun z => ∑ c ∈ t, (n c : ℂ) * (deriv phi z / (phi z - c))) 0 1 := by
        have := CircleIntegrable.sum t (f := fun c z => (n c : ℂ) * (deriv phi z / (phi z - c)))
          (c := 0) (R := 1) iin
        have e : (∑ c ∈ t, fun z => (n c : ℂ) * (deriv phi z / (phi z - c)))
            = fun z => ∑ c ∈ t, (n c : ℂ) * (deriv phi z / (phi z - c)) := by
          funext z
          rw [Finset.sum_apply]
        rwa [e] at this
      have e : EqOn (logDeriv (fun z => F z - v))
          (fun z => (∑ c ∈ t, (n c : ℂ) * (deriv phi z / (phi z - c)))
            + logDeriv k (phi z) * deriv phi z) (sphere 0 1) := by
        intro z hz
        have hzm := (hS1 z hz).2.1
        have hchain : deriv F z = deriv G (phi z) * deriv phi z := by
          have hev : F =ᶠ[𝓝 z] fun w => G (phi w) := by
            filter_upwards [(isOpen_ann p1 p2).mem_nhds hzm] with w hw
            exact hFG w ⟨hp1r.trans hw.1, hw.2.trans hp2r⟩
          rw [hev.deriv_eq]
          exact deriv_comp z (hVd _ (hphiS z hz).1)
            (A.hd.differentiableAt ((isOpen_ann a b).mem_nhds (hS hz)))
        have h3 := hld' (phi z) (hphiS z hz).1 (hphiS z hz).2
        have h4 : logDeriv (fun z => F z - v) z
            = logDeriv (fun u => G u - v) (phi z) * deriv phi z := by
          rw [logDeriv_apply, logDeriv_apply, deriv_sub_const, deriv_sub_const, hchain,
            hFG z ⟨hp1r.trans hzm.1, hzm.2.trans hp2r⟩, div_mul_eq_mul_div]
        show logDeriv (fun z => F z - v) z = _
        rw [h4, h3, add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [div_eq_mul_inv]
        ring
      have hval : ∀ c ∈ t, (∮ z in C(0, 1), (n c : ℂ) * (deriv phi z / (phi z - c)))
          = (n c : ℂ) * (2 * π * I) := by
        intro c hc
        rw [circleIntegral.integral_const_mul]
        exact congrArg _ ((ht c).1 hc).1.2
      rw [hW, circleIntegral.integral_congr zero_le_one e, circleIntegral.integral_add isum ik,
        hC, add_zero, circleIntegral.integral_fun_sum iin, Finset.sum_congr rfl hval,
        ← Finset.sum_mul, mul_comm]
    -- together
    have htot : (∑ c ∈ s, m c) + (∑ c ∈ t, n c) = 1 := by
      have h3 : (2 * π * I : ℂ) * ((∑ c ∈ s, (m c : ℂ)) + ∑ c ∈ t, (n c : ℂ))
          = (2 * π * I) * 1 := by
        linear_combination hWF - hWG
      have h4 := mul_left_cancel₀ h2pi h3
      exact_mod_cast h4
    have hsle : s.card ≤ ∑ c ∈ s, m c := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum hm
    have htle : t.card ≤ ∑ c ∈ t, n c := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum hn
    have hpos : 0 < s.card + t.card := by
      by_contra hc
      have hs0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
      have ht0 : t = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [hs0, ht0] at htot
      simp at htot
    omega
  -- the seam has no interior
  have hnull : volume (F '' sphere (0:ℂ) 1) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz => ?_) (Measure.addHaar_sphere volume 0 1)
    exact ((hFd z (show r1 < ‖z‖ from (mem_sphere_zero_iff_norm.1 hz).symm ▸ h1)).restrictScalars
      ℝ).differentiableWithinAt
  have avoid : ∀ W : Set ℂ, ∀ v, W ∈ 𝓝 v → ∃ v' ∈ W, v' ∉ F '' sphere (0:ℂ) 1 := by
    intro W v hW
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hW
    by_contra hc
    push Not at hc
    exact (measure_ball_pos volume v hδ).ne' (measure_mono_null (fun x hx => hc x (hb hx)) hnull)
  -- open mapping for both charts
  have hFopen : ∀ z : ℂ, r1 < ‖z‖ → ∀ N ∈ 𝓝 z, F '' N ∈ 𝓝 (F z) := by
    intro z hz N hN
    rcases (hFa z hz).eventually_constant_or_nhds_le_map_nhds with h | h
    · exact absurd (hFa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hEc hz h)
        (hFnc (F z))
    · exact h (image_mem_map hN)
  have hGopen : ∀ u ∈ inside phi, ∀ N ∈ 𝓝 u, G '' N ∈ 𝓝 (G u) := by
    intro u hu N hN
    have hGa : AnalyticOnNhd ℂ G (inside phi) :=
      DifferentiableOn.analyticOnNhd (fun x hx => (hGin x hx).differentiableWithinAt) hinO
    rcases (hGa u hu).eventually_constant_or_nhds_le_map_nhds with h | h
    swap
    · exact h (image_mem_map hN)
    exfalso
    have h3 := hGa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hinc hu h
    have hm : (((r1 + 1) / 2 : ℝ) : ℂ) ∈ ann r1 1 := by
      have h : ‖(((r1 + 1) / 2 : ℝ) : ℂ)‖ = (r1 + 1) / 2 := by
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨h.symm ▸ (by linarith), h.symm ▸ (by linarith)⟩
    have h4 : F =ᶠ[𝓝 (((r1 + 1) / 2 : ℝ) : ℂ)] fun _ => G u := by
      filter_upwards [(isOpen_ann r1 1).mem_nhds hm] with w hw
      rw [hFG w ⟨hw.1, hw.2.trans h2⟩]
      exact h3 (hinw w hw.1 hw.2)
    exact hFnc (G u) (hFa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hEc
      (show r1 < ‖(((r1 + 1) / 2 : ℝ) : ℂ)‖ from hm.1) h4)
  -- a value taken near a point of the closed exterior is taken by one of the charts
  have near : ∀ w : ℂ, r1 < ‖w‖ → F w ∉ F '' sphere (0:ℂ) 1 →
      (1 < ‖w‖) ∨ (‖w‖ < 1 ∧ phi w ∈ inside phi ∧ G (phi w) = F w) := by
    intro w hw hv
    rcases lt_trichotomy ‖w‖ 1 with h | h | h
    · exact Or.inr ⟨h, hinw w hw h, (hFG w ⟨hw, h.trans h2⟩).symm⟩
    · exact absurd (mem_image_of_mem F (mem_sphere_zero_iff_norm.2 h)) hv
    · exact Or.inl h
  have two : ∀ v', v' ∉ F '' sphere (0:ℂ) 1 → ∀ p q : ℂ ⊕ ℂ,
      (∀ x, p = Sum.inl x ∨ q = Sum.inl x → 1 < ‖x‖ ∧ F x = v') →
      (∀ x, p = Sum.inr x ∨ q = Sum.inr x → x ∈ inside phi ∧ G x = v') → p = q := by
    intro v' hv' p q hl hr
    obtain ⟨s, t, hs, ht, hcard⟩ := count v' hv'
    have h3 : (s.disjSum t).card ≤ 1 := by rw [Finset.card_disjSum]; omega
    have hmem : ∀ x : ℂ ⊕ ℂ, x = p ∨ x = q → x ∈ s.disjSum t := by
      intro x hx
      rcases x with x | x
      · rw [Finset.inl_mem_disjSum, hs]
        exact hl x (hx.imp Eq.symm Eq.symm)
      · rw [Finset.inr_mem_disjSum, ht]
        exact hr x (hx.imp Eq.symm Eq.symm)
    exact Finset.card_le_one.1 h3 p (hmem p (Or.inl rfl)) q (hmem q (Or.inr rfl))
  -- the point of the glued sphere given by a point near the closed exterior
  set pt : ℂ → ℂ ⊕ ℂ := fun w => if 1 < ‖w‖ then Sum.inl w else Sum.inr (phi w) with hpt
  have ptl : ∀ w v', r1 < ‖w‖ → F w = v' → v' ∉ F '' sphere (0:ℂ) 1 →
      (∀ x, pt w = Sum.inl x → 1 < ‖x‖ ∧ F x = v') ∧
      (∀ x, pt w = Sum.inr x → x ∈ inside phi ∧ G x = v') := by
    intro w v' hw hwv hv'
    rcases near w hw (hwv ▸ hv') with h | ⟨h, hi, hg⟩
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simp only [hpt, if_pos h, Sum.inl.injEq] at hx
        exact hx ▸ ⟨h, hwv⟩
      · simp only [hpt, if_pos h, reduceCtorEq] at hx
    · have h' : ¬ 1 < ‖w‖ := not_lt.2 h.le
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simp only [hpt, if_neg h', reduceCtorEq] at hx
      · simp only [hpt, if_neg h', Sum.inr.injEq] at hx
        exact hx ▸ ⟨hi, hg.trans hwv⟩
  -- injectivity across the seam
  have injFF : ∀ z z' : ℂ, 1 ≤ ‖z‖ → 1 ≤ ‖z'‖ → F z = F z' → z = z' := by
    intro z z' hz hz' he
    by_contra hne
    have hd : 0 < dist z z' := dist_pos.2 hne
    set δ := min (dist z z' / 2) (1 - r1) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hd) (by linarith)
    have hrad : ∀ x : ℂ, 1 ≤ ‖x‖ → ∀ w ∈ ball x δ, r1 < ‖w‖ := by
      intro x hx w hw
      have h3 := norm_sub_norm_le x w
      rw [← dist_eq_norm, dist_comm] at h3
      have := mem_ball.1 hw
      have := min_le_right (dist z z' / 2) (1 - r1)
      linarith
    have hN1 := hFopen z (h1.trans_le hz) _ (ball_mem_nhds z hδ0)
    have hN2 := hFopen z' (h1.trans_le hz') _ (ball_mem_nhds z' hδ0)
    rw [← he] at hN2
    obtain ⟨v', ⟨⟨w, hw, hwv⟩, ⟨w', hw', hwv'⟩⟩, hv'⟩ := avoid _ _ (inter_mem hN1 hN2)
    have hdis : w ≠ w' := by
      intro h
      have h3 := dist_triangle z w z'
      rw [dist_comm z w] at h3
      have h4 : dist w z < δ := hw
      have h5 : dist w z' < δ := h ▸ hw'
      have := min_le_left (dist z z' / 2) (1 - r1)
      linarith
    have p1 := ptl w v' (hrad z hz w hw) hwv hv'
    have p2 := ptl w' v' (hrad z' hz' w' hw') hwv' hv'
    have h6 := two v' hv' (pt w) (pt w')
      (fun x hx => hx.elim (p1.1 x) (p2.1 x)) (fun x hx => hx.elim (p1.2 x) (p2.2 x))
    have hwa : ∀ y y' : ℂ, r1 < ‖y‖ → ¬ 1 < ‖y‖ → y ∈ ann a b := fun y _ hy h =>
      ⟨ha1.trans hy, (not_lt.1 h).trans_lt A.hb⟩
    by_cases c1 : 1 < ‖w‖ <;> by_cases c2 : 1 < ‖w'‖
    · simp only [hpt, if_pos c1, if_pos c2, Sum.inl.injEq] at h6
      exact hdis h6
    · simp only [hpt, if_pos c1, if_neg c2, reduceCtorEq] at h6
    · simp only [hpt, if_neg c1, if_pos c2, reduceCtorEq] at h6
    · simp only [hpt, if_neg c1, if_neg c2, Sum.inr.injEq] at h6
      exact hdis (A.hi (hwa w w (hrad z hz w hw) c1) (hwa w' w' (hrad z' hz' w' hw') c2) h6)
  have injFG : ∀ z u : ℂ, 1 ≤ ‖z‖ → u ∈ inside phi → F z ≠ G u := by
    intro z u hz hu he
    obtain ⟨δ1, hδ1, hu1⟩ := Metric.isOpen_iff.1 hinO u hu
    -- a neighbourhood of `z` whose inner part stays away from `u`
    obtain ⟨δ, hδ, δ2, hδ2, hsep⟩ : ∃ δ > 0, ∃ δ2 > 0, ∀ w ∈ ball z δ,
        r1 < ‖w‖ ∧ (¬ 1 < ‖w‖ → phi w ∉ ball u δ2) := by
      have hrad : ∀ᶠ w in 𝓝 z, r1 < ‖w‖ := hEo.mem_nhds (h1.trans_le hz)
      rcases hz.lt_or_eq with h | h
      · have h3 : ∀ᶠ w in 𝓝 z, 1 < ‖w‖ :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds h
        obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hrad.and h3)
        exact ⟨δ, hδ, 1, one_pos, fun w hw => ⟨(hb w hw).1, fun hc => absurd (hb w hw).2 hc⟩⟩
      · have hzS : z ∈ sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.2 h.symm
        have hzU := A.sphere_subset A.ha A.hb hzS
        have hne : phi z ≠ u := fun hc => hinsub u hu (hc ▸ mem_image_of_mem phi hzS)
        have hd : 0 < dist (phi z) u := dist_pos.2 hne
        have h3 : ∀ᶠ w in 𝓝 z, dist (phi z) u / 2 < dist (phi w) u := by
          have hc : ContinuousAt (fun w => dist (phi w) u) z :=
            (A.hd.differentiableAt ((isOpen_ann a b).mem_nhds hzU)).continuousAt.dist
              continuousAt_const
          exact hc.eventually (lt_mem_nhds (half_lt_self hd))
        obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hrad.and h3)
        exact ⟨δ, hδ, _, half_pos hd, fun w hw => ⟨(hb w hw).1, fun _ hc =>
          lt_irrefl _ ((hb w hw).2.trans (mem_ball.1 hc))⟩⟩
    have hN1 := hFopen z (h1.trans_le hz) _ (ball_mem_nhds z hδ)
    have hN2 := hGopen u hu _ (ball_mem_nhds u (lt_min hδ1 hδ2))
    rw [← he] at hN2
    obtain ⟨v', ⟨⟨w, hw, hwv⟩, ⟨x, hx, hxv⟩⟩, hv'⟩ := avoid _ _ (inter_mem hN1 hN2)
    have hxin : x ∈ inside phi := hu1 (ball_subset_ball (min_le_left _ _) hx)
    have p1 := ptl w v' (hsep w hw).1 hwv hv'
    have h6 := two v' hv' (pt w) (Sum.inr x)
      (fun y hy => hy.elim (p1.1 y) (fun h => by simp at h))
      (fun y hy => hy.elim (p1.2 y) (fun h => (Sum.inr.inj h) ▸ ⟨hxin, hxv⟩))
    by_cases c1 : 1 < ‖w‖
    · simp only [hpt, if_pos c1, reduceCtorEq] at h6
    · simp only [hpt, if_neg c1, Sum.inr.injEq] at h6
      exact (hsep w hw).2 c1 (h6 ▸ ball_subset_ball (min_le_right _ _) hx)
  have injGG : ∀ u u' : ℂ, u ∈ inside phi → u' ∈ inside phi → G u = G u' → u = u' := by
    intro u u' hu hu' he
    by_contra hne
    have hd : 0 < dist u u' := dist_pos.2 hne
    obtain ⟨δ1, hδ1, hu1⟩ := Metric.isOpen_iff.1 hinO u hu
    obtain ⟨δ2, hδ2, hu2⟩ := Metric.isOpen_iff.1 hinO u' hu'
    set δ := min (dist u u' / 2) (min δ1 δ2) with hδ
    have hδ0 : 0 < δ := lt_min (half_pos hd) (lt_min hδ1 hδ2)
    have hN1 := hGopen u hu _ (ball_mem_nhds u hδ0)
    have hN2 := hGopen u' hu' _ (ball_mem_nhds u' hδ0)
    rw [← he] at hN2
    obtain ⟨v', ⟨⟨x, hx, hxv⟩, ⟨x', hx', hxv'⟩⟩, hv'⟩ := avoid _ _ (inter_mem hN1 hN2)
    have hxin : x ∈ inside phi :=
      hu1 (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)
    have hxin' : x' ∈ inside phi :=
      hu2 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx')
    have h6 := two v' hv' (Sum.inr x) (Sum.inr x')
      (fun y hy => hy.elim (fun h => by simp at h) (fun h => by simp at h))
      (fun y hy => hy.elim (fun h => (Sum.inr.inj h) ▸ ⟨hxin, hxv⟩)
        (fun h => (Sum.inr.inj h) ▸ ⟨hxin', hxv'⟩))
    have hxx : x = x' := Sum.inr.inj h6
    have h3 := dist_triangle u x u'
    rw [dist_comm u x] at h3
    have h4 : dist x u < δ := hx
    have h5 : dist x u' < δ := hxx ▸ hx'
    have := min_le_left (dist u u' / 2) (min δ1 δ2)
    linarith
  -- assembly
  have hsmall : ∀ w : ℂ, r1 < ‖w‖ → ¬ 1 ≤ ‖w‖ → phi w ∈ inside phi ∧ F w = G (phi w) :=
    fun w hw h => ⟨hinw w hw (not_le.1 h), hFG w ⟨hw, (not_le.1 h).trans h2⟩⟩
  have hbig : ∀ w : ℂ, r1 < ‖w‖ → 1 ≤ ‖w‖ → w ∈ ann a b ∨ r2 ≤ ‖w‖ := by
    intro w hw _
    rcases lt_or_ge ‖w‖ r2 with h | h
    · exact Or.inl ⟨ha1.trans hw, h.trans hb2⟩
    · exact Or.inr h
  refine ⟨F, G, r1, r2, ha1.le, h1, h2, hb2.le, fun z hz => (hFd z hz).differentiableWithinAt,
    ?_, ?_, ?_, hO, fun z hz hz2 => hFG z ⟨hz, hz2⟩, ?_⟩
  · intro w hw w' hw' he
    have hwa : ∀ y : ℂ, r1 < ‖y‖ → ¬ 1 ≤ ‖y‖ → y ∈ ann a b := fun y hy h =>
      ⟨ha1.trans hy, (not_le.1 h).trans A.hb⟩
    by_cases c1 : 1 ≤ ‖w‖ <;> by_cases c2 : 1 ≤ ‖w'‖
    · exact injFF w w' c1 c2 he
    · obtain ⟨i, g⟩ := hsmall w' hw' c2
      exact absurd (he.trans g) (injFG w _ c1 i)
    · obtain ⟨i, g⟩ := hsmall w hw c1
      exact absurd (he.symm.trans g) (injFG w' _ c2 i)
    · obtain ⟨i, g⟩ := hsmall w hw c1
      obtain ⟨i', g'⟩ := hsmall w' hw' c2
      exact A.hi (hwa w hw c1) (hwa w' hw' c2) (injGG _ _ i i' (g.symm.trans (he.trans g')))
  · rintro u (hu | ⟨z, hz, rfl⟩)
    · exact (hGin u hu).differentiableWithinAt
    · exact (hGann z hz.1 hz.2).differentiableWithinAt
  · have rep : ∀ u ∈ inside phi ∪ phi '' {z | r1 < ‖z‖ ∧ ‖z‖ < r2},
        u ∈ inside phi ∨ ∃ z : ℂ, r1 < ‖z‖ ∧ ‖z‖ < r2 ∧ 1 ≤ ‖z‖ ∧ phi z = u := by
      rintro u (hu | ⟨z, hz, rfl⟩)
      · exact Or.inl hu
      rcases lt_or_ge ‖z‖ 1 with h | h
      · exact Or.inl (hinw z hz.1 h)
      · exact Or.inr ⟨z, hz.1, hz.2, h, rfl⟩
    intro u hu u' hu' he
    rcases rep u hu with c1 | ⟨z, hz1, hz2, hz, rfl⟩ <;>
      rcases rep u' hu' with c2 | ⟨z', hz1', hz2', hz', rfl⟩
    · exact injGG u u' c1 c2 he
    · rw [← hFG z' ⟨hz1', hz2'⟩] at he
      exact absurd he.symm (injFG z' u hz' c1)
    · rw [← hFG z ⟨hz1, hz2⟩] at he
      exact absurd he (injFG z u' hz c2)
    · rw [← hFG z ⟨hz1, hz2⟩, ← hFG z' ⟨hz1', hz2'⟩] at he
      rw [injFF z z' hz hz' he]
  · refine IsCompl.of_eq ?_ ?_
    · refine eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨⟨z, hz, rfl⟩, ⟨u, hu, he⟩⟩ := hv
      exact injFG z u hz hu he.symm
    · refine eq_univ_of_forall fun v => ?_
      by_cases hv : v ∈ F '' sphere (0:ℂ) 1
      · obtain ⟨z, hz, rfl⟩ := hv
        exact Or.inl ⟨z, (mem_sphere_zero_iff_norm.1 hz).ge, rfl⟩
      obtain ⟨s, t, hs, ht, hcard⟩ := count v hv
      rcases s.eq_empty_or_nonempty with h | ⟨z, hz⟩
      · rw [h, Finset.card_empty, zero_add] at hcard
        obtain ⟨u, hu⟩ := Finset.card_pos.1 (hcard ▸ Nat.one_pos)
        exact Or.inr ⟨u, ((ht u).1 hu).1, ((ht u).1 hu).2⟩
      · exact Or.inl ⟨z, ((hs z).1 hz).1.le, ((hs z).1 hz).2⟩

end Annular

/-- Sewing a sphere along an analytic curve. -/
theorem sew_curve {phi : ℂ → ℂ} {a b : ℝ} (ha : a < 1) (hb : 1 < b)
    (hd : DifferentiableOn ℂ phi {z | a < ‖z‖ ∧ ‖z‖ < b})
    (hi : InjOn phi {z | a < ‖z‖ ∧ ‖z‖ < b})
    (hor : (inside phi).Nonempty) :
    ∃ (F G : ℂ → ℂ) (r' r1 : ℝ), a ≤ r' ∧ r' < 1 ∧ 1 < r1 ∧ r1 ≤ b ∧
      DifferentiableOn ℂ F {z | r' < ‖z‖} ∧ InjOn F {z | r' < ‖z‖} ∧
      DifferentiableOn ℂ G (inside phi ∪ phi '' {z | r' < ‖z‖ ∧ ‖z‖ < r1}) ∧
      InjOn G (inside phi ∪ phi '' {z | r' < ‖z‖ ∧ ‖z‖ < r1}) ∧
      (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) ∧
      (∀ z, r' < ‖z‖ → ‖z‖ < r1 → F z = G (phi z)) ∧
      IsCompl (F '' {z | 1 ≤ ‖z‖}) (G '' inside phi) :=
  Annular.sew ⟨ha, hb, hd, hi⟩ hor

end IGBlueprint.PrintedIV.Sew
