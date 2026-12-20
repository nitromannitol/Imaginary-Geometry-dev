import IGBlueprint.Lib.N74_1Chart

/-!
# Node 74.1, (D3): univalence across a collar of an arc, and the comparison of chords

(IG.tex, proof of Lemma "The derivative at the seed": "Thus `h F_v` is defined inside a
fixed-width collar of `A_v` and avoids zero there … Reflection gives univalence across `A_v` …
Koebe distortion on a bounded chain of disks therefore gives `|h F_v(A_v)| ≍ |(h F_v)'(o_v)|`".)

* `collar`: a map of the disc into the disc, univalent and nonvanishing near an arc of the circle,
  with boundary values of modulus one along the arc, extends univalently across a collar of the
  arc of half the width (Schwarz reflection `z ↦ 1 / conj z`);
* `chord_comparable`: for a univalent map on a collar, the chord between the images of the ends of
  the arc is comparable with the derivative at any point of the arc;
* `deriv_eq_of_eqOn`: two maps analytic at a circle point that agree on the inner half of a disc
  about it have the same derivative there.
-/

open Set Filter Topology Metric ComplexConjugate
open scoped Real

namespace IGBlueprint.Lib.N74_1Collar

open IGBlueprint IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.N74_1Refl IGBlueprint.Lib.N74_1Chart

local notation "D" => ball (0 : ℂ) 1

/-! ### The reflection in the circle -/

/-- The reflection in the unit circle. -/
noncomputable def rf (z : ℂ) : ℂ := (conj z)⁻¹

theorem norm_rf (z : ℂ) : ‖rf z‖ = ‖z‖⁻¹ := by
  rw [rf, norm_inv, Complex.norm_conj]

theorem rf_rf (z : ℂ) : rf (rf z) = z := by
  rw [rf, rf, map_inv₀, Complex.conj_conj, inv_inv]

theorem conj_mul_self {ζ : ℂ} (hζ : ‖ζ‖ = 1) : conj ζ * ζ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num

theorem rf_of_norm_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : rf ζ = ζ := by
  rw [rf, eq_inv_of_mul_eq_one_left (conj_mul_self hζ), inv_inv]

theorem dist_rf_le {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : 1 ≤ ‖z‖) : dist (rf z) ζ ≤ dist z ζ := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hc0 : conj z ≠ 0 := (map_ne_zero _).2 hz0
  have h : rf z - ζ = (conj ζ - conj z) * ζ / conj z := by
    rw [rf, eq_div_iff hc0, sub_mul, inv_mul_cancel₀ hc0, sub_mul, conj_mul_self hζ]; ring
  rw [dist_eq_norm, dist_eq_norm, h, norm_div, norm_mul, hζ, mul_one, Complex.norm_conj, ← map_sub,
    Complex.norm_conj, norm_sub_rev]
  exact div_le_self (norm_nonneg _) hz

theorem differentiableAt_rf_comp {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hf : DifferentiableAt ℂ f (rf z))
    (hf0 : f (rf z) ≠ 0) : DifferentiableAt ℂ (fun w => rf (f (rf w))) z := by
  have hk : DifferentiableAt ℂ (fun u => (f u)⁻¹) (conj (z⁻¹)) := by
    have : rf z = conj (z⁻¹) := by rw [rf, map_inv₀]
    rw [← this]; exact hf.inv hf0
  have h1 := hk.conj_conj
  rw [Complex.conj_conj] at h1
  have h2 : DifferentiableAt ℂ (fun w => (conj ∘ (fun u => (f u)⁻¹) ∘ conj) (w⁻¹)) z :=
    h1.comp z (differentiableAt_inv hz)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [Function.comp, rf, map_inv₀]

/-! ### The collar -/

/-- The collar of width `r` about the arc `cis '' [α, β]`. -/
def V (α β r : ℝ) : Set ℂ := ⋃ θ ∈ Icc α β, ball (cis θ) r

theorem isOpen_V (α β r : ℝ) : IsOpen (V α β r) := isOpen_biUnion fun _ _ => isOpen_ball

theorem ball_subset_V {α β r θ : ℝ} (hθ : θ ∈ Icc α β) : ball (cis θ) r ⊆ V α β r :=
  subset_biUnion_of_mem (u := fun θ => ball (cis θ) r) hθ

theorem ball_subset_V2 {α β δ : ℝ} {z : ℂ} (hz : z ∈ V α β δ) : ball z δ ⊆ V α β (2 * δ) := by
  obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.1 hz
  refine fun w hw => mem_iUnion₂.2 ⟨θ, hθ, ?_⟩
  rw [mem_ball] at *
  linarith [dist_triangle w z (cis θ)]

theorem rf_mem_V {α β δ : ℝ} {z : ℂ} (hz : z ∈ V α β δ) (hz1 : 1 ≤ ‖z‖) : rf z ∈ V α β δ := by
  obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.1 hz
  exact mem_iUnion₂.2 ⟨θ, hθ, (dist_rf_le (norm_cis' θ) hz1).trans_lt hzθ⟩

theorem rf_mem_ball {ζ z : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hz : z ∈ ball ζ r) (hz1 : 1 < ‖z‖) :
    rf z ∈ D ∩ ball ζ r := by
  refine ⟨mem_ball_zero_iff.2 ?_, (dist_rf_le hζ hz1.le).trans_lt hz⟩
  rw [norm_rf]; exact inv_lt_one_of_one_lt₀ hz1

/-- Points of the circle near a circle point, other than it. -/
theorem tendsto_rot {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Tendsto (fun t : ℝ => ζ * cis t) (𝓝[≠] 0) (𝓝[≠] ζ) := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun t : ℝ => ζ * cis t := continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have := hc.tendsto 0
    simp only [cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  · obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (Ioo_mem_nhds (show -(2 * π) < 0 by
      linarith [Real.pi_pos]) (show (0 : ℝ) < 2 * π by linarith [Real.pi_pos]))
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds 0 hr), self_mem_nhdsWithin]
      with t ht ht0 h
    have h1 : cis t = cis 0 := by
      have := mul_left_cancel₀ hζ0 (h.trans (mul_one ζ).symm)
      rw [this, cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have ht' := hrs ht.2
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with hneg | hpos
    · exact eq_of_cis_eq (s := t + 2 * π) (θ := 0) ⟨by linarith [ht'.1], by linarith⟩
        (by rw [cis_add_two_pi, h1])
    · exact eq_of_cis_eq (s := t) (θ := 0) ⟨hpos, by linarith [ht'.2]⟩ h1

theorem norm_mul_cis {ζ : ℂ} (hζ : ‖ζ‖ = 1) (t : ℝ) : ‖ζ * cis t‖ = 1 := by
  rw [norm_mul, hζ, norm_cis', one_mul]

theorem V_mono {α β r r' : ℝ} (h : r ≤ r') : V α β r ⊆ V α β r' :=
  biUnion_mono subset_rfl fun _ _ => ball_subset_ball h

theorem continuousAt_rf {z : ℂ} (hz : z ≠ 0) : ContinuousAt rf z :=
  (Complex.continuous_conj.continuousAt).inv₀ ((map_ne_zero _).2 hz)

section Collar

variable {T : ℂ → ℂ} {α β δ : ℝ} (hδ : 0 < δ)
  (hTd : DifferentiableOn ℂ T (D ∩ V α β (2 * δ)))
  (hTD : MapsTo T (D ∩ V α β (2 * δ)) D)
  (hTi : InjOn T (D ∩ V α β (2 * δ)))
  (hT0 : ∀ z ∈ D ∩ V α β (2 * δ), T z ≠ 0)
  (hlim : ∀ z₀, ‖z₀‖ = 1 → z₀ ∈ V α β (2 * δ) → ∃ L, ‖L‖ = 1 ∧ Tendsto T (𝓝[D] z₀) (𝓝 L))
include hδ hTd hTD hTi hT0 hlim

/-- Univalence across a collar with the inside, boundary and outside of the circle
preserved by the reflected extension. -/
theorem collar_with_norm : ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (V α β δ) ∧ InjOn Ψ (V α β δ) ∧
    EqOn Ψ T (D ∩ V α β δ) ∧
    (∀ z ∈ V α β δ, (‖z‖ < 1 → ‖Ψ z‖ < 1) ∧ (‖z‖ = 1 → ‖Ψ z‖ = 1) ∧
      (1 < ‖z‖ → 1 < ‖Ψ z‖)) := by
  classical
  set W := D ∩ V α β (2 * δ) with hW
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_V _ _ _)
  have hVV : V α β δ ⊆ V α β (2 * δ) := V_mono (by linarith)
  set B := closedBall (0 : ℂ) 1 ∩ V α β (2 * δ) with hB
  have hcl : B ⊆ closure W := by
    intro z hz
    have := (isOpen_V α β (2 * δ)).inter_closure (t := D)
      ⟨hz.2, by rw [closure_ball _ one_ne_zero]; exact hz.1⟩
    rwa [inter_comm] at this
  have hlimW : ∀ x ∈ B, ∃ L, Tendsto T (𝓝[W] x) (𝓝 L) ∧ (‖x‖ = 1 → ‖L‖ = 1) := by
    intro x hx
    rcases (mem_closedBall_zero_iff.1 hx.1).lt_or_eq with hlt | heq
    · exact ⟨T x, hTd.continuousOn x ⟨mem_ball_zero_iff.2 hlt, hx.2⟩, fun h => absurd h hlt.ne⟩
    · obtain ⟨L, hL1, hL⟩ := hlim x heq hx.2
      exact ⟨L, hL.mono_left (nhdsWithin_mono _ inter_subset_left), fun _ => hL1⟩
  set Ψ₀ := extendFrom W T with hΨ₀
  have hΨ₀c : ContinuousOn Ψ₀ B :=
    continuousOn_extendFrom hcl fun x hx => (hlimW x hx).imp fun L h => h.1
  have hΨ₀W : ∀ z ∈ W, Ψ₀ z = T z := extendFrom_extends hTd.continuousOn
  have hΨ₀1 : ∀ z ∈ B, ‖z‖ = 1 → ‖Ψ₀ z‖ = 1 := by
    intro z hz hz1
    obtain ⟨L, hL, hL1⟩ := hlimW z hz
    rw [hΨ₀, extendFrom_eq (hcl hz) hL]; exact hL1 hz1
  set Ψ : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then Ψ₀ z else rf (T (rf z)) with hΨ
  have hΨin : ∀ z, ‖z‖ ≤ 1 → Ψ z = Ψ₀ z := fun z hz => if_pos hz
  have hΨout : ∀ z, 1 < ‖z‖ → Ψ z = rf (T (rf z)) := fun z hz => if_neg (not_le.2 hz)
  have hWin : ∀ z ∈ V α β δ, ‖z‖ < 1 → z ∈ W := fun z hz h => ⟨mem_ball_zero_iff.2 h, hVV hz⟩
  have hWout : ∀ z ∈ V α β δ, 1 < ‖z‖ → rf z ∈ W := fun z hz h =>
    ⟨mem_ball_zero_iff.2 (by rw [norm_rf]; exact inv_lt_one_of_one_lt₀ h), hVV (rf_mem_V hz h.le)⟩
  have hΨT : EqOn Ψ T (D ∩ V α β δ) := fun z hz => by
    have h1 := mem_ball_zero_iff.1 hz.1
    rw [hΨin z h1.le, hΨ₀W z (hWin z hz.2 h1)]
  -- differentiability
  have hdiff : ∀ z ∈ V α β δ, DifferentiableAt ℂ Ψ z := by
    intro z hz
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · have hzW := hWin z hz hlt
      refine (hTd.differentiableAt (hWo.mem_nhds hzW)).congr_of_eventuallyEq ?_
      filter_upwards [hWo.mem_nhds hzW] with w hw
      rw [hΨin w (mem_ball_zero_iff.1 hw.1).le, hΨ₀W w hw]
    · -- a circle point: reflection at the point
      have hzb : ball z δ ⊆ V α β (2 * δ) := ball_subset_V2 hz
      have hzB : z ∈ B := ⟨mem_closedBall_zero_iff.2 heq.le, hVV hz⟩
      obtain ⟨φ₀, ε, hε, hφa, hφeq, hφz, -⟩ := refl_core heq hδ
        (hTd.mono fun w hw => ⟨hw.1, hzb hw.2⟩) (fun w hw => hTD ⟨hw.1, hzb hw.2⟩)
        (hΨ₀c.mono fun w hw => ⟨hw.1, hzb hw.2⟩) (fun w hw => hΨ₀W w ⟨hw.1, hzb hw.2⟩)
        (fun w hw hw1 => hΨ₀1 w ⟨hw.1, hzb hw.2⟩ hw1)
      have hφz1 : ‖φ₀ z‖ = 1 := by rw [hφz]; exact hΨ₀1 z hzB heq
      have hz0 : z ≠ 0 := by rintro rfl; simp at heq
      -- a neighbourhood where `φ₀` is analytic and nonzero
      have hev : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ φ₀ w ∧ φ₀ w ≠ 0 :=
        hφa.eventually_analyticAt.and (hφa.continuousAt.eventually_ne (by
          rintro h; rw [h, norm_zero] at hφz1; exact zero_ne_one hφz1))
      obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.eventually_nhds_iff_ball.1 hev
      set ε' := min (min ε δ) r₁ with hε'
      have hε'0 : 0 < ε' := lt_min (lt_min hε hδ) hr₁
      have hε'ε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      have hε'δ : ε' ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
      have hε'r : ε' ≤ r₁ := min_le_right _ _
      -- on the circle, `φ₀` is the boundary value
      have hcirc : ∀ w, ‖w‖ = 1 → w ∈ ball z ε' → φ₀ w = Ψ₀ w := by
        intro w hw1 hw
        have hwB : w ∈ B := ⟨mem_closedBall_zero_iff.2 hw1.le, hzb (ball_subset_ball hε'δ hw)⟩
        set S := D ∩ ball z ε' with hS
        have hwS : w ∈ closure S := by
          have := (isOpen_ball (x := z) (ε := ε')).inter_closure (t := D)
            ⟨hw, by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hw1.le⟩
          rwa [inter_comm] at this
        haveI : (𝓝[S] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hwS
        have h1 : Tendsto φ₀ (𝓝[S] w) (𝓝 (φ₀ w)) :=
          ((hr₁s w (mem_ball.2 ((mem_ball.1 hw).trans_le hε'r))).1.continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        have h2 : Tendsto Ψ₀ (𝓝[S] w) (𝓝 (Ψ₀ w)) :=
          (hΨ₀c w hwB).mono fun u hu => ⟨ball_subset_closedBall hu.1,
            hzb (ball_subset_ball hε'δ hu.2)⟩
        have h3 : Ψ₀ =ᶠ[𝓝[S] w] φ₀ := eventually_nhdsWithin_of_forall fun u hu => by
          rw [hΨ₀W u ⟨hu.1, hzb (ball_subset_ball hε'δ hu.2)⟩,
            hφeq u ⟨hu.1, ball_subset_ball hε'ε hu.2⟩]
        exact tendsto_nhds_unique h1 (h2.congr' h3)
      -- the reflected map agrees with `φ₀`
      set g : ℂ → ℂ := fun w => rf (φ₀ (rf w)) with hg
      have hga : AnalyticAt ℂ g z := by
        refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
        have hrf : ∀ᶠ w in 𝓝 z, rf w ∈ ball z r₁ := by
          have := continuousAt_rf hz0
          rw [ContinuousAt, rf_of_norm_one heq] at this
          exact this (ball_mem_nhds z hr₁)
        filter_upwards [hrf, (isOpen_ne (x := (0 : ℂ))).mem_nhds hz0] with w hw hw0
        exact differentiableAt_rf_comp hw0 (hr₁s _ hw).1.differentiableAt (hr₁s _ hw).2
      have hgφ : g =ᶠ[𝓝 z] φ₀ := by
        rcases hga.eventually_eq_or_eventually_ne hφa with h | h
        · exact h
        · exfalso
          have hin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), z * cis t ∈ ball z ε' :=
            ((tendsto_rot heq).mono_right nhdsWithin_le_nhds) (ball_mem_nhds z hε'0)
          obtain ⟨t, ht1, ht2⟩ := (((tendsto_rot heq).eventually h).and hin).exists
          apply ht1
          have hn := norm_mul_cis heq t
          have hwB : z * cis t ∈ B := ⟨mem_closedBall_zero_iff.2 hn.le,
            hzb (ball_subset_ball hε'δ ht2)⟩
          simp only [hg]
          rw [rf_of_norm_one hn, hcirc _ hn ht2, rf_of_norm_one (hΨ₀1 _ hwB hn)]
      have hΨφ : Ψ =ᶠ[𝓝 z] φ₀ := by
        filter_upwards [hgφ, ball_mem_nhds z hε'0] with w hw hwb
        rcases lt_trichotomy ‖w‖ 1 with h1 | h1 | h1
        · rw [hΨin w h1.le, hΨ₀W w ⟨mem_ball_zero_iff.2 h1, hzb (ball_subset_ball hε'δ hwb)⟩,
            hφeq w ⟨mem_ball_zero_iff.2 h1, ball_subset_ball hε'ε hwb⟩]
        · rw [hΨin w h1.le, hcirc w h1 hwb]
        · have hrw := rf_mem_ball heq hwb h1
          rw [hΨout w h1, ← hφeq (rf w) ⟨hrw.1, ball_subset_ball hε'ε hrw.2⟩]
          exact hw
      exact hφa.differentiableAt.congr_of_eventuallyEq hΨφ
    · have hrW := hWout z hz hgt
      have hz0 : z ≠ 0 := by rintro rfl; simp at hgt; linarith
      refine (differentiableAt_rf_comp hz0 (hTd.differentiableAt (hWo.mem_nhds hrW))
        (hT0 _ hrW)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
      exact hΨout w hw
  have hd : DifferentiableOn ℂ Ψ (V α β δ) := fun z hz => (hdiff z hz).differentiableWithinAt
  -- where the values lie
  have hval : ∀ z ∈ V α β δ, (‖z‖ < 1 → ‖Ψ z‖ < 1) ∧ (‖z‖ = 1 → ‖Ψ z‖ = 1) ∧
      (1 < ‖z‖ → 1 < ‖Ψ z‖) := by
    intro z hz
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hΨT ⟨mem_ball_zero_iff.2 h, hz⟩]; exact mem_ball_zero_iff.1 (hTD (hWin z hz h))
    · rw [hΨin z h.le]; exact hΨ₀1 z ⟨mem_closedBall_zero_iff.2 h.le, hVV hz⟩ h
    · have hrW := hWout z hz h
      rw [hΨout z h, norm_rf]
      exact one_lt_inv₀ (norm_pos_iff.2 (hT0 _ hrW)) |>.2 (mem_ball_zero_iff.1 (hTD hrW))
  -- injectivity
  refine ⟨Ψ, hd, ?_, hΨT, hval⟩
  intro z₁ hz₁ z₂ hz₂ heq
  have hv₁ := hval z₁ hz₁
  have hv₂ := hval z₂ hz₂
  rcases lt_trichotomy ‖z₁‖ 1 with a1 | a1 | a1 <;> rcases lt_trichotomy ‖z₂‖ 1 with a2 | a2 | a2
  · exact hTi (hWin z₁ hz₁ a1) (hWin z₂ hz₂ a2) (by
      rw [← hΨT ⟨mem_ball_zero_iff.2 a1, hz₁⟩, ← hΨT ⟨mem_ball_zero_iff.2 a2, hz₂⟩]; exact heq)
  · have := hv₁.1 a1; rw [heq, hv₂.2.1 a2] at this; exact absurd this (lt_irrefl _)
  · have := hv₁.1 a1; rw [heq] at this; linarith [hv₂.2.2 a2]
  · have := hv₂.1 a2; rw [← heq, hv₁.2.1 a1] at this; exact absurd this (lt_irrefl _)
  · -- two circle points: the open mapping theorem
    by_contra hne
    have hnc : ∀ z ∈ V α β δ, ‖z‖ = 1 → 𝓝 (Ψ z) ≤ map Ψ (𝓝 z) := by
      intro z hz hz1
      have ha : AnalyticAt ℂ Ψ z := Complex.analyticAt_iff_eventually_differentiableAt.2
        (eventually_of_mem ((isOpen_V α β δ).mem_nhds hz) hdiff)
      rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
      · exfalso
        -- two distinct inner points near `z` with the same value
        obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1
          (h.and ((isOpen_V α β δ).mem_nhds hz))
        set r' := min r 1 with hr'
        have hr'0 : 0 < r' := lt_min hr (by norm_num)
        have hp : ∀ s : ℝ, 0 < s → s < r' → ((1 - s : ℝ) : ℂ) * z ∈ ball z r ∧
            ‖((1 - s : ℝ) : ℂ) * z‖ < 1 := by
          intro s hs hsr
          have hs1 : s < 1 := hsr.trans_le (min_le_right _ _)
          have hn : ‖((1 - s : ℝ) : ℂ) * z‖ = 1 - s := by
            rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          refine ⟨?_, by rw [hn]; linarith⟩
          rw [mem_ball, dist_eq_norm]
          have : ((1 - s : ℝ) : ℂ) * z - z = -((s : ℂ) * z) := by push_cast; ring
          rw [this, norm_neg, norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hs]
          exact hsr.trans_le (min_le_left _ _)
        obtain ⟨h1, h1'⟩ := hp (r' / 3) (by positivity) (by linarith)
        obtain ⟨h2, h2'⟩ := hp (r' / 2) (by positivity) (by linarith)
        have hW1 := hWin _ (hrs _ h1).2 h1'
        have hW2 := hWin _ (hrs _ h2).2 h2'
        have he : T (((1 - r' / 3 : ℝ) : ℂ) * z) = T (((1 - r' / 2 : ℝ) : ℂ) * z) := by
          rw [← hΨT ⟨hW1.1, (hrs _ h1).2⟩, ← hΨT ⟨hW2.1, (hrs _ h2).2⟩, (hrs _ h1).1, (hrs _ h2).1]
        have := hTi hW1 hW2 he
        have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
        have := Complex.ofReal_injective (mul_right_cancel₀ hz0 this)
        linarith
      · exact h
    set ω := Ψ z₁ with hω
    have hω1 : ‖ω‖ = 1 := hv₁.2.1 a1
    set r := dist z₁ z₂ / 2 with hr
    have hr0 : 0 < r := half_pos (dist_pos.2 hne)
    have hm₁ : Ψ '' (ball z₁ r ∩ V α β δ) ∈ 𝓝 ω :=
      hnc z₁ hz₁ a1 (image_mem_map (inter_mem (ball_mem_nhds _ hr0) ((isOpen_V α β δ).mem_nhds hz₁)))
    have hm₂ : Ψ '' (ball z₂ r ∩ V α β δ) ∈ 𝓝 (Ψ z₂) :=
      hnc z₂ hz₂ a2 (image_mem_map (inter_mem (ball_mem_nhds _ hr0)
        ((isOpen_V α β δ).mem_nhds hz₂)))
    rw [← heq] at hm₂
    -- an inner value near `ω`
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (inter_mem hm₁ hm₂)
    set s := min (ρ / 2) (1 / 2) with hs
    have hs0 : 0 < s := lt_min (half_pos hρ) (by norm_num)
    have hu : ((1 - s : ℝ) : ℂ) * ω ∈ ball ω ρ := by
      rw [mem_ball, dist_eq_norm]
      have : ((1 - s : ℝ) : ℂ) * ω - ω = -((s : ℂ) * ω) := by push_cast; ring
      rw [this, norm_neg, norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]
      linarith [min_le_left (ρ / 2) (1 / 2)]
    have hun : ‖((1 - s : ℝ) : ℂ) * ω‖ < 1 := by
      rw [norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [min_le_right (ρ / 2) (1 / 2)])]
      linarith
    obtain ⟨⟨x₁, hx₁, hx₁e⟩, ⟨x₂, hx₂, hx₂e⟩⟩ := hρs hu
    have hin : ∀ x ∈ V α β δ, ‖Ψ x‖ < 1 → ‖x‖ < 1 := by
      intro x hx hlt
      rcases lt_trichotomy ‖x‖ 1 with h | h | h
      · exact h
      · rw [(hval x hx).2.1 h] at hlt; exact absurd hlt (lt_irrefl _)
      · linarith [(hval x hx).2.2 h]
    have h1 := hin x₁ hx₁.2 (by rw [hx₁e]; exact hun)
    have h2 := hin x₂ hx₂.2 (by rw [hx₂e]; exact hun)
    have hx : x₁ = x₂ := hTi (hWin x₁ hx₁.2 h1) (hWin x₂ hx₂.2 h2) (by
      rw [← hΨT ⟨mem_ball_zero_iff.2 h1, hx₁.2⟩, ← hΨT ⟨mem_ball_zero_iff.2 h2, hx₂.2⟩, hx₁e, hx₂e])
    have := dist_triangle_right z₁ z₂ x₁
    have hx₁' := mem_ball.1 hx₁.1
    have hx₂' := mem_ball.1 hx₂.1
    rw [← hx] at hx₂'
    have : dist z₁ z₂ = 2 * r := by rw [hr]; ring
    rw [dist_comm] at hx₁' hx₂'
    linarith
  · have := hv₁.2.1 a1; rw [heq] at this; linarith [hv₂.2.2 a2]
  · have := hv₂.1 a2; rw [← heq] at this; linarith [hv₁.2.2 a1]
  · have := hv₂.2.1 a2; rw [← heq] at this; linarith [hv₁.2.2 a1]
  · have hr1 := hWout z₁ hz₁ a1
    have hr2 := hWout z₂ hz₂ a2
    have h' : T (rf z₁) = T (rf z₂) := by
      have := heq; rw [hΨout z₁ a1, hΨout z₂ a2] at this
      have := congrArg rf this; rwa [rf_rf, rf_rf] at this
    have := congrArg rf (hTi hr1 hr2 h')
    rwa [rf_rf, rf_rf] at this

/-- **Univalence across a collar** (Schwarz reflection in the circle). -/
theorem collar : ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (V α β δ) ∧ InjOn Ψ (V α β δ) ∧
    EqOn Ψ T (D ∩ V α β δ) := by
  obtain ⟨Ψ, hd, hi, he, -⟩ := collar_with_norm hδ hTd hTD hTi hT0 hlim
  exact ⟨Ψ, hd, hi, he⟩

end Collar

/-! ### Koebe distortion: chords against derivatives -/

section Chord

open QuantumZipper.CA.Koebe

/-- The number of discs in the chain along an arc of length at most `2π`. -/
noncomputable def kN (δ : ℝ) : ℕ := ⌈4 * π / δ⌉₊

/-- The constant of `chord_comparable`. -/
noncomputable def Kc (δ : ℝ) : ℝ :=
  (8 * koebeGrowthConst) ^ kN δ * (2 * π + 1 / (koebeCovConst * δ))

theorem Kc_pos {δ : ℝ} (hδ : 0 < δ) : 0 < Kc δ := by
  have := koebeGrowthConst_pos
  have := koebeCovConst_pos
  unfold Kc; positivity

/-- **Chords against derivatives** along an arc with a univalent collar. -/
theorem chord_comparable {f : ℂ → ℂ} {U : Set ℂ} (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {α β δ : ℝ} (hδ : 0 < δ) (hU : ∀ θ ∈ Icc α β, ball (cis θ) δ ⊆ U) (hab : α ≤ β)
    (h2π : β - α ≤ 2 * π) (hsep : δ ≤ ‖cis β - cis α‖) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc α β) :
    ‖f (cis β) - f (cis α)‖ ≤ Kc δ * ‖deriv f (cis θ₀)‖ ∧
      ‖deriv f (cis θ₀)‖ ≤ Kc δ * ‖f (cis β) - f (cis α)‖ := by
  have hg := koebeGrowthConst_pos
  have hc := koebeCovConst_pos
  set k := kN δ with hkdef
  have hk : β - α ≤ k * (δ / 2) := by
    have h1 : 4 * π / δ ≤ k := Nat.le_ceil _
    have h2 : 2 * π = 4 * π / δ * (δ / 2) := by field_simp; ring
    calc β - α ≤ 2 * π := h2π
      _ = 4 * π / δ * (δ / 2) := h2
      _ ≤ k * (δ / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hP : 0 ≤ (8 * koebeGrowthConst) ^ k := by positivity
  set d := ‖deriv f (cis θ₀)‖ with hd0
  set ch := ‖f (cis β) - f (cis α)‖ with hch
  have hα : α ∈ Icc α β := ⟨le_rfl, hab⟩
  have hβ : β ∈ Icc α β := ⟨hab, le_rfl⟩
  constructor
  · have h := chord_le hd hinj hδ hU k hab hθ₀ hk
    have hd' : 0 ≤ d := norm_nonneg _
    calc ch ≤ (8 * koebeGrowthConst) ^ k * d * (β - α) := h
      _ ≤ (8 * koebeGrowthConst) ^ k * d * (2 * π) :=
          mul_le_mul_of_nonneg_left h2π (mul_nonneg hP hd')
      _ ≤ (8 * koebeGrowthConst) ^ k * (2 * π + 1 / (koebeCovConst * δ)) * d := by
          have : 0 ≤ 1 / (koebeCovConst * δ) := by positivity
          nlinarith [mul_nonneg hP hd', mul_nonneg (mul_nonneg hP hd') this]
      _ = Kc δ * d := by rw [Kc, ← hkdef]
  · have h1 := le_dist_image hd hinj hδ (hU α hα) (hU β hβ (mem_ball_self hδ))
      (by rw [dist_eq_norm]; exact hsep)
    have h2 := deriv_arc hd hinj hδ hU k hα hθ₀ (by
      rw [abs_of_nonneg (by linarith [hθ₀.1])]; linarith [hθ₀.2])
    have hcδ : 0 < koebeCovConst * δ := mul_pos hc hδ
    have h3 : ‖deriv f (cis α)‖ ≤ 1 / (koebeCovConst * δ) * ch := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcδ]; linarith
    calc d ≤ (8 * koebeGrowthConst) ^ k * ‖deriv f (cis α)‖ := h2
      _ ≤ (8 * koebeGrowthConst) ^ k * (1 / (koebeCovConst * δ) * ch) :=
          mul_le_mul_of_nonneg_left h3 hP
      _ ≤ Kc δ * ch := by
          rw [Kc, ← hkdef]
          have : 0 ≤ ch := norm_nonneg _
          have : 0 ≤ 2 * π := by positivity
          nlinarith [mul_nonneg hP this, mul_nonneg (mul_nonneg hP this) (norm_nonneg (f (cis β) - f (cis α)))]

end Chord

/-! ### Derivatives at a circle point -/

theorem deriv_eq_of_eqOn {ζ : ℂ} (hζn : ‖ζ‖ = 1) {δ : ℝ} (hδ : 0 < δ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f ζ) (hg : AnalyticAt ℂ g ζ) (h : EqOn f g (D ∩ ball ζ δ)) :
    deriv f ζ = deriv g ζ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζn
  have hpath : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝[<] 1) (𝓝[≠] ζ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝 1) (𝓝 ((1 : ℝ) * ζ)) :=
        ((Complex.continuous_ofReal.tendsto 1).mul_const ζ)
      rw [Complex.ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro h
      have h' : ((r : ℂ) - 1) * ζ = 0 := by rw [sub_mul, one_mul]; exact sub_eq_zero.2 h
      rcases mul_eq_zero.1 h' with h'' | h''
      · have : (r : ℂ) = ((1 : ℝ) : ℂ) := by rw [Complex.ofReal_one]; exact sub_eq_zero.1 h''
        exact (ne_of_lt (mem_Iio.1 hr)) (Complex.ofReal_injective this)
      · exact hζ0 h''
  have hin : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * ζ ∈ D ∩ ball ζ δ := by
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - δ) < 1 by
      rcases le_total 0 (1 - δ) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; norm_num)] with r hr
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr.1
    have hrδ : 1 - δ < r := (le_max_right _ _).trans_lt hr.1
    have hnorm : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    refine ⟨mem_ball_zero_iff.2 (by rw [hnorm]; exact hr.2), ?_⟩
    rw [mem_ball, dist_eq_norm]
    have : (r : ℂ) * ζ - ζ = -(((1 - r : ℝ) : ℂ) * ζ) := by push_cast; ring
    rw [this, norm_neg, norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [hr.2])]
    linarith
  have heq : f =ᶠ[𝓝 ζ] g := by
    rcases hf.eventually_eq_or_eventually_ne hg with h' | h'
    · exact h'
    · exfalso
      obtain ⟨r, hr1, hr2⟩ := ((hpath.eventually h').and hin).exists
      exact hr1 (h hr2)
  exact heq.deriv_eq

theorem ball_subset_V_add {α β r r' : ℝ} {z : ℂ} (hz : z ∈ V α β r) :
    ball z r' ⊆ V α β (r + r') := by
  obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.1 hz
  refine fun w hw => mem_iUnion₂.2 ⟨θ, hθ, ?_⟩
  rw [mem_ball] at *
  linarith [dist_triangle w z (cis θ)]

/-! ### The collar for the chart transition of a ray -/

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple) (hA : e.path ∈ properCurves) {G : SphereMap}
  (hG : Extended G disc e.path.traceᶜ)
include hg ht hs hA hG

/-- **Univalence of the chart transition across a collar**, given clearance of the whole trace
and of the centre of the chart. -/
theorem collar_ray (v : ℝ) {α β δ : ℝ} (hδ : 0 < δ)
    (hclr : ∀ z ∈ D ∩ V α β (3 * δ),
      e.inv v (pt z) ∈ e.path.traceᶜ ∧ e.inv v (pt z) ≠ G (pt 0)) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (V α β δ) ∧ InjOn Ψ (V α β δ) ∧
      EqOn Ψ (localCoord (InverseOn G disc ∘ e.inv v)) (D ∩ V α β δ) := by
  classical
  set ψ := localCoord (InverseOn G disc ∘ e.inv v) with hψdef
  set W := D ∩ V α β (3 * δ) with hW
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_V _ _ _)
  have hne : ∀ z ∈ W, e.inv v (pt z) ≠ pole := fun z hz h =>
    (hclr z hz).1 (h ▸ N74_1Access.pole_mem_trace hA)
  have hψU : ∀ z ∈ W, ψ z ∈ D ∧ G (pt (ψ z)) = e.inv v (pt z) := fun z hz => by
    have hzt := (hclr z hz).1
    set w := value (e.inv v (pt z))
    have hw : e.inv v (pt z) = pt w := (pt_value (hne z hz)).symm
    rw [hw] at hzt
    obtain ⟨q, hq, hqi, hGq⟩ := chi_spec hG hzt
    have hl : ψ z = q := by
      show value (InverseOn G disc (e.inv v (pt z))) = q
      rw [hw, hqi]; rfl
    rw [hl, hw]; exact ⟨hq, hGq⟩
  have hext_v := (N74_1Scale.inv_spec hg v).1.1
  have hhd := chart_differentiableOn hA hG
  have hhi := chart_injOn hA hG
  have hψW : ∀ z ∈ W, ψ z ∈ D ∧ localCoord G (ψ z) = localCoord (e.inv v) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hψU z hz
    refine ⟨h1, ?_⟩
    show value (G (pt (ψ z))) = value (e.inv v (pt z))
    rw [h2]
  have hψd : DifferentiableOn ℂ ψ W := by
    intro z hz
    obtain ⟨hzW, hhz⟩ := hψW z hz
    have hk : DifferentiableAt ℂ (localCoord (e.inv v)) z :=
      hext_v.1.2.2.2.2 z (mem_disc hz.1) (hne z hz)
    have hinv := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hhd hhi hzW
    rw [hhz] at hinv
    have heq : (Function.invFunOn (localCoord G) D ∘ localCoord (e.inv v)) =ᶠ[𝓝 z] ψ := by
      filter_upwards [hWo.mem_nhds hz] with z' hz'
      obtain ⟨hW', hh'⟩ := hψW z' hz'
      show Function.invFunOn (localCoord G) D (localCoord (e.inv v) z') = ψ z'
      rw [← hh']; exact hhi.leftInvOn_invFunOn hW'
    exact ((hinv.comp z hk.hasDerivAt).differentiableAt.congr_of_eventuallyEq
      heq.symm).differentiableWithinAt
  have hsub : D ∩ V α β (2 * δ) ⊆ W := inter_subset_inter_right _ (V_mono (by linarith))
  refine collar hδ (hψd.mono hsub) (fun z hz => (hψU z (hsub hz)).1) ?_ ?_ ?_
  · intro z hz z' hz' h
    have h1 := (hψU z (hsub hz)).2
    have h2 := (hψU z' (hsub hz')).2
    rw [h] at h1
    exact OnePoint.coe_injective ((bij hg ht hs v).injOn (mem_disc hz.1) (mem_disc hz'.1)
      (h1.symm.trans h2))
  · intro z hz h0
    apply (hclr z (hsub hz)).2
    rw [← (hψU z (hsub hz)).2, h0]
  · intro z₀ hz₀1 hz₀
    have hball : ball z₀ δ ⊆ V α β (3 * δ) := by
      have := ball_subset_V_add (r' := δ) hz₀
      rwa [show 2 * δ + δ = 3 * δ by ring] at this
    set U := D ∩ ball z₀ δ with hU
    have hUW : U ⊆ W := fun z hz => ⟨hz.1, hball hz.2⟩
    have hcl : z₀ ∈ closure U := by
      have := (isOpen_ball (x := z₀) (ε := δ)).inter_closure (t := D)
        ⟨mem_ball_self hδ, by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz₀1.le⟩
      rwa [inter_comm] at this
    obtain ⟨c, hc, hcz⟩ := circle_mem hg ht hs v hz₀1
    have hb : ∀ q ∈ D, G (pt q) ≠ e.inv v (pt z₀) := by
      intro q hq hqb
      apply hG.1.2.2.1.mapsTo (mem_disc hq)
      rw [hqb]
      exact pt_trace_subset hg ht v (circle_mem hg ht hs v hz₀1)
    have hUB : U ⊆ closedBall 0 1 := fun z hz => ball_subset_closedBall hz.1
    obtain ⟨L, hL1, -, hL⟩ := tendsto_of_fiber (chart_contOn hG)
      (fun a a' h => by
        show ∃ β ∈ Ioo a a', G (pt (cis β)) ≠ e.inv v (pt z₀)
        rw [← hcz]; exact not_const_chart hA hG c h)
      ((convex_ball _ _).inter (convex_ball _ _)) hcl (hψd.continuousOn.mono hUW)
      (fun z hz => (hψU z (hUW hz)).1) (G := fun z => e.inv v (pt z))
      ((contOn hg v z₀ (mem_closedBall_zero_iff.2 hz₀1.le)).mono_left (nhdsWithin_mono _ hUB))
      (fun z hz => (hψU z (hUW hz)).2) hb
    refine ⟨L, hL1, ?_⟩
    rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hδ))] at hL

end Ray

/-! ### (D3) from arcs with clearance -/

/-- An arc `cis '' [α, β]` through the seed access `cis θ` of the cut `v`, with ends at least `δ`
apart, whose collar of width `3δ` the transition at `v` carries off the whole trace and off the
centre of the chart `G`. -/
def ArcAt (e : PlaneRay) (G : SphereMap) (v δ α β θ : ℝ) : Prop :=
  α ≤ θ ∧ θ ≤ β ∧ β - α ≤ 2 * π ∧ cis θ = N74_1Ray.seed e v ∧ δ ≤ ‖cis β - cis α‖ ∧
    ∀ z ∈ D ∩ V α β (3 * δ), e.inv v (pt z) ∈ e.path.traceᶜ ∧ e.inv v (pt z) ≠ G (pt 0)

/-- **(D3) in arc form.** Uniformly, for some chart and its four accesses: arcs about both seeds
with uniform clearance; at the inner cut the transition carries the ends of the arc to the two
accesses of `p` (in either order); at the outer cut it carries them to points a uniform distance apart; and the
accesses of `b` are a uniform distance from each other and from those of `p`. -/
def ArcData (B : Set Curve) : Prop :=
  ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
    e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
    e.path.map (dilation (Real.exp n)) ∈ B →
    e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
    ∃ (G : SphereMap) (p₁ p₂ b₁ b₂ : ℂ), ChartData e n G p₁ p₂ b₁ b₂ ∧
      c ≤ ‖b₁ - b₂‖ ∧ c ≤ ‖p₁ - b₁‖ ∧ c ≤ ‖p₂ - b₂‖ ∧
      (∃ α β θ : ℝ, ArcAt e G (-(n : ℝ)) δ α β θ ∧
        ((Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis α)) (𝓝 p₁) ∧
          Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis β)) (𝓝 p₂)) ∨
         (Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis α)) (𝓝 p₂) ∧
          Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis β)) (𝓝 p₁)))) ∧
      (∃ α β θ : ℝ, ArcAt e G n δ α β θ ∧ ∃ q₁ q₂ : ℂ,
        Tendsto (localCoord (InverseOn G disc ∘ e.inv n)) (𝓝[D] (cis α)) (𝓝 q₁) ∧
        Tendsto (localCoord (InverseOn G disc ∘ e.inv n)) (𝓝[D] (cis β)) (𝓝 q₂) ∧
        c ≤ ‖q₁ - q₂‖)

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple) (hA : e.path ∈ properCurves) {G : SphereMap}
  (hG : Extended G disc e.path.traceᶜ)
include hg ht hs hA hG

/-- **The derivative at the seed against the chord of the arc.** -/
theorem arc_deriv (v : ℝ) {δ α β θ : ℝ} (hδ : 0 < δ) (harc : ArcAt e G v δ α β θ) {q₁ q₂ : ℂ}
    (hq₁ : Tendsto (localCoord (InverseOn G disc ∘ e.inv v)) (𝓝[D] (cis α)) (𝓝 q₁))
    (hq₂ : Tendsto (localCoord (InverseOn G disc ∘ e.inv v)) (𝓝[D] (cis β)) (𝓝 q₂))
    {ψ : ℂ → ℂ} (hψ : EqOn ψ (localCoord (InverseOn G disc ∘ e.inv v))
      (pt ⁻¹' (e.inv v ⁻¹' e.path.traceᶜ) ∩ IGBlueprint.D))
    (hψa : AnalyticAt ℂ ψ (N74_1Ray.seed e v)) :
    ‖q₂ - q₁‖ ≤ Kc δ * ‖deriv ψ (N74_1Ray.seed e v)‖ ∧
      ‖deriv ψ (N74_1Ray.seed e v)‖ ≤ Kc δ * ‖q₂ - q₁‖ ∧ ‖q₁‖ ≤ 1 ∧ ‖q₂‖ ≤ 1 := by
  obtain ⟨hαθ, hθβ, h2π, hseed, hsep, hclr⟩ := harc
  set T := localCoord (InverseOn G disc ∘ e.inv v) with hT
  obtain ⟨Ψ, hΨd, hΨi, hΨeq⟩ := collar_ray hg ht hs hA hG v hδ hclr
  have hVo := isOpen_V α β δ
  have hab : α ≤ β := hαθ.trans hθβ
  have hmem : ∀ φ ∈ Icc α β, cis φ ∈ V α β δ := fun φ hφ => ball_subset_V hφ (mem_ball_self hδ)
  have hcl : ∀ φ : ℝ, (𝓝[D] (cis φ)).NeBot := fun φ => mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 (norm_cis' φ).le)
  have hlim : ∀ φ ∈ Icc α β, ∀ q, Tendsto T (𝓝[D] (cis φ)) (𝓝 q) → Ψ (cis φ) = q := by
    intro φ hφ q hq
    haveI := hcl φ
    have h1 : Tendsto Ψ (𝓝[D] (cis φ)) (𝓝 (Ψ (cis φ))) :=
      (hΨd.differentiableAt (hVo.mem_nhds (hmem φ hφ))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Ψ =ᶠ[𝓝[D] (cis φ)] T :=
      Filter.mem_of_superset (inter_mem_nhdsWithin D (hVo.mem_nhds (hmem φ hφ)))
        fun z hz => hΨeq hz
    exact tendsto_nhds_unique (h1.congr' h2) hq
  -- the values of the transition lie in the disc
  have hTD : ∀ z ∈ D ∩ V α β (3 * δ), ‖T z‖ ≤ 1 := by
    intro z hz
    have hzt := (hclr z hz).1
    have hne : e.inv v (pt z) ≠ pole := fun h => hzt (h ▸ N74_1Access.pole_mem_trace hA)
    have hw : e.inv v (pt z) = pt (value (e.inv v (pt z))) := (pt_value hne).symm
    rw [hw] at hzt
    obtain ⟨q, hq, hqi, -⟩ := chi_spec hG hzt
    have : T z = q := by
      show value (InverseOn G disc (e.inv v (pt z))) = q
      rw [hw, hqi]; rfl
    rw [this]; exact (mem_ball_zero_iff.1 hq).le
  have hqn : ∀ φ ∈ Icc α β, ∀ q, Tendsto T (𝓝[D] (cis φ)) (𝓝 q) → ‖q‖ ≤ 1 := by
    intro φ hφ q hq
    haveI := hcl φ
    refine le_of_tendsto hq.norm (Filter.mem_of_superset (inter_mem_nhdsWithin D
      ((isOpen_V α β (3 * δ)).mem_nhds (V_mono (by linarith) (hmem φ hφ)))) fun z hz => hTD z hz)
  have hα : α ∈ Icc α β := ⟨le_rfl, hab⟩
  have hβ : β ∈ Icc α β := ⟨hab, le_rfl⟩
  have h1 := hlim α hα q₁ hq₁
  have h2 := hlim β hβ q₂ hq₂
  obtain ⟨c1, c2⟩ := chord_comparable hΨd hΨi hδ (fun φ hφ => ball_subset_V hφ) hab h2π hsep
    ⟨hαθ, hθβ⟩
  rw [h1, h2] at c1 c2
  have hθn : ‖cis θ‖ = 1 := norm_cis' θ
  have hΨa : AnalyticAt ℂ Ψ (cis θ) := Complex.analyticAt_iff_eventually_differentiableAt.2
    (eventually_of_mem (hVo.mem_nhds (hmem θ ⟨hαθ, hθβ⟩)) fun z hz =>
      hΨd.differentiableAt (hVo.mem_nhds hz))
  have hder : deriv ψ (N74_1Ray.seed e v) = deriv Ψ (cis θ) := by
    rw [← hseed]
    refine deriv_eq_of_eqOn hθn hδ (by rw [hseed]; exact hψa) hΨa fun z hz => ?_
    have hzV : z ∈ V α β δ := ball_subset_V ⟨hαθ, hθβ⟩ hz.2
    have hzt := (hclr z ⟨hz.1, V_mono (by linarith) hzV⟩).1
    rw [hψ ⟨hzt, hz.1⟩, hΨeq ⟨hz.1, hzV⟩]
  rw [hder]
  exact ⟨c1, c2, hqn α hα q₁ hq₁, hqn β hβ q₂ hq₂⟩

end Ray

theorem norm_sub_le_two {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 2 := by
  linarith [norm_sub_le x y]

/-- **`UnifComparison` from arcs with clearance.** -/
theorem unif_of_arcData (B : Set Curve) (hs : B ⊆ properCurves ∩ {c | c.Simple})
    (h : ArcData B) : UnifComparison B := by
  obtain ⟨δ, hδ, c, hc, N, hD⟩ := h
  set K := Kc δ with hKdef
  have hK : 0 < K := Kc_pos hδ
  set C := 1 + 2 * K + K / c + 4 * K / c + 2 * K / c ^ 2 with hCdef
  have hKc : 0 < K / c := div_pos hK hc
  have h4Kc : 0 < 4 * K / c := by positivity
  have h2Kc : 0 < 2 * K / c ^ 2 := by positivity
  have hC1 : 1 < C := by linarith
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC1, N, fun n hn e hg ht hsimp h1 h2 => ?_⟩
  obtain ⟨G, p₁, p₂, b₁, b₂, hdat, hb12, hpb1, hpb2, ⟨αs, βs, θs, harcs, hp⟩,
    ⟨αt, βt, θt, harct, q₁, q₂, hq1, hq2, hq12⟩⟩ := hD n hn e hg ht hsimp h1 h2
  have hA : e.path ∈ properCurves :=
    N74_1Prop.mem_properCurves_of_map hsimp (Real.exp_pos _).ne' (hs h1).1
  refine ⟨G, p₁, p₂, b₁, b₂, hdat, fun ψs ψt hψs hψsa hψt hψta => ?_⟩
  have hss : ‖p₂ - p₁‖ ≤ Kc δ * ‖deriv ψs (N74_1Ray.seed e (-(n : ℝ)))‖ ∧
      ‖deriv ψs (N74_1Ray.seed e (-(n : ℝ)))‖ ≤ Kc δ * ‖p₂ - p₁‖ := by
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · obtain ⟨s1, s2, -, -⟩ := arc_deriv hg ht hsimp hA hdat.1 _ hδ harcs hp1 hp2 hψs hψsa
      exact ⟨s1, s2⟩
    · obtain ⟨s1, s2, -, -⟩ := arc_deriv hg ht hsimp hA hdat.1 _ hδ harcs hp1 hp2 hψs hψsa
      rw [norm_sub_rev] at s1 s2
      exact ⟨s1, s2⟩
  obtain ⟨s1, s2⟩ := hss
  obtain ⟨t1, t2, hq1n, hq2n⟩ := arc_deriv hg ht hsimp hA hdat.1 _ hδ harct hq1 hq2 hψt hψta
  have hn : ∀ z ∈ ({p₁, p₂, b₁, b₂} : Set ℂ), ‖z‖ ≤ 1 := fun z hz => by
    have := hdat.2.1 z hz
    change z ∈ frontier (ball (0 : ℂ) 1) at this
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at this
    exact this.le
  have np1 := hn p₁ (by simp)
  have np2 := hn p₂ (by simp)
  have nb1 := hn b₁ (by simp)
  have nb2 := hn b₂ (by simp)
  set ds := ‖deriv ψs (N74_1Ray.seed e (-(n : ℝ)))‖ with hds
  set dt := ‖deriv ψt (N74_1Ray.seed e n)‖ with hdt
  set P := ‖p₁ - p₂‖ with hP
  have hP' : ‖p₂ - p₁‖ = P := norm_sub_rev _ _
  rw [hP'] at s1 s2
  have hq' : ‖q₂ - q₁‖ = ‖q₁ - q₂‖ := norm_sub_rev _ _
  rw [hq'] at t1 t2
  have hP0 : 0 ≤ P := norm_nonneg _
  have hds0 : 0 ≤ ds := norm_nonneg _
  have hdt0 : 0 ≤ dt := norm_nonneg _
  set X := ‖p₁ - b₁‖ with hX
  set Y := ‖p₂ - b₂‖ with hY
  set Bb := ‖b₁ - b₂‖ with hBb
  have hX2 : X ≤ 2 := norm_sub_le_two np1 nb1
  have hY2 : Y ≤ 2 := norm_sub_le_two np2 nb2
  have hB2 : Bb ≤ 2 := norm_sub_le_two nb1 nb2
  have hXY : 0 < X * Y := mul_pos (hc.trans_le hpb1) (hc.trans_le hpb2)
  have hXY4 : X * Y ≤ 4 := by nlinarith [hc.trans_le hpb1, hc.trans_le hpb2]
  have hXYc : c ^ 2 ≤ X * Y := by nlinarith [hc.trans_le hpb1, hc.trans_le hpb2]
  have hcr : crossR p₁ p₂ b₁ b₂ = P * Bb / (X * Y) := rfl
  -- the cross ratio against the chord of the `p`-accesses
  have hlow : P * c / 4 ≤ crossR p₁ p₂ b₁ b₂ := by
    rw [hcr, le_div_iff₀ hXY]
    have : P * c * (X * Y) ≤ P * c * 4 := mul_le_mul_of_nonneg_left hXY4 (by positivity)
    have : P * c ≤ P * Bb := mul_le_mul_of_nonneg_left hb12 hP0
    linarith
  have hup : crossR p₁ p₂ b₁ b₂ ≤ 2 * P / c ^ 2 := by
    rw [hcr, div_le_iff₀ hXY]
    have hc2 : 0 < c ^ 2 := by positivity
    have e1 : 2 * P / c ^ 2 * c ^ 2 = 2 * P := by field_simp
    have : 2 * P / c ^ 2 * c ^ 2 ≤ 2 * P / c ^ 2 * (X * Y) :=
      mul_le_mul_of_nonneg_left hXYc (by positivity)
    have : P * Bb ≤ P * 2 := mul_le_mul_of_nonneg_left hB2 hP0
    linarith
  have hq2' : ‖q₁ - q₂‖ ≤ 2 := norm_sub_le_two hq1n hq2n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `C⁻¹ ≤ dt`
    have hle : K / c ≤ C := by linarith
    have : C⁻¹ ≤ (K / c)⁻¹ := inv_anti₀ hKc hle
    rw [inv_div] at this
    refine this.trans ?_
    rw [div_le_iff₀ hK]
    linarith [hq12.trans t1]
  · have := mul_le_mul_of_nonneg_left hq2' hK.le
    linarith
  · have hle : 4 * K / c ≤ C := by linarith
    have hCi : C⁻¹ ≤ c / (4 * K) := by
      have := inv_anti₀ h4Kc hle; rwa [inv_div] at this
    calc C⁻¹ * ds ≤ c / (4 * K) * (K * P) :=
          mul_le_mul hCi s2 hds0 (by positivity)
      _ = P * c / 4 := by field_simp
      _ ≤ _ := hlow
  · have hle : 2 * K / c ^ 2 ≤ C := by linarith
    calc crossR p₁ p₂ b₁ b₂ ≤ 2 * P / c ^ 2 := hup
      _ ≤ 2 * (K * ds) / c ^ 2 := by gcongr
      _ = 2 * K / c ^ 2 * ds := by ring
      _ ≤ C * ds := mul_le_mul_of_nonneg_right hle hds0

end IGBlueprint.Lib.N74_1Collar
