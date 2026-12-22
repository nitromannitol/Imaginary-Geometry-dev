import IGBlueprint.Lib.N13_4FinCol
import IGBlueprint.Lib.N13_1Fin

/-!
# Node 13.4: the two charts of a pair of small end segments

`two_near`: a pair of end segments below the level `-n` and above the level `n` has charts close to the identity.
`two_seq`: along `n → ∞` the first chart converges to the identity and the second one to the exchange, whatever the
end segments are.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N17_2Chart (mem_half pt_value pole_mem pt_zero_mem aff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The map moves the points of the closed half-plane by at most `η`. -/
def Nr (g : SphereMap) (η : ℝ) : Prop := ∀ z ∈ Hbar, ∃ w, g (pt z) = pt w ∧ ‖w - z‖ ≤ η

theorem low_norm {n : ℝ} {p : Sph} (h : low (-n) p) : ‖value p‖ ≤ Real.exp (-n) := by
  rcases h with rfl | ⟨h1, h2⟩
  · show ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]; positivity
  · by_cases h0 : ‖value p‖ = 0
    · rw [h0]; positivity
    · exact ((Real.log_lt_iff_lt_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).1 h2).le

theorem high_norm {n : ℝ} {p : Sph} (h : high n p) (hp : p ≠ pole) : Real.exp n ≤ ‖value p‖ := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact absurd rfl hp
  · have h0 : ‖value p‖ ≠ 0 := by
      intro h3
      refine h1 ?_
      rw [norm_eq_zero] at h3
      rw [← pt_value hp, h3]
    exact ((Real.lt_log_iff_exp_lt (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).1 h2).le

theorem level_low {n : ℝ} {p : Sph} (h : p ∈ atLevel (-n)) : ‖value p‖ ≤ Real.exp (-n) := by
  obtain ⟨h0, h1⟩ := level_ne h
  have h2 : level p ≤ -n := not_lt.1 fun h' => h.1 (.inr ⟨h0, h'⟩)
  by_cases h3 : ‖value p‖ = 0
  · rw [h3]; positivity
  · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h3))).1 h2

theorem level_high {n : ℝ} {p : Sph} (h : p ∈ atLevel n) : Real.exp n ≤ ‖value p‖ := by
  obtain ⟨h0, h1⟩ := level_ne h
  have h2 : n ≤ level p := not_lt.1 fun h' => h.2 (.inr ⟨h1, h'⟩)
  have h3 : ‖value p‖ ≠ 0 := by
    intro h3
    rw [norm_eq_zero] at h3
    exact h0 (by rw [← pt_value h1, h3])
  exact (Real.le_log_iff_exp_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h3))).1 h2

theorem mem_hbar {z : ℂ} (h : pt z ∈ closure half) : z ∈ Hbar := by
  have := N9_4Fin.mem_shut.1 h
  exact this

/-- **The charts of a pair of small end segments.** -/
theorem two_near {n : ℝ} (hn : 352 ≤ Real.exp n) {e : StubPair} (he : e.inside half n) :
    ∃ a b h₁ h₂ r₁ r₂, Two id e h₁ (h₁ ∘ exchange ∘ h₂) a b h₁ h₂ r₁ r₂ ∧ a = e.1 ∧
      Nr h₁ (176 * Real.exp (-n)) ∧ Nr h₂ (352 * Real.exp (-n)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ‖value (b.run u)‖ ≤ 2 * Real.exp (-n) := by
  have hE : Emb id := Emb.id
  have hF : Fine id := Fine.of_emb hE rfl
  have hI : Ins id e := ins_of (image_id _) he
  obtain ⟨-, i1, i2, i3, i4, i5, i6, i7, i8, -, -⟩ := he
  obtain ⟨a, sa, ea⟩ := hI.first hE rfl
  have ea' : a = e.1 := by rw [← ea, N61_1.map_id_curve]
  have hpos : 0 < Real.exp (-n) := Real.exp_pos _
  have hmul : Real.exp n * Real.exp (-n) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ha : ∀ u ∈ Icc (0 : ℝ) 1, ‖value (a.run u)‖ ≤ Real.exp (-n) := fun u hu => by
    rw [ea']
    rcases hu.2.eq_or_lt with h | h
    · rw [h]; exact level_low i6
    · exact low_norm (i8 u ⟨hu.1, h⟩).1
  obtain ⟨h₁, r₁, s₁, n₁⟩ := collapse sa hpos ha
  obtain ⟨b, sb, eb⟩ := hI.second hE rfl sa ea s₁
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖value (b.run u)‖ ≤ 2 * Real.exp (-n) := fun u hu => by
    set z := value (b.run u) with hz
    by_cases h0 : z = 0
    · rw [h0, norm_zero]; positivity
    have hbz : b.run u = pt z := (sb.pt_val hu).symm
    have hbm : b.run u ∈ closure half := sb.trace_shut ⟨u, hu, rfl⟩
    have hxm : pt (-z⁻¹) ∈ closure half := by
      have := Fine.exch.maps hbm
      rwa [hbz, N6_3.exchange_pt h0] at this
    obtain ⟨w, e1, e2⟩ := n₁ _ (mem_hbar hxm)
    obtain ⟨v, hv, e3⟩ : ∃ v ∈ Icc (0 : ℝ) 1, e.2.run v = pt w := by
      have h2 := (map_facts sb.trace_shut (hF.comp ((s₁.fine sa).comp Fine.exch)).cont).2.2
      have h3 : pt w ∈ e.2.trace := by
        rw [← eb, h2]
        refine ⟨b.run u, ⟨u, hu, rfl⟩, ?_⟩
        show h₁ (exchange (b.run u)) = _
        rw [hbz, N6_3.exchange_pt h0, e1]
      exact h3
    have h4 : Real.exp n ≤ ‖w‖ := by
      have h5 : ‖value (e.2.run v)‖ = ‖w‖ := by rw [e3]; rfl
      rw [← h5]
      rcases hv.2.eq_or_lt with h | h
      · rw [h]; exact level_high i7
      · exact high_norm (i8 v ⟨hv.1, h⟩).2 (by rw [e3]; exact OnePoint.coe_ne_infty _)
    have h6 : ‖w‖ ≤ 176 * Real.exp (-n) + ‖z‖⁻¹ := by
      have := norm_le_norm_add_norm_sub (-z⁻¹) w
      rw [norm_neg, norm_inv] at this
      rw [norm_sub_rev] at e2
      linarith [norm_sub_rev w (-z⁻¹)]
    have h7 : 176 * Real.exp (-n) ≤ Real.exp n / 2 := by nlinarith
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
    have h8 : Real.exp n / 2 ≤ ‖z‖⁻¹ := by linarith
    have h9 : Real.exp n / 2 * ‖z‖ ≤ 1 := by
      calc _ ≤ ‖z‖⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_right h8 hz0.le
        _ = 1 := inv_mul_cancel₀ hz0.ne'
    nlinarith
  obtain ⟨h₂, r₂, s₂, n₂⟩ := collapse sb (by positivity : 0 < 2 * Real.exp (-n)) hb
  refine ⟨a, b, h₁, h₂, r₁, r₂, ⟨hE, rfl, sa, sb, ea, eb, s₁, s₂, fun _ _ => rfl, fun _ _ => rfl⟩, ea', n₁, ?_, hb⟩
  intro z hz
  obtain ⟨w, e1, e2⟩ := n₂ z hz
  exact ⟨w, e1, by linarith⟩

theorem nr_cc {g : ℕ → SphereMap} {η : ℕ → ℝ} (h : ∀ j, Nr (g j) (η j)) (hp : ∀ j, g j pole = pole)
    (hη : Tendsto η atTop (𝓝 0)) : N8_1Fin.CC g id := by
  intro q hq
  have h0 : ∀ j, 0 ≤ η j := fun j => by
    obtain ⟨w, -, hw⟩ := h j 0 (by simp [Hbar])
    exact (norm_nonneg _).trans hw
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun y : ℕ × Sph => Real.pi * η y.1 + dist y.2 q) (atTop ×ˢ 𝓝[closure half] q) (𝓝 0) := by
    have h2 := ((hη.const_mul Real.pi).comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := 𝓝[closure half] q)))
    have h3 : Tendsto (fun y : ℕ × Sph => dist y.2 q) (atTop ×ˢ 𝓝[closure half] q) (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.1 (tendsto_id.mono_left nhdsWithin_le_nhds)).comp tendsto_snd
    simpa using h2.add h3
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h1
  have h4 : ∀ᶠ y : ℕ × Sph in atTop ×ˢ 𝓝[closure half] q, y.2 ∈ closure half :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [h4] with y hy
  exact (dist_triangle _ y.2 _).trans (add_le_add (near_dist (h0 _) (hp _) (h y.1) hy) le_rfl)

end IGBlueprint.Lib.N13_4Fin
