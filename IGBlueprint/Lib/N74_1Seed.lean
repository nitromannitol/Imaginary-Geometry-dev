import IGBlueprint.Lib.N74_1Access
import IGBlueprint.Lib.N74_1Bdry
import IGBlueprint.Lib.N74_1Prop

/-!
# Node 74.1: the seed has a single access

(IG.tex 32453: "the arc ends have single accesses".) For a generated transient ray with simple
path, the map `e.inv u` sends exactly one point of the circle to `0` (`seed_unique`).

Two such points `cis α₁ ≠ cis α₂` split the circle into two open arcs.
* If an arc meets the trace only in its two ends `0` and `η u`, the boundary values are constant
  on it (intermediate values of the modulus), which `N74_1Bdry.not_const_on_arc` excludes.
* Otherwise both arcs reach the open arc `η '' Iio u`, which is connected; in the chart
  `toPole (η u)` this is excluded by `N74_1Access.not_joined`.
-/

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N74_1Seed

open IGBlueprint IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.N74_1Access

local notation "D" => ball (0 : ℂ) 1

/-- Circle points near `cis β₀` are `cis θ` with `θ` near `β₀`. -/
theorem exists_near_angle (β₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖z - cis β₀‖ < δ →
      ∃ θ, |θ - β₀| < ε ∧ cis θ = z := by
  have hc : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
  obtain ⟨δ', hδ', hδ'arg⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨min δ' (1 / 2), lt_min hδ' (by norm_num), min_le_right _ _, fun z hz hzd => ?_⟩
  set ζ := cis β₀ with hζ
  have hζn : ‖ζ‖ = 1 := norm_cis' β₀
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  set w := z / ζ with hw
  have hwn : ‖w‖ = 1 := by rw [hw, norm_div, hz, hζn, div_one]
  have hw1 : dist w 1 < δ' := by
    rw [dist_eq_norm, hw, show z / ζ - 1 = (z - ζ) / ζ by field_simp, norm_div, hζn, div_one]
    exact hzd.trans_le (min_le_left _ _)
  have harg := hδ'arg hw1
  rw [Complex.arg_one, Real.dist_eq, sub_zero] at harg
  refine ⟨β₀ + Complex.arg w, by rw [add_sub_cancel_left]; exact harg, ?_⟩
  rw [N74_1Scale.cis_add, cis_arg hwn, hw]
  field_simp
  rw [mul_comm]

theorem interior_pt_image {K : Set ℂ} (hK : interior K = ∅) : interior (pt '' K) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hxK := interior_subset hx
  obtain ⟨z, -, rfl⟩ := hxK
  have hO : IsOpen (pt ⁻¹' interior (pt '' K)) := isOpen_interior.preimage OnePoint.continuous_coe
  have hsub : pt ⁻¹' interior (pt '' K) ⊆ K := fun y hy => by
    obtain ⟨y', hy', hyy'⟩ := interior_subset hy
    rw [← OnePoint.coe_injective hyy']; exact hy'
  have : z ∈ interior K := interior_maximal hsub hO hx
  rw [hK] at this
  exact this

section Seed

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

/-- **The seed has a single access.** -/
theorem seed_unique (u : ℝ) {ζ₁ ζ₂ : ℂ} (h1 : ‖ζ₁‖ = 1) (h2 : ‖ζ₂‖ = 1)
    (hf1 : e.inv u (pt ζ₁) = pt 0) (hf2 : e.inv u (pt ζ₂) = pt 0) : ζ₁ = ζ₂ := by
  set f := e.inv u with hfdef
  have hrd := (N74_1Scale.inv_spec hg u).1
  have hext := hrd.1
  have hU := N74_1Kernel.unboundedComp_trace hg ht hs u
  have hK0 := N74_1Ray.zero_mem_trace e u
  have hf0 : f (pt 0) = pole := hrd.2.1
  have hbij : BijOn f disc (pt '' e.trace u)ᶜ := by rw [← hU]; exact hext.1.2.2.1
  have hbd : ∀ ζ : ℂ, ‖ζ‖ = 1 → f (pt ζ) ∈ pt '' e.trace u := fun ζ hζ =>
    N74_1Kernel.mem_of_norm_eq_one hrd hK0 hU hζ
  set q := e.η u with hqdef
  have hq0 : q ≠ 0 := N74_1Ray.eta_ne_zero hg ht hs u
  have hqT : q ∈ e.trace u := mem_insert_of_mem _ ⟨u, mem_Iic.2 le_rfl, rfl⟩
  -- the local coordinate and its properties near the circle
  set F : ℂ → ℂ := fun z => value (f (pt z)) with hF
  have hcl : ∀ {w : ℂ}, ‖w‖ ≤ 1 → pt w ∈ closure disc := fun {w} hw =>
    image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨w, by rw [closure_D]; exact mem_closedBall_zero_iff.2 hw, rfl⟩
  have hne : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z ≠ 0 → f (pt z) ≠ pole := by
    intro z hz hz0 h
    rcases hz.lt_or_eq with hlt | heq
    · have := hbij.injOn (mem_disc (mem_ball_zero_iff.2 hlt)) (mem_disc (mem_ball_self one_pos))
        (h.trans hf0.symm)
      exact hz0 (OnePoint.coe_injective this)
    · obtain ⟨w, -, hw⟩ := hbd z heq
      rw [h] at hw
      exact OnePoint.coe_ne_infty w hw
  have hcont : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 0 → ContinuousWithinAt F (closedBall 0 1) w := by
    intro w hw hw0
    have h1 : ContinuousWithinAt (fun w => f (pt w)) (closedBall 0 1) w :=
      (hext.2 (pt w) (hcl hw)).comp OnePoint.continuous_coe.continuousWithinAt
        (fun w' hw' => hcl (mem_closedBall_zero_iff.1 hw'))
    have h0 : ContinuousAt value (f (pt w)) := by
      rw [← pt_value (hne hw hw0)]; exact continuousAt_value' _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => f (pt w)) h0 h1
  -- an arc meets the open part of the trace
  have harc : ∀ a b : ℝ, a < b → ∃ β ∈ Ioo a b, ∃ w ∈ e.trace u \ {0, q}, f (pt (cis β)) = pt w := by
    intro a b hab
    by_contra hno
    push Not at hno
    have hval : ∀ β ∈ Ioo a b, F (cis β) = 0 ∨ F (cis β) = q := by
      intro β hβ
      obtain ⟨w, hw, hfw⟩ := hbd _ (norm_cis' β)
      have hw' : w = 0 ∨ w = q := by
        by_contra h
        push Not at h
        exact hno β hβ w ⟨hw, by simp [h.1, h.2]⟩ hfw.symm
      simp only [F, ← hfw]
      rcases hw' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hψc : ContinuousOn (fun β => ‖F (cis β)‖) (Ioo a b) := fun β _ => by
      have hc1 : ContinuousAt cis β := by unfold cis; fun_prop
      have hcw := hcont (le_of_eq (norm_cis' β)) (fun h => by
        have := norm_cis' β; rw [h, norm_zero] at this; exact zero_ne_one this)
      exact (hcw.comp hc1.continuousWithinAt (fun β' _ => mem_closedBall_zero_iff.2
        (le_of_eq (norm_cis' β')))).norm
    have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
    have hconst : (∀ β ∈ Ioo a b, F (cis β) = 0) ∨ (∀ β ∈ Ioo a b, F (cis β) = q) := by
      by_contra hc
      push Not at hc
      obtain ⟨⟨x, hx, hx0⟩, ⟨y, hy, hyq⟩⟩ := hc
      have hxq : F (cis x) = q := (hval x hx).resolve_left hx0
      have hy0 : F (cis y) = 0 := (hval y hy).resolve_right hyq
      have hmid : ‖q‖ / 2 ∈ (fun β => ‖F (cis β)‖) '' Ioo a b := by
        have := isPreconnected_Ioo.intermediate_value hy hx hψc
        refine this ⟨?_, ?_⟩ <;> simp only [hxq, hy0, norm_zero] <;> linarith
      obtain ⟨β, hβ, hβq⟩ := hmid
      rcases hval β hβ with h | h <;> simp only [h, norm_zero] at hβq <;> linarith
    obtain ⟨c, hc⟩ : ∃ c, ∀ β ∈ Ioo a b, F (cis β) = c := by
      rcases hconst with h | h
      · exact ⟨0, h⟩
      · exact ⟨q, h⟩
    obtain ⟨δ, hδ, hδ2, hδθ⟩ := exists_near_angle ((a + b) / 2) (show 0 < (b - a) / 2 by linarith)
    set ζ := cis ((a + b) / 2) with hζ
    have hζn : ‖ζ‖ = 1 := norm_cis' _
    have hnz : ∀ {z : ℂ}, z ∈ ball ζ δ → z ≠ 0 := fun {z} hz h => by
      rw [h, mem_ball, dist_eq_norm, zero_sub, norm_neg, hζn] at hz; linarith
    refine N74_1Bdry.not_const_on_arc (F := F) (ζ := ζ) (δ := δ) ?_ ?_ hζn hδ ?_ c ?_
    · intro z hz
      have hzD : pt z ∈ disc := mem_disc hz.1
      exact (hext.1.2.2.2.2 z hzD (hne (mem_ball_zero_iff.1 hz.1).le (hnz hz.2))
        ).differentiableWithinAt
    · intro z hz z' hz' h
      have hn := hne (mem_ball_zero_iff.1 hz.1).le (hnz hz.2)
      have hn' := hne (mem_ball_zero_iff.1 hz'.1).le (hnz hz'.2)
      have h' : f (pt z) = f (pt z') := by rw [← pt_value hn, ← pt_value hn']; exact congrArg pt h
      exact OnePoint.coe_injective (hbij.injOn (mem_disc hz.1) (mem_disc hz'.1) h')
    · intro z hz
      exact (hcont (mem_closedBall_zero_iff.1 hz.1) (hnz hz.2)).mono inter_subset_left
    · intro z hz hzb
      obtain ⟨θ, hθ, rfl⟩ := hδθ z hz (by rw [← dist_eq_norm]; exact hzb)
      refine hc θ ⟨?_, ?_⟩ <;> linarith [(abs_lt.1 hθ).1, (abs_lt.1 hθ).2]
  -- two accesses lead to a joined pair across the loop
  by_contra hne12
  set α₁ := Complex.arg ζ₁ with hα₁
  have hc1 : cis α₁ = ζ₁ := cis_arg h1
  obtain ⟨α₂, hα₂, hc2⟩ := exists_cis_Ioo' α₁ h2 (by rw [hc1]; exact fun h => hne12 h.symm)
  obtain ⟨β₁, hβ₁, w₁, hw₁, hfw₁⟩ := harc α₁ α₂ hα₂.1
  obtain ⟨β₂, hβ₂, w₂, hw₂, hfw₂⟩ := harc α₂ (α₁ + 2 * Real.pi) hα₂.2
  set τ := SphereTopology.toPole q with hτ
  set T' := τ '' (pt '' e.trace u) with hT'
  have hTint : interior T' = ∅ := by
    rw [hT', ← τ.image_interior, interior_pt_image (N74_1Kernel.interior_trace hg ht hs u),
      image_empty]
  have hpole : pole ∈ T' := ⟨pt q, ⟨q, hqT, rfl⟩, SphereTopology.toPole_self q⟩
  have hbij' : BijOn (τ ∘ f) disc T'ᶜ := by
    have hτb : BijOn τ (pt '' e.trace u)ᶜ T'ᶜ := by
      rw [hT', ← τ.image_compl]
      exact τ.injective.injOn.bijOn_image
    exact hτb.comp hbij
  have hfc : ContinuousOn (τ ∘ f) (closure disc) := τ.continuous.comp_continuousOn hext.2
  set C := τ '' (pt '' (e.trace u \ {0, q})) with hC
  have hCeq : e.trace u \ {0, q} = e.η '' Iio u := by
    ext z
    constructor
    · rintro ⟨hz | ⟨v, hv, rfl⟩, hzn⟩
      · exact absurd (Or.inl hz) hzn
      · refine ⟨v, lt_of_le_of_ne hv fun h => hzn (Or.inr (congrArg e.η h)), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨mem_insert_of_mem _ ⟨v, mem_Iic.2 (le_of_lt (mem_Iio.1 hv)), rfl⟩, ?_⟩
      rintro (h | h)
      · exact N74_1Ray.eta_ne_zero hg ht hs v h
      · exact (ne_of_lt hv) (N74_1Ray.injective_eta hg ht hs h)
  have hCc : IsPreconnected C := by
    rw [hC, hCeq]
    exact ((isPreconnected_Iio.image _ (N74_1Ray.continuous_eta hg).continuousOn).image _
      OnePoint.continuous_coe.continuousOn).image _ τ.continuous.continuousOn
  have hCT : C ⊆ T' := image_mono (image_mono sdiff_subset)
  have hτpt : ∀ {w w' : ℂ}, τ (pt w) = τ (pt w') → w = w' := fun h =>
    OnePoint.coe_injective (τ.injective h)
  have hCp : τ (pt 0) ∉ C := by
    rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact hw.2 (Or.inl (hτpt h))
  have hC0 : pole ∉ C := by
    rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    rw [← SphereTopology.toPole_self q] at h
    exact hw.2 (Or.inr (hτpt h))
  have hp0 : τ (pt 0) ≠ pole := fun h => by
    rw [← SphereTopology.toPole_self q] at h
    exact hq0 (hτpt h).symm
  exact not_joined (f := τ ∘ f) hTint hpole hbij' hfc ⟨pt 0, ⟨0, hK0, rfl⟩, rfl⟩ hp0 hCc hCT
    hCp hC0 ⟨pt w₁, ⟨w₁, hw₁, rfl⟩, rfl⟩ ⟨pt w₂, ⟨w₂, hw₂, rfl⟩, rfl⟩ hα₂.1 hα₂.2
    (by simp only [Function.comp_apply, hc1, hf1])
    (by simp only [Function.comp_apply, hc2, hf2])
    (by simp only [Function.comp_apply, hfw₁])
    (by simp only [Function.comp_apply, hfw₂]) ⟨hβ₁, hβ₂⟩

/-- Every circle point sent to `0` is the chosen seed access. -/
theorem eq_seed (u : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hf : e.inv u (pt ζ) = pt 0) :
    ζ = N74_1Ray.seed e u := by
  have hspec := N74_1Ray.seed_spec hg ht hs u
  have h := hspec.1
  change _ ∈ frontier (ball (0 : ℂ) 1) at h
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at h
  exact seed_unique hg ht hs u hζ h hf hspec.2

end Seed

end IGBlueprint.Lib.N74_1Seed
