import IGBlueprint.Lib.N6_4Reflect
import IGBlueprint.Lib.N6_4LensArg

/-! Node 6.4, the turn through the corner at infinity. In the coordinate
`-1/z` at both ends, a map of the half-plane which tends to infinity at
infinity becomes a map regular at `0`. Its lift is the original lift plus twice
the arguments of `-1/z` and `-1/F`. On the side where the original lift has zero
limits these arguments add `2π`; on the other side they add `2π` again, so the
single integer turn gives zero limits of the original lift there too. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-- The coordinate at infinity. -/
def negInv (z : ℂ) : ℂ := -z⁻¹

theorem negInv_negInv (z : ℂ) : negInv (negInv z) = z := by
  simp [negInv]

theorem norm_negInv (z : ℂ) : ‖negInv z‖ = ‖z‖⁻¹ := by
  simp [negInv]

theorem negInv_ne_zero {z : ℂ} (hz : z ≠ 0) : negInv z ≠ 0 := by
  simpa [negInv] using hz

theorem negInv_mem_H {z : ℂ} (hz : z ∈ QuantumZipper.H) : negInv z ∈ QuantumZipper.H := by
  show 0 < (negInv z).im
  have h : (0 : ℝ) < z.im := hz
  have hz0 : z ≠ 0 := ne_zero_of_mem_H hz
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  simp only [negInv, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h hn

theorem negInv_ofReal (x : ℝ) : negInv (x : ℂ) = ((-x⁻¹ : ℝ) : ℂ) := by
  simp [negInv]

theorem hasDerivAt_negInv {z : ℂ} (hz : z ≠ 0) : HasDerivAt negInv (negInv z ^ 2) z := by
  have h := (hasDerivAt_inv hz).neg
  have e : -(-(z ^ 2)⁻¹) = negInv z ^ 2 := by
    simp [negInv, neg_sq, inv_pow]
  rw [e] at h
  exact h

theorem continuousAt_negInv {z : ℂ} (hz : z ≠ 0) : ContinuousAt negInv z :=
  (hasDerivAt_negInv hz).continuousAt

theorem tendsto_negInv_H {y : ℂ} (hy : y ≠ 0) :
    Tendsto negInv (𝓝[QuantumZipper.H] y) (𝓝[QuantumZipper.H] (negInv y)) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuousAt_negInv hy).tendsto.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hz => negInv_mem_H hz⟩

/-- Arguments tend to `π` at negative reals approached from the half-plane. -/
theorem tendsto_arg_pi {α : Type*} {l : Filter α} {g : α → ℂ} {r : ℝ} (hr : r < 0)
    (hg : Tendsto g l (𝓝 (r : ℂ))) (hH : ∀ᶠ t in l, g t ∈ QuantumZipper.H) :
    Tendsto (fun t => arg (g t)) l (𝓝 π) :=
  (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using hr) (by simp)).comp
    (tendsto_nhdsWithin_iff.2 ⟨hg, hH.mono fun _ h => le_of_lt (show (0 : ℝ) < (g _).im from h)⟩)

/-- Arguments tend to `0` at positive reals. -/
theorem tendsto_arg_zero {α : Type*} {l : Filter α} {g : α → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : Tendsto g l (𝓝 (r : ℂ))) : Tendsto (fun t => arg (g t)) l (𝓝 0) := by
  have h := (Complex.continuousAt_arg (x := (r : ℂ)) (Or.inl (by simpa using hr))).tendsto.comp hg
  rwa [Complex.arg_ofReal_of_nonneg hr.le] at h

/-- The map in the coordinates at infinity. -/
def atInf (F : ℂ → ℂ) (z : ℂ) : ℂ := if z = 0 then 0 else negInv (F (negInv z))

/-- Its lift. -/
def atInfA (F : ℂ → ℂ) (a : ℂ → ℝ) (z : ℂ) : ℝ :=
  a (negInv z) + (2 * arg (negInv z) + 2 * arg (negInv (F (negInv z))))

section
variable {F : ℂ → ℂ} {a : ℂ → ℝ} {I : Set ℝ}

theorem atInf_of_ne {z : ℂ} (hz : z ≠ 0) : atInf F z = negInv (F (negInv z)) := if_neg hz

theorem eqOn_atInf : EqOn (atInf F) (fun z => negInv (F (negInv z))) {z | z ≠ 0} :=
  fun _ hz => atInf_of_ne hz

variable (hI : IsOpen I) (hc : ContinuousOn F (QuantumZipper.H ∪ Complex.ofReal '' I))
  (hd : DifferentiableOn ℂ F QuantumZipper.H) (hreal : ∀ x ∈ I, (F x).im = 0)
  (hm : MapsTo F QuantumZipper.H QuantumZipper.H) (hi : InjOn F QuantumZipper.H)
  (hl : Lift QuantumZipper.H F a)
  (hfar : ∀ x : ℝ, x < -1 → x ∈ I) (hnear : ∀ x : ℝ, 1 < x → x ∈ I)
  (hinf : ∀ R : ℝ, ∃ R1 : ℝ, ∀ z ∈ QuantumZipper.H ∪ Complex.ofReal '' I, R1 < ‖z‖ → R < ‖F z‖)
  (hpos : ∀ x : ℝ, 1 < x → 0 < (F x).re) (hneg : ∀ x : ℝ, x < -1 → (F x).re < 0)

theorem negInv_real_mem (hfar : ∀ x : ℝ, x < -1 → x ∈ I) (hnear : ∀ x : ℝ, 1 < x → x ∈ I)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hy0 : y ≠ 0) : -y⁻¹ ∈ I := by
  rcases lt_or_gt_of_ne hy0 with h | h
  · apply hnear
    have : y⁻¹ < -1 := by
      nlinarith [hy.1, mul_inv_cancel₀ h.ne]
    linarith
  · apply hfar
    have : 1 < y⁻¹ := (one_lt_inv₀ h).2 hy.2
    linarith

theorem F_ne_zero_of_real (hpos : ∀ x : ℝ, 1 < x → 0 < (F x).re)
    (hneg : ∀ x : ℝ, x < -1 → (F x).re < 0) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hy0 : y ≠ 0) :
    F ((-y⁻¹ : ℝ) : ℂ) ≠ 0 := by
  intro h
  rcases lt_or_gt_of_ne hy0 with h' | h'
  · have : y⁻¹ < -1 := by
      nlinarith [hy.1, mul_inv_cancel₀ h'.ne]
    have := hpos (-y⁻¹) (by linarith)
    rw [h] at this
    simp at this
  · have : 1 < y⁻¹ := (one_lt_inv₀ h').2 hy.2
    have := hneg (-y⁻¹) (by linarith)
    rw [h] at this
    simp at this

include hm in
theorem atInf_mapsTo : MapsTo (atInf F) QuantumZipper.H QuantumZipper.H := fun z hz => by
  rw [atInf_of_ne (ne_zero_of_mem_H hz)]
  exact negInv_mem_H (hm (negInv_mem_H hz))

include hi in
theorem atInf_injOn : InjOn (atInf F) QuantumZipper.H := fun z hz w hw he => by
  rw [atInf_of_ne (ne_zero_of_mem_H hz), atInf_of_ne (ne_zero_of_mem_H hw)] at he
  have h1 : F (negInv z) = F (negInv w) := by
    rw [← negInv_negInv (F (negInv z)), he, negInv_negInv]
  have h2 := hi (negInv_mem_H hz) (negInv_mem_H hw) h1
  rw [← negInv_negInv z, h2, negInv_negInv]

include hd hm in
theorem hasDerivAt_comp_negInv {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    HasDerivAt (fun z => negInv (F (negInv z)))
      (negInv (F (negInv z)) ^ 2 * (deriv F (negInv z) * negInv z ^ 2)) z := by
  have hz0 := ne_zero_of_mem_H hz
  have hF : HasDerivAt F (deriv F (negInv z)) (negInv z) :=
    (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (negInv_mem_H hz))).hasDerivAt
  have hFz := hm (negInv_mem_H hz)
  have h := (hasDerivAt_negInv (ne_zero_of_mem_H hFz)).comp z (hF.comp z (hasDerivAt_negInv hz0))
  exact h

theorem atInf_eventually {z : ℂ} (hz : z ≠ 0) :
    atInf F =ᶠ[𝓝 z] fun z => negInv (F (negInv z)) :=
  Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ hw => atInf_of_ne hw

include hd hm in
theorem atInf_diff : DifferentiableOn ℂ (atInf F) QuantumZipper.H := fun z hz =>
  ((hasDerivAt_comp_negInv hd hm hz).differentiableAt.congr_of_eventuallyEq
    (atInf_eventually (ne_zero_of_mem_H hz))).differentiableWithinAt

include hreal hfar hnear in
theorem atInf_real : ∀ x ∈ Ioo (-1 : ℝ) 1, (atInf F x).im = 0 := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0]
    simp [atInf]
  · rw [atInf_of_ne (by exact_mod_cast hx0), negInv_ofReal]
    have h := hreal _ (negInv_real_mem hfar hnear hx hx0)
    have e : F ((-x⁻¹ : ℝ) : ℂ) = ((F ((-x⁻¹ : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact h)
    rw [e, negInv_ofReal]
    simp

include hd hm hl in
theorem atInf_lift : Lift QuantumZipper.H (atInf F) (atInfA F a) := by
  have hcF : ContinuousOn F QuantumZipper.H := hd.continuousOn
  have hni : ContinuousOn negInv QuantumZipper.H := fun z hz =>
    (continuousAt_negInv (ne_zero_of_mem_H hz)).continuousWithinAt
  have hargc : ∀ g : ℂ → ℂ, ContinuousOn g QuantumZipper.H → MapsTo g QuantumZipper.H QuantumZipper.H →
      ContinuousOn (fun z => arg (g z)) QuantumZipper.H := fun g hg hgm z hz =>
    (Complex.continuousAt_arg (slit_of_mem_H (hgm hz))).comp_continuousWithinAt (hg z hz)
  have hFn : ContinuousOn (fun z => F (negInv z)) QuantumZipper.H :=
    hcF.comp hni fun _ hz => negInv_mem_H hz
  refine ⟨?_, fun z hz => ?_⟩
  · refine (hl.1.comp hni fun _ hz => negInv_mem_H hz).add
      ((continuousOn_const.mul (hargc negInv hni fun _ hz => negInv_mem_H hz)).add
        (continuousOn_const.mul (hargc (fun z => negInv (F (negInv z)))
          (hni.comp hFn fun _ hz => hm (negInv_mem_H hz))
          fun _ hz => negInv_mem_H (hm (negInv_mem_H hz)))))
  · have hz0 := ne_zero_of_mem_H hz
    have hFz := hm (negInv_mem_H hz)
    rw [(atInf_eventually (F := F) hz0).deriv_eq, (hasDerivAt_comp_negInv hd hm hz).deriv]
    have h1 := argOf_arg (negInv_ne_zero (ne_zero_of_mem_H hFz))
    have h2 := argOf_arg (negInv_ne_zero hz0)
    have h3 := hl.2 _ (negInv_mem_H hz)
    have hp := N4_5X.argOf_mul (N4_5X.argOf_mul h1 h1) (N4_5X.argOf_mul h3 (N4_5X.argOf_mul h2 h2))
    have e1 : negInv (F (negInv z)) * negInv (F (negInv z)) *
        (deriv F (negInv z) * (negInv z * negInv z)) =
        negInv (F (negInv z)) ^ 2 * (deriv F (negInv z) * negInv z ^ 2) := by ring
    have e2 : arg (negInv (F (negInv z))) + arg (negInv (F (negInv z))) +
        (a (negInv z) + (arg (negInv z) + arg (negInv z))) = atInfA F a z := by
      unfold atInfA
      ring
    rwa [e1, e2] at hp

include hc hd hreal hm hinf hfar hnear hpos hneg in
theorem atInf_cont : ContinuousOn (atInf F) (QuantumZipper.H ∪ Complex.ofReal '' Ioo (-1) 1) := by
  rintro z (hz | ⟨y, hy, rfl⟩)
  · exact ((atInf_diff hd hm).differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt.continuousWithinAt
  by_cases hy0 : y = 0
  · -- the corner
    subst hy0
    rw [ContinuousWithinAt, show atInf F ((0 : ℝ) : ℂ) = 0 by simp [atInf]]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨R1, hR1⟩ := hinf (1 / ε)
    have hM : 0 < max R1 1 := lt_max_of_lt_right one_pos
    refine ⟨1 / (max R1 1), one_div_pos.2 hM, ?_⟩
    intro z hz hdz
    rw [dist_zero_right]
    by_cases hz0 : z = 0
    · rw [hz0]
      simp [atInf, hε]
    rw [atInf_of_ne hz0, norm_negInv]
    have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [Complex.ofReal_zero, dist_zero_right] at hdz
    have hlarge : R1 < ‖negInv z‖ := by
      rw [norm_negInv]
      have h1 : max R1 1 < ‖z‖⁻¹ := by
        rw [lt_inv_comm₀ hM hnz]
        rwa [one_div] at hdz
      linarith [le_max_left R1 1]
    have hmem : negInv z ∈ QuantumZipper.H ∪ Complex.ofReal '' I := by
      rcases hz with hz | ⟨t, ht, rfl⟩
      · exact Or.inl (negInv_mem_H hz)
      · have ht0 : t ≠ 0 := fun h => hz0 (by rw [h]; simp)
        rw [negInv_ofReal]
        exact Or.inr ⟨_, negInv_real_mem hfar hnear ht ht0, rfl⟩
    have hF := hR1 _ hmem hlarge
    have hFpos : 0 < ‖F (negInv z)‖ := lt_trans (by positivity) hF
    rw [inv_lt_comm₀ hFpos hε]
    rwa [one_div] at hF
  · -- a real point off the corner
    have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
    have hmemI := negInv_real_mem hfar hnear hy hy0
    have hFne := F_ne_zero_of_real hpos hneg hy hy0
    have hS : MapsTo negInv ((QuantumZipper.H ∪ Complex.ofReal '' Ioo (-1) 1) \ {0})
        (QuantumZipper.H ∪ Complex.ofReal '' I) := by
      rintro z ⟨hz | ⟨t, ht, rfl⟩, hz0⟩
      · exact Or.inl (negInv_mem_H hz)
      · have ht0 : t ≠ 0 := fun h => hz0 (by rw [h]; simp)
        rw [negInv_ofReal]
        exact Or.inr ⟨_, negInv_real_mem hfar hnear ht ht0, rfl⟩
    have h1 : ContinuousWithinAt (fun z => negInv (F (negInv z)))
        ((QuantumZipper.H ∪ Complex.ofReal '' Ioo (-1) 1) \ {0}) (y : ℂ) := by
      have hFc : ContinuousWithinAt F (QuantumZipper.H ∪ Complex.ofReal '' I) (negInv (y : ℂ)) := by
        apply hc
        rw [negInv_ofReal]
        exact Or.inr ⟨_, hmemI, rfl⟩
      have hneg' : F (negInv (y : ℂ)) ≠ 0 := by rwa [negInv_ofReal]
      exact ContinuousAt.comp_continuousWithinAt (f := fun z => F (negInv z))
        (continuousAt_negInv hneg') (hFc.comp (continuousAt_negInv hy0').continuousWithinAt hS)
    have h2 : ContinuousWithinAt (atInf F) ((QuantumZipper.H ∪ Complex.ofReal '' Ioo (-1) 1) \ {0})
        (y : ℂ) :=
      h1.congr (fun z hz => atInf_of_ne hz.2) (atInf_of_ne hy0')
    exact continuousWithinAt_sdiff_singleton.1 h2

end

/-- **The turn through the corner at infinity.** -/
theorem far_turn {F : ℂ → ℂ} {a : ℂ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hc : ContinuousOn F (QuantumZipper.H ∪ Complex.ofReal '' I))
    (hd : DifferentiableOn ℂ F QuantumZipper.H) (hreal : ∀ x ∈ I, (F x).im = 0)
    (hm : MapsTo F QuantumZipper.H QuantumZipper.H) (hi : InjOn F QuantumZipper.H)
    (hl : Lift QuantumZipper.H F a)
    (hfar : ∀ x : ℝ, x < -1 → x ∈ I) (hnear : ∀ x : ℝ, 1 < x → x ∈ I)
    (hinf : ∀ R : ℝ, ∃ R1 : ℝ, ∀ z ∈ QuantumZipper.H ∪ Complex.ofReal '' I, R1 < ‖z‖ → R < ‖F z‖)
    (hpos : ∀ x : ℝ, 1 < x → 0 < (F x).re) (hneg : ∀ x : ℝ, x < -1 → (F x).re < 0)
    (hbase : ∀ x : ℝ, 1 < x → Tendsto a (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)) :
    (∀ x : ℝ, x < -1 → Tendsto a (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)) ∧
      ∃ R0 : ℝ, ∀ ζ ∈ QuantumZipper.H, R0 < ‖ζ‖ → |a ζ| ≤ 7 * π := by
  have hcont := atInf_cont hc hd hreal hm hfar hnear hinf hpos hneg
  have hreg : ∀ y ∈ Ioo (-1 : ℝ) 1, TurnRegular (atInf F) (atInfA F a) y := fun y hy =>
    turnRegular_of isOpen_Ioo hcont (atInf_diff hd hm) (atInf_real hreal hfar hnear)
      (atInf_mapsTo hm) (atInf_injOn hi) (atInf_lift hd hm hl) hy
  obtain ⟨n, hn⟩ := interval_turn (by norm_num : (-1 : ℝ) < 1) hreg
  -- the limit of the parts at a real point
  have hparts : ∀ y : ℝ, y ∈ Ioo (-1 : ℝ) 1 → y ≠ 0 →
      Tendsto (fun z => F (negInv z)) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (F ((-y⁻¹ : ℝ) : ℂ))) ∧
      ∀ᶠ z in 𝓝[QuantumZipper.H] (y : ℂ), negInv (F (negInv z)) ∈ QuantumZipper.H := by
    intro y hy hy0
    have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
    have hT := tendsto_negInv_H hy0'
    rw [negInv_ofReal] at hT
    refine ⟨((hc _ (Or.inr ⟨_, negInv_real_mem hfar hnear hy hy0, rfl⟩)).tendsto.comp
      (tendsto_nhdsWithin_mono_right subset_union_left hT)), ?_⟩
    exact eventually_nhdsWithin_of_forall fun z hz => negInv_mem_H (hm (negInv_mem_H hz))
  have hFreal : ∀ x : ℝ, x ∈ I → F x = ((F x).re : ℂ) := fun x hx =>
    Complex.ext (by simp) (by simp [hreal x hx])
  -- at a point of the base side the turn is one
  have hy₁ : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinv₁ : -(-1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  obtain ⟨hP₁, hH₁⟩ := hparts _ hy₁ (by norm_num)
  rw [hinv₁] at hP₁
  have hF2 := hFreal 2 (hnear 2 (by norm_num))
  have hpos2 := hpos 2 (by norm_num)
  have hlim₁ : Tendsto (atInfA F a) (𝓝[QuantumZipper.H] ((-1 / 2 : ℝ) : ℂ)) (𝓝 (2 * π)) := by
    have hT := tendsto_negInv_H (show ((-1 / 2 : ℝ) : ℂ) ≠ 0 by norm_num)
    rw [negInv_ofReal, hinv₁] at hT
    have ha := (hbase 2 (by norm_num)).comp hT
    have hb := tendsto_arg_zero (g := negInv) (r := 2) (by norm_num)
      (hT.mono_right nhdsWithin_le_nhds)
    have hcF : Tendsto (fun z => negInv (F (negInv z))) (𝓝[QuantumZipper.H] ((-1 / 2 : ℝ) : ℂ))
        (𝓝 (((-(F ((2 : ℝ) : ℂ)).re⁻¹ : ℝ)) : ℂ)) := by
      have h := (continuousAt_negInv (show F ((2 : ℝ) : ℂ) ≠ 0 by
        rw [hF2]; exact_mod_cast hpos2.ne')).tendsto.comp hP₁
      rwa [hF2, negInv_ofReal] at h
    have hc' := tendsto_arg_pi (by
      have := inv_pos.2 hpos2
      linarith) hcF hH₁
    have hsum := ha.add ((hb.const_mul 2).add (hc'.const_mul 2))
    simp only [mul_zero, zero_add] at hsum
    exact hsum
  have : (𝓝[QuantumZipper.H] ((-1 / 2 : ℝ) : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot _
  have hn₁ := tendsto_nhds_unique (hn _ hy₁) hlim₁
  refine ⟨fun x hx => ?_, ?_⟩
  swap
  · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hl0 := hn 0 h0
    rw [hn₁] at hl0
    have hev := (Metric.tendsto_nhds.1 hl0) 1 one_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨δ⁻¹, fun ζ hζ hR => ?_⟩
    have hz : negInv ζ ∈ ball ((0 : ℝ) : ℂ) δ ∩ QuantumZipper.H := by
      refine ⟨?_, negInv_mem_H hζ⟩
      rw [mem_ball, Complex.ofReal_zero, dist_zero_right, norm_negInv]
      exact inv_lt_of_inv_lt₀ hδ hR
    have h := hball hz
    simp only [mem_setOf_eq, atInfA, negInv_negInv, Real.dist_eq] at h
    have h1 := Complex.neg_pi_lt_arg ζ
    have h2 := Complex.arg_le_pi ζ
    have h3 := Complex.neg_pi_lt_arg (negInv (F ζ))
    have h4 := Complex.arg_le_pi (negInv (F ζ))
    have hpi := Real.pi_gt_three
    rw [abs_lt] at h
    rw [abs_le]
    constructor <;> linarith
  have hx0 : x ≠ 0 := (show x < 0 by linarith).ne
  set y : ℝ := -x⁻¹ with hydef
  have hy : y ∈ Ioo (-1 : ℝ) 1 := by
    have h2 : x⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    have h1 : -1 < x⁻¹ := by
      nlinarith [mul_inv_cancel₀ hx0]
    exact ⟨by linarith, by linarith⟩
  have hy0 : y ≠ 0 := by
    rw [hydef]
    exact neg_ne_zero.2 (inv_ne_zero hx0)
  have hyx : -y⁻¹ = x := by rw [hydef, inv_neg, neg_neg, inv_inv]
  obtain ⟨hP, hH⟩ := hparts y hy hy0
  rw [hyx] at hP
  have hFx := hFreal x (hfar x hx)
  have hnegx := hneg x hx
  have hlimy := hn y hy
  rw [hn₁] at hlimy
  have hT := tendsto_negInv_H (show (y : ℂ) ≠ 0 by exact_mod_cast hy0)
  rw [negInv_ofReal, hyx] at hT
  have hb := tendsto_arg_pi (g := negInv) (by linarith : x < 0) (hT.mono_right nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun z hz => negInv_mem_H hz)
  have hcF : Tendsto (fun z => negInv (F (negInv z))) (𝓝[QuantumZipper.H] (y : ℂ))
      (𝓝 (((-(F x).re⁻¹ : ℝ)) : ℂ)) := by
    have h := (continuousAt_negInv (show F x ≠ 0 by
      rw [hFx]; exact_mod_cast hnegx.ne)).tendsto.comp hP
    rwa [hFx, negInv_ofReal] at h
  have hc' := tendsto_arg_zero (by
    have := inv_lt_zero.2 hnegx
    linarith) hcF
  have hA : Tendsto (fun z => a (negInv z)) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 0) := by
    have h := hlimy.sub ((hb.const_mul 2).add (hc'.const_mul 2))
    have e : 2 * π - (2 * π + 2 * 0) = 0 := by ring
    rw [e] at h
    refine h.congr fun z => ?_
    unfold atInfA
    ring
  have hT' := tendsto_negInv_H (show (x : ℂ) ≠ 0 by exact_mod_cast hx0)
  rw [negInv_ofReal] at hT'
  have h := hA.comp hT'
  refine h.congr fun z => ?_
  simp only [Function.comp_apply, negInv_negInv]

end IGBlueprint.Lib.N6_4
