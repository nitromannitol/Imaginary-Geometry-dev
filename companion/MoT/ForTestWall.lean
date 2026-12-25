import IGBlueprint.Lib.N17_1FinScale
import MoT.ForCut

/-!
# Tests of the words, 2: weight zero

At `ρ_i = K/2 - 4` the weight `W_i` is zero, the outer boundary is the ray, and nothing lies between the ray and itself: the exterior is
the empty chain, which is the value of `wedge₀ γ 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

local notation "QH" => QuantumZipper.H

variable {γ : ℝ} {s : Side}

theorem rayCurve_eq (s : Side) : rayCurve s = alongRay s := by
  have h : (fun t : ℝ => if t < 1 then realPt (s.sign * (t / (1 - t))) else pole) = Lib.N14_1.rayFun s := by
    funext t; simp only [Lib.N14_1.rayFun, mul_div_assoc]
  rw [Lib.N14_1.alongRay_eq, ← Lib.N1_1.ofFun_eq_rawOf, ← h]; rfl

theorem denom_ne {a b c d : ℝ} (hdet : 0 < a * d - b * c) {z : ℂ} (hz : z ∈ QH) : (c : ℂ) * z + d ≠ 0 := fun h => by
  have hz' : 0 < z.im := hz
  have h1 : c * z.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := (mul_eq_zero.1 h1).resolve_right hz'.ne'
  have h2 : d = 0 := by simpa [hc] using congrArg Complex.re h
  rw [hc, h2] at hdet; simp at hdet

/-- **A chart of the half-plane by itself is injective on the real points with finite image.** -/
theorem chart_real_inj {F : SphereMap} (hF : Extended F half half) {t₁ t₂ : ℝ} {p : ℂ} (h₁ : F (realPt t₁) = pt p)
    (h₂ : F (realPt t₂) = pt p) : t₁ = t₂ := by
  obtain ⟨⟨-, -, hb, -, hd⟩, hc⟩ := hF
  have hm : ∀ {z : ℂ}, z ∈ QH → pt z ∈ half := fun hz => ⟨_, hz, rfl⟩
  have hl : ∀ z ∈ QH, F (pt z) = pt (localCoord F z) ∧ localCoord F z ∈ QH := fun z hz => by
    obtain ⟨w, hw, e⟩ := hb.mapsTo (hm hz)
    have : localCoord F z = w := by simp only [localCoord, Function.comp_apply, ← e]; rfl
    rw [this]; exact ⟨e.symm, hw⟩
  have hdd : DifferentiableOn ℂ (localCoord F) QH := fun z hz =>
    (hd z (hm hz) (by rw [(hl z hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hbb : BijOn (localCoord F) QH QH := by
    refine ⟨fun z hz => (hl z hz).2, fun z hz w hw he => ?_, fun w hw => ?_⟩
    · exact OnePoint.coe_injective (hb.injOn (hm hz) (hm hw) (((hl z hz).1.trans (congrArg pt he)).trans (hl w hw).1.symm))
    · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (hm hw)
      exact ⟨z, hz, OnePoint.coe_injective ((hl z hz).1.symm.trans e)⟩
  obtain ⟨a, b, c, d, hdet, hM⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hdd hbb
  have key : ∀ t : ℝ, F (realPt t) = pt p → (c * t + d) * p = a * t + b := fun t ht => by
    have := Lib.N6_6.neBot_real t
    have hL : ∀ᶠ z in 𝓝[QH] (t : ℂ), z ∈ QH := self_mem_nhdsWithin
    have h1 : Tendsto (fun z => F (pt z)) (𝓝[QH] (t : ℂ)) (𝓝 (pt p)) := by
      rw [← ht]
      exact Lib.N6_6.tendsto_chart hc (tendsto_id.mono_left nhdsWithin_le_nhds) hL
    have h2 : Tendsto (localCoord F) (𝓝[QH] (t : ℂ)) (𝓝 p) := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 (h1.congr' ?_)
      filter_upwards [hL] with z hz using (hl z hz).1
    have h3 : Tendsto (fun z : ℂ => (c * z + d) * localCoord F z) (𝓝[QH] (t : ℂ)) (𝓝 ((c * t + d) * p)) :=
      (((continuous_const.mul continuous_id).add continuous_const).tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds |>.mul h2
    have h4 : Tendsto (fun z : ℂ => (a : ℂ) * z + b) (𝓝[QH] (t : ℂ)) (𝓝 (a * t + b)) :=
      (((continuous_const.mul continuous_id).add continuous_const).tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h3 (h4.congr' ?_)
    filter_upwards [hL] with z hz
    have hne : (c : ℂ) * z + d ≠ 0 := denom_ne hdet hz
    rw [hM hz]
    show _ = ((c : ℂ) * z + d) * (((a : ℂ) * z + b) / (c * z + d))
    rw [mul_div_cancel₀ _ hne]
  have e1 := key _ h₁
  have e2 := key _ h₂
  by_contra hne
  have hsub : ((t₁ : ℂ) - t₂) * (c * p - a) = 0 := by linear_combination e1 - e2
  have h3 : (c : ℂ) * p - a = 0 := (mul_eq_zero.1 hsub).resolve_left
    (sub_ne_zero.2 fun h => hne (Complex.ofReal_injective h))
  have h4 : (d : ℂ) * p - b = 0 := by linear_combination e1 - t₁ * h3
  have h5 : ((a * d - b * c : ℝ) : ℂ) = 0 := by push_cast; linear_combination c * h4 - d * h3
  exact hdet.ne' (Complex.ofReal_eq_zero.1 h5)

theorem ray_run_inner (s : Side) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ∃ y : ℝ, (rayCurve s).run u = pt (y : ℂ) := by
  have h : (rayCurve s).run u ∈ (rayCurve s).openTrace := mem_image_of_mem _ hu
  rw [rayCurve_eq, Lib.N14_1.alongRay_openTrace] at h
  obtain ⟨y, -, e⟩ := h
  exact ⟨y, by rw [rayCurve_eq, ← e]; rfl⟩

/-- The ray does not enter the half-plane. -/
theorem ray_trace_half (s : Side) : Disjoint half (rayCurve s).trace := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, e⟩
  have hz' : 0 < z.im := hz
  rcases hu.1.eq_or_lt with h | h
  · have h1 : (rayCurve s).run u = pt 0 := by rw [← h, rayCurve_eq]; exact Lib.N14_1.alongRay_start s
    have : z = 0 := OnePoint.coe_injective (e.symm.trans h1)
    rw [this] at hz'; simp at hz'
  rcases hu.2.eq_or_lt with h' | h'
  · have h1 : (rayCurve s).run u = pole := by rw [h', rayCurve_eq]; exact Lib.N14_1.alongRay_finish s
    exact OnePoint.coe_ne_infty _ (e.symm.trans h1)
  · obtain ⟨y, hy⟩ := ray_run_inner s ⟨h, h'⟩
    have : z = y := OnePoint.coe_injective (e.symm.trans hy)
    rw [this] at hz'; simp at hz'

theorem ray_simple (s : Side) : (rayCurve s).Simple := by
  rw [rayCurve_eq, Lib.N14_1.alongRay_eq]
  exact Lib.N4_5B.simple_ofRaw (Lib.N14_1.injective_rayRaw s)

/-- **Nothing lies between a ray and itself.** -/
theorem no_piece (s : Side) (p : Piece) : ¬ IsPiece half (fun _ => rayCurve s) p := by
  rintro ⟨⟨z, hz, hU⟩, h⟩
  have hh : half \ ((rayCurve s).trace ∪ (rayCurve s).trace) = half := by
    rw [union_self]; exact (ray_trace_half s).sdiff_eq_left
  simp only [hh] at hz hU
  have hF : ∀ t, Extended p.F half half := fun t => by
    have h1 := (h t).1.1
    rwa [hU, h1.1.1.2.isPreconnected.connectedComponentIn hz] at h1
  obtain ⟨⟨-, a0, a1⟩, a2, a3, a4, -, -, a5, a6⟩ := h .left
  obtain ⟨⟨-, b0, b1⟩, b2, b3, b4, -, -, b5, b6⟩ := h .right
  have hab : p.a .left = p.a .right := ray_simple s ⟨a2, (a3.trans_le a4).le⟩ ⟨b2, (b3.trans_le b4).le⟩ (a0.symm.trans b0)
  have hbb : p.b .left = p.b .right := ray_simple s ⟨(a2.trans_lt a3).le, a4⟩ ⟨(b2.trans_lt b3).le, b4⟩ (a1.symm.trans b1)
  obtain ⟨c, hc⟩ := nonempty_Ioo.2 a3
  obtain ⟨x, hx, ex⟩ : c ∈ p.u .left '' Ioi 0 := a5 ▸ hc
  obtain ⟨y, hy, ey⟩ : c ∈ p.u .right '' Ioi 0 := by rw [b5, ← hab, ← hbb]; exact hc
  obtain ⟨w, hw⟩ := ray_run_inner s ⟨a2.trans_lt hc.1, hc.2.trans_le a4⟩
  have h1 := chart_real_inj (hF .left) ((a6 x hx).trans (by rw [ex]; exact hw)) ((b6 y hy).trans (by rw [ey]; exact hw))
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  simp only [Side.sign] at h1
  linarith

/-! ## Weight zero -/

/-- **If the outer boundary is the ray, the exterior is the empty chain.** -/
theorem exterior_of_ray {r : RawChain (Dec hWin 1)} (h : ∀ i l g c, r i = some (l, g, c) → wall (c 0) s = rayCurve s) :
    exterior γ s r = default := by
  unfold exterior cut
  split_ifs with H
  · have hn : ∀ m, H.choose.out m = none := fun m => by
      rcases e : H.choose.out m with _ | ⟨l', g⟩
      · rfl
      · obtain ⟨l, g', c, h1, h2, -⟩ := H.choose_spec.1 m l' g e
        have hw : extWalls s c = fun _ => rayCurve s := by
          funext t; unfold extWalls; split_ifs
          · rfl
          · exact h _ _ _ _ h1
        rw [hw] at h2
        exact (no_piece s _ h2).elim
    show Chain.mk _ = Chain.mk _
    congr 1
    funext m
    simp [RawChain.map, hn m]
  · rfl

theorem wedge₀_zero : wedge₀ γ 0 = Measure.dirac default := by simp [wedge₀]

/-! ## The circle of a jump -/

/-- Both ends `u = 0` and `u = l_r` of a circle are its root, if the disk has perimeter `l_r`. -/
theorem onCircle_ends (F : Forest γ s) {r : ℝ≥0} (hr : r ∈ Lev.jumps F.path)
    (h : rootLen γ (F.disk r).rep univ = ENNReal.ofReal (Lev.jump F.path r)) :
    F.onCircle r 0 = pole ∧ F.onCircle r (Lev.jump F.path r) = pole := by
  have h0 : bdryPt γ (F.disk r).rep 0 = pole := by simp [bdryPt]
  have h1 : bdryPt γ (F.disk r).rep (Lev.jump F.path r) = pole := by
    unfold bdryPt; rw [h]; simp
  cases s <;> constructor <;> simp [Forest.onCircle, hr, Side.select, h0, h1]

/-! ## The hypotheses can be met, and the weights -/

theorem midW_pos (hγ : γ ∈ Ioo 0 2) : 0 < midW γ := by unfold midW; nlinarith [hγ.1, hγ.2]

end MoT.For
