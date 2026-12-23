import IGBlueprint.Lib.N63_6FinTip
import InteractingSLE.Foundations.Topology.SimplyConnected

/-!
# Node 63.6: the part of the half-plane that is still to come lies in the window

`tm r` is the change of target `∞ ↦ -r`, `r ↦ ∞` in complex coordinates. `no_island`: a univalent map of the half-plane with real
boundary behaviour in a simply connected window has its whole image in the window. `Land`: the first landing beyond the far point `r`.
`Land.inside`: after such a landing all of the remaining domain lies in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate landing_map LandingMap)
open QuantumZipper (Hbar)

theorem H_Hbar : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le

theorem cl_H : closure QuantumZipper.H = Hbar := QuantumZipper.CA.Car.closure_H_eq_Hbar

theorem real_bar (x : ℝ) : (x:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (x:ℂ).im; simp

/-- **No island outside a simply connected window.** -/
theorem no_island {U : Set ℂ} (hU : IsOpen U) (hs : IsSimplyConnected U) {G : ℂ → ℂ} (hc : ContinuousOn G Hbar)
    (hd : DifferentiableOn ℂ G QuantumZipper.H) (hi : InjOn G QuantumZipper.H) (hR : ∀ x : ℝ, G x ∈ U)
    (hf : ∀ᶠ z in Bornology.cobounded ℂ ⊓ 𝓟 Hbar, G z ∈ U) : ∀ z ∈ Hbar, G z ∈ U := by
  have hHo : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hHc : IsClosed Hbar := by rw [← cl_H]; exact isClosed_closure
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀, hz₀U⟩ := hcon
  set K : Set ℂ := Hbar ∩ G ⁻¹' Uᶜ with hK
  have hKH : K ⊆ QuantumZipper.H := by
    rintro z ⟨hz, hzU⟩
    rcases (show (0:ℝ) ≤ z.im from hz).lt_or_eq with h | h
    · exact h
    · exact absurd (hR z.re) (by rw [show ((z.re:ℝ):ℂ) = z from Complex.ext rfl (by rw [ofReal_im, h])]; exact hzU)
  have hKcl : IsClosed K := hc.preimage_isClosed_of_isClosed hHc hU.isClosed_compl
  have hKb : Bornology.IsBounded K := by
    rw [eventually_inf_principal] at hf
    refine (Bornology.isBounded_def.2 ?_)
    filter_upwards [hf] with z hz hzK using hzK.2 (hz hzK.1)
  have hKc : IsCompact K := isCompact_of_isClosed_isBounded hKcl hKb
  have hIc : IsCompact (G '' K) := hKc.image_of_continuousOn (hc.mono fun z hz => hz.1)
  have hOo : IsOpen (G '' QuantumZipper.H) := QuantumZipper.CA.isOpen_image_of_injOn' hHo hd hi
  have hp : G z₀ ∈ Uᶜ := hz₀U
  have hsub : connectedComponentIn Uᶜ (G z₀) ⊆ G '' K := by
    have hpre : IsPreconnected (connectedComponentIn Uᶜ (G z₀)) := isPreconnected_connectedComponentIn
    have hin := connectedComponentIn_subset Uᶜ (G z₀)
    have hself : G z₀ ∈ connectedComponentIn Uᶜ (G z₀) := mem_connectedComponentIn hp
    rcases (isPreconnected_iff_subset_of_disjoint.1 hpre) (G '' QuantumZipper.H) (G '' K)ᶜ hOo hIc.isClosed.isOpen_compl
      (fun y _ => by
        by_cases h : y ∈ G '' K
        · exact Or.inl (image_mono hKH h)
        · exact Or.inr h)
      (by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        rintro hy ⟨z, hz, rfl⟩ h
        exact h ⟨z, ⟨H_Hbar hz, hin hy⟩, rfl⟩) with h | h
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := h hy
      exact ⟨z, ⟨H_Hbar hz, hin hy⟩, rfl⟩
    · exact absurd ⟨z₀, ⟨hz₀, hz₀U⟩, rfl⟩ (h hself)
  exact not_isBounded_connectedComponentIn_compl_of_isSimplyConnected hU hs hp (hIc.isBounded.subset hsub)

/-! ### The change of target -/

/-- The map `targetMap (-r)` in complex coordinates. -/
def tm (r : ℝ) (z : ℂ) : ℂ := r*z/(r-z)
/-- Its inverse. -/
def ti (r : ℝ) (z : ℂ) : ℂ := r*z/(r+z)

theorem target_tm {r : ℝ} {z : ℂ} (hz : z ≠ r) : targetMap (-r) (pt z) = pt (tm r z) := by
  have h : z ≠ -((-r:ℝ):ℂ) := by push_cast; simpa using hz
  show (if z = -((-r:ℝ):ℂ) then pole else pt (((-r:ℝ):ℂ)*z/(((-r:ℝ):ℂ)+z))) = _
  rw [ite_eq_right h]
  congr 1
  have h1 : (r:ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : ((-r:ℝ):ℂ) + z ≠ 0 := by push_cast; intro h3; apply h1; linear_combination -h3
  unfold tm
  rw [div_eq_div_iff h2 h1]; push_cast; ring

variable {r : ℝ}

theorem ti_tm (hr : 0 < r) {z : ℂ} (hz : z ≠ r) : ti r (tm r z) = z := by
  have h1 : (r:ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : (r:ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h3 : (r:ℂ) + r*z/(r-z) = r*r/(r-z) := by field_simp; ring
  unfold ti tm
  rw [h3]; field_simp

theorem tm_ti (hr : 0 < r) {z : ℂ} (hz : z ≠ -r) : tm r (ti r z) = z := by
  have h1 : (r:ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
  have h2 : (r:ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h3 : (r:ℂ) - r*z/(r+z) = r*r/(r+z) := by field_simp; ring
  unfold ti tm
  rw [h3]; field_simp

theorem tm_ne (hr : 0 < r) {z : ℂ} (hz : z ≠ r) : tm r z ≠ -r := by
  have h1 : (r:ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : (r:ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  unfold tm
  rw [ne_eq, div_eq_iff h1]
  intro h; apply h2
  have : (r:ℂ)*r = 0 := by linear_combination h
  exact mul_self_eq_zero.1 this

theorem ti_ne (hr : 0 < r) {z : ℂ} (hz : z ≠ -r) : ti r z ≠ r := by
  have h1 : (r:ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
  have h2 : (r:ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  unfold ti
  rw [ne_eq, div_eq_iff h1]
  intro h; apply h2
  have : (r:ℂ)*r = 0 := by linear_combination -h
  exact mul_self_eq_zero.1 this

theorem tm_real (x : ℝ) : tm r x = ((r*x/(r-x) : ℝ) : ℂ) := by unfold tm; push_cast; ring
theorem ti_real (x : ℝ) : ti r x = ((r*x/(r+x) : ℝ) : ℂ) := by unfold ti; push_cast; ring

theorem tm_diff {z : ℂ} (hz : z ≠ r) : HasDerivAt (tm r) (r*r/(r-z)^2) z := by
  have h1 : (r:ℂ) - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h := ((hasDerivAt_id z).const_mul (r:ℂ)).div ((hasDerivAt_id z).const_sub (r:ℂ)) h1
  refine HasDerivAt.congr_deriv (f := _) h ?_
  simp only [id]; ring

theorem ti_diff {z : ℂ} (hz : z ≠ -r) : HasDerivAt (ti r) (r*r/(r+z)^2) z := by
  have h1 : (r:ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
  have h := ((hasDerivAt_id z).const_mul (r:ℂ)).div ((hasDerivAt_id z).const_add (r:ℂ)) h1
  refine HasDerivAt.congr_deriv (f := _) h ?_
  simp only [id]; ring

theorem tm_inj (hr : 0 < r) : InjOn (tm r) {z | z ≠ r} := fun z hz w hw h => by rw [← ti_tm hr hz, ← ti_tm hr hw, h]

theorem tm_im {z : ℂ} : (tm r z).im = r^2*z.im/normSq (r-z) := by
  unfold tm
  rw [div_im]
  simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

theorem ti_im {z : ℂ} : (ti r z).im = r^2*z.im/normSq (r+z) := by
  unfold ti
  rw [div_im]
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im]
  ring

theorem tm_H (hr : 0 < r) {z : ℂ} (hz : z ∈ QuantumZipper.H) : tm r z ∈ QuantumZipper.H := by
  show 0 < (tm r z).im
  rw [tm_im]
  have hz' : 0 < z.im := hz
  have : (r:ℂ) - z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; exact hz'.ne' this
  exact div_pos (by positivity) (normSq_pos.2 this)

theorem ti_H (hr : 0 < r) {z : ℂ} (hz : z ∈ QuantumZipper.H) : ti r z ∈ QuantumZipper.H := by
  show 0 < (ti r z).im
  rw [ti_im]
  have hz' : 0 < z.im := hz
  have : (r:ℂ) + z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; exact hz'.ne' this
  exact div_pos (by positivity) (normSq_pos.2 this)

theorem tm_far : Tendsto (tm r) (Bornology.cobounded ℂ) (𝓝 (-r:ℂ)) := by
  have h1 : Tendsto (fun z : ℂ => (r:ℂ) - z) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    have h := tendsto_affine_cobounded (𝕜 := ℂ) (α := -1) (β := r) (by norm_num)
    exact h.congr fun z => by ring
  have h2 : Tendsto (fun z : ℂ => -(r:ℂ) + r*r*((r:ℂ) - z)⁻¹) (Bornology.cobounded ℂ) (𝓝 (-r + r*r*0)) :=
    tendsto_const_nhds.add ((tendsto_inv₀_cobounded.comp h1).const_mul _)
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually (Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0:ℂ))))] with z hz
  have hz : (r:ℂ) - z ≠ 0 := hz
  unfold tm; field_simp; ring

/-! ### The landing -/

/-- The first landing beyond `r`. -/
structure Land (r : ℝ) (w : Word) (a : Stage) (τ : ℝ≥0) (x : ℝ) : Prop where
  pos : 0 < r
  reg : Reg w a
  life : a.life = ⊤
  time : 0 < τ
  place : a.η τ = x
  far : r < x
  first : ∀ s < τ, (a.η s).im = 0 → (a.η s).re < r

variable {w : Word} {a : Stage} {τ : ℝ≥0} {x : ℝ}

namespace Land

theorem all (L : Land r w a τ x) (t : ℝ≥0) : (t : ℝ≥0∞) ≤ a.life := by rw [L.life]; exact le_top

theorem record (L : Land r w a τ x) : NewRecord a .right τ := by
  refine ⟨by rw [L.place]; simp, ?_, fun s hs h0 => ?_⟩
  · rw [L.place]; simpa [Side.ray, Side.sign] using L.pos.trans L.far
  · have := L.first s hs h0
    rw [L.place]; simp only [Side.sign, ofReal_re, one_mul]; linarith [L.far]

theorem lmap (L : Land r w a τ x) : LandingMap .left (zipMap a τ) (N27_4Fin.zipArg a τ) a.η τ |x| := by
  have h := landing_map (e := .left) L.reg L.time (L.all τ) L.record
  rwa [L.place, ofReal_re] at h

theorem pastne (L : Land r w a τ x) {s : ℝ≥0} (hs : s ≤ τ) : a.η s ≠ r := by
  intro h
  rcases hs.lt_or_eq with h1 | h1
  · have := L.first s h1 (by rw [h]; simp)
    rw [h, ofReal_re] at this; exact lt_irrefl _ this
  · rw [h1, L.place] at h; exact L.far.ne' (ofReal_injective h)

theorem realcase (L : Land r w a τ x) (y : ℝ) : zipMap a τ y ∈ a.η '' Icc 0 τ ∨ (∃ v ≥ x, zipMap a τ y = (v:ℂ)) ∨
    ∃ v < (0:ℝ), zipMap a τ y = (v:ℂ) := by
  have hx : 0 < x := L.pos.trans L.far
  rcases lt_trichotomy y 0 with h | h | h
  · rcases L.lmap.base (-y) (by linarith) with h1 | ⟨v, hv, h1⟩
    · left; simpa [Side.sign] using h1
    · right; right
      exact ⟨-v, by linarith, by simpa [Side.sign] using h1⟩
  · left; exact ⟨τ, ⟨bot_le, le_rfl⟩, by rw [h, ofReal_zero, L.lmap.zero]⟩
  · rcases L.lmap.bank y h with h1 | ⟨v, hv, h1⟩
    · left; simpa [Side.sign] using h1
    · right; left
      exact ⟨v, by rwa [abs_of_pos hx] at hv, by simpa [Side.sign] using h1⟩

theorem ne (L : Land r w a τ x) {ζ : ℂ} (hζ : ζ ∈ Hbar) : zipMap a τ ζ ≠ r := by
  intro h
  rcases (show (0:ℝ) ≤ ζ.im from hζ).lt_or_eq with h1 | h1
  · have h2 : 0 < (zipMap a τ ζ).im := L.lmap.plate.up h1
    rw [h] at h2; simp at h2
  · have hζ' : ζ = ((ζ.re:ℝ):ℂ) := Complex.ext rfl (by rw [ofReal_im, h1])
    rw [hζ'] at h
    rcases L.realcase ζ.re with ⟨s, hs, h2⟩ | ⟨v, hv, h2⟩ | ⟨v, hv, h2⟩
    · exact L.pastne hs.2 (h2.trans h)
    · rw [h2] at h; have := ofReal_injective h; linarith [L.far]
    · rw [h2] at h; have := ofReal_injective h; linarith [L.pos]

/-- **After the landing all of the remaining domain lies in the window.** -/
theorem inside (L : Land r w a τ x) {U : Set ℂ} (hU : IsOpen U) (hs : IsSimplyConnected U)
    (hR : ∀ u v : ℝ, (u:ℂ) ∈ U → (v:ℂ) ∈ U → ∀ t ∈ Icc u v, (t:ℂ) ∈ U) (h0 : (0:ℂ) ∈ U) (hr : (-r:ℂ) ∈ U)
    (hp : ∀ s ≤ τ, tm r (a.η s) ∈ U) : ∀ ζ ∈ Hbar, tm r (zipMap a τ ζ) ∈ U := by
  have hP := L.lmap.plate
  have hr' : ((-r:ℝ):ℂ) ∈ U := by push_cast; exact hr
  have h0' : ((0:ℝ):ℂ) ∈ U := by simpa using h0
  have hx0 : 0 < x - r := by linarith [L.far]
  refine no_island hU hs ?_ ?_ ?_ ?_ ?_
  · intro ζ hζ
    exact (tm_diff (L.ne hζ)).continuousAt.comp_continuousWithinAt (hP.cont ζ hζ)
  · intro ζ hζ
    exact (tm_diff (L.ne (H_Hbar hζ))).differentiableAt.comp_differentiableWithinAt ζ (hP.hol ζ hζ)
  · intro ζ hζ ξ hξ h
    exact hP.inj hζ hξ (tm_inj L.pos (L.ne (H_Hbar hζ)) (L.ne (H_Hbar hξ)) h)
  · intro y
    rcases L.realcase y with ⟨s, hs, h2⟩ | ⟨v, hv, h2⟩ | ⟨v, hv, h2⟩
    · rw [← h2]; exact hp s hs.2
    · rw [h2, tm_real]
      have h3 := hp τ le_rfl
      rw [L.place, tm_real] at h3
      have hv0 : 0 < v - r := by linarith
      have e : ∀ q : ℝ, 0 < q - r → r*q/(r-q) = -r - r^2/(q-r) := fun q hq => by
        have h4 : r - q ≠ 0 := by linarith
        have h5 : q - r ≠ 0 := hq.ne'
        field_simp; ring
      refine hR _ _ h3 hr' _ ⟨?_, ?_⟩
      · rw [e x hx0, e v hv0]
        have : r^2/(v-r) ≤ r^2/(x-r) := div_le_div_of_nonneg_left (sq_nonneg r) hx0 (by linarith)
        linarith
      · rw [e v hv0]
        have : 0 ≤ r^2/(v-r) := by positivity
        linarith
    · rw [h2, tm_real]
      have h4 : 0 < r - v := by linarith [L.pos]
      refine hR _ _ hr' h0' _ ⟨?_, ?_⟩
      · rw [le_div_iff₀ h4]; nlinarith [L.pos, mul_pos L.pos L.pos]
      · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [L.pos]) h4.le
  · have h1 : Tendsto (zipMap a τ) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) (Bornology.cobounded ℂ) :=
      tendsto_norm_atTop_iff_cobounded.1 hP.far
    exact (tm_far.comp h1).eventually (hU.mem_nhds hr)

end Land

end IGBlueprint.Lib.N63_6Fin
