import IGBlueprint.Lib.N4_1ChainPair

/-!
# The comparison maps along a growing chain of hulls

For the image chain (`N4_1Chain`). `Chain` collects a continuously growing family of hulls `K t ⊆ C` with driver `W`
in the first picture of a `Duo`, whose images `ψ(K t)` are hulls, and the uniform constants of `Duo.frame`.

* `Chain.close`: the comparison maps `F t = rf ψ (K t)` depend continuously on `t`, uniformly on rectangles of a fixed
  size, and so do all their derivatives (`Chain.closeD`);
* `Chain.grow'`: the images `ψ(K t)` grow continuously with driver `U t = F t (W t)`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open InteractingSLE.Aux10 (rect isOpen_rect convex_rect conj_mem_rect re_mem_rect rect_mono exists_near_of_mem_rect)
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain

theorem mapOut_comp {K M : Set ℂ} (hK : IsHPHull K) (hM : IsHPHull M) (hKM : K ⊆ M) :
    IsHPHull (mapOut K '' (M \ K)) ∧ ∀ z ∈ H \ M, mapOut K z ∈ H \ mapOut K '' (M \ K) ∧
      mapOut M z = mapOut (mapOut K '' (M \ K)) (mapOut K z) := by
  have hg := isMapOut_mapOut hK
  have hL : IsHPHull (mapOut K '' (M \ K)) := hg.isHPHull_image hK hM hKM
  have hcomp : IsMapOut M (mapOut (mapOut K '' (M \ K)) ∘ mapOut K) :=
    hg.comp hK hM hKM (isMapOut_mapOut hL)
  refine ⟨hL, fun z hz => ?_⟩
  have hzK : z ∈ H \ K := ⟨hz.1, fun h => hz.2 (hKM h)⟩
  refine ⟨⟨mapOut_mem hK hzK, ?_⟩, (isMapOut_mapOut hM).eqOn hM hcomp hz⟩
  rintro ⟨w, hw, hwz⟩
  have : w = z := hg.1.2.injOn ⟨hM.1 hw.1, hw.2⟩ hzK hwz
  exact hz.2 (this ▸ hw.1)

/-- A mapping-out function moves points by at most `13` radii. -/
theorem norm_mapOut_sub_le' {K : Set ℂ} (hK : IsHPHull K) {x r : ℝ} (hr : 0 < r)
    (hKr : K ⊆ closedBall (x : ℂ) r) {z : ℂ} (hz : z ∈ H \ K) : ‖mapOut K z - z‖ ≤ 13 * r := by
  have hg := isMapOut_mapOut hK
  rcases le_or_gt (4 * r) ‖z - x‖ with h | h
  · exact (hg.norm_sub_le_of_four_mul_le hK hr hKr hz.1 h).trans (by linarith)
  · have h1 := hg.norm_sub_center_le hK hr hKr hz
    calc ‖mapOut K z - z‖ ≤ ‖mapOut K z - x‖ + ‖(x : ℂ) - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 13 * r := by rw [norm_sub_rev (x : ℂ) z]; linarith

theorem unif {f : ℝ → ℝ} {S : ℝ} (hf : ContinuousOn f (Icc 0 S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, |t - s| ≤ δ → |f t - f s| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  exact ⟨δ, hδ, fun s hs t ht hst => by
    have := h t ht s hs (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this⟩

theorem rect_shift {a b a' b' σ σ' : ℝ} (ha : |a' - a| ≤ σ' - σ) (hb : |b' - b| ≤ σ' - σ) :
    rect a b σ ⊆ rect a' b' σ' := by
  rintro w ⟨h1, h2, h3⟩
  rw [abs_le] at ha hb
  exact ⟨by linarith [ha.2], by linarith [hb.1], by linarith [ha.1, ha.2]⟩

theorem rect_near {a b σ σ' : ℝ} {w u : ℂ} (hw : w ∈ rect a b σ) (h : ‖u - w‖ ≤ σ' - σ) : u ∈ rect a b σ' := by
  obtain ⟨h1, h2, h3⟩ := hw
  have h4 := (Complex.abs_re_le_norm (u - w)).trans h
  have h5 := (Complex.abs_im_le_norm (u - w)).trans h
  rw [Complex.sub_re, abs_le] at h4
  rw [Complex.sub_im] at h5
  refine ⟨by linarith [h4.1], by linarith [h4.2], ?_⟩
  have := abs_sub_abs_le_abs_sub u.im w.im
  linarith

/-- A growing chain in the first picture of a `Duo`, with the uniform constants of the comparison maps. -/
structure Chain (Ω C : Set ℂ) (p L R q : ℝ) (Ω' C' : Set ℂ) (p' L' R' q' : ℝ) (ψ φ : ℂ → ℂ)
    (K : ℝ → Set ℂ) (W : ℝ → ℝ) (S ρ M κ : ℝ) : Prop where
  duo : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ
  nonneg : 0 ≤ S
  grow : IsContinuouslyGrowing K W S
  sub : ∀ t ∈ Icc 0 S, K t ⊆ C
  img : ∀ t ∈ Icc 0 S, IsHPHull (ψ '' K t)
  drv : ∀ t ∈ Icc 0 S, W t ∈ Icc (bv (K t) L) (bv (K t) R)
  endL : ContinuousOn (fun t => bv (K t) L) (Icc 0 S)
  endR : ContinuousOn (fun t => bv (K t) R) (Icc 0 S)
  ρpos : 0 < ρ
  Mpos : 0 < M
  κpos : 0 < κ
  frame : ∀ K, IsHPHull K → K ⊆ C → IsHPHull (ψ '' K) → Refl (rf ψ K) (bv K L) (bv K R) ρ M ∧
      (∀ w ∈ rect (bv K L) (bv K R) ρ, 0 < w.im → inv K w ∈ Ω) ∧
      rf ψ K (bv K L) = bv (ψ '' K) L' ∧ rf ψ K (bv K R) = bv (ψ '' K) R' ∧
      ∀ x ∈ Icc (bv K L) (bv K R), κ ≤ (deriv (rf ψ K) x).re

namespace Chain

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ} {K : ℝ → Set ℂ} {W : ℝ → ℝ} {S ρ M κ : ℝ}

/-- The rectangle of size `σ` at time `t`. -/
abbrev P (K : ℝ → Set ℂ) (L R : ℝ) (t σ : ℝ) : Set ℂ := rect (bv (K t) L) (bv (K t) R) σ

theorem refl (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Refl (rf ψ (K t)) (bv (K t) L) (bv (K t) R) ρ M :=
  (h.frame (K t) (h.grow.isHPHull t ht) (h.sub t ht) (h.img t ht)).1

theorem memΩ (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {t : ℝ} (ht : t ∈ Icc 0 S) {w : ℂ}
    (hw : w ∈ P K L R t ρ) (h0 : 0 < w.im) : inv (K t) w ∈ Ω :=
  (h.frame (K t) (h.grow.isHPHull t ht) (h.sub t ht) (h.img t ht)).2.1 w hw h0

theorem W_mem (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {t σ : ℝ} (ht : t ∈ Icc 0 S)
    (hσ : 0 < σ) : (W t : ℂ) ∈ P K L R t σ :=
  ball_subset_rect (h.drv t ht) (mem_ball_self hσ)

/-- The Lipschitz constant. -/
abbrev Λ (ρ M : ℝ) : ℝ := M / (ρ / 4)

theorem Λpos (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) : 0 < Λ ρ M :=
  div_pos h.Mpos (by linarith [h.ρpos])

theorem lip (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {t : ℝ} (ht : t ∈ Icc 0 S) {u v : ℂ}
    (hu : u ∈ P K L R t (ρ / 2)) (hv : v ∈ P K L R t (ρ / 2)) :
    ‖rf ψ (K t) v - rf ψ (K t) u‖ ≤ Λ ρ M * ‖v - u‖ := by
  have hR := h.refl ht
  have hsub : P K L R t (ρ / 2) ⊆ P K L R t ρ := rect_mono (by linarith [h.ρpos])
  refine (convex_rect _ _ _).norm_image_sub_le_of_norm_deriv_le (fun w hw => ?_) (fun w hw => ?_) hu hv
  · exact hR.diff.differentiableAt ((isOpen_rect _ _ _).mem_nhds (hsub hw))
  · have := hR.norm_iteratedDeriv_le 1 hw
    rw [iteratedDeriv_one] at this
    simpa using this

theorem inc_eq (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 S) : inc (fun t => ψ '' K t) s t = rf ψ (K s) '' inc K s t := by
  have hKs := h.grow.isHPHull s hs
  have hKt := h.grow.isHPHull t ht
  have hΩ : ∀ u ∈ Icc 0 S, K u ⊆ Ω := fun u hu => (h.sub u hu).trans h.duo.A.sub
  have hdiff : ψ '' K t \ ψ '' K s = ψ '' (K t \ K s) := by
    ext v
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hv⟩
      exact ⟨z, ⟨hz, fun hzs => hv ⟨z, hzs, rfl⟩⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      rintro ⟨u, hu, huz⟩
      exact hzs (h.duo.injOn (hΩ s hs hu) (hΩ t ht hz) huz ▸ hu)
  simp only [inc, hdiff, Set.image_image]
  exact image_congr fun z hz => (rf_mapOut ψ hKs ⟨hKt.1 hz.1, hz.2⟩).symm

/-- The composition identity of two comparison maps. -/
theorem comp_eq (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 S) (hst : s ≤ t) {y : ℂ} (hy : y ∈ P K L R s ρ) (h0 : 0 < y.im) (hyL : y ∉ inc K s t) :
    rf ψ (K s) y ∈ H \ inc (fun t => ψ '' K t) s t ∧
      rf ψ (K t) (mapOut (inc K s t) y) = mapOut (inc (fun t => ψ '' K t) s t) (rf ψ (K s) y) := by
  have hKs := h.grow.isHPHull s hs
  have hKt := h.grow.isHPHull t ht
  have hmono := h.grow.mono s hs t ht hst
  obtain ⟨hzs, hzy⟩ := inv_spec hKs h0
  have hzΩ := h.memΩ hs hy h0
  set z := inv (K s) y with hz
  have hzt : z ∉ K t := fun hzt => hyL ⟨z, ⟨hzt, hzs.2⟩, hzy⟩
  have h1 := (mapOut_comp hKs hKt hmono).2 z ⟨hzs.1, hzt⟩
  have h2 := (mapOut_comp (h.img s hs) (h.img t ht) (image_mono hmono)).2 (ψ z)
    (h.duo.mem_diff (h.sub t ht) hzΩ ⟨hzs.1, hzt⟩)
  have e : rf ψ (K s) y = mapOut (ψ '' K s) (ψ z) := by rw [← hzy]; exact rf_mapOut ψ hKs hzs
  refine ⟨by rw [e]; exact h2.1, ?_⟩
  have h3 : mapOut (inc K s t) y = mapOut (K t) z := by rw [h1.2, hzy]; rfl
  rw [h3, rf_mapOut ψ hKt ⟨hzs.1, hzt⟩, h2.2, e]
  rfl

theorem U_ofReal (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    (((rf ψ (K t) (W t)).re : ℝ) : ℂ) = rf ψ (K t) (W t) :=
  Complex.ext (by simp) (by simp [(h.refl ht).real _ (h.W_mem ht h.ρpos)])

/-- Small increments have small images. -/
theorem inc_sub (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {s t ε : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 S) (hε : ε < ρ / 2) (hL : inc K s t ⊆ closedBall (W s : ℂ) ε) :
    inc (fun t => ψ '' K t) s t ⊆ closedBall (((rf ψ (K s) (W s)).re : ℝ) : ℂ) (Λ ρ M * ε) := by
  rw [h.inc_eq hs ht, h.U_ofReal hs]
  rintro _ ⟨w, hw, rfl⟩
  have hwε := hL hw
  have hwP : w ∈ P K L R s (ρ / 2) := ball_subset_rect (h.drv s hs) (closedBall_subset_ball hε hwε)
  rw [mem_closedBall, dist_eq_norm] at hwε ⊢
  exact (h.lip hs (h.W_mem hs (by linarith [h.ρpos])) hwP).trans (mul_le_mul_of_nonneg_left hwε h.Λpos.le)

/-- The one-step estimate behind the continuity in time. -/
theorem step (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {s t ε : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 S) (hst : s ≤ t) (hε : 0 < ε) (hερ : ε ≤ ρ / 120)
    (hL : inc K s t ⊆ closedBall (W s : ℂ) ε) {w : ℂ} (hws : w ∈ P K L R s (3 * ρ / 8))
    (hwt : w ∈ P K L R t (3 * ρ / 8)) : ‖rf ψ (K t) w - rf ψ (K s) w‖ ≤ 30 * Λ ρ M * ε := by
  have hρ := h.ρpos
  have hΛ := h.Λpos
  have key : ∀ w : ℂ, w ∈ P K L R s (3 * ρ / 8) → w ∈ P K L R t (3 * ρ / 8) → 0 ≤ w.im →
      ‖rf ψ (K t) w - rf ψ (K s) w‖ ≤ 30 * Λ ρ M * ε := by
    intro w hws hwt h0
    set y : ℂ := w + ((2 * ε : ℝ) : ℂ) * I with hy
    have hyw : ‖y - w‖ = 2 * ε := by
      rw [hy, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have hyi : 2 * ε ≤ y.im := by
      have : y.im = w.im + 2 * ε := by simp [hy]
      linarith
    have hys : y ∈ P K L R s (ρ / 2) := rect_near hws (by rw [hyw]; linarith)
    have hyt : y ∈ P K L R t (ρ / 2) := rect_near hwt (by rw [hyw]; linarith)
    have hyL : y ∉ inc K s t := fun hyL => by
      have h1 := hL hyL
      rw [mem_closedBall, dist_eq_norm] at h1
      have h2 := (Complex.abs_im_le_norm (y - W s)).trans h1
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos (by linarith)] at h2
      linarith
    have hIh : IsHPHull (inc K s t) := h.grow.isHPHull_inc hs ht hst
    have hBh : IsHPHull (inc (fun t => ψ '' K t) s t) :=
      (mapOut_comp (h.img s hs) (h.img t ht) (image_mono (h.grow.mono s hs t ht hst))).1
    obtain ⟨hm, he⟩ := h.comp_eq hs ht hst (rect_mono (by linarith) hys) (by linarith) hyL
    have h1 := norm_mapOut_sub_le' hIh hε hL ⟨show 0 < y.im by linarith, hyL⟩
    have hgy : mapOut (inc K s t) y ∈ P K L R t (ρ / 2) := by
      refine rect_near hwt ?_
      calc ‖mapOut (inc K s t) y - w‖ ≤ ‖mapOut (inc K s t) y - y‖ + ‖y - w‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ρ / 2 - 3 * ρ / 8 := by rw [hyw]; linarith
    have h2 := h.lip ht hgy hyt
    have h3 := norm_mapOut_sub_le' hBh (mul_pos hΛ hε) (h.inc_sub hs ht (by linarith) hL) hm
    rw [← he] at h3
    have h4 := h.lip ht hyt (rect_mono (by linarith) hwt : w ∈ P K L R t (ρ / 2))
    have h5 := h.lip hs (rect_mono (by linarith) hws : w ∈ P K L R s (ρ / 2)) hys
    rw [norm_sub_rev w y, hyw] at h4
    rw [hyw] at h5
    rw [norm_sub_rev y] at h2
    have h2' : ‖rf ψ (K t) y - rf ψ (K t) (mapOut (inc K s t) y)‖ ≤ Λ ρ M * (13 * ε) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 hΛ.le)
    have e : rf ψ (K t) w - rf ψ (K s) w = (rf ψ (K t) w - rf ψ (K t) y) +
        (rf ψ (K t) y - rf ψ (K t) (mapOut (inc K s t) y)) +
          (rf ψ (K t) (mapOut (inc K s t) y) - rf ψ (K s) y) + (rf ψ (K s) y - rf ψ (K s) w) := by ring
    rw [e]
    calc _ ≤ ‖rf ψ (K t) w - rf ψ (K t) y‖ + ‖rf ψ (K t) y - rf ψ (K t) (mapOut (inc K s t) y)‖ +
          ‖rf ψ (K t) (mapOut (inc K s t) y) - rf ψ (K s) y‖ + ‖rf ψ (K s) y - rf ψ (K s) w‖ :=
          norm_add₄_le
      _ ≤ Λ ρ M * (2 * ε) + Λ ρ M * (13 * ε) + 13 * (Λ ρ M * ε) + Λ ρ M * (2 * ε) := by gcongr
      _ = 30 * Λ ρ M * ε := by ring
  rcases le_or_gt 0 w.im with h0 | h0
  · exact key w hws hwt h0
  · have h1 := key (conj w) (conj_mem_rect hws) (conj_mem_rect hwt) (by simpa using h0.le)
    rw [(h.refl ht).symm w (rect_mono (by linarith) hwt), (h.refl hs).symm w (rect_mono (by linarith) hws),
      ← map_sub, Complex.norm_conj] at h1
    exact h1

/-- **The comparison maps are uniformly continuous in time.** -/
theorem close (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, |t - s| ≤ δ → P K L R s (ρ / 4) ⊆ P K L R t (3 * ρ / 8) ∧
      ∀ w ∈ P K L R s (ρ / 4), ‖rf ψ (K t) w - rf ψ (K s) w‖ ≤ ε := by
  have hρ := h.ρpos
  have hΛ := h.Λpos
  set e : ℝ := min (ρ / 120) (ε / (30 * Λ ρ M)) with he
  have hepos : 0 < e := lt_min (by positivity) (by positivity)
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.grow.growth e hepos
  obtain ⟨δ₂, hδ₂, h₂⟩ := unif h.endL (show 0 < ρ / 8 by positivity)
  obtain ⟨δ₃, hδ₃, h₃⟩ := unif h.endR (show 0 < ρ / 8 by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun s hs t ht hst => ?_⟩
  have hd₁ : |t - s| ≤ δ₁ := hst.trans (min_le_left _ _)
  have hd₂ : |t - s| ≤ δ₂ := hst.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ : |t - s| ≤ δ₃ := hst.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub : P K L R s (ρ / 4) ⊆ P K L R t (3 * ρ / 8) :=
    rect_shift ((h₂ s hs t ht hd₂).trans (by linarith)) ((h₃ s hs t ht hd₃).trans (by linarith))
  refine ⟨hsub, fun w hw => ?_⟩
  have hb : 30 * Λ ρ M * e ≤ ε := by
    have h1 : e ≤ ε / (30 * Λ ρ M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hws : w ∈ P K L R s (3 * ρ / 8) := rect_mono (by linarith) hw
  rcases le_total s t with hle | hle
  · rw [abs_of_nonneg (by linarith)] at hd₁
    exact (h.step hs ht hle hepos (min_le_left _ _) (h₁ s hs t ht hle hd₁) hws (hsub hw)).trans hb
  · rw [abs_of_nonpos (by linarith)] at hd₁
    rw [norm_sub_rev]
    exact (h.step ht hs hle hepos (min_le_left _ _) (h₁ t ht s hs hle (by linarith)) (hsub hw) hws).trans hb

end Chain

end IGBlueprint.Lib.N4_1Chain
