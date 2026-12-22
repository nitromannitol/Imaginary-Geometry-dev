import IGBlueprint.Lib.N2_5Stage
import IGBlueprint.Lib.N27_4HeldExit

/-!
# The held pocket at one cut of the incoming curve (node 27.4)

`PocketCut` is the list of facts about the held receiver and one cut of the incoming curve, stated
without any cap. `PocketCut.heldCut` turns it into a `HeldCut` for a compact observation set that the
incoming curve avoids up to the cut, at a contact of the two curves preceded by an excursion.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.N27_4HeldCut

open IGBlueprint.Lib

open N27_4LandingBank N27_4CapBoundary

local notation "HH" => QuantumZipper.H

/-- The facts about one cut of the incoming curve `b` at the time `t₀` in the pocket of the held
receiver `a`. The receiver is on the boundary of the pocket after the time `s₁`. -/
structure PocketCut (σ : ℝ) (Q : Stage) (P f : ℂ → ℂ) (a b : ℝ → ℂ) (X : ℝ → ℝ) (φ : ℝ → ℝ≥0)
    (s₁ t₀ : ℝ) : Prop where
  /-- The stage after the cut, with its force point at `σ = ±1`. -/
  sign : σ = 1 ∨ σ = -1
  gen : Q.generated
  cont : Continuous Q.W
  zero : Q.W 0 = 0
  life : Q.life = ⊤
  simple : SimpleStage Q
  hits : ∀ r : ℝ≥0, 0 < r → (Q.η r).im = 0 → 1 < σ * (Q.η r).re
  /-- The map of the closed half plane onto the closed pocket. -/
  P_cont : ContinuousOn P Hbar
  P_open : IsOpen (P '' HH)
  P_inj : InjOn P (HH ∪ Complex.ofReal '' {x | 1 < σ * x})
  P_past : ∀ x : ℝ, σ * x ≤ 1 → ∀ y ∈ HH, P x = f y → y ∈ b '' Ioc 0 t₀
  /-- Only the part of the forward bank seen on the trimmed receiver is parametrized by X. -/
  P_after : ∀ x : ℝ, 1 < σ * x → ∀ v ∈ Ioo (0 : ℝ) 1,
    P x = f (a v) → s₁ < v ∧ X v = x
  P_real : ∀ x : ℝ, P x ∉ P '' HH
  P_proper : Tendsto P (cocompact ℂ ⊓ 𝓟 Hbar) (cocompact ℂ)
  /-- The corridor chart. -/
  f_cont : ContinuousOn f HH
  f_inj : InjOn f HH
  /-- The receiver. -/
  s_nonneg : 0 ≤ s₁
  a_H : ∀ u ∈ Ioo (0 : ℝ) 1, a u ∈ HH
  a_cont : ContinuousOn a (Ioo 0 1)
  a_inj : InjOn a (Ioo 0 1)
  a_off : ∀ u ∈ Ioo (0 : ℝ) 1, f (a u) ∉ P '' HH
  X_cont : ContinuousOn X (Ioo s₁ 1)
  X_mono : StrictMonoOn (fun u => σ * X u) (Ioo s₁ 1)
  X_eq : ∀ u ∈ Ioo s₁ 1, f (a u) = P (X u)
  /-- The incoming curve. -/
  t_mem : t₀ ∈ Ico (0 : ℝ) 1
  b_H : ∀ u ∈ Ioo (0 : ℝ) 1, b u ∈ HH
  b_cont : ContinuousOn b (Ioo 0 1)
  φ_mono : StrictMonoOn φ (Ico t₀ 1)
  φ_cont : ContinuousOn φ (Ico t₀ 1)
  φ_zero : φ t₀ = 0
  φ_eq : ∀ u ∈ Ioo t₀ 1, f (b u) = P (Q.η (φ u))
  b_past : ∀ u ∈ Ioc (0 : ℝ) t₀, f (b u) ∉ P '' HH

namespace PocketCut

variable {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}

section

variable (h : PocketCut σ Q P f a b X φ s₁ t₀)
include h

theorem φ_pos {u : ℝ} (hu : u ∈ Ioo t₀ 1) : 0 < φ u := by
  have := h.φ_mono ⟨le_rfl, h.t_mem.2⟩ ⟨hu.1.le, hu.2⟩ hu.1
  rwa [h.φ_zero] at this

theorem η_mem (r : ℝ≥0) : Q.η r ∈ Hbar := h.gen.2.1 _ (by rw [h.life]; exact le_top)

/-- A contact with the receiver is a real position of the stage after the cut. -/
theorem im_eq_zero {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo t₀ 1) (he : a s = b u) :
    (Q.η (φ u)).im = 0 := by
  refine le_antisymm (not_lt.1 fun hpos => h.a_off s hs ?_) (h.η_mem _)
  exact ⟨Q.η (φ u), hpos, by rw [he, h.φ_eq u hu]⟩

theorem at_contact {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo t₀ 1)
    (he : a s = b u) : s ∈ Ioo s₁ 1 ∧ X s = (Q.η (φ u)).re := by
  have him := h.im_eq_zero hs hu he
  have hre : Q.η (φ u) = (((Q.η (φ u)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using him)
  have ha := h.P_after _ (h.hits _ (h.φ_pos hu) him) s hs
    (by rw [he, h.φ_eq u hu, ← hre])
  exact ⟨⟨ha.1, hs.2⟩, ha.2⟩

theorem s_mem {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo t₀ 1) (he : a s = b u) :
    s ∈ Ioo s₁ 1 := (h.at_contact hs hu he).1

/-- Only sufficiently close real returns are forced onto the observed receiver. -/
theorem near_receiver {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo t₀ 1)
    (he : a s = b u) :
    ∀ᶠ r in 𝓝[<] (φ u), (Q.η r).im = 0 → ∃ v ∈ Ioo (0 : ℝ) 1, P (Q.η r) = f (a v) := by
  obtain ⟨hs', hx⟩ := h.at_contact hs hu he
  obtain ⟨l, hsl, hls⟩ := exists_between hs'.1
  obtain ⟨d, hsd, hd⟩ := exists_between hs'.2
  have hld : l ≤ d := (hls.trans hsd).le
  have hsub : Icc l d ⊆ Ioo s₁ 1 := fun _ hv => ⟨hsl.trans_le hv.1, hv.2.trans_lt hd⟩
  have hl' := h.X_mono (hsub (left_mem_Icc.2 hld)) hs' hls
  have hd' := h.X_mono hs' (hsub (right_mem_Icc.2 hld)) hsd
  change σ * X l < σ * X s at hl'
  change σ * X s < σ * X d at hd'
  rw [hx] at hl' hd'
  have hc : Continuous (fun r => σ * (Q.η r).re) :=
    continuous_const.mul (Complex.continuous_re.comp (N2_5.continuous_eta_of_generated h.gen))
  have ht : Tendsto (fun r => σ * (Q.η r).re) (𝓝[<] (φ u)) (𝓝 (σ * (Q.η (φ u)).re)) :=
    hc.continuousAt.continuousWithinAt
  filter_upwards [ht (Ioo_mem_nhds hl' hd')] with r hr
  intro hi
  obtain ⟨v, hv, hvx⟩ := intermediate_value_Icc hld
    (show ContinuousOn (fun v => σ * X v) (Icc l d) from continuousOn_const.mul (h.X_cont.mono hsub))
    (show σ * (Q.η r).re ∈ Icc (σ * X l) (σ * X d) from ⟨hr.1.le, hr.2.le⟩)
  have hn : σ ≠ 0 := by rcases h.sign with hσ | hσ <;> rw [hσ] <;> norm_num
  have hxr : X v = (Q.η r).re := mul_left_cancel₀ hn hvx
  have hvr : (X v : ℂ) = Q.η r := Complex.ext (by simp [hxr]) (by simp [hi])
  exact ⟨v, ⟨h.s_nonneg.trans_lt (hsub hv).1, (hsub hv).2⟩, by rw [h.X_eq v (hsub hv), hvr]⟩

theorem heldCut {K S : Set ℂ} (hbank : ∀ x : ℝ, 1 < σ * x → P x ∈ S)
     (hK : IsCompact K) (hKH : K ⊆ HH)
    (hpast : ∀ u ∈ Ioc (0 : ℝ) t₀, b u ∉ K) {s₀ t₁ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Ioo t₀ 1) (hland : a s₀ = b t₁) (hmem : b t₁ ∈ K)
    (hgap : ∃ t ∈ Ico t₀ t₁, ∀ u ∈ Ioo t t₁, b u ∉ a '' Ioo 0 1) :
    HeldCut σ Q P f K S a b X φ s₀ t₀ t₁ := by
  have hs := h.s_mem hs₀ ht₁ hland
  have hsub : Ico s₀ 1 ⊆ Ioo s₁ 1 := fun u hu => ⟨hs.1.trans_le hu.1, hu.2⟩
  refine
    { sign := h.sign, gen := h.gen, cont := h.cont, zero := h.zero, life := h.life
      simple := h.simple, hits := h.hits, P_cont := h.P_cont, P_open := h.P_open, P_inj := h.P_inj
      P_off := ?_, P_bank := hbank, P_real := h.P_real, P_proper := h.P_proper, K_cpt := hK
      K_sub := hKH, f_cont := h.f_cont, f_inj := h.f_inj, s_mem := hs₀, a_H := h.a_H
      a_cont := h.a_cont, X_cont := h.X_cont.mono hsub, X_mono := h.X_mono.mono hsub
      X_eq := fun u hu => h.X_eq u (hsub hu), t_mem := ⟨h.t_mem.1, ht₁.1, ht₁.2⟩, b_H := h.b_H
      b_cont := h.b_cont, φ_mono := h.φ_mono, φ_cont := h.φ_cont, φ_zero := h.φ_zero
      φ_eq := h.φ_eq, b_past := h.b_past, land := hland, land_mem := hmem
      land_real := h.im_eq_zero hs₀ ht₁ hland, land_gap := ?_ }
  · rintro x hx ⟨y, hy, he⟩
    obtain ⟨u, hu, rfl⟩ := h.P_past x hx y (hKH hy) he.symm
    exact hpast u hu hy
  · obtain ⟨t, ht, hfree⟩ := hgap
    have ht1 : t₁ ∈ Ico t₀ 1 := ⟨ht₁.1.le, ht₁.2⟩
    have htI : t ∈ Ico t₀ 1 := ⟨ht.1, ht.2.trans ht₁.2⟩
    obtain ⟨l, hl, hclose⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (h.φ_pos ht₁)).1
      (h.near_receiver hs₀ ht₁ hland)
    refine ⟨max (φ t) l, max_lt (h.φ_mono htI ht1 ht.2) hl, fun r hr him => ?_⟩
    obtain ⟨hsr, hlr⟩ := max_lt_iff.mp hr.1
    have hnear : ∃ v ∈ Ioo (0 : ℝ) 1, P (Q.η r) = f (a v) := hclose ⟨hlr, hr.2⟩ him
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc ht.2.le
      (h.φ_cont.mono fun u hu => ⟨ht.1.trans hu.1, hu.2.trans_lt ht₁.2⟩) ⟨hsr.le, hr.2.le⟩
    have hu1 : t < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact lt_irrefl _ hsr)
    have hu2 : u < t₁ := lt_of_le_of_ne hu.2 (by rintro rfl; exact lt_irrefl _ hr.2)
    obtain ⟨v, hv, hev⟩ := hnear
    have hu' : u ∈ Ioo t₀ 1 := ⟨ht.1.trans_lt hu1, hu2.trans ht₁.2⟩
    exact hfree u ⟨hu1, hu2⟩ ⟨v, hv, h.f_inj (h.a_H v hv)
      (h.b_H u ⟨h.t_mem.1.trans_lt hu'.1, hu'.2⟩) (hev.symm.trans (h.φ_eq u hu').symm)⟩

/-- Positions of the stage in the open half plane up to `φ t₁` are points of the incoming curve. -/
theorem exists_incoming {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ 1) {r : ℝ≥0} (hr : r ≤ φ t₁) (hH : Q.η r ∈ HH) :
    ∃ u ∈ Ioc t₀ t₁, f (b u) = P (Q.η r) := by
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc ht₁.1.le
    (h.φ_cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt ht₁.2⟩)
    (show r ∈ Icc (φ t₀) (φ t₁) by rw [h.φ_zero]; exact ⟨zero_le, hr⟩)
  have hu0 : t₀ < u := by
    refine lt_of_le_of_ne hu.1 ?_
    rintro rfl
    rw [h.φ_zero, h.gen.1.1] at hH
    exact lt_irrefl (0 : ℝ) hH
  exact ⟨u, ⟨hu0, hu.2⟩, h.φ_eq u ⟨hu0, hu.2.trans_lt ht₁.2⟩⟩

/-- Points of the incoming curve in the pocket are positions of the stage after the cut. -/
theorem exists_position {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ 1) {u : ℝ} (hu : u ∈ Ioc 0 t₁)
    (hmem : f (b u) ∈ P '' HH) : ∃ r ≤ φ t₁, Q.η r ∈ HH ∧ f (b u) = P (Q.η r) := by
  have hu0 : t₀ < u := not_le.1 fun hle => h.b_past u ⟨hu.1, hle⟩ hmem
  have hu1 : u ∈ Ioo t₀ 1 := ⟨hu0, hu.2.trans_lt ht₁.2⟩
  have he := h.φ_eq u hu1
  refine ⟨φ u, h.φ_mono.monotoneOn ⟨hu0.le, hu1.2⟩ ⟨ht₁.1.le, ht₁.2⟩ hu.2, ?_, he⟩
  by_contra hn
  have him : (Q.η (φ u)).im = 0 := le_antisymm (not_lt.1 hn) (h.η_mem _)
  have hre : Q.η (φ u) = (((Q.η (φ u)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
  rw [he, hre] at hmem
  exact h.P_real _ hmem

/-- The pocket map has bounded fibers over compact sets. -/
theorem isBounded_preimage {A : Set ℂ} (hA : IsCompact A) : Bornology.IsBounded (Hbar ∩ P ⁻¹' A) := by
  obtain ⟨B, hB, C, hC, hBC⟩ := mem_inf_iff_superset.1 (h.P_proper hA.compl_mem_cocompact)
  obtain ⟨D, hD, hDB⟩ := mem_cocompact.1 hB
  refine hD.isBounded.subset fun z hz => ?_
  by_contra hn
  exact hBC ⟨hDB hn, mem_principal.1 hC hz.1⟩ hz.2

end

end PocketCut

end IGBlueprint.N27_4HeldCut
