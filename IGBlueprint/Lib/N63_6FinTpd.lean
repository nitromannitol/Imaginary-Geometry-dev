import IGBlueprint.Lib.N63_6FinTpc
import IGBlueprint.Lib.N63_6FinSlt

/-!
# Node 63.6: common charts of two slits with the same curve in a window

`Duo.charts`: symmetric charts `φ` and `h` of the unit disk with `f ∘ φ = G ∘ t` and `f' ∘ h = G' ∘ t` on the closed upper half; both fix
`0` (one corner), both have the other corner over one real point `c < 0`, and they cover everything which is mapped to the observed part.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc)

theorem real_of {z : ℂ} (h : z.im = 0) : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h])

/-- What is known about common charts. -/
structure Chs (G G' f f' : ℂ → ℂ) (U U' : Set ℂ) (w w' ρ : ℝ) (φ h t : ℂ → ℂ) : Prop where
  sym : N5_2Fin.Sym 1 φ
  sym' : N5_2Fin.Sym 1 h
  cont : ContinuousOn t Up
  hol : DifferentiableOn ℂ t (halfDisk 1)
  inj : InjOn t (halfDisk 1)
  mem : ∀ u ∈ Up, t u ∈ ball (0:ℂ) 2 ∧ 0 ≤ (t u).im
  up : ∀ u ∈ halfDisk 1, t u ∈ halfDisk 2
  val : ∀ u ∈ Up, φ u ∈ Hc ∧ G (t u) = f (φ u)
  val' : ∀ u ∈ Up, h u ∈ Hc ∧ G' (t u) = f' (h u)
  port : ∃ c ∈ Ioo (-1:ℝ) 0, φ c = (-w:ℝ) ∧ h c = (-w':ℝ)
  cover : ∃ s ∈ Ioo (0:ℝ) 1, (∀ v ∈ Hc, f v ∈ G '' hd ρ → ∃ u ∈ hd s, v = φ u) ∧ ∀ v ∈ Hc, f' v ∈ G' '' hd ρ → ∃ u ∈ hd s, v = h u

namespace Duo

variable {G G' f f' : ℂ → ℂ} {U U' T T' Z : Set ℂ} {x x' w w' ρ r : ℝ} (D : Duo G G' f f' U U' T T' Z x x' w w' ρ r)
include D

/-- The landing point has one place in the window. -/
theorem land : ∃ t₀ : ℝ, (t₀:ℂ) ∈ Z ∧ G t₀ = x ∧ G' t₀ = x' := by
  have h1 := D.S.tx
  rw [D.hT] at h1
  obtain ⟨q, hq, e⟩ := h1
  have hqb := hd_two D.hρ (D.hZ hq)
  have hq0 := D.W.im_zero hqb (by rw [e]; exact ofReal_im x)
  have h2 : G' q ∈ T' := by rw [D.hT']; exact ⟨q, hq, rfl⟩
  have h3 := D.W'.re q hqb hq0
  have h4 := D.S'.tr _ h2 h3
  refine ⟨q.re, ?_, ?_, ?_⟩
  · rw [← real_of hq0]; exact hq
  · rw [← real_of hq0]; exact e
  · rw [← real_of hq0]; exact h4

/-- **Compact parts are covered by a smaller half-disk.** -/
theorem cover_a {φ : ℂ → ℂ} (hφ : BijOn φ (ball 0 1) (Qd f G r)) (hS : N5_2Fin.Sym 1 φ) {ρ₂ : ℝ} (h2 : ρ₂ < r) :
    ∃ s ∈ Ioo (0:ℝ) 1, ∀ v ∈ Hc, f v ∈ G '' hd ρ₂ → ∃ u ∈ hd s, v = φ u := by
  have hHc : IsClosed Hc := isClosed_le continuous_const continuous_im
  have hc2 : hd ρ₂ ⊆ ball (0:ℂ) 2 := hd_two (h2.trans D.h2)
  have hcp : IsCompact (G '' hd ρ₂) := D.W.cpt (hd_compact ρ₂) hc2
  set K : Set ℂ := {v | v ∈ Hc ∧ f v ∈ G '' hd ρ₂}
  have hKc : IsCompact K := isCompact_of_isClosed_isBounded
    (D.S.cont.preimage_isClosed_of_isClosed hHc hcp.isClosed) (f_proper D.S hcp.isBounded)
  have hKQ : K ⊆ Qd f G r := fun v hv => by
    rw [mem_qd, fold_eq hv.1]
    exact image_mono (fun _ hu => mem_ball_zero_iff.2 (hu.2.trans_lt h2)) hv.2
  set e := QuantumZipper.CA.univalentOPH isOpen_ball hS.diff hS.inj
  have hec : ContinuousOn e.symm (φ '' ball 0 1) :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball hS.diff hS.inj).continuousOn
  have hK1 : IsCompact (e.symm '' K) := hKc.image_of_continuousOn (hec.mono fun v hv => hφ.surjOn (hKQ hv))
  have heb : ∀ v ∈ K, e.symm v ∈ ball (0:ℂ) 1 ∧ φ (e.symm v) = v := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := hφ.surjOn (hKQ hv)
    rw [show e.symm (φ u) = u from QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hS.diff hS.inj hu]
    exact ⟨hu, rfl⟩
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ u ∈ e.symm '' K, ‖u‖ ≤ s := by
    rcases (e.symm '' K).eq_empty_or_nonempty with h | h
    · exact ⟨1/2, by norm_num, by norm_num, fun u hu => by rw [h] at hu; exact absurd hu (notMem_empty _)⟩
    · obtain ⟨m, hm, hmm⟩ := hK1.exists_isMaxOn h continuous_norm.continuousOn
      have h3 : ‖m‖ < 1 := by obtain ⟨v, hv, rfl⟩ := hm; exact mem_ball_zero_iff.1 (heb v hv).1
      exact ⟨max ‖m‖ (1/2), lt_max_of_lt_right (by norm_num), max_lt h3 (by norm_num), fun u hu => (hmm hu).trans (le_max_left _ _)⟩
  refine ⟨s, ⟨hs0, hs1⟩, fun v hv hf => ?_⟩
  obtain ⟨h3, h4⟩ := heb v ⟨hv, hf⟩
  exact ⟨_, ⟨im_of hS h3 (by rw [h4]; exact hv), hs _ ⟨v, ⟨hv, hf⟩, rfl⟩⟩, h4.symm⟩

/-- **Common charts of the two slits.** -/
theorem charts : ∃ φ h t : ℂ → ℂ, Chs G G' f f' U U' w w' ρ φ h t := by
  obtain ⟨φ, hφ, hS⟩ := exists_phi D.W D.S D.h0 D.h1 D.h2 D.tsub
  obtain ⟨e, e1, e2, e3, e4, e5, e6⟩ := D.exists_ext hφ hS
  obtain ⟨h, h1, h2⟩ := refl_sym e1 e2 e3 e4 e5
  set t := D.tt φ D.W
  obtain ⟨t₀, htZ, ht1, ht2⟩ := D.land
  have hb0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have u0 : (0:ℂ) ∈ Up := ⟨hb0, by simp⟩
  have htb : (t₀:ℂ) ∈ ball (0:ℂ) 2 := hd_two D.hρ (D.hZ htZ)
  have hreal : ∀ {y : ℝ}, |y| < 1 → (y:ℂ) ∈ Up := fun {y} hy => ⟨by rw [mem_ball_zero_iff, norm_real]; exact hy, by simp⟩
  -- the two corners
  have hcorner : ∀ u ∈ Up, f (φ u) = x → t u = t₀ := fun u hu he => by
    obtain ⟨a1, -, a3⟩ := D.tt_spec hφ hS hu
    exact D.W.inj (ball_subset_ball D.h2.le a1) htb (by rw [a3, he, ht1])
  have hf0 : ∀ y : ℝ, y = 0 ∨ y = -w → f y = x := fun y => (D.S.tip y).2
  obtain ⟨c, hcb, hc⟩ : ∃ c ∈ ball (0:ℂ) 1, φ c = (-w:ℝ) := by
    refine hφ.surjOn ?_
    rw [mem_qd, fold_eq (by simp [Hc]), hf0 _ (Or.inr rfl), ← ht1]
    exact ⟨t₀, mem_ball_zero_iff.2 ((D.hZ htZ).2.trans_lt D.h1), rfl⟩
  have hc0 := im_zero_of hS hcb (by rw [hc]; exact ofReal_im _)
  obtain ⟨c, rfl⟩ : ∃ y : ℝ, c = y := ⟨_, real_of hc0⟩
  have hc1 : |c| < 1 := by rwa [mem_ball_zero_iff, norm_real] at hcb
  have hcn : c < 0 := by
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h3 | h3
    · rw [← h3, ofReal_zero, hS.zero] at hc
      have := congrArg Complex.re hc
      simp at this; exact D.S.pos.ne' (by linarith)
    · have h4 := hS.strictMono (show |(0:ℝ)| < 1 by simp) hc1 h3
      simp only [hc, ofReal_zero, hS.zero, zero_re, ofReal_re] at h4
      linarith [D.S.pos]
  have hval : ∀ y : ℝ, |y| < 1 → f (φ y) = x → h y = 0 ∨ h y = (-w':ℝ) := fun y hy he => by
    have a1 := hcorner _ (hreal hy) he
    have a2 := (e6 _ (hreal hy)).2
    have a3 : t y = t₀ := a1
    rw [a3, ht2, ← h1 (hreal hy)] at a2
    have a4 : (h y).im = 0 := by rw [h1 (hreal hy)]; exact e5 y (hreal hy).1 (ofReal_im y)
    rw [real_of a4] at a2 ⊢
    rcases (D.S'.tip _).1 a2 with a5 | a5
    · left; rw [a5]; simp
    · right; rw [a5]
  have v0 := hval 0 (by simp) (by rw [ofReal_zero, hS.zero]; exact_mod_cast hf0 0 (Or.inl rfl))
  have vc := hval c hc1 (by rw [hc]; exact hf0 _ (Or.inr rfl))
  have hmono : (h c).re < (h 0).re := by
    have h4 := h2.strictMono hc1 (show |(0:ℝ)| < 1 by simp) hcn
    simp only [sub_re, ofReal_zero, sub_self] at h4
    linarith [zero_re]
  rw [ofReal_zero] at v0
  have hw' := D.S'.pos
  have hh0 : h 0 = 0 := v0.resolve_right fun h3 => by
    rcases vc with h4 | h4
    · rw [h3, h4] at hmono; simp at hmono; linarith
    · rw [h3, h4] at hmono; exact lt_irrefl _ hmono
  have hhc : h c = (-w':ℝ) := vc.resolve_left fun h3 => by rw [h3, hh0] at hmono; exact lt_irrefl _ hmono
  have hsym' : N5_2Fin.Sym 1 h := by
    have : (fun z => h z - h 0) = h := funext fun z => by rw [hh0, sub_zero]
    rwa [this] at h2
  -- the cover
  obtain ⟨ρ₂, hρ1, hρ2⟩ := exists_between D.h1
  obtain ⟨s, hs, hcov⟩ := D.cover_a hφ hS hρ2
  have hup : ∀ v ∈ H, f' v ∈ G' '' hd ρ₂ → v ∈ h '' hd s := by
    rintro v hv ⟨q, hq, he⟩
    have hq2 : q ∈ ball (0:ℂ) 2 := hd_two (hρ2.trans D.h2) hq
    have hvU : G' q ∈ U' := by rw [he]; exact D.S'.bij.mapsTo hv
    have hqD : q ∈ halfDisk 2 := ⟨(D.W'.im_pos hq2).1 (D.S'.sub hvU).1, hq2⟩
    obtain ⟨v₁, hv₁, he₁⟩ := D.S.bij.surjOn (D.symm.same hqD hvU)
    obtain ⟨u, hu, rfl⟩ := hcov v₁ (N59_2Fin.H_sub hv₁) ⟨q, hq, he₁.symm⟩
    have hub : u ∈ ball (0:ℂ) 1 := hd_ball hs.2 hu
    have hu0 : 0 < u.im := by
      refine lt_of_le_of_ne hu.1 fun h3 => ?_
      have h4 : (φ u).im = 0 := by
        rw [real_of h3.symm]; exact hS.real _ ((abs_re_le_norm u).trans_lt (mem_ball_zero_iff.1 hub))
      exact (show 0 < (φ u).im from hv₁).ne' h4
    have huU : u ∈ Up := ⟨hub, hu.1⟩
    obtain ⟨a1, a2, a3⟩ := D.tt_spec hφ hS huU
    have a4 : t u = q := D.W.inj (ball_subset_ball D.h2.le a1) hq2 (by rw [a3, he₁])
    refine ⟨u, hu, ?_⟩
    rw [h1 huU]
    refine D.S'.bij.injOn (e3 ⟨hu0, hub⟩) hv ?_
    rw [(e6 u huU).2, ← he]; exact congrArg G' a4
  refine ⟨φ, h, t, hS, hsym', D.tt_cont hφ hS, D.tt_diff hφ hS, D.tt_inj hφ hS, fun u hu => ?_, fun u hu => (D.tt_half hφ hS hu).1, fun u hu => ?_,
    fun u hu => ?_, ⟨c, ⟨by linarith [(abs_lt.1 hc1).1], hcn⟩, hc, hhc⟩, s, hs, fun v hv hf => ?_, fun v hv hf => ?_⟩
  · obtain ⟨a1, a2, -⟩ := D.tt_spec hφ hS hu; exact ⟨ball_subset_ball D.h2.le a1, a2⟩
  · exact ⟨phi_up hS hu, (D.tt_spec hφ hS hu).2.2⟩
  · rw [h1 hu]; exact ⟨(e6 u hu).1, (e6 u hu).2.symm⟩
  · exact hcov v hv (image_mono (fun u (hu : u ∈ hd ρ) => (⟨hu.1, hu.2.trans hρ1.le⟩ : u ∈ hd ρ₂)) hf)
  · have hcl : IsClosed (h '' hd s) := ((hd_compact s).image_of_continuousOn (hsym'.diff.continuousOn.mono (hd_ball hs.2))).isClosed
    have h3 : v ∈ closure H := by
      have h6 : closure (QuantumZipper.H) = QuantumZipper.Hbar := cl_H
      exact h6.symm ▸ hv
    have h4 : f' v ∈ G' '' ball 0 ρ₂ := image_mono (fun u hu => mem_ball_zero_iff.2 (hu.2.trans_lt hρ1)) hf
    have h5 : ∀ᶠ y in 𝓝[H] v, f' y ∈ G' '' ball 0 ρ₂ :=
      ((D.S'.cont v hv).tendsto.mono_left (nhdsWithin_mono _ N59_2Fin.H_sub)).eventually
        ((D.W'.op isOpen_ball (ball_subset_ball (hρ2.trans D.h2).le)).mem_nhds h4)
    have : (𝓝[H] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h3
    have h6 : v ∈ h '' hd s := by
      refine hcl.mem_of_tendsto (f := id) (b := 𝓝[H] v) (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [h5, self_mem_nhdsWithin] with y ⟨q, hq, he⟩ hy
      have hq' : q ∈ hd ρ₂ := ⟨(D.W'.im_nn (ball_subset_ball (hρ2.trans D.h2).le hq)).1 (by rw [he]; exact D.S'.im _ (N59_2Fin.H_sub hy)), (mem_ball_zero_iff.1 hq).le⟩
      exact hup y hy ⟨q, hq', he⟩
    obtain ⟨u, hu, he⟩ := h6
    exact ⟨u, hu, he.symm⟩

end Duo

end IGBlueprint.Lib.N63_6Fin
