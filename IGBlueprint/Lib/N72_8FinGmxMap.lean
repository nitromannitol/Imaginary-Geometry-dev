import IGBlueprint.Lib.N72_8FinGorTwC

/-!
# Node 72.8, `GoMixed`: the coordinate change at a folded tip

`Fol E η U T y fB`: a map `E` near `0` which sends the negative line to free real points and the positive line to the closed set `T`, as the chart `fB` with the tip `y` does. It
need not be conformal beyond the line. Then `P = fB⁻¹ ∘ E` is conformal near `0`, with `P 0 = 0`, has no turn on the negative line and carries the fields.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin.Gmx

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

/-- **A folded picture of the left of the tip `y`** in the plane of the closed set `T`. -/
structure Fol (E : ℂ → ℂ) (η : ℂ → ℝ) (δ : ℝ) (T : Set ℂ) (y : ℝ) : Prop where
  pos : 0 < δ
  loc : Loc E η (ball 0 δ)
  up : ∀ z ∈ ball (0 : ℂ) δ, z ∈ H → E z ∈ H ∧ E z ∉ T
  neg : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) δ → x < 0 → (E x).im = 0 ∧ E x ∉ T ∧ (E x).re < 0 ∧ Tendsto η (𝓝[H] (x : ℂ)) (𝓝 0)
  wall : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) δ → 0 ≤ x → E x ∈ T
  at_ : E 0 = y
  lt : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) δ → x < 0 → (E x).re < y

variable {E : ℂ → ℂ} {η : ℂ → ℝ} {δ y : ℝ} {T : Set ℂ} {fB : ℂ → ℂ} {θB : ℂ → ℝ}

theorem ball_real {x : ℝ} : (x : ℂ) ∈ ball (0 : ℂ) δ ↔ |x| < δ := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]

theorem conj_ball0 {z : ℂ} (h : z ∈ ball (0 : ℂ) δ) : conj z ∈ ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff] at h ⊢; rwa [Complex.norm_conj]

theorem Fol.zero_mem (h : Fol E η δ T y) : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self h.pos

/-- Negative points close to `0`. -/
theorem Fol.near (h : Fol E η δ T y) {V : Set ℂ} (hV : V ∈ 𝓝 (0 : ℂ)) : ∃ x : ℝ, x < 0 ∧ (x : ℂ) ∈ V ∧ (x : ℂ) ∈ ball (0 : ℂ) δ := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 0) (𝓝 (0 : ℂ)) := by
    have := Complex.continuous_ofReal.tendsto 0
    rw [Complex.ofReal_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨x, h2, h3⟩ := ((h1.eventually (inter_mem hV (ball_mem_nhds _ h.pos))).and (show ∀ᶠ x : ℝ in 𝓝[<] 0, x < 0 from self_mem_nhdsWithin)).exists
  exact ⟨x, h3, h2.1, h2.2⟩

variable (h : Fol E η δ T y) (hB : Tip 0 .left T y fB θB)
include h hB

/-- **The picture runs over the domain of the chart.** -/
theorem Fol.over : Over E fB (ball 0 δ) := by
  have hδ := h.pos
  refine ⟨isOpen_ball, fun z hz => conj_ball0 hz, ?_, fun x hx => ?_⟩
  · have hQ : IsPreconnected (E '' (ball (0 : ℂ) δ ∩ H)) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ (h.loc.cont.mono fun z hz => ⟨hz.1, H_sub hz.2⟩)
    have hsub : E '' (ball (0 : ℂ) δ ∩ H) ⊆ fB '' H := by
      refine hB.grab hQ (by rintro _ ⟨z, hz, rfl⟩; exact (h.up z hz.1 hz.2).1) (by rintro _ ⟨z, hz, rfl⟩; exact (h.up z hz.1 hz.2).2) ?_
      set x : ℝ := -(δ / 2) with hx
      have hx0 : x < 0 := by rw [hx]; linarith
      have hxb : (x : ℂ) ∈ ball (0 : ℂ) δ := ball_real.2 (by rw [abs_of_neg hx0, hx]; linarith)
      obtain ⟨n1, n2, -, -⟩ := h.neg x hxb hx0
      have n3 := real_of n1
      obtain ⟨s, hs, e⟩ := hB.pos_surj (v := y - (E x).re) (by linarith [h.lt x hxb hx0])
      have e1 : fB ((Side.left.sign * s : ℝ) : ℂ) = ((E x).re : ℂ) := by
        refine Complex.ext ?_ ((hB.im_ray (ray_of .left hs)).trans (Complex.ofReal_im _).symm)
        have : Side.left.sign * ((fB ((Side.left.sign * s : ℝ) : ℂ)).re - y) = y - (E x).re := e
        rw [Complex.ofReal_re]; simp only [Side.sign] at this ⊢; linarith
      obtain ⟨ε, hε, h1⟩ := hB.half_disk e1 (by rw [← n3]; exact n2)
      have h2 : Tendsto E (𝓝[ball (0 : ℂ) δ ∩ Hbar] (x : ℂ)) (𝓝 ((E x).re : ℂ)) := by rw [← n3]; exact h.loc.cont _ ⟨hxb, real_mem x⟩
      have h3 : 𝓝[H] (x : ℂ) ≤ 𝓝[ball (0 : ℂ) δ ∩ Hbar] (x : ℂ) := by
        refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxb)] with z hz hz' using ⟨hz', H_sub hz⟩
      have := neBot_real x
      obtain ⟨z, h4, h5, h6⟩ := (((h2.mono_left h3).eventually (ball_mem_nhds _ hε)).and
        ((show ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ H from self_mem_nhdsWithin).and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxb)))).exists
      exact ⟨E z, ⟨z, ⟨h6, h5⟩, rfl⟩, h1 ⟨h4, (h.up z h6 h5).1⟩⟩
    exact fun z hz hz' => hsub ⟨z, ⟨hz, hz'⟩, rfl⟩
  · rintro ⟨u, hu, e⟩
    rcases lt_or_ge x 0 with h1 | h1
    · have h2 : 0 < (fB u).im := hB.plate.up hu
      rw [e, (h.neg x hx h1).1] at h2; exact lt_irrefl _ h2
    · exact hB.disj u hu (by rw [e]; exact h.wall x hx h1)

/-- The negative line. -/
theorem Fol.ray {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) δ) (hx0 : x < 0) : trans E fB x = ((trans E fB x).re : ℂ) ∧ (trans E fB x).re < 0 := by
  have hU := h.over hB
  have h1 := real_of (loc_trans_real h.loc hB.plate hU hx)
  refine ⟨h1, ?_⟩
  set v := (trans E fB x).re
  obtain ⟨-, n2, n3, -⟩ := h.neg x hx hx0
  have h2 : fB v = E x := by rw [← h1]; exact loc_trans_eq h.loc hB.plate hU hx (real_mem x)
  obtain ⟨h4, -, h6⟩ := hB.free_real (x := v) (by rw [h2]; exact n2)
  by_contra hn
  have h7 : 0 < v := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm h4)
  have h8 := h6 .right (show 0 < Side.right.sign * v by simpa [Side.sign] using h7)
  rw [h2] at h8; simp only [Side.sign] at h8; linarith

/-- **The coordinate change fixes the tip.** -/
theorem Fol.zero : trans E fB 0 = 0 := by
  have hU := h.over hB
  have h0 := h.zero_mem
  have h0' : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) δ := by rwa [Complex.ofReal_zero]
  have h1 := real_of (loc_trans_real h.loc hB.plate hU h0')
  rw [Complex.ofReal_zero] at h1
  set v := (trans E fB 0).re with hv
  have h2 : fB v = y := by
    rw [← h1, loc_trans_eq h.loc hB.plate hU h0 (by have := real_mem 0; rwa [Complex.ofReal_zero] at this), h.at_]
  have h3 : ¬ v < 0 := fun h3 => hB.free v (show 0 < Side.left.sign * v by simp only [Side.sign]; linarith) (h2 ▸ hB.mem)
  have hc : ContinuousAt (trans E fB) 0 := ((loc_trans_diff h.loc hB.plate hU).differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt
  have h4 : ¬ 0 < v := fun h4 => by
    have h5 : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (trans E fB z).re := (Complex.continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds h4)
    obtain ⟨x, h6, h7, h8⟩ := h.near h5
    have h9 : 0 < (trans E fB x).re := h7
    linarith [(h.ray hB h8 h6).2]
  rw [h1, le_antisymm (not_lt.1 h4) (not_lt.1 h3), Complex.ofReal_zero]

/-- **No turn on the negative line.** -/
theorem Fol.flat {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) δ) (hx0 : x < 0) : Tendsto (fun z => η z - θB (trans E fB z)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hU := h.over hB
  obtain ⟨h2, h3⟩ := h.ray hB hx hx0
  have h4 := hB.flat _ h3.ne (hB.free _ (show 0 < Side.left.sign * _ by simp only [Side.sign]; linarith))
  rw [← h2] at h4
  have h5 : Tendsto (trans E fB) (𝓝[H] (x : ℂ)) (𝓝[H] (trans E fB x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (((loc_trans_diff h.loc hB.plate hU).differentiableAt (isOpen_ball.mem_nhds hx)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)] with z hz hz' using trans_mem hU hz' hz
  have := (h.neg x hx hx0).2.2.2.sub (h4.comp h5)
  rwa [sub_zero] at this

/-- **The fields.** -/
theorem Fol.field {k : ℝ} {g g' : HField} (hg : restrictField (upWin (isOpen_ball (x := (0 : ℂ)) (ε := δ))) g = coordField (upWin isOpen_ball) E η (chi k) g') :
    restrictField (upWin (isOpen_ball (x := (0 : ℂ)) (ε := δ))) g =
      coordField (upWin isOpen_ball) (trans E fB) (fun z => η z - θB (trans E fB z)) (chi k) (coordField hWin fB θB (chi k) g') := by
  have hU := h.over hB
  have hl := loc_trans_lift h.loc hB.plate hU
  rw [hg]
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := upWin (isOpen_ball (x := (0 : ℂ)) (ε := δ))) (chi k) hB.plate.hol hB.plate.inj hB.plate.up hB.plate.lift.1
    ((loc_trans_diff h.loc hB.plate hU).mono fun z (hz : z ∈ ball (0 : ℂ) δ ∩ H) => hz.1) ((loc_trans_inj h.loc hB.plate hU).mono fun z (hz : z ∈ ball (0 : ℂ) δ ∩ H) => hz.1) (fun z (hz : z ∈ ball (0 : ℂ) δ ∩ H) => trans_mem hU hz.1 hz.2) hl.1
    (fun z (hz : z ∈ ball (0 : ℂ) δ ∩ H) => loc_trans_eq h.loc hB.plate hU hz.1 (H_sub hz.2)) (fun z _ => by dsimp only; ring) g').symm

end IGBlueprint.Lib.N72_8Fin.Gmx
