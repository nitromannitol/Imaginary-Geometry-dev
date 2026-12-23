import IGBlueprint.Lib.N11_4WlkTwin
import IGBlueprint.Lib.S2_N11_4FreAsm
import IGBlueprint.Lib.S2_N11_4FrCLft

/-!
# Node 11.4, the departure of a walk: copies for `Fit`

Written by `scratch/F114K/gen.py` from `S2_N11_4FreWin`, `S2_N11_4FrCTop`, `S2_N11_4FrCArc`, `S2_N11_4FreAsm`: the proofs are the same, with `Fit J` for `J.OK`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Wlk

/-! ### From `S2_N11_4FreWin` -/

section

open IGBlueprint.Lib.N11_4Fre

open MeasureTheory Set Filter Topology Complex

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

theorem win_sub {J : Junction} (hJ : Fit J) : Win J ⊆ J.e.near (-(20 * J.L)) :=
  near_sub _ (by linarith [hJ.pos])

variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U S : Set Sph} {a : ChordData} {b ℓ : Side → ℝ}

end

/-! ### From `S2_N11_4FrCTop` -/

section

open IGBlueprint.Lib.N11_4FrC

open MeasureTheory Set Filter Topology Complex

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {E : EndBox}

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph}

theorem box_valid (hJ : Fit J) : (J.box .free).F.box.valid := (hJ.box).valid.1

/-- **Taking a point of the wall `re = r₀` away leaves the cut connected.** -/
theorem wall_punct (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) {y : ℝ} (hy : |y| < 8 / 5) :
    IsPreconnected ((halfᶜ ∪ K₁) \ {(J.box .free).F.box.F ⟨r₀, y⟩}) := by
  have hE := box_valid hJ
  set E := (J.box .free).F.box with hEd
  set p := E.F ⟨r₀, y⟩ with hp
  have hpK : p ∈ K₁ := in_block D hy
  have hpf := wall_frame D (hy.le.trans (by norm_num))
  have hph : p ∈ half := hE.2.2 ⟨_, hpf, rfl⟩
  have hr4 : r₀ < 9 / 2 := D.range.2.trans (by norm_num)
  set O : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1 : ℝ) (9 / 2) ∧ |z.im| < 8 / 5} with hO
  have hOo : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hOi : O ⊆ N14_1FinTrcInn.ins := by
    rintro z ⟨h1, h2⟩
    have h3 := abs_lt.1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith, by linarith⟩
  have hK : IsPreconnected (K₁ \ {p}) := by
    refine punct_local (V := E.F '' O) (N := E.F '' ({z : ℂ | z.re ∈ Icc r₀ (9 / 2) ∧ |z.im| ≤ 8 / 5} \ {(⟨r₀, y⟩ : ℂ)}))
      D.conn.isPreconnected hpK ((box_sub_open hE hOo hOi).mem_nhds ⟨_, ⟨⟨by show (-1 : ℝ) < r₀; linarith [D.range.1], hr4⟩, hy⟩, rfl⟩) ?_ ?_ ?_
    · exact (punct_block hr4 hy).image _ (hE.1.mono (sdiff_subset.trans (block_frame D)))
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨D.block ⟨z, hz.1, rfl⟩, fun e => hz.2 (hE.2.1 (block_frame D hz.1) hpf e)⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, h1, h2⟩
      refine ⟨z, ⟨⟨⟨?_, hz.1.2.le⟩, hz.2.le⟩, fun e => h2 (congrArg E.F e)⟩, rfl⟩
      by_contra k
      exact region_sub D (D.inner ⟨z, ⟨⟨hz.1.1, not_le.1 k⟩, hz.2⟩, rfl⟩) (Or.inr h1)
  have hlow : p ∉ pt '' {z : ℂ | z.im < 0} := by
    rintro ⟨w, hw, e⟩
    obtain ⟨w', hw', e'⟩ := hph
    obtain rfl := OnePoint.coe_injective (e.trans e'.symm)
    exact lt_asymm (show w.im < 0 from hw) hw'
  have h := punctured_preconnected hlow (fun _ : Unit => K₁) fun _ q hq hne =>
    ⟨K₁ \ {p}, Subset.rfl, hK, ⟨hq, hne⟩, J.e.turn pole, ⟨D.far (goal_out _ _), fun e => turn_pole_notMem J.e (by rw [show J.e.turn pole = p from e]; exact hph)⟩,
      turn_pole_notMem _⟩
  rwa [iUnion_const] at h

end

/-! ### From `S2_N11_4FrCArc` -/

section

open IGBlueprint.Lib.N11_4FrC

open MeasureTheory Set Filter Topology Complex

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph}

theorem wall_mem (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) {y : ℝ} (hy : |y| < 8 / 5) : wl J r₀ y ∈ half ∧ wl J r₀ y ∈ K₁ ∧ wl J r₀ y ∈ closure U := by
  have hf := wall_frame D (hy.le.trans (by norm_num))
  refine ⟨(box_valid hJ).2.2 ⟨_, hf, rfl⟩, in_block D hy, ?_⟩
  set O : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} with hO
  have hOf : O ⊆ EndBox.frame := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2, D.range.2]⟩, hz.2.le.trans (by norm_num)⟩
  have h1 : (⟨r₀, y⟩ : ℂ) ∈ closure O := by
    have e : O = Ioo (-1 : ℝ) r₀ ×ℂ Ioo (-(8 / 5) : ℝ) (8 / 5) := by
      ext z
      simp only [hO, Complex.mem_reProdIm, mem_ofPred_eq, mem_Ioo, abs_lt]
    rw [e, Complex.closure_reProdIm, closure_Ioo (by linarith [D.range.1]), closure_Ioo (by norm_num)]
    have := abs_lt.1 hy
    exact ⟨⟨by show (-1 : ℝ) ≤ r₀; linarith [D.range.1], le_rfl⟩, this.1.le, this.2.le⟩
  exact closure_mono D.inner ((((box_valid hJ).1 _ hf).mono hOf).mem_closure_image h1)

variable {f : SphereMap}

end

/-! ### From `S2_N11_4FreAsm` -/

section

open IGBlueprint.Lib.N11_4Fre

open MeasureTheory Set Filter Topology Complex

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U S : Set Sph} {a : ChordData} {b ℓ : Side → ℝ}

/-- The fronts lie in their hull. -/
theorem front_hull (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) {c : Curve} (hf : (J.box .free).F.front c)
    (hch : c.trace ⊆ closure half) : c.trace ⊆ S := by
  have hbox := hJ.box
  obtain ⟨h1, -, h3, h4, h5⟩ := hf
  have hE : (J.box .free).F.box.valid := hbox.valid.1
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE c
  have hcC := N11_3Fin.run_cont c
  have hσ : σ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have htr : c.trace = ((J.box .free).F.box.toV c).trace ∪ ((J.box .free).F.box.crossing c).trace := by
    conv_lhs => rw [h1, k.toW]
    rw [k.toV, k.cross, N11_3Fin.seg_trace hcC N11_3Fin.I0 k.T_mem,
      N11_3Fin.seg_trace hcC N11_3Fin.I0 hσ, N11_3Fin.seg_trace hcC hσ k.T_mem,
      uIcc_of_le k.T_mem.1, uIcc_of_le k.σ_mem.1, uIcc_of_le k.σ_mem.2, ← image_union,
      Icc_union_Icc_eq_Icc k.σ_mem.1 k.σ_mem.2]
  rw [htr]
  refine union_subset ?_ ?_
  · have h6 := h5.1
    have h := D.outer _ h4 (by
      rw [k.toV, (N11_3Fin.seg_ends hcC N11_3Fin.I0 hσ).2] at h6
      rw [k.toV, N11_3Fin.seg_rev hcC N11_3Fin.I0 hσ, (N11_3Fin.seg_ends hcC hσ N11_3Fin.I0).1]
      exact h6)
    rw [N14_1.trace_rev_eq] at h
    exact h fun q hq => hch (htr ▸ Or.inl hq)
  · refine ((hbox.valid.2.2.2.2.2.2.2.1 _ h3).2.2.2).trans (Subset.trans ?_ D.crossing)
    exact image_mono fun z hz => ⟨hz.2, hz.1.2.le⟩

end

end IGBlueprint.Lib.N11_4Wlk
