import IGBlueprint.Lib.N43_3FinRstFrm
import IGBlueprint.Lib.N29_8FinMean

/-!
# Node 43.3, the restart: the integer at a point of a bank

Near a point of the slit which lies on a bank of the ray, the secant arguments `Λ` of the slit chart and those of the ray differ
by a constant `2 π n` (`local_arg`); the same integer enters the boundary value of the exterior mean (`local_lim`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge reading reading_right reading_left)
open IGBlueprint.Lib.N27_1Fin (Lb Rb Bk Loc Ar hdk ph real_hdk)
local notation "QH" => QuantumZipper.H

variable {F gL ζ : ℂ → ℂ} {Z : ℝ → ℝ} {z : ℂ} {e : PlaneRay} {q a b s : ℝ} {Λ : ℂ × ℂ → ℝ} {d : Side} {T : ℝ → ℝ}

/-- What is known near a point `t₀` of a bank, with the integer `n`. -/
structure Near (Λ : ℂ × ℂ → ℝ) (e : PlaneRay) (q a b : ℝ) (gL ζ : ℂ → ℂ) (Z : ℝ → ℝ) (t₀ r δ : ℝ) (n : ℤ) : Prop where
  pos : 0 < δ
  sub : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ∈ Ioo a b ∧ Z t - Z t₀ ∈ Ioo (-r) r
  pair : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ t' ∈ Ioo (t₀ - δ) (t₀ + δ), t ≠ t' →
    Λ ((t : ℂ), (t' : ℂ)) = Ar e q (Z t₀) ((Z t - Z t₀ : ℝ) : ℂ) ((Z t' - Z t₀ : ℝ) : ℂ) + n * (2 * π)
  diag : ∀ y ∈ QH ∩ ball (t₀ : ℂ) δ, Λ (y, y) = Lam e q (ζ y, ζ y) + (gL y).im + (deriv ζ y).arg + n * (2 * π)

theorem real_ball {t₀ δ t : ℝ} : (t : ℂ) ∈ ball (t₀ : ℂ) δ ↔ t ∈ Ioo (t₀ - δ) (t₀ + δ) := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A half disc at `t₀` in which the cover map moves little and turns little. -/
structure Disk (a b : ℝ) (ζ : ℂ → ℂ) (Z : ℝ → ℝ) (t₀ r δ : ℝ) : Prop where
  pos : 0 < δ
  sub : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ∈ Ioo a b ∧ Z t - Z t₀ ∈ Ioo (-r) r
  slope : ∀ p ∈ (QH ∩ ball (t₀ : ℂ) δ) ×ˢ (QH ∩ ball (t₀ : ℂ) δ), 0 < (dslope ζ p.1 p.2).re
  into : ∀ y ∈ QH ∩ ball (t₀ : ℂ) δ, ζ y - Z t₀ ∈ halfDisk r

theorem exists_disk (h : Frm F z e q a b gL ζ Z) {t₀ r : ℝ} (ht : t₀ ∈ Ioo a b) (hr : 0 < r) : ∃ δ, Disk a b ζ Z t₀ r δ := by
  obtain ⟨c, hc, hs⟩ := h.edge.slope t₀ ht
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 (((Complex.continuous_re.tendsto _).comp hs).eventually
    (lt_mem_nhds (show (0 : ℝ) < ((c : ℝ) : ℂ).re by simpa using hc)))
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.mem_nhdsWithin_iff.1 ((h.edge.lim t₀ ht) (ball_mem_nhds _ hr))
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.isOpen_iff.1 (isOpen_Ioo (a := a) (b := b)) t₀ ht
  obtain ⟨ε₄, hε₄, h4⟩ := Metric.mem_nhds_iff.1 ((h.edge.cont.continuousAt (isOpen_Ioo.mem_nhds ht)) (ball_mem_nhds _ hr))
  obtain ⟨δ, hδ0, d1, d2, d3, d4⟩ : ∃ δ > 0, δ ≤ ε₁ ∧ δ ≤ ε₂ ∧ δ ≤ ε₃ ∧ δ ≤ ε₄ :=
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, hδ0, fun t htδ => ?_, fun p hp => h1 ⟨?_, hp.1.1, hp.2.1⟩, fun y hy => ⟨?_, ?_⟩⟩
  · have h5 : dist t t₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [htδ.1, htδ.2]
    refine ⟨h3 (h5.trans_le d3), ?_⟩
    have h6 : Z t ∈ ball (Z t₀) r := h4 (h5.trans_le d4)
    rw [mem_ball, Real.dist_eq, abs_lt] at h6
    exact h6
  · rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.1 hp.1.2).trans_le d1) ((mem_ball.1 hp.2.2).trans_le d1)
  · show 0 < (ζ y - Z t₀).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h.zm hy.1
  · have h5 : ζ y ∈ ball (Z t₀ : ℂ) r := h2 ⟨mem_ball.2 ((mem_ball.1 hy.2).trans_le d2), hy.1⟩
    rwa [mem_ball_zero_iff, ← dist_eq_norm]

section
variable (hΛ : SecArg F Λ) (he : Fine e) (h : Frm F z e q a b gL ζ Z) {t₀ r δ : ℝ} (hL : Loc d e q (Z t₀) r T)
  (hD : Disk a b ζ Z t₀ r δ)
include he h hD

omit he hD in
theorem ph_eq {y : ℂ} (hy : y ∈ QH ∩ ball (t₀ : ℂ) δ) : ph e q (Z t₀) (ζ y - Z t₀) = F y - z := by
  unfold ph
  rw [add_sub_cancel, h.eq y hy.1, h.ge y hy.1]

theorem arg_diag {y : ℂ} (hy : y ∈ QH ∩ ball (t₀ : ℂ) δ) :
    ArgOf (Ar e q (Z t₀) (ζ y - Z t₀) (ζ y - Z t₀) + (deriv ζ y).arg) (deriv F y) := by
  have hne : deriv ζ y ≠ 0 := fun h0 => by
    have := hD.slope (y, y) ⟨hy, hy⟩; simp only [dslope_same, h0] at this; simp at this
  have h6 := N29_1.argOf_product (Loc.ar_diag (t := q) (y₀ := Z t₀) he (hD.into _ hy)) (argOf_principal hne)
  convert h6 using 1
  have h7 : F =ᶠ[𝓝 y] fun y => ph e q (Z t₀) (ζ y - Z t₀) + z := by
    filter_upwards [(H_open.inter isOpen_ball).mem_nhds hy] with v hv
    rw [ph_eq h hv]; ring
  have h8 : DifferentiableAt ℂ (ph e q (Z t₀)) (ζ y - Z t₀) :=
    (Loc.ph_diff he).differentiableAt ((H_open.inter isOpen_ball).mem_nhds (hD.into _ hy))
  have h9 : HasDerivAt (fun y => ζ y - (Z t₀ : ℂ)) (deriv ζ y) y :=
    ((h.zd.differentiableAt (H_open.mem_nhds hy.1)).hasDerivAt).sub_const _
  rw [h7.deriv_eq, deriv_add_const]
  exact (h8.hasDerivAt.comp y h9).deriv

include hL

theorem arg_pair {y v : ℂ} (hy : y ∈ QH ∩ ball (t₀ : ℂ) δ) (hv : v ∈ QH ∩ ball (t₀ : ℂ) δ) (hne : v ≠ y) :
    ArgOf (Ar e q (Z t₀) (ζ y - Z t₀) (ζ v - Z t₀) + (dslope ζ y v).arg) (dslope F y v) := by
  have hne' : dslope ζ y v ≠ 0 := fun h0 => by
    have := hD.slope (y, v) ⟨hy, hv⟩; simp only [h0] at this; simp at this
  have h10 : ζ y - Z t₀ ≠ ζ v - Z t₀ := fun h0 => hne (h.zi hv.1 hy.1 (sub_left_injective h0).symm)
  have h6 := N29_1.argOf_product (hL.ar_arg he (N27_1Fin.half_hdk (hD.into _ hy)) (N27_1Fin.half_hdk (hD.into _ hv)) h10)
    (argOf_principal hne')
  convert h6 using 1
  rw [ph_eq h hy, ph_eq h hv, dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field]
  have h11 : ζ v - ζ y ≠ 0 := fun h0 => h10 (by rw [sub_eq_zero.1 h0])
  have h12 : v - y ≠ 0 := sub_ne_zero.2 hne
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  field_simp

include hΛ in
/-- The integer on the pairs of interior points. -/
theorem inner_int : ∃ n : ℤ, ∀ p ∈ (QH ∩ ball (t₀ : ℂ) δ) ×ˢ (QH ∩ ball (t₀ : ℂ) δ),
    Λ p = Ar e q (Z t₀) (ζ p.1 - Z t₀) (ζ p.2 - Z t₀) + (dslope ζ p.1 p.2).arg + n * (2 * π) := by
  set B : Set ℂ := QH ∩ ball (t₀ : ℂ) δ with hB
  have hBH : B ⊆ QH := inter_subset_left
  have hconv : Convex ℝ (B ×ˢ B) := (N29_7Fin.convex_H.inter (convex_ball _ _)).prod (N29_7Fin.convex_H.inter (convex_ball _ _))
  have hAc : ContinuousOn (fun p : ℂ × ℂ => Ar e q (Z t₀) (ζ p.1 - Z t₀) (ζ p.2 - Z t₀)) (B ×ˢ B) := by
    refine (hL.ar_cont he).comp (f := fun p : ℂ × ℂ => (ζ p.1 - Z t₀, ζ p.2 - Z t₀)) ?_ fun p hp =>
      ⟨N27_1Fin.half_hdk (hD.into _ hp.1), N27_1Fin.half_hdk (hD.into _ hp.2), fun _ => (hD.into _ hp.1).1⟩
    exact ((h.zd.continuousOn.comp continuousOn_fst fun p hp => hBH hp.1).sub continuousOn_const).prodMk
      ((h.zd.continuousOn.comp continuousOn_snd fun p hp => hBH hp.2).sub continuousOn_const)
  have hzc : ContinuousOn (fun p : ℂ × ℂ => dslope ζ p.1 p.2) (B ×ˢ B) :=
    (N29_5Fin.continuousOn_dslope H_open h.zd).mono (prod_mono hBH hBH)
  have hzac : ContinuousOn (fun p : ℂ × ℂ => (dslope ζ p.1 p.2).arg) (B ×ˢ B) := fun p hp =>
    ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope ζ p.1 p.2) (x := p)
      (Complex.continuousAt_arg (Or.inl (hD.slope p hp))) (hzc p hp)
  refine arg_const hconv.isPreconnected (x := Λ)
    (y := fun p => Ar e q (Z t₀) (ζ p.1 - Z t₀) (ζ p.2 - Z t₀) + (dslope ζ p.1 p.2).arg)
    (z := fun p => dslope F p.1 p.2) (hΛ.cont.mono fun p hp => Or.inl ⟨hBH hp.1, hBH hp.2⟩) (hAc.add hzac)
    (fun p hp => hΛ.arg p (Or.inl ⟨hBH hp.1, hBH hp.2⟩)) fun p hp => ?_
  by_cases hpp : p.2 = p.1
  · have h1 := arg_diag he h hD hp.1
    rw [hpp, dslope_same, dslope_same]; exact h1
  · exact arg_pair he h hL hD hp.1 hp.2 hpp

/-- The chart at a real point near `t₀`. -/
theorem ph_real {t : ℝ} (ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)) : F t - z = ph e q (Z t₀) ((Z t - Z t₀ : ℝ) : ℂ) := by
  have h5 := hL.vis he (real_hdk (hD.sub t ht).2)
  have e1 : (Z t₀ : ℂ) + ((Z t - Z t₀ : ℝ) : ℂ) = (Z t : ℂ) := by push_cast; ring
  rw [e1] at h5
  rw [h.value he (hD.sub t ht).1 h5]
  unfold ph; rw [e1]

theorem Z_ne {t t' : ℝ} (ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)) (ht' : t' ∈ Ioo (t₀ - δ) (t₀ + δ)) (htt : t ≠ t') :
    ((Z t - Z t₀ : ℝ) : ℂ) ≠ ((Z t' - Z t₀ : ℝ) : ℂ) ∧ F t ≠ F t' := by
  have h1 : ((Z t - Z t₀ : ℝ) : ℂ) ≠ ((Z t' - Z t₀ : ℝ) : ℂ) := fun h0 => htt
    (h.edge.mono.injOn (hD.sub t ht).1 (hD.sub t' ht').1 (by have := Complex.ofReal_injective h0; linarith))
  exact ⟨h1, fun h0 => h1 (hL.ph_inj he (real_hdk (hD.sub t ht).2) (real_hdk (hD.sub t' ht').2) (by
    rw [← ph_real he h hL hD ht, ← ph_real he h hL hD ht', h0]))⟩

omit he hL in
/-- The argument of the secants of the cover map at two real points. -/
theorem slope_lim {t t' : ℝ} (ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)) (ht' : t' ∈ Ioo (t₀ - δ) (t₀ + δ)) (htt : t ≠ t')
    {L : Filter (ℂ × ℂ)} (hL1 : Tendsto (fun p : ℂ × ℂ => ζ p.1) L (𝓝 (Z t : ℂ)))
    (hL2 : Tendsto (fun p : ℂ × ℂ => ζ p.2) L (𝓝 (Z t' : ℂ))) (hLn : L ≤ 𝓝 ((t : ℂ), (t' : ℂ))) :
    Tendsto (fun p : ℂ × ℂ => (dslope ζ p.1 p.2).arg) L (𝓝 0) := by
  have m1 := (hD.sub t ht).1
  have m1' := (hD.sub t' ht').1
  have htt' : (t : ℂ) ≠ t' := fun h0 => htt (Complex.ofReal_injective h0)
  have h5 : Tendsto (fun p : ℂ × ℂ => dslope ζ p.1 p.2) L (𝓝 (((Z t' - Z t) / (t' - t) : ℝ) : ℂ)) := by
    have h6 : Tendsto (fun p : ℂ × ℂ => (ζ p.2 - ζ p.1) / (p.2 - p.1)) L (𝓝 ((Z t' - Z t) / (t' - t) : ℂ)) :=
      (hL2.sub hL1).div (((continuous_snd.sub continuous_fst).tendsto _).mono_left hLn) (sub_ne_zero.2 htt'.symm)
    push_cast
    refine h6.congr' ?_
    have h7 : ∀ᶠ p : ℂ × ℂ in L, p.1 ≠ p.2 := hLn ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds htt')
    filter_upwards [h7] with p hp
    rw [dslope_of_ne _ hp.symm, slope_def_field]
  have hq : 0 < (Z t' - Z t) / (t' - t) := by
    rcases lt_or_gt_of_ne htt with h6 | h6
    · exact div_pos (sub_pos.2 (h.edge.mono m1 m1' h6)) (sub_pos.2 h6)
    · exact div_pos_of_neg_of_neg (sub_neg.2 (h.edge.mono m1' m1 h6)) (sub_neg.2 h6)
  have h8 := (Complex.continuousAt_arg (x := (((Z t' - Z t) / (t' - t) : ℝ) : ℂ)) (Or.inl (by
    rw [Complex.ofReal_re]; exact hq))).tendsto.comp h5
  rwa [Complex.arg_ofReal_of_nonneg hq.le] at h8

omit h in
/-- The argument in the bank chart at two real points. -/
theorem ar_lim {L : Filter (ℂ × ℂ)} {x x' : ℝ} (hL1 : Tendsto (fun p : ℂ × ℂ => ζ p.1) L (𝓝 (x : ℂ)))
    (hL2 : Tendsto (fun p : ℂ × ℂ => ζ p.2) L (𝓝 (x' : ℂ))) (hx : x - Z t₀ ∈ Ioo (-r) r) (hx' : x' - Z t₀ ∈ Ioo (-r) r)
    (hne : ((x - Z t₀ : ℝ) : ℂ) ≠ ((x' - Z t₀ : ℝ) : ℂ))
    (hB : ∀ᶠ p in L, p ∈ (QH ∩ ball (t₀ : ℂ) δ) ×ˢ (QH ∩ ball (t₀ : ℂ) δ)) :
    Tendsto (fun p : ℂ × ℂ => Ar e q (Z t₀) (ζ p.1 - Z t₀) (ζ p.2 - Z t₀)) L
      (𝓝 (Ar e q (Z t₀) ((x - Z t₀ : ℝ) : ℂ) ((x' - Z t₀ : ℝ) : ℂ))) := by
  have h5 := (hL.ar_cont he (((x - Z t₀ : ℝ) : ℂ), ((x' - Z t₀ : ℝ) : ℂ)) ⟨real_hdk hx, real_hdk hx', fun h0 => (hne h0).elim⟩).tendsto
  have h6 : Tendsto (fun p : ℂ × ℂ => (ζ p.1 - (Z t₀ : ℂ), ζ p.2 - (Z t₀ : ℂ))) L
      (𝓝 (((x - Z t₀ : ℝ) : ℂ), ((x' - Z t₀ : ℝ) : ℂ))) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    exact (hL1.sub_const _).prodMk_nhds (hL2.sub_const _)
  have h7 : ∀ᶠ p in L, (ζ p.1 - (Z t₀ : ℂ), ζ p.2 - (Z t₀ : ℂ)) ∈
      {p : ℂ × ℂ | p.1 ∈ hdk r ∧ p.2 ∈ hdk r ∧ (p.1 = p.2 → 0 < p.1.im)} := by
    filter_upwards [hB] with p hp
    exact ⟨N27_1Fin.half_hdk (hD.into _ hp.1), N27_1Fin.half_hdk (hD.into _ hp.2), fun _ => (hD.into _ hp.1).1⟩
  exact (h5.comp (tendsto_nhdsWithin_iff.2 ⟨h6, h7⟩)).congr fun p => rfl

include hΛ in
/-- **The integer near a point of a bank.** -/
theorem local_arg : ∃ n, Near Λ e q a b gL ζ Z t₀ r δ n := by
  obtain ⟨n, hn⟩ := inner_int hΛ he h hL hD
  refine ⟨n, hD.pos, hD.sub, fun t htδ t' ht'δ htt => ?_, fun y hy => ?_⟩
  · -- the limit at two real points
    set B : Set ℂ := QH ∩ ball (t₀ : ℂ) δ with hB
    have hBH : B ⊆ QH := inter_subset_left
    set L : Filter (ℂ × ℂ) := 𝓝[B ×ˢ B] ((t : ℂ), (t' : ℂ)) with hLf
    have hBcl : ∀ u ∈ Ioo (t₀ - δ) (t₀ + δ), (u : ℂ) ∈ closure B := fun u hu => by
      rw [hB, inter_comm]
      exact isOpen_ball.inter_closure ⟨real_ball.2 hu, H_mem_closure (by simp)⟩
    have hne : L.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_prod_eq]; exact ⟨hBcl t htδ, hBcl t' ht'δ⟩)
    obtain ⟨m1, m2⟩ := hD.sub t htδ
    obtain ⟨m1', m2'⟩ := hD.sub t' ht'δ
    have hfst : Tendsto (fun p : ℂ × ℂ => ζ p.1) L (𝓝 (Z t : ℂ)) := (h.edge.lim t m1).comp
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with p hp using hBH hp.1⟩)
    have hsnd : Tendsto (fun p : ℂ × ℂ => ζ p.2) L (𝓝 (Z t' : ℂ)) := (h.edge.lim t' m1').comp
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with p hp using hBH hp.2⟩)
    obtain ⟨hyT, hFne⟩ := Z_ne he h hL hD htδ ht'δ htt
    have hTq : ((t : ℂ), (t' : ℂ)) ∈ Tq F := Or.inr ⟨by simp, by simp, hFne⟩
    have l1 : Tendsto Λ L (𝓝 (Λ ((t : ℂ), (t' : ℂ)))) :=
      (hΛ.cont _ hTq).mono_left (nhdsWithin_mono _ fun p hp => Or.inl ⟨hBH hp.1, hBH hp.2⟩)
    have l2 := ar_lim he hL hD hfst hsnd m2 m2' hyT self_mem_nhdsWithin
    have l4 := (l2.add (slope_lim h hD htδ ht'δ htt hfst hsnd nhdsWithin_le_nhds)).add_const ((n : ℝ) * (2 * π))
    rw [add_zero] at l4
    refine tendsto_nhds_unique l1 (l4.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp using (hn p hp).symm
  · have h5 := hn (y, y) ⟨hy, hy⟩
    simp only [dslope_same] at h5
    rw [h5]
    unfold Ar
    rw [add_sub_cancel, N27_1Q5.expTurn_self, h.eq y hy.1]

end

/-- **The boundary value of the exterior mean**, with the integer. -/
theorem local_lim {k : ℝ} (hk : flowing k) (he : Fine e) (h : Frm F z e q a b gL ζ Z) {t₀ r δ : ℝ} {n : ℤ}
    (hN : Near Λ e q a b gL ζ Z t₀ r δ n) (hb : ∀ t ∈ Ioo a b, Z t ∈ Bk d e q) :
    ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), Tendsto (fun y => e.extMean (.flow k 0 0) q (F y - z) - chi k * Λ (y, y)) (𝓝[QH] (t : ℂ))
      (𝓝 (d.select (-lam k) (lam k) - n * (2 * π * chi k))) := by
  intro t htδ
  have ht := (hN.sub t htδ).1
  have hgood := N26_1Fin.flow_good k hk
  have hA : (Seed.flow k 0 0).A = 0 := by
    show (Seed.flow k 0 0).r / fullTurn - (Seed.flow k 0 0).σ = 0
    rw [← PlaneTurn.flow_turn hk.1]
    unfold fullTurn
    field_simp
    ring
  have hr : Tendsto (fun y => reading e (.flow k 0 0) q (ζ y)) (𝓝[QH] (t : ℂ)) (𝓝 (d.select (-lam k) (lam k))) := by
    have h1 : Tendsto ζ (𝓝[QH] (t : ℂ)) (𝓝[IGBlueprint.H] (Z t : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h.edge.lim t ht, by
      filter_upwards [self_mem_nhdsWithin] with y hy using h.zm hy⟩
    have h2 := hb t ht
    cases d
    · exact (reading_left he.gen hgood h2).comp h1
    · exact (reading_right he.gen hgood h2).comp h1
  have hs : Tendsto (fun y => (deriv ζ y).arg) (𝓝[QH] (t : ℂ)) (𝓝 0) := by
    obtain ⟨c, hc, h1⟩ := h.edge.slope t ht
    have h2 : Tendsto (fun y : ℂ => (y, y)) (𝓝[QH] (t : ℂ)) (𝓝[QH ×ˢ QH] ((t : ℂ), (t : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => (y, y)).tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hy, hy⟩⟩
    have h3 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto.comp (h1.comp h2)
    rw [Complex.arg_ofReal_of_nonneg hc.le] at h3
    refine h3.congr fun y => ?_
    simp only [Function.comp_apply, dslope_same]
  have h4 := (hr.sub (hs.const_mul (chi k))).sub_const ((n : ℝ) * (2 * π * chi k))
  rw [mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  have h5 : ∀ᶠ y : ℂ in 𝓝[QH] (t : ℂ), y ∈ ball (t₀ : ℂ) δ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (real_ball.2 htδ))
  filter_upwards [self_mem_nhdsWithin, h5] with y hy hyb
  rw [hN.diag y ⟨hy, hyb⟩]
  unfold reading
  rw [h.eq y hy, h.ge y hy, hA]
  show _ - (0 + chi k) * _ - 0 * _ - chi k * _ - _ - _ = _
  ring

end IGBlueprint.Lib.N43_3Fin.Rst
