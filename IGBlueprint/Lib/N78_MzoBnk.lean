import IGBlueprint.Lib.N78_MzoLif
import IGBlueprint.Lib.N27_1FinBkD
import IGBlueprint.Lib.N31_5FinCoE

/-!
# Node 78.1, `PoleFarStep`: the bank of the past of a ray seen from the exterior

`Fe e q` is the chart of the exterior of the past of the plane ray `e` at the time `q`, `Jb e q Z₁` the piece of the bank from `Z₁` to the tip. `Sig σ`: an
argument of `F Z - F y`, for `Z` on the piece and `y` above or on the piece. `exists_near`: near every point of the piece it is, at real pairs, the
argument of the ray, up to one integer, the same along the piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N27_1Fin
open IGBlueprint.Lib.N78_Mvr (key_int)
local notation "QH" => QuantumZipper.H

variable {e : PlaneRay} {q Z₁ : ℝ} {T : ℝ → ℝ} {d : Side} {σ : ℂ × ℝ → ℝ}

/-- The chart of the exterior of the past. -/
def Fe (e : PlaneRay) (q : ℝ) (y : ℂ) : ℂ := cexp (Psi e q y)

/-- The bank from `Z₁` to the tip. -/
def Jb (e : PlaneRay) (q Z₁ : ℝ) : Set ℝ := uIcc Z₁ (-e.U q)

/-- The argument of the ray. -/
def Eo (e : PlaneRay) (x y : ℝ) : ℝ := logSecants univ e.tipLog x y + expTurn (e.tipLog x) (e.tipLog y)

theorem jb_bank (h1 : Z₁ ∈ Bk d e q) {Z : ℝ} (hZ : Z ∈ Jb e q Z₁) (hne : Z ≠ -e.U q) : Z ∈ Bk d e q := by
  unfold Jb at hZ
  cases d
  · have h1 : Z₁ + e.U q ∈ Ioo (-e.X q) 0 := h1
    rw [uIcc_of_le (by linarith [h1.2])] at hZ
    exact ⟨by linarith [h1.1, hZ.1], by have := hZ.2.lt_of_ne hne; linarith⟩
  · have h1 : Z₁ + e.U q ∈ Ioo 0 (2 * π - e.X q) := h1
    rw [uIcc_of_ge (by linarith [h1.1])] at hZ
    exact ⟨by have := hZ.1.lt_of_ne hne.symm; linarith, by linarith [h1.2, hZ.2]⟩

theorem ne_tip (h1 : Z₁ ∈ Bk d e q) : Z₁ ≠ -e.U q := by
  cases d
  · have h1 : Z₁ + e.U q ∈ Ioo (-e.X q) 0 := h1
    intro h; linarith [h1.2]
  · have h1 : Z₁ + e.U q ∈ Ioo 0 (2 * π - e.X q) := h1
    intro h; linarith [h1.1]

theorem jb_vis (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) {Z : ℝ} (hZ : Z ∈ Jb e q Z₁) : Vis e q (Z : ℂ) := by
  by_cases hne : Z = -e.U q
  · rw [hne]; exact vis_tip he.gen he.ne q
  · exact (hT.val _ (bk_sub (jb_bank h1 hZ hne))).1

theorem fe_bank (he : Fine e) (hT : Times e q T) {Z : ℝ} (hZ : Z ∈ Bk d e q) : Fe e q Z = e.η (T Z) := by
  unfold Fe; rw [(hT.val _ (bk_sub hZ)).2.1, he.exp]

theorem fe_tip (he : Fine e) : Fe e q ((-e.U q : ℝ) : ℂ) = e.η q := by
  have h1 := inv_exp he.gen (vis_tip he.gen he.ne q)
  rw [exp_neg_U, inv_tip he.gen] at h1
  exact (OnePoint.coe_injective h1).symm

theorem fe_cont (he : Fine e) {y : ℂ} (hy : Vis e q y) : ContinuousWithinAt (Fe e q) {z | 0 ≤ z.im} y :=
  (Complex.continuous_exp.continuousAt).comp_continuousWithinAt (Psi_cont he.gen hy)

theorem fe_old (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) {Z : ℝ} (hZ : Z ∈ Jb e q Z₁) : Fe e q Z ∈ e.trace q :=
  exp_old he (jb_vis he hT h1 hZ)

theorem fe_ne (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) {Z : ℝ} (hZ : Z ∈ Jb e q Z₁) {y : ℂ} (hy : y ∈ QH) : Fe e q y ≠ Fe e q Z :=
  fun h => exp_new he (t := q) hy (by have h2 := fe_old he hT h1 hZ; rw [← h] at h2; exact h2)

/-- The pairs. -/
def Do (e : PlaneRay) (q Z₁ : ℝ) : Set (ℂ × ℝ) :=
  {x | x.2 ∈ Jb e q Z₁ ∧ (x.1 ∈ QH ∨ ∃ Y ∈ Jb e q Z₁, x.1 = (Y : ℂ)) ∧ Fe e q x.1 ≠ Fe e q (x.2 : ℂ)}

/-- An argument of `F Z - F y`. -/
structure Sig (e : PlaneRay) (q Z₁ : ℝ) (σ : ℂ × ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Do e q Z₁)
  arg : ∀ x ∈ Do e q Z₁, ArgOf (σ x) (Fe e q (x.2 : ℂ) - Fe e q x.1)

theorem do_im {x : ℂ × ℝ} (h : x ∈ Do e q Z₁) : 0 ≤ x.1.im := by
  rcases h.2.1 with h1 | ⟨Y, -, h1⟩
  · exact le_of_lt h1
  · rw [h1]; simp

theorem do_vis (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) {x : ℂ × ℝ} (h : x ∈ Do e q Z₁) : Vis e q x.1 := by
  rcases h.2.1 with h2 | ⟨Y, hY, h2⟩
  · exact vis_of_pos he.gen q h2
  · rw [h2]; exact jb_vis he hT h1 hY

theorem do_up (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) {y : ℂ} (hy : y ∈ QH) {Z : ℝ} (hZ : Z ∈ Jb e q Z₁) : (y, Z) ∈ Do e q Z₁ :=
  ⟨hZ, Or.inl hy, fe_ne he hT h1 hZ hy⟩

theorem fe_real_cont (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) : ContinuousOn (fun Z : ℝ => Fe e q (Z : ℂ)) (Jb e q Z₁) := fun Z hZ =>
  (fe_cont he (jb_vis he hT h1 hZ)).comp (f := fun Z : ℝ => (Z : ℂ)) Complex.continuous_ofReal.continuousWithinAt fun Y _ => by simp

theorem exists_sig (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) : ∃ σ, Sig e q Z₁ σ := by
  have hne := ne_tip h1
  have hint : interior (Jb e q Z₁) = Ioo (min Z₁ (-e.U q)) (max Z₁ (-e.U q)) := by unfold Jb uIcc; exact interior_Icc
  have hlt : min Z₁ (-e.U q) < max Z₁ (-e.U q) := min_lt_max.2 hne
  obtain ⟨a, h2, h3⟩ := exists_lift (O := QH ×ˢ interior (Jb e q Z₁)) (S := Do e q Z₁) (g := fun x => Fe e q (x.2 : ℂ) - Fe e q x.1)
    (N29_7Fin.convex_H.prod (convex_uIcc _ _).interior) (H_open.prod isOpen_interior) (N29_7Fin.H_nonempty.prod (by rw [hint]; exact nonempty_Ioo.2 hlt))
    (fun x hx => do_up he hT h1 hx.1 (interior_subset hx.2)) (fun x hx => by
      rw [closure_prod_eq]
      refine ⟨H_mem_closure (do_im hx), ?_⟩
      rw [hint, closure_Ioo hlt.ne]; exact hx.1)
    (ContinuousOn.sub ((fe_real_cont he hT h1).comp continuousOn_snd fun x hx => hx.1) fun x hx =>
      (fe_cont he (do_vis he hT h1 hx)).comp continuousWithinAt_fst fun y hy => do_im hy)
    fun x hx => sub_ne_zero.2 hx.2.2.symm
  exact ⟨a, h2, h3⟩

/-- Near `Z₀` the argument is the one of the ray, with the integer `c`. -/
def Near (e : PlaneRay) (q Z₁ : ℝ) (T : ℝ → ℝ) (σ : ℂ × ℝ → ℝ) (c : ℤ) (Z₀ : ℝ) : Prop :=
  ∃ ρ > 0, ∀ Y ∈ Jb e q Z₁, ∀ Z ∈ Jb e q Z₁, Y ∈ Ioo (Z₀ - ρ) (Z₀ + ρ) → Z ∈ Ioo (Z₀ - ρ) (Z₀ + ρ) → T Y < T Z →
    σ ((Y : ℂ), Z) = Eo e (T Y) (T Z) + c * (2 * π)

/-- The order of the times on a bank. -/
theorem time_lt (hT : Times e q T) {Y Z : ℝ} (hY : Y ∈ Bk d e q) (hZ : Z ∈ Bk d e q) : T Y < T Z ↔ d.select (Y < Z) (Z < Y) := by
  cases d
  · exact hT.mono.lt_iff_lt hY hZ
  · exact hT.anti.lt_iff_gt hY hZ

theorem ph_fe (Z₀ : ℝ) (w : ℂ) : ph e q Z₀ (w - Z₀) = Fe e q w := by unfold ph Fe; rw [add_sub_cancel]

/-- The pairs near `Z₀` with an inner point. -/
def Cn (e : PlaneRay) (q Z₁ Z₀ ρ : ℝ) : Set (ℂ × ℝ) := {x | x.1 - Z₀ ∈ halfDisk ρ ∧ x.2 ∈ Jb e q Z₁ ∧ x.2 - Z₀ ∈ Ioo (-ρ) ρ}

theorem cn_pre {Z₀ ρ : ℝ} : IsPreconnected (Cn e q Z₁ Z₀ ρ) := by
  have e1 : Cn e q Z₁ Z₀ ρ = {w : ℂ | w - Z₀ ∈ halfDisk ρ} ×ˢ (Jb e q Z₁ ∩ Ioo (Z₀ - ρ) (Z₀ + ρ)) := by
    ext x; simp only [Cn, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨a, b, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; exact ⟨a, b, by linarith, by linarith⟩
  rw [e1]
  have h2 : Convex ℝ (halfDisk ρ) := N29_7Fin.convex_H.inter (convex_ball _ _)
  refine (Convex.prod (fun x hx y hy a b ha hb hab => ?_) ((convex_uIcc _ _).inter (convex_Ioo _ _))).isPreconnected
  have h3 := h2 hx hy ha hb hab
  show a • x + b • y - (Z₀ : ℂ) ∈ halfDisk ρ
  convert h3 using 1
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul]
  linear_combination (Z₀ : ℂ) * hab'

theorem cn_up {Z₀ ρ : ℝ} {x : ℂ × ℝ} (hx : x ∈ Cn e q Z₁ Z₀ ρ) : x.1 ∈ QH := by
  have h2 : 0 < (x.1 - Z₀).im := hx.1.1
  show 0 < x.1.im
  simpa using h2

theorem cn_im {Z₀ ρ : ℝ} {x : ℂ × ℝ} (hx : x ∈ Cn e q Z₁ Z₀ ρ) : ((x.2 : ℂ) - x.1).im < 0 := by
  have h3 : 0 < x.1.im := cn_up hx
  rw [Complex.sub_im, Complex.ofReal_im]; linarith

theorem cn_ne {Z₀ ρ : ℝ} {x : ℂ × ℝ} (hx : x ∈ Cn e q Z₁ Z₀ ρ) : x.1 ≠ (x.2 : ℂ) := fun h2 => by
  have := cn_im hx; rw [h2, sub_self] at this; simp at this

theorem ar_pair (he : Fine e) {Z₀ ρ : ℝ} (hL : Loc d e q Z₀ ρ T) :
    ContinuousOn (fun x : ℂ × ℝ => Ar e q Z₀ (x.1 - Z₀) ((x.2 - Z₀ : ℝ) : ℂ)) {x | x.1 - Z₀ ∈ hdk ρ ∧ x.2 - Z₀ ∈ Ioo (-ρ) ρ ∧ x.1 ≠ (x.2 : ℂ)} :=
  (hL.ar_cont he).comp (f := fun x : ℂ × ℝ => (x.1 - (Z₀ : ℂ), ((x.2 - Z₀ : ℝ) : ℂ))) (by fun_prop) fun x hx =>
    ⟨hx.1, real_hdk hx.2.1, fun h2 => (hx.2.2 (by have h2 : x.1 - (Z₀ : ℂ) = ((x.2 - Z₀ : ℝ) : ℂ) := h2; push_cast at h2; exact sub_left_injective h2)).elim⟩

/-- With an inner point. -/
theorem near_up (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) (hσ : Sig e q Z₁ σ) {Z₀ ρ : ℝ} (hL : Loc d e q Z₀ ρ T) :
    ∃ c : ℤ, ∀ x ∈ Cn e q Z₁ Z₀ ρ, σ x = Ar e q Z₀ (x.1 - Z₀) ((x.2 - Z₀ : ℝ) : ℂ) + ((x.2 : ℂ) - x.1).arg + c * (2 * π) := by
  have hCD : Cn e q Z₁ Z₀ ρ ⊆ Do e q Z₁ := fun x hx => do_up he hT h1 (cn_up hx) hx.2.1
  refine arg_const cn_pre (x := σ) (y := fun x => Ar e q Z₀ (x.1 - Z₀) ((x.2 - Z₀ : ℝ) : ℂ) + ((x.2 : ℂ) - x.1).arg)
    (z := fun x => Fe e q (x.2 : ℂ) - Fe e q x.1) (hσ.cont.mono hCD)
    (((ar_pair he hL).mono fun x hx => ⟨half_hdk hx.1, hx.2.2, cn_ne hx⟩).add fun x hx =>
      ContinuousAt.comp_continuousWithinAt (f := fun x : ℂ × ℝ => (x.2 : ℂ) - x.1) (Complex.continuousAt_arg (Or.inr (cn_im hx).ne)) (by fun_prop))
    (fun x hx => hσ.arg x (hCD hx)) fun x hx => ?_
  have hn : (x.2 : ℂ) - x.1 ≠ 0 := sub_ne_zero.2 (cn_ne hx).symm
  have h2 := hL.ar_arg he (half_hdk hx.1) (real_hdk hx.2.2) (fun h2 => cn_ne hx (by push_cast at h2; exact sub_left_injective h2))
  have h3 := N29_1.argOf_product h2 (argOf_principal hn)
  convert h3 using 1
  rw [Complex.ofReal_sub, ph_fe, ph_fe, sub_sub_sub_cancel_right, div_mul_cancel₀ _ hn]

theorem arg_dir {Y Z : ℝ} (h : d.select (Y < Z) (Z < Y)) :
    Tendsto (fun w : ℂ => ((Z : ℂ) - w).arg) (𝓝[QH] (Y : ℂ)) (𝓝 (((Z - Y : ℝ) : ℂ).arg - d.select 0 (2 * π))) := by
  have l4 : Tendsto (fun w : ℂ => (Z : ℂ) - w) (𝓝[QH] (Y : ℂ)) (𝓝 ((Z : ℂ) - Y)) :=
    ((continuous_const.sub continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  cases d
  · have h5 : Y < Z := h
    show Tendsto _ _ (𝓝 (_ - (0 : ℝ)))
    rw [sub_zero, Complex.ofReal_sub]
    exact (Complex.continuousAt_arg (Or.inl (by simpa using h5))).tendsto.comp l4
  · have h5 : Z < Y := h
    show Tendsto _ _ (𝓝 (_ - 2 * π))
    rw [Complex.arg_ofReal_of_neg (by linarith), show π - 2 * π = -π by ring]
    have h6 : ((Z : ℂ) - Y).re < 0 := by simpa using h5
    refine (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero h6 (by simp)).comp (tendsto_nhdsWithin_iff.2 ⟨l4, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : 0 < w.im := hw
    show ((Z : ℂ) - w).im < 0
    simpa using hw

theorem pair_lim {G : ℂ × ℝ → ℝ} {S : Set (ℂ × ℝ)} (hG : ContinuousOn G S) {y : ℂ} {Z : ℝ} (hy : (y, Z) ∈ S) (hev : ∀ᶠ w : ℂ in 𝓝[QH] y, (w, Z) ∈ S) :
    Tendsto (fun w : ℂ => G (w, Z)) (𝓝[QH] y) (𝓝 (G (y, Z))) :=
  (hG _ hy).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun w : ℂ => (w, Z)).tendsto _).mono_left nhdsWithin_le_nhds, hev⟩)

theorem cn_near {Z₀ ρ Y Z : ℝ} (hZ : Z ∈ Jb e q Z₁) (y1 : Y - Z₀ ∈ Ioo (-ρ) ρ) (z1 : Z - Z₀ ∈ Ioo (-ρ) ρ) :
    ∀ᶠ w : ℂ in 𝓝[QH] (Y : ℂ), (w, Z) ∈ Cn e q Z₁ Z₀ ρ := by
  have h2 : ∀ᶠ w : ℂ in 𝓝 (Y : ℂ), w - Z₀ ∈ ball (0 : ℂ) ρ := (by fun_prop : Continuous fun w : ℂ => w - Z₀).continuousAt.eventually_mem
    (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, ← Complex.ofReal_sub, Complex.norm_real]; exact abs_lt.2 y1))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with w a1 a2
  have a1 : 0 < w.im := a1
  exact ⟨⟨by show 0 < (w - Z₀).im; simpa using a1, a2⟩, hZ, z1⟩

/-- At a real pair. -/
theorem near_real (he : Fine e) (hσ : Sig e q Z₁ σ) {Z₀ ρ : ℝ} (hL : Loc d e q Z₀ ρ T) {c : ℤ} (hup : Cn e q Z₁ Z₀ ρ ⊆ Do e q Z₁)
    (hc : ∀ x ∈ Cn e q Z₁ Z₀ ρ, σ x = Ar e q Z₀ (x.1 - Z₀) ((x.2 - Z₀ : ℝ) : ℂ) + ((x.2 : ℂ) - x.1).arg + c * (2 * π)) {Y Z : ℝ} (hY : Y ∈ Jb e q Z₁)
    (hZ : Z ∈ Jb e q Z₁) (y1 : Y - Z₀ ∈ Ioo (-ρ) ρ) (z1 : Z - Z₀ ∈ Ioo (-ρ) ρ) (hdir : d.select (Y < Z) (Z < Y)) :
    σ ((Y : ℂ), Z) = Ar e q Z₀ ((Y : ℂ) - Z₀) ((Z - Z₀ : ℝ) : ℂ) + (((Z - Y : ℝ) : ℂ).arg - d.select 0 (2 * π)) + c * (2 * π) := by
  have hYZ : Y ≠ Z := by
    cases d
    · exact (show Y < Z from hdir).ne
    · exact (show Z < Y from hdir).ne'
  have hYZ' : (Y : ℂ) ≠ (Z : ℂ) := fun h2 => hYZ (Complex.ofReal_injective h2)
  have y2 : (Y : ℂ) - Z₀ ∈ hdk ρ := by rw [← Complex.ofReal_sub]; exact real_hdk y1
  have z2 : (Z : ℂ) - Z₀ ∈ hdk ρ := by rw [← Complex.ofReal_sub]; exact real_hdk z1
  have hFne : Fe e q (Y : ℂ) ≠ Fe e q (Z : ℂ) := fun h2 => by
    rw [← ph_fe Z₀ (Y : ℂ), ← ph_fe Z₀ (Z : ℂ)] at h2
    exact hYZ' (sub_left_injective (hL.ph_inj he y2 z2 h2))
  have hD : ((Y : ℂ), Z) ∈ Do e q Z₁ := ⟨hZ, Or.inr ⟨Y, hY, rfl⟩, hFne⟩
  have hnb : (𝓝[QH] (Y : ℂ)).NeBot := nhds_H_neBot (by simp)
  have hev := cn_near (e := e) (q := q) (Z₁ := Z₁) hZ y1 z1
  have l1 := pair_lim hσ.cont hD (hev.mono fun w hw => hup hw)
  have l2 := pair_lim (ar_pair he hL) (y := (Y : ℂ)) (Z := Z) ⟨y2, z1, hYZ'⟩ (hev.mono fun w hw => ⟨half_hdk hw.1, hw.2.2, cn_ne hw⟩)
  exact tendsto_nhds_unique l1 (((l2.add (arg_dir hdir)).add_const (c * (2 * π))).congr' (hev.mono fun w hw => (hc _ hw).symm))

theorem exists_near (he : Fine e) (hT : Times e q T) (h1 : Z₁ ∈ Bk d e q) (hσ : Sig e q Z₁ σ) {Z₀ : ℝ} (hZ₀ : Z₀ ∈ Jb e q Z₁) (hne : Z₀ ≠ -e.U q) :
    ∃ c, Near e q Z₁ T σ c Z₀ := by
  have hb := jb_bank h1 hZ₀ hne
  obtain ⟨ρ, hL⟩ := exists_loc he hT hb
  have hρ := hL.rpos
  obtain ⟨c, hc⟩ := near_up he hT h1 hσ hL
  have hd0 : 0 < |Z₀ - (-e.U q)| := abs_pos.2 (sub_ne_zero.2 hne)
  refine ⟨c - d.select 0 1, min ρ |Z₀ - (-e.U q)|, lt_min hρ hd0, fun Y hY Z hZ hYr hZr hlt => ?_⟩
  have hin : ∀ W ∈ Jb e q Z₁, W ∈ Ioo (Z₀ - min ρ |Z₀ - (-e.U q)|) (Z₀ + min ρ |Z₀ - (-e.U q)|) → W - Z₀ ∈ Ioo (-ρ) ρ ∧ W ∈ Bk d e q := fun W hW hWr => by
    have a1 := min_le_left ρ |Z₀ - (-e.U q)|
    have a2 := min_le_right ρ |Z₀ - (-e.U q)|
    refine ⟨⟨by linarith [hWr.1], by linarith [hWr.2]⟩, jb_bank h1 hW fun h2 => ?_⟩
    have a3 : |Z₀ - W| < |Z₀ - (-e.U q)| := abs_lt.2 ⟨by linarith [hWr.2], by linarith [hWr.1]⟩
    rw [h2] at a3; exact lt_irrefl _ a3
  obtain ⟨y1, y2⟩ := hin Y hY hYr
  obtain ⟨z1, z2⟩ := hin Z hZ hZr
  have hdir := (time_lt hT y2 z2).1 hlt
  have h6 := near_real he hσ hL (fun x hx => do_up he hT h1 (cn_up hx) hx.2.1) hc hY hZ y1 z1 hdir
  have h7 := hL.arc he y1 z1 (by rw [add_sub_cancel, add_sub_cancel]; exact hlt)
  rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right] at h7
  have h7 : Eo e (T Y) (T Z) = _ := h7
  rw [h6, h7, Complex.ofReal_sub Y]
  cases d
  · show _ = _ + ((c - 0 : ℤ) : ℝ) * _
    show _ + (_ - (0 : ℝ)) + _ = _
    push_cast; ring
  · show _ = _ + ((c - 1 : ℤ) : ℝ) * _
    show _ + (_ - 2 * π) + _ = _
    push_cast; ring

end IGBlueprint.Lib.N78_Mzo
