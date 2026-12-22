import IGBlueprint.Lib.N35_2FinField

/-!
# Node 35.2: recovering the one-force path from the fused word

`exists_retr`: a measurable map which recovers the path `f` of one force from `fus a f`. If `a` has
a label, the force is read from the first label. If `a` is empty, then the weight is zero, and
the geometric force is the reflected gap driven by the noise read from the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

variable {a : CircleWord} {q μ : ℝ}

/-- The path of infinite life with the driver of `r` and the force `g r`. -/
def retr (g : Radial → Angle) (r : Radial) : Radial :=
  if r ∈ Cset then ⟨r.W, fun i => if i = 0 then g r else fun _ => 0, ⊤⟩
  else ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

theorem retr_eq (g : Radial → Angle) {r : Radial} (hr : r ∈ Cset) :
    retr g r = ⟨r.W, fun i => if i = 0 then g r else fun _ => 0, ⊤⟩ := ite_eq_left hr

theorem retr_mem {g : Radial → Angle} (hg : ∀ r ∈ Cset, Continuous (g r)) (r : Radial) :
    retr g r ∈ Cset := by
  unfold retr
  split_ifs with h
  · refine ⟨h.1, fun i => ?_⟩
    show Continuous (if i = 0 then g r else fun _ => 0)
    split_ifs
    · exact hg r h
    · exact continuous_const
  · exact ⟨continuous_const, fun _ => continuous_const⟩

theorem measurable_retr {g : Radial → Angle} (hg : ∀ r ∈ Cset, Continuous (g r))
    (hm : ∀ t, Measurable fun r => g r t) : Measurable (retr g) := by
  refine measurable_of_mem (fun t => ?_) (fun i t => ?_) ?_ (retr_mem hg)
  · have : (fun x => (retr g x).W t) = fun x => if x ∈ Cset then x.W t else 0 := by
      funext x; unfold retr; split_ifs <;> rfl
    rw [this]; exact (measurable_W t).ite measurableSet_Cset measurable_const
  · have : (fun x => (retr g x).V i t) = fun x => if x ∈ Cset then
        (if i = 0 then g x t else 0) else 0 := by
      funext x; unfold retr; split_ifs with h1 h2
      · subst h2; rfl
      · show (if i = 0 then g x else fun _ => 0) t = 0
        rw [ite_eq_right h2]
      · rfl
    rw [this]
    refine Measurable.ite measurableSet_Cset ?_ measurable_const
    split_ifs
    · exact hm t
    · exact measurable_const
  · have : (fun x => (retr g x).life) = fun _ => ⊤ := by
      funext x; unfold retr; split_ifs <;> rfl
    rw [this]; exact measurable_const

/-! ### The noise read from the driver -/

/-- The noise read from the driver of a path without force. -/
def nz (q μ : ℝ) (t : ℝ≥0) (r : Radial) : ℝ :=
  if r ∈ Cset then (r.W t - r.W 0 - q * μ * t) / Real.sqrt q else 0

theorem measurable_nz (q μ : ℝ) (t : ℝ≥0) : Measurable (nz q μ t) :=
  Measurable.ite measurableSet_Cset
    ((((measurable_W t).sub (measurable_W 0)).sub_const _).div_const _) measurable_const

theorem continuous_nz (q μ : ℝ) (r : Radial) : Continuous (nz q μ · r) := by
  unfold nz
  split_ifs with h
  · exact ((h.1.sub continuous_const).sub (by fun_prop)).div_const _
  · exact continuous_const

theorem radProc_congr {Ω Ω' : Type*} {q ρ μ w x : ℝ} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} {ω : Ω}
    {ω' : Ω'} (h : ∀ t, B t ω = B' t ω') :
    OneLaw.radProc q ρ μ w x B ω = OneLaw.radProc q ρ μ w x B' ω' := by
  have e : (fun t => B t ω) = fun t => B' t ω' := funext h
  show OneLaw.radProc q ρ μ w x (fun t (p : ℝ≥0 → ℝ) => p t) (fun t => B t ω) =
    OneLaw.radProc q ρ μ w x (fun t (p : ℝ≥0 → ℝ) => p t) (fun t => B' t ω')
  rw [e]

/-- The geometric force over the driver. -/
def gf (q μ : ℝ) (r : Radial) (t : ℝ≥0) : ℝ :=
  (OneLaw.radProc q 0 μ 0 0 (nz q μ) r).oneGap t + r.W t

theorem continuous_gf (q μ : ℝ) {r : Radial} (hr : r ∈ Cset) : Continuous (gf q μ r) := by
  have h := OneLaw.continuous_radProc (q := q) (μ := μ) (w := 0) (x := 0) (continuous_nz q μ)
    (show (-2 : ℝ) < 0 by norm_num) r
  exact ((h.2 0).sub h.1).add hr.1

theorem measurable_gf (q μ : ℝ) (t : ℝ≥0) : Measurable fun r => gf q μ r t := by
  have hR : Measurable (OneLaw.radProc q 0 μ 0 0 (nz q μ)) :=
    OneLaw.measurable_radProc (measurable_nz q μ) (continuous_nz q μ) (by norm_num)
  exact Measurable.add (((measurable_V 0 t).sub (measurable_W t)).comp hR) (measurable_W t)

/-- The geometric force is recovered from the driver. -/
theorem ae_gf (hq : 0 < q) (w : ℝ) :
    ∀ᵐ f ∂OneRadial q 0 μ w 0, retr (gf q μ) ⟨f.W, fun _ _ => 0, ⊤⟩ = f := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hn : (-2 : ℝ) < 0 := by norm_num
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  obtain ⟨e, he, hcl⟩ := exists_cls (one_legal (w := w) (ρ := 0) h0 (by norm_num))
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq hcl.ord (hcl.not_killed he)
  have hB : IsBrownianReal N21_1Pair.codeNoise P := hX.2.2.1.1
  have hcont : ∀ c, onePath q 0 μ w 0 c ∈ Cset := fun c =>
    OneLaw.continuous_radProc N21_1Pair.continuous_codeNoise hn c
  rw [← map_onePath (w := w) (q := q) (μ := μ) hn h0 hB]
  refine N21_1Pair.ae_radial_of_experiment (measurable_onePath hn) hcont ?_
  filter_upwards [OneLaw.ae_fin_eq (q := q) (μ := μ) hB N21_1Pair.measurable_codeNoise
    N21_1Pair.continuous_codeNoise hn h0] with c ⟨hfin, heq⟩
  set G := OneLaw.gapPath q 0 μ 0 N21_1Pair.codeNoise c with hG
  have hgood : OneRad.GoodGap q 0 μ 0 (fun t => N21_1Pair.codeNoise t c) G :=
    OneLaw.goodGap_gapPath N21_1Pair.continuous_codeNoise hn hfin heq
  have hf : ∀ w', OneLaw.radProc q 0 μ w' 0 N21_1Pair.codeNoise c = OneRad.build w' 0 G :=
    fun w' => by unfold OneLaw.radProc; rw [ite_eq_left hfin]
  have hfw : onePath q 0 μ w 0 c = OneRad.build w 0 G := hf w
  have hmem := hcont c
  rw [hfw] at hmem ⊢
  have hG0 : G 0 = 0 := OneRad.goodGap_zero hgood (N21_1Pair.codeNoise_zero c)
  have hWt : ∀ t, (OneRad.build w 0 G).W t =
      w + Real.sqrt q * N21_1Pair.codeNoise t c + q * μ * t := fun t => by
    have h1 := hgood.2.2.2 t
    show w + 0 + cotInt G t - G t = _
    linarith
  set y : Radial := ⟨(OneRad.build w 0 G).W, fun _ _ => 0, ⊤⟩ with hy
  have hyC : y ∈ Cset := ⟨hmem.1, fun _ => continuous_const⟩
  have hnz : ∀ t, nz q μ t y = N21_1Pair.codeNoise t c := fun t => by
    unfold nz
    rw [ite_eq_left hyC]
    show ((OneRad.build w 0 G).W t - (OneRad.build w 0 G).W 0 - q * μ * t) / Real.sqrt q = _
    rw [hWt, hWt, N21_1Pair.codeNoise_zero, div_eq_iff hs]
    push_cast; ring
  have hgf : ∀ t, gf q μ y t = w + 0 + cotInt G t := fun t => by
    unfold gf
    rw [radProc_congr hnz, hf 0, N20_1G.oneGap_build]
    show G t + (w + 0 + cotInt G t - G t) = _
    ring
  rw [retr_eq _ hyC]
  unfold OneRad.build
  congr 1
  funext i
  split_ifs
  · funext t; exact hgf t
  · rfl

/-- **The retraction.** -/
theorem exists_retr (hq : 0 < q) (μ : ℝ) (hc : -2 < a.total) : ∃ F : Radial → Radial, Measurable F ∧
    (∀ w, ∀ᵐ f ∂OneRadial q a.total μ w 0, F (fus a f) = f) ∧
    ∀ r ∈ Cset, (F r).W = r.W ∧ (F r).life = ⊤ ∧
      ∀ i : a.Idx, i.val = 0 → ∀ t, (F r).V 0 t = r.V 0 t + a.offset i := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  by_cases ha : a.data.length = 0
  · have htot : a.total = 0 := by
      have : IsEmpty a.Idx := ⟨fun i => absurd i.2 (by omega)⟩
      exact Finset.sum_of_isEmpty _
    refine ⟨retr (gf q μ), measurable_retr (fun r hr => continuous_gf q μ hr) (measurable_gf q μ),
      fun w => ?_, fun r hr => ?_⟩
    · have h1 := ae_one_mem (μ := μ) (w := w) hq hc h0
      rw [htot] at h1 ⊢
      filter_upwards [ae_gf (μ := μ) hq w, h1] with f hf hm
      have : fus a f = ⟨f.W, fun _ _ => 0, ⊤⟩ := by
        rw [fus_eq a hm.2.1]
        unfold fusR
        rw [hm.1]
        congr 1
        funext i
        exact fusV_zero a _ (by omega)
      rw [this]; exact hf
    · rw [retr_eq _ hr]
      exact ⟨rfl, rfl, fun i => absurd i.2 (by omega)⟩
  · let i₀ : a.Idx := ⟨0, Nat.pos_of_ne_zero ha⟩
    refine ⟨retr fun r t => r.V 0 t + a.offset i₀, measurable_retr (fun r hr =>
      (hr.2 0).add continuous_const) (fun t => (measurable_V 0 t).add_const _), fun w => ?_,
      fun r hr => ?_⟩
    · obtain ⟨e, he, hcl⟩ := exists_cls (one_legal (w := w) h0 hc)
      filter_upwards [ae_good (μ := μ) hq he hcl] with f hf
      have hm : f ∈ Cset := ⟨hf.1.contW, hf.1.contV⟩
      rw [retr_eq _ (fus_mem a f), fus_eq a hm]
      have hz := hf.1.zero
      have hl := hf.1.life
      obtain ⟨W, V, life⟩ := f
      subst hl
      show (⟨W, _, ⊤⟩ : Radial) = ⟨W, V, ⊤⟩
      congr 1
      funext i
      split_ifs with hi
      · subst hi
        funext t
        show fusV a (V 0) i₀.val t + a.offset i₀ = V 0 t
        rw [fusV_idx]; ring
      · exact (hz i (Nat.one_le_iff_ne_zero.2 hi)).symm
    · rw [retr_eq _ hr]
      refine ⟨rfl, rfl, fun i hi t => ?_⟩
      have : i = i₀ := Fin.ext hi
      rw [this]; rfl

end IGBlueprint.Lib.N35_2Fin
