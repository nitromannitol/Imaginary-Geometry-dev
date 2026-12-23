import IGBlueprint.Lib.N77_4DeformCells
import IGBlueprint.Lib.N77_4DeformPole
import InteractingSLE.Spec.Sec6.Aux39Arc

/-! Node 77.4, the deformation: the centre arc of one gap. Two crossings `w`, `v` of the strip
bound a gap and a third crossing `x` lies in it. There is a crossing `x'` with the ends of `x`
which meets the walls only where they meet each other. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_4
open InteractingSLE.Sec6 (arcJoin continuousOn_arcJoin injOn_arcJoin arcJoin_zero arcJoin_one
  image_arcJoin segPath continuous_segPath injOn_segPath segPath_zero segPath_one)

namespace IGBlueprint.Lib.N77_4

open IGBlueprint

/-- A path on `[0, 1]`, continued by horizontal rays. -/
def extPath (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  u (max 0 (min 1 t)) + ((min t 0 + max (t - 1) 0 : ℝ) : ℂ)

theorem extPath_left (u : ℝ → ℂ) {t : ℝ} (h : t ≤ 0) : extPath u t = u 0 + (t : ℂ) := by
  rw [extPath, min_eq_right (h.trans zero_le_one), max_eq_left h, min_eq_left h,
    max_eq_right (by linarith), add_zero]

theorem extPath_mid (u : ℝ → ℂ) {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : extPath u t = u t := by
  rw [extPath, min_eq_right h.2, max_eq_right h.1, min_eq_right h.1,
    max_eq_right (by linarith [h.2] : t - 1 ≤ 0), add_zero, ofReal_zero, add_zero]

theorem extPath_right (u : ℝ → ℂ) {t : ℝ} (h : 1 ≤ t) :
    extPath u t = u 1 + ((t - 1 : ℝ) : ℂ) := by
  rw [extPath, min_eq_left h, max_eq_right zero_le_one, min_eq_right (zero_le_one.trans h),
    max_eq_left (by linarith : (0 : ℝ) ≤ t - 1), zero_add]

/-- A simple path from the base point `h i` of the strip to its right edge. -/
structure Cross (m h : ℝ) (u : ℝ → ℂ) : Prop where
  cont : ContinuousOn u (Icc 0 1)
  inj : InjOn u (Icc 0 1)
  zero : u 0 = (h : ℂ) * Complex.I
  re : ∀ t ∈ Icc (0 : ℝ) 1, (u t).re ∈ Icc 0 m
  one : (u 1).re = m

variable {m h : ℝ} {u : ℝ → ℂ}

theorem Cross.re_left (H : Cross m h u) {t : ℝ} (ht : t ≤ 0) : (extPath u t).re = t := by
  rw [extPath_left u ht, H.zero]
  simp

theorem Cross.re_right (H : Cross m h u) {t : ℝ} (ht : 1 ≤ t) :
    (extPath u t).re = m + (t - 1) := by
  rw [extPath_right u ht, add_re, H.one, ofReal_re]

theorem Cross.properLine (hm : 0 < m) (H : Cross m h u) : ProperLine (extPath u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (H.cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).add ?_
    exact continuous_ofReal.comp ((continuous_id.min continuous_const).add
      ((continuous_id.sub continuous_const).max continuous_const))
  · have key : ∀ s t, s ≤ t → extPath u s = extPath u t → s = t := by
      intro s t hst e
      have er := congrArg Complex.re e
      rcases le_or_gt t 0 with t0 | t0
      · rwa [H.re_left (hst.trans t0), H.re_left t0] at er
      rcases le_or_gt 1 s with s1 | s1
      · rw [H.re_right s1, H.re_right (s1.trans hst)] at er
        linarith
      rcases le_or_gt s 0 with s0 | s0
      · rw [H.re_left s0] at er
        rcases le_or_gt t 1 with t1 | t1
        · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1⟩
          rw [extPath_mid u htI] at er
          have hs0 : s = 0 := le_antisymm s0 (er ▸ (H.re t htI).1)
          subst hs0
          rw [extPath_mid u (left_mem_Icc.2 zero_le_one), extPath_mid u htI] at e
          exact H.inj (left_mem_Icc.2 zero_le_one) htI e
        · rw [H.re_right t1.le] at er
          linarith
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨s0.le, s1.le⟩
      rcases le_or_gt t 1 with t1 | t1
      · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1⟩
        rw [extPath_mid u hsI, extPath_mid u htI] at e
        exact H.inj hsI htI e
      · rw [H.re_right t1.le, extPath_mid u hsI] at er
        linarith [(H.re s hsI).2]
    intro s t e
    rcases le_total s t with c | c
    · exact key s t c e
    · exact (key t s c e.symm).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (H.re_left ht).symm
  · have : Tendsto (fun t : ℝ => m + (t - 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (H.re_right ht).symm

theorem mem_range_extPath {u : ℝ → ℂ} {z : ℂ} :
    z ∈ range (extPath u) ↔ (∃ s ≤ (0 : ℝ), u 0 + (s : ℂ) = z) ∨ z ∈ u '' Icc 0 1 ∨
      ∃ s ≥ (0 : ℝ), u 1 + (s : ℂ) = z := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_or_gt t 0 with h0 | h0
    · exact Or.inl ⟨t, h0, (extPath_left u h0).symm⟩
    rcases le_or_gt t 1 with h1 | h1
    · exact Or.inr (Or.inl ⟨t, ⟨h0.le, h1⟩, (extPath_mid u ⟨h0.le, h1⟩).symm⟩)
    · exact Or.inr (Or.inr ⟨t - 1, by linarith, (extPath_right u h1.le).symm⟩)
  · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, extPath_left u hs⟩
    · exact ⟨t, extPath_mid u ht⟩
    · exact ⟨1 + s, by rw [extPath_right u (by linarith), add_sub_cancel_left]⟩

theorem image_subset_range_extPath (u : ℝ → ℂ) : u '' Icc 0 1 ⊆ range (extPath u) := fun _ h =>
  mem_range_extPath.2 (Or.inr (Or.inl h))

/-- The reflected comparison: if `g` is weakly below `f`, then `f` is weakly above `g`. -/
theorem above_of_subset_down {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (h : range g ⊆ closure (downSet f)) : Above g f := by
  have hF := properLine_conj hf
  have hG := properLine_conj hg
  have hmap : ∀ (S T : Set ℂ), (∀ z ∈ S, (starRingEnd ℂ) z ∈ T) → ∀ z ∈ closure S,
      (starRingEnd ℂ) z ∈ closure T := fun S T hST z hz =>
    map_mem_closure Complex.continuous_conj hz hST
  have A : Above (fun t => (starRingEnd ℂ) (f t)) (fun t => (starRingEnd ℂ) (g t)) := by
    rintro _ ⟨t, rfl⟩
    refine hmap (downSet f) _ (fun z hz => ?_) _ (h ⟨t, rfl⟩)
    exact upSet_of_downSet_conj (f := fun t => (starRingEnd ℂ) (f t))
      (by simpa only [Complex.conj_conj] using hz)
  have B := Above.dual hF hG A
  rintro _ ⟨t, rfl⟩
  have := hmap _ (upSet g) (fun z hz => upSet_of_downSet_conj (f := g) hz) _ (B ⟨t, rfl⟩)
  rwa [Complex.conj_conj] at this

/-- The contact of `u` with the base between heights `d` and `h` nearest to `d`. -/
theorem exists_nearest {d : ℝ} (H : Cross m h u) :
    ∃ τ ∈ Icc (0 : ℝ) 1, (u τ).re = 0 ∧ (u τ).im ∈ uIcc d h ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (u t).re = 0 → (u t).im ∈ uIcc d h →
        |(u τ).im - d| ≤ |(u t).im - d| := by
  set S := Icc (0 : ℝ) 1 ∩ u ⁻¹' {z : ℂ | z.re = 0 ∧ z.im ∈ uIcc d h} with hS
  have hcl : IsClosed {z : ℂ | z.re = 0 ∧ z.im ∈ uIcc d h} :=
    (isClosed_eq continuous_re continuous_const).inter (isClosed_Icc.preimage continuous_im)
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (H.cont.preimage_isClosed_of_isClosed isClosed_Icc hcl) inter_subset_left
  have hne : S.Nonempty := by
    refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    rw [mem_preimage, H.zero]
    exact ⟨by simp, by simp⟩
  have hc : ContinuousOn (fun t => |(u t).im - d|) S :=
    ((continuous_im.comp_continuousOn H.cont).sub continuousOn_const).abs.mono inter_subset_left
  obtain ⟨τ, hτ, hmin⟩ := hSc.exists_isMinOn hne hc
  exact ⟨τ, hτ.1, hτ.2.1, hτ.2.2, fun t ht h1 h2 => isMinOn_iff.1 hmin t ⟨ht, h1, h2⟩⟩

/-- The wall `u` with its beginning and end moved to `p = d i` and `q`. -/
theorem exists_splice {d : ℝ} {q : ℂ} (hm : 0 < m) (H : Cross m h u)
    (hlt : ∀ t ∈ Ico (0 : ℝ) 1, (u t).re < m) (hp : (d : ℂ) * I ∉ range (extPath u))
    (hq : q ∉ range (extPath u)) (hqm : q.re = m) :
    ∃ (P : ℝ → ℂ) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 ∧ (u τ).re = 0 ∧ (u τ).im ∈ uIcc d h ∧
      Cross m d P ∧ P 1 = q ∧
      P '' Icc 0 1 = segment ℝ ((d : ℂ) * I) (u τ) ∪ u '' Icc τ 1 ∪ segment ℝ (u 1) q ∧
      (∀ z ∈ segment ℝ ((d : ℂ) * I) (u τ), z = u τ ∨ z ∉ range (extPath u)) ∧
      (∀ z ∈ segment ℝ (u 1) q, z = u 1 ∨ z ∉ range (extPath u)) := by
  obtain ⟨τ, hτ, hτre, hτim, hmin⟩ := exists_nearest (d := d) H
  set p : ℂ := (d : ℂ) * I with hpd
  have hpre : p.re = 0 := by simp [hpd]
  have hpim : p.im = d := by simp [hpd]
  have huτ : p ≠ u τ := fun e => hp (e ▸ image_subset_range_extPath u ⟨τ, hτ, rfl⟩)
  have hu1q : u 1 ≠ q := fun e => hq (e ▸ image_subset_range_extPath u
    ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun e => by
    rw [e, H.one] at hτre
    linarith
  -- the two straight pieces
  have hbase : ∀ z ∈ segment ℝ p (u τ), z.re = 0 ∧ z.im ∈ uIcc d (u τ).im := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp [hpre, hτre], ?_⟩
    have : (a • p + b • u τ).im ∈ segment ℝ d (u τ).im :=
      ⟨a, b, ha, hb, hab, by simp [hpim]⟩
    rwa [segment_eq_uIcc] at this
  have hedge : ∀ z ∈ segment ℝ (u 1) q, z.re = m ∧ z.im ∈ uIcc (u 1).im q.im := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, H.one, hqm]
      rw [← add_mul, hab, one_mul]
    have : (a • u 1 + b • q).im ∈ segment ℝ (u 1).im q.im := ⟨a, b, ha, hb, hab, by simp⟩
    rwa [segment_eq_uIcc] at this
  have hsub : uIcc d (u τ).im ⊆ uIcc d h := uIcc_subset_uIcc left_mem_uIcc hτim
  have near : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ segment ℝ p (u τ) → u t = u τ := by
    intro t ht hz
    obtain ⟨h1, h2⟩ := hbase _ hz
    have h3 := hmin t ht h1 (hsub h2)
    have h4 : |(u t).im - d| = |(u τ).im - d| :=
      le_antisymm (abs_sub_left_of_mem_uIcc h2) h3
    have h5 : (u t).im = (u τ).im := by
      rcases le_total d (u τ).im with c | c
      · rw [uIcc_of_le c] at h2
        rwa [abs_of_nonneg (by linarith [h2.1]), abs_of_nonneg (by linarith),
          sub_left_inj] at h4
      · rw [uIcc_of_ge c] at h2
        rwa [abs_of_nonpos (by linarith [h2.2]), abs_of_nonpos (by linarith), neg_inj,
          sub_left_inj] at h4
    exact Complex.ext (h1.trans hτre.symm) h5
  -- the paths
  set s₁ := segPath p (u τ) with hs₁
  set r : ℝ → ℂ := fun s => u (τ + (1 - τ) * s) with hr
  set s₂ := segPath (u 1) q with hs₂
  have hrmap : MapsTo (fun s : ℝ => τ + (1 - τ) * s) (Icc 0 1) (Icc τ 1) := by
    intro s hs
    have : 0 ≤ 1 - τ := by linarith
    constructor <;> nlinarith [hs.1, hs.2]
  have hrI : Icc τ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hτ.1 le_rfl
  have hrimg : r '' Icc 0 1 = u '' Icc τ 1 := by
    have : (fun s : ℝ => τ + (1 - τ) * s) '' Icc 0 1 = Icc τ 1 := by
      refine subset_antisymm hrmap.image_subset fun t ht => ⟨(t - τ) / (1 - τ), ?_, ?_⟩
      · exact ⟨div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
      · have : (1 : ℝ) - τ ≠ 0 := by linarith
        field_simp
        ring
    rw [← this, image_image]
  have hrc : ContinuousOn r (Icc 0 1) := H.cont.comp
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn (hrmap.mono_right hrI)
  have hri : InjOn r (Icc 0 1) := by
    intro a ha b hb e
    have := H.inj (hrI (hrmap ha)) (hrI (hrmap hb)) e
    have h0 : (1 : ℝ) - τ ≠ 0 := by linarith
    exact mul_left_cancel₀ h0 (add_left_cancel this)
  have hr0 : r 0 = u τ := by simp [hr]
  have hr1 : r 1 = u 1 := by simp [hr]
  have s1img : s₁ '' Icc 0 1 = segment ℝ p (u τ) := by
    rw [segment_eq_image']
    exact image_congr fun t _ => by simp [hs₁, segPath, real_smul]
  have s2img : s₂ '' Icc 0 1 = segment ℝ (u 1) q := by
    rw [segment_eq_image']
    exact image_congr fun t _ => by simp [hs₂, segPath, real_smul]
  have j1 : r 1 = s₂ 0 := by rw [hr1, hs₂, segPath_zero]
  set T := arcJoin r s₂ with hT
  have hTc : ContinuousOn T (Icc 0 1) :=
    continuousOn_arcJoin hrc (continuous_segPath _ _).continuousOn j1
  have hTi : InjOn T (Icc 0 1) := by
    refine injOn_arcJoin hri (injOn_segPath hu1q) j1 ?_
    rintro z ⟨⟨a, ha, rfl⟩, hz⟩
    rw [s2img] at hz
    have h1 := (hedge _ hz).1
    have haI := hrI (hrmap ha)
    have : τ + (1 - τ) * a = 1 := le_antisymm haI.2 (not_lt.1 fun c => (hlt _ ⟨haI.1, c⟩).ne h1)
    show u (τ + (1 - τ) * a) ∈ {r 1}
    rw [this, hr1]
    rfl
  have hT0 : T 0 = u τ := by rw [hT, arcJoin_zero, hr0]
  have hT1 : T 1 = q := by rw [hT, arcJoin_one, hs₂, segPath_one]
  have hTimg : T '' Icc 0 1 = u '' Icc τ 1 ∪ segment ℝ (u 1) q := by
    rw [hT, image_arcJoin j1, hrimg, s2img]
  have j2 : s₁ 1 = T 0 := by rw [hs₁, segPath_one, hT0]
  set P := arcJoin s₁ T with hP
  have hPimg : P '' Icc 0 1 = segment ℝ p (u τ) ∪ u '' Icc τ 1 ∪ segment ℝ (u 1) q := by
    rw [hP, image_arcJoin j2, s1img, hTimg, union_assoc]
  refine ⟨P, τ, hτ, hτre, hτim, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hPimg, ?_, ?_⟩
  · exact continuousOn_arcJoin (continuous_segPath _ _).continuousOn hTc j2
  · refine injOn_arcJoin (injOn_segPath huτ) hTi j2 ?_
    rintro z ⟨hz, hz'⟩
    rw [s1img] at hz
    rw [hTimg] at hz'
    show z ∈ {s₁ 1}
    rw [hs₁, segPath_one]
    rcases hz' with ⟨t, ht, rfl⟩ | hz'
    · exact near t (hrI ht) hz
    · have h1 := (hbase _ hz).1
      rw [(hedge _ hz').1] at h1
      exact (hm.ne' h1).elim
  · rw [hP, arcJoin_zero, hs₁, segPath_zero]
  · intro t ht
    have : P t ∈ P '' Icc 0 1 := ⟨t, ht, rfl⟩
    rw [hPimg] at this
    rcases this with (h1 | ⟨s, hs, e⟩) | h1
    · rw [(hbase _ h1).1]
      exact ⟨le_rfl, hm.le⟩
    · rw [← e]
      exact H.re s (hrI hs)
    · rw [(hedge _ h1).1]
      exact ⟨hm.le, le_rfl⟩
  · rw [hP, arcJoin_one, hT1, hqm]
  · rw [hP, arcJoin_one, hT1]
  · intro z hz
    refine or_iff_not_imp_left.2 fun hne hmem => hne ?_
    obtain ⟨h1, h2⟩ := hbase _ hz
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨t, ht, e⟩ | ⟨s, hs, e⟩
    · have er := congrArg Complex.re e
      rw [H.zero] at er
      simp [h1] at er
      subst er
      rw [ofReal_zero, add_zero] at e
      rw [← e]
      exact near 0 (left_mem_Icc.2 zero_le_one) (e ▸ hz)
    · rw [← e]
      exact near t ht (e ▸ hz)
    · have er := congrArg Complex.re e
      rw [add_re, H.one, ofReal_re, h1] at er
      linarith
  · intro z hz
    refine or_iff_not_imp_left.2 fun hne hmem => hne ?_
    obtain ⟨h1, h2⟩ := hedge _ hz
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨t, ht, e⟩ | ⟨s, hs, e⟩
    · have er := congrArg Complex.re e
      rw [H.zero, h1] at er
      simp at er
      linarith
    · have : t = 1 := le_antisymm ht.2 (not_lt.1 fun c => (hlt t ⟨ht.1, c⟩).ne (e ▸ h1))
      rw [← e, this]
    · have er := congrArg Complex.re e
      rw [add_re, H.one, ofReal_re, h1] at er
      have : s = 0 := by linarith
      rw [← e, this, ofReal_zero, add_zero]

/-- The centre arc of the gap between the walls `w` and `v`, with the ends of `x`. -/
theorem exists_gapCentre {m d f f' : ℝ} {x v w : ℝ → ℂ} (hm : 0 < m)
    (X : Cross m d x) (V : Cross m f v) (W : Cross m f' w) (hf' : f' < d) (hf : d < f)
    (xlt : ∀ t ∈ Ico (0 : ℝ) 1, (x t).re < m) (vlt : ∀ t ∈ Ico (0 : ℝ) 1, (v t).re < m)
    (wlt : ∀ t ∈ Ico (0 : ℝ) 1, (w t).re < m)
    (hv0 : x 0 ∉ range (extPath v)) (hw0 : x 0 ∉ range (extPath w))
    (hv1 : x 1 ∉ range (extPath v)) (hw1 : x 1 ∉ range (extPath w))
    (xv : Above (extPath x) (extPath v)) (xv' : range (extPath x) ⊆ closure (downSet (extPath v)))
    (wx : Above (extPath w) (extPath x)) (wx' : range (extPath w) ⊆ closure (downSet (extPath x))) :
    ∃ y : ℝ → ℂ, Cross m d y ∧ y 1 = x 1 ∧ (∀ t ∈ Ico (0 : ℝ) 1, (y t).re < m) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        (y t ∈ x '' Ioo 0 1 ∧ ((y t ∈ range (extPath w) ∧ y t ∈ range (extPath v)) ∨
          ((y t ∈ range (extPath w) ∨ y t ∈ range (extPath v)) ∧ (y t).re = 0 ∧
            (y t).im ∈ Icc f' f))) ∨
        (y t ∈ upSet (extPath w) ∩ downSet (extPath v) ∧ (y t).re ∈ Ioo 0 m)) ∧
      (v 0 ∉ range (extPath w) → ∀ t ∈ Ioo (0 : ℝ) 1, y t ≠ v 0) ∧
      (w 0 ∉ range (extPath v) → ∀ t ∈ Ioo (0 : ℝ) 1, y t ≠ w 0) := by
  have hax := X.properLine hm
  have hav := V.properLine hm
  have haw := W.properLine hm
  set ax := extPath x with hxa
  set av := extPath v with hva
  set aw := extPath w with hwa
  set p : ℂ := (d : ℂ) * I with hpd
  set q := x 1 with hqd
  have hpre : p.re = 0 := by simp [hpd]
  have hpim : p.im = d := by simp [hpd]
  have hx0 : x 0 = p := X.zero
  have hqm : q.re = m := X.one
  rw [hx0] at hv0 hw0
  have hpax : p ∈ range ax :=
    image_subset_range_extPath x ⟨0, left_mem_Icc.2 zero_le_one, hx0⟩
  have hqax : q ∈ range ax :=
    image_subset_range_extPath x ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  -- the straight pieces on the right edge stay off `x`
  have offx_edge : ∀ z : ℂ, z.re = m → z ≠ q → z.im ≠ q.im → z ∉ range ax := by
    intro z h1 hne him hmem
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨t, ht, e⟩ | ⟨s, hs, e⟩
    · have er := congrArg Complex.re e
      rw [hx0, add_re, hpre, ofReal_re, h1, zero_add] at er
      linarith
    · have : t = 1 := le_antisymm ht.2 (not_lt.1 fun c => (xlt t ⟨ht.1, c⟩).ne (e ▸ h1))
      exact hne (by rw [← e, this])
    · exact him (by rw [← e, add_im, ofReal_im, add_zero])
  -- the two splices
  obtain ⟨Pv, τv, hτv, vre, vim, CV, Pv1, Pvimg, vseg, vedge⟩ :=
    exists_splice (d := d) (q := q) hm V vlt hv0 hv1 hqm
  obtain ⟨Pw, τw, hτw, wre, wim, CW, Pw1, Pwimg, wseg, wedge⟩ :=
    exists_splice (d := d) (q := q) hm W wlt hw0 hw1 hqm
  have hPv := CV.properLine hm
  have hPw := CW.properLine hm
  have vimI : (v τv).im ∈ Icc d f := by rwa [uIcc_of_le hf.le] at vim
  have wimI : (w τw).im ∈ Icc f' d := by rwa [uIcc_of_ge hf'.le] at wim
  -- the heights of the right ends
  have hxim : ∀ (y : ℝ → ℂ) (hy : ℝ), Cross m hy y → q ∉ range (extPath y) →
      ∀ s ≥ (0 : ℝ), y 1 + (s : ℂ) ∈ range (extPath y) ∧ (y 1).im ≠ q.im := by
    intro y hy Y hq s hs
    refine ⟨mem_range_extPath.2 (Or.inr (Or.inr ⟨s, hs, rfl⟩)), fun e => hq ?_⟩
    have : y 1 = q := Complex.ext (Y.one.trans hqm.symm) e
    exact this ▸ image_subset_range_extPath y ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  have rayx : ∀ z : ℂ, q.re < z.re → ∀ t : ℝ, 0 ≤ t → z.im + t ≠ q.im → z + (t : ℂ) * I ∉ range ax := by
    intro z hz t ht hne hmem
    have hzr : (z + (t : ℂ) * I).re = z.re := by simp
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
    · have er := congrArg Complex.re e
      rw [hx0, add_re, hpre, ofReal_re, hzr, zero_add] at er
      linarith
    · have := (X.re u hu).2
      rw [e, hzr] at this
      linarith
    · have ei := congrArg Complex.im e
      simp at ei
      exact hne ei.symm
  have him : q.im < (v 1).im := by
    set z : ℂ := v 1 + 1 with hz
    have hzr : z.re = m + 1 := by rw [hz, add_re, V.one, one_re]
    have hzi : z.im = (v 1).im := by rw [hz, add_im, one_im, add_zero]
    have h1 := hxim v f V hv1 1 zero_le_one
    rw [ofReal_one] at h1
    rcases lt_trichotomy (v 1).im q.im with c | c | c
    swap
    · exact (h1.2 c).elim
    swap
    · exact c
    refine (Set.disjoint_left.1 hax.disjoint_closure_up (?_ : z ∈ downSet _) (xv h1.1)).elim
    refine hax.mem_downSet_of_ray fun t ht hmem => ?_
    have hzr' : (z - (t : ℂ) * I).re = m + 1 := by simp [hzr]
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
    · have er := congrArg Complex.re e
      rw [hx0, add_re, hpre, ofReal_re, hzr', zero_add] at er
      linarith
    · have := (X.re u hu).2
      rw [e, hzr'] at this
      linarith
    · have ei := congrArg Complex.im e
      simp [hzi, ← hqd] at ei
      linarith
  have him' : (w 1).im < q.im := by
    set z : ℂ := w 1 + 1 with hz
    have hzr : z.re = m + 1 := by rw [hz, add_re, W.one, one_re]
    have hzi : z.im = (w 1).im := by rw [hz, add_im, one_im, add_zero]
    have h1 := hxim w f' W hw1 1 zero_le_one
    rw [ofReal_one] at h1
    rcases lt_trichotomy (w 1).im q.im with c | c | c
    · exact c
    · exact (h1.2 c).elim
    refine (Set.disjoint_left.1 hax.disjoint_closure_down (?_ : z ∈ upSet _) (wx' h1.1)).elim
    refine hax.mem_upSet_of_ray fun t ht => rayx z (by rw [hqm, hzr]; linarith) t ht ?_
    rw [hzi]
    linarith
  -- sides of `x` for the base and edge points
  have up_base : ∀ z : ℂ, z.re = 0 → d < z.im → z ∉ range ax → z ∈ upSet ax := by
    intro z h1 h2 h3
    set z' : ℂ := z - 1 with hz'
    have hz'u : z' ∈ upSet ax := by
      refine hax.mem_upSet_of_ray fun t ht hmem => ?_
      have r1 : (z' + (t : ℂ) * I).re = -1 := by simp [hz', h1]
      have i1 : (z' + (t : ℂ) * I).im = z.im + t := by simp [hz']
      rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
      · have ei := congrArg Complex.im e
        rw [hx0, add_im, hpim, ofReal_im, add_zero, i1] at ei
        linarith
      · have := (X.re u hu).1
        rw [e, r1] at this
        linarith
      · have er := congrArg Complex.re e
        rw [add_re, ofReal_re, r1, ← hqd, hqm] at er
        linarith
    refine saturated_upSet (segment ℝ z' z) (convex_segment _ _).isPreconnected ?_
      ⟨z', left_mem_segment _ _ _, hz'u⟩ (right_mem_segment _ _ _)
    rintro y ⟨a, b, ha, hb, hab, rfl⟩ hmem
    have yr : (a • z' + b • z).re = -a := by simp [hz', h1]
    have yi : (a • z' + b • z).im = z.im := by
      simp [hz']
      rw [← add_mul, hab, one_mul]
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
    · have ei := congrArg Complex.im e
      rw [hx0, add_im, hpim, ofReal_im, add_zero, yi] at ei
      linarith
    · have hr := (X.re u hu).1
      rw [e, yr] at hr
      have a0 : a = 0 := by linarith
      have b1 : b = 1 := by linarith
      rw [a0, b1, zero_smul, zero_add, one_smul] at e
      exact h3 (e ▸ image_subset_range_extPath x ⟨u, hu, rfl⟩)
    · have er := congrArg Complex.re e
      rw [add_re, ofReal_re, yr, ← hqd, hqm] at er
      linarith
  have down_base : ∀ z : ℂ, z.re = 0 → z.im < d → z ∉ range ax → z ∈ downSet ax := by
    intro z h1 h3 h2
    set z' : ℂ := z - 1 with hz'
    have hz'u : z' ∈ downSet ax := by
      refine hax.mem_downSet_of_ray fun t ht hmem => ?_
      have r1 : (z' - (t : ℂ) * I).re = -1 := by simp [hz', h1]
      have i1 : (z' - (t : ℂ) * I).im = z.im - t := by simp [hz']
      rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
      · have ei := congrArg Complex.im e
        rw [hx0, add_im, hpim, ofReal_im, add_zero, i1] at ei
        linarith
      · have := (X.re u hu).1
        rw [e, r1] at this
        linarith
      · have er := congrArg Complex.re e
        rw [add_re, ofReal_re, r1, ← hqd, hqm] at er
        linarith
    refine saturated_downSet (segment ℝ z' z) (convex_segment _ _).isPreconnected ?_
      ⟨z', left_mem_segment _ _ _, hz'u⟩ (right_mem_segment _ _ _)
    rintro y ⟨a, b, ha, hb, hab, rfl⟩ hmem
    have yr : (a • z' + b • z).re = -a := by simp [hz', h1]
    have yi : (a • z' + b • z).im = z.im := by
      simp [hz']
      rw [← add_mul, hab, one_mul]
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
    · have ei := congrArg Complex.im e
      rw [hx0, add_im, hpim, ofReal_im, add_zero, yi] at ei
      linarith
    · have hr := (X.re u hu).1
      rw [e, yr] at hr
      have a0 : a = 0 := by linarith
      have b1 : b = 1 := by linarith
      rw [a0, b1, zero_smul, zero_add, one_smul] at e
      exact h2 (e ▸ image_subset_range_extPath x ⟨u, hu, rfl⟩)
    · have er := congrArg Complex.re e
      rw [add_re, ofReal_re, yr, ← hqd, hqm] at er
      linarith
  have up_edge : ∀ z : ℂ, z.re = m → q.im < z.im → z ∈ upSet ax := by
    intro z h1 h2
    set z' : ℂ := z + 1 with hz'
    have hz'u : z' ∈ upSet ax := by
      refine hax.mem_upSet_of_ray fun t ht => rayx z' (by simp [hz', h1, hqm]) t ht ?_
      have : z'.im = z.im := by simp [hz']
      rw [this]
      linarith
    refine saturated_upSet (segment ℝ z' z) (convex_segment _ _).isPreconnected ?_
      ⟨z', left_mem_segment _ _ _, hz'u⟩ (right_mem_segment _ _ _)
    rintro y ⟨a, b, ha, hb, hab, rfl⟩ hmem
    have yr : (a • z' + b • z).re = m + a := by
      simp [hz', h1]
      linear_combination m * hab
    have yi : (a • z' + b • z).im = z.im := by
      simp [hz']
      rw [← add_mul, hab, one_mul]
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
    · have er := congrArg Complex.re e
      rw [hx0, add_re, hpre, ofReal_re, yr, zero_add] at er
      linarith
    · have hr := (X.re u hu).2
      rw [e, yr] at hr
      have a0 : a = 0 := by linarith
      have b1 : b = 1 := by linarith
      rw [a0, b1, zero_smul, zero_add, one_smul] at e
      refine offx_edge z h1 (fun c => ?_) h2.ne' (e ▸ image_subset_range_extPath x ⟨u, hu, rfl⟩)
      rw [c] at h2
      exact lt_irrefl _ h2
    · have ei := congrArg Complex.im e
      rw [add_im, ofReal_im, add_zero, yi, ← hqd] at ei
      linarith
  have down_edge : ∀ z : ℂ, z.re = m → z.im < q.im → z ∈ downSet ax := by
    intro z h1 h2
    set z' : ℂ := z + 1 with hz'
    have hz'u : z' ∈ downSet ax := by
      refine hax.mem_downSet_of_ray fun t ht hmem => ?_
      have r1 : (z' - (t : ℂ) * I).re = m + 1 := by simp [hz', h1]
      have i1 : (z' - (t : ℂ) * I).im = z.im - t := by simp [hz']
      rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
      · have er := congrArg Complex.re e
        rw [hx0, add_re, hpre, ofReal_re, r1, zero_add] at er
        linarith
      · have := (X.re u hu).2
        rw [e, r1] at this
        linarith
      · have ei := congrArg Complex.im e
        rw [add_im, ofReal_im, add_zero, i1, ← hqd] at ei
        linarith
    refine saturated_downSet (segment ℝ z' z) (convex_segment _ _).isPreconnected ?_
      ⟨z', left_mem_segment _ _ _, hz'u⟩ (right_mem_segment _ _ _)
    rintro y ⟨a, b, ha, hb, hab, rfl⟩ hmem
    have yr : (a • z' + b • z).re = m + a := by
      simp [hz', h1]
      linear_combination m * hab
    have yi : (a • z' + b • z).im = z.im := by
      simp [hz']
      rw [← add_mul, hab, one_mul]
    rcases mem_range_extPath.1 hmem with ⟨s, hs, e⟩ | ⟨u, hu, e⟩ | ⟨s, hs, e⟩
    · have er := congrArg Complex.re e
      rw [hx0, add_re, hpre, ofReal_re, yr, zero_add] at er
      linarith
    · have hr := (X.re u hu).2
      rw [e, yr] at hr
      have a0 : a = 0 := by linarith
      have b1 : b = 1 := by linarith
      rw [a0, b1, zero_smul, zero_add, one_smul] at e
      refine offx_edge z h1 (fun c => ?_) h2.ne (e ▸ image_subset_range_extPath x ⟨u, hu, rfl⟩)
      rw [c] at h2
      exact lt_irrefl _ h2
    · have ei := congrArg Complex.im e
      rw [add_im, ofReal_im, add_zero, yi, ← hqd] at ei
      linarith
  -- segment data
  have baseV : ∀ z ∈ segment ℝ p (v τv), z.re = 0 ∧ z.im ∈ Icc d (v τv).im := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp [hpre, vre], ?_⟩
    have : (a • p + b • v τv).im ∈ segment ℝ d (v τv).im :=
      ⟨a, b, ha, hb, hab, by simp [hpim]⟩
    rwa [segment_eq_Icc vimI.1] at this
  have baseW : ∀ z ∈ segment ℝ p (w τw), z.re = 0 ∧ z.im ∈ Icc (w τw).im d := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp [hpre, wre], ?_⟩
    have : (a • p + b • w τw).im ∈ segment ℝ d (w τw).im :=
      ⟨a, b, ha, hb, hab, by simp [hpim]⟩
    rwa [segment_symm, segment_eq_Icc wimI.2] at this
  have edge : ∀ (y : ℝ → ℂ), (y 1).re = m → ∀ z ∈ segment ℝ (y 1) q,
      z.re = m ∧ z.im ∈ uIcc (y 1).im q.im := by
    rintro y hy z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hy, hqm]
      rw [← add_mul, hab, one_mul]
    have : (a • y 1 + b • q).im ∈ segment ℝ (y 1).im q.im := ⟨a, b, ha, hb, hab, by simp⟩
    rwa [segment_eq_uIcc] at this
  have pim_eq : ∀ z : ℂ, z.re = 0 → z.im = d → z = p := fun z h1 h2 =>
    Complex.ext (h1.trans hpre.symm) (h2.trans hpim.symm)
  have q_eq : ∀ z : ℂ, z.re = m → z.im = q.im → z = q := fun z h1 h2 =>
    Complex.ext (h1.trans hqm.symm) h2
  -- the four inclusions
  have rays : ∀ P : ℝ → ℂ, Cross m d P → P 1 = q → ∀ S : Set ℂ, range ax ⊆ S →
      P '' Icc 0 1 ⊆ S → range (extPath P) ⊆ S := by
    intro P CP P1 S hx hP z hz
    rcases mem_range_extPath.1 hz with ⟨s, hs, e⟩ | hz | ⟨s, hs, e⟩
    · exact hx (mem_range_extPath.2 (Or.inl ⟨s, hs, by rw [hx0, ← e, CP.zero]⟩))
    · exact hP hz
    · exact hx (mem_range_extPath.2 (Or.inr (Or.inr ⟨s, hs, by rw [← hqd, ← e, P1]⟩)))
  have vI : Icc τv 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hτv.1 le_rfl
  have wI : Icc τw 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hτw.1 le_rfl
  have A : range (extPath Pv) ⊆ closure (upSet ax) := by
    refine rays Pv CV Pv1 _ (fun z hz => (hax.subset_closure_sides hz).1) ?_
    rw [Pvimg]
    rintro z ((hz | ⟨t, ht, rfl⟩) | hz)
    · obtain ⟨h1, h2⟩ := baseV z hz
      rcases h2.1.eq_or_lt with c | c
      · exact pim_eq z h1 c.symm ▸ (hax.subset_closure_sides hpax).1
      · by_cases hz : z ∈ range ax
        · exact (hax.subset_closure_sides hz).1
        · exact subset_closure (up_base z h1 c hz)
    · exact xv (image_subset_range_extPath v ⟨t, vI ht, rfl⟩)
    · obtain ⟨h1, h2⟩ := edge v V.one z hz
      rw [uIcc_of_ge him.le] at h2
      rcases h2.1.eq_or_lt with c | c
      · exact q_eq z h1 c.symm ▸ (hax.subset_closure_sides hqax).1
      · exact subset_closure (up_edge z h1 c)
  have C : range (extPath Pw) ⊆ closure (downSet ax) := by
    refine rays Pw CW Pw1 _ (fun z hz => (hax.subset_closure_sides hz).2) ?_
    rw [Pwimg]
    rintro z ((hz | ⟨t, ht, rfl⟩) | hz)
    · obtain ⟨h1, h2⟩ := baseW z hz
      rcases h2.2.eq_or_lt with c | c
      · exact pim_eq z h1 c ▸ (hax.subset_closure_sides hpax).2
      · by_cases hz : z ∈ range ax
        · exact (hax.subset_closure_sides hz).2
        · exact subset_closure (down_base z h1 c hz)
    · exact wx' (image_subset_range_extPath w ⟨t, wI ht, rfl⟩)
    · obtain ⟨h1, h2⟩ := edge w W.one z hz
      rw [uIcc_of_le him'.le] at h2
      rcases h2.2.eq_or_lt with c | c
      · exact q_eq z h1 c ▸ (hax.subset_closure_sides hqax).2
      · exact subset_closure (down_edge z h1 c)
  -- the two ends `p`, `q` lie on the inner side of each wall
  have inner : ∀ (L T : Set ℂ), Saturated L T → ∀ z₀ ∈ T, ∀ z₁ : ℂ,
      (∀ z ∈ segment ℝ z₀ z₁, z = z₁ ∨ z ∉ L) → z₀ ≠ z₁ → ∀ z ∈ segment ℝ z₀ z₁,
      z ≠ z₁ → z ∈ T := by
    intro L T hT z₀ h0 z₁ hL hne z hz hz1
    refine hT (segment ℝ z₀ z) (convex_segment _ _).isPreconnected (fun y hy => ?_)
      ⟨z₀, left_mem_segment _ _ _, h0⟩ (right_mem_segment _ _ _)
    have hsub : segment ℝ z₀ z ⊆ segment ℝ z₀ z₁ :=
      (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hz
    rcases hL y (hsub hy) with e | h
    swap
    · exact h
    refine (hz1 ?_).elim
    rw [e] at hy
    obtain ⟨a, b, ha, hb, hab, e1⟩ := hz
    obtain ⟨a', b', ha', hb', hab', e2⟩ := hy
    have ea : a = 1 - b := by linarith
    have ea' : a' = 1 - b' := by linarith
    rw [ea] at e1
    rw [ea', ← e1] at e2
    have : (b' * b - 1) • (z₁ - z₀) = 0 := by
      rw [← sub_eq_zero] at e2
      rw [← e2]
      simp only [real_smul]
      push_cast
      ring
    rcases smul_eq_zero.1 this with h | h
    swap
    · exact (hne (sub_eq_zero.1 h).symm).elim
    have hb1 : b = 1 := by nlinarith
    rw [← e1, hb1, sub_self, zero_smul, zero_add, one_smul]
  have pcl : ∀ (y : ℝ → ℂ) (T : Set ℂ), p ∉ range (extPath y) →
      p ∈ closure T → T = upSet (extPath y) ∨ T = downSet (extPath y) → ProperLine (extPath y) →
      p ∈ T := by
    intro y T hp hcl hT hy
    obtain ⟨hU, hD, hdj, hcov, -⟩ := hy.sides
    have : p ∈ upSet (extPath y) ∪ downSet (extPath y) := by rw [hcov]; exact hp
    rcases hT with rfl | rfl <;> rcases this with h | h
    · exact h
    · exact (Set.disjoint_left.1 hy.disjoint_closure_up h hcl).elim
    · exact (Set.disjoint_left.1 hy.disjoint_closure_down h hcl).elim
    · exact h
  have qcl : ∀ (y : ℝ → ℂ) (T : Set ℂ), q ∉ range (extPath y) →
      q ∈ closure T → T = upSet (extPath y) ∨ T = downSet (extPath y) → ProperLine (extPath y) →
      q ∈ T := by
    intro y T hp hcl hT hy
    obtain ⟨hU, hD, hdj, hcov, -⟩ := hy.sides
    have : q ∈ upSet (extPath y) ∪ downSet (extPath y) := by rw [hcov]; exact hp
    rcases hT with rfl | rfl <;> rcases this with h | h
    · exact h
    · exact (Set.disjoint_left.1 hy.disjoint_closure_up h hcl).elim
    · exact (Set.disjoint_left.1 hy.disjoint_closure_down h hcl).elim
    · exact h
  have side : ∀ (y : ℝ → ℂ) (hy : ℝ) (τ : ℝ) (P : ℝ → ℂ) (T : Set ℂ), Cross m hy y →
      τ ∈ Icc (0 : ℝ) 1 → Cross m d P → P 1 = q →
      P '' Icc 0 1 = segment ℝ p (y τ) ∪ y '' Icc τ 1 ∪ segment ℝ (y 1) q →
      (∀ z ∈ segment ℝ p (y τ), z = y τ ∨ z ∉ range (extPath y)) →
      (∀ z ∈ segment ℝ (y 1) q, z = y 1 ∨ z ∉ range (extPath y)) →
      p ∉ range (extPath y) → q ∉ range (extPath y) → Saturated (range (extPath y)) T →
      range (extPath y) ⊆ closure T → p ∈ T → q ∈ T → range ax ⊆ closure T →
      range (extPath P) ⊆ closure T := by
    intro y hy τ P T Y hτ CP P1 Pimg hs he hp hq hT hyT hpT hqT hxT
    refine rays P CP P1 _ hxT ?_
    rw [Pimg]
    rintro z ((hz | ⟨t, ht, rfl⟩) | hz)
    · by_cases c : z = y τ
      · exact c ▸ hyT (image_subset_range_extPath y ⟨τ, hτ, rfl⟩)
      have hne : p ≠ y τ := fun e => hp (e ▸ image_subset_range_extPath y ⟨τ, hτ, rfl⟩)
      exact subset_closure (inner _ _ hT p hpT (y τ) hs hne z hz c)
    · exact hyT (image_subset_range_extPath y ⟨t, Icc_subset_Icc hτ.1 le_rfl ht, rfl⟩)
    · by_cases c : z = y 1
      · exact c ▸ hyT (image_subset_range_extPath y ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
      have hne : q ≠ y 1 := fun e => hq (e ▸ image_subset_range_extPath y
        ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
      rw [segment_symm] at hz he
      exact subset_closure (inner _ _ hT q hqT (y 1) he hne z hz c)
  have pv : p ∈ downSet av := pcl v _ hv0 (xv' hpax) (Or.inr rfl) hav
  have qv : q ∈ downSet av := qcl v _ hv1 (xv' hqax) (Or.inr rfl) hav
  have pw : p ∈ upSet aw := pcl w _ hw0 (wx hpax) (Or.inl rfl) haw
  have qw : q ∈ upSet aw := qcl w _ hw1 (wx hqax) (Or.inl rfl) haw
  have B : range (extPath Pv) ⊆ closure (downSet av) :=
    side v f τv Pv _ V hτv CV Pv1 Pvimg vseg vedge hv0 hv1 saturated_downSet
      (fun z hz => (hav.subset_closure_sides hz).2) pv qv xv'
  have D : range (extPath Pw) ⊆ closure (upSet aw) :=
    side w f' τw Pw _ W hτw CW Pw1 Pwimg wseg wedge hw0 hw1 saturated_upSet
      (fun z hz => (haw.subset_closure_sides hz).1) pw qw wx
  -- the cells between the two splices
  have PwPv : Above (extPath Pw) (extPath Pv) :=
    Above.trans hPw hax (above_of_subset_down hax hPw C) A
  set a : Passage := ⟨univ, extPath Pw, fun _ _ => 0, 0⟩ with ha
  set c : Passage := ⟨univ, extPath Pv, fun _ _ => 0, 0⟩ with hc
  have htw : TwoWalls a c :=
    ⟨⟨rfl, hPw.cont, hPw.inj, hPw.lo, hPw.hi⟩, ⟨rfl, hPv.cont, hPv.inj, hPv.lo, hPv.hi⟩, PwPv⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have c0 : c.pos 0 = p := by rw [hc]; exact (extPath_mid _ i0).trans CV.zero
  have c1 : c.pos 1 = q := by rw [hc]; exact (extPath_mid _ i1).trans Pv1
  have a0 : a.pos 0 = c.pos 0 := by rw [c0, ha]; exact (extPath_mid _ i0).trans CW.zero
  have a1 : a.pos 1 = c.pos 1 := by rw [c1, ha]; exact (extPath_mid _ i1).trans Pw1
  have slab : ∀ z ∈ c.pos '' Icc (0 : ℝ) 1 ∪ a.pos '' Icc (0 : ℝ) 1, z.re ∈ Icc 0 m := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · show (extPath Pv t).re ∈ Icc 0 m
      rw [extPath_mid _ ht]
      exact CV.re t ht
    · show (extPath Pw t).re ∈ Icc 0 m
      rw [extPath_mid _ ht]
      exact CW.re t ht
  obtain ⟨y, yc, yi, ypin, yoff⟩ := exists_centre htw zero_le_one a0 a1 slab
  have y0 : y 0 = p := by
    rw [ypin 0 i0 (a0 ▸ mem_range_self 0), c0]
  have y1 : y 1 = q := by
    rw [ypin 1 i1 (a1 ▸ mem_range_self 1), c1]
  have hcP : ∀ t ∈ Icc (0 : ℝ) 1, c.pos t = Pv t := fun t ht => extPath_mid _ ht
  have ends : ∀ t ∈ Ioo (0 : ℝ) 1, y t ≠ p ∧ y t ≠ q := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    exact ⟨fun e => ht.1.ne' (yi htI i0 (e.trans y0.symm)),
      fun e => ht.2.ne (yi htI i1 (e.trans y1.symm))⟩
  have main : ∀ t ∈ Ioo (0 : ℝ) 1,
      (y t ∈ x '' Ioo 0 1 ∧ ((y t ∈ range aw ∧ y t ∈ range av) ∨
        ((y t ∈ range aw ∨ y t ∈ range av) ∧ (y t).re = 0 ∧ (y t).im ∈ Icc f' f))) ∨
        (y t ∈ upSet aw ∩ downSet av ∧ (y t).re ∈ Ioo 0 m) := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨hp', hq'⟩ := ends t ht
    by_cases hpin : c.pos t ∈ range a.pos
    swap
    · obtain ⟨⟨h1, h2⟩, h3⟩ := yoff t htI hpin
      refine Or.inr ⟨⟨?_, ?_⟩, h3⟩
      · exact Above.up_subset haw hPw D h1
      · exact Above.down_subset hPv hav (above_of_subset_down hav hPv B) h2
    have e := ypin t htI hpin
    set z := y t with hz
    have hzPv : z ∈ range (extPath Pv) := e ▸ mem_range_self t
    have hzPw : z ∈ range (extPath Pw) := e ▸ hpin
    have hzx : z ∈ range ax := hax.closure_inter ⟨A hzPv, C hzPw⟩
    have hzV : z ∈ Pv '' Icc 0 1 := ⟨t, htI, (hcP t htI).symm.trans e.symm⟩
    have hzre : z.re ∈ Icc 0 m := by
      obtain ⟨s, hs, es⟩ := hzV
      exact es ▸ CV.re s hs
    have hzW : z ∈ Pw '' Icc 0 1 := by
      rcases mem_range_extPath.1 hzPw with ⟨s, hs, es⟩ | h | ⟨s, hs, es⟩
      · have er := congrArg Complex.re es
        rw [CW.zero, add_re, ofReal_re] at er
        simp at er
        have s0 : s = 0 := le_antisymm hs (er ▸ hzre.1)
        rw [s0, ofReal_zero, add_zero] at es
        exact ⟨0, i0, es⟩
      · exact h
      · have er := congrArg Complex.re es
        rw [add_re, ofReal_re, Pw1, hqm] at er
        have s0 : s = 0 := le_antisymm (by linarith [hzre.2]) hs
        rw [s0, ofReal_zero, add_zero] at es
        exact ⟨1, i1, es⟩
    have hzv : z ∈ v '' Icc 0 1 ∨ (z.re = 0 ∧ d < z.im ∧ z.im ≤ f) := by
      rw [Pvimg] at hzV
      rcases hzV with (h | ⟨s, hs, es⟩) | h
      · obtain ⟨h1, h2⟩ := baseV z h
        exact Or.inr ⟨h1, lt_of_le_of_ne h2.1 fun c' => hp' (pim_eq z h1 c'.symm),
          h2.2.trans vimI.2⟩
      · exact Or.inl ⟨s, vI hs, es⟩
      · obtain ⟨h1, h2⟩ := edge v V.one z h
        rw [uIcc_of_ge him.le] at h2
        have c' : q.im < z.im := lt_of_le_of_ne h2.1 fun c' => hq' (q_eq z h1 c'.symm)
        exact (((Set.ext_iff.1 (hax.sides).2.2.2.1 z).1 (Or.inl (up_edge z h1 c'))) hzx).elim
    have hzw : z ∈ w '' Icc 0 1 ∨ (z.re = 0 ∧ z.im < d ∧ f' ≤ z.im) := by
      rw [Pwimg] at hzW
      rcases hzW with (h | ⟨s, hs, es⟩) | h
      · obtain ⟨h1, h2⟩ := baseW z h
        exact Or.inr ⟨h1, lt_of_le_of_ne h2.2 fun c' => hp' (pim_eq z h1 c'),
          wimI.1.trans h2.1⟩
      · exact Or.inl ⟨s, wI hs, es⟩
      · obtain ⟨h1, h2⟩ := edge w W.one z h
        rw [uIcc_of_le him'.le] at h2
        have c' : z.im < q.im := lt_of_le_of_ne h2.2 fun c' => hq' (q_eq z h1 c')
        exact (((Set.ext_iff.1 (hax.sides).2.2.2.1 z).1 (Or.inr (down_edge z h1 c'))) hzx).elim
    have hwalls : (z ∈ range aw ∧ z ∈ range av) ∨
        ((z ∈ range aw ∨ z ∈ range av) ∧ z.re = 0 ∧ z.im ∈ Icc f' f) := by
      rcases hzv with hv | ⟨r0, c1, c2⟩ <;> rcases hzw with hw | ⟨r0', c1', c2'⟩
      · exact Or.inl ⟨image_subset_range_extPath w hw, image_subset_range_extPath v hv⟩
      · exact Or.inr ⟨Or.inr (image_subset_range_extPath v hv), r0', c2', by linarith⟩
      · exact Or.inr ⟨Or.inl (image_subset_range_extPath w hw), r0, by linarith, c2⟩
      · exact (lt_asymm c1 c1').elim
    refine Or.inl ⟨?_, hwalls⟩
    rcases mem_range_extPath.1 hzx with ⟨s, hs, es⟩ | ⟨u, hu, es⟩ | ⟨s, hs, es⟩
    · have er := congrArg Complex.re es
      rw [hx0, add_re, hpre, ofReal_re, zero_add] at er
      have s0 : s = 0 := le_antisymm hs (er ▸ hzre.1)
      rw [s0, ofReal_zero, add_zero, hx0] at es
      exact (hp' es.symm).elim
    · refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun c' => hp' ?_, lt_of_le_of_ne hu.2 fun c' => hq' ?_⟩, es⟩
      · rw [← es, ← c', hx0]
      · rw [← es, c']
    · have er := congrArg Complex.re es
      rw [add_re, ofReal_re, ← hqd, hqm] at er
      have s0 : s = 0 := le_antisymm (by linarith [hzre.2]) hs
      rw [s0, ofReal_zero, add_zero] at es
      exact (hq' (es.symm.trans hqd.symm)).elim
  have yre : ∀ t ∈ Icc (0 : ℝ) 1, (y t).re ∈ Icc 0 m := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, y0, hpre]
      exact ⟨le_rfl, hm.le⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1, y1, hqm]
      exact ⟨hm.le, le_rfl⟩
    rcases main t ⟨h0, h1⟩ with ⟨⟨u, hu, e⟩, -⟩ | ⟨-, h⟩
    · exact e ▸ X.re u (Ioo_subset_Icc_self hu)
    · exact Ioo_subset_Icc_self h
  have avoidv : v 0 ∉ range aw → ∀ t ∈ Ioo (0 : ℝ) 1, y t ≠ v 0 := by
    intro hvw t ht e
    have htI := Ioo_subset_Icc_self ht
    have r0 : (v 0).re = 0 := by rw [V.zero]; simp
    have i0' : (v 0).im = f := by rw [V.zero]; simp
    by_cases hpin : c.pos t ∈ range a.pos
    · have hz : v 0 ∈ range (extPath Pw) := by rw [← e, ypin t htI hpin]; exact hpin
      refine hvw ?_
      rcases mem_range_extPath.1 hz with ⟨s, hs, es⟩ | ⟨s, hs, es⟩ | ⟨s, hs, es⟩
      · have ei := congrArg Complex.im es
        rw [CW.zero, add_im, ofReal_im, add_zero, hpim, i0'] at ei
        linarith
      · have : v 0 ∈ Pw '' Icc 0 1 := ⟨s, hs, es⟩
        rw [Pwimg] at this
        rcases this with (h | ⟨s', hs', es'⟩) | h
        · have := (baseW _ h).2.2
          rw [i0'] at this
          linarith
        · exact es' ▸ image_subset_range_extPath w ⟨s', wI hs', rfl⟩
        · have := (edge w W.one _ h).1
          rw [r0] at this
          linarith
      · have er := congrArg Complex.re es
        rw [add_re, ofReal_re, Pw1, hqm, r0] at er
        linarith
    · have h1 := (yoff t htI hpin).1.2
      rw [e] at h1
      exact Set.disjoint_left.1 hPv.disjoint_closure_up h1
        (above_of_subset_down hav hPv B (image_subset_range_extPath v ⟨0, i0, rfl⟩))
  have avoidw : w 0 ∉ range av → ∀ t ∈ Ioo (0 : ℝ) 1, y t ≠ w 0 := by
    intro hwv t ht e
    have htI := Ioo_subset_Icc_self ht
    have r0 : (w 0).re = 0 := by rw [W.zero]; simp
    have i0' : (w 0).im = f' := by rw [W.zero]; simp
    by_cases hpin : c.pos t ∈ range a.pos
    · have hz : w 0 ∈ range (extPath Pv) := by
        rw [← e, ypin t htI hpin]; exact mem_range_self t
      refine hwv ?_
      rcases mem_range_extPath.1 hz with ⟨s, hs, es⟩ | ⟨s, hs, es⟩ | ⟨s, hs, es⟩
      · have ei := congrArg Complex.im es
        rw [CV.zero, add_im, ofReal_im, add_zero, hpim, i0'] at ei
        linarith
      · have : w 0 ∈ Pv '' Icc 0 1 := ⟨s, hs, es⟩
        rw [Pvimg] at this
        rcases this with (h | ⟨s', hs', es'⟩) | h
        · have := (baseV _ h).2.1
          rw [i0'] at this
          linarith
        · exact es' ▸ image_subset_range_extPath v ⟨s', vI hs', rfl⟩
        · have := (edge v V.one _ h).1
          rw [r0] at this
          linarith
      · have er := congrArg Complex.re es
        rw [add_re, ofReal_re, Pv1, hqm, r0] at er
        linarith
    · have h1 := (yoff t htI hpin).1.1
      rw [e] at h1
      have dw : range aw ⊆ closure (downSet (extPath Pw)) :=
        Above.dual haw hPw D
      exact Set.disjoint_left.1 hPw.disjoint_closure_down h1
        (dw (image_subset_range_extPath w ⟨0, i0, rfl⟩))
  refine ⟨y, ⟨yc, yi, y0, yre, y1 ▸ hqm⟩, y1, fun t ht => ?_, main, avoidv, avoidw⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, y0, hpre]
    exact hm
  rcases main t ⟨h0, ht.2⟩ with ⟨⟨u, hu, e⟩, -⟩ | ⟨-, h⟩
  · exact e ▸ xlt u ⟨hu.1.le, hu.2⟩
  · exact h.2

end IGBlueprint.Lib.N77_4
