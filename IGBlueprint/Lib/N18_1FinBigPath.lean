import IGBlueprint.Lib.N18_1FinStep
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N9_4FinRatio

/-!
# Node 18.1: the path of a function on the half-line

`gF g` is the traversal of `gPath g` on `[0, 1]`. It is continuous for a continuous `g` which tends
to infinity, does not feel a change of clock (`gPath_comp`), and turns into the traversal of
`t ↦ -1 / g (1/t)` under the exchange of the ends (`gPath_flip`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_1F (J)

local notation "I" => unitInterval

/-- The stage which carries a function. -/
def gSt (g : ℝ≥0 → ℂ) : Stage := { W := fun _ => 0, V := fun _ _ _ => 0, life := ⊤, η := g }

/-- The traversal on `[0, 1]`. -/
def gF (g : ℝ≥0 → ℂ) : ℝ → Sph := (gSt g).fromTime

variable {g : ℝ≥0 → ℂ}

theorem gPath_eq : gPath g = Curve.ofFun (gF g) := rfl

theorem gF_lt {u : ℝ} (hu : u < 1) : gF g u = pt (g (u / (1 - u)).toNNReal) := by
  simp [gF, gSt, Stage.fromTime, hu]

theorem gF_one : gF g 1 = pole := by
  simp [gF, gSt, Stage.fromTime, Stage.endPoint]

theorem gF_zero (h0 : g 0 = 0) : gF g 0 = pt 0 := by
  rw [gF_lt zero_lt_one]; simp [h0]

theorem tendsto_pole (hl : Tendsto (fun t => ‖g t‖) atTop atTop) :
    Tendsto (fun t => pt (g t)) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun z : ℂ => pt z) (Bornology.cobounded ℂ) (𝓝 pole) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact h1.comp (tendsto_norm_atTop_iff_cobounded.1 hl)

theorem gF_cont (hc : Continuous g) (hl : Tendsto (fun t => ‖g t‖) atTop atTop) :
    ContinuousOn (gF g) I := by
  refine PathMeasurable.fromTime_continuousOn_of (a := gSt g) hc ?_
  have : (gSt g).endPoint = pole := by simp [gSt, Stage.endPoint]
  rw [this]
  exact tendsto_pole hl

theorem gPath_raw (hF : ContinuousOn (gF g) I) : gPath g = Curve.ofRaw (N1_1.rawOf hF) :=
  N1_1.ofFun_eq_rawOf hF

/-! ### The clock of the traversal -/

theorem ratio_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1) :
    (u / (1 - u)).toNNReal < (v / (1 - v)).toNNReal := by
  rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (div_nonneg hu (by linarith)),
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem ratio_cl (t : ℝ≥0) : (((t : ℝ) / (1 + t)) / (1 - (t : ℝ) / (1 + t))).toNNReal = t := by
  have h : (0 : ℝ) < 1 + t := by positivity
  have : ((t : ℝ) / (1 + t)) / (1 - (t : ℝ) / (1 + t)) = t := by field_simp; ring_nf
  rw [this, Real.toNNReal_coe]

theorem cl_ratio {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1) :
    (((u / (1 - u)).toNNReal : ℝ≥0) : ℝ) / (1 + ((u / (1 - u)).toNNReal : ℝ≥0)) = u := by
  have h : 0 < 1 - u := by linarith
  rw [Real.coe_toNNReal _ (div_nonneg hu h.le)]
  field_simp
  ring_nf

theorem cl_lt (t : ℝ≥0) : (t : ℝ) / (1 + t) < 1 := by
  rw [div_lt_one (by positivity)]; linarith

theorem cl_mono {s t : ℝ≥0} (h : s < t) : (s : ℝ) / (1 + s) < (t : ℝ) / (1 + t) := by
  have h' : (s : ℝ) < t := h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The change of clock of `[0, 1]` which belongs to one of the half-line. -/
def sw (e : ℝ≥0 ≃o ℝ≥0) (u : I) : I :=
  if (u : ℝ) < 1 then ⟨((e ((u : ℝ) / (1 - u)).toNNReal : ℝ≥0) : ℝ) / (1 + (e ((u : ℝ) / (1 - u)).toNNReal : ℝ≥0)),
    by positivity, (cl_lt _).le⟩ else 1

theorem sw_lt (e : ℝ≥0 ≃o ℝ≥0) {u : I} (hu : (u : ℝ) < 1) :
    (sw e u : ℝ) = ((e ((u : ℝ) / (1 - u)).toNNReal : ℝ≥0) : ℝ) / (1 + (e ((u : ℝ) / (1 - u)).toNNReal : ℝ≥0)) := by
  unfold sw; rw [ite_eq_left hu]

theorem sw_one (e : ℝ≥0 ≃o ℝ≥0) {u : I} (hu : ¬ (u : ℝ) < 1) : sw e u = 1 := by
  unfold sw; rw [ite_eq_right hu]

theorem sw_mono (e : ℝ≥0 ≃o ℝ≥0) : StrictMono (sw e) := by
  intro u v huv
  have huv' : (u : ℝ) < v := huv
  have hu1 : (u : ℝ) < 1 := huv'.trans_le v.2.2
  show (sw e u : ℝ) < sw e v
  rw [sw_lt e hu1]
  by_cases hv : (v : ℝ) < 1
  · rw [sw_lt e hv]
    exact cl_mono (e.strictMono (ratio_mono u.2.1 huv' hv))
  · rw [sw_one e hv]; exact cl_lt _

theorem sw_surj (e : ℝ≥0 ≃o ℝ≥0) : Function.Surjective (sw e) := by
  intro v
  by_cases hv : (v : ℝ) < 1
  · set t := e.symm ((v : ℝ) / (1 - v)).toNNReal with ht
    refine ⟨⟨(t : ℝ) / (1 + t), by positivity, (cl_lt _).le⟩, Subtype.ext ?_⟩
    rw [sw_lt e (cl_lt t)]
    show ((e (((t : ℝ) / (1 + t)) / (1 - (t : ℝ) / (1 + t))).toNNReal : ℝ≥0) : ℝ) /
      (1 + (e (((t : ℝ) / (1 + t)) / (1 - (t : ℝ) / (1 + t))).toNNReal : ℝ≥0)) = v
    rw [ratio_cl, ht, e.apply_symm_apply, cl_ratio v.2.1 hv]
  · refine ⟨1, ?_⟩
    rw [sw_one e (by simp)]
    exact Subtype.ext (le_antisymm (not_lt.1 hv) v.2.2)

/-- **The path does not feel a change of clock.** -/
theorem gPath_comp (hF : ContinuousOn (gF g) I) (e : ℝ≥0 ≃o ℝ≥0) (hF' : ContinuousOn (gF (g ∘ e)) I) :
    gPath (g ∘ e) = gPath g := by
  rw [gPath_raw hF, gPath_raw hF']
  refine Quot.sound (le_antisymm ?_ (CurveBorel.matchCost_nonneg _ _))
  let s : I ≃o I := StrictMono.orderIsoOfSurjective (sw e) (sw_mono e) (sw_surj e)
  have hs : ∀ u, s u = sw e u := fun u => rfl
  refine (CurveBorel.matchCost_le_mc _ _ s).trans (CurveBorel.mc_le _ _ _ fun u => ?_)
  have : N1_1.rawOf hF' u = N1_1.rawOf hF (s u) := by
    show gF (g ∘ e) u = gF g (s u)
    rw [hs]
    by_cases hu : (u : ℝ) < 1
    · rw [gF_lt hu, gF_lt (by rw [sw_lt e hu]; exact cl_lt _), sw_lt e hu, ratio_cl]; rfl
    · have h1 : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.1 hu)
      rw [sw_one e hu, h1]
      show gF (g ∘ e) 1 = gF g 1
      rw [gF_one, gF_one]
  rw [this, CurveBorel.sdist_self]

/-! ### The exchange of the ends -/

/-- The function of the reversed path. -/
def gJ (g : ℝ≥0 → ℂ) : ℝ≥0 → ℂ := fun t => J (g t⁻¹)

/-- **The exchange of the ends in the clock of the half-line.** -/
theorem gPath_flip (h0 : g 0 = 0) (hne : ∀ t, 0 < t → g t ≠ 0) (hF : ContinuousOn (gF g) I)
    (hF' : ContinuousOn (gF (gJ g)) I) : gPath (gJ g) = changeEnds (gPath g) := by
  rw [gPath_raw hF, gPath_raw hF', N6_5Fin.changeEnds_cmap, N17_2Rev.rev_ofRaw, N1_1.cmap_ofRaw]
  congr 1
  ext u
  rw [N1_1.rawMap_apply, N17_2Rev.revRaw_apply]
  show gF (gJ g) u = exchange (gF g (unitInterval.symm u : ℝ))
  rw [unitInterval.coe_symm_eq]
  rcases eq_or_lt_of_le u.2.1 with h | h
  · rw [← h, sub_zero, gF_one, N6_3.exchange_pole, gF_zero]
    simp [gJ, h0, J]
  rcases eq_or_lt_of_le u.2.2 with h1 | h1
  · rw [h1, sub_self, gF_one, gF_zero h0, N7_1C.exchange_zero]
  · have h2 : 0 < 1 - (u : ℝ) := by linarith
    rw [gF_lt h1, gF_lt (by linarith), N6_3.exchange_pt (hne _ ?_)]
    · show pt (-(g _)⁻¹) = _
      congr 4
      rw [← Real.toNNReal_inv, inv_div]
      congr 1; ring_nf
    · rw [Real.toNNReal_pos]; exact div_pos h2 (by linarith)

/-! ### Big chords -/

section BigChord

variable (hg : Big g)
include hg

theorem Big.fcont : ContinuousOn (gF g) I := gF_cont hg.cont hg.lim

theorem Big.ne {t : ℝ≥0} (ht : 0 < t) : g t ≠ 0 := fun h => by
  have := hg.pos t ht
  rw [h] at this; simp at this

theorem Big.finj : InjOn (gF g) I := by
  have key : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 → gF g u ≠ gF g v := by
    intro u v hu huv hv
    rw [gF_lt (huv.trans_le hv)]
    rcases hv.lt_or_eq with h | h
    · rw [gF_lt h]
      intro e
      exact (ratio_mono hu huv h).ne (hg.inj (OnePoint.coe_injective e))
    · rw [h, gF_one]; exact OnePoint.coe_ne_infty _
  intro u hu v hv e
  rcases lt_trichotomy u v with h | h | h
  · exact absurd e (key hu.1 h hv.2)
  · exact h
  · exact absurd e.symm (key hv.1 h hu.2)

theorem Big.fopen {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : gF g u ∈ half := by
  rw [gF_lt hu.2]
  exact ⟨_, hg.pos _ (Real.toNNReal_pos.2 (div_pos hu.1 (by linarith [hu.2]))), rfl⟩

/-- **A big chord is a middle chord.** -/
theorem Big.middle : Middle (gPath g) := by
  obtain ⟨ψ, hψ, hr⟩ := N29_7Fin.run_ofFun hg.fcont hg.finj
  rw [← gPath_eq] at hr
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hs : (gPath g).run 0 = pt 0 := by rw [hr 0 h0, hψ.zero, gF_zero hg.zero]
  have hf : (gPath g).run 1 = pole := by rw [hr 1 h1, hψ.one, gF_one]
  have ho : (gPath g).openTrace ⊆ half := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hr u (Ioo_subset_Icc_self hu)]
    exact hg.fopen (hψ.maps' hu)
  have hsub : (gPath g).trace ⊆ closure half := by
    have hI : I = closure (Ioo (0 : ℝ) 1) := (closure_Ioo zero_ne_one).symm
    rintro _ ⟨u, hu, rfl⟩
    rw [hr u hu]
    replace hu := hψ.maps hu
    have hc : ContinuousWithinAt (gF g) (Ioo 0 1) (ψ u) :=
      (hg.fcont _ hu).mono Ioo_subset_Icc_self
    refine closure_mono ?_ (hc.mem_closure_image (by rw [← hI]; exact hu))
    rintro _ ⟨v, hv, rfl⟩
    exact hg.fopen hv
  refine ⟨⟨hs, hf, hsub⟩, fun u hu v hv e => ?_, ho⟩
  rw [hr u hu, hr v hv] at e
  exact hψ.mono.injOn hu hv (hg.finj (hψ.maps hu) (hψ.maps hv) e)

/-- **The reversal of a big chord is a big chord.** -/
theorem Big.flip : Big (gJ g) := by
  have hz : gJ g 0 = 0 := by simp [gJ, hg.zero, J]
  have hJ : ∀ t, 0 < t → J (gJ g t) = g t⁻¹ := fun t ht =>
    N7_1F.J_J (hg.ne (inv_pos.2 ht))
  refine ⟨?_, ?_, hz, fun t ht => ?_, ?_, fun R => ?_, fun R => ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
    · subst h
      rw [ContinuousAt, hz, tendsto_zero_iff_norm_tendsto_zero]
      have he : (fun t => ‖gJ g t‖) = fun t => ‖g t⁻¹‖⁻¹ := funext fun t => by
        simp [gJ, J, norm_inv]
      rw [he, ← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨?_, ?_⟩
      · refine (hg.lim.comp ?_).inv_tendsto_atTop
        have : (𝓝[≠] (0 : ℝ≥0)) = 𝓝[>] 0 := by
          congr 1; ext x; simp [pos_iff_ne_zero]
        rw [this]
        exact tendsto_inv_nhdsGT_zero
      · rw [tendsto_pure_left]
        intro s hs
        have : ‖g (0 : ℝ≥0)⁻¹‖⁻¹ = 0 := by simp [hg.zero]
        rw [this]; exact mem_of_mem_nhds hs
    · have h1 : ContinuousAt (fun t : ℝ≥0 => g t⁻¹) t :=
        hg.cont.continuousAt.comp (continuousAt_inv₀ h.ne')
      exact (h1.inv₀ (hg.ne (inv_pos.2 h))).neg
  · intro s t h
    have h1 : g s⁻¹ = g t⁻¹ := inv_injective (neg_injective h)
    exact inv_injective (hg.inj h1)
  · exact N7_1F.J_mem (hg.pos _ (inv_pos.2 ht))
  · have h1 : Tendsto (fun t : ℝ≥0 => ‖g t⁻¹‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Tendsto (fun t : ℝ≥0 => ‖g t⁻¹‖) atTop (𝓝 ‖g 0‖) :=
          (hg.cont.norm.tendsto 0).comp tendsto_inv_atTop_zero
        rwa [hg.zero, norm_zero] at h2
      · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
        exact norm_pos_iff.2 (hg.ne (inv_pos.2 ht))
    refine h1.inv_tendsto_nhdsGT_zero.congr fun t => ?_
    simp [gJ, J, norm_inv]
  · obtain ⟨t, ht, h⟩ := hg.bot R
    exact ⟨t⁻¹, by simpa [gJ] using h⟩
  · obtain ⟨t, h⟩ := hg.top (max R 1)
    have ht : 0 < t := by
      rcases eq_or_lt_of_le (zero_le (a := t)) with h' | h'
      · rw [← h', hg.zero] at h
        have := (le_max_right R 1).trans h
        norm_num at this
      · exact h'
    refine ⟨t⁻¹, inv_pos.2 ht, ?_⟩
    rw [hJ _ (inv_pos.2 ht), inv_inv]
    exact (le_max_left _ _).trans h

end BigChord

/-- **Big chords are middle chords, and their reversals are big chords.** -/
theorem bigFlip : BigFlip := fun g hg => ⟨hg.middle, gJ g, hg.flip,
  gPath_flip hg.zero (fun _ => hg.ne) hg.fcont hg.flip.fcont⟩

end IGBlueprint.Lib.N18_1Fin
