import IGBlueprint.Lib.N79_1CmnCut
import IGBlueprint.Lib.N79_1CmnTst

/-!
# Node 79.1, `CutMean`: a harmonic function which vanishes at both edges is zero
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QMarkov
open QLines
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Cmn

variable {J : AnnularCut}

theorem norm_exp_I (e : ℝ) : ‖Complex.exp ((e : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I e

/-- Near the outer edge the outer coordinate is near the circle, uniformly. -/
theorem out_near (hJ : J.marked) {ρ : ℝ} (hρ : ρ < 1) : ∃ δ > 0, ∀ w ∈ N79_2.strip J.modulus,
    ‖outChart J.outer (phys J w)‖ ≤ ρ → w.re ≤ J.modulus - δ := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨hf, hF, -, -, -, -, -, hpole, hc, h0, h1⟩ := cut_data hJ (ray_spec hJ).1 (ray_spec hJ).2
  obtain ⟨-, h⟩ := N79_2.stripDisk_edge hm hF hc inter_subset_left h0 hpole h1 hJ.2.2.2.2.2.2.2.2.2.2 _ rfl
  obtain ⟨-, -, -, -, hlim⟩ := h _ rfl
  set G : ℂ → ℂ := N79_2.stripDisk J.modulus J.map J.outer.diskChart with hG
  have href : ∀ w ∈ N79_2.strip J.modulus, (J.modulus : ℂ) - w ∈ N79_2.strip J.modulus := fun w hw => by
    show ((J.modulus : ℂ) - w).re ∈ Ioo 0 J.modulus
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hper0 : ∀ w ∈ N79_2.strip J.modulus,
      (1 - ‖G (J.modulus - (w + (2 * π : ℝ) * Complex.I))‖) = 1 - ‖G (J.modulus - w)‖ := fun w _ => by
    have e := N79_2.stripDisk_periodic J.modulus J.map J.outer.diskChart (J.modulus - (w + (2 * π : ℝ) * Complex.I))
    rw [show (J.modulus : ℂ) - (w + (2 * π : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I = J.modulus - w by ring] at e
    rw [hG, e]
  obtain ⟨δ, hδ, h⟩ := collar_uniform hm (u := fun w => 1 - ‖G (J.modulus - w)‖)
    (collar_periodic (u := fun w => 1 - ‖G (J.modulus - w)‖) hper0) (fun y => by
    have h2 : Tendsto (fun w : ℂ => (J.modulus : ℂ) - w) (𝓝[N79_2.strip J.modulus] ((y : ℂ) * Complex.I))
        (𝓝[N79_2.strip J.modulus] ((J.modulus : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall href⟩
      have h3 : Tendsto (fun w : ℂ => (J.modulus : ℂ) - w) (𝓝 ((y : ℂ) * Complex.I))
          (𝓝 ((J.modulus : ℂ) - (y : ℂ) * Complex.I)) := (continuous_const.sub continuous_id).tendsto _
      rw [show (J.modulus : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = J.modulus - (y : ℂ) * Complex.I by push_cast; ring]
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 := ((hlim (-y)).comp h2).norm
    rw [norm_exp_I] at h4
    simpa using h4.const_sub 1) (1 - ρ) (by linarith)
  refine ⟨δ, hδ, fun w hw hwρ => ?_⟩
  by_contra hcon
  have h5 := h _ (href w hw) (by rw [Complex.sub_re, Complex.ofReal_re]; linarith)
  simp only [sub_sub_cancel] at h5
  have h6 : ‖G w‖ ≤ ρ := hwρ
  have := (abs_lt.1 h5).2
  linarith

/-- Near the inner edge the inner coordinate is near the circle, uniformly. -/
theorem in_near (hJ : J.marked) {ρ : ℝ} (hρ : ρ < 1) : ∃ δ > 0, ∀ w ∈ N79_2.strip J.modulus,
    ‖inChart J (phys J w)‖ ≤ ρ → δ ≤ w.re := by
  obtain ⟨-, -, -, hper, -, -, -, hlim, -⟩ := ref_strip hJ (tipRead hJ)
  obtain ⟨δ, hδ, h⟩ := collar_uniform hJ.2.2.2.1 (u := fun w => 1 - ‖stubMap J w‖)
    (collar_periodic (u := fun w => 1 - ‖stubMap J w‖) fun w hw => by simp only [hper w hw]) (fun y => by simpa using (hlim y).const_sub 1) (1 - ρ) (by linarith)
  refine ⟨δ, hδ, fun w hw hwρ => ?_⟩
  by_contra hcon
  have h5 := (abs_lt.1 (h w hw (not_le.1 hcon))).2
  rw [in_phys hJ hw] at hwρ
  linarith

/-- The part of the window away from both edges is compact. -/
theorem isCompact_middle (hJ : J.marked) {ρ ρ' : ℝ} (hρ : ρ < 1) (hρ' : ρ' < 1) :
    IsCompact {z ∈ points J.window | ‖inChart J z‖ ≤ ρ ∧ ‖outChart J.outer z‖ ≤ ρ'} := by
  obtain ⟨δ, hδ, h1⟩ := in_near hJ hρ
  obtain ⟨δ', hδ', h2⟩ := out_near hJ hρ'
  obtain ⟨hd, -, him⟩ := phys_props hJ
  set B : Set ℂ := (Icc δ (J.modulus - δ')) ×ℂ (Icc 0 (2 * π)) with hB
  have hBs : B ⊆ N79_2.strip J.modulus := fun w hw => ⟨hδ.trans_le hw.1.1, hw.1.2.trans_lt (by linarith)⟩
  have hBi : phys J '' B ⊆ points J.window := him ▸ image_mono hBs
  have hK : IsCompact (phys J '' B) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (hd.continuousOn.mono hBs)
  have e : {z ∈ points J.window | ‖inChart J z‖ ≤ ρ ∧ ‖outChart J.outer z‖ ≤ ρ'} =
      phys J '' B ∩ {z | ‖inChart J z‖ ≤ ρ ∧ ‖outChart J.outer z‖ ≤ ρ'} := by
    refine Subset.antisymm (fun z hz => ⟨?_, hz.2⟩) fun z hz => ⟨hBi hz.1, hz.2⟩
    obtain ⟨w, hw, hwi, rfl⟩ := phys_turn hJ hz.1
    exact ⟨w, ⟨⟨h1 w hw hz.2.1, h2 w hw hz.2.2⟩, hwi⟩, rfl⟩
  have c1 : ContinuousOn (fun z => ‖inChart J z‖) (phys J '' B) := ((chart_in hJ).diff.continuousOn.mono hBi).norm
  have c2 : ContinuousOn (fun z => ‖outChart J.outer z‖) (phys J '' B) := ((chart_out hJ).diff.continuousOn.mono hBi).norm
  rw [e]
  have h3 := c1.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Iic (a := ρ))
  have h4 := c2.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Iic (a := ρ'))
  refine hK.of_isClosed_subset ?_ inter_subset_left
  have e2 : phys J '' B ∩ {z | ‖inChart J z‖ ≤ ρ ∧ ‖outChart J.outer z‖ ≤ ρ'} =
      (phys J '' B ∩ (fun z => ‖inChart J z‖) ⁻¹' Iic ρ) ∩ (phys J '' B ∩ (fun z => ‖outChart J.outer z‖) ⁻¹' Iic ρ') := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic]; tauto
  rw [e2]
  exact h3.inter h4

theorem nonpos_of_edges (hJ : J.marked) {v : ℂ → ℝ} (hv : Harmonic (points J.window) v)
    (h1 : EdgeZero J.window (inChart J) v) (h2 : EdgeZero J.window (outChart J.outer) v) :
    ∀ z ∈ points J.window, v z ≤ 0 := by
  have hc := chart_out hJ
  set d := outChart J.outer with hd
  set w : ℂ → ℝ := fun x => v (back J.window d x) with hw
  have hO : IsOpen (d '' points J.window) := isOpen_img hc.diff hc.inj
  have hwh : InnerProductSpace.HarmonicOnNhd w (d '' points J.window) := fun x hx =>
    harmonicAt_comp_of_analyticAt J.window.isOpen hv
      ((back_diff hc.diff hc.inj).analyticAt (hO.mem_nhds hx)) (back_mem hx)
  have hb : Bornology.IsBounded (d '' points J.window) := Metric.isBounded_ball.subset hc.maps.image_subset
  have h := N11_1FinMax.harm_max hO hb hwh fun x hx η hη => by
    obtain ⟨ρ, hρ, h3⟩ := h1 η hη
    obtain ⟨ρ', hρ', h4⟩ := h2 η hη
    set K := {z ∈ points J.window | ‖inChart J z‖ ≤ ρ ∧ ‖outChart J.outer z‖ ≤ ρ'} with hKdef
    have hK : IsCompact K := isCompact_middle hJ hρ hρ'
    have hKW : K ⊆ points J.window := fun z hz => hz.1
    have hdK : IsClosed (d '' K) := (hK.image_of_continuousOn (hc.diff.continuousOn.mono hKW)).isClosed
    have hx' : x ∉ d '' K := fun h => (hO.frontier_eq ▸ hx).2 (image_mono hKW h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hdK.isOpen_compl.mem_nhds hx'), self_mem_nhdsWithin] with y hy hyO
    have hyW := back_mem hyO
    have hyK : back J.window d y ∉ K := fun h => hy ⟨_, h, chart_back hyO⟩
    by_cases h5 : ‖inChart J (back J.window d y)‖ ≤ ρ
    · have h6 : ρ' < ‖outChart J.outer (back J.window d y)‖ := not_le.1 fun h => hyK ⟨hyW, h5, h⟩
      exact (le_abs_self _).trans (h4 _ hyW h6).le
    · exact (le_abs_self _).trans (h3 _ hyW (not_le.1 h5)).le
  intro z hz
  have h3 := h (d z) (mem_image_of_mem d hz)
  simpa only [hw, back_chart hc.inj hz] using h3

/-- **A harmonic function which tends to 0 at both edges of the window of a marked cut is 0.** -/
theorem zero_of_edges (hJ : J.marked) {v : ℂ → ℝ} (hv : Harmonic (points J.window) v)
    (h1 : EdgeZero J.window (inChart J) v) (h2 : EdgeZero J.window (outChart J.outer) v) :
    ∀ z ∈ points J.window, v z = 0 := by
  have hneg {d : ℂ → ℂ} (h : EdgeZero J.window d v) : EdgeZero J.window d fun z => -v z := fun ε hε => by
    obtain ⟨ρ, h3, h4⟩ := h ε hε
    exact ⟨ρ, h3, fun z hz hr => by rw [abs_neg]; exact h4 z hz hr⟩
  intro z hz
  refine le_antisymm (nonpos_of_edges hJ hv h1 h2 z hz) ?_
  have h3 := nonpos_of_edges hJ (v := fun z => -v z) (fun z hz => (hv z hz).neg) (hneg h1) (hneg h2) z hz
  linarith

end IGBlueprint.Lib.N79_1Cmn
