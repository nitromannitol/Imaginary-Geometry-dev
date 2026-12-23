import IGBlueprint.Lib.N27_3K7Def
import IGBlueprint.Lib.N27_3K3
import IGBlueprint.Lib.N27_3FinSpot
import IGBlueprint.Lib.N28_2FinMove

/-!
# Node 27.3, piece K7: the field at a common tip and the field of one word

`tip_comparison`: a field whose mean has at the origin of a chart the boundary behaviour of a free root is, read in
the chart and up to a constant, comparable with the field of the word with one far mark. `transfer`: null sets of
the field of the word give null sets of the field in the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_3K3 (Rg cone isOpen_Rg points_win_Rg Rg_sub convex_cone closure_Rg_real closure_near)
open IGBlueprint.Lib.N27_1Fin (Clear)

/-- The observation window of the corridor at the origin. -/
def Obs (r : ℝ) (n : ℕ) : Window := win (Rg 0 r n)

theorem points_Obs (r : ℝ) (n : ℕ) : points (Obs r n) = Rg 0 r n := points_win_Rg 0 r n

theorem Obs_H (r : ℝ) (n : ℕ) : points (Obs r n) ⊆ H := by rw [points_Obs]; exact Rg_sub

theorem Rg_zero (r : ℝ) (n : ℕ) : Rg 0 r n = cone 0 r n := union_self _

theorem Obs_region {r : ℝ} (hr : 0 < r) (n : ℕ) : IsRegion (points (Obs r n)) := by
  rw [points_Obs]
  refine ⟨isOpen_Rg 0 r n, ?_⟩
  rw [Rg_zero]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨⟨Complex.I, by simp, by simp; linarith, ?_⟩, (convex_cone 0 r n).isPreconnected⟩
  simp; linarith

theorem Obs_bounded {r : ℝ} (n : ℕ) : Bornology.IsBounded (points (Obs r n)) := by
  rw [points_Obs, Rg_zero]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine (isBounded_iff_forall_norm_le).2 ⟨(r + (n + 1) * (n + 2)) + (n + 2), ?_⟩
  rintro z ⟨h1, h2, h3⟩
  rw [sub_zero] at h3
  have h5 : (n + 1) * z.im ≤ (n + 1) * ((n : ℝ) + 2) := by gcongr
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_pos h1]; linarith

theorem meas_pull {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) :
    Measurable (pullAdd V f b : Fld U → Fld V) := by
  obtain ⟨P, -, hP, -⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

section Corridor

variable {V : Window} {ψ : ℂ → ℂ} {α : ℂ → ℝ} {δ : ℝ}

/-- The half-plane as a corridor at the origin. -/
theorem tip_fits (hV : Greenian V) (dψ : DifferentiableOn ℂ ψ H) (iψ : InjOn ψ H) (mψ : MapsTo ψ H (points V))
    (hα : Lift H ψ α) {r : ℝ} (hr : 0 < r) (hrδ : r < δ)
    (hp : ∀ t : ℝ, |t| < δ → ∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), ψ u ∉ L) (n : ℕ) :
    (⟨hWin, Obs r n, 0, r / 2, ψ, α⟩ : Corridor).fits V := by
  have hcon : ∀ x : ℝ, |x| < r → x ∈ interior (Corridor.contacts ⟨hWin, Obs r n, 0, r / 2, ψ, α⟩) := fun x hx => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds (show x ∈ (fun x => |x|) ⁻¹' Iio r from hx)]
      with y hy
    show (y : ℂ) ∈ closure (points (Obs r n))
    rw [points_Obs]; exact closure_near (Or.inl hy)
  refine ⟨hV, ⟨QuantumZipper.isOpen_H, (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩⟩,
    subset_rfl, Obs_region hr n, (Obs_bounded n).isCompact_closure, inter_subset_right, Obs_H r n,
    (show (0 : ℝ) ≠ r / 2 by linarith), hcon 0 (by simpa using hr),
    hcon (r / 2) (by rw [abs_of_pos (by linarith)]; linarith), dψ, iψ, mψ, hα, fun x hx => ?_⟩
  have hx' : (x : ℂ) ∈ closure (Rg 0 r n) := by rw [← points_Obs]; exact hx
  have h1 : |x| ≤ r := by
    rcases closure_Rg_real hx' with h | h
    · exact h
    · simpa using h
  have h2 := abs_le.1 h1
  exact ⟨δ - r, by linarith, inter_subset_right, fun t ht => hp t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩

/-- The field moved by a constant. -/
def mv (V : Window) (c : ℝ) (h : Fld V) : Fld V := pullAdd V (fun w => w + 0) (fun _ => c) h

theorem measurable_mv {V : Window} (c : ℝ) : Measurable (mv V c) :=
  N28_2Fin.measurable_moveField (V := V) (U := V) (z := 0) fun w hw => by rwa [add_zero]

theorem around_zero : around V 0 = V := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points (around V 0) ↔ _
  rw [N25_1Fin.mem_around, add_zero]; rfl

theorem mv_law {g : ℂ → ℝ} (hV : Greenian V) (hg : ContinuousOn g (points V)) (c : ℝ) :
    (gffLaw V g).map (mv V c) = gffLaw V fun w => g w + c := by
  have h := N28_2Fin.moveField_law (z := 0) (c := c) hV hg
  rw [around_zero] at h
  simp only [add_zero] at h
  exact h

/-- **The field at the tip is comparable with the field of the word with one far mark.** -/
theorem tip_comparison {k : ℝ} (hk : flowing k) (hV : Greenian V) {g : ℂ → ℝ} (hg : Harmonic (points V) g)
    (dψ : DifferentiableOn ℂ ψ H) (iψ : InjOn ψ H) (mψ : MapsTo ψ H (points V)) (hα : Lift H ψ α) {r : ℝ}
    (hr : 0 < r) (hrδ : r < δ) (hδ : δ ≤ 1)
    (hp : ∀ t : ℝ, |t| < δ → ∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), ψ u ∉ L) {c : ℝ}
    (hm : ∀ t : ℝ, |t| < δ → Tendsto (fun u => g (ψ u) - chi k * α u - heights k c 0 u) (𝓝[H] (t : ℂ)) (𝓝 0))
    (n : ℕ) :
    Equivalent ((gffLaw V fun w => g w + -c).map (coordField (Obs r n) ψ α (chi k)))
      (((farWord 1).field k).map (restrictField (Obs r n))) := by
  have hharm : Harmonic (points V) fun w => g w + -c := fun w hw =>
    (hg w hw).add (analyticAt_const.harmonicAt_re (f := fun _ => ((-c : ℝ) : ℂ)))
  refine N25_6Fin.corridors k hk ⟨hWin, Obs r n, 0, r / 2, ψ, α⟩ V (farWord 1) _
    (tip_fits hV dψ iψ mψ hα hr hrδ hp n) (N2_4.ordered_one zero_le_one) hharm fun x hx => ?_
  have hx' : (x : ℂ) ∈ closure (Rg 0 r n) := by rw [← points_Obs]; exact hx
  have h1 : |x| ≤ r := by
    rcases closure_Rg_real hx' with h | h
    · exact h
    · simpa using h
  have h2 := abs_le.1 h1
  refine ⟨δ - r, by linarith, fun t ht => ?_⟩
  have h3 : |t| < δ := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h4 := abs_lt.1 h3
  have a1 := (hm t h3).add ((far_clear 1).mean_tip k t ⟨by linarith, by linarith⟩)
  rw [add_zero] at a1
  refine a1.congr fun u => ?_
  show _ = g (ψ u) + -c - chi k * α u - (farWord 1).mean k u
  unfold heights
  rw [Complex.ofReal_zero, sub_zero]; ring

end Corridor

/-- **Null sets of the field of the word give null sets of the field in the domain.** -/
theorem transfer {k : ℝ} (hk : flowing k) {V Y Y' : Window} {ψ : ℂ → ℂ} {α : ℂ → ℝ} {δ r : ℝ} {n : ℕ} {c : ℝ}
    {g : ℂ → ℝ} (hV : Greenian V) (hg : Harmonic (points V) g)
    (dψ : DifferentiableOn ℂ ψ H) (iψ : InjOn ψ H) (hα : Lift H ψ α) (hr : 0 < r) (hrδ : r < δ) (hδ : δ ≤ 1)
    (hp : ∀ t : ℝ, |t| < δ → ∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), ψ u ∉ L)
    (hm : ∀ t : ℝ, |t| < δ → Tendsto (fun u => g (ψ u) - chi k * α u - heights k c 0 u) (𝓝[H] (t : ℂ)) (𝓝 0))
    (hY : points Y = ψ '' H) (hYV : Y ≤ V) (hY' : points Y' = ψ '' points (Obs r n)) {S : Set (Fld Y')}
    (hS : MeasurableSet S)
    (h : ∀ᵐ w ∂paired k (farWord 1), ∀ y : Fld Y,
      coordField (Obs r n) ψ α (chi k) y = restrictField (Obs r n) (mv hWin c w.2) → restrictField Y' y ∉ S) :
    ∀ᵐ f ∂gffLaw V g, restrictField Y' f ∉ S := by
  set O := Obs r n with hO
  have hOH : points O ⊆ H := Obs_H r n
  have hY'Y : Y' ≤ Y := fun w hw => by
    show w ∈ points Y
    rw [hY]; exact image_mono hOH (hY' ▸ hw)
  have mψ : MapsTo ψ H (points Y) := fun u hu => by rw [hY]; exact ⟨u, hu, rfl⟩
  -- the inverse chart
  set fi := Function.invFunOn ψ H with hfi
  have hl : ∀ u ∈ H, fi (ψ u) = u := fun u hu => iψ.leftInvOn_invFunOn hu
  have hdi : DifferentiableOn ℂ fi (points Y) := by
    rw [hY]; exact SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H dψ iψ hl
  have hfe : ∀ w ∈ points Y, ψ (fi w) = w := fun w hw => by
    rw [hY] at hw; obtain ⟨u, hu, rfl⟩ := hw; rw [hl u hu]
  have hfH : MapsTo fi (points Y) H := fun w hw => by
    rw [hY] at hw; obtain ⟨u, hu, rfl⟩ := hw; rw [hl u hu]; exact hu
  have hfO : MapsTo fi (points Y') (points O) := fun w hw => by
    rw [hY'] at hw; obtain ⟨u, hu, rfl⟩ := hw; rw [hl u (hOH hu)]; exact hu
  have hfii : InjOn fi (points Y) := fun z hz w hw hh => by rw [← hfe z hz, ← hfe w hw, hh]
  have hac : ContinuousOn (fun u => -chi k * α u) H := continuousOn_const.mul hα.1
  have hbc : ContinuousOn (fun w => -(-chi k * α (fi w))) (points Y) := (hac.comp hdi.continuousOn hfH).neg
  let I : Fld O → Fld Y' := pullAdd Y' fi fun w => -(-chi k * α (fi w))
  have hI : ∀ (A : Window), Y ≤ A → ∀ f : Fld A, I (coordField O ψ α (chi k) f) = restrictField Y' f := fun A hA f =>
    pull_back (hY'Y.trans hA) (dψ.mono hOH) (iψ.mono hOH) (fun u hu => hA (mψ (hOH hu))) (hac.mono hOH)
      (hdi.mono hY'Y) hfO (fun w hw => hfe w (hY'Y hw)) f
  have hIm : Measurable I := meas_pull (hdi.mono hY'Y) (hfii.mono hY'Y) hfO (hbc.mono hY'Y)
  have hcm : Measurable (coordField O ψ α (chi k) : Fld V → Fld O) :=
    meas_pull (dψ.mono hOH) (iψ.mono hOH) (fun u hu => hYV (mψ (hOH hu))) (hac.mono hOH)
  have hOw : O ≤ hWin := hOH
  -- moving a constant through the chart
  have hmv : ∀ (c' : ℝ) (f : Fld V), coordField O ψ α (chi k) (mv V c' f) = mv O c' (coordField O ψ α (chi k) f) := by
    intro c' f
    have h0 : ∀ W : Window, MapsTo (fun w : ℂ => w + 0) (points W) (points W) := fun W w hw =>
      show w + 0 ∈ _ by rwa [add_zero]
    have hd0 : ∀ W : Window, DifferentiableOn ℂ (fun w : ℂ => w + 0) (points W) := fun W => by fun_prop
    have hi0 : ∀ W : Window, InjOn (fun w : ℂ => w + 0) (points W) := fun W => (add_left_injective _).injOn
    unfold coordField mv
    rw [N4_6FieldCompose.pullAdd_comp (hd0 V) (hi0 V) (h0 V) continuousOn_const (dψ.mono hOH) (iψ.mono hOH)
        (fun u hu => hYV (mψ (hOH hu))) (hac.mono hOH),
      N4_6FieldCompose.pullAdd_comp (dψ.mono hOH) (iψ.mono hOH) (fun u hu => hYV (mψ (hOH hu))) (hac.mono hOH)
        (hd0 O) (hi0 O) (h0 O) continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun u _ => ?_) fun u _ => ?_
    · show ψ u + 0 = ψ (u + 0)
      rw [add_zero, add_zero]
    · show c' + -chi k * α u = -chi k * α (u + 0) + c'
      rw [add_zero]; ring
  have hmr : ∀ f : HField, restrictField O (mv hWin c f) = mv O c (restrictField O f) := by
    intro f
    have h0 : ∀ W : Window, MapsTo (fun w : ℂ => w + 0) (points W) (points W) := fun W w hw =>
      show w + 0 ∈ _ by rwa [add_zero]
    have hd0 : ∀ W : Window, DifferentiableOn ℂ (fun w : ℂ => w + 0) (points W) := fun W => by fun_prop
    have hi0 : ∀ W : Window, InjOn (fun w : ℂ => w + 0) (points W) := fun W => (add_left_injective _).injOn
    unfold mv
    rw [N25_6Fin.pullAdd_restr (hd0 O) (hi0 O) (h0 O) hOw continuousOn_const, ← pullAdd_self hOw,
      N4_6FieldCompose.pullAdd_comp (g := fun z => z) (hd0 hWin) (hi0 hWin) (h0 hWin) continuousOn_const
        differentiableOn_id (injOn_id _) (fun u hu => hOw hu) continuousOn_const]
    exact N4_6FieldRead.pullAdd_congr_on _ (fun u _ => rfl) fun u _ => add_zero _
  have hE := tip_comparison hk hV hg dψ iψ (fun u hu => hYV (mψ hu)) hα hr hrδ hδ hp hm n
  have hgc : ContinuousOn g (points V) := fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
  -- the null set in the chart
  set S' : Set (Fld O) := (fun f => I (mv O c f)) ⁻¹' S with hS'
  have hS'm : MeasurableSet S' := (hIm.comp (measurable_mv c)) hS
  have h1 : ∀ᵐ f ∂((farWord 1).field k).map (restrictField O), f ∉ S' := by
    have hrm : Measurable (restrictField O : HField → Fld O) := N37_3.measurable_restrictField hOw
    rw [← N37_3.paired_snd hk.1 (show (farWord 1).ordered from N2_4.ordered_one zero_le_one), Measure.map_map hrm measurable_snd]
    refine (ae_map_iff (hrm.comp measurable_snd).aemeasurable hS'm.compl).2 ?_
    filter_upwards [h] with ⟨_, h₀⟩ h1
    show I (mv O c (restrictField O h₀)) ∉ S
    rw [← hmr]
    -- a field in the domain with this chart
    let y : Fld Y := pullAdd Y fi (fun w => -(-chi k * α (fi w))) (mv hWin c h₀)
    have hy : coordField O ψ α (chi k) y = restrictField O (mv hWin c h₀) := by
      have h2 := N4_6FieldCompose.pullAdd_comp (U := hWin) hdi hfii hfH hbc (dψ.mono hOH) (iψ.mono hOH)
        (fun u hu => mψ (hOH hu)) (hac.mono hOH) (mv hWin c h₀)
      show pullAdd O ψ _ y = _
      rw [h2, ← pullAdd_self hOw]
      refine N4_6FieldRead.pullAdd_congr_on _ (fun u hu => hl u (hOH hu)) fun u hu => ?_
      show -(-chi k * α (fi (ψ u))) + -chi k * α u = 0
      rw [hl u (hOH hu)]; ring
    rw [← hy, hI Y le_rfl y]
    exact h1 y hy
  have h2 := ae_of_ae_map hcm.aemeasurable (hE.1.ae_le h1)
  rw [← mv_law hV hgc] at h2
  filter_upwards [ae_of_ae_map (measurable_mv _).aemeasurable h2] with f h3 h4
  refine h3 ?_
  show I (mv O c (coordField O ψ α (chi k) (mv V (-c) f))) ∈ S
  rw [← hmv]
  have h5 : mv V c (mv V (-c) f) = f := by
    unfold mv
    have h0 : MapsTo (fun w : ℂ => w + 0) (points V) (points V) := fun w hw =>
      show w + 0 ∈ _ by rwa [add_zero]
    rw [N4_6FieldCompose.pullAdd_comp (by fun_prop) (add_left_injective _).injOn h0 continuousOn_const
      (by fun_prop) (add_left_injective _).injOn h0 continuousOn_const]
    refine Eq.trans (N4_6FieldRead.pullAdd_congr_on (g := fun z => z) (b := fun _ => 0) _ (fun u _ => ?_) fun u _ => ?_)
      ((pullAdd_self le_rfl f).trans (N28_2Fin.restrict_self f))
    · show u + 0 + 0 = u
      rw [add_zero, add_zero]
    · show -c + c = 0
      ring
  rw [h5, hI V hYV f]
  exact h4

end IGBlueprint.Lib.N27_3K7
