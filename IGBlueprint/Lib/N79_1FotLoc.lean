import IGBlueprint.S52DimensionData
import IGBlueprint.Lib.N79_1PosStaCodA
import IGBlueprint.Lib.N52_1FinNull
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Node 79.1, second line: nullity on a side of a line, read in a rectangle

`box_null`: let `φ` map the rectangle `0 < re w < s`, `|im w| < b` conformally into one side of the line `a`, continuously up to the left edge. If `E` is closed and has
harmonic measure zero from both sides of `a`, then almost no point of the left edge is sent to `E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Pos IGBlueprint.Lib.N79_1PosSta

/-- The open rectangle and its closure. -/
def box (s b : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 s ∧ |w.im| < b}
def cbox (s b : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 s ∧ |w.im| ≤ b}

/-- A point of the closed half-plane is near `x` when its image is near `F x`. -/
theorem ext_pull {F : SphereMap} (hc : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) {x : Sph} (hx : x ∈ closure half) :
    comap F (𝓝 (F x)) ⊓ 𝓟 (closure half) ≤ 𝓝 x := by
  set l := comap F (𝓝 (F x)) ⊓ 𝓟 (closure half) with hl
  refine (isClosed_closure (s := half)).isCompact.le_nhds_of_unique_clusterPt (le_principal_iff.1 inf_le_right) fun y hy hcy => ?_
  refine hi hy hx ?_
  have h1 : Tendsto F (𝓝 y ⊓ l) (𝓝 (F y)) := (hc y hy).mono_left (inf_le_inf_left _ inf_le_right)
  have : NeBot (𝓝 y ⊓ l) := hcy
  exact tendsto_nhds_unique h1 ((tendsto_comap.mono_left inf_le_left).mono_left inf_le_right)

theorem box_eq {s b : ℝ} : par s 0 0 b = box s b := by
  ext w; simp [par, box, hgt]

theorem box_sub {s b : ℝ} : box s b ⊆ cbox s b := fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2.le⟩

theorem isClosed_cbox {s b : ℝ} : IsClosed (cbox s b) :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_le Complex.continuous_im.abs continuous_const)

theorem isOpen_box {s b : ℝ} : IsOpen (box s b) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem isCompact_cbox {s b : ℝ} : IsCompact (cbox s b) := by
  refine isCompact_of_isClosed_isBounded isClosed_cbox (isBounded_iff_forall_norm_le.2 ⟨|s| + |b|, fun w hw => ?_⟩)
  refine (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add ?_ (hw.2.trans (le_abs_self b)))
  rw [abs_of_nonneg hw.1.1]; exact hw.1.2.trans (le_abs_self s)

theorem box_null {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {φ : ℂ → ℂ} (hc : ContinuousOn φ (cbox s b)) (hd : DifferentiableOn ℂ φ (box s b))
    (hi : InjOn φ (box s b)) {a : Passage} {E : Set ℂ} (hE : IsClosed E) (hn : a.harmonicNull E)
    (hside : φ '' box s b ⊆ a.above ∨ φ '' box s b ⊆ a.below) :
    volume {t : ℝ | |t| < b ∧ φ (-(t * Complex.I)) ∈ E} = 0 := by
  obtain ⟨F, hF, hFi, -, hF1, hF2⟩ := N79_1PosSta.narrow hs hb 0 0
  rw [box_eq] at hF
  have hHo : IsOpen H := N1_1.isOpen_H
  have hmH : ∀ {z : ℂ}, z ∈ H → pt z ∈ half := fun hz => mem_image_of_mem pt hz
  have hbv : ∀ {z : ℂ}, z ∈ H → ∃ w ∈ box s b, F (pt z) = pt w := fun hz => by
    obtain ⟨w, hw, e⟩ := hF.1.2.2.1.mapsTo (hmH hz); exact ⟨w, hw, e.symm⟩
  set u : ℂ → ℂ := localCoord F with hu
  have huF : ∀ {z : ℂ}, z ∈ H → F (pt z) = pt (u z) ∧ u z ∈ box s b := fun {z} hz => by
    obtain ⟨w, hw, e⟩ := hbv hz
    have : u z = w := by show value (F (pt z)) = w; rw [e]; rfl
    rw [this]; exact ⟨e, hw⟩
  have hud : DifferentiableOn ℂ u H := fun z hz =>
    (hF.1.2.2.2.2 z (hmH hz) (by rw [(huF hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hui : InjOn u H := fun z hz w hw e => OnePoint.coe_injective (hF.1.2.2.1.injOn (hmH hz) (hmH hw) ((huF hz).1.trans ((congrArg pt e).trans (huF hw).1.symm)))
  have huim : u '' H = box s b := by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact (huF hz).2) fun w hw => ?_
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hF.1.2.2.1.surjOn (mem_image_of_mem pt hw)
    exact ⟨z, hz, OnePoint.coe_injective ((huF hz).1.symm.trans e)⟩
  -- the closed half-plane goes to the closed rectangle
  have hcl : ∀ x ∈ closure half, ∃ w ∈ cbox s b, F x = pt w := fun x hx => by
    have h1 : F x ∈ closure (pt '' box s b) := (hF.2.image_closure (mem_image_of_mem F hx)) |> fun h => closure_mono hF.1.2.2.1.image_eq.subset h
    have h2 : IsClosed (pt '' cbox s b) := (isCompact_cbox.image OnePoint.continuous_coe).isClosed
    obtain ⟨w, hw, e⟩ := closure_minimal (image_mono box_sub) h2 h1
    exact ⟨w, hw, e.symm⟩
  -- the chart of the image
  set f : SphereMap := fun x => pt (φ (value (F x))) with hf
  have hfc : ContinuousOn f (closure half) := by
    refine OnePoint.continuous_coe.comp_continuousOn (hc.comp (fun x hx => ?_) fun x hx => ?_)
    · obtain ⟨w, -, e⟩ := hcl x hx
      exact (N4_5.continuousAt_value (by show F x ≠ pole; rw [e]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt (hF.2 x hx)
    · obtain ⟨w, hw, e⟩ := hcl x hx
      show value (F x) ∈ _; rw [e]; exact hw
  have hbC : IsConnected (box s b) := huim ▸ ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image u hud.continuousOn
  have hEx : Extended f half (pt '' (φ '' box s b)) := by
    refine ⟨⟨N1_2.isRegion_half, ⟨OnePoint.isOpenMap_coe _ (N24_3Fin.isOpen_image isOpen_box hd hi),
      (hbC.image φ hd.continuousOn).image pt OnePoint.continuous_coe.continuousOn⟩, ⟨?_, ?_, ?_⟩, hfc.mono subset_closure, ?_⟩, hfc⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, ⟨u z, (huF hz).2, rfl⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      exact congrArg pt (hui hz hw (hi (huF hz).2 (huF hw).2 (OnePoint.coe_injective e)))
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := huim.symm.subset hw
      exact ⟨pt z, hmH hz, rfl⟩
    · intro z hz _
      have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
      exact ((hd.differentiableAt (isOpen_box.mem_nhds (huF hz').2)).comp z (hud.differentiableAt (hHo.mem_nhds hz')))
  have hN := hn _ f hEx (hside.imp (image_mono (f := pt)) (image_mono (f := pt)))
  -- the inverse in a half disc
  set r := min s b with hr
  have hr0 : 0 < r := lt_min hs hb
  set G := (QuantumZipper.CA.univalentOPH hHo hud hui).symm with hG
  have hGd : DifferentiableOn ℂ G (u '' H) := QuantumZipper.CA.differentiableOn_univalentOPH_symm hHo hud hui
  have hG' : ∀ w ∈ box s b, G w ∈ H ∧ u (G w) = w := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := huim.symm.subset hw
    rw [show G (u z) = z from QuantumZipper.CA.univalentOPH_symm_apply_apply hHo hud hui hz]; exact ⟨hz, rfl⟩
  have key : ∀ x₀ : ℝ, |x₀| < b → volume {t : ℝ | |t - x₀| ≤ min s (b - |x₀|) / 2 ∧ φ (-(t * Complex.I)) ∈ E} = 0 := by
    intro x₀ hx₀
    set ρ := min s (b - |x₀|) with hρ
    have hρ0 : 0 < ρ := lt_min hs (by linarith)
    have hmap : MapsTo (fun z : ℂ => -(z * Complex.I)) (H ∩ ball (x₀ : ℂ) ρ) (box s b) := fun z hz => by
      have h1 : 0 < z.im := hz.1
      have h2 : ‖z - x₀‖ < ρ := mem_ball_iff_norm.1 hz.2
      have h3 := (Complex.abs_re_le_norm (z - x₀)).trans_lt h2
      have h4 := (Complex.abs_im_le_norm (z - x₀)).trans_lt h2
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h3 h4
      have h5 := h3.trans_le (min_le_right _ _)
      have h6 := h4.trans_le (min_le_left _ _)
      refine ⟨⟨by simpa using h1, ?_⟩, ?_⟩
      · simpa using (le_abs_self _).trans_lt h6
      · have : |z.re| ≤ |z.re - x₀| + |x₀| := by simpa using abs_add_le (z.re - x₀) x₀
        simpa using (by linarith : |z.re| < b)
    have hbd : ∀ t : ℝ, |t - x₀| ≤ ρ / 2 → |t| < b := fun t ht => by
      have : |t| ≤ |t - x₀| + |x₀| := by simpa using abs_add_le (t - x₀) x₀
      have := min_le_right s (b - |x₀|)
      linarith
    have hcb : ∀ t : ℝ, |t| < b → -((t : ℂ) * Complex.I) ∈ cbox s b := fun t ht => ⟨by simp [hs.le], by simpa using ht.le⟩
    have hcm : Continuous fun t : ℝ => -((t : ℂ) * Complex.I) := by fun_prop
    have hK : IsCompact {t : ℝ | |t - x₀| ≤ ρ / 2 ∧ φ (-(t * Complex.I)) ∈ E} := by
      have h1 : {t : ℝ | |t - x₀| ≤ ρ / 2} = closedBall x₀ (ρ / 2) := by ext t; simp [Real.dist_eq]
      have h2 := (hc.comp hcm.continuousOn fun t (ht : t ∈ {t : ℝ | |t - x₀| ≤ ρ / 2}) => hcb t (hbd t ht)).preimage_isClosed_of_isClosed
        (by rw [h1]; exact isClosed_closedBall) hE
      exact (h1 ▸ isCompact_closedBall x₀ (ρ / 2) : IsCompact {t : ℝ | |t - x₀| ≤ ρ / 2}).of_isClosed_subset h2 fun t ht => ht.1
    refine N52_1Fin.null_half (q := fun z => G (-(z * Complex.I))) hρ0 ?_ (fun z hz => (hG' _ (hmap hz)).1) hN hK (fun t ht => by have := ht.1; linarith) fun t ht => ?_
    · exact hGd.comp (by fun_prop) fun z hz => huim ▸ hmap hz
    -- the boundary point
    have ht' := hbd t ht.1
    have hin : pt (-((t : ℂ) * Complex.I)) ∈ F '' closure half := by
      have h1 : IsClosed (F '' closure half) := ((isClosed_closure (s := half)).isCompact.image_of_continuousOn hF.2).isClosed
      have h2 : pt '' box s b ⊆ F '' closure half := by rw [← hF.1.2.2.1.image_eq]; exact image_mono subset_closure
      have h3 : -((t : ℂ) * Complex.I) ∈ closure (box s b) := by
        refine mem_closure_of_tendsto (f := fun n : ℕ => -((t : ℂ) * Complex.I) + ((s / (n + 2) : ℝ) : ℂ)) (b := atTop) ?_ (.of_forall fun n => ?_)
        · have h4 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp h4).const_add (-((t : ℂ) * Complex.I))
        · have h5 : (0 : ℝ) < n + 2 := by positivity
          have h6 : s / ((n : ℝ) + 2) < s := div_lt_self hs (by have := n.cast_nonneg (α := ℝ); linarith)
          have h7 : 0 < s / ((n : ℝ) + 2) := div_pos hs h5
          generalize s / ((n : ℝ) + 2) = y at h6 h7
          exact ⟨⟨by simpa using h7, by simpa using h6⟩, by simpa using ht'⟩
      exact closure_minimal h2 h1 (image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h3, rfl⟩)
    have hsl : pt (-((t : ℂ) * Complex.I)) ∈ pt '' slab s 0 0 b := ⟨_, ⟨by simpa using hs, by simpa [hgt] using ht'⟩, rfl⟩
    obtain ⟨y, hy, hye⟩ := hF1 ⟨hin, hsl⟩
    have hyr : ∃ x : ℝ, y = realPt x := by
      rcases hy with ⟨z, hz, rfl⟩ | ⟨x, -, rfl⟩
      · exfalso
        have := (huF hz).2.1.1
        rw [(huF hz).1] at hye
        rw [OnePoint.coe_injective hye] at this
        simp at this
      · exact ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := hyr
    refine ⟨x, ?_, ?_⟩
    · show pt (φ (value (F (realPt x)))) ∈ pt '' E
      rw [hye]; exact ⟨_, ht.2, rfl⟩
    · have h1 : Tendsto (fun z : ℂ => pt (G (-(z * Complex.I)))) (𝓝[H ∩ ball (x₀ : ℂ) ρ] (t : ℂ)) (𝓝 (realPt x)) := by
        refine Tendsto.mono_right ?_ (ext_pull hF.2 hFi (N2_9.realPt_mem_closure_half x))
        refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
        · rw [hye]
          have h2 : Tendsto (fun z : ℂ => pt (-(z * Complex.I))) (𝓝[H ∩ ball (x₀ : ℂ) ρ] (t : ℂ)) (𝓝 (pt (-((t : ℂ) * Complex.I)))) :=
            ((OnePoint.continuous_coe.comp (by fun_prop : Continuous fun z : ℂ => -(z * Complex.I))).tendsto _).mono_left nhdsWithin_le_nhds
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have := hG' _ (hmap hz)
          show _ = F (pt (G _)); rw [(huF this.1).1, this.2]
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact subset_closure (hmH (hG' _ (hmap hz)).1)
      exact OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h1
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  have hρ0 : 0 < min s (b - |x₀|) / 2 := by have : 0 < min s (b - |x₀|) := lt_min hs (by linarith [hx₀.1]); linarith
  refine ⟨_, inter_mem_nhdsWithin _ (closedBall_mem_nhds x₀ hρ0), measure_mono_null (fun t ht => ?_) (key x₀ hx₀.1)⟩
  exact ⟨by simpa [Real.dist_eq] using ht.2, ht.1.2⟩

end IGBlueprint.Lib.N79_1Fot
