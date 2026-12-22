import IGBlueprint.Lib.N27_4PocketBridge
import IGBlueprint.Lib.N27_4TipOrder
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.Lib.N29_3
import IGBlueprint.Lib.N14_3Capacity
import IGBlueprint.Lib.N14_3Recovery
import IGBlueprint.Lib.N29_3R
import IGBlueprint.Lib.N4_5X

/-!
# Node 27.4: the corridor chart is determined by the two stopped curves

The tip of a stopped simple curve which is off the other stopped curve has only one real preimage
under a chart of the complement. So the affine normalization of the corridor chart is determined
by the two tips.
-/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

private theorem real_mem_Hbar (u : ℝ) : (u : ℂ) ∈ Hbar := by
  change 0 ≤ ((u : ℂ)).im
  rw [Complex.ofReal_im]

/-- A point joined off the set to a point of the filled hull lies in the filled hull. -/
theorem mem_fillH_of_joined {A S : Set ℂ} (hA : IsClosed A) {z w : ℂ} (hz : z ∈ fillH A)
    (hS : IsPreconnected S) (hSA : S ⊆ QuantumZipper.H \ A) (hzS : z ∈ S) (hwS : w ∈ S) :
    w ∈ fillH A := by
  have hcl : closure A = A := hA.closure_eq
  have hzn : z ∉ closure A := by
    rw [hcl]
    exact (hSA hzS).2
  have hb : Bornology.IsBounded (connectedComponentIn (QuantumZipper.H \ closure A) z) :=
    hz.2.resolve_left hzn
  have hS' : S ⊆ QuantumZipper.H \ closure A := by
    rw [hcl]
    exact hSA
  have h1 : w ∈ connectedComponentIn (QuantumZipper.H \ closure A) z :=
    hS.subset_connectedComponentIn hzS hS' hwS
  refine ⟨(hSA hwS).1, Or.inr ?_⟩
  rw [← connectedComponentIn_eq h1]
  exact hb

theorem tip_coord_unique {S₁ S₂ : Stage} {s₁ s₂ : ℝ≥0} {B : Set ℂ} (hB : IsHPHull B)
    (hB_eq : B = fillH (Restart.prefixSet S₁.η s₁ S₂.η s₂)) (hs₁ : 0 < s₁)
    (hga1 : S₁.generated) (hW1 : Continuous S₁.W) (h01 : S₁.W 0 = 0) (hl1 : S₁.life = ⊤)
    (hsa1 : S₁.path.Simple) (hh1 : halfChord S₁.path)
    (hint1 : MapsTo S₁.path.run (Ioo 0 1) half) (hga2 : S₂.generated)
    (htip : S₁.η s₁ ∉ S₂.track s₂) {ψ : ℂ → ℂ} (hψ_c : ContinuousOn ψ Hbar)
    (hψ_bij : BijOn ψ QuantumZipper.H (QuantumZipper.H \ B))
    (hgB_ψ : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (ψ w) = w)
    {u₁ u₂ : ℝ} (hψ1 : ψ (u₁ : ℂ) = S₁.η s₁) (hψ2 : ψ (u₂ : ℂ) = S₁.η s₁) : u₁ = u₂ := by
  set A₁ : Set ℂ := fillH (S₁.track s₁) with hA₁def
  have hA₁ : IsHPHull A₁ :=
    N29_3.isHPHull (N2_5.continuous_eta_of_generated hga1) hga1.1.1 s₁
  have hA₁B : A₁ ⊆ B := by
    rw [hB_eq]
    exact fillH_mono fun _ hz => Or.inl hz
  set E₁ : Set ℂ := ConformalImage.mapOut A₁ '' (B \ A₁) with hE₁def
  have hpair : IsHPHull E₁ ∧ EqOn (ConformalImage.mapOut B)
      (ConformalImage.mapOut E₁ ∘ ConformalImage.mapOut A₁) (QuantumZipper.H \ B) :=
    mapOut_comp_of_hull_subset hA₁ hB hA₁B
  obtain ⟨hE₁, hcomp⟩ := hpair
  have hretr : ∃ (w₀ : ℝ) (ψ₀ : ℂ → ℂ), ContinuousOn ψ₀ Hbar ∧
      BijOn ψ₀ QuantumZipper.H (QuantumZipper.H \ A₁) ∧
      (∀ w ∈ QuantumZipper.H, ConformalImage.mapOut A₁ (ψ₀ w) = w) ∧ ψ₀ (w₀ : ℂ) = S₁.η s₁ ∧
      Tendsto (ConformalImage.mapOut A₁) (𝓝[QuantumZipper.H \ A₁] (S₁.η s₁)) (𝓝 (w₀ : ℂ)) :=
    exists_singleSlit_retChart hs₁ hga1 hW1 h01 hl1 hsa1 hh1 hint1
  obtain ⟨w₁, ψ₁, hψ₁_c, hψ₁_bij, hg₁_ψ₁, hψ₁_tip, hg₁_lim⟩ := hretr
  have hgA := (ConformalImage.isMapOut_mapOut hA₁).1.2
  have hS1_H : S₁.η s₁ ∈ QuantumZipper.H :=
    eta_mem_H_of_pos hga1 hW1 h01 hl1 hsa1 hh1 hint1 hs₁
  have htr2 : IsClosed (S₂.track s₂) :=
    (isCompact_Icc.image (N2_5.continuous_eta_of_generated hga2)).isClosed
  have htr1 : IsClosed (S₁.track s₁) :=
    (isCompact_Icc.image (N2_5.continuous_eta_of_generated hga1)).isClosed
  -- The chart `ψ` sends the half plane into the complement of the first slit.
  have hψA : ∀ w ∈ QuantumZipper.H, ψ w ∈ QuantumZipper.H \ A₁ := fun w hw =>
    ⟨(hψ_bij.mapsTo hw).1, fun h => (hψ_bij.mapsTo hw).2 (hA₁B h)⟩
  have hψlim : ∀ u : ℝ, ψ (u : ℂ) = S₁.η s₁ →
      Tendsto (fun w => ConformalImage.mapOut A₁ (ψ w)) (𝓝[QuantumZipper.H] (u : ℂ))
        (𝓝[QuantumZipper.H] (w₁ : ℂ)) := fun u hu => by
    have h1 : Tendsto ψ (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (S₁.η s₁)) := by
      rw [← hu]
      exact (hψ_c (u : ℂ) (real_mem_Hbar u)).mono_left (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)
    have h2 : Tendsto ψ (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝[QuantumZipper.H \ A₁] (S₁.η s₁)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, eventually_mem_nhdsWithin.mono hψA⟩
    exact tendsto_nhdsWithin_iff.2 ⟨hg₁_lim.comp h2,
      eventually_mem_nhdsWithin.mono fun w hw => hgA.mapsTo (hψA w hw)⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 htr2.isOpen_compl (S₁.η s₁) htip
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.continuousWithinAt_iff.1 (hψ₁_c (w₁ : ℂ) (real_mem_Hbar w₁))
    r₀ hr₀
  have hnear : ∀ v ∈ QuantumZipper.H, v ∈ ball (w₁ : ℂ) ρ → ψ₁ v ∈ ball (S₁.η s₁) r₀ :=
    fun v hv hvb => by
      have h := hρ_sub (QuantumZipper.H_subset_Hbar hv) hvb
      rw [hψ₁_tip] at h
      exact h
  have hinv : ∀ z ∈ QuantumZipper.H \ A₁, ψ₁ (ConformalImage.mapOut A₁ z) = z := fun z hz =>
    hgA.injOn (hψ₁_bij.mapsTo (hgA.mapsTo hz)) hz (hg₁_ψ₁ _ (hgA.mapsTo hz))
  -- The rest of the hull stays away from the tip in the chart of the first slit.
  have hdisj : Disjoint (ball (w₁ : ℂ) ρ) E₁ := by
    refine Set.disjoint_left.2 ?_
    rintro v hvb ⟨z, hzBA, rfl⟩
    have hzA : z ∈ QuantumZipper.H \ A₁ := ⟨hB.1 hzBA.1, hzBA.2⟩
    have hvH : ConformalImage.mapOut A₁ z ∈ QuantumZipper.H := hgA.mapsTo hzA
    haveI : (𝓝[QuantumZipper.H] (u₁ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u₁
    have hev : ∀ᶠ w in 𝓝[QuantumZipper.H] (u₁ : ℂ),
        ConformalImage.mapOut A₁ (ψ w) ∈ ball (w₁ : ℂ) ρ :=
      ((hψlim u₁ hψ1).mono_right nhdsWithin_le_nhds) (isOpen_ball.mem_nhds (mem_ball_self hρ))
    obtain ⟨w₀, hw₀b, hw₀H⟩ := (hev.and eventually_mem_nhdsWithin).exists
    have hconn : IsPreconnected (ψ₁ '' (ball (w₁ : ℂ) ρ ∩ QuantumZipper.H)) :=
      ((convex_ball (w₁ : ℂ) ρ).inter (convex_halfSpace_im_gt 0)).isPreconnected.image ψ₁
        (hψ₁_c.mono fun _ h => QuantumZipper.H_subset_Hbar h.2)
    have hsub : ψ₁ '' (ball (w₁ : ℂ) ρ ∩ QuantumZipper.H) ⊆
        QuantumZipper.H \ Restart.prefixSet S₁.η s₁ S₂.η s₂ := by
      rintro _ ⟨u, ⟨hub, huH⟩, rfl⟩
      have hu1 := hψ₁_bij.mapsTo huH
      refine ⟨hu1.1, ?_⟩
      rintro (htr1 | htr2')
      · exact hu1.2 (inter_subset_fillH ⟨hu1.1, htr1⟩)
      · exact hball (hnear u huH hub) htr2'
    have hz_in : z ∈ ψ₁ '' (ball (w₁ : ℂ) ρ ∩ QuantumZipper.H) :=
      ⟨ConformalImage.mapOut A₁ z, ⟨hvb, hvH⟩, hinv z hzA⟩
    have hw_in : ψ w₀ ∈ ψ₁ '' (ball (w₁ : ℂ) ρ ∩ QuantumZipper.H) :=
      ⟨ConformalImage.mapOut A₁ (ψ w₀), ⟨hw₀b, hgA.mapsTo (hψA w₀ hw₀H)⟩, hinv _ (hψA w₀ hw₀H)⟩
    -- `z` lies in the filled hull and `ψ w₀` does not, but they are joined off the two curves.
    have hzfar : z ∈ fillH (Restart.prefixSet S₁.η s₁ S₂.η s₂) := by
      rw [← hB_eq]
      exact hzBA.1
    have hwfar : ψ w₀ ∉ fillH (Restart.prefixSet S₁.η s₁ S₂.η s₂) := by
      rw [← hB_eq]
      exact (hψ_bij.mapsTo hw₀H).2
    exact hwfar (mem_fillH_of_joined (htr1.union htr2) hzfar hconn hsub hz_in hw_in)
  -- Both preimages are the boundary value of the second chart.
  have hbv : ∀ u : ℝ, ψ (u : ℂ) = S₁.η s₁ →
      (u : ℂ) = N29_3R.bv (ConformalImage.mapOut E₁) w₁ := fun u hu => by
    haveI : (𝓝[QuantumZipper.H] (u : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u
    have h1 := (N29_3R.tendsto_bv hE₁ (ConformalImage.isMapOut_mapOut hE₁) hρ hdisj).comp
      (hψlim u hu)
    have h2 : Tendsto (fun w : ℂ => w) (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (u : ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h2.congr' ?_) h1
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h3 := hcomp (hψ_bij.mapsTo hw)
    rw [hgB_ψ w hw] at h3
    exact h3
  exact Complex.ofReal_injective ((hbv u₁ hψ1).trans (hbv u₂ hψ2).symm)

private theorem real_affine_mem {A b : ℝ} (hA : 0 < A) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    (A : ℂ) * w + (b : ℂ) ∈ QuantumZipper.H := by
  have h1 : 0 < w.im := hw
  change 0 < ((A : ℂ) * w + (b : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul]
  exact mul_pos hA h1

private theorem real_affine_mem_closed {A b : ℝ} (hA : 0 < A) {w : ℂ} (hw : w ∈ Hbar) :
    (A : ℂ) * w + (b : ℂ) ∈ Hbar := by
  have h1 : 0 ≤ w.im := hw
  change 0 ≤ ((A : ℂ) * w + (b : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul]
  exact mul_nonneg hA.le h1

/-- Two charts of the complement of the same hull with an affine normalization, whose boundary
values send the same two real points to the two tips, agree. -/
theorem corridor_chart_unique {S₁ S₂ : Stage} {s₁ s₂ : ℝ≥0} {B : Set ℂ} (hB : IsHPHull B)
    (hB_eq : B = fillH (Restart.prefixSet S₁.η s₁ S₂.η s₂)) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hg1 : S₁.generated) (hW1 : Continuous S₁.W) (h01 : S₁.W 0 = 0) (hl1 : S₁.life = ⊤)
    (hsa1 : S₁.path.Simple) (hh1 : halfChord S₁.path)
    (hint1 : MapsTo S₁.path.run (Ioo 0 1) half)
    (hg2 : S₂.generated) (hW2 : Continuous S₂.W) (h02 : S₂.W 0 = 0) (hl2 : S₂.life = ⊤)
    (hsa2 : S₂.path.Simple) (hh2 : halfChord S₂.path)
    (hint2 : MapsTo S₂.path.run (Ioo 0 1) half)
    (ht1 : S₁.η s₁ ∉ S₂.track s₂) (ht2 : S₂.η s₂ ∉ S₁.track s₁)
    {f f' F F' : ℂ → ℂ} {A A' b b' x₁ x₂ : ℝ} (hA : 0 < A) (hA' : 0 < A') (hx : x₁ ≠ x₂)
    (hf : BijOn f QuantumZipper.H (QuantumZipper.H \ B))
    (hf' : BijOn f' QuantumZipper.H (QuantumZipper.H \ B))
    (hm : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (f w) = (A : ℂ) * w + (b : ℂ))
    (hm' : ∀ w ∈ QuantumZipper.H, ConformalImage.mapOut B (f' w) = (A' : ℂ) * w + (b' : ℂ))
    (hF : ContinuousOn F Hbar) (hF' : ContinuousOn F' Hbar)
    (hFf : EqOn F f QuantumZipper.H) (hFf' : EqOn F' f' QuantumZipper.H)
    (h1 : F (x₁ : ℂ) = S₁.η s₁) (h1' : F' (x₁ : ℂ) = S₁.η s₁)
    (h2 : F (x₂ : ℂ) = S₂.η s₂) (h2' : F' (x₂ : ℂ) = S₂.η s₂) :
    A = A' ∧ b = b' ∧ EqOn f f' QuantumZipper.H := by
  have hout := (ConformalImage.isMapOut_mapOut hB).1.2
  have hAc : (A' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA'.ne'
  -- The second chart in the hydrodynamic coordinate.
  let G : ℂ → ℂ := fun u => (A'⁻¹ : ℝ) * u + ((-(A'⁻¹ * b') : ℝ) : ℂ)
  have hGm : MapsTo G QuantumZipper.H QuantumZipper.H := fun u hu =>
    real_affine_mem (inv_pos.2 hA') hu
  have hGc : MapsTo G Hbar Hbar := fun u hu => real_affine_mem_closed (inv_pos.2 hA') hu
  have hGcont : Continuous G := (continuous_const.mul continuous_id).add continuous_const
  have hGL : ∀ w : ℂ, G ((A' : ℂ) * w + (b' : ℂ)) = w := fun w => by
    change ((A'⁻¹ : ℝ) : ℂ) * ((A' : ℂ) * w + (b' : ℂ)) + ((-(A'⁻¹ * b') : ℝ) : ℂ) = w
    push_cast
    field_simp
    ring
  have hLG : ∀ u : ℂ, (A' : ℂ) * G u + (b' : ℂ) = u := fun u => by
    change (A' : ℂ) * (((A'⁻¹ : ℝ) : ℂ) * u + ((-(A'⁻¹ * b') : ℝ) : ℂ)) + (b' : ℂ) = u
    push_cast
    field_simp
    ring
  let ψ : ℂ → ℂ := fun u => F' (G u)
  have hψc : ContinuousOn ψ Hbar := hF'.comp hGcont.continuousOn hGc
  have hψH : ∀ u ∈ QuantumZipper.H, ψ u = f' (G u) := fun u hu => hFf' (hGm hu)
  have hψm : ∀ u ∈ QuantumZipper.H, ConformalImage.mapOut B (ψ u) = u := fun u hu => by
    rw [hψH u hu, hm' _ (hGm hu), hLG]
  have hψb : BijOn ψ QuantumZipper.H (QuantumZipper.H \ B) := by
    refine ⟨fun u hu => ?_, fun u hu v hv h => ?_, fun z hz => ?_⟩
    · rw [hψH u hu]
      exact hf'.mapsTo (hGm hu)
    · rw [← hψm u hu, ← hψm v hv, h]
    · obtain ⟨w, hw, hwz⟩ := hf'.surjOn hz
      have hw' : (A' : ℂ) * w + (b' : ℂ) ∈ QuantumZipper.H := real_affine_mem hA' hw
      refine ⟨_, hw', ?_⟩
      rw [hψH _ hw', hGL, hwz]
  -- The first chart in this coordinate, also on the real line.
  have hfψ : ∀ w ∈ QuantumZipper.H, f w = ψ ((A : ℂ) * w + (b : ℂ)) := fun w hw => by
    have hw' : (A : ℂ) * w + (b : ℂ) ∈ QuantumZipper.H := real_affine_mem hA hw
    exact hout.injOn (hf.mapsTo hw) (hψb.mapsTo hw') ((hm w hw).trans (hψm _ hw').symm)
  have hreal : ∀ x : ℝ, F (x : ℂ) = ψ ((A * x + b : ℝ) : ℂ) := fun x => by
    haveI : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
    have h3 : Tendsto F (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (F (x : ℂ))) :=
      (hF (x : ℂ) (real_mem_Hbar x)).mono_left (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)
    have h4 : Tendsto (fun w : ℂ => (A : ℂ) * w + (b : ℂ)) (𝓝[QuantumZipper.H] (x : ℂ))
        (𝓝[Hbar] ((A * x + b : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw =>
        real_affine_mem_closed hA (QuantumZipper.H_subset_Hbar hw)⟩
      have h5 : Continuous fun w : ℂ => (A : ℂ) * w + (b : ℂ) :=
        (continuous_const.mul continuous_id).add continuous_const
      have h6 := h5.tendsto (x : ℂ)
      have h7 : (A : ℂ) * (x : ℂ) + (b : ℂ) = ((A * x + b : ℝ) : ℂ) := by push_cast; ring
      rw [h7] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    have h8 : Tendsto (fun w : ℂ => ψ ((A : ℂ) * w + (b : ℂ))) (𝓝[QuantumZipper.H] (x : ℂ))
        (𝓝 (ψ ((A * x + b : ℝ) : ℂ))) :=
      Tendsto.comp (g := ψ) (hψc _ (real_mem_Hbar _)) h4
    refine tendsto_nhds_unique (h3.congr' ?_) h8
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hFf hw, hfψ w hw]
  have hreal' : ∀ x : ℝ, F' (x : ℂ) = ψ ((A' * x + b' : ℝ) : ℂ) := fun x => by
    change F' (x : ℂ) = F' (G ((A' * x + b' : ℝ) : ℂ))
    have h7 : ((A' * x + b' : ℝ) : ℂ) = (A' : ℂ) * (x : ℂ) + (b' : ℂ) := by push_cast; ring
    rw [h7, hGL]
  have e1 : A * x₁ + b = A' * x₁ + b' :=
    tip_coord_unique hB hB_eq hs₁ hg1 hW1 h01 hl1 hsa1 hh1 hint1 hg2 ht1 hψc hψb hψm
      ((hreal x₁).symm.trans h1) ((hreal' x₁).symm.trans h1')
  have e2 : A * x₂ + b = A' * x₂ + b' :=
    tip_coord_unique hB (hB_eq.trans (fillH_prefixSet_comm S₁.η S₂.η s₁ s₂)) hs₂ hg2 hW2 h02 hl2
      hsa2 hh2 hint2 hg1 ht2 hψc hψb hψm ((hreal x₂).symm.trans h2) ((hreal' x₂).symm.trans h2')
  have e3 : (A - A') * (x₁ - x₂) = 0 := by linear_combination e1 - e2
  have eA : A = A' := by
    rcases mul_eq_zero.1 e3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) hx
  have eb : b = b' := by
    rw [eA] at e1
    linarith
  refine ⟨eA, eb, fun w hw => ?_⟩
  have e4 : ConformalImage.mapOut B (f w) = ConformalImage.mapOut B (f' w) := by
    rw [hm w hw, hm' w hw, eA, eb]
  exact hout.injOn (hf.mapsTo hw) (hf'.mapsTo hw) e4

/-! ### The visible part of a receiver depends only on its path -/

theorem liftedFuture_eq_of_path {a a' : Stage} (ha : a.generated) (ha' : a'.generated)
    (hl : a.life = ⊤) (hl' : a'.life = ⊤) (hW : Continuous a.W) (hW' : Continuous a'.W)
    (h0 : a.W 0 = 0) (h0' : a'.W 0 = 0) (hp : a.path = a'.path) (s : ℝ≥0) :
    a.η = a'.η ∧ a.W = a'.W ∧ a.liftedFuture s = a'.liftedFuture s := by
  have e1 : a.η = a'.η := N14_3.eta_eq_of_path_eq ha ha' hl hl' hW hW' h0 h0' hp
  have e2 : a.W = a'.W := N14_3.driver_eq_of_path_eq ha ha' hl hl' hW hW' h0 h0' hp
  refine ⟨e1, e2, ?_⟩
  have e3 : a.life = a'.life := hl.trans hl'.symm
  clear ha ha' hl hl' hW hW' h0 h0' hp
  obtain ⟨⟨W, V, l⟩, η⟩ := a
  obtain ⟨⟨W', V', l'⟩, η'⟩ := a'
  simp only at e1 e2 e3
  subst e1 e2 e3
  rfl

/-- The chart of a launch enters the segment only through its values on the closed outer cap. -/
theorem segment_congr_embed {N : Nest} (hN : N.valid) {L L' : Launch} {c c' : Curve}
    (hc : c = c') (h : EqOn L.embed L'.embed (closure (onSphere N.outer.inside)))
    (hsub : N.inner.edge.trace ⊆ closure (onSphere N.outer.inside)) :
    L.segment N c = L'.segment N c' := by
  subst hc
  unfold Launch.segment
  rw [N6_6.inverseOn_congr h, image_congr fun x hx => h (hsub hx)]

end IGBlueprint.Lib.N27_4
