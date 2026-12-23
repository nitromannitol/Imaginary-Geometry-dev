import IGBlueprint.Lib.N40_4FinDsk
import IGBlueprint.Lib.N29_5FinLens

/-!
# Node 40.4: the lens of a cell between two lines

`exists_lens`: a cell between a line `f` and a line `g` which is below the next sheet of `f` is the domain of a valid lens
with the opening of the cell as entry, the closing as exit, the lower wall as right bank and the upper wall as left bank.
This is `N29_5Fin.Cell.exists_lens` with a general upper line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)
open QuantumZipper.CA (cayley cayleyInv)

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N4_5

open IGBlueprint.Lib.N29_5Fin.Cell (mem_open)

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- **The lens of a cell.** -/
theorem exists_lens (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g)
    (hfg : Below f g) (hgd : Below g (deck 1 ∘ f)) {z : ℂ} (hz : z ∈ jordanIn (loop f g s₀ s₁ t₀ t₁))
    (ht : 2 * Real.pi ≤ (turn (lineArc f) s₀ s₁ z - turn (lineArc g) t₀ t₁ z).im) :
    ∃ l : Lens, l.valid ∧ points l.dom = pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁) ∧
      l.entry = pt (lineArc f s₀) ∧ l.exit = pt (lineArc f s₁) ∧
      bank l.chart .right = pt '' (lineArc f '' Ioo s₀ s₁) ∧
      bank l.chart .left = pt '' (lineArc g '' Ioo t₀ t₁) := by
  have hJ := h.jordan hf hg
  have hDo := InteractingSLE.WangWu.isOpen_jordanIn hJ
  have hDb := InteractingSLE.WangWu.isBounded_jordanIn hJ
  have hDc := InteractingSLE.WangWu.isPreconnected_jordanIn hJ
  have hcl := InteractingSLE.WangWu.closure_jordanIn hJ
  have hDD : jordanIn (loop f g s₀ s₁ t₀ t₁) ⊆ Diam := h.inside_Diam
  have hadm := h.closed_adm hf hg hfg
  obtain ⟨φ, hφ⟩ := exists_disk h hf hg hfg hgd
  obtain ⟨v, a, hv, hx, hy, hb1, hb2⟩ := h.exists_banks hf hg hφ hz ht
  have hends : ∀ w ∈ loop f g s₀ s₁ t₀ t₁, w ≠ lineArc f s₀ → w ≠ lineArc f s₁ →
      w ∈ Diam := by
    intro w hw h0 h1
    rcases hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := mem_open hw h0 h1
      exact lineArc_mem ⟨h.s0.trans_lt hs.1, hs.2.trans_le h.s1⟩
    · obtain ⟨s, hs, rfl⟩ := mem_open hw (h.opening ▸ h0) (h.closing ▸ h1)
      exact lineArc_mem ⟨h.t0.trans_lt hs.1, hs.2.trans_le h.t1⟩
  set J := loop f g s₀ s₁ t₀ t₁ with hJd
  set D := jordanIn J with hD
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  set V : Set ℂ := pk ⁻¹' D with hV
  have hVo : IsOpen V := hDo.preimage continuous_pk
  have hVD : pk '' V = D := by rw [hV, image_preimage_eq_iff, range_pk]; exact hDD
  have hVunpk : V = unpk '' D := by
    rw [← hVD, image_image]; simp [unpk_pk]
  have hVc : IsConnected V := by
    rw [hVunpk]
    exact ⟨((InteractingSLE.WangWu.JordanSides hJ).2.2.2.1).image _,
      hDc.image _ (continuousOn_unpk.mono hDD)⟩
  have hroom : packed '' V = pt '' D := by
    have : (packed : ℂ → Sph) = pt ∘ pk := rfl
    rw [this, image_comp, hVD]
  set c := jChart φ v a with hc
  have hcc : ContinuousOn c (closure half) :=
    OnePoint.continuous_coe.comp_continuousOn (hφ.cont.comp (continuousOn_const.mul (continuousOn_cS a))
      fun p hp => mul_mem_closedBall hv (cS_mem_closedBall a hp))
  have hci : InjOn c (closure half) := by
    intro p hp q hq hpq
    have h1 := hφ.inj (mul_mem_closedBall hv (cS_mem_closedBall a hp))
      (mul_mem_closedBall hv (cS_mem_closedBall a hq)) (OnePoint.coe_injective hpq)
    exact cS_injOn a hp hq (mul_left_cancel₀ hv0 h1)
  have hchalf : c '' half = pt '' D := by rw [hc, jChart_image_half hv, hφ.ball_eq]
  have hcclos : c '' closure half = pt '' closure D := by
    rw [hc, jChart_image_closure hv, ← ball_union_sphere, image_union, hφ.ball_eq, hφ.sphere_eq, hcl]
  have hsubcl : half ⊆ closure half := subset_closure
  have hcpt : ∀ z : ℂ, c (pt z) = pt (φ (v * cayley (z + a))) := fun z => rfl
  -- the lifted map
  set G : ℂ → ℂ := fun z => unpk (φ (v * cayley (z + a))) with hG
  have hballz : ∀ z ∈ H, v * cayley (z + a) ∈ ball (0 : ℂ) 1 := fun z hz =>
    mul_mem_ball hv (QuantumZipper.CA.cayley_mem_ball (add_mem_H hz a))
  have hGd : DifferentiableOn ℂ G H := by
    intro z hz
    have hne : z + a + Complex.I ≠ 0 :=
      QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (add_mem_H hz a))
    have h1 : DifferentiableAt ℂ (unpk ∘ φ) (v * cayley (z + a)) :=
      (hφ.diff _ (hballz z hz)).differentiableAt (isOpen_ball.mem_nhds (hballz z hz))
    exact (h1.comp (f := fun z => v * cayley (z + a)) z
      ((((QuantumZipper.CA.differentiableAt_cayley hne).comp z
        (differentiableAt_id.add_const _)).const_mul v))).differentiableWithinAt
  have hzero : pt 0 ∈ closure half := pt_mem_closure_half (by simp)
  have hc0 : c (pt 0) = pt (lineArc f s₀) := by rw [hcpt, zero_add, hx]
  have hcinf : c pole = pt (lineArc f s₁) := by
    show pt (φ (v * 1)) = _
    rw [mul_one, hy]
  -- values of the chart off the two ends
  have hvalD : ∀ z ∈ closure H \ {0}, φ (v * cayley (z + a)) ∈ Diam := by
    rintro z ⟨hz, hz0⟩
    have hzc : pt z ∈ closure half := pt_mem_closure_half (mem_Hbar_of_closure hz)
    have h1 : c (pt z) ∈ pt '' closure D := hcclos ▸ ⟨_, hzc, rfl⟩
    rw [hcpt] at h1
    obtain ⟨w, hw, he⟩ := h1
    have he : w = φ (v * cayley (z + a)) := OnePoint.coe_injective he
    rw [← he]
    rw [hcl] at hw
    rcases hw with hw | hw
    · exact hDD hw
    · refine hends w hw (fun h2 => ?_) fun h2 => ?_
      · have := hci hzc hzero (by rw [hc0, hcpt, ← he, h2])
        exact hz0 (OnePoint.coe_injective this)
      · have := hci hzc pole_mem_closure_half (by rw [hcinf, hcpt, ← he, h2])
        exact OnePoint.coe_ne_infty z this
  have hGc : ContinuousOn G (closure H \ {0}) := by
    refine continuousOn_unpk.comp (t := Diam) ?_ hvalD
    have h1 : ContinuousOn (fun z : ℂ => cS a (pt z)) (closure H \ {0}) :=
      (continuousOn_cS a).comp OnePoint.continuous_coe.continuousOn fun z hz =>
        pt_mem_closure_half (mem_Hbar_of_closure hz.1)
    exact hφ.cont.comp (continuousOn_const.mul h1) fun z hz => mul_mem_closedBall hv
      (cS_mem_closedBall a (pt_mem_closure_half (mem_Hbar_of_closure hz.1)))
  have hGi : InjOn G (closure H \ {0}) := by
    intro z hz w hw he
    have h1 := congrArg pk he
    simp only [hG] at h1
    rw [pk_unpk (hvalD z hz), pk_unpk (hvalD w hw)] at h1
    exact OnePoint.coe_injective (hci (pt_mem_closure_half (mem_Hbar_of_closure hz.1))
      (pt_mem_closure_half (mem_Hbar_of_closure hw.1)) ((hcpt z).trans ((congrArg pt h1).trans (hcpt w).symm)))
  have hH0 : H ⊆ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun h0 => by
    have h1 : 0 < z.im := hz
    rw [show z = 0 from h0] at h1; simp at h1⟩
  obtain ⟨L, hL⟩ := exists_pairLift (g := G) (convex_halfSpace_im_gt 0) isOpen_H'
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩ hH0 sdiff_subset hGd hGc hGi
  have hlift : ∀ z ∈ closure H \ {0}, (unpack ∘ c ∘ pt) z = G z := fun z hz => by
    show unpack (c (pt z)) = _
    rw [hcpt, unpack_eq (hvalD z hz)]
  let l : Lens := ⟨⟨V, hVo⟩, c, L⟩
  have hdom : points l.dom = V := rfl
  have hcV : ∀ p ∈ half, ∃ w ∈ V, c p = pt (pk w) := by
    intro p hp
    have h1 : c p ∈ pt '' D := hchalf ▸ ⟨p, hp, rfl⟩
    rw [← hVD] at h1
    obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := h1
    exact ⟨w, hw, he.symm⟩
  refine ⟨l, ⟨⟨N1_2.isRegion_half, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, hcc, ?_, ?_⟩, hdom, hc0, hcinf, ?_, ?_⟩
  · exact ⟨OnePoint.isOpenMap_coe _ hVo, hVc.image _ OnePoint.continuous_coe.continuousOn⟩
  · intro p hp
    obtain ⟨w, hw, he⟩ := hcV p hp
    show pt (unpack (c p)) ∈ pt '' V
    rw [he, unpack_pk]; exact ⟨w, hw, rfl⟩
  · intro p hp q hq he
    obtain ⟨w, hw, hpw⟩ := hcV p hp
    obtain ⟨u, hu, hqu⟩ := hcV q hq
    have he : pt (unpack (c p)) = pt (unpack (c q)) := he
    rw [hpw, hqu, unpack_pk, unpack_pk] at he
    have he : w = u := OnePoint.coe_injective he
    exact hci (hsubcl hp) (hsubcl hq) (by rw [hpw, hqu, he])
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, he⟩ : pt (pk w) ∈ c '' half := by rw [hchalf]; exact ⟨_, hw, rfl⟩
    refine ⟨p, hp, ?_⟩
    show pt (unpack (c p)) = _
    rw [he, unpack_pk]
  · rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt G z := (hGd.differentiableAt (isOpen_H'.mem_nhds hz)).continuousAt
    show ContinuousAt ((pt ∘ unpack ∘ c) : Sph → Sph) ((z : ℂ) : OnePoint ℂ)
    rw [OnePoint.continuousAt_coe]
    have h2 : (pt ∘ G) =ᶠ[𝓝 z] ((pt ∘ unpack ∘ c) ∘ ((↑) : ℂ → OnePoint ℂ)) := by
      filter_upwards [isOpen_H'.mem_nhds hz] with w hw
      show pt (G w) = pt ((unpack ∘ c ∘ pt) w)
      rw [hlift w (hH0 hw)]
    exact (OnePoint.continuous_coe.continuousAt.comp h1).congr h2
  · intro z hz _
    have hz : z ∈ H := mem_H_of_pt hz
    refine (hGd.differentiableAt (isOpen_H'.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_H'.mem_nhds hz] with w hw
    exact hlift w (hH0 hw)
  · intro p hp
    show c p ∈ packed '' V
    rw [hroom, ← hchalf]; exact ⟨p, hp, rfl⟩
  · show BijOn c (closure half) (closure (packed '' V))
    rw [hroom, closure_pt_image hDb, ← hcclos]
    exact hci.bijOn_image
  · refine ⟨hL.1, fun z hz w hw hzw => ?_⟩
    have h1 := hL.2 z hz w hw hzw
    show ArgOf (L z w) (((unpack ∘ c ∘ pt) w - (unpack ∘ c ∘ pt) z) / (w - z)) ∧ _
    rw [hlift z hz, hlift w hw]
    exact h1
  · show c '' Side.right.physicalRay = _
    rw [right_ray, ← hb1, image_image, image_image]
    exact image_congr fun x _ => hcpt x
  · show c '' Side.left.physicalRay = _
    rw [left_ray, ← hb2, image_image, image_image]
    exact image_congr fun x _ => hcpt x

end IGBlueprint.Lib.N40_4Fin
