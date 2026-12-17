import IGBlueprint.Lib.N20_0Sphere
import IGBlueprint.Lib.N20_0Driver

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

open SphereRiemann SphereTopology

/-- For a compatible family of radial windows the limiting exterior image is
exactly the component of infinity in the complement of the generated trace. -/
theorem exteriorSphere_normalized {U : ℝ → ℝ} (hU : Continuous U) (hg : exteriorGenerated U)
    {F : ℝ → ℂ → ℂ} {η : ℝ → ℂ} (hη : ∀ t, η t = F t (cis (-U t)))
    (hF : ∀ a : ℝ, TendstoUniformlyOn
      (fun n : ℕ => fun p : ℝ × ℂ => finiteExterior U (-(n : ℝ)) p.1 p.2)
      (fun p => F p.1 p.2) atTop (Ici a ×ˢ (closure D \ {0})))
    (hb : ∀ t z, z ∈ closure D → z ≠ 0 → ‖F t z - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t)
    (hc : ∀ {s t : ℝ}, s ≤ t → ∀ z ∈ closure D, z ≠ 0 →
      F t z = F s (radialInv (exteriorDriver U s) (t - s).toNNReal z)) (t : ℝ) :
    reciprocalDisk (insert 0 (η '' Iic t)) t (exteriorSphere F t) := by
  let f := exteriorSphere F
  let O (s : ℝ) := f s '' disc
  have h0 (s : ℝ) : f s (pt 0) = pole := exteriorSphere_zero F s
  have hrec (s : ℝ) := exterior_limit_reciprocal hU hF s
  have hE (s : ℝ) : Extended (f s) disc (O s) ∧
      deriv (localCoord (invert ∘ f s)) 0 = (Real.exp (-s) : ℂ) := by
    obtain ⟨g, hd, hi, hg₀, hder, hr⟩ := hrec s
    obtain ⟨hExt, he⟩ := exteriorSphere_extended_own_image
      (continuousOn_exterior_limit hU hg hF s) hd hi hg₀ hr
    refine ⟨hExt, ?_⟩
    have hEq : localCoord (invert ∘ f s) =ᶠ[𝓝 (0 : ℂ)] g :=
      (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ D from isOpen_ball.mem_nhds (mem_ball_self one_pos)).mono fun z hz => he hz
    rw [hEq.deriv_eq, hder]
  have htip (s : ℝ) : f s (pt (cis (-U s))) = pt (η s) := by
    change exteriorSphere F s (pt (cis (-U s))) = _
    rw [exteriorSphere_pt s (RadSew.mem_closure_D_cis _), if_neg (norm_pos_iff.1 (by rw [norm_cis]; norm_num)), hη]
  have hcomp {s r : ℝ} (hsr : s ≤ r) {z : ℂ} (hz : z ∈ closure D) :
      f r (pt z) = f s (pt (radialInv (exteriorDriver U s) (r - s).toNNReal z)) := by
    let u := (r - s).toNNReal
    have hW := continuous_exteriorDriver hU s
    have hgen := (hg s).2 u
    rcases eq_or_ne z 0 with rfl | hz₀
    · rw [radialInv_zero (RadSew.contW hW u), h0, h0]
    · have hw := RadSew.radialInv_mem_closure hW hgen.1 hz
      have hw₀ := radialInv_nonzero_on_closure hW hgen hz hz₀
      change exteriorSphere F r (pt z) = exteriorSphere F s (pt (radialInv (exteriorDriver U s) u z))
      rw [exteriorSphere_pt r hz, exteriorSphere_pt s hw, if_neg hz₀, if_neg hw₀, hc hsr z hz hz₀]
  have hnest {s r : ℝ} (hsr : s ≤ r) : O r ⊆ O s := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hcomp hsr (subset_closure hz)]
    refine ⟨pt (radialInv (exteriorDriver U s) (r - s).toNNReal z), ?_, rfl⟩
    exact mem_image_of_mem pt (N20_1.radialDomain_subset ((RadGen.bijOn_radialInv
      (RadSew.contW (continuous_exteriorDriver hU s) _)).mapsTo hz))
  have hpole (s : ℝ) : pole ∈ O s := ⟨pt 0, mem_image_of_mem pt (mem_ball_self one_pos), h0 s⟩
  have hzero : pt 0 ∉ O t := by
    rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    rcases eq_or_ne z 0 with rfl | hz₀
    · exact pt_ne_pole 0 (he.symm.trans (h0 t))
    · obtain ⟨g, -, -, -, -, hr⟩ := hrec t
      change exteriorSphere F t (pt z) = pt 0 at he
      rw [exteriorSphere_pt t (subset_closure hz), if_neg hz₀] at he
      exact (hr z hz hz₀).1 (pt_injective he)
  have havoids (s : ℝ) (hst : s ≤ t) : pt (η s) ∉ O t := by
    intro hmem
    have hC : pt (cis (-U s)) ∈ unitCircle :=
      ⟨_, mem_sphere_zero_iff_norm.2 (norm_cis _), rfl⟩
    have hfront := ArcNonconstancy.mapsTo_frontier (hE s).1 hC
    rw [htip s, (hE s).1.1.2.1.1.frontier_eq] at hfront
    exact hfront.2 (hnest hst hmem)
  let K := insert 0 (η '' Iic t)
  have hov : O t ⊆ (pt '' K)ᶜ := by
    intro x hx hK
    obtain ⟨z, hz, rfl⟩ := hK
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · exact hzero hx
    · exact havoids s hs hx
  have hfrontier : frontier (O t) ⊆ pt '' K := by
    have hcompact : IsCompact (closure disc) := by
      rw [closure_disc_eq_image, show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
      exact (isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe
    have hcl : closure (O t) ⊆ f t '' closure disc :=
      closure_minimal (image_mono subset_closure) (hcompact.image_of_continuousOn (hE t).1.2).isClosed
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hcl hx.1
    have hny : y ∉ disc := by
      intro h
      apply hx.2
      rw [(hE t).1.1.2.1.1.interior_eq]
      exact mem_image_of_mem (f t) h
    obtain ⟨z, hz, rfl⟩ := closure_disc_eq_image ▸ hy
    have hzD : z ∉ D := fun h => hny (mem_image_of_mem pt h)
    have hz₀ : z ≠ 0 := fun h => hzD (h ▸ mem_ball_self one_pos)
    change exteriorSphere F t (pt z) ∈ pt '' K
    rw [exteriorSphere_pt t hz, if_neg hz₀]
    exact mem_image_of_mem pt (exterior_limit_boundary_mem_trace hU hg hη hb hc hz hzD)
  have hdomain : O t = unboundedComp K :=
    component_eq_of_frontier (hE t).1.1.2.1.1 (hE t).1.1.2.1.2.isPreconnected (hpole t) hov hfrontier
  refine ⟨?_, h0 t, (hE t).2⟩
  rw [← hdomain]
  exact (hE t).1

/-- Compatible generated radial windows and a continuous sided gap determine
a generated plane ray using the exact frozen normalized exterior charts. -/
theorem generated_of_exteriorGenerated {U X : ℝ → ℝ} (hU : Continuous U)
    (hg : exteriorGenerated U) (hX : ∀ t, X t ∈ Icc 0 (2 * π)) :
    (⟨U, X, exteriorTipM U⟩ : PlaneRay).generated := by
  obtain ⟨F, hF, hb, hc⟩ := exists_exterior_limit hU hg
  obtain ⟨F', η, hηc, hη0, -, hηlim, -⟩ := exists_exterior_tip_limit hU hg
  have heη := exteriorTipM_eq hU hg hηlim
  have hη (t : ℝ) : η t = F t (cis (-U t)) := by
    have hz : cis (-U t) ∈ closure D \ {0} := ⟨RadSew.mem_closure_D_cis _, by
      rw [mem_singleton_iff]; exact norm_pos_iff.1 (by rw [norm_cis]; norm_num)⟩
    have hl := (hF t).tendsto_at (show (t, cis (-U t)) ∈ Ici t ×ˢ (closure D \ {0}) from ⟨mem_Ici.2 le_rfl, hz⟩)
    exact tendsto_nhds_unique ((hηlim t).tendsto_at (mem_Ici.2 le_rfl)) hl
  let a : PlaneRay := ⟨U, X, exteriorTipM U⟩
  have hηa (t : ℝ) : a.η t = F t (cis (-U t)) := by change exteriorTipM U t = _; rw [heη]; exact hη t
  have hinv (s : ℝ) : a.inv s = exteriorSphere F s := by
    apply N74_1Scale.exteriorInverse_eq (mem_insert _ _)
    · exact exteriorSphere_normalized hU hg hηa hF hb hc s
    · intro z hz
      simp [exteriorSphere, hz]
  have htip (s : ℝ) : a.atTip s := by
    refine ⟨?_, ?_⟩
    · rw [hinv]
      exact exteriorSphere_normalized hU hg hηa hF hb hc s
    · have he : cis (a.w s) = cis (-U s) := by
        simpa only [PlaneRay.inward, exteriorDriver, NNReal.coe_zero, add_zero, sub_self, sub_zero] using
          inward_cis_exteriorDriver a s 0
      rw [hinv, cpt, he, exteriorSphere_pt s (RadSew.mem_closure_D_cis _),
        if_neg (norm_pos_iff.1 (by rw [norm_cis]; norm_num)), ← hηa]
  intro T
  refine ⟨?_, hU.continuousOn, ?_, fun s hs => ⟨hX s, htip s, ?_, fun u hu => ?_⟩⟩
  · change Tendsto (exteriorTipM U) atBot (𝓝 0)
    rwa [heη]
  · change ContinuousOn (exteriorTipM U) (Iic T)
    rw [heη]
    exact hηc.continuousOn
  · have h := (radial_geometry_of_cis (inward_cis_exteriorDriver a s)).2.2.2
    change ContinuousOn (radialTip (a.inward s).W) _
    rw [h]
    exact (hg s).1.continuousOn
  · have hW := continuous_exteriorDriver hU s
    have hgen := (hg s).2 u
    have he := radial_geometry_of_cis (inward_cis_exteriorDriver a s)
    have htime : (s + (u : ℝ) - s).toNNReal = u := by
      rw [add_sub_cancel_left, Real.toNNReal_coe]
    have hsu : s ≤ s + (u : ℝ) := le_add_of_nonneg_right u.2
    have hcomp (z : ℂ) (hz : z ∈ closure D) :
        a.inv (s + u) (pt z) = a.inv s (pt (radialInv (exteriorDriver U s) u z)) := by
      rw [hinv, hinv]
      by_cases hz₀ : z = 0
      · rw [hz₀, radialInv_zero (RadSew.contW hW u), exteriorSphere_zero, exteriorSphere_zero]
      · have hw := RadSew.radialInv_mem_closure hW hgen.1 hz
        have hw₀ := radialInv_nonzero_on_closure hW hgen hz hz₀
        rw [exteriorSphere_pt _ hz, exteriorSphere_pt _ hw, if_neg hz₀, if_neg hw₀]
        rw [hc hsu z hz hz₀, htime]
    refine ⟨(diskGenerated_of_cis (inward_cis_exteriorDriver a s) u).2 hgen, ?_, ?_⟩
    · have hcircle := RadSew.mem_closure_D_cis (-U (s + u))
      have h := hcomp (cis (-U (s + u))) hcircle
      change a.inv s (pt (radialTip (a.inward s).W u)) = _
      rw [he.2.2.2]
      change a.inv s (pt (radialInv (exteriorDriver U s) u (cis (-U (s + u))))) = _
      rw [← h, hinv, exteriorSphere_pt _ hcircle, if_neg (norm_pos_iff.1 (by rw [norm_cis]; norm_num)), ← hηa]
    · intro z hz
      change a.inv (s + u) (pt z) = a.inv s (pt (radialInv (a.inward s).W u z))
      rw [he.2.2.1]
      exact hcomp z hz

end IGBlueprint.Lib.N20_0
