import IGBlueprint.Lib.N29_1CutExteriorStep
import IGBlueprint.Lib.N29_1MeanPersistence
import IGBlueprint.Lib.N29_1OldImage
import IGBlueprint.Lib.N29_1ShortOldArc
import IGBlueprint.Lib.N29_1UniformBank
import IGBlueprint.Lib.N29_1OpeningCalibratedMean
import IGBlueprint.Lib.N29_1BankSupport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib N29_2 N21_3

/-- The finite normalized opening at a generated cut is valid and unforced,
and its anchoring annulus has no force mark. -/
theorem cutOpening_ready {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.generated) (s : ℝ) :
    let a := cutOpeningCode p e s
    let o := cutOpening p e s
    o.valid ∧ o.unforced ∧ o.interval = unmarkedAnchorInterval (radius a) (anchor a) ∧
      |o.location (0 : Fin 1)| ∉ Ioo (3*radius a/2) (2*radius a) := by
  intro a o
  have he' := N24_5Scale.viewedAt_generated s he
  have hw : (CircleWord.reciprocal (e.w s) (e.v s) p.ρ).legal := by
    have h := legal_lifted_of_generated he' hp.2 0
    have hU : (e.viewedAt s).U 0 = fracTurn (e.U s) := by simp [PlaneRay.viewedAt]
    have hX : (e.viewedAt s).X 0 = e.X s := by simp [PlaneRay.viewedAt]
    unfold PlaneRay.lifted PlaneRay.V at h
    rw [hU,hX] at h
    simpa only [PlaneRay.w,PlaneRay.v,neg_add,sub_eq_add_neg] using h
  obtain ⟨hv,hu,hI⟩ := openingCodeIndex_spec hw
  have hr := openingCodeIndex_ready hw
  exact ⟨hv,hu,hI,hr.2.1⟩

/-- The two marked points of a reciprocal word are avoided by an interior
cut-order angle distinct from the separator. -/
theorem bank_gap_marks {e : PlaneRay} (he : e.generated) (s : ℝ) {x : ℝ}
    (hx : x ∈ Ioo 0 fullTurn) (hcut : x ≠ e.cut s) :
    cis (x-e.U s) ≠ cis (-e.U s) ∧ cis (x-e.U s) ≠ cis (-e.V s) := by
  have hX := ((he s).2.2.2 s le_rfl).1
  have hcutmem : e.cut s ∈ Icc 0 fullTurn := by unfold PlaneRay.cut; exact ⟨by linarith [hX.2],by linarith [hX.1]⟩
  have hcis : cis (e.cut s-e.U s) = cis (-e.V s) := by
    unfold PlaneRay.cut PlaneRay.V
    rw [show fullTurn-e.X s-e.U s = -(e.U s+e.X s)+fullTurn by ring]
    unfold fullTurn
    rw [N21_2.cis_add,show cis (2*π) = 1 by simpa using N21_2.cis_int 1,mul_one]
  constructor
  · intro h
    have heq := SectorSeparation.eq_of_cis_eq h (by unfold fullTurn at hx; linarith [hx.2])
      (by linarith [hx.1,Real.pi_pos])
    linarith [hx.1]
  · intro h
    rw [← hcis] at h
    have heq := SectorSeparation.eq_of_cis_eq h (by unfold fullTurn at hx hcutmem; linarith [hx.2,hcutmem.1])
      (by unfold fullTurn at hx hcutmem; linarith [hx.1,hcutmem.2])
    exact hcut (by linarith)

/-- On a sufficiently short driver segment, every real point of the chosen
old bank has an exposed later image, and the full physical mean discrepancy
vanishes on its transverse neighborhoods. -/
theorem short_bank_transport {p : Seed} (hp : p.good) :
    ∃ ε > 0, ∃ τ > 0, ∀ (e : PlaneRay) (s t : ℝ), e.generated → e.coherentTo t →
      s < t → t-s ≤ τ → (∀ u ∈ Icc s t, |e.U u-e.U s| ≤ ε/4) →
      let o := cutOpening p e s
      let T := (t-s).toNNReal
      let W := (e.inward s).W
      let G := radialInv W T
      (∀ᶠ n in atTop, o.f '' tsupport (bankTest (hCap (2*o.R)) (bumpIn o.interval) n : ℂ → ℝ) ⊆ G '' points punctured) ∧
      Tendsto (fun n => ∫ z,
        (meanDisc e p t (radialMap W T (o.f z))-meanDisc e p s (o.f z))*
          bankTest (hCap (2*o.R)) (bumpIn o.interval) n z) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hεπ,hclear⟩ := opening_uniform_clearance
  obtain ⟨τ,hτ,hsurv⟩ := short_old_arc hε hεπ
  refine ⟨ε,hε,τ,hτ,fun e s t he hc hst ht hosc => ?_⟩
  intro o T W G
  let a := cutOpeningCode p e s
  obtain ⟨hv,hu,hI,hm⟩ := cutOpening_ready hp he s
  have hR : 0 < o.R := hv.2.1
  have hz : 8*o.R < o.z.im := hv.2.2.1
  have hW := inward_continuous he s T
  have hFmap : MapsTo o.f (points (hCap (2*o.R))) (points punctured) :=
    (PlaneTurn.opening_chart (e.w s) (e.v s) p.ρ (target a) (radius a) (anchor a) hR hz).2.2
  have hnear (u : ℝ) (hu : u ∈ tsupport (bumpIn o.interval)) :
      Tendsto o.f (𝓝[H] (u : ℂ)) (𝓝[points punctured] (o.f (u : ℂ))) := by
    have ha := (anchor_interval_sign hv ((BankTest.bump_spec hv).2.2.2.2.1 hu)).1
    have hball : (u : ℂ) ∈ ball (0 : ℂ) (2*o.R) := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      exact ha.2
    have hden : (u : ℂ)-star o.z ≠ 0 := by
      intro h
      have hi := congrArg Complex.im h
      simp at hi
      linarith
    have hcont : ContinuousAt o.f (u : ℂ) :=
      (PlaneTurn.hasDerivAt_f (e.w s) (e.v s) p.ρ (target a) (radius a) (anchor a) hden).continuousAt
    refine tendsto_nhdsWithin_iff.2 ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hball)] with z hH hb
    apply hFmap
    rw [BankTest.points_hCap]
    exact ⟨hH,hb⟩
  have hanchor (u : ℝ) (hu' : u ∈ tsupport (bumpIn o.interval)) :
      ∃ x y, e.oldPoint s t x y ∧ o.f (u : ℂ) = cis (x-e.U s) ∧ x ≠ e.cut s ∧ y ≠ e.cut t := by
    have ha := (anchor_interval_sign hv ((BankTest.bump_spec hv).2.2.2.2.1 hu')).1
    obtain ⟨x,hx,hxEq⟩ := hclear a (e.w s) (e.v s) p.ρ u (Ioo_subset_Icc_self ha)
    change o.f (u : ℂ) = cis (e.w s+x) at hxEq
    have hx' : x ∈ Ioo 0 fullTurn := ⟨hε.trans_le hx.1,by linarith [hx.2]⟩
    have hxEq' : o.f (u : ℂ) = cis (x-e.U s) := by
      change o.f (u : ℂ) = cis (e.w s+x) at hxEq
      rw [hxEq,PlaneRay.w,N21_2.cis_add,cis_neg_fracTurn,← N21_2.cis_add]
      congr 1
      ring
    have hforce := opening_f_ne_force (w := e.w s) (v := e.v s) (ρ := p.ρ) (z := target a)
      (R := radius a) (x := anchor a) (by change 0 < o.z.im; linarith) ha hm
    have hxc : x ≠ e.cut s := by
      intro hh
      apply hforce
      change o.f (u : ℂ) = cis (e.v s)
      rw [hxEq,hh,PlaneRay.cut,PlaneRay.v,show e.w s+(fullTurn-e.X s) = e.w s-e.X s+fullTurn by ring]
      unfold fullTurn
      rw [N21_2.cis_add,show cis (2*π) = 1 by simpa using N21_2.cis_int 1,mul_one]
    obtain ⟨y,hold,_⟩ := hsurv e s t he hst ht hosc x hx
    have hyc : y ≠ e.cut t := by
      intro h
      rcases lt_or_gt_of_ne hxc with h₁ | h₂
      · exact (hc s t hst le_rfl x y hold).1 h₁ |>.ne h
      · exact (hc s t hst le_rfl x y hold).2 h₂ |>.ne h.symm
    exact ⟨x,y,hold,hxEq',hxc,hyc⟩
  have hsurvive (u : ℝ) (hu : u ∈ tsupport (bumpIn o.interval)) :
      (∀ᶠ z in 𝓝[H] (u : ℂ), o.f z ∈ radialDomain W T ∧ o.f z ∈ points punctured) ∧
      Tendsto (fun z => meanDisc e p t (radialMap W T (o.f z))-meanDisc e p s (o.f z)) (𝓝[H] (u : ℂ)) (𝓝 0) := by
    obtain ⟨x,y,hold,hf,hxc,hyc⟩ := hanchor u hu
    obtain ⟨hdom,hforward⟩ := old_point_forward_limit he hst hold
    have hnear' := hnear u hu
    rw [hf] at hnear'
    have hF : Tendsto o.f (𝓝[H] (u : ℂ)) (𝓝[D] (cis (x-e.U s))) :=
      hnear'.mono_right (nhdsWithin_mono _ (by rw [PlaneTurn.points_punctured]; exact diff_subset))
    have hdom' : ∀ᶠ z in 𝓝[H] (u : ℂ), o.f z ∈ radialDomain W T := hF.eventually hdom
    have hpunc : ∀ᶠ z in 𝓝[H] (u : ℂ), o.f z ∈ points punctured := hnear'.eventually self_mem_nhdsWithin
    have hfor := hforward.comp hF
    have hfor' : Tendsto (radialMap W T ∘ o.f) (𝓝[H] (u : ℂ)) (𝓝[D] (cis (y-e.U t))) :=
      tendsto_nhdsWithin_iff.2 ⟨hfor,hdom'.mono fun z hz => radialMap_mem hz⟩
    obtain ⟨g,hgs,hgt,hg⟩ := hold
    have hx : x ∈ Ioo 0 fullTurn := hgs ▸ (hg s ⟨le_rfl,hst.le⟩).1
    have hy : y ∈ Ioo 0 fullTurn := hgt ▸ (hg t ⟨hst.le,le_rfl⟩).1
    have hold' : e.oldPoint s t x y := ⟨g,hgs,hgt,hg⟩
    have hmean := old_bank_mean_persistence hp he hst hc hold' hxc hyc (bank_gap_marks he s hx hxc) (bank_gap_marks he t hy hyc)
    have hlim := hmean.comp hfor'
    refine ⟨hdom'.and hpunc,hlim.congr' ?_⟩
    filter_upwards [hdom'] with z hz
    change meanDisc e p t (radialMap W T (o.f z))-meanDisc e p s (G (radialMap W T (o.f z))) = _
    rw [show G (radialMap W T (o.f z)) = o.f z from radialInv_radialMap hz]
  have hsupp : ∀ᶠ n in atTop, tsupport (bankTest (hCap (2*o.R)) (bumpIn o.interval) n : ℂ → ℝ) ⊆
      {z | o.f z ∈ G '' points punctured} := eventually_bank_support_subset hv (fun u hu => by
    filter_upwards [(hsurvive u hu).1] with z ⟨hz,hpunc⟩
    refine ⟨radialMap W T (o.f z),?_,radialInv_radialMap hz⟩
    rw [PlaneTurn.points_punctured]
    refine ⟨radialMap_mem hz,?_⟩
    intro h
    rw [PlaneTurn.points_punctured] at hpunc
    apply hpunc.2
    rw [← radialInv_radialMap hz,h,radialInv_zero hW]
    exact mem_singleton _)
  exact ⟨hsupp.mono fun n hn => image_subset_iff.2 hn,bank_integral_tendsto_zero hv (fun u hu => (hsurvive u hu).2)⟩

end IGBlueprint.Lib.N29_1
