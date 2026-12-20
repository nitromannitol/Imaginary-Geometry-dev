import IGBlueprint.Lib.N5_4LaunchValid
import IGBlueprint.Lib.N5_4ObservationChart
import IGBlueprint.Lib.N4_5X

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

/-- Compose the two calibrated charts, retaining the common launch
boundary matching on a smaller real interval. -/
theorem composed_corridor_launches {k e d : ℝ} {w v : Word}
    (hw : w.ready) (hv : v.ready) (he : 0 < e) (hd : 0 < d)
    {F G : SphereMap} {a b : ℂ → ℝ} {U V : Set ℂ}
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hFim : F '' closure half = pt '' closure U) (hF0 : F (pt 0) = pt 0)
    (hF : IsConformalBijection (localCoord F) H U) (hFU : U ⊆ H)
    (hFH : MapsTo F half half) (ha : Lift H (localCoord F) a)
    (hFreal : ∀ t ∈ Ioo (-e) e, F (realPt t) = realPt (localCoord F t).re)
    (hFmono : StrictMonoOn (fun t : ℝ => (localCoord F t).re) (Ioo (-e) e))
    (hFarg : ∀ t ∈ Ioo (-e) e, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0))
    (hmatch : ∀ t ∈ Ioo (-e) e, t ≠ 0 →
      (localCoord F t).re ∉ w.marks ∧ t ∉ v.marks ∧
      w.heights k (localCoord F t).re = v.heights k t)
    (hGc : ContinuousOn G (closure half)) (hGi : InjOn G (closure half))
    (hGim : G '' closure half = pt '' closure V) (hG0 : G (pt 0) = pt 0)
    (hG : IsConformalBijection (localCoord G) H V) (hGV : V ⊆ H)
    (hGH : MapsTo G half half) (hb : Lift H (localCoord G) b)
    (hGreal : ∀ t ∈ Ioo (-d) d, G (realPt t) = realPt (localCoord G t).re)
    (hGmono : StrictMonoOn (fun t : ℝ => (localCoord G t).re) (Ioo (-d) d))
    (hGarg : ∀ t ∈ Ioo (-d) d, Tendsto b (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ d' > 0, d' ≤ d ∧ (∀ t ∈ Ioo (-d') d', (localCoord G t).re ∈ Ioo (-e) e) ∧
      ∀ N : Nest, N.valid → N.outer.flat ⊆ Ioo (-d') d' →
      let A : Launch := ⟨w,F ∘ G,fun z => a (localCoord G z)+b z⟩
      let B : Launch := ⟨v,G,b⟩
      A.valid N ∧ B.valid N ∧ A.matchesOn N k B := by
  obtain ⟨hFfin,hFcc,hFii⟩ := coord_on_closed_half hFc hFi hFim
  obtain ⟨hGfin,hGcc,hGii⟩ := coord_on_closed_half hGc hGi hGim
  let f := localCoord F
  let g := localCoord G
  let Q := F ∘ G
  let q := localCoord Q
  let c := fun z => a (g z)+b z
  have hGbar : MapsTo G (closure half) (closure half) :=
    image_subset_iff.1 (hGc.image_closure.trans (closure_mono hGH.image_subset))
  have hGm : MapsTo g H H := hG.2.mapsTo.mono subset_rfl hGV
  have hFm : MapsTo f H H := hF.2.mapsTo.mono subset_rfl hFU
  have hq : EqOn q (f ∘ g) H := by
    intro z hz
    change value (F (G (pt z))) = value (F (pt (g z)))
    rw [hGfin z (show 0 ≤ z.im from (show 0 < z.im from hz).le)]
  have hqd : DifferentiableOn ℂ q H := (hF.1.comp hG.1 hGm).congr hq
  have hc : Lift H q c := by
    refine ⟨(ha.1.comp hG.1.continuousOn hGm).add hb.1,?_⟩
    intro z hz
    have hder : deriv q z = deriv f (g z) * deriv g z := by
      rw [hq.deriv N4_5.isOpen_QH hz]
      exact (((hF.1 (g z) (hGm hz)).differentiableAt
        (N4_5.isOpen_QH.mem_nhds (hGm hz))).hasDerivAt.comp z
        ((hG.1 z hz).differentiableAt (N4_5.isOpen_QH.mem_nhds hz)).hasDerivAt).deriv
    rw [hder]
    exact N4_5X.argOf_mul (ha.2 (g z) (hGm hz)) (hb.2 z hz)
  have hGcRe : Continuous (fun t : ℝ => (g t).re) :=
    Complex.continuous_re.comp (continuousOn_univ.1 (hGcc.comp
      Complex.continuous_ofReal.continuousOn (fun t _ => by change 0 ≤ (t:ℂ).im; simp)))
  have hg0 : (g (0:ℝ)).re = 0 := by
    change (value (G (pt ((0:ℝ):ℂ)))).re = 0
    rw [Complex.ofReal_zero,hG0]
    rfl
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, (g t).re ∈ Ioo (-e) e :=
    (hGcRe.tendsto 0).eventually (isOpen_Ioo.mem_nhds (by rw [hg0]; exact ⟨by linarith,he⟩))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.1 hnear
  let d' := min δ d / 2
  have hd' : 0 < d' := half_pos (lt_min hδ hd)
  have hdd : d' < d := by dsimp [d']; linarith [min_le_right δ d]
  have htt : Ioo (-d') d' ⊆ Ioo (-d) d := Ioo_subset_Ioo (by linarith) hdd.le
  have hgt (t : ℝ) (ht : t ∈ Ioo (-d') d') : (g t).re ∈ Ioo (-e) e := by
    apply hδ'
    rw [Real.dist_eq,sub_zero,abs_lt]
    have hh : d' < δ := by dsimp [d']; linarith [min_le_left δ d]
    constructor <;> linarith [ht.1,ht.2]
  have hqreal (t : ℝ) (ht : t ∈ Ioo (-d') d') :
      Q (realPt t) = realPt (q t).re ∧ q t = f (g t).re := by
    have hGtr := hGreal t (htt ht)
    have hFtr := hFreal (g t).re (hgt t ht)
    have hqeq : q t = f (g t).re := by
      change value (F (G (realPt t))) = value (F (realPt (g t).re))
      rw [hGtr]
    exact ⟨by change F (G (realPt t)) = _; rw [hGtr,hFtr,hqeq],hqeq⟩
  have hqmono : StrictMonoOn (fun t : ℝ => (q t).re) (Ioo (-d') d') := by
    intro s hs t ht hst
    change (q s).re < (q t).re
    rw [(hqreal s hs).2,(hqreal t ht).2]
    exact hFmono (hgt s hs) (hgt t ht) (hGmono (htt hs) (htt ht) hst)
  have hqarg (t : ℝ) (ht : t ∈ Ioo (-d') d') : Tendsto c (𝓝[H] (t:ℂ)) (𝓝 0) := by
    have hgr : g t = ((g t).re:ℂ) := by
      change value (G (realPt t)) = _
      rw [hGreal t (htt ht)]
      rfl
    have htg : Tendsto g (𝓝[H] (t:ℂ)) (𝓝[H] ((g t).re:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_nhdsWithin_of_forall hGm⟩
      rw [← hgr]
      exact (hGcc t (by change 0 ≤ (t:ℂ).im; simp)).mono_left
        (nhdsWithin_mono _ (show H ⊆ QuantumZipper.Hbar from fun z hz =>
          (show 0 < z.im from hz).le))
    simpa [c] using ((hFarg _ (hgt t ht)).comp htg).add (hGarg t (htt ht))
  refine ⟨d',hd',hdd.le,hgt,fun N hN hflat => ?_⟩
  let A : Launch := ⟨w,Q,c⟩
  let B : Launch := ⟨v,G,b⟩
  have hBs : N.outer.flat ⊆ Ioo (-d) d := hflat.trans htt
  have hGP : pole ∉ G '' closure half := by rw [hGim]; rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
  have hFP : pole ∉ F '' closure half := by rw [hFim]; rintro ⟨z,hz,he⟩; exact OnePoint.coe_ne_infty z he
  have hQP : pole ∉ Q '' closure half := fun h => hFP (by rcases h with ⟨z,hz,heq⟩; exact ⟨G z,hGbar hz,heq⟩)
  have hQ0 : Q (pt 0) = pt 0 := by simp [Q,hG0,hF0]
  have hA : A.valid N := chart_launch_valid hN hw (hFc.comp hGc hGbar)
    (hFi.comp hGi hGbar) hQ0 (hFH.comp hGH) hQP hqd hc hflat
    (fun t ht => (hqreal t ht).1) hqmono
  have hB : B.valid N := chart_launch_valid hN hv hGc hGi hG0 hGH hGP hG.1 hb hBs hGreal hGmono
  refine ⟨hA,hB,fun t ht => ?_⟩
  have ht' := hflat (Ioo_subset_Icc_self ht)
  have hsub := N4_1.inside_le_hWin hN.2.2.1
  have hlim₁ := (hqarg t ht').mono_left (nhdsWithin_mono _ hsub)
  have hlim₂ := (hGarg t (htt ht')).mono_left (nhdsWithin_mono _ hsub)
  have hwallA : A.wall t = (f (g t).re).re := congrArg Complex.re (hqreal t ht').2
  have hwallB : B.wall t = (g t).re := rfl
  refine ⟨?_,⟨0,hlim₁,hlim₂⟩,?_⟩
  · rw [hwallA,hwallB]
    by_cases h : (g t).re = 0
    · rw [h]
      have hf0 : (f (0:ℝ)).re = 0 := by change (value (F (pt ((0:ℝ):ℂ)))).re = 0; rw [Complex.ofReal_zero,hF0]; rfl
      rw [hf0]
      simp [Word.marks,InteractingSLE.forceJumpSet]
    · obtain ⟨h1,h2,-⟩ := hmatch _ (hgt t ht') h
      exact ⟨fun h => (h1 h).elim,fun h => (h2 h).elim⟩
  · rw [hwallA,hwallB]
    intro hn
    have h : (g t).re ≠ 0 := by
      intro heq
      rw [heq] at hn
      have hf0 : (f (0:ℝ)).re = 0 := by change (value (F (pt ((0:ℝ):ℂ)))).re = 0; rw [Complex.ofReal_zero,hF0]; rfl
      rw [hf0] at hn
      exact hn (by simp [Word.marks,InteractingSLE.forceJumpSet])
    exact (hmatch _ (hgt t ht') h).2.2

end IGBlueprint.Lib.N5_4
