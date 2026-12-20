import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.Lib.N5_4SubwindowField
import IGBlueprint.Lib.N5_4ComposedLaunch
import IGBlueprint.Lib.N5_4ShearedPrefix
import IGBlueprint.Lib.N5_4PrefixCutLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

open N37_3Mu

/-- The common buffered observation identifies each countably indexed cap
segment in the normalized observation, hence all proper reference prefixes. -/
theorem common_corridor_prefixes {k b e d : ℝ} (hk : 0 < k)
    (h41 : N4_6.Launch41 k) {w v : Word} (hw : w.ready) (hv : v.ready)
    (hb : 0 < b) (he : 0 < e) (heb : e < b/4) (hd : 0 < d) (n : ℕ)
    {F G : SphereMap} {a g : ℂ → ℝ} {U V : Set ℂ}
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hFim : F '' closure half = pt '' closure U) (hF0 : F (pt 0) = pt 0)
    (hF : IsConformalBijection (localCoord F) H U) (hFU : U ⊆ H)
    (hFH : MapsTo F half half) (ha : Lift H (localCoord F) a)
    (hFr : ∀ t ∈ Ioo (-e) e, F (realPt t) = realPt (localCoord F t).re)
    (hFm : StrictMonoOn (fun t : ℝ => (localCoord F t).re) (Ioo (-e) e))
    (hFa : ∀ t ∈ Ioo (-e) e, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0))
    (hm : ∀ t ∈ Ioo (-e) e, t ≠ 0 →
      (localCoord F t).re ∉ w.marks ∧ t ∉ v.marks ∧
      w.heights k (localCoord F t).re = v.heights k t)
    (hGc : ContinuousOn G (closure half)) (hGi : InjOn G (closure half))
    (hGim : G '' closure half = pt '' closure V) (hG0 : G (pt 0) = pt 0)
    (hG : IsConformalBijection (localCoord G) H V)
    (hGH : MapsTo G half half) (hg : Lift H (localCoord G) g)
    (hGr : ∀ t ∈ Ioo (-d) d, G (realPt t) = realPt (localCoord G t).re)
    (hGm : StrictMonoOn (fun t : ℝ => (localCoord G t).re) (Ioo (-d) d))
    (hGa : ∀ t ∈ Ioo (-d) d, Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0))
    {J : Set ℝ} (hJ₀ : 0 ∉ J)
    (hFJ : MapsTo F (realPt '' Icc (b-e/2) (b+e/2)) (realPt '' J))
    :
    let I := Ioo (-e) e ∪ Ioo (b-e) (b+e)
    let O := observation I n
    let K := realPt '' Icc (b-e/2) (b+e/2)
    V ⊆ points O → innerRecord I n ∩ H ⊆ V →
    ∀ P : Measure (HField × HField), P.map Prod.fst = v.field k →
      P.map Prod.snd ≪ w.field k →
      (∀ᵐ z ∂P, restrictField O z.1 = coordField O (localCoord F) a (chi k) z.2) →
      ∀ᵐ z ∂P, CLQ K (pt '' innerRecord I n) ∅ (graphPath k v z.1) →
        ∀ t ∈ Ioc (0:ℝ) 1, ((graphPath k v z.1).map F).run t ∈ F '' K →
          ((graphPath k v z.1).map F).run '' Ioo 0 t ⊆ half →
          ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
            (∀ n, u n ∈ Ioo 0 t ∧
              (((graphPath k v z.1).map F).part 0 (u n)).Prefix (graphPath k w z.2)) := by
  intro I O K hVO hVin P hP₁ hP₂ hread
  have hO : points O ⊆ H := (observation_contacts I n).1
  have hVH : V ⊆ H := hVO.trans hO
  obtain ⟨d',hd',hdd,hsmall,hmatched⟩ := composed_corridor_launches hw hv he hd
    hFc hFi hFim hF0 hF hFU hFH ha hFr hFm hFa hm
    hGc hGi hGim hG0 hG hVH hGH hg hGr hGm hGa
  let A : Launch := ⟨w,F ∘ G,fun z => a (localCoord G z)+g z⟩
  let B : Launch := ⟨v,G,g⟩
  let Par := {p : ℚ × ℚ × ℕ × ℕ // GoodM (Ioo (-d') d') p.1 p.2.1 p.2.2.1}
  have hGbar : MapsTo G (closure half) (closure half) :=
    image_subset_iff.1 (hGc.image_closure.trans (closure_mono hGH.image_subset))
  obtain ⟨hGfin,-,-⟩ := coord_on_closed_half hGc hGi hGim
  have hQeq : EqOn (localCoord (F ∘ G)) (localCoord F ∘ localCoord G) H := by
    intro z hz
    change value (F (G (pt z))) = value (F (pt (localCoord G z)))
    rw [hGfin z (show 0 ≤ z.im from (show 0 < z.im from hz).le)]
  have hcaps : ∀ᵐ z ∂P, ∀ p : Par,
      ((graphPath k v z.1).through (G '' (pNest p.1).inner.edge.trace)).map F =
        (graphPath k w z.2).through ((F ∘ G) '' (pNest p.1).inner.edge.trace) := by
    rw [ae_all_iff]
    intro p
    let N := pNest p.1
    obtain ⟨hN,hflat⟩ := pNest_valid p.2
    obtain ⟨hA,hB,hmatch⟩ := hmatched N hN hflat
    have hmiddle := N4_1.inside_le_hWin hN.2.1
    have houter := N4_1.inside_le_hWin hN.2.2.1
    have hBH : MapsTo B.embed (closure (onSphere N.outer.inside)) (closure half) :=
      hGbar.mono (closure_mono (image_mono houter)) subset_rfl
    have hW : MapsTo (localCoord G) (points N.middle.inside) (points O) :=
      (hG.2.mapsTo.mono hmiddle hVO)
    have hread' : ∀ᵐ z ∂P, B.localField N k z.1 = A.localField N k z.2 := by
      filter_upwards [hread] with z hz
      have hh := common_composed_field hO hF.1 hF.2.injOn
        (hF.2.mapsTo.mono subset_rfl hFU) ha
        (hG.1.mono hmiddle) (hG.2.injOn.mono hmiddle) hW
        ⟨hg.1.mono hmiddle,fun x hx => hg.2 x (hmiddle hx)⟩ hz
      change coordField N.middle.inside (localCoord G) g (chi k) z.1 =
        coordField N.middle.inside (localCoord (F ∘ G)) (fun z => a (localCoord G z)+g z) (chi k) z.2
      rw [hh]
      exact N4_6FieldRead.pullAdd_congr_on _
        (hQeq.symm.mono hmiddle) (fun _ _ => rfl)
    exact ae_mapped_cap_prefix hk h41 hN hA hB hmatch hFc hBH (fun _ _ => rfl) hP₁ hP₂ hread'
  have hgeom := ae_of_ae_map (μ := P) measurable_fst.aemeasurable
    (by rw [hP₁]; exact ae_graph_geom hk hv.1)
  have hKc : IsCompact K := isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hKn : K.Nonempty := ⟨realPt b,b,by constructor <;> linarith,rfl⟩
  have hAclosed : IsClosed (pt '' innerRecord I n) :=
    ((isCompact_innerRecord I n).image OnePoint.continuous_coe).isClosed
  filter_upwards [hcaps,hgeom] with z hz hgeom hCL
  let c := graphPath k v z.1
  let d₀ := graphPath k w z.2
  obtain ⟨t₀,ht₀,htK,htRec,hreal,-⟩ := confinedLanding_of_clq hKc.isClosed hKn
    (subset_rfl : K ⊆ realPt '' Icc (b-e/2) (b+e/2)) hAclosed
    (subset_rfl : pt '' innerRecord I n ⊆ pt '' innerRecord I n) isOpen_empty subset_rfl hCL
  obtain ⟨x,hx,hxt⟩ := htK
  have hxpos : 0 < x := by linarith [hx.1]
  have hne : c.run t₀ ≠ pt 0 := by rw [← hxt]; intro heq; exact hxpos.ne' (Complex.ofReal_injective (OnePoint.coe_injective heq))
  have hdir : c.run '' Ioo 0 t₀ ⊆ half := by
    rintro _ ⟨s,hs,rfl⟩
    by_contra hn
    exact hreal s hs hn
  have hKoff : F '' K ⊆ halfᶜ := by
    rintro _ ⟨p,hp,rfl⟩ hh
    obtain ⟨y,hy,heq⟩ := hFJ hp
    obtain ⟨u,hu,hue⟩ := hh
    rw [← heq] at hue
    have he : u = (y:ℂ) := OnePoint.coe_injective hue
    rw [he] at hu
    have hh : 0 < (y:ℂ).im := hu
    simpa using hh
  refine mapped_landing_prefixes_of_cuts hgeom.2 hgeom.1 hFc hFi hFH hF0 hKoff ht₀
    ⟨x,hx,hxt⟩ hne hdir (fun s hs => ?_)
  have hpre (u : ℝ) (hu : u ∈ Ioc 0 s) : c.run u ∈ pt '' V := by
    have hm := htRec ⟨u,⟨hu.1.le,hu.2.trans hs.2.le⟩,rfl⟩
    obtain ⟨y,hy,hye⟩ := hm
    have hh := hdir ⟨u,⟨hu.1,hu.2.trans_lt hs.2⟩,rfl⟩
    obtain ⟨v,hv,heq⟩ := hh
    have hyv := OnePoint.coe_injective (hye.trans heq.symm)
    exact ⟨y,hVin ⟨hy,hyv.symm ▸ hv⟩,hye⟩
  obtain ⟨p,hgood,havo⟩ := exists_sheared_prefix hG0 hGc hGi hGim hG hgeom.1 hs.1.le hd'
    hpre (hs.2.le.trans ht₀.2)
  let N := pNest p
  obtain ⟨hN,hflat⟩ := pNest_valid hgood
  obtain ⟨hA,hB,hmatch⟩ := hmatched N hN hflat
  have hafter : c.run t₀ ∉ G '' closure (onSphere N.inner.inside) := by
    rw [← hxt]
    exact receiving_off_cap hN hflat hGH (fun u hu => hGr u (Ioo_subset_Ioo (by linarith) hdd hu))
      hsmall (by linarith [hx.1])
  obtain ⟨hcut₁,hcut₂⟩ := cap_cut_between hN hB hgeom.1 hgeom.2 hs.1.le hs.2 ht₀.2 havo hafter
  let cert : Par := ⟨p,hgood⟩
  let u := c.firstTime (G '' N.inner.edge.trace)
  refine ⟨u,⟨hcut₁,hcut₂⟩,?_⟩
  have hseg := hz cert
  change ((c.through (G '' N.inner.edge.trace)).map F) = d₀.through ((F ∘ G) '' N.inner.edge.trace) at hseg
  change (((c.through (G '' N.inner.edge.trace)).map F).Prefix d₀)
  rw [hseg]
  exact ⟨d₀.firstTime ((F ∘ G) '' N.inner.edge.trace),
    ⟨N2_9.firstTime_nonneg _ _,N2_9.firstTime_le_one _ _⟩,rfl⟩

end IGBlueprint.Lib.N5_4
