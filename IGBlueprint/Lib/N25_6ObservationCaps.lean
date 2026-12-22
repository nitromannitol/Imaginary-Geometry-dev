import IGBlueprint.Lib.N25_6ChartCapCoordinates

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N37_3Mu N5_4

/-- In a chart onto any window inside the observation window, one short
launch collar works for every rational sheared cap. Both auxiliary maps extend
holomorphically across the collar, and the absolute reciprocal
normalization is retained through their real positive derivatives. -/
theorem observation_mapped_caps_window {U A V : Window} (hAU : A≤U)
    {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {C : Corridor} (hC : C.fits A)
    {e : PlaneRay} {s : ℝ} (he : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} (ho : o.a=e.lifted (Seed.flow k 0 0).ρ s) (hov : o.valid) (hu : o.unforced)
    (hEx : Exhausts U (exhauster U)) (n : ℕ)
    (hVO : V≤C.obs)
    {G : SphereMap} {d : ℝ} (hd : 0<d)
    (hGc : ContinuousOn G (closure half)) (hGi : InjOn G (closure half))
    (hGim : G '' closure half=pt '' closure (points V))
    (hG₀ : G (pt 0)=pt 0) (hG : SupercriticalConformalCovariance.IsConformalBijection (localCoord G) H (points V))
    (hGH : MapsTo G half half)
    (hReal : ∀ t∈Ioo (-d) d,G (realPt t)=realPt (localCoord G t).re)
    {b : ℂ→ℝ} (hb : Lift H (localCoord G) b)
    (hbB : ∀ t∈Ioo (-d) d,Tendsto b (𝓝[H] (t:ℂ)) (𝓝 0))
    {r₁ r₂ : ℝ} (hr₁ : 0<r₁) (hr₂ : 0<r₂)
    (hSourceHeight : ∀ t∈Ioo (-r₁) r₁,t≠0→t∉o.word.marks∧
      o.word.heights k t=if t<0 then -lam k else lam k)
    (hTargetHeight : ∀ t∈Ioo (-r₂) r₂,t≠0→t∉w.marks∧
      w.heights k t=if t<0 then -lam k else lam k)
    {g Gd : ℂ→ℂ} {R : ℝ} (hR : 0<R)
    (hgd : DifferentiableOn ℂ g H) (hgi : InjOn g H) (hgm : MapsTo g H N21_3.puncDisc)
    (hgc : ContinuousOn g (H∪(Complex.ofReal '' Ioo (-R) R)))
    (hGd : DifferentiableOn ℂ Gd (ball 0 R))
    (hGde : EqOn Gd g (ball 0 R∩H))
    (hGdr : ∀ z∈ball 0 R,z.im=0→‖Gd z‖=1) (hGd₀ : Gd 0=cis o.a.w)
    (hPhys : ∀ z∈H∪(Complex.ofReal '' Ioo (-R) R),C.f z=localCoord (e.inv s) (g z))
    (hPcont : ContinuousOn C.f (H∪(Complex.ofReal '' Ioo (-R) R)))
    (hPmap : MapsTo C.f (H∪(Complex.ofReal '' Ioo (-R) R)) (points U))
    {δ θ : ℂ→ℝ} (hδ : ContinuousOn δ H) (hδarg : ∀ z∈H,ArgOf (δ z) (g z)) (hθ : Lift H g θ)
    (hδ0 : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 o.a.w))
    (hθ0 : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (o.a.w+π/2)))
    (hα : ∀ z∈H,C.a z=exteriorPhase e s (C.f z)-2*δ z+θ z) :
    ∃ ε>0,ε≤d∧
      (∀ t∈Ioo (-ε) ε,(localCoord G t).re∈Ioo (-(1/2)) (1/2))∧
      ∀ p : ℚ×ℚ×ℕ×ℕ,GoodM (Ioo (-ε) ε) p.1 p.2.1 p.2.2.1→
      ∃ N : Nest,∃ B : Launch,∃ i : ℕ,
        o.usable N∧B.valid N∧o.model.matchesOn N k B∧B.word=w∧
        MapsTo (localCoord (e.inv s)∘o.f) (closure (points N.outer.inside))
          (points (exhauster U (n+i)))∧
        B.embed '' closure (onSphere N.inner.inside)=G '' closure (onSphere (pNest p).inner.inside)∧
        B.embed '' N.inner.edge.trace=G '' (pNest p).inner.edge.trace∧
        (∀ z∈closure (points N.inner.inside),localCoord (e.inv s) (o.f z)=
          C.f (value (B.embed (pt z))))∧
        ∀ {x : ExitPair U},x.1.absolute s=e→∀ {hRef : HField},
          coordField C.obs C.f C.a (chi k) (restrictField A x.2)=restrictField C.obs hRef→
          (o.fromExit N (Seed.flow k 0 0) s x).2=B.localField N k hRef := by
  have hz : 0<o.z.im:=by linarith [hov.2.1,hov.2.2.1]
  let f₀:=localCoord G
  have hfH : MapsTo f₀ H H:= by
    obtain ⟨_,_,hH,_,_,_,hObs,_,_,_,_,_,_,_,_⟩:=hC
    exact hG.2.mapsTo.mono_right ((show points V⊆points C.obs from hVO).trans (hObs.trans hH))
  obtain ⟨F,hF,hFe,hF₀,hFr,hFd⟩:=auxiliary_launch_reflection hd hGc hGi hGim hG₀ hG hGH hReal
  let q₀:=o.inv∘g∘f₀
  obtain ⟨hqd,hqi,hqm,r,hr,Q,hQ,hQe,hQ₀,hQr,hQd⟩:=
    opening_transition hz hR hd hgd hgi (hgm.mono_right inter_subset_left)
      hGd hGde hGdr hGd₀ hG.1 hG.2.injOn hfH hF
      (hFe.mono (inter_subset_inter_right _ (fun w h=>show w∈QuantumZipper.Hbar from le_of_lt (show 0<w.im from h)))) hFr hF₀
  obtain ⟨q,hqD,hqE,hqB,hqMono,hqInj⟩:=
    upper_collar_extension hr hqd hqi hqm hQ hQe hQr hQd
  obtain ⟨f,hfD,hfE,hfB,hfMono,hfInj⟩:=
    upper_collar_extension hd hG.1 hG.2.injOn hfH hF
      (hFe.mono (inter_subset_inter_right _ (fun w h=>show w∈QuantumZipper.Hbar from le_of_lt (show 0<w.im from h)))) hFr hFd
  obtain ⟨rA,hrA,hrAr,a,ha₀,haB₀⟩:=real_collar_lift hr hqd hqi hQ hQe hQd
  let R' := min r d
  have hR' : 0<R':=lt_min hr hd
  let O := H∪ball (0:ℂ) R'
  have hO : IsOpen O:=isOpen_H.union isOpen_ball
  have hqO : DifferentiableOn ℂ q O:=hqD.mono (union_subset_union_right _ (ball_subset_ball (min_le_left _ _)))
  have hfO : DifferentiableOn ℂ f O:=hfD.mono (union_subset_union_right _ (ball_subset_ball (min_le_right _ _)))
  have hq0 : q 0=0:=(hqB (mem_ball_self hr)).trans hQ₀
  have hf0 : f 0=0:=(hfB (mem_ball_self hd)).trans hF₀
  have hqNear : ∀ᶠ t in 𝓝 (0:ℝ),(q t).re∈Ioo (-r₁) r₁ := by
    have hc : ContinuousAt q (((0:ℝ):ℂ)) := by
      rw [Complex.ofReal_zero]
      exact hqO.continuousOn.continuousAt (hO.mem_nhds (Or.inr (mem_ball_self hR')))
    have h := (continuous_re.continuousAt.comp hc).tendsto
    change Tendsto _ _ (𝓝 ((q ((0:ℝ):ℂ)).re)) at h
    rw [show (q ((0:ℝ):ℂ)).re=0 by rw [Complex.ofReal_zero,hq0,Complex.zero_re]] at h
    exact h (Ioo_mem_nhds (neg_lt_zero.2 hr₁) hr₁)
  let Rsmall:=min (min r₂ R) (1/2)
  have hRsmall : 0<Rsmall:=lt_min (lt_min hr₂ hR) (by norm_num)
  have hfNear : ∀ᶠ t in 𝓝 (0:ℝ),(f t).re∈Ioo (-Rsmall) Rsmall := by
    have hc : ContinuousAt f (((0:ℝ):ℂ)) := by
      rw [Complex.ofReal_zero]
      exact hfO.continuousOn.continuousAt (hO.mem_nhds (Or.inr (mem_ball_self hR')))
    have h := (continuous_re.continuousAt.comp hc).tendsto
    change Tendsto _ _ (𝓝 ((f ((0:ℝ):ℂ)).re)) at h
    rw [show (f ((0:ℝ):ℂ)).re=0 by rw [Complex.ofReal_zero,hf0,Complex.zero_re]] at h
    exact h (Ioo_mem_nhds (neg_lt_zero.2 hRsmall) hRsmall)
  obtain ⟨rQ,hrQ,hnearQ⟩:=Metric.eventually_nhds_iff.1 hqNear
  obtain ⟨rF,hrF,hnearF⟩:=Metric.eventually_nhds_iff.1 hfNear
  let ε:=min (min R' rA) (min rQ rF)/2
  have hε : 0<ε:=half_pos (lt_min (lt_min hR' hrA) (lt_min hrQ hrF))
  have hεR : ε≤R':=by dsimp [ε];linarith [min_le_left (min R' rA) (min rQ rF),min_le_left R' rA]
  have hεA : ε≤rA:=by dsimp [ε];linarith [min_le_left (min R' rA) (min rQ rF),min_le_right R' rA]
  have hεQ : ε≤rQ:=by dsimp [ε];linarith [min_le_right (min R' rA) (min rQ rF),min_le_left rQ rF]
  have hεF : ε≤rF:=by dsimp [ε];linarith [min_le_right (min R' rA) (min rQ rF),min_le_right rQ rF]
  have hεr : ε≤r:=hεR.trans (min_le_left _ _)
  have hεd : ε≤d:=hεR.trans (min_le_right _ _)
  have hball (t:ℝ) (ht:t∈Ioo (-ε) ε) : (t:ℂ)∈ball 0 R':=by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_lt.2 ht).trans_le hεR
  let S:=H∪(Complex.ofReal '' Ioo (-ε) ε)
  have hSO : S⊆O:=by rintro z (h|⟨t,ht,rfl⟩);exact Or.inl h;exact Or.inr (hball t ht)
  have hqR (t:ℝ) (ht:t∈Ioo (-ε) ε) : (q t).im=0 := by
    rw [hqB (ball_subset_ball (min_le_left _ _) (hball t ht))]
    exact hQr _ (ball_subset_ball (min_le_left _ _) (hball t ht)) (by simp)
  have hfR (t:ℝ) (ht:t∈Ioo (-ε) ε) : (f t).im=0 := by
    rw [hfB (ball_subset_ball (min_le_right _ _) (hball t ht))]
    exact hFr _ (ball_subset_ball (min_le_right _ _) (hball t ht)) (by simp)
  have hfNear' (t:ℝ) (ht:t∈Ioo (-ε) ε) : (f t).re∈Ioo (-Rsmall) Rsmall :=
    hnearF (by simpa [Real.norm_eq_abs] using (abs_lt.2 ht).trans_le hεF)
  have hfmap : MapsTo f S (H∪(Complex.ofReal '' Ioo (-R) R)) := by
    rintro z (hz|⟨t,ht,rfl⟩)
    · exact Or.inl (hfE hz ▸ hfH hz)
    · have h := hfNear' t ht
      refine Or.inr ⟨(f t).re,?_,Complex.ext rfl (by simp [hfR t ht])⟩
      exact ⟨by linarith [h.1,min_le_right r₂ R,min_le_left (min r₂ R) (1/2)],
        h.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hqbar : MapsTo q S Hbar := by
    rintro z (hz|⟨t,ht,rfl⟩)
    · exact le_of_lt (show 0<(q z).im from hqE hz ▸ hqm hz)
    · simp [Hbar,hqR t ht]
  have hDiskEq : EqOn (o.f∘q) (g∘f) S := by
    have hEq : EqOn (o.f∘q) (g∘f) H := by
      intro z hz'
      rw [Function.comp_apply,Function.comp_apply,hqE hz',hfE hz']
      exact ((opening_closed_specs o hz).2.2.2 _ (subset_closure (hgm (hfH hz')).1)
        (fun h=> (mem_ball_zero_iff.1 (hgm (hfH hz')).1).ne
          (by rw [h,(opening_inverse_chart o hz).1]))).2.2
    exact hEq.of_subset_closure ((opening_closed_specs o hz).1.comp
      (hqO.continuousOn.mono hSO) hqbar) (hgc.comp (hfO.continuousOn.mono hSO) hfmap)
      (fun z hz=>Or.inl hz) (by
        rintro z (hz|⟨t,ht,rfl⟩)
        · exact subset_closure hz
        · change (t:ℂ)∈closure QuantumZipper.H
          rw [InteractingSLE.closure_H];simp [Hbar])
  have hPhys' (z:ℂ) (hz:z∈S) :
      localCoord (e.inv s) (o.f (q z))=C.f (f z) := by
    rw [show o.f (q z)=g (f z) from hDiskEq hz, hPhys _ (hfmap hz)]
  have hGcoord (z:ℂ) (hz:z∈S) : G (pt z)=pt (f z) := by
    obtain ⟨hGco,_,_⟩:=coord_on_closed_half hGc hGi hGim
    rcases hz with hz|⟨t,ht,rfl⟩
    · rw [hfE hz];exact hGco z (le_of_lt (show 0<z.im from hz))
    · have htB:=ball_subset_ball (min_le_right _ _) (hball t ht)
      rw [hfB htB,hFe ⟨htB,by simp [Hbar]⟩]
      exact hGco t (by simp [Hbar])
  have hSmall (t:ℝ) (ht:t∈Ioo (-ε) ε) : (localCoord G t).re∈Ioo (-(1/2)) (1/2) := by
    have he' := congrArg value (hGcoord (t:ℂ) (Or.inr ⟨t,ht,rfl⟩))
    rw [show localCoord G t=f t from he']
    have hh:=hfNear' t ht
    exact ⟨by linarith [hh.1,min_le_right (min r₂ R) (1/2)],
      hh.2.trans_le (min_le_right _ _)⟩
  have ha : Lift H q a := by
    refine ⟨ha₀.1,fun z hz=>?_⟩
    have hT := ha₀.2 z hz
    rwa [(eventuallyEq_of_mem (isOpen_H.mem_nhds hz) hqE).deriv_eq]
  have hb' : Lift H f b := by
    refine ⟨hb.1,fun z hz=>?_⟩
    have hT := hb.2 z hz
    rwa [(eventuallyEq_of_mem (isOpen_H.mem_nhds hz) hfE).deriv_eq]
  refine ⟨ε,hε,hεd,hSmall,?_⟩
  apply terminal_mapped_cap_family hAU hk hw hC he ho hov hu hEx n hε hr₁ hr₂ hO hqO hfO hSO
    (q:=q) (f:=f) (g:=g) (a:=a) (b:=b) (δ:=δ) (θ:=θ)
  · exact hqInj S (by
      rintro z (hz|⟨t,ht,rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨t,⟨by linarith [ht.1],ht.2.trans_le hεr⟩,rfl⟩)
  · exact hfInj S (by
      rintro z (hz|⟨t,ht,rfl⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨t,⟨by linarith [ht.1],ht.2.trans_le hεd⟩,rfl⟩)
  · exact hq0
  · exact hf0
  · exact hqm.congr hqE.symm
  · exact (hG.2.mapsTo.mono_right (show points V⊆points C.obs from hVO)).congr hfE.symm
  · exact hqR
  · exact hfR
  · exact hqMono.mono (fun t ht=>⟨by linarith [ht.1],ht.2.trans_le hεr⟩)
  · exact hfMono.mono (fun t ht=>⟨by linarith [ht.1],ht.2.trans_le hεd⟩)
  · intro t ht
    have hB := ball_subset_ball (min_le_left _ _) (hball t ht)
    rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hB) hqB).deriv_eq]
    exact hQd _ hB (by simp)
  · intro t ht
    exact hnearQ (by simpa [Real.norm_eq_abs] using (abs_lt.2 ht).trans_le hεQ)
  · intro t ht
    have hh:=hfNear' t ht
    have hle : Rsmall≤r₂ := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hh.1],hh.2.trans_le hle⟩
  · exact hSourceHeight
  · exact hTargetHeight
  · intro z hz' hEq
    rcases hz' with hz'|⟨t,ht,rfl⟩
    · have hh := hDiskEq (Or.inl hz')
      change o.f (q z)=g (f z) at hh
      rw [hEq] at hh
      have hzero : o.f o.z=0:=by simp [Opening.f]
      rw [hzero] at hh
      exact (hgm (hfE hz' ▸ hfH hz')).2 hh.symm
    · exact hz.not_ge (by rw [←hEq,hqR t ht])
  · exact hGcoord
  · exact hPhys'
  · exact hPcont.comp (hfO.continuousOn.mono hSO) hfmap
  · exact hPmap.comp hfmap
  · exact hgd
  · exact fun z hz=> (hDiskEq (Or.inl hz)).symm
  · exact ha
  · exact hb'
  · intro t ht
    exact haB₀ t ⟨by linarith [ht.1],ht.2.trans_le hεA⟩
  · intro t ht
    exact hbB t ⟨by linarith [ht.1],ht.2.trans_le hεd⟩
  · exact hδ
  · exact hδarg
  · exact hθ
  · exact hδ0
  · exact hθ0
  · intro z hz
    exact hα _ (hfE hz ▸ hfH hz)

/-- In the actual finite observation chart, one short launch collar
works for every rational sheared cap. Both auxiliary maps extend
holomorphically across the collar, and the absolute reciprocal
normalization is retained through their real positive derivatives. -/
theorem observation_mapped_caps {U A : Window} (hAU : A≤U)
    {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {C : Corridor} (hC : C.fits A)
    {e : PlaneRay} {s : ℝ} (he : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} (ho : o.a=e.lifted (Seed.flow k 0 0).ρ s) (hov : o.valid) (hu : o.unforced)
    (hEx : Exhausts U (exhauster U)) (n : ℕ)
    {G : SphereMap} {d : ℝ} (hd : 0<d)
    (hGc : ContinuousOn G (closure half)) (hGi : InjOn G (closure half))
    (hGim : G '' closure half=pt '' closure (points C.obs))
    (hG₀ : G (pt 0)=pt 0) (hG : SupercriticalConformalCovariance.IsConformalBijection (localCoord G) H (points C.obs))
    (hGH : MapsTo G half half)
    (hReal : ∀ t∈Ioo (-d) d,G (realPt t)=realPt (localCoord G t).re)
    {b : ℂ→ℝ} (hb : Lift H (localCoord G) b)
    (hbB : ∀ t∈Ioo (-d) d,Tendsto b (𝓝[H] (t:ℂ)) (𝓝 0))
    {r₁ r₂ : ℝ} (hr₁ : 0<r₁) (hr₂ : 0<r₂)
    (hSourceHeight : ∀ t∈Ioo (-r₁) r₁,t≠0→t∉o.word.marks∧
      o.word.heights k t=if t<0 then -lam k else lam k)
    (hTargetHeight : ∀ t∈Ioo (-r₂) r₂,t≠0→t∉w.marks∧
      w.heights k t=if t<0 then -lam k else lam k)
    {g Gd : ℂ→ℂ} {R : ℝ} (hR : 0<R)
    (hgd : DifferentiableOn ℂ g H) (hgi : InjOn g H) (hgm : MapsTo g H N21_3.puncDisc)
    (hgc : ContinuousOn g Hbar)
    (hGd : DifferentiableOn ℂ Gd (ball 0 R))
    (hGde : EqOn Gd g (ball 0 R∩H))
    (hGdr : ∀ z∈ball 0 R,z.im=0→‖Gd z‖=1) (hGd₀ : Gd 0=cis o.a.w)
    (hPhys : ∀ z∈H∪(Complex.ofReal '' Ioo (-R) R),C.f z=localCoord (e.inv s) (g z))
    (hPcont : ContinuousOn C.f (H∪(Complex.ofReal '' Ioo (-R) R)))
    (hPmap : MapsTo C.f (H∪(Complex.ofReal '' Ioo (-R) R)) (points U))
    {δ θ : ℂ→ℝ} (hδ : ContinuousOn δ H) (hδarg : ∀ z∈H,ArgOf (δ z) (g z)) (hθ : Lift H g θ)
    (hδ0 : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 o.a.w))
    (hθ0 : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (o.a.w+π/2)))
    (hα : ∀ z∈H,C.a z=exteriorPhase e s (C.f z)-2*δ z+θ z) :
    ∃ ε>0,ε≤d∧
      (∀ t∈Ioo (-ε) ε,(localCoord G t).re∈Ioo (-(1/2)) (1/2))∧
      ∀ p : ℚ×ℚ×ℕ×ℕ,GoodM (Ioo (-ε) ε) p.1 p.2.1 p.2.2.1→
      ∃ N : Nest,∃ B : Launch,∃ i : ℕ,
        o.usable N∧B.valid N∧o.model.matchesOn N k B∧B.word=w∧
        MapsTo (localCoord (e.inv s)∘o.f) (closure (points N.outer.inside))
          (points (exhauster U (n+i)))∧
        B.embed '' closure (onSphere N.inner.inside)=G '' closure (onSphere (pNest p).inner.inside)∧
        B.embed '' N.inner.edge.trace=G '' (pNest p).inner.edge.trace∧
        (∀ z∈closure (points N.inner.inside),localCoord (e.inv s) (o.f z)=
          C.f (value (B.embed (pt z))))∧
        ∀ {x : ExitPair U},x.1.absolute s=e→∀ {hRef : HField},
          coordField C.obs C.f C.a (chi k) (restrictField A x.2)=restrictField C.obs hRef→
          (o.fromExit N (Seed.flow k 0 0) s x).2=B.localField N k hRef :=
  observation_mapped_caps_window hAU hk hw hC he ho hov hu hEx n (V:=C.obs) le_rfl
    hd hGc hGi hGim hG₀ hG hGH hReal hb hbB hr₁ hr₂ hSourceHeight hTargetHeight
    hR hgd hgi hgm (hgc.mono (by rintro z (hz|⟨t,_,rfl⟩);exacts [le_of_lt (show 0<z.im from hz),by simp [Hbar]]))
    hGd hGde hGdr hGd₀ hPhys hPcont hPmap hδ hδarg hθ hδ0 hθ0 hα

end IGBlueprint.Lib.N25_6
