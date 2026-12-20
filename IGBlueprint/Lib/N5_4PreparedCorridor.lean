import IGBlueprint.Lib.N5_4PositiveRecord

/-! The full geometric and field-law preparation of the unforced
fixed-corridor landing comparison, with a positive reference event. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter MeasureTheory
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

theorem prepare_unforced_corridor_with_launch {k r x : ℝ} {w : Word} {J : Set ℝ}
    (hk : flowing k) (hw : w.ready) (hu : ∀ s, w.cum s 0 = 0)
    (hJ : OpenReading w .right J r) (hmarks : Disjoint J w.marks)
    (hr : r ∈ Ioo (crit k) (avoid k)) (hx : x ∈ J)
    {c : Curve} {T : Region} (hc : Crosscut half c) (h0 : c.start = pt 0)
    (h1 : c.finish = realPt x) (hT : IsOpen T) (ht : c.trace ⊆ T) :
    ∃ (U : Set ℂ) (F : SphereMap) (b e : ℝ) (a : ℂ → ℝ) (n : ℕ),
      IsOpen U ∧ U ⊆ H ∧ 0 < b ∧ 0 < e ∧ e < b/4 ∧
      ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧
      F '' closure half = pt '' closure U ∧ F '' closure half ⊆ T ∧
      F (pt 0) = pt 0 ∧ F (realPt b) = realPt x ∧
      IsConformalBijection (localCoord F) H U ∧ MapsTo F half half ∧
      Lift H (localCoord F) a ∧
      MapsTo F (realPt '' Icc (b-e/2) (b+e/2)) (realPt '' J) ∧
      (∀ t ∈ Ioo (-e) e, F (realPt t) = realPt ((localCoord F t).re)) ∧
      StrictMonoOn (fun t : ℝ => (localCoord F t).re) (Ioo (-e) e) ∧
      (∀ t ∈ Ioo (-e) e, Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      (∀ t ∈ Ioo (-e) e, t ≠ 0 →
        (localCoord F t).re ∉ w.marks ∧ t ∉ (Word.one .right (b/2) r).marks ∧
        w.heights k (localCoord F t).re = (Word.one .right (b/2) r).heights k t) ∧
      let I := Ioo (-e) e ∪ Ioo (b-e) (b+e)
      let K := realPt '' Icc (b-e/2) (b+e/2)
      Positive (chordal k (.one .right (b/2) r)) {c | CLQ K (pt '' innerRecord I n) ∅ c} ∧
      Equivalent ((w.field k).map (coordField (observation I n) (localCoord F) a (chi k)))
        (((Word.one .right (b/2) r).field k).map (restrictField (observation I n))) := by
  obtain ⟨U,Γ,hΓ,hUΓ,hUH,hUT,hcontact,hcollar,y,hy,hyim,Ψ,hΨ,hΨc,hΨi,-,hΨ0,hΨx,hΨxi,hlim⟩ :=
    exists_chart_in_tube hJ hmarks hx hc h0 h1 hT ht
  have hUo : IsOpen U := hUΓ.symm ▸ InteractingSLE.WangWu.isOpen_jordanIn hΓ
  have hUb : Bornology.IsBounded U := hUΓ.symm ▸ InteractingSLE.WangWu.isBounded_jordanIn hΓ
  have hyfr : y ∈ frontier U := by
    rw [hUΓ,InteractingSLE.WangWu.frontier_jordanIn hΓ]
    exact hy
  have hycl := frontier_subset_closure hyfr
  have hyU : y ∉ U := fun h => hyfr.2 (hUo.interior_eq.symm ▸ h)
  have hK := hUb.isCompact_closure
  obtain ⟨F,hFc,hFi,hFim,hFy,hF,hInv⟩ :=
    exists_inverse_chart hUo hK hycl hyU hΨ hΨc hΨi hlim
  let b := (Ψ (x : ℂ)).re
  have hb : 0 < b := hΨx
  have hxpos : 0 < x := by simpa [Side.ray,Side.sign] using hJ.2.2.1 hx
  have hΨxb : Ψ (x : ℂ) = (b : ℂ) := Complex.ext (by simp [b]) (by simp [hΨxi])
  obtain ⟨δ₀,hδ₀,hδ₀U⟩ := hcollar 0 (by simp)
  obtain ⟨δ₁,hδ₁,hδ₁U⟩ := hcollar x (by simp)
  have hcl (t δ : ℝ) (hδ : 0 < δ) (hδU : ball (t : ℂ) δ ∩ H ⊆ U) :
      (t : ℂ) ∈ closure U := by
    apply closure_mono hδU
    refine isOpen_ball.inter_closure ⟨mem_ball_self hδ,?_⟩
    change (t : ℂ) ∈ closure QuantumZipper.H
    rw [InteractingSLE.closure_H]
    change 0 ≤ (t : ℂ).im
    simp
  have h0cl : (0 : ℂ) ∈ closure U := by simpa using hcl 0 δ₀ hδ₀ hδ₀U
  have hxcl := hcl x δ₁ hδ₁ hδ₁U
  have hy0 : (0 : ℂ) ≠ y := fun h => hyim.ne' (by rw [← h,Complex.zero_im])
  have hyx : (x : ℂ) ≠ y := fun h => hyim.ne' (by rw [← h,Complex.ofReal_im])
  have hF0 := hInv 0 h0cl hy0
  rw [hΨ0] at hF0
  have hFb := hInv (x : ℂ) hxcl hyx
  rw [hΨxb] at hFb
  have hcol₀ : UpperCollar H F 0 := chart_upperCollar hUH hFc hFi hFim hF
    hΨc hΨ.2.mapsTo hInv hyU hyim (a := 0) (b := 0) (by simpa using hΨ0)
    (by simpa using h0cl) hδ₀ hδ₀U
  have hcol₁ : UpperCollar H F b := chart_upperCollar hUH hFc hFi hFim hF
    hΨc hΨ.2.mapsTo hInv hyU hyim hΨxb hxcl hδ₁ hδ₁U
  obtain ⟨d,hd,hdb,a,ha,ha₀,ha₁,hreal₀,hreal₁,hmono₀,hmono₁⟩ :=
    calibrate_ordered_inverse hxpos hb hUH hFc hFi hFim hF hF0 hFb hcol₀ hcol₁
  obtain ⟨hfin,hfc,hfi⟩ := coord_on_closed_half hFc hFi hFim
  have hfr₀ (t : ℝ) (ht : t ∈ Ioo (-d) d) : (localCoord F t).im = 0 := by
    change (value (F (realPt t))).im = 0
    rw [hreal₀ t ht]
    rfl
  have hfr₁ (t : ℝ) (ht : t ∈ Ioo (b-d) (b+d)) : (localCoord F t).im = 0 := by
    change (value (F (realPt t))).im = 0
    rw [hreal₁ t ht]
    rfl
  have hfb : localCoord F b = (x : ℂ) := congrArg value hFb
  have hf0 : localCoord F 0 = 0 := congrArg value hF0
  obtain ⟨e₀,he₀,he₀d,he₀b,hmatch⟩ := match_reference_heights hw.1 hu hJ hmarks hx hb hd
    hfc hf0 hfb hfr₀ hfr₁ hmono₀ k
  have hcont : Continuous (fun t : ℝ => (localCoord F t).re) := by
    have h : ContinuousOn (fun t : ℝ => localCoord F t) univ :=
      hfc.comp Complex.continuous_ofReal.continuousOn
        (fun t ht => by change 0 ≤ (t : ℂ).im; simp)
    exact Complex.continuous_re.comp (continuousOn_univ.1 h)
  have hrJ : ∀ᶠ t : ℝ in 𝓝 b, (localCoord F t).re ∈ J :=
    (hcont.tendsto b).eventually (hJ.1.mem_nhds (by rw [hfb,Complex.ofReal_re]; exact hx))
  obtain ⟨e₁,he₁,he₁'⟩ := Metric.eventually_nhds_iff.1 hrJ
  let e := min e₀ e₁ / 2
  have he : 0 < e := half_pos (lt_min he₀ he₁)
  have he0 : e < e₀ := by dsimp [e]; linarith [min_le_left e₀ e₁]
  have he1 : e < e₁ := by dsimp [e]; linarith [min_le_right e₀ e₁]
  have hed : e < d := he0.trans he₀d
  have heb : e < b/2 := he0.trans he₀b
  have heb4 : e < b/4 := by dsimp [e]; linarith [min_le_left e₀ e₁]
  have hsub₀ : Ioo (-e) e ⊆ Ioo (-d) d := Ioo_subset_Ioo (by linarith) hed.le
  have hsub₁ : Ioo (b-e) (b+e) ⊆ Ioo (b-d) (b+d) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hsub : Ioo (-e) e ∪ Ioo (b-e) (b+e) ⊆ Ioo (-e₀) e₀ ∪ Ioo (b-e₀) (b+e₀) :=
    union_subset_union (Ioo_subset_Ioo (by linarith) he0.le)
      (Ioo_subset_Ioo (by linarith) (by linarith))
  have hm : MapsTo (localCoord F) H H := hF.2.mapsTo.mono subset_rfl hUH
  obtain ⟨n,hpos,hequiv⟩ := positive_matched_reference hk hr hb he heb hF.1 hfi hfc hm ha
    (fun t ht => ht.elim (fun h => hfr₀ t (hsub₀ h)) (fun h => hfr₁ t (hsub₁ h)))
    (fun t ht => ht.elim (fun h => ha₀ t (hsub₀ h)) (fun h => ha₁ t (hsub₁ h)))
    (fun t ht => hmatch t (hsub ht))
  refine ⟨U,F,b,e,a,n,hUo,hUH,hb,he,heb4,hFc,hFi,hFim,hFim.symm ▸ hUT,hF0,hFb,
    hF,?_,ha,?_,?_,hmono₀.mono hsub₀,fun t ht => ha₀ t (hsub₀ ht),
    fun t ht => hmatch t (hsub (Or.inl ht)),hpos,hequiv⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [hfin z (show 0 < z.im from hz).le]
    exact mem_image_of_mem pt (hm hz)
  · rintro _ ⟨t,ht,rfl⟩
    have ht' : t ∈ Ioo (b-e) (b+e) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have htJ : (localCoord F t).re ∈ J := he₁' (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2,he1])
    rw [hreal₁ t (hsub₁ ht')]
    exact ⟨_,htJ,rfl⟩
  · intro t ht
    exact hreal₀ t (hsub₀ ht)

theorem prepare_unforced_corridor {k r x : ℝ} {w : Word} {J : Set ℝ}
    (hk : flowing k) (hw : w.ready) (hu : ∀ s, w.cum s 0 = 0)
    (hJ : OpenReading w .right J r) (hmarks : Disjoint J w.marks)
    (hr : r ∈ Ioo (crit k) (avoid k)) (hx : x ∈ J)
    {c : Curve} {T : Region} (hc : Crosscut half c) (h0 : c.start = pt 0)
    (h1 : c.finish = realPt x) (hT : IsOpen T) (ht : c.trace ⊆ T) :
    ∃ (U : Set ℂ) (F : SphereMap) (b e : ℝ) (a : ℂ → ℝ) (n : ℕ),
      IsOpen U ∧ U ⊆ H ∧ 0 < b ∧ 0 < e ∧ e < b/2 ∧
      ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧
      F '' closure half = pt '' closure U ∧ F '' closure half ⊆ T ∧
      F (pt 0) = pt 0 ∧ F (realPt b) = realPt x ∧
      IsConformalBijection (localCoord F) H U ∧ MapsTo F half half ∧
      Lift H (localCoord F) a ∧
      MapsTo F (realPt '' Icc (b-e/2) (b+e/2)) (realPt '' J) ∧
      let I := Ioo (-e) e ∪ Ioo (b-e) (b+e)
      let K := realPt '' Icc (b-e/2) (b+e/2)
      Positive (chordal k (.one .right (b/2) r)) {c | CLQ K (pt '' innerRecord I n) ∅ c} ∧
      Equivalent ((w.field k).map (coordField (observation I n) (localCoord F) a (chi k)))
        (((Word.one .right (b/2) r).field k).map (restrictField (observation I n))) := by
  obtain ⟨U,F,b,e,a,n,hUo,hUH,hb,he,heb,hFc,hFi,hFim,hFT,hF0,hFb,
    hF,hFH,ha,hFJ,-,-,-,-,hpos,hequiv⟩ :=
    prepare_unforced_corridor_with_launch hk hw hu hJ hmarks hr hx hc h0 h1 hT ht
  exact ⟨U,F,b,e,a,n,hUo,hUH,hb,he,by linarith,hFc,hFi,hFim,hFT,hF0,hFb,
    hF,hFH,ha,hFJ,hpos,hequiv⟩

end IGBlueprint.Lib.N5_4
