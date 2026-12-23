import IGBlueprint.Lib.N77_2FinLop

/-! The walk around a loop with a tail. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib
namespace Walk

variable {φ k : ℝ → Sph}

/-- **Both sides of a loop with a tail.** The loop is `[u,v]`, the tail
`[v,t]`. From one access of the double point, one side goes once around the
loop and then along the tail, the other goes along the tail only. -/
theorem loop {u v t : ℝ} (h : Walk φ (k '' Icc u t)) (hk : ContinuousOn k (Icc u t)) (huv : u < v) (hvt : v < t)
    (he : k u = k v) (hi : InjOn k (Ioc u t)) (h0 : φ 0 = k t) (hz : ∃ x ∈ Icc 0 (2*π), φ x ∉ k '' Icc v t) :
    ∃ θ ∈ Ioo 0 (2*π), φ θ = k v ∧
      ((Curve.ofFun (fun x => φ (θ+x*(2*π-θ))) = Curve.ofFun (fun x => k (u+(t-u)*x)) ∧
        Curve.ofFun (fun x => φ (θ-x*θ)) = Curve.ofFun (fun x => k (v+(t-v)*x))) ∨
       (Curve.ofFun (fun x => φ (θ+x*(2*π-θ))) = Curve.ofFun (fun x => k (v+(t-v)*x)) ∧
        Curve.ofFun (fun x => φ (θ-x*θ)) = Curve.ofFun (fun x => k (u+(t-u)*x)))) := by
  have hut : u < t := huv.trans hvt
  -- the clock which forgets the loop
  obtain ⟨ρ,hρc,hρ⟩ := label_cont (q := fun s => max s v) isCompact_Icc hk (by fun_prop) fun x hx y hy hxy => by
    rcases hx.1.eq_or_lt with h1 | h1 <;> rcases hy.1.eq_or_lt with h2 | h2
    · rw [←h1,←h2]
    · have h3 : y = v := hi ⟨h2,hy.2⟩ ⟨huv,hvt.le⟩ (by rw [←hxy,←h1,he])
      rw [←h1,h3,max_self,max_eq_right huv.le]
    · have h3 : x = v := hi ⟨h1,hx.2⟩ ⟨huv,hvt.le⟩ (by rw [hxy,←h2,he])
      rw [←h2,h3,max_self,max_eq_right huv.le]
    · rw [hi ⟨h1,hx.2⟩ ⟨h2,hy.2⟩ hxy]
  have hv (x : ℝ) : ρ (φ x) ∈ Icc v t ∧ (v < ρ (φ x) → φ x = k (ρ (φ x))) ∧ (ρ (φ x) = v → φ x ∈ k '' Icc u v) := by
    obtain ⟨s,hs,hse⟩ := h.mem x
    rw [←hse,hρ s hs]
    refine ⟨⟨le_max_right _ _,max_le hs.2 hvt.le⟩,fun h1 => ?_,fun h1 => ⟨s,⟨hs.1,max_eq_right_iff.1 h1⟩,rfl⟩⟩
    rcases le_total s v with h2 | h2
    · rw [max_eq_right h2] at h1; exact (lt_irrefl _ h1).elim
    · rw [max_eq_left h2]
  have hgc : Continuous fun x => ρ (φ x) := hρc.comp_continuous h.cont h.mem
  have g0 : ρ (φ 0) = t := by rw [h0,hρ t ⟨hut.le,le_rfl⟩]; exact max_eq_left hvt.le
  have htip (x : ℝ) (hx : x ∈ Ioo 0 (2*π)) : ρ (φ x) < t := lt_of_le_of_ne (hv x).1.2 fun h1 =>
    h.tip x hx (by rw [(hv x).2.1 (h1 ▸ hvt),h1,h0])
  have hinj (s τ : ℝ) (hs : s ∈ Icc u t) (hτ : τ ∈ Ioo u t) (hτv : τ ≠ v) (hne : s ≠ τ) : k s ≠ k τ := by
    intro h1
    rcases hs.1.eq_or_lt with h2 | h2
    · rw [←h2,he] at h1
      exact hτv (hi ⟨huv,hvt.le⟩ ⟨hτ.1,hτ.2.le⟩ h1).symm
    · exact hne (hi ⟨h2,hs.2⟩ ⟨hτ.1,hτ.2.le⟩ h1)
  have pre (A : Set ℝ) (hA : A ⊆ Icc u t) (hAp : IsPreconnected A) : IsPreconnected (k '' A) := hAp.image _ (hk.mono hA)
  obtain ⟨θ₁,θ₂,p1,h12,p2,hA,hM,hZ⟩ := valley (g := fun x => ρ (φ x)) (m := v) (M := t) (L := 2*π) (by positivity)
    hgc.continuousOn g0 (by simp only [h.ends]; exact g0) (fun x _ => (hv x).1.1) htip (by
      obtain ⟨x,hx,hxn⟩ := hz
      refine ⟨x,hx,?_⟩
      by_contra hne
      have h1 : v < ρ (φ x) := lt_of_le_of_ne (hv x).1.1 (Ne.symm hne)
      exact hxn ⟨_,(hv x).1,((hv x).2.1 h1).symm⟩) hvt fun a b c ha hc hab hbc hpos e1 e2 => by
      have hτ : ρ (φ a) ∈ Ioo v t := ⟨hpos,htip a ha⟩
      have hτ' : ρ (φ a) ∈ Ioo u t := ⟨huv.trans hτ.1,hτ.2⟩
      have hno (s : ℝ) (hs : s ∈ Icc u t) (hne : s ≠ ρ (φ a)) := hinj s _ hs hτ' hτ.1.ne' hne
      have s1 : Ico u (ρ (φ a)) ⊆ Icc u t := fun x hx => ⟨hx.1,hx.2.le.trans hτ.2.le⟩
      have s2 : Ioc (ρ (φ a)) t ⊆ Icc u t := fun x hx => ⟨hτ'.1.le.trans hx.1.le,hx.2⟩
      refine h.two (p := k (ρ (φ a))) (pre _ s1 isPreconnected_Ico) (pre _ s2 isPreconnected_Ioc) (image_mono s1)
        (image_mono s2) ?_ ?_ ?_ ha hc hab hbc ((hv a).2.1 hpos) (by rw [e1]; exact (hv b).2.1 (e1 ▸ hpos))
        (by rw [e1,e2]; exact (hv c).2.1 (e2 ▸ e1 ▸ hpos))
      · rintro ⟨s,hs,hse⟩; exact hno s (s1 hs) hs.2.ne hse
      · rintro ⟨s,hs,hse⟩; exact hno s (s2 hs) hs.1.ne' hse
      · rintro _ ⟨s,hs,rfl⟩ hne
        rcases lt_trichotomy s (ρ (φ a)) with h1 | h1 | h1
        · exact Or.inl ⟨s,⟨hs.1,h1⟩,rfl⟩
        · exact (hne (by rw [h1])).elim
        · exact Or.inr ⟨s,⟨h1,hs.2⟩,rfl⟩
  have z1 : ρ (φ θ₁) = v := hZ θ₁ ⟨le_rfl,h12⟩
  have z2 : ρ (φ θ₂) = v := hZ θ₂ ⟨h12,le_rfl⟩
  -- the ends of the loop part are at the double point
  have hend (θ : ℝ) (l : Filter ℝ) [l.NeBot] (hl : l ≤ 𝓝 θ) (hθ : ρ (φ θ) = v) (hx : ∀ᶠ x in l, v < ρ (φ x)) :
      φ θ = k v := by
    have t1 : Tendsto (fun x => ρ (φ x)) l (𝓝[Icc u t] v) := tendsto_nhdsWithin_iff.2
      ⟨hθ ▸ (hgc.tendsto θ).mono_left hl,Eventually.of_forall fun x => ⟨huv.le.trans (hv x).1.1,(hv x).1.2⟩⟩
    have t2 := (hk v ⟨huv.le,hvt.le⟩).tendsto.comp t1
    refine tendsto_nhds_unique ((h.cont.tendsto θ).mono_left hl) (t2.congr' ?_)
    filter_upwards [hx] with x hx using ((hv x).2.1 hx).symm
  have ga (x : ℝ) (hx : x ∈ Ico 0 θ₁) : v < ρ (φ x) := z1 ▸ hA ⟨hx.1,hx.2.le⟩ ⟨p1.le,le_rfl⟩ hx.2
  have gb (x : ℝ) (hx : x ∈ Ioc θ₂ (2*π)) : v < ρ (φ x) := z2 ▸ hM ⟨le_rfl,p2.le⟩ ⟨hx.1.le,hx.2⟩ hx.1
  have w1 : φ θ₁ = k v := hend θ₁ (𝓝[<] θ₁) nhdsWithin_le_nhds z1 (by
    filter_upwards [Ioo_mem_nhdsLT p1] with x hx using ga x ⟨hx.1.le,hx.2⟩)
  have w2 : φ θ₂ = k v := hend θ₂ (𝓝[>] θ₂) nhdsWithin_le_nhds z2 (by
    filter_upwards [Ioo_mem_nhdsGT p2] with x hx using gb x ⟨hx.1,hx.2.le⟩)
  have kv : k v ∈ k '' Icc v t := ⟨v,⟨le_rfl,hvt.le⟩,rfl⟩
  have hlt : θ₁ < θ₂ := by
    refine h12.lt_of_ne fun h1 => ?_
    obtain ⟨x,hx,hxn⟩ := hz
    rcases lt_trichotomy x θ₁ with h2 | h2 | h2
    · exact hxn ⟨_,(hv x).1,((hv x).2.1 (ga x ⟨hx.1,h2⟩)).symm⟩
    · exact hxn (by rw [h2,w1]; exact kv)
    · exact hxn ⟨_,(hv x).1,((hv x).2.1 (gb x ⟨h1 ▸ h2,hx.2⟩)).symm⟩
  -- the loop part
  have svt : Ioc v t ⊆ Icc u t := fun x hx => ⟨(huv.trans hx.1).le,hx.2⟩
  have suv : Ioo u v ⊆ Icc u t := fun x hx => ⟨hx.1.le,(hx.2.trans hvt).le⟩
  have hin (x : ℝ) (hx : x ∈ Ioo θ₁ θ₂) : ∃ s ∈ Ioo u v, φ x = k s := by
    have hne : φ x ≠ k v := fun h1 => by
      refine h.two (p := k v) (pre _ suv isPreconnected_Ioo) (pre _ svt isPreconnected_Ioc) (image_mono suv)
        (image_mono svt) ?_ ?_ ?_ ⟨p1,h12.trans_lt p2⟩ ⟨p1.trans_le h12,p2⟩ hx.1 hx.2 w1 h1 w2
      · rintro ⟨s,hs,hse⟩; exact hs.2.ne (hi ⟨hs.1,(hs.2.trans hvt).le⟩ ⟨huv,hvt.le⟩ hse)
      · rintro ⟨s,hs,hse⟩; exact hs.1.ne' (hi ⟨huv.trans hs.1,hs.2⟩ ⟨huv,hvt.le⟩ hse)
      · rintro _ ⟨s,hs,rfl⟩ hne
        rcases lt_trichotomy s v with h1 | h1 | h1
        · exact Or.inl ⟨s,⟨lt_of_le_of_ne hs.1 fun h2 => hne (by rw [←h2,he]),h1⟩,rfl⟩
        · exact (hne (by rw [h1])).elim
        · exact Or.inr ⟨s,⟨h1,hs.2⟩,rfl⟩
    obtain ⟨s,hs,hse⟩ := (hv x).2.2 (hZ x ⟨hx.1.le,hx.2.le⟩)
    exact ⟨s,⟨lt_of_le_of_ne hs.1 fun h2 => hne (by rw [←hse,←h2,he]),lt_of_le_of_ne hs.2 fun h2 => hne (by rw [←hse,h2])⟩,hse.symm⟩
  choose! T hT hTe using hin
  have uv' {s : ℝ} (hs : s ∈ Ioo u v) : s ∈ Ioc u t := ⟨hs.1,(hs.2.trans hvt).le⟩
  have hTc : ContinuousOn T (Ioo θ₁ θ₂) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨φ ⁻¹' (k '' (Icc u v ∩ C)),?_,?_⟩
    · exact ((isCompact_Icc.inter_right hC).image_of_continuousOn
        (hk.mono fun x hx => ⟨hx.1.1,hx.1.2.trans hvt.le⟩)).isClosed.preimage h.cont
    · ext x
      constructor
      · rintro ⟨h1,hx⟩; exact ⟨⟨T x,⟨⟨(hT x hx).1.le,(hT x hx).2.le⟩,h1⟩,(hTe x hx).symm⟩,hx⟩
      · rintro ⟨⟨s,⟨hs,hsC⟩,hse⟩,hx⟩
        refine ⟨?_,hx⟩
        have h1 : s = T x := by
          by_contra h1
          exact hinj s (T x) ⟨hs.1,hs.2.trans hvt.le⟩ ⟨(hT x hx).1,(hT x hx).2.trans hvt⟩ (hT x hx).2.ne h1
            (hse.trans (hTe x hx))
        change T x ∈ C
        rw [←h1]; exact hsC
  have hTi : InjOn T (Ioo θ₁ θ₂) := by
    have key (x y : ℝ) (hx : x ∈ Ioo θ₁ θ₂) (hy : y ∈ Ioo θ₁ θ₂) (hxy : x < y) (hxe : T x = T y) : False := by
      have hτ := hT x hx
      have hτ' : T x ∈ Ioo u t := ⟨hτ.1,hτ.2.trans hvt⟩
      have s1 : Ico u (T x) ⊆ Icc u t := fun z hz => ⟨hz.1,hz.2.le.trans hτ'.2.le⟩
      have s2 : Ioc (T x) t ⊆ Icc u t := fun z hz => ⟨hτ'.1.le.trans hz.1.le,hz.2⟩
      have hA : IsPreconnected (k '' Ico u (T x) ∪ k '' Ioc (T x) t) :=
        IsPreconnected.union (k u) ⟨u,⟨le_rfl,hτ.1⟩,rfl⟩ ⟨v,⟨hτ.2,hvt.le⟩,he.symm⟩ (pre _ s1 isPreconnected_Ico)
          (pre _ s2 isPreconnected_Ioc)
      refine h.one (p := k (T x)) hA (union_subset (image_mono s1) (image_mono s2)) ?_ ?_
        ⟨p1.trans hx.1,hx.2.trans p2⟩ ⟨p1.trans hy.1,hy.2.trans p2⟩ hxy (hTe x hx) (by rw [hxe]; exact hTe y hy)
      · rintro (⟨s,hs,hse⟩ | ⟨s,hs,hse⟩)
        · exact hinj s _ (s1 hs) hτ' hτ.2.ne hs.2.ne hse
        · exact hinj s _ (s2 hs) hτ' hτ.2.ne hs.1.ne' hse
      · rintro _ ⟨s,hs,rfl⟩ hne
        rcases lt_trichotomy s (T x) with h1 | h1 | h1
        · exact Or.inl ⟨s,⟨hs.1,h1⟩,rfl⟩
        · exact (hne (by rw [h1])).elim
        · exact Or.inr ⟨s,⟨h1,hs.2⟩,rfl⟩
    intro x hx y hy hxe
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact (key x y hx hy h1 hxe).elim
    · exact h1
    · exact (key y x hy hx h1 hxe.symm).elim
  -- the tails
  have hvtI : InjOn k (Ioc v t) := hi.mono (Ioc_subset_Ioc_left huv.le)
  have hkv : ContinuousOn k (Icc v t) := hk.mono fun x hx => ⟨huv.le.trans hx.1,hx.2⟩
  have hφ' : Continuous fun x => φ (2*π-x) := h.cont.comp (by fun_prop)
  have hval (x : ℝ) (hx : x ∈ Icc θ₂ (2*π)) : φ x = k (ρ (φ x)) := by
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [←h1,z2,w2]
    · exact (hv x).2.1 (gb x ⟨h1,hx.2⟩)
  have hval' (x : ℝ) (hx : x ∈ Icc 0 θ₁) : φ x = k (ρ (φ x)) := by
    rcases hx.2.eq_or_lt with h1 | h1
    · rw [h1,z1,w1]
    · exact (hv x).2.1 (ga x ⟨hx.1,h1⟩)
  have hMr : StrictMonoOn (fun x => ρ (φ (2*π-x))) (Icc (2*π-θ₁) (2*π)) := fun x hx y hy hxy =>
    hA ⟨by linarith [hy.2],by linarith [hy.1]⟩ ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)
  have hup : Curve.ofFun (fun x => φ (θ₂+x*(2*π-θ₂))) = Curve.ofFun (fun x => k (v+(t-v)*x)) :=
    up_eq (G := fun x => ρ (φ x)) h.cont hkv hvt p2 (hM.mono Ioo_subset_Icc_self) (fun x _ => (hv x).1)
      (fun x hx => hval x ⟨hx.1.le,hx.2.le⟩) (h.ends.trans h0) (by
        have := small_of_cont p2 hgc.continuousOn
        simpa only [z2] using this) hvtI
  have hdn : Curve.ofFun (fun x => φ (θ₁-x*θ₁)) = Curve.ofFun (fun x => k (v+(t-v)*x)) := by
    have h1 := up_eq (φ := fun x => φ (2*π-x)) (G := fun x => ρ (φ (2*π-x))) (θ := 2*π-θ₁) (L := 2*π) hφ' hkv hvt
      (by linarith) (hMr.mono Ioo_subset_Icc_self) (fun x _ => (hv _).1)
      (fun x hx => hval' _ ⟨by linarith [hx.2],by linarith [hx.1]⟩) (by simpa using h0) (by
        have := small_of_cont (g := fun x => ρ (φ (2*π-x))) (show 2*π-θ₁ < 2*π by linarith) (hgc.comp (by fun_prop)).continuousOn
        simpa only [sub_sub_cancel,z1] using this) hvtI
    rw [←h1]
    congr 1; funext x; congr 1; ring
  rcases hTc.strictMonoOn_of_injOn_Ioo hlt hTi with hT' | hT'
  · refine ⟨θ₁,⟨p1,h12.trans_lt p2⟩,w1,Or.inl ⟨?_,hdn⟩⟩
    exact loop_up (g := fun x => ρ (φ x)) h.cont hk huv hvt hi hlt p2 hT' (fun x hx => ⟨hT x hx,hTe x hx⟩) hM
      (fun x hx => ⟨(hv x).1,hval x hx⟩) w1 (h.ends.trans h0)
  · refine ⟨θ₂,⟨p1.trans_le h12,p2⟩,w2,Or.inr ⟨hup,?_⟩⟩
    have hr {x : ℝ} (hx : x ∈ Ioo (2*π-θ₂) (2*π-θ₁)) : 2*π-x ∈ Ioo θ₁ θ₂ := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have h1 := loop_up (φ := fun x => φ (2*π-x)) (T := fun x => T (2*π-x)) (g := fun x => ρ (φ (2*π-x)))
      (θ₁ := 2*π-θ₂) (θ₂ := 2*π-θ₁) (L := 2*π) hφ' hk huv hvt hi (by linarith) (by linarith)
      (fun x hx y hy hxy => hT' (hr hy) (hr hx) (by linarith)) (fun x hx => ⟨hT _ (hr hx),hTe _ (hr hx)⟩) hMr
      (fun x hx => ⟨(hv _).1,hval' _ ⟨by linarith [hx.2],by linarith [hx.1]⟩⟩) (by simpa using w2) (by simpa using h0)
    rw [←h1]
    congr 1; funext x; congr 1; ring

end Walk

end IGBlueprint.Lib.N77_2Fin
