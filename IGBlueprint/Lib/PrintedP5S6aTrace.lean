import IGBlueprint.Lib.PrintedP5S6aOld
import IGBlueprint.Lib.PrintedP5S6aFibre

/-!
The trace of a ray which runs along an arc near an interior point `x` of the arc: in a disk about `x`
the trace is met once, at increasing times. So `x` splits the rest of the trace into a part drawn before
and a part drawn after, and the force point is mapped into the first and the driver into the second.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

/-- A trace does not stay the same on an interval of times. -/
theorem trace_strict {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ T)
    (h : ∀ v ∈ Ioc a b, e.η v ∈ e.trace a) : a = b := by
  have hsub : e.trace b = e.trace a := by
    refine subset_antisymm ?_ (insert_subset_insert (image_mono (Iic_subset_Iic.2 hab)))
    rintro z (rfl | ⟨v,hv,rfl⟩)
    · exact mem_insert _ _
    rcases le_or_gt v a with h' | h'
    · exact mem_insert_of_mem _ ⟨v,h',rfl⟩
    · exact h v ⟨h',hv⟩
  have h1 := capOf_trace hg (hab.trans hb)
  have h2 := capOf_trace hg hb
  rw [hsub,h1] at h2
  exact h2

/-- What is used of the trace near a point of the arc. -/
structure SplitTrace (e : PlaneRay) (T : ℝ) (x : ℂ) (ρ s : ℝ) : Prop where
  lt : s < T
  eta : e.η s = x
  radius : 0 < ρ
  past_not_mem : x ∉ insert 0 (e.η '' Iio s)
  future_not_mem : x ∉ e.η '' Ioc s T
  past_conn : IsPreconnected (insert 0 (e.η '' Iio s))
  future_conn : IsPreconnected (e.η '' Ioc s T)
  past_closure : closure (insert 0 (e.η '' Iio s)) ⊆ insert 0 (e.η '' Iio s) ∪ {x}
  future_closure : closure (e.η '' Ioc s T) ⊆ e.η '' Ioc s T ∪ {x}
  split : e.trace T = insert 0 (e.η '' Iio s) ∪ {x} ∪ e.η '' Ioc s T
  force : F (e.trace T) (cis (-(e.U T+e.X T))) ∈ insert 0 (e.η '' Iio s)
  tip : F (e.trace T) (cis (-e.U T)) ∈ e.η '' Ioc s T

theorem split_trace {arc : ℝ → ℂ} (h : ArcData arc) {τ₀ : ℝ} (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) {ρ : ℝ}
    (hρ : 0 < ρ) (h0 : arc 0 ∉ closedBall (arc τ₀) ρ) (h1 : arc 1 ∉ closedBall (arc τ₀) ρ)
    {e : PlaneRay} {T : ℝ} {q : ℂ} (he : ArcRay e T q arc (arc τ₀) ρ) :
    ∃ s, SplitTrace e T (arc τ₀-q) ρ s := by
  obtain ⟨hc,⟨u,t,hut,htT,hinj,hu0,ht1,himg⟩,hnear,hfree⟩ := he
  have hg := hc.1
  have hηc : ContinuousOn e.η (Iic T) := hg.2.2.1
  set x := arc τ₀-q with hx
  have hdist (z : ℂ) : dist z x = dist (z+q) (arc τ₀) := by
    rw [hx,dist_eq_norm,dist_eq_norm]; congr 1; ring
  have hfar_u : ρ < dist (e.η u) x := by
    rw [hdist,hu0]; exact not_le.1 (fun h => h0 (mem_closedBall.2 h))
  have hfar_t : ρ < dist (e.η t) x := by
    rw [hdist,ht1]; exact not_le.1 (fun h => h1 (mem_closedBall.2 h))
  have hIcc : Icc u t ⊆ Iic T := fun v hv => hv.2.trans htT
  have hmemT (w : ℂ) (hw : w ∈ e.trace T) (hd : dist w x ≤ ρ) : ∃ σ ∈ Icc u t, e.η σ = w := by
    have h2 : w+q ∈ arc '' Icc 0 1 := by
      refine hnear (w+q) (mem_closedBall.2 (hdist w ▸ hd)) ?_
      rwa [add_sub_cancel_right]
    rw [← himg] at h2
    obtain ⟨σ,hσ,h3⟩ := h2
    exact ⟨σ,hσ,add_right_cancel h3⟩
  obtain ⟨s,hs,hse⟩ : ∃ s ∈ Icc u t, e.η s+q = arc τ₀ := by
    have : arc τ₀ ∈ arc '' Icc 0 1 := mem_image_of_mem _ (Ioo_subset_Icc_self hτ)
    rw [← himg] at this
    exact this
  have hsx : e.η s = x := by rw [hx,← hse,add_sub_cancel_right]
  have hsu : u < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    rw [← h] at hsx
    rw [hsx,dist_self] at hfar_u
    exact lt_asymm hρ hfar_u
  have hst : s < t := by
    refine lt_of_le_of_ne hs.2 fun h => ?_
    rw [h] at hsx
    rw [hsx,dist_self] at hfar_t
    exact lt_asymm hρ hfar_t
  have hsT : s < T := hst.trans_le htT
  -- an interval of times about `σ` on which the ray stays in the disk
  have hstay (σ : ℝ) (hσ : σ ∈ Ioo u t) (hd : dist (e.η σ) x < ρ) :
      ∃ r > 0, u < σ-r ∧ σ+r < t ∧ ∀ v ∈ Icc (σ-r) (σ+r), dist (e.η v) x < ρ := by
    have hσT : σ < T := hσ.2.trans_le htT
    have hca : ContinuousAt e.η σ := hηc.continuousAt (Iic_mem_nhds hσT)
    have h2 : ∀ᶠ v in 𝓝 σ, dist (e.η v) x < ρ :=
      (hca.dist continuousAt_const).eventually (Iio_mem_nhds hd)
    obtain ⟨r,hr,h3⟩ := Metric.eventually_nhds_iff.1 h2
    set r' := min (r/2) (min ((σ-u)/2) ((t-σ)/2)) with hr'
    have h4 : 0 < r' := lt_min (half_pos hr) (lt_min (by linarith [hσ.1]) (by linarith [hσ.2]))
    have h5 : r' ≤ r/2 := min_le_left _ _
    have h6 : r' ≤ (σ-u)/2 := (min_le_right _ _).trans (min_le_left _ _)
    have h7 : r' ≤ (t-σ)/2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨r',h4,by linarith [hσ.1],by linarith [hσ.2],fun v hv => h3 ?_⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_le.2 ⟨?_,?_⟩) (show r' < r by linarith)
    · linarith [hv.1]
    · linarith [hv.2]
  have hu : ∀ w ∈ e.trace u, ρ ≤ dist w x := by
    intro w hw
    by_contra hcon
    rw [not_le] at hcon
    have huT : u ≤ T := (hut.le).trans htT
    have hwT : w ∈ e.trace T := insert_subset_insert (image_mono (Iic_subset_Iic.2 huT)) hw
    obtain ⟨σ,hσ,hσw⟩ := hmemT w hwT hcon.le
    have hσ' : σ ∈ Ioo u t := by
      refine ⟨lt_of_le_of_ne hσ.1 fun h => ?_,lt_of_le_of_ne hσ.2 fun h => ?_⟩
      · rw [h,hσw] at hfar_u; exact lt_asymm hcon hfar_u
      · rw [← h,hσw] at hfar_t; exact lt_asymm hcon hfar_t
    obtain ⟨r,hr,hr1,hr2,hr3⟩ := hstay σ hσ' (hσw ▸ hcon)
    have hK := hull_trace hg huT
    have hside : (∀ v ∈ Icc (σ-r) σ, e.η v ∈ e.trace u) ∨ (∀ v ∈ Icc σ (σ+r), e.η v ∈ e.trace u) := by
      by_contra hno
      rw [not_or] at hno
      obtain ⟨hno1,hno2⟩ := hno
      push Not at hno1 hno2
      obtain ⟨a,ha,haK⟩ := hno1
      obtain ⟨b,hb,hbK⟩ := hno2
      have hwK : e.η σ ∈ e.trace u := hσw ▸ hw
      have haσ : a < σ := lt_of_le_of_ne ha.2 fun h => haK (h ▸ hwK)
      have hσb : σ < b := lt_of_le_of_ne hb.1 fun h => hbK (h ▸ hwK)
      have hau : u < a := hr1.trans_le ha.1
      have hbt : b < t := hb.2.trans_lt hr2
      have hcpt (c d : ℝ) (hc : u ≤ c) (hd : d ≤ t) : IsClosed (e.η '' Icc c d) :=
        (isCompact_Icc.image_of_continuousOn
          (hηc.mono fun v hv => (hv.2.trans hd).trans htT)).isClosed
      set V := e.η '' Icc a b with hV
      set W := ball x ρ \ (e.η '' Icc u a ∪ e.η '' Icc b t) with hW
      have hWo : IsOpen W :=
        isOpen_ball.sdiff ((hcpt u a le_rfl (by linarith)).union (hcpt b t (by linarith) le_rfl))
      have hVc : IsClosed V := hcpt a b hau.le hbt.le
      have hKV : ∀ z ∈ e.trace u, z ∈ V → z ∈ W := by
        rintro z hz ⟨v,hv,rfl⟩
        have hva : a < v := lt_of_le_of_ne hv.1 fun h => haK (h ▸ hz)
        have hvb : v < b := lt_of_le_of_ne hv.2 fun h => hbK (h ▸ hz)
        have hvI : v ∈ Icc u t := ⟨by linarith,by linarith⟩
        refine ⟨mem_ball.2 (hr3 v ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩),?_⟩
        rintro (⟨c,hc,h⟩ | ⟨c,hc,h⟩)
        · have := hinj ⟨hc.1,by linarith [hc.2]⟩ hvI h
          linarith [hc.2]
        · have := hinj ⟨by linarith [hc.1],hc.2⟩ hvI h
          linarith [hc.1]
      have huK : e.η u ∈ e.trace u := mem_insert_of_mem _ ⟨u,self_mem_Iic,rfl⟩
      have huV : e.η u ∉ V := by
        rintro ⟨v,hv,h⟩
        have := hinj ⟨by linarith [hv.1],by linarith [hv.2]⟩ (left_mem_Icc.2 hut.le) h
        linarith [hv.1]
      obtain ⟨z,hz,hzW,hzV⟩ := hK.conn.isPreconnected W Vᶜ hWo hVc.isOpen_compl
        (fun z hz => by
          by_cases hzV : z ∈ V
          · exact Or.inl (hKV z hz hzV)
          · exact Or.inr hzV)
        ⟨e.η σ,hwK,hKV _ hwK ⟨σ,⟨haσ.le,hσb.le⟩,rfl⟩⟩ ⟨e.η u,huK,huV⟩
      obtain ⟨hzb,hzn⟩ := hzW
      have hzT : z ∈ e.trace T := insert_subset_insert (image_mono (Iic_subset_Iic.2 huT)) hz
      obtain ⟨v,hv,rfl⟩ := hmemT z hzT (mem_ball.1 hzb).le
      rcases le_or_gt v a with h | h
      · exact hzn (Or.inl ⟨v,⟨hv.1,h⟩,rfl⟩)
      rcases le_or_gt b v with h' | h'
      · exact hzn (Or.inr ⟨v,⟨h',hv.2⟩,rfl⟩)
      exact hzV ⟨v,⟨h.le,h'.le⟩,rfl⟩
    obtain ⟨a,b,hab,hau,hbT,hmem⟩ : ∃ a b, a < b ∧ u < a ∧ b ≤ T ∧ ∀ v ∈ Icc a b, e.η v ∈ e.trace u := by
      rcases hside with h | h
      · exact ⟨σ-r,σ,by linarith,hr1,by linarith [hσ'.2],h⟩
      · exact ⟨σ,σ+r,by linarith,hσ'.1,by linarith,h⟩
    refine hab.ne (trace_strict hg hab.le hbT fun v hv => ?_)
    exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hau.le)) (hmem v (Ioc_subset_Icc_self hv))
  have hafter : ∀ v ∈ Ioc t T, ρ ≤ dist (e.η v) x := by
    intro v hv
    by_contra hcon
    rw [not_le] at hcon
    set Z := Icc t v ∩ (fun w => dist (e.η w) x) ⁻¹' Ici ρ with hZ
    have hcont : ContinuousOn (fun w => dist (e.η w) x) (Icc t v) :=
      (continuous_id.dist continuous_const).comp_continuousOn
        (hηc.mono (show Icc t v ⊆ Iic T from fun w hw => hw.2.trans hv.2))
    have hZc : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        inter_subset_left
    have hZne : Z.Nonempty := ⟨t,left_mem_Icc.2 hv.1.le,hfar_t.le⟩
    obtain ⟨σ,hσ,hmax⟩ := hZc.exists_isGreatest hZne
    have hσv : σ < v := lt_of_le_of_ne hσ.1.2 fun h => by
      have : ρ ≤ dist (e.η σ) x := hσ.2
      rw [h] at this; exact lt_irrefl _ (this.trans_lt hcon)
    have h2 : (σ+v)/2 = v := by
      refine trace_strict hg (by linarith) hv.2 fun w hw => ?_
      have hwd : dist (e.η w) x < ρ := by
        by_contra h
        rw [not_lt] at h
        have : w ∈ Z := ⟨⟨by linarith [hσ.1.1,hw.1],hw.2⟩,h⟩
        linarith [hmax this,hw.1]
      have hwT : e.η w ∈ e.trace T := mem_insert_of_mem _ ⟨w,hw.2.trans hv.2,rfl⟩
      obtain ⟨c,hc,h⟩ := hmemT _ hwT hwd.le
      exact mem_insert_of_mem _ ⟨c,show c ≤ (σ+v)/2 by linarith [hc.2,hσ.1.1],h⟩
    linarith
  have hball : ∀ v ≤ T, dist (e.η v) x < ρ → v ∈ Ioo u t := by
    intro v hv hd
    refine ⟨not_le.1 fun h => ?_,not_le.1 fun h => ?_⟩
    · exact not_lt.2 (hu _ (mem_insert_of_mem _ ⟨v,h,rfl⟩)) hd
    · rcases h.eq_or_lt with h' | h'
      · rw [← h'] at hd; exact lt_asymm hd hfar_t
      · exact not_lt.2 (hafter v ⟨h',hv⟩) hd
  have hxd : dist x x < ρ := by rwa [dist_self]
  have honce (v : ℝ) (hv : v ≤ T) (h : e.η v = x) : v = s := by
    have h2 := hball v hv (h ▸ hxd)
    exact hinj (Ioo_subset_Icc_self h2) hs (h.trans hsx.symm)
  have hpast : x ∉ insert 0 (e.η '' Iio s) := by
    rintro (h | ⟨v,hv,h⟩)
    · have := hu 0 (mem_insert _ _)
      rw [← h] at this
      exact not_lt.2 this hxd
    · exact (ne_of_lt hv) (honce v (le_of_lt (lt_trans hv hsT)) h)
  have hfut : x ∉ e.η '' Ioc s T := by
    rintro ⟨v,hv,h⟩
    exact (ne_of_gt hv.1) (honce v hv.2 h)
  have hpc : IsPreconnected (insert 0 (e.η '' Iio s)) := by
    have h2 : IsPreconnected (e.η '' Iio s) :=
      isPreconnected_Iio.image _ (hηc.mono fun v hv => (le_of_lt (lt_trans hv hsT)))
    refine h2.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    exact mem_closure_of_tendsto hg.1 ((eventually_lt_atBot s).mono fun v hv => mem_image_of_mem _ hv)
  have hfc : IsPreconnected (e.η '' Ioc s T) :=
    isPreconnected_Ioc.image _ (hηc.mono fun v hv => hv.2)
  have hpcl : closure (insert 0 (e.η '' Iio s)) ⊆ insert 0 (e.η '' Iio s) ∪ {x} := by
    refine (closure_minimal (insert_subset_insert (image_mono Iio_subset_Iic_self))
      (hull_trace hg hsT.le).comp.isClosed).trans ?_
    rintro z (rfl | ⟨v,hv,rfl⟩)
    · exact Or.inl (mem_insert _ _)
    rcases (mem_Iic.1 hv).eq_or_lt with h | h
    · exact Or.inr (by rw [h,hsx]; rfl)
    · exact Or.inl (mem_insert_of_mem _ ⟨v,h,rfl⟩)
  have hfcl : closure (e.η '' Ioc s T) ⊆ e.η '' Ioc s T ∪ {x} := by
    refine (closure_minimal (image_mono Ioc_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn (hηc.mono fun v hv => hv.2)).isClosed).trans ?_
    rintro z ⟨v,hv,rfl⟩
    rcases hv.1.eq_or_lt with h | h
    · exact Or.inr (by rw [← h,hsx]; rfl)
    · exact Or.inl ⟨v,⟨h,hv.2⟩,rfl⟩
  have hsplit : e.trace T = insert 0 (e.η '' Iio s) ∪ {x} ∪ e.η '' Ioc s T := by
    unfold PlaneRay.trace
    rw [← Iio_union_Icc_eq_Iic hsT.le,← Ioc_insert_left hsT.le,image_union,image_insert_eq,hsx]
    ext z
    simp only [mem_insert_iff,mem_union,mem_singleton_iff]
    tauto
  -- an earlier point of the arc, not touched again, and a circle point over it
  obtain ⟨r,hr,hr1,hr2,hr3⟩ := hstay s ⟨hsu,hst⟩ (hsx ▸ hxd)
  set p := e.η (s-r) with hp
  have hpd : dist p x < ρ := hr3 _ ⟨le_rfl,by linarith⟩
  have hfar : p ∉ e.η '' Icc (s-r/2) T := by
    rintro ⟨v,hv,h⟩
    have h2 := hball v hv.2 (h ▸ hpd)
    have := hinj (Ioo_subset_Icc_self h2) ⟨hr1.le,by linarith⟩ h
    linarith [hv.1]
  have hpT : p ∈ e.trace T := mem_insert_of_mem _ ⟨s-r,show s-r ≤ T by linarith,rfl⟩
  have hh := hull_trace hg (le_refl T)
  have hext : e.exterior T = ext (e.trace T) := by
    have hcap := capOf_trace hg (le_refl T)
    have := (Hull.ray_eq (e := e) (K := e.trace T) (by rw [hcap])).2.1
    rwa [hcap] at this
  have hpcl' : p ∈ closure (ext (e.trace T)) := by
    have h2 : p+q ∈ arc '' Icc 0 1 := by
      rw [← himg]
      exact ⟨s-r,⟨hr1.le,by linarith⟩,rfl⟩
    have h3 : p+q ∈ closure (arc '' Icc 0 1)ᶜ := by
      have h4 : p+q-arc 0 ∈ baseArc arc := ArcData.sub_mem_base.2 h2
      have h5 := h.subset_closure_ext h4
      rw [h.ext_base] at h5
      have h6 := (Homeomorph.addRight (arc 0)).image_closure (baseArc arc)ᶜ
      have h7 : p+q ∈ (Homeomorph.addRight (arc 0)) '' closure (baseArc arc)ᶜ :=
        ⟨_,h5,by simp⟩
      rw [h6] at h7
      refine closure_mono ?_ h7
      rintro z ⟨w,hw,rfl⟩ hz
      exact hw (by simpa using ArcData.sub_mem_base.2 hz)
    have h8 : p+q ∈ closure (ball (arc τ₀) ρ \ arc '' Icc 0 1) := by
      rw [Set.sdiff_eq]
      exact isOpen_ball.inter_closure ⟨mem_ball.2 (hdist p ▸ hpd),h3⟩
    have h9 := (Homeomorph.addRight (-q)).image_closure (ball (arc τ₀) ρ \ arc '' Icc 0 1)
    have h10 : p ∈ (Homeomorph.addRight (-q)) '' closure (ball (arc τ₀) ρ \ arc '' Icc 0 1) :=
      ⟨_,h8,by simp⟩
    rw [h9] at h10
    refine closure_mono ?_ h10
    rintro z ⟨w,hw,rfl⟩
    have := hfree w hw
    rw [hext] at this
    simpa [sub_eq_add_neg] using this
  obtain ⟨a,ha,haF⟩ := hull_circle hh hpT hpcl'
  have hforce : F (e.trace T) (cis (-(e.U T+e.X T))) ∈ insert 0 (e.η '' Iio s) := by
    have h2 := force_mem hc (s := s-r/2) (by linarith) ha (haF.symm ▸ hfar)
    exact insert_subset_insert (image_mono (Iic_subset_Iio.2 (by linarith))) h2
  have htip : F (e.trace T) (cis (-e.U T)) ∈ e.η '' Ioc s T := by
    rw [F_driver hg le_rfl]
    exact ⟨T,⟨hsT,le_rfl⟩,rfl⟩
  exact ⟨s,hsT,hsx,hρ,hpast,hfut,hpc,hfc,hpcl,hfcl,hsplit,hforce,htip⟩

end IGBlueprint.PrintedP5
