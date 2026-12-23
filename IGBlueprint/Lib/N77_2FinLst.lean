import IGBlueprint.Lib.N77_2FinRpt

/-! The last repeat before a fresh tip, and what is seen from outside. The proofs are those of the libraries of nodes 28.1 and 29.6, read
with the hypotheses `Rep` only. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N29_6Fin (Reps mem_trace)

variable {e : PlaneRay}

/-- Repeats which end in a compact window start in a compact window. -/
theorem exists_early (h : Rep e) {a t : ℝ} (hat : a ≤ t) :
    ∃ m ≤ a, ∀ u v, v ∈ Icc a t → e.η u = e.η v → m ≤ u := by
  have hηc := N24_5.continuous_η_of_generated h.gen
  obtain ⟨w,hw,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hat) hηc.norm.continuousOn
  have hsmall : ∀ᶠ r in atBot, ‖e.η r‖ < ‖e.η w‖ := by
    have h1 := (h.gen 0).1.norm
    rw [norm_zero] at h1
    exact h1.eventually (gt_mem_nhds (norm_pos_iff.2 (h.ne w)))
  obtain ⟨R,hR⟩ := eventually_atBot.1 hsmall
  refine ⟨min R a,min_le_right _ _,fun u v hv he => ?_⟩
  by_contra! hlt
  have h2 := hR u (hlt.le.trans (min_le_left _ _))
  rw [he] at h2
  exact not_lt_of_ge (hmin hv) h2

/-- **The last repeat before a fresh tip is attained.** -/
theorem exists_last_repeat (h : Rep e) {t : ℝ} (hf : ∀ u < t, e.η u ≠ e.η t) (hR : (Reps e t).Nonempty) :
    ∃ v, IsGreatest (Reps e t) v := by
  obtain ⟨a,hat,b,hba,hb⟩ := hR
  have hηc := N24_5.continuous_η_of_generated h.gen
  obtain ⟨m,hma,hm⟩ := exists_early h hat.le
  obtain ⟨l,hl,hli,hle⟩ := h.lift
  obtain ⟨δ,hδ,hsep⟩ := repeat_sep (m := m) (t := t) hl.continuousOn hli.injOn fun s _ => hle s
  let K : Set (ℝ × ℝ) := {z | z ∈ Icc m t ×ˢ Icc a t ∧ δ ≤ z.2-z.1 ∧ e.η z.1 = e.η z.2}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
      (isClosed_eq (hηc.comp continuous_fst) (hηc.comp continuous_snd)))
  have hin (u v : ℝ) (hv : v ∈ Icc a t) (huv : u < v) (he : e.η u = e.η v) : (u,v) ∈ K := by
    have h1 := hm u v hv he
    exact ⟨⟨⟨h1,huv.le.trans hv.2⟩,hv⟩,hsep u v h1 huv hv.2 he,he⟩
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨_,hin b a ⟨le_rfl,hat.le⟩ hba hb⟩ continuousOn_snd
  have hz12 : z.1 < z.2 := by linarith [hz.2.1]
  refine ⟨z.2,⟨lt_of_le_of_ne hz.1.2.2 fun h1 => ?_,z.1,hz12,hz.2.2⟩,fun v hv => ?_⟩
  · have h2 := hz.2.2
    rw [h1] at h2 hz12
    exact hf z.1 hz12 h2
  · obtain ⟨hvt,u,huv,he⟩ := hv
    rcases le_total v a with h1 | h1
    · exact h1.trans hz.1.2.1
    · exact hmax (hin u v ⟨h1,hvt.le⟩ huv he)

/-- The latest previous visit. -/
theorem exists_last_visit (h : Rep e) {v : ℝ} (hv : ∃ u < v, e.η u = e.η v) :
    ∃ u, IsGreatest {r | r < v ∧ e.η r = e.η v} u := by
  obtain ⟨b,hbv,hb⟩ := hv
  have hηc := N24_5.continuous_η_of_generated h.gen
  obtain ⟨l,hl,hli,hle⟩ := h.lift
  obtain ⟨δ,hδ,hsep⟩ := repeat_sep (m := b) (t := v) hl.continuousOn hli.injOn fun s _ => hle s
  have hK : IsCompact (Icc b (v-δ) ∩ {r | e.η r = e.η v}) :=
    isCompact_Icc.inter_right (isClosed_eq hηc continuous_const)
  have hin (r : ℝ) (h1 : b ≤ r) (h2 : r < v) (he : e.η r = e.η v) : r ∈ Icc b (v-δ) ∩ {r | e.η r = e.η v} :=
    ⟨⟨h1,by linarith [hsep r v h1 h2 le_rfl he]⟩,he⟩
  obtain ⟨u,hu,hmax⟩ := hK.exists_isMaxOn ⟨b,hin b le_rfl hbv hb⟩ continuousOn_id
  refine ⟨u,⟨by linarith [hu.1.2],hu.2⟩,fun r hr => ?_⟩
  rcases le_total r b with h1 | h1
  · exact h1.trans hu.1.1
  · exact hmax (hin r h1 hr.1 hr.2)

/-- No repeat ends strictly between a repeat and its latest previous visit. -/
theorem injOn_loop (h : Rep e) {u v : ℝ} (hu : IsGreatest {r | r < v ∧ e.η r = e.η v} u) :
    InjOn e.η (Ico u v) := by
  have key (a b : ℝ) (ha : u ≤ a) (hab : a < b) (hb : b < v) : e.η a ≠ e.η b := by
    intro he
    have huv := hu.1.1
    obtain ⟨-,-,hdom⟩ := domain_of_repeat h hab he
    let d : ℝ≥0 := ⟨v-b,(sub_pos.2 hb).le⟩
    have hd : b+(d : ℝ) = v := by change b+(v-b) = v; ring
    have hub : u ≤ b := ha.trans hab.le
    have hc := tip_circle_of_trace h.gen (s := b) (v := d) (by rw [hd,←hu.1.2]; exact mem_trace e hub)
    obtain ⟨θ,-,hθ⟩ := exists_angle 0 hc
    have h2 := (step_at h.gen b d).2.1
    change e.inv b (pt (radialTip (e.inward b).W d)) = _ at h2
    have hηc := N24_5.continuous_η_of_generated h.gen
    have hCc : IsClosed (pt '' (e.η '' Icc a b)) :=
      ((isCompact_Icc.image hηc).image OnePoint.continuous_coe).isClosed
    have hU : IsComp (pt '' (e.η '' Icc a b))ᶜ (e.domain b) :=
      ⟨pole,fun ⟨_,_,h0⟩ => OnePoint.coe_ne_infty _ h0,hdom⟩
    obtain ⟨z,⟨r,hr,rfl⟩,hz⟩ := ArcNonconstancy.mapsTo_of_isComp hCc hU (N24_5Ray.atTip_of_generated h.gen b).1.1
      (mem_image_of_mem pt hc)
    rw [h2,hd] at hz
    have h3 : r ≤ u := hu.2 ⟨hr.2.trans_lt hb,OnePoint.coe_injective hz⟩
    have h4 : a = u := le_antisymm (hr.1.trans h3) ha
    have h5 : b ≤ u := hu.2 ⟨hb,by rw [←he,h4]; exact hu.1.2⟩
    linarith
  intro a ha b hb hab
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact (key a b ha.1 h1 hb.2 hab).elim
  · exact h1
  · exact (key b a hb.1 h1 ha.2 hab.symm).elim

/-- Outside a simple piece of the trace the seed is joined to infinity. -/
theorem zero_mem_arc_compl (h : Rep e) {c t : ℝ} (hct : c < t) (hi : InjOn e.η (Icc c t)) :
    pt 0 ∈ unboundedComp (e.η '' Icc c t) := by
  have hηc := N24_5.continuous_η_of_generated h.gen
  obtain ⟨l,hl,hli,hle⟩ := h.lift
  have hcomp : Continuous fun r : ℝ => c+r := continuous_const.add continuous_id
  have hsub (r : ℝ) (hr : r ∈ Icc 0 (t-c)) : c+r ∈ Icc c t := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  obtain ⟨L,hLc,hL⟩ := arc_log (γ := fun r => e.η (c+r)) (l := fun r => l (c+r)) (sub_pos.2 hct)
    (hηc.comp hcomp).continuousOn (fun a ha b hb hab => add_left_cancel (hi (hsub a ha) (hsub b hb) hab))
    (hl.comp hcomp).continuousOn (fun r _ => hle _)
  have himg : (fun r => e.η (c+r)) '' Icc 0 (t-c) = e.η '' Icc c t := by
    apply Subset.antisymm
    · rintro _ ⟨r,hr,rfl⟩; exact ⟨c+r,hsub r hr,rfl⟩
    · rintro _ ⟨r,hr,rfl⟩
      exact ⟨r-c,⟨by linarith [hr.1],by linarith [hr.2]⟩,by simp only [add_sub_cancel]⟩
  rw [himg] at hLc
  have hLe : ∀ z ∈ e.η '' Icc c t, Complex.exp (L z) = z := by
    rw [←himg]
    rintro _ ⟨r,hr,rfl⟩
    rw [hL r hr]; exact hle _
  have hK : IsCompact (e.η '' Icc c t) := isCompact_Icc.image hηc
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  let P : ℝ := max R 0+1
  have hP : 0 < P := by positivity
  have hRP : R < P := (le_max_left _ _).trans_lt (lt_add_one _)
  have h1 := unsep_of_log hK hLc hLe (p := (P : ℂ)) fun z hz => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hP]
    exact (hR z hz).trans_lt hRP
  have h0K : (0 : ℂ) ∈ (e.η '' Icc c t)ᶜ := fun ⟨r,_,hr⟩ => h.ne r hr
  let A : Set Sph := pt '' connectedComponentIn (e.η '' Icc c t)ᶜ 0
  let B : Set Sph := (fun r : ℝ => pt (r : ℂ)) '' Ici P
  have hBp : IsPreconnected (closure B ∩ (B ∪ {pole})) := by
    have hBc : IsPreconnected B := isPreconnected_Ici.image _
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    exact hBc.subset_closure (fun x hx => ⟨subset_closure hx,Or.inl hx⟩) inter_subset_left
  have hpB : pole ∈ closure B := by
    have ht : Tendsto (fun r : ℝ => pt (r : ℂ)) atTop (𝓝 pole) :=
      N24_5Ray.tendsto_pt_cobounded.comp (by
        rw [←tendsto_norm_atTop_iff_cobounded]
        simp only [Complex.norm_real,Real.norm_eq_abs]
        exact tendsto_abs_atTop_atTop)
    exact mem_closure_of_tendsto ht ((eventually_ge_atTop P).mono fun r hr => ⟨r,hr,rfl⟩)
  have hAB : IsPreconnected (A ∪ closure B ∩ (B ∪ {pole})) :=
    IsPreconnected.union (pt (P : ℂ)) ⟨_,h1,rfl⟩ ⟨subset_closure ⟨P,self_mem_Ici,rfl⟩,Or.inl ⟨P,self_mem_Ici,rfl⟩⟩
      (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn) hBp
  refine hAB.subset_connectedComponentIn (Or.inr ⟨hpB,Or.inr rfl⟩) ?_
    (Or.inl ⟨0,mem_connectedComponentIn h0K,rfl⟩)
  rintro _ (⟨z,hz,rfl⟩ | ⟨-,⟨r,hr,rfl⟩ | rfl⟩) ⟨w,hw,hwe⟩
  · rw [←OnePoint.coe_injective hwe] at hz
    exact connectedComponentIn_subset _ _ hz hw
  · have h2 := hR w hw
    rw [OnePoint.coe_injective hwe,Complex.norm_real,Real.norm_eq_abs] at h2
    have hr' : P ≤ r := hr
    linarith [le_abs_self r]
  · exact OnePoint.coe_ne_infty _ hwe

/-- **The boundary is not inside a simple piece of the trace.** -/
theorem exists_outside (h : Rep e) {c t : ℝ} (hct : c < t) (hi : InjOn e.η (Icc c t)) :
    ∃ θ, e.inv t (cpt θ) ∉ pt '' (e.η '' Icc c t) := by
  by_contra! hall
  have hO : IsOpen (e.domain t) := (N24_5Ray.atTip_of_generated h.gen t).1.1.1.2.1.1
  have hfr : frontier (e.domain t) ⊆ pt '' (e.η '' Icc c t) := by
    intro x hx
    obtain ⟨z,hz,hzx,hzD⟩ := domain_subset_closure_image h.gen t hx
    obtain ⟨θ,-,rfl⟩ := exists_angle 0 ((closure_D_cases hz).resolve_left hzD)
    rw [←hzx]
    exact hall θ
  have hpole (K : Set ℂ) : pole ∈ unboundedComp K := N21_3.pole_mem_unboundedComp K
  have hcase : ∀ y ∈ unboundedComp (e.η '' Icc c t), y ∈ e.domain t ∨ y ∈ (closure (e.domain t))ᶜ := by
    intro y hy
    by_contra! hn
    exact connectedComponentIn_subset _ _ hy (hfr ⟨not_not.1 hn.2,by rw [hO.interior_eq]; exact hn.1⟩)
  have h0 := zero_mem_arc_compl h hct hi
  have h0n : pt 0 ∉ e.domain t := N24_5Ray.pt_zero_notMem_unboundedComp (N24_5Ray.zero_mem_trace e t)
  obtain ⟨y,-,hy1,hy2⟩ := (isPreconnected_connectedComponentIn (F := (pt '' (e.η '' Icc c t))ᶜ) (x := pole)) _ _ hO
    isClosed_closure.isOpen_compl hcase ⟨pole,hpole _,hpole _⟩ ⟨pt 0,h0,(hcase _ h0).resolve_left h0n⟩
  exact hy2 (subset_closure hy1)

end IGBlueprint.Lib.N77_2Fin
