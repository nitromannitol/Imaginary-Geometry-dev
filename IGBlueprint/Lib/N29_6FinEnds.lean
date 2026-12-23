import IGBlueprint.Lib.N29_6FinBank
import IGBlueprint.Lib.N28_1FinPath
import IGBlueprint.Lib.N21_3Kern

/-! The end of a bank at the force, collisions, and the last repeat before a
fresh tip. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_6Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin

variable {e : PlaneRay}

theorem half_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : x/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- **The end of a bank at the force**: the seed, or the last visit time just
below all times of the bank. -/
theorem bank_start (h : GoodPlane e) {t : ℝ} {φ : ℝ → Sph} {T : ℝ → ℝ} (hφ : Continuous φ) (hB : Bank e t φ T) :
    ((∀ M, ∃ x ∈ Ioo (0 : ℝ) 1, T x < M) ∧ φ 0 = pt 0) ∨
    ∃ a, (∀ x ∈ Ioo (0 : ℝ) 1, a < T x) ∧ (∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, T x < a+ε) ∧ φ 0 = pt (e.η a) := by
  have hηc := N24_5.continuous_η_of_generated h.gen
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  by_cases hb : BddBelow (T '' Ioo 0 1)
  · right
    have hn : (T '' Ioo 0 1).Nonempty := ⟨_,1/2,by norm_num,rfl⟩
    have hlow (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : sInf (T '' Ioo 0 1) ≤ T x := csInf_le hb ⟨x,hx,rfl⟩
    have ht := hB.mono.monotoneOn.tendsto_nhdsWithin_Ioo_right ⟨1/2,by norm_num⟩ hb
    refine ⟨sInf (T '' Ioo 0 1),fun x hx => (hlow _ (half_mem hx)).trans_lt
      (hB.mono (half_mem hx) hx (by linarith [hx.1])),fun ε hε => ?_,?_⟩
    · obtain ⟨_,⟨x,hx,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hn (show sInf (T '' Ioo 0 1) < sInf (T '' Ioo 0 1)+ε by linarith)
      exact ⟨x,hx,hlt⟩
    · refine tendsto_nhds_unique hφ0 ((((OnePoint.continuous_coe.comp hηc).tendsto _).comp ht).congr' ?_)
      filter_upwards [hev] with x hx using (hB.val x hx).symm
  · left
    have hM (M : ℝ) : ∃ x ∈ Ioo (0 : ℝ) 1, T x < M := by
      by_contra! hn
      exact hb ⟨M,by rintro _ ⟨x,hx,rfl⟩; exact hn x hx⟩
    refine ⟨hM,?_⟩
    have ht : Tendsto T (𝓝[>] 0) atBot := by
      refine tendsto_atBot.2 fun M => ?_
      obtain ⟨x,hx,hlt⟩ := hM M
      filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
      exact (hB.mono ⟨hy.1,hy.2.trans hx.2⟩ hx hy.2).le.trans hlt.le
    refine tendsto_nhds_unique hφ0 ((((OnePoint.continuous_coe (X := ℂ)).tendsto 0).comp ((h.gen 0).1.comp ht)).congr' ?_)
    filter_upwards [hev] with x hx using (hB.val x hx).symm

/-- **A collision is a repeat.** -/
theorem repeat_of_collision (h : GoodPlane e) {t : ℝ} (hX : e.X t = 0 ∨ e.X t = 2*π) : ∃ u < t, e.η u = e.η t := by
  have hpi := Real.pi_pos
  obtain ⟨s,hs,h0⟩ : ∃ s, Long e t s ∧ face e t s 0 = pt (e.η t) := by
    rcases hX with hX | hX
    · refine ⟨.right,show e.X t < 2*π by rw [hX]; positivity,?_⟩
      rw [←(N24_5Ray.atTip_of_generated h.gen t).2,face_zero]
      unfold PlaneRay.v
      rw [hX,sub_zero]
    · refine ⟨.left,show 0 < e.X t by rw [hX]; positivity,?_⟩
      rw [←(N24_5Ray.atTip_of_generated h.gen t).2,face_zero]
      congr 1
      unfold cpt PlaneRay.v
      rw [hX,show e.w t-2*π = e.w t+2*π*((-1 : ℤ) : ℝ) by push_cast; ring,cis_add_turn]
  obtain ⟨T,hB⟩ := exists_bank h hs
  have hx : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rcases bank_start h (continuous_face h.gen t s) hB with ⟨-,h1⟩ | ⟨a,ha,-,h1⟩
  · exact (h.ne t (OnePoint.coe_injective (h0.symm.trans h1))).elim
  · exact ⟨a,(ha _ hx).trans_le (hB.le _ hx),OnePoint.coe_injective (h1.symm.trans h0)⟩

/-! ### Repeats -/

def Reps (e : PlaneRay) (t : ℝ) : Set ℝ := {v | v < t ∧ ∃ u < v, e.η u = e.η v}

/-- Repeats which end in a compact window start in a compact window. -/
theorem exists_early (h : GoodPlane e) {a t : ℝ} (hat : a ≤ t) :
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
theorem exists_last_repeat (h : GoodPlane e) {t : ℝ} (hf : ∀ u < t, e.η u ≠ e.η t) (hR : (Reps e t).Nonempty) :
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
theorem exists_last_visit (h : GoodPlane e) {v : ℝ} (hv : ∃ u < v, e.η u = e.η v) :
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
theorem injOn_loop (h : GoodPlane e) {u v : ℝ} (hu : IsGreatest {r | r < v ∧ e.η r = e.η v} u) :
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

/-! ### A simple arc does not hide the seed -/

/-- Outside a simple piece of the trace the seed is joined to infinity. -/
theorem zero_mem_arc_compl (h : GoodPlane e) {c t : ℝ} (hct : c < t) (hi : InjOn e.η (Icc c t)) :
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
theorem exists_outside (h : GoodPlane e) {c t : ℝ} (hct : c < t) (hi : InjOn e.η (Icc c t)) :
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

end IGBlueprint.Lib.N29_6Fin
