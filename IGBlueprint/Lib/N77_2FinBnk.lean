import IGBlueprint.Lib.N77_2FinLst
import IGBlueprint.Lib.N77_2FinLor
import IGBlueprint.Lib.N29_6FinTip

/-! The two outer arcs at a fresh tip, for one ray with a simple logarithm:
there is an access of the force for which they are the pieces of the trace
named in `banksAt`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N29_6Fin (Reps mem_trace trace_mono)

variable {e : PlaneRay}

/-- The boundary point at angle `θ` from the tip. -/
def bdy (e : PlaneRay) (t θ : ℝ) : Sph := e.inv t (cpt (e.w t+θ))

theorem bdy_zero (hg : e.generated) (t : ℝ) : bdy e t 0 = pt (e.η t) := by
  unfold bdy
  rw [add_zero]
  exact (N24_5Ray.atTip_of_generated hg t).2

theorem bdy_turn (e : PlaneRay) (t θ : ℝ) : bdy e t (θ+2*π) = bdy e t θ := by
  unfold bdy cpt
  rw [show e.w t+(θ+2*π) = e.w t+θ+2*π*(1 : ℤ) by push_cast; ring,cis_add_turn]

theorem exists_bdy (e : PlaneRay) (t θ : ℝ) : ∃ x ∈ Icc 0 (2*π), bdy e t x = e.inv t (cpt θ) := by
  obtain ⟨α,hα,he⟩ := exists_angle (e.w t) (cis_mem_circle θ)
  refine ⟨α-e.w t,⟨by linarith [hα.1],by linarith [hα.2]⟩,?_⟩
  unfold bdy cpt
  rw [add_sub_cancel,he]

theorem trace_off (e : PlaneRay) (t : ℝ) : Disjoint (pt '' e.trace t) (e.domain t) :=
  disjoint_left.2 fun _ h1 h2 => connectedComponentIn_subset _ _ h2 h1

/-- The boundary values from the tip are a walk. -/
theorem walk (h : Rep e) (t : ℝ) {S : Set Sph} (hS : S ⊆ pt '' e.trace t) (hm : ∀ θ, e.inv t (cpt θ) ∈ S) :
    Walk (bdy e t) S := by
  have hf := (N24_5Ray.atTip_of_generated h.gen t).1.1
  refine ⟨?_,fun x => hm _,fun a b hab p hc => ?_,?_,fun x hx he => ?_,?_⟩
  · refine hf.2.comp_continuous (ArcNonconstancy.continuous_cpt.comp (by fun_prop)) fun x => ?_
    exact ArcNonconstancy.unitCircle_subset (mem_image_of_mem pt (cis_mem_circle _))
  · refine ArcNonconstancy.not_const_on_arc hf (a := e.w t+a) (b := e.w t+b) (by linarith) p fun x hx => ?_
    have := hc (x-e.w t) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    unfold bdy at this
    rwa [add_sub_cancel] at this
  · have := bdy_turn e t 0; rwa [zero_add] at this
  · rw [bdy_zero h.gen] at he
    have h1 := access_unique h t (cis_mem_circle _) he
    have h2 := SectorSeparation.eq_of_cis_eq h1 (by linarith [hx.2]) (by linarith [hx.1,Real.pi_pos])
    linarith [hx.1]
  · intro a b c d ha hc hd hab hbc hdd hac hb hdn C hC hCS hpC hbC
    have hCU : Disjoint C (e.domain t) := (trace_off e t).mono_left (hCS.trans hS)
    rcases hdd with h1 | h1
    · rw [←bdy_turn e t d] at hdn ⊢
      exact SectorSeparation.not_mem_of_separated hf (a := e.w t+a) (b := e.w t+b) (c := e.w t+c) (d := e.w t+(d+2*π))
        (by linarith) (by linarith) (by linarith [hc.2,hd.1]) (by linarith) hac hb hdn hC hCU hpC hbC
    · exact SectorSeparation.not_mem_of_separated hf (a := e.w t+a) (b := e.w t+b) (c := e.w t+c) (d := e.w t+d)
        (by linarith) (by linarith) (by linarith) (by linarith [ha.1,hd.2]) hac hb hdn hC hCU hpC hbC

/-- The two outer arcs in terms of the walk. -/
theorem arcs_eq {e' : PlaneRay} (hU : e'.U = e.U) (hη : e'.η = e.η) {t θ : ℝ} (hX : e'.X t = 2*π-θ) :
    e'.outerArc t .left = Curve.ofFun (fun x => bdy e t (θ+x*(2*π-θ))) ∧
      e'.outerArc t .right = Curve.ofFun (fun x => bdy e t (θ-x*θ)) ∧ e'.inv t (cpt (e'.v t)) = bdy e t θ := by
  have hi : e'.inv t = e.inv t := by unfold PlaneRay.inv PlaneRay.trace; rw [hη]
  have hw : e'.w t = e.w t := by unfold PlaneRay.w; rw [hU]
  have key (y : ℝ) : e'.inv t (cpt (e'.v t+y)) = bdy e t (θ+y) := by
    rw [show bdy e t (θ+y) = bdy e t (θ+y-2*π) by rw [←bdy_turn e t (θ+y-2*π),sub_add_cancel],hi]
    unfold bdy PlaneRay.v
    rw [hw,hX]
    congr 2
    ring
  refine ⟨?_,?_,by simpa using key 0⟩
  · unfold PlaneRay.outerArc
    congr 1; funext x
    rw [key,hX]
    congr 1
    simp only [Side.select,ite_true]; ring
  · unfold PlaneRay.outerArc
    congr 1; funext x
    rw [key,hX]
    congr 1
    simp only [Side.select,reduceCtorEq,ite_false,fullTurn]; ring

/-- After a repeat, the domain is outside the last loop and its tail. -/
theorem domain_after (h : Rep e) {u v t : ℝ} (huv : u < v) (hvt : v ≤ t) (he : e.η u = e.η v) :
    e.domain t = unboundedComp (e.η '' Icc u t) := by
  have hsub : e.η '' Icc u t ⊆ e.trace t := by rintro _ ⟨x,hx,rfl⟩; exact mem_trace e hx.2
  refine (connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono hsub))).antisymm ?_
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn fun ⟨z,_,hz⟩ => OnePoint.coe_ne_infty z hz) ?_
  rintro y hy ⟨z,hz,rfl⟩
  have h1 : pt z ∈ e.domain v := by
    rw [(domain_of_repeat h huv he).2.2]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (image_mono (Icc_subset_Icc le_rfl hvt)))) hy
  have h2 : z ∉ e.trace v := fun h2 => connectedComponentIn_subset _ _ h1 ⟨z,h2,rfl⟩
  rcases hz with h3 | ⟨r,hr,rfl⟩
  · exact h2 (Or.inl h3)
  · have hvr : v < r := by
      by_contra! h4; exact h2 (mem_trace e h4)
    exact connectedComponentIn_subset _ _ hy ⟨_,⟨r,⟨(huv.trans hvr).le,hr⟩,rfl⟩,rfl⟩

/-- **The banks of a fresh tip.** For a suitable force the two outer arcs are
the pieces of the trace. -/
theorem exists_force (h : Rep e) {t : ℝ} (hf : ∀ u < t, e.η u ≠ e.η t) : ∃ x ∈ Ioo 0 fullTurn,
    ∀ e' : PlaneRay, e'.U = e.U → e'.η = e.η → e'.X t = x → e'.banksAt t := by
  have hηc := N24_5.continuous_η_of_generated h.gen
  have hpc : Continuous fun s => pt (e.η s) := OnePoint.continuous_coe.comp hηc
  have fin {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) : 2*π-θ ∈ Ioo 0 fullTurn := by
    unfold fullTurn; exact ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  rcases (Reps e t).eq_empty_or_nonempty with hR | hR
  · -- a simple arc from the seed
    have hinj : InjOn e.η (Iic t) := by
      have key (b c : ℝ) (hbc : b < c) (hc : c ≤ t) : e.η b ≠ e.η c := by
        intro he
        rcases hc.lt_or_eq with h1 | h1
        · exact (hR ▸ (show c ∈ Reps e t from ⟨h1,b,hbc,he⟩) : c ∈ (∅ : Set ℝ))
        · rw [h1] at he hbc; exact hf b hbc he
      intro b hb c hc he
      rcases lt_trichotomy b c with h1 | h1 | h1
      · exact (key b c h1 hc he).elim
      · exact h1
      · exact (key c b h1 hb he.symm).elim
    set k : ℝ → Sph := fun x => pt (N24_5Ray.arcFun e t x) with hk
    have hkS : k '' Icc 0 1 = pt '' e.trace t := by rw [←N24_5Ray.image_arcFun e t,image_image]
    have hkc : ContinuousOn k (Icc 0 1) :=
      OnePoint.continuous_coe.comp_continuousOn (N24_5Ray.continuousOn_arcFun h.gen t)
    have hk0 : k 0 = pt 0 := by simp [hk,N24_5Ray.arcFun]
    have hkp (x : ℝ) (hx : 0 < x) : k x = pt (e.η (t+Real.log x)) := by simp [hk,N24_5Ray.arcFun,not_le.2 hx]
    have hki : InjOn k (Icc 0 1) := by
      intro a ha b hb hab
      rcases ha.1.eq_or_lt with h1 | h1 <;> rcases hb.1.eq_or_lt with h2 | h2
      · rw [←h1,←h2]
      · rw [←h1,hk0,hkp b h2] at hab; exact (h.ne _ (OnePoint.coe_injective hab).symm).elim
      · rw [←h2,hk0,hkp a h1] at hab; exact (h.ne _ (OnePoint.coe_injective hab)).elim
      · rw [hkp a h1,hkp b h2] at hab
        have := hinj (show _ ≤ t by linarith [Real.log_nonpos h1.le ha.2]) (show _ ≤ t by linarith [Real.log_nonpos h2.le hb.2])
          (OnePoint.coe_injective hab)
        exact Real.log_injOn_pos h1 h2 (add_left_cancel this)
    have hw : Walk (bdy e t) (k '' Icc 0 1) := walk h t hkS.le fun θ => by
      obtain ⟨z,hz,he⟩ := N29_6Fin.inv_mem_trace h.gen t θ
      rw [hkS,he]; exact mem_image_of_mem _ hz
    have hz : ∃ x ∈ Icc 0 (2*π), bdy e t x = k 0 := by
      by_contra! hn
      have hA : IsClosed (bdy e t '' Icc 0 (2*π)) := (isCompact_Icc.image hw.cont).isClosed
      have h0 : pt 0 ∈ (bdy e t '' Icc 0 (2*π))ᶜ := by rintro ⟨x,hx,he⟩; exact hn x hx (he.trans hk0.symm)
      have h1 : Tendsto (fun s => pt (e.η s)) atBot (𝓝 (pt 0)) :=
        (OnePoint.continuous_coe.tendsto _).comp (h.gen 0).1
      obtain ⟨c,hc⟩ := eventually_atBot.1 (h1.eventually (hA.isOpen_compl.mem_nhds h0))
      have hct : min c t-1 < t := by linarith [min_le_right c t]
      obtain ⟨θ,hθ⟩ := exists_outside h hct (hinj.mono fun x hx => hx.2)
      obtain ⟨x,hx,hxe⟩ := exists_bdy e t θ
      obtain ⟨z,hz,he⟩ := N29_6Fin.inv_mem_trace h.gen t θ
      rcases hz with h2 | ⟨s,hs,rfl⟩
      · exact h0 ⟨x,hx,by rw [hxe,he,h2]⟩
      · have hsc : c < s := by
          by_contra! h3; exact hc s h3 ⟨x,hx,hxe.trans he⟩
        exact hθ (he ▸ mem_image_of_mem _ (mem_image_of_mem _ ⟨by linarith [min_le_left c t],hs⟩))
    obtain ⟨θ,hθ,h1,h2⟩ := hw.arc hkc hki (by rw [bdy_zero h.gen,hkp 1 one_pos,Real.log_one,add_zero]) hz
    refine ⟨2*π-θ,fin hθ,fun e' hU hη hX => ?_⟩
    obtain ⟨a1,a2,-⟩ := arcs_eq hU hη hX
    have hpre : e'.prefixTo t = Curve.ofFun k := by
      unfold PlaneRay.prefixTo
      congr 1; funext x
      simp only [hk,N24_5Ray.arcFun,hη]
      split_ifs <;> rfl
    refine ⟨hX ▸ fin hθ,Or.inl ⟨by simp only [hη]; exact hR,fun s => ?_⟩⟩
    rw [hpre]
    cases s
    · rw [a1,h1]
    · rw [a2,h2]
  · -- the last loop and its tail
    obtain ⟨v,hv⟩ := exists_last_repeat h hf hR
    obtain ⟨u,hu⟩ := exists_last_visit h hv.1.2
    have hvt : v < t := hv.1.1
    have huv : u < v := hu.1.1
    have hrep (b c : ℝ) (hbc : b < c) (hc : c ≤ t) (he : e.η b = e.η c) : c ≤ v := by
      rcases hc.lt_or_eq with h1 | h1
      · exact hv.2 ⟨h1,b,hbc,he⟩
      · rw [h1] at he hbc; exact (hf b hbc he).elim
    have hinj : InjOn e.η (Ioc u t) := by
      have key (b c : ℝ) (hb : u < b) (hbc : b < c) (hc : c ≤ t) (he : e.η b = e.η c) : False := by
        rcases (hrep b c hbc hc he).lt_or_eq with h1 | h1
        · exact hbc.ne (injOn_loop h hu ⟨hb.le,hbc.trans h1⟩ ⟨(hb.trans hbc).le,h1⟩ he)
        · rw [h1] at hbc he
          exact not_lt_of_ge (hu.2 ⟨hbc,he⟩) hb
      intro b hb c hc he
      rcases lt_trichotomy b c with h1 | h1 | h1
      · exact (key b c hb.1 h1 hc.2 he).elim
      · exact h1
      · exact (key c b hc.1 h1 hb.2 he.symm).elim
    set k : ℝ → Sph := fun x => pt (e.η x) with hk
    have hkS (a b : ℝ) : k '' Icc a b = pt '' (e.η '' Icc a b) := by rw [image_image]
    have hdom := domain_after h huv hvt.le hu.1.2
    have hw : Walk (bdy e t) (k '' Icc u t) := by
      rw [hkS]
      refine walk h t (image_mono ?_) fun θ => ?_
      · rintro _ ⟨x,hx,rfl⟩; exact mem_trace e hx.2
      · have hC : IsClosed (pt '' (e.η '' Icc u t)) :=
          ((isCompact_Icc.image hηc).image OnePoint.continuous_coe).isClosed
        refine ArcNonconstancy.mapsTo_of_isComp hC ⟨pole,fun ⟨_,_,h0⟩ => OnePoint.coe_ne_infty _ h0,?_⟩
          (N24_5Ray.atTip_of_generated h.gen t).1.1 (mem_image_of_mem pt (cis_mem_circle θ))
        exact hdom
    obtain ⟨θ,hθ,h0,h12⟩ := hw.loop hpc.continuousOn huv hvt (by simp only [hk]; rw [hu.1.2])
      (fun a ha b hb hab => hinj ha hb (OnePoint.coe_injective hab)) (bdy_zero h.gen t) (by
        obtain ⟨θ,hθ⟩ := exists_outside h hvt (hinj.mono (show Icc v t ⊆ Ioc u t from fun x hx => ⟨huv.trans_le hx.1,hx.2⟩))
        obtain ⟨x,hx,hxe⟩ := exists_bdy e t θ
        exact ⟨x,hx,by rw [hxe,hkS]; exact hθ⟩)
    refine ⟨2*π-θ,fin hθ,fun e' hU hη hX => ?_⟩
    obtain ⟨a1,a2,a3⟩ := arcs_eq hU hη hX
    have hpo (a : ℝ) : e'.portion a t = Curve.ofFun (fun x => k (a+(t-a)*x)) := by
      unfold PlaneRay.portion; rw [hη]
    have h0' : e'.inv t (cpt (e'.v t)) = pt (e'.η u) := by rw [a3,h0,hη,hu.1.2]
    refine ⟨hX ▸ fin hθ,Or.inr ?_⟩
    simp only [hη] at h0' ⊢
    rcases h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨v,u,.left,hv,hu,h0',by rw [a1,h1,hpo],by rw [hpo,←h2]; exact a2⟩
    · exact ⟨v,u,.right,hv,hu,h0',by rw [a2,h2,hpo],by rw [hpo,←h1]; exact a1⟩

end IGBlueprint.Lib.N77_2Fin
