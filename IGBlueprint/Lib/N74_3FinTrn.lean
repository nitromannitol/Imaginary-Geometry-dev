import IGBlueprint.Lib.N74_3FinGeo
import IGBlueprint.Lib.N74_3FinChd
import IGBlueprint.Lib.N77_2FinNlw

/-!
# Node 74.3: the half turn of a path through the lenses

`turn_clock`: the clock of the reversed chord. `run_turn`: the path through the lenses, run backwards after the half turn of the logarithmic
plane, is a path through the turned lenses along the reversed chords. `strip_turn`: its projection is the projection of the path, reversed
and inverted.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N29_7Fin (dil incident_dil exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (E nl ng ngl nS below_ngl below_trans ngl_deck sub_ngl incident_nl proper_ngl)

variable {a c a' c' : Passage} {T T' : Set Lens} {B B' : Lens → Curve} {φ φ' : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {l l' : Lens}

theorem flip01 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem fr_fun {r : ℝ} (hr : 0 < r) (b : Curve) : fr r b = Curve.ofFun fun t => dilation r (exchange (b.run (1-t))) := by
  have hc := N17_2Window.continuous_run b
  have h1 : ContinuousOn (fun t => b.run (1-t)) (Icc 0 1) := (hc.comp (continuous_const.sub continuous_id)).continuousOn
  have h2 : ContinuousOn (fun t => exchange (b.run (1-t))) (Icc 0 1) := N17_2Rev.continuous_exchange.comp_continuousOn h1
  have h3 : ContinuousOn (fun t => dilation r (exchange (b.run (1-t)))) (Icc 0 1) := (N61_1.continuous_dilation hr.ne').comp_continuousOn h2
  have e : b.rev = Curve.ofFun fun t => b.run (1-t) := by
    conv_lhs => rw [←N42_1Fin.ofFun_run b]
    exact N77_2Fin.rev_fun hc.continuousOn
  show ((b.rev).map exchange).map (dilation r) = _
  rw [e,N62_7Fin.map_ofFun h1 h2,N62_7Fin.map_ofFun h2 h3]

theorem dil_inj {r : ℝ} (hr : 0 < r) : Injective fun x => dilation r (exchange x) :=
  (PocketExist.injective_dil hr).comp (show Involutive exchange from N3_2.exchange_exchange).injective

/-- **The clock of the reversed chord.** -/
theorem turn_clock {b : Curve} (hb : Chd b) {r : ℝ} (hr : 0 < r) : ∃ θ : ℝ → ℝ, StrictAntiOn θ (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧
    MapsTo θ (Icc 0 1) (Icc 0 1) ∧ θ 0 = 1 ∧ θ 1 = 0 ∧ ∀ v ∈ Icc (0:ℝ) 1, (fr r b).run v = dilation r (exchange (b.run (θ v))) := by
  have hF : ContinuousOn (fun t => dilation r (exchange (b.run (1-t)))) (Icc 0 1) :=
    ((N61_1.continuous_dilation hr.ne').comp (N17_2Rev.continuous_exchange.comp
      ((N17_2Window.continuous_run b).comp (continuous_const.sub continuous_id)))).continuousOn
  obtain ⟨χ,h⟩ := N62_7Fin.exists_clocked hF
  have hs : StrictMonoOn χ (Icc 0 1) := h.strict fun x y hx hxy hy => by
    by_contra! hn
    have h1 : ∀ t ∈ Icc (1-y) (1-x), b.run t = b.run (1-y) := fun t ht => by
      have h2 := fun s hs => dil_inj hr (hn s hs)
      have h3 := h2 (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
      have h4 := h2 y ⟨hxy.le,le_rfl⟩
      rw [sub_sub_cancel] at h3
      exact h3.trans h4.symm
    have h5 := N47_2Fin.no_rest b (a := 1-y) (b := 1-x) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith) h1 1 i1
    rw [hb.fn,hb.st] at h5
    exact pole_ne_real 0 (h5.symm ▸ by simp [realPt])
  let G : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun u => ⟨χ u,h.maps u.2⟩
  let e : Icc (0:ℝ) 1 ≃o Icc (0:ℝ) 1 := StrictMono.orderIsoOfSurjective G (fun u v huv => hs u.2 v.2 huv) fun v => by
    obtain ⟨u,hu,e⟩ := h.surj v.2
    exact ⟨⟨u,hu⟩,Subtype.ext e⟩
  have he : ∀ v (hv : v ∈ Icc (0:ℝ) 1), χ (e.symm ⟨v,hv⟩) = v := fun v hv => congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
  have hp : ∀ v (hv : v ∈ Icc (0:ℝ) 1), projIcc 0 1 zero_le_one v = ⟨v,hv⟩ := fun v hv => projIcc_of_mem _ hv
  refine ⟨fun v => 1 - (e.symm (projIcc 0 1 zero_le_one v) : ℝ),fun x hx y hy hxy => ?_,?_,fun v hv => ?_,?_,?_,fun v hv => ?_⟩
  · show 1 - (e.symm _ : ℝ) < 1 - (e.symm _ : ℝ)
    rw [hp x hx,hp y hy]
    have : (e.symm ⟨x,hx⟩ : ℝ) < e.symm ⟨y,hy⟩ := e.symm.strictMono (show (⟨x,hx⟩ : Icc (0:ℝ) 1) < ⟨y,hy⟩ from hxy)
    linarith
  · exact (continuous_const.sub (continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc))).continuousOn
  · exact flip01 (e.symm _).2
  · show 1 - (e.symm _ : ℝ) = 1
    have : e.symm (projIcc 0 1 zero_le_one 0) = ⟨0,i0⟩ := by
      rw [hp 0 i0,OrderIso.symm_apply_eq]; exact Subtype.ext h.toClk.zero.symm
    rw [this]; norm_num
  · show 1 - (e.symm _ : ℝ) = 0
    have : e.symm (projIcc 0 1 zero_le_one 1) = ⟨1,i1⟩ := by
      rw [hp 1 i1,OrderIso.symm_apply_eq]; exact Subtype.ext h.toClk.one.symm
    rw [this]; norm_num
  · have h1 := h.run (e.symm ⟨v,hv⟩) (e.symm ⟨v,hv⟩).2
    rw [he v hv,←fr_fun hr] at h1
    show _ = dilation r (exchange (b.run (1 - (e.symm (projIcc 0 1 zero_le_one v) : ℝ))))
    rw [hp v hv]; exact h1

/-- The turned lens in another scale. -/
def tl (r : ℝ) (l : Lens) : Lens := dil (nl l) r

theorem dom_tl (r : ℝ) (l : Lens) : points (tl r l).dom = (Homeomorph.neg ℂ) '' points l.dom := rfl

/-- The chart of the turned lens at the reversed chord. -/
theorem chart_tl {r : ℝ} (hr : 0 < r) (l : Lens) (x : Sph) : (tl r l).chart (exchange (dilation r (exchange x))) = nS (l.chart (exchange x)) := by
  show nS (l.chart (exchange (dilation r (exchange (dilation r (exchange x)))))) = _
  have h := N17_2Rev.dilation_exchange hr x
  have hd : dilation r (dilation r⁻¹ x) = x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe w => 
      show pt ((r:ℂ) * (((r⁻¹ : ℝ) : ℂ) * w)) = pt w
      rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hr.ne',Complex.ofReal_one,one_mul]
  rw [h,N3_2.exchange_exchange,hd]

theorem str_turn (H : Str a c) : Str (ng c) (ng a) := by
  have pa := proper_ngl H.la
  have pc := proper_ngl H.lc
  refine ⟨pc,pa,below_ngl H.h1,?_,fun u v huv h => ?_,fun u v huv h => ?_⟩
  · have h1 := below_ngl H.h2
    rw [ngl_deck] at h1
    have h2 := below_trans (N77_2Fin.proper_deck pa (-1)) pc h1 1
    rw [N77_2Fin.deck_comp,show (1:ℤ)+-1 = 0 by norm_num,N29_5Fin.deck_zero_comp] at h2
    exact h2
  · exact H.nc _ _ (neg_lt_neg huv) (sub_ngl.1 h)
  · exact H.na _ _ (neg_lt_neg huv) (sub_ngl.1 h)

theorem inc_tl (H : Str a c) (hl : l.incident a c) {r : ℝ} (hr : 0 < r) : (tl r l).incident (ng c) (ng a) :=
  incident_dil hr (incident_nl H.la H.lc hl)

theorem ng_ng_pos (a : Passage) : (ng (ng a)).pos = a.pos := N77_2Fin.ngl_ngl a.pos

theorem neg_neg_image (D : Set ℂ) : (Homeomorph.neg ℂ) '' ((Homeomorph.neg ℂ) '' D) = D := by
  rw [image_image]; simp

/-- **The half turn of a path through the lenses.** -/
theorem run_turn (H : Run a c T B φ S) (r : Lens → ℝ) (hr : ∀ l ∈ T, 0 < r l) (hC : ∀ l ∈ T, Chd (fr (r l) (B l)))
    (hB : ∀ l ∈ T, B' (tl (r l) l) = fr (r l) (B l)) :
    ∃ φ', Run (ng c) (ng a) ((fun l => tl (r l) l) '' T) B' φ' fun s => -S (-s) := by
  classical
  have hS := str_turn H.str
  have hd : ∀ l ∈ T, ∀ l' ∈ T, points (tl (r l) l).dom = points (tl (r l') l').dom → l = l' := fun l hl l' hl' e =>
    H.one l hl l' hl' ((Homeomorph.neg ℂ).injective.image_injective e)
  have hG : ∀ l ∈ T, invFunOn (fun l => tl (r l) l) T (tl (r l) l) = l := fun l hl => by
    have h1 := invFunOn_mem (f := fun l => tl (r l) l) (s := T) ⟨l,hl,rfl⟩
    have h2 := invFunOn_eq (f := fun l => tl (r l) l) (s := T) ⟨l,hl,rfl⟩
    exact hd _ h1 l hl (congrArg (fun l => points l.dom) h2)
  have hθ : ∀ l : Lens, ∃ θ : ℝ → ℝ, l ∈ T → StrictAntiOn θ (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧ MapsTo θ (Icc 0 1) (Icc 0 1) ∧ θ 0 = 1 ∧
      θ 1 = 0 ∧ ∀ v ∈ Icc (0:ℝ) 1, (fr (r l) (B l)).run v = dilation (r l) (exchange ((B l).run (θ v))) := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨θ,h⟩ := turn_clock (H.ch l hl) (hr l hl)
      exact ⟨θ,fun _ => h⟩
    · exact ⟨id,fun h => absurd h hl⟩
  choose θ hθ using hθ
  have hi : ∀ l ∈ T, (fun v => -φ l (θ l v)) '' Ioo 0 1 = Neg.neg '' (φ l '' Ioo 0 1) := fun l hl => by
    obtain ⟨g1,g2,g3,g4,g5,-⟩ := hθ l hl
    have : θ l '' Ioo 0 1 = Ioo 0 1 := by
      ext y; constructor
      · rintro ⟨v,hv,rfl⟩
        have h1 := g1 i0 (Ioo_subset_Icc_self hv) hv.1
        have h2 := g1 (Ioo_subset_Icc_self hv) i1 hv.2
        rw [g4] at h1; rw [g5] at h2; exact ⟨h2,h1⟩
      · intro hy
        exact intermediate_value_Ioo' zero_le_one g2 (by rwa [g4,g5])
    conv_rhs => rw [←this]
    rw [image_image,image_image]
  refine ⟨fun l₁ v => -φ (invFunOn (fun l => tl (r l) l) T l₁) (θ (invFunOn (fun l => tl (r l) l) T l₁) v),⟨⟨hS,?_,fun l hl => ?_,?_,?_,
    (H.cS.comp continuous_neg).neg,?_,?_,?_,?_,fun s t hst => ?_,?_,?_⟩,?_,fun s => ?_⟩⟩
  · rintro _ ⟨l,hl,rfl⟩; exact inc_tl H.str (H.inc l hl) (hr l hl)
  · have h1 := incident_nl hS.la hS.lc hl
    have h2 : (nl l).incident a c := N77_2Fin.incident_time (proper_ngl hS.lc) (proper_ngl hS.la) (OrderIso.refl ℝ) (OrderIso.refl ℝ)
      (ng_ng_pos a).symm (ng_ng_pos c).symm h1
    obtain ⟨l',h3,h4⟩ := H.all _ h2
    refine ⟨_,⟨l',h3,rfl⟩,?_⟩
    rw [dom_tl,h4]; exact neg_neg_image _
  · rintro _ ⟨l,hl,rfl⟩ _ ⟨l',hl',rfl⟩ e
    rw [hd l hl l' hl' e]
  · rintro _ ⟨l,hl,rfl⟩
    show IsCompact (closure ((Homeomorph.neg ℂ) '' points l.dom))
    rw [←(Homeomorph.neg ℂ).image_closure]
    exact (H.cpt l hl).image (Homeomorph.neg ℂ).continuous
  · have h1 := tendsto_neg_atBot_atTop.comp (H.bot.comp tendsto_neg_atBot_atTop)
    exact h1.congr fun s => by simp
  · have h1 := tendsto_neg_atTop_atBot.comp (H.top.comp tendsto_neg_atTop_atBot)
    exact h1.congr fun s => by simp
  · rintro _ ⟨l,hl,rfl⟩ v hv v' hv' h
    simp only [hG l hl]
    obtain ⟨g1,-,g3,-⟩ := hθ l hl
    exact neg_lt_neg (H.mono l hl (g3 hv') (g3 hv) (g1 hv hv' h))
  · rintro _ ⟨l,hl,rfl⟩
    simp only [hG l hl]
    obtain ⟨-,g2,g3,-⟩ := hθ l hl
    exact ((H.cont l hl).comp g2 g3).neg
  · obtain ⟨l,hl,y,⟨h1,h2⟩,h3⟩ := H.dens (-t) (-s) (neg_lt_neg hst)
    refine ⟨_,⟨l,hl,rfl⟩,-y,⟨by linarith,by linarith⟩,?_⟩
    simp only [hG l hl]
    rw [hi l hl]; exact mem_image_of_mem _ h3
  · rintro _ ⟨l,hl,rfl⟩ _ ⟨l',hl',rfl⟩ h
    simp only [hG l hl,hG l' hl'] at h
    rw [hi l hl,hi l' hl',←image_inter neg_injective] at h
    rw [H.disj l hl l' hl' h.of_image]
  · rintro _ ⟨l,hl,rfl⟩
    rw [hB l hl]; exact hC l hl
  · rintro _ ⟨l,hl,rfl⟩ v hv
    obtain ⟨-,-,g3,-,-,g6⟩ := hθ l hl
    show -S (- -φ _ (θ _ v)) = unpack ((tl (r l) l).chart (exchange ((B' (tl (r l) l)).run v)))
    rw [neg_neg,hG l hl,H.path l hl _ (g3 hv),hB l hl,g6 v hv,chart_tl (hr l hl)]
    rw [←H.lp_packed hl (g3 hv),N29_5Fin.packed_eq,N77_2Fin.nS_pt,←N77_2Fin.pk_neg,N29_5Fin.unpack_pk]
  · rcases H.cov (-s) with ⟨l,hl,h⟩ | ⟨⟨u,hu⟩,v,hv⟩
    · refine .inl ⟨_,⟨l,hl,rfl⟩,?_⟩
      simp only [hG l hl]
      rw [hi l hl]; exact ⟨_,h,neg_neg s⟩
    · exact .inr ⟨⟨-v,by show -c.pos (- -v) = _; rw [neg_neg,hv]⟩,⟨-u,by show -a.pos (- -u) = _; rw [neg_neg,hu]⟩⟩

/-- **The projection of the turned path.** -/
theorem strip_turn {φ₁ : Lens → ℝ → ℝ} {T₁ : Set Lens} (H : Run a c T B φ S) (H₁ : Run (ng c) (ng a) T₁ B' φ₁ fun s => -S (-s)) :
    (strip fun s => -S (-s)).map expPacked = invertedReverse ((strip S).map expPacked) := by
  have h0 := estp_cont H.cS H.top H.bot
  have h1 : ContinuousOn (fun u => estp S (1-u)) (Icc 0 1) := h0.comp (continuous_const.sub continuous_id).continuousOn fun u hu => flip01 hu
  rw [H₁.map_exp,H.map_exp]
  unfold invertedReverse
  rw [N77_2Fin.rev_fun h0,N62_7Fin.map_ofFun h1 (SphereTopology.continuous_invert.comp_continuousOn h1)]
  refine N1_2.ofFun_congr fun u hu => ?_
  rcases N29_5Fin.Icc_cases hu with rfl | rfl | h
  · rw [estp_zero,sub_zero,estp_one,SphereTopology.invert_pt_zero]
  · rw [estp_one,sub_self,estp_zero,SphereTopology.invert_pole]
  · have h' : 1-u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
    rw [estp_mid _ h,estp_mid _ h',N29_5Fin.lt_one_sub h,SphereTopology.invert_pt_of_ne (Complex.exp_ne_zero _),Complex.exp_neg]

end IGBlueprint.Lib.N74_3Fin
