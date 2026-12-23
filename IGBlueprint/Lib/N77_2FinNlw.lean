import IGBlueprint.Lib.N77_2FinNln
import IGBlueprint.Lib.N29_8PropWalls

/-!
# Node 77.2: walls and traversal after the half turn
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

local notation "I" => unitInterval

variable {l : Lens}

theorem flip_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem arc_flip (f : ℝ → ℂ) (t : ℝ) : pt (lineArc (ngl f) (1-t)) = nS (pt (lineArc f t)) := by
  rw [arc_ngl,sub_sub_cancel]

/-- The bank on one side becomes the bank on the other side. -/
theorem bank_nl (l : Lens) (s : Side) : bank (nl l).chart s = nS '' bank l.chart s.opp := by
  unfold bank
  rw [show (nl l).chart = nS ∘ l.chart ∘ exchange from rfl,image_comp,image_comp]
  congr 2
  have h := DefectA03.image_exchange_ray s
  rw [←h,image_image]
  simp only [N3_2.exchange_exchange,image_id']

/-- One wall after the half turn. -/
theorem wall_nl (hv : l.valid) {a : Passage} (ha : ProperLine a.pos) {s : Side} (hp : a.packedLine.precedes l.entry l.exit)
    (hb : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    (ng a).packedLine.precedes (nl l).entry (nl l).exit ∧
      ((ng a).packedLine.between (nl l).entry (nl l).exit).openTrace = bank (nl l).chart s.opp := by
  obtain ⟨s₀,s₁,h0,h01,h1,hen,hex,hbk⟩ := wall_times ha (entry_ne_exit hv) hp hb
  have m0 : s₀ ∈ Icc (0 : ℝ) 1 := ⟨h0,h01.le.trans h1⟩
  have m1 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h01.le,h1⟩
  have pn : ProperLine (ng a).pos := proper_ngl ha
  have e1 : (nl l).entry = pt (lineArc (ng a).pos (1-s₁)) := by rw [entry_nl,hex]; exact (arc_flip a.pos s₁).symm
  have e2 : (nl l).exit = pt (lineArc (ng a).pos (1-s₀)) := by rw [exit_nl,hen]; exact (arc_flip a.pos s₀).symm
  have h2 : 1-s₁ < 1-s₀ := by linarith
  rw [e1,e2]
  refine ⟨(precedes_iff pn (flip_Icc m1) (flip_Icc m0)).2 h2.le,?_⟩
  rw [(between_eq pn (flip_Icc m1) (flip_Icc m0) h2).2,bank_nl,show s.opp.opp = s by cases s <;> rfl,hbk]
  ext x; constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩,rfl⟩,(arc_ngl a.pos t).symm⟩
  · rintro ⟨_,⟨_,⟨t,ht,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩,arc_flip a.pos t⟩

/-- **The half turn of a lens lies between the reversed lines.** -/
theorem incident_nl {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) (h : l.incident a c) :
    (nl l).incident (ng c) (ng a) := by
  obtain ⟨hv,hC,hw⟩ := h
  have hok := (exists_walls ha hc hv hw).1
  obtain ⟨a1,a2⟩ := wall_nl hv ha hw.1 hw.2.2.1
  obtain ⟨c1,c2⟩ := wall_nl hv hc hw.2.1 hw.2.2.2
  refine ⟨valid_nl hv hok,?_,c1,a1,c2,a2⟩
  have hg : (ng c).gapRegion (ng a) = (Homeomorph.neg ℂ) '' a.gapRegion c := by
    ext z; constructor
    · intro hz
      exact ⟨-z,⟨(down_ngl a.pos z).1 hz.2,(up_ngl c.pos z).1 hz.1⟩,neg_neg z⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨(up_ngl c.pos (-w)).2 ?_,(down_ngl a.pos (-w)).2 ?_⟩
      · rw [neg_neg]; exact hw.2
      · rw [neg_neg]; exact hw.1
  rw [hg]
  exact N30_1ExteriorNormalization.isComp_image_equiv hC (Homeomorph.neg ℂ).toEquiv (Homeomorph.neg ℂ).continuous.continuousOn
    (Homeomorph.neg ℂ).symm.continuous.continuousOn

/-- **The traversal of a line on another sheet.** -/
theorem trav_dl (hv : l.valid) (h : LiftOK l) {b : Passage} (hb : ProperLine b.pos) (hq : l.crosses b.packedLine) (j : ℤ) :
    (N36_2Fin.dl l j).traversal (b.translate j).packedLine = l.traversal b.packedLine := by
  obtain ⟨hp,htr,-⟩ := hq
  have hv' := N36_2Fin.valid_dl hv h j
  obtain ⟨S,hS,hSe⟩ := packed_point hb hp.1
  obtain ⟨S',hS',hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe,hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe,hSe',h])
  have pn : ProperLine (b.translate j).pos := proper_deck hb j
  have ed (t : ℝ) : pt (lineArc (b.translate j).pos t) = N36_2Fin.dk j (pt (lineArc b.pos t)) := N36_2Fin.arc_deck rfl t
  obtain ⟨φ,hφ⟩ := packed_par hb
  obtain ⟨ψ,hψ⟩ := packed_par pn
  have e1 : (N36_2Fin.dl l j).entry = pt (lineArc (b.translate j).pos S) := by rw [ed,←hSe]; rfl
  have e2 : (N36_2Fin.dl l j).exit = pt (lineArc (b.translate j).pos S') := by rw [ed,←hSe']; rfl
  have hin (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc b.pos t) ∈ closure l.room := by
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hSe,hSe',(between_eq hb hS hS' hlt).1]; exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [htr] at h1; exact h1.2
  have hin' (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc (b.translate j).pos t) ∈ closure (N36_2Fin.dl l j).room := by
    rw [N36_2Fin.room_dl,←(N36_2Fin.dk j).image_closure,ed]
    exact ⟨_,hin t ht,rfl⟩
  have hc1 : ContinuousOn (InverseOn l.chart (closure half)) ((fun t => pt (lineArc b.pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv).mono (by rintro _ ⟨t,ht,rfl⟩; exact hin t ht)
  have hc2 : ContinuousOn (InverseOn (N36_2Fin.dl l j).chart (closure half)) ((fun t => pt (lineArc (b.translate j).pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv').mono (by rintro _ ⟨t,ht,rfl⟩; exact hin' t ht)
  have hd := sub_pos.2 hlt
  unfold Lens.traversal
  rw [hSe,hSe',N29_8Prop.par_between_map hφ hS hS' hlt hc1,e1,e2,N29_8Prop.par_between_map hψ hS hS' hlt hc2]
  refine N1_2.ofFun_congr fun x hx => ?_
  have mx : S+(S'-S)*x ∈ Icc S S' := by
    constructor
    · have := mul_nonneg hd.le hx.1; linarith
    · have := mul_le_of_le_one_right hd.le hx.2; linarith
  obtain ⟨y,hy,hye⟩ := hv.2.2.2.1.surjOn (hin _ mx)
  rw [ed,←hye,N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn hy]
  exact N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn hy

/-- **The traversal of the reversed line.** -/
theorem trav_nl (hv : l.valid) (h : LiftOK l) {b : Passage} (hb : ProperLine b.pos) (hq : l.crosses b.packedLine) :
    (nl l).traversal (ng b).packedLine = (l.traversal b.packedLine).rev.map exchange := by
  obtain ⟨hp,htr,-⟩ := hq
  have hv' := valid_nl hv h
  obtain ⟨S,hS,hSe⟩ := packed_point hb hp.1
  obtain ⟨S',hS',hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe,hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe,hSe',h])
  have pn : ProperLine (ng b).pos := proper_ngl hb
  obtain ⟨φ,hφ⟩ := packed_par hb
  obtain ⟨ψ,hψ⟩ := packed_par pn
  have e1 : (nl l).entry = pt (lineArc (ng b).pos (1-S')) := by rw [entry_nl,hSe']; exact (arc_flip b.pos S').symm
  have e2 : (nl l).exit = pt (lineArc (ng b).pos (1-S)) := by rw [exit_nl,hSe]; exact (arc_flip b.pos S).symm
  have hin (t : ℝ) (ht : t ∈ Icc S S') : pt (lineArc b.pos t) ∈ closure l.room := by
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hSe,hSe',(between_eq hb hS hS' hlt).1]; exact ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [htr] at h1; exact h1.2
  have hin' (t : ℝ) (ht : t ∈ Icc (1-S') (1-S)) : pt (lineArc (ng b).pos t) ∈ closure (nl l).room := by
    rw [room_nl,←nS.image_closure]
    exact ⟨_,hin (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩,(arc_ngl b.pos t).symm⟩
  have hc1 : ContinuousOn (InverseOn l.chart (closure half)) ((fun t => pt (lineArc b.pos t)) '' Icc S S') :=
    (N29_8Prop.continuousOn_inverse hv).mono (by rintro _ ⟨t,ht,rfl⟩; exact hin t ht)
  have hc2 : ContinuousOn (InverseOn (nl l).chart (closure half)) ((fun t => pt (lineArc (ng b).pos t)) '' Icc (1-S') (1-S)) :=
    (N29_8Prop.continuousOn_inverse hv').mono (by rintro _ ⟨t,ht,rfl⟩; exact hin' t ht)
  have h2 : 1-S' < 1-S := by linarith
  have hd := sub_pos.2 hlt
  have mt {x : ℝ} (hx : x ∈ I) : S+(S'-S)*x ∈ Icc S S' := by
    constructor
    · have := mul_nonneg hd.le hx.1; linarith
    · have := mul_le_of_le_one_right hd.le hx.2; linarith
  have hF : ContinuousOn (fun x => InverseOn l.chart (closure half) (pt (lineArc b.pos (S+(S'-S)*x)))) I := by
    refine hc1.comp ((arc_cont hb).comp (by fun_prop) fun x hx => ?_) fun x hx => ⟨_,mt hx,rfl⟩
    exact ⟨hS.1.trans (mt hx).1,(mt hx).2.trans hS'.2⟩
  have hF' : ContinuousOn (fun x => InverseOn l.chart (closure half) (pt (lineArc b.pos (S+(S'-S)*(1-x))))) I :=
    hF.comp (f := fun x : ℝ => 1-x) (s := I) (continuous_const.sub continuous_id).continuousOn fun x hx => flip_Icc hx
  unfold Lens.traversal
  rw [hSe,hSe',N29_8Prop.par_between_map hφ hS hS' hlt hc1,e1,e2,N29_8Prop.par_between_map hψ (flip_Icc hS') (flip_Icc hS) h2 hc2,rev_fun hF,
    N62_7Fin.map_ofFun hF' (N17_2Rev.continuous_exchange.comp_continuousOn hF')]
  refine N1_2.ofFun_congr fun x hx => ?_
  have e3 : pt (lineArc (ng b).pos (1-S'+(1-S-(1-S'))*x)) = nS (pt (lineArc b.pos (S+(S'-S)*(1-x)))) := by
    rw [show (ng b).pos = ngl b.pos from rfl,arc_ngl]
    congr 3; ring
  rw [e3]
  obtain ⟨y,hy,hye⟩ := hv.2.2.2.1.surjOn (hin _ (mt (flip_Icc hx)))
  rw [←hye,N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn hy]
  have h3 : nS (l.chart y) = (nl l).chart (exchange y) := by
    show _ = nS (l.chart (exchange (exchange y))); rw [N3_2.exchange_exchange]
  rw [h3,N6_4Fin.inverseOn_eq hv'.2.2.2.1.injOn (N3_2.mapsTo_exchange hy)]

end IGBlueprint.Lib.N77_2Fin
