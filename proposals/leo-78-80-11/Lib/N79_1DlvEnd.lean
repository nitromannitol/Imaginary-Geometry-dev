import IGBlueprint.Lib.N79_1DlvTop
import IGBlueprint.Lib.N79_1DlmCor
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N79_1ConMeetJunction
import IGBlueprint.Lib.N79_1ConMeetJoin
import IGBlueprint.Lib.N79_1SndTailFromJ

/-!
# Node 79.1, second line: `JExtends`, `SecondRemainder`, `MeetOn2`, `MeetOn2Junction` from four parts

`tail_all` says that line 2 of `J` is the rest of line 2 of `I`. A stopped line is an initial piece of the landed one, so all statements about stopped lines and contacts follow.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint N79_1Rul
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Root79Transport (Good Reads GrownAt Continues Lands)
open IGBlueprint.Root79Line2 (AtGrown IsStoppedTail EdgeOk lineOf)
open IGBlueprint.Lib.N79_1Dln (Up run_cont clock_of_tail)

variable {p : PairParameters} {I J : AnnularCut}

/-- The situation of `AtGrown`, with the landed lines of both cuts. -/
theorem all_grown (hS : SideStep) (hD : DiskStep) (hC : ChordStep) (hW : TowerStep) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (I : AnnularCut) (gI : Good p I) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus)
    (K : AnnularCut → Measure (Fld I.window)) (hK : Given (I.gaussian p) (I.unselectedGrowth p s) id K) :
    ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
      HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
      ∀ᵐ h ∂K J, ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ →
        Lands p I h false → Lands p J (restrictField J.window h) false →
          Lines p I h ∧ Lines p J (restrictField J.window h) ∧ Grown I J A T Φ ∧ ∀ Φc, Closes I J Φ Φc → Tail p I J h Φc := by
  have lI := hL I gI.1 gI.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  have : Nonempty AnnularCut := ⟨I⟩
  have land : ∀ J : AnnularCut, J.linesGiven p → ∀ᵐ h ∂J.gaussian p, Lands p J h false → (J.experiment p h).1.finish ∈ J.receive false := fun J lJ => by
    filter_upwards [lJ.1.2, lJ.2.2.2.2.1] with h h1 h2
    rintro ⟨G, hG, hr⟩
    have h3 := h1.1.resolve_right fun h4 => h4.2 G hG
    rw [h2 false _ _ h3 hG]; exact hr
  filter_upwards [tail_all hS hD hC hW hp hL I gI s hs K hK, IGBlueprint.Root79Transport.fiber_given hK, IGBlueprint.Root79Transport.ae_given hK grows.2.1,
    IGBlueprint.Root79Transport.ae_given hK (land I lI)] with J tail feq fgrow fI
  intro hJ hJs hlaw sJ
  have fJ : ∀ᵐ h ∂K J, Lands p J (restrictField J.window h) false → (J.experiment p (restrictField J.window h)).1.finish ∈ J.receive false := by
    have base := land J (hL J hJ sJ)
    rw [← hlaw.2] at base
    exact ae_of_ae_map hlaw.1 base
  filter_upwards [tail hJ hJs hlaw sJ, feq, fgrow, fI, fJ] with h t e g lI' lJ' A T hA hg Φ hΦ l1 l2
  rw [e] at g
  obtain ⟨A', -, ho, -⟩ := g
  obtain ⟨t1, t2, t3⟩ := t (lI' l1) (lJ' l2)
  have gr : Grown I J A T Φ := ⟨gI.1, gI.2.1, hJ, sJ, ho, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hg.1, hg.2.1, hΦ⟩
  exact ⟨t1, t2, gr, fun Φc hc => t3 A T Φ Φc gr hc⟩

/-- An initial piece of a landed line which ends in the open strip is a stopped line. -/
theorem graph_part {h : Fld J.window} {G : Curve} (hG : J.graphAt p h true G) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : G.run t ∈ J.strip) :
    J.lineBefore p h true (G.part 0 t) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hG
  refine ⟨N4_5B.simple_part g1 le_rfl ht.1 ht.2.le, (N60_4Fin.part_start G 0 t).trans g2, ?_, ?_, IGBlueprint.Lib.N79_1RulWll.follows_part g1 g6 ht⟩
  · rw [N60_4Fin.part_finish]; exact hs
  · rw [N60_4Fin.part_tr G le_rfl ht.1.le ht.2.le]
    rintro _ ⟨r, hr, rfl⟩
    exact (g5 ⟨r, ⟨hr.1, hr.2.trans ht.2.le⟩, rfl⟩).resolve_right (off_edge g4 r ⟨hr.1, hr.2.trans_lt ht.2⟩)

/-- The clock of line 2 of `J` on line 2 of `I`. -/
theorem tail_up {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} {h : Fld I.window} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) (LI : Lines p I h)
    (LJ : Lines p J (restrictField J.window h)) (H : Tail p I J h Φc) : ∃ T₀ ∈ Ico (0 : ℝ) 1, ∃ θ, Up θ T₀ 1 ∧ θ 0 = T₀ ∧ StrictMonoOn θ (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, read Φc ((J.experiment p (restrictField J.window h)).2.run u) = (I.experiment p h).2.run (θ u) := by
  obtain ⟨T₀, hT, h1, -⟩ := H
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have tr : (J.experiment p (restrictField J.window h)).2.trace ⊆ lid J := LJ.two.2.2.2.2.1
  obtain ⟨θ, hθ, e⟩ := clock_of_tail (C := (J.experiment p (restrictField J.window h)).2) LI.two.1 (σ := 1) ⟨one_pos, le_rfl⟩ hT ((cont_lid hc mJ).mono tr)
    (by rw [N60_4Fin.part_all]; exact h1)
  rw [one_mul] at hθ
  refine ⟨T₀, hT, θ, hθ, ?_, fun u hu v hv huv => ?_, e⟩
  · obtain ⟨u, hu, hu'⟩ := hθ.surj (⟨le_rfl, hT.2.le⟩ : T₀ ∈ Icc T₀ 1)
    exact le_antisymm (hu' ▸ hθ.mono ⟨le_rfl, zero_le_one⟩ hu hu.1) (hθ.maps ⟨le_rfl, zero_le_one⟩).1
  · refine lt_of_le_of_ne (hθ.mono hu hv huv.le) fun h2 => ?_
    obtain ⟨r, hr, hb⟩ := LJ.thin2 u v hu.1 huv hv.2
    have ir : r ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hr.1.le, hr.2.le.trans hv.2⟩
    have h3 : θ r = θ u := le_antisymm (h2 ▸ hθ.mono ir hv hr.2.le) (hθ.mono hu ir hr.1.le)
    have h4 := read_inj g hc (tr ⟨u, hu, rfl⟩) (tr ⟨r, ir, rfl⟩) hb (by rw [e u hu, e r ir, h3])
    exact hr.1.ne (LJ.two.1 hu ir h4)

/-- **The stopped rest of a stopped line 2 of `I` is an initial piece of line 2 of `J`.** -/
theorem stopped_prefix {A B H : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} {h : Fld I.window} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) (LI : Lines p I h)
    (LJ : Lines p J (restrictField J.window h)) (Tl : Tail p I J h Φc) (hB : I.lineBefore p h true B) (hH : IsStoppedTail I J Φc B H) :
    ∃ v ∈ Ioc (0 : ℝ) 1, H = (J.experiment p (restrictField J.window h)).2.part 0 v := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨T₀, hT, θ, hθ, θ0, θs, e⟩ := tail_up g hc LI LJ Tl
  obtain ⟨⟨S₀, hS₀, hBH⟩, Hs, Hst, -, Htr⟩ := hH
  obtain ⟨t, ht, eB⟩ := LI.pre true B _ hB LI.two
  obtain ⟨κ, -, κs, κI, -, -, -, κe⟩ := N79_1Dlm.tail_clock g hc hB.1 hS₀ hBH Hs Htr
  set L := (I.experiment p h).2 with hLd
  set G := (J.experiment p (restrictField J.window h)).2 with hGd
  have tr : G.trace ⊆ lid J := LJ.two.2.2.2.2.1
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Brun : ∀ x ∈ Icc (0 : ℝ) 1, B.run x = L.run (t * x) := fun x hx => by
    rw [← eB]; exact N27_1.CurveSplit.run_part0 L ht hx
  have t0 : 0 < t := lt_of_le_of_ne ht.1 fun h1 => by
    have h2 := hB.1 i0 i1 (by rw [Brun 0 i0, Brun 1 i1, ← h1, zero_mul, zero_mul])
    exact zero_ne_one h2
  have iS : S₀ ∈ Icc (0 : ℝ) 1 := ⟨hS₀.1, hS₀.2.le⟩
  -- the same piece of `L`
  have m1 : H.map (read Φc) = L.part (t * S₀) t := by
    have h1 := Root79Back.part_part L ht iS i1
    rw [eB, mul_one] at h1
    rw [← h1]; exact hBH.symm
  have h0 : t * S₀ = T₀ := by
    have h1 : (H.map (read Φc)).start = L.run (t * S₀) := by rw [m1, N60_4Fin.part_start]
    have h2 : (H.map (read Φc)).start = read Φc H.start := IGBlueprint.Lib.N62_6Fin.start_map' ((cont_lid hc mJ).mono (Htr.trans fun x hx => Or.inl hx))
    have h3 : read Φc G.start = L.run T₀ := by rw [← θ0]; exact e 0 i0
    have h4 : H.start = G.start := Hst.trans LJ.two.2.1.symm
    refine LI.two.1 ⟨mul_nonneg ht.1 iS.1, (mul_le_of_le_one_right ht.1 iS.2).trans ht.2⟩ ⟨hT.1, hT.2.le⟩ ?_
    rw [← h1, h2, h4, h3]
  have hlt : T₀ < t := by rw [← h0]; nlinarith [hS₀.2]
  obtain ⟨v, hv, ev⟩ := hθ.surj (⟨hlt.le, ht.2⟩ : t ∈ Icc T₀ 1)
  have v0 : 0 < v := lt_of_le_of_ne hv.1 fun h1 => by rw [← h1, θ0] at ev; exact hlt.ne ev
  have m2 : (G.part 0 v).map (read Φc) = L.part T₀ t := by
    have := part_read hc mJ tr hθ e (a := 0) (b := v) le_rfl hv.1 hv.2 (by rw [θ0, ev]; exact hlt)
    rwa [θ0, ev] at this
  refine ⟨v, ⟨v0, hv.2⟩, lift_eq g hc (Htr.trans fun x hx => Or.inl hx) (part_lid tr le_rfl hv.1 hv.2) ?_
    (part_thin LJ.two.1 LJ.thin2 le_rfl v0 hv.2) (N4_5B.simple_part LJ.two.1 le_rfl v0 hv.2) (by rw [m1, m2, h0])⟩
  intro x hx y hy h1
  refine κs.injOn hx hy (hB.1 (κI hx) (κI hy) ?_)
  rw [κe x hx, κe y hy]; exact h1

/-- **`JExtends`** from the four parts. -/
theorem jExtends_of (hS : SideStep) (hD : DiskStep) (hC : ChordStep) (hW : TowerStep) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : Root79Back.JExtends p := by
  intro I gI s hs K hK
  filter_upwards [all_grown hS hD hC hW hp hL I gI s hs K hK] with J t hJ hJs hlaw sJ
  filter_upwards [t hJ hJs hlaw sJ] with h t A T hA hg Φ hΦ l1 l2 Φc hc B hB
  obtain ⟨LI, LJ, g, Tl⟩ := t A T hA hg Φ hΦ l1 l2
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨T₀, hT, θ, hθ, θ0, θs, e⟩ := tail_up g hc LI LJ (Tl Φc hc)
  obtain ⟨w, hw, eB⟩ := LJ.pre true B _ hB LJ.two
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have fin : (J.experiment p (restrictField J.window h)).2.run w ∈ J.strip := by
    have h1 := hB.2.2.1
    rwa [← eB, N60_4Fin.part_finish] at h1
  have w0 : 0 < w := lt_of_le_of_ne hw.1 fun h1 => by
    have h2 := hB.1 i0 i1 (by rw [← eB, N27_1.CurveSplit.run_part0 _ hw i0, N27_1.CurveSplit.run_part0 _ hw i1, ← h1, zero_mul, zero_mul])
    exact zero_ne_one h2
  have finI : (I.experiment p h).2.run (θ w) ∈ I.strip := by
    rw [← e w hw]
    obtain ⟨z, hz, h1⟩ := fin
    rw [← h1]
    exact ⟨Φc z, (hc.eq hz).symm ▸ (g.reads.2.1 z hz).1, rfl⟩
  have θw : θ w ∈ Ioo (0 : ℝ) 1 := by
    have h1 : T₀ < θ w := by rw [← θ0]; exact θs i0 hw w0
    refine ⟨hT.1.trans_lt h1, lt_of_le_of_ne (hθ.maps hw).2 fun h2 => ?_⟩
    rw [h2] at finI
    obtain ⟨z, hz, h3⟩ := finI
    obtain ⟨z', hz', h4⟩ : (I.experiment p h).2.run 1 ∈ I.oneEdge := LI.two.2.2.1
    have h5 : z = z' := OnePoint.coe_injective (h3.trans h4.symm)
    exact absurd (h5 ▸ hz.2) (by rw [show z'.re = I.modulus from hz']; exact lt_irrefl _)
  refine ⟨_, graph_part LI.two θw finI, T₀ / θ w, ⟨div_nonneg hT.1 θw.1.le, (div_lt_one θw.1).2 (by rw [← θ0]; exact θs i0 hw w0)⟩, ?_⟩
  have h1 := Root79Back.part_part (I.experiment p h).2 (u := θ w) (a := T₀ / θ w) (b := 1) ⟨θw.1.le, θw.2.le⟩
    ⟨div_nonneg hT.1 θw.1.le, (div_le_one θw.1).2 (hθ.maps hw).1⟩ i1
  rw [mul_div_cancel₀ _ θw.1.ne', mul_one] at h1
  rw [h1, ← eB]
  have h2 := part_read hc mJ (LJ.two.2.2.2.2.1) hθ e (a := 0) (b := w) le_rfl hw.1 hw.2 (θs i0 hw w0)
  rw [θ0] at h2
  exact h2.symm

/-- **`SecondRemainder`** from the four parts. -/
theorem secondRemainder_of_parts (hS : SideStep) (hD : DiskStep) (hC : ChordStep) (hW : TowerStep) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : Root79Transport.SecondRemainder p :=
  Root79Back.secondRemainder_of_jextends p hL (jExtends_of hS hD hC hW hp hL)

/-- The image of an arc of an initial piece. -/
theorem part_arc (G : Curve) {v x y : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) (hx : 0 ≤ x) (hy : y ≤ 1) :
    (G.part 0 v).run '' Icc x y = G.run '' Icc (v * x) (v * y) := by
  rw [← image_mul_left_Icc' hv.1, image_image]
  exact image_congr fun z hz => N27_1.CurveSplit.run_part0 G ⟨hv.1.le, hv.2⟩ ⟨hx.trans hz.1, hz.2.trans hy⟩

/-- **`MeetOn2`** from the four parts: no condition on the contact. -/
theorem meetOn2_of_parts (hS : SideStep) (hD : DiskStep) (hC : ChordStep) (hW : TowerStep) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : Root79Line2.MeetOn2 p := by
  intro I gI s' hs K₀ hK
  filter_upwards [all_grown hS hD hC hW hp hL I gI s' hs K₀ hK] with J t' hJ hJs hlaw sJ
  have simp' : ∀ᵐ h ∂K₀ J, ∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple := by
    have base := Root79Line2.edgeNice_ae p hp J hJ (C := univ) MeasurableSet.univ (fun u _ => ae_of_all _ fun z => mem_univ _)
    rw [← hlaw.2] at base
    filter_upwards [ae_of_ae_map hlaw.1 base] with h h1 i hi
    exact (h1 i.1 i.2.1 i.2.2 hi).1
  filter_upwards [t' hJ hJs hlaw sJ, simp'] with h t' hE A₁ T hA₁ hg Φ hΦ l1 l2 Φc hc A hA H hH i hok s0 s q0 q h0 h1 h2 h3 h4 h5 _ _ e1 _
    M hM a t b ha hat htb hb _ eHM hsub
  obtain ⟨LI, LJ, g, Tl⟩ := t' A₁ T hA₁ hg Φ hΦ l1 l2
  set G := (J.experiment p (restrictField J.window h)).2 with hGd
  obtain ⟨v, hv, eH⟩ := stopped_prefix g hc LI LJ (Tl Φc hc) hA hH
  obtain ⟨w, hw, eM⟩ := LJ.pre true M _ hM LJ.two
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have w0 : 0 < w := lt_of_le_of_ne hw.1 fun h1 => by
    have h2 := hM.1 i0 i1 (by rw [← eM, N27_1.CurveSplit.run_part0 _ hw i0, N27_1.CurveSplit.run_part0 _ hw i1, ← h1, zero_mul, zero_mul])
    exact zero_ne_one h2
  have s0' : 0 < s := h0.trans_lt h1
  have is : s ∈ Icc (0 : ℝ) 1 := ⟨s0'.le, h2.le⟩
  have it : t ∈ Icc (0 : ℝ) 1 := ⟨(ha.trans hat).le, (htb.trans hb).le⟩
  -- the contact is one time of `G`
  have eq : v * s = w * t := by
    refine LJ.two.1 ⟨mul_nonneg hv.1.le is.1, (mul_le_of_le_one_right hv.1.le is.2).trans hv.2⟩ ⟨mul_nonneg hw.1 it.1, (mul_le_of_le_one_right hw.1 it.2).trans hw.2⟩ ?_
    rw [← N27_1.CurveSplit.run_part0 G ⟨hv.1.le, hv.2⟩ is, ← N27_1.CurveSplit.run_part0 G hw it, ← eH, eM]; exact eHM
  set x : ℝ := min v (w * b) with hx
  have x1 : v * s < x := lt_min (by nlinarith [hv.1]) (by rw [eq]; exact mul_lt_mul_of_pos_left htb w0)
  have u1 : s < x / v := (lt_div_iff₀ hv.1).2 (by linarith [mul_comm v s])
  have u2 : x / v ≤ 1 := (div_le_one hv.1).2 (min_le_left _ _)
  have t1 : t < x / w := (lt_div_iff₀ w0).2 (by linarith [mul_comm w t])
  have t2 : x / w ≤ b := (div_le_iff₀ w0).2 (by linarith [min_le_right v (w * b), mul_comm w b])
  have img : H.run '' Icc s (x / v) = M.run '' Icc t (x / w) := by
    rw [eH, ← eM, part_arc G hv is.1 u2, part_arc G ⟨w0, hw.2⟩ it.1 (t2.trans hb.le), mul_div_cancel₀ _ hv.1.ne', mul_div_cancel₀ _ w0.ne', eq]
  -- back to the given edge line
  obtain ⟨m, mc, mm, mt, me⟩ := Root79Line2.sub_mono hM.1 (hE i hok) ha.le (hat.trans htb) hb.le hsub
  have itab : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have mtq : m t = q := (hE i hok) (mt itab) ⟨h3.trans h4.le, h5.le⟩ (by rw [me t itab, ← eHM]; exact e1)
  have it2 : x / w ∈ Icc a b := ⟨(hat.trans t1).le, t2⟩
  have img6 := Root79Line2.arc_image (g := (lineOf p J (restrictField J.window h) true (.inr i)).run) mc mm me hat.le t1.le t2
  rw [mtq] at img6
  exact ⟨x / v, ⟨u1, u2⟩, m (x / w), ⟨mtq ▸ mm itab it2 t1, (mt it2).2⟩, img.trans img6⟩

/-- **The junction case from the four parts.** -/
theorem meetOn2JunctionGoal_of_parts (hS : SideStep) (hD : DiskStep) (hC : ChordStep) (hW : TowerStep) : Root79Line2.MeetOn2JunctionGoal := by
  intro p hp hL I gI s hs K hK
  filter_upwards [meetOn2_of_parts hS hD hC hW hp hL I gI s hs K hK] with J t hJ hJs hlaw sJ
  filter_upwards [t hJ hJs hlaw sJ] with h t A T hA hg Φ hΦ l1 l2 Φc hc B hB H hH i hok s0 s q0 q h0 h1 h2 h3 h4 h5 e0 e1 e2 hb M hM a t0 b ha hat htb hb1 e3 e4 hsub _ _
  exact t A T hA hg Φ hΦ l1 l2 Φc hc B hB H hH i hok s0 s q0 q h0 h1 h2 h3 h4 h5 e0 e1 e2 hb M hM a t0 b ha hat htb hb1 e3 e4 hsub

end IGBlueprint.Lib.N79_1Dlv
