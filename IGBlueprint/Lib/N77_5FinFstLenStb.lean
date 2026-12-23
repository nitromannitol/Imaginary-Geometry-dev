import IGBlueprint.Lib.N77_5FinFstLenCls
import IGBlueprint.Lib.N77_5FinFstLenLft
import IGBlueprint.Lib.N77_5RayMeas
import IGBlueprint.Lib.N77_5Stubs
import IGBlueprint.Lib.N31_6

/-!
# Node 77.5, `LensStep`: the lifts of `X` and `X'` agree on the two stubs

`stubs_agree`: if `X'` keeps the stubs of `X`, then the lifts of both paths in the gap over `Y` agree up to the first tip (time `T`) and from the
second tip on (time `U`), up to a change of time, and `T < U`. Both tips are in the open gap, since they are not on `Y`.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinFst.Len

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5Second (gap)

local notation "I" => unitInterval

/-- One stub, from the end time `p` of the curves. -/
theorem half_stub {X X' W : Curve} {b b' : Passage} {φ ψ : ℝ → ℝ} (hc : Clk X b φ ψ) (hb' : b'.lifts X') {p q q' : ℝ} (hp : p = 0 ∨ p = 1)
    (hq : q ∈ I) (hq' : q' ∈ I) (h : X.part p q = W) (h' : X'.part p q' = W) {z : ℂ} (hz : z ≠ 0) (hW : W.finish = pt z)
    (hi : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ r' ∈ Ioo (0 : ℝ) 1, Complex.exp (b.pos (N29_5Fin.lt r)) = z →
      Complex.exp (b'.pos (N29_5Fin.lt r')) = z → b.pos (N29_5Fin.lt r) = b'.pos (N29_5Fin.lt r')) :
    ∃ (r r' : ℝ) (θ : ℝ → ℝ), r ∈ Ioo (0 : ℝ) 1 ∧ r' ∈ Ioo (0 : ℝ) 1 ∧ r = ψ q ∧ Complex.exp (b.pos (N29_5Fin.lt r)) = z ∧
      ContinuousOn θ (uIcc p r) ∧ MapsTo θ (uIcc p r) I ∧ θ p = p ∧ θ r = r' ∧ (∀ y ∈ uIcc p r, ex b' (θ y) = ex b y) ∧
      lineArc b'.pos (θ r) = lineArc b.pos r ∧ W.trace ⊆ ex b '' uIcc p r := by
  obtain ⟨φ', ψ', hc'⟩ := exists_clk hb'
  have e1 : ex b (ψ q) = pt z := by
    rw [← hc.run _ (hc.mψ hq), hc.φψ q hq, ← hW, ← h, N1_1J.part_finish]
  have e2 : ex b' (ψ' q') = pt z := by
    rw [← hc'.run _ (hc'.mψ hq'), hc'.φψ q' hq', ← hW, ← h', N1_1J.part_finish]
  obtain ⟨m1, z1⟩ := inner (hc.mψ hq) hz e1
  obtain ⟨m2, z2⟩ := inner (hc'.mψ hq') hz e2
  have hpI : p ∈ I := by rcases hp with rfl | rfl; exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
  have ne : ∀ {Z : Curve} {d : Passage} {φ ψ : ℝ → ℝ}, Clk Z d φ ψ → ∀ {q : ℝ}, q ∈ I → ψ q ∈ Ioo (0 : ℝ) 1 → p ≠ q := by
    intro Z d φ ψ hd q hq hm e
    subst e
    rcases hp with rfl | rfl
    · have := hd.ψφ 0 hpI
      rw [hd.zero] at this
      exact hm.1.ne' this
    · have := hd.ψφ 1 hpI
      rw [hd.one] at this
      exact hm.2.ne this
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := exists_theta hc hc' hp hq hq' (ne hc hq m1) (ne hc' hq' m2) (h.trans h'.symm)
  have hψp : ψ p = p := by
    rcases hp with rfl | rfl
    · have := hc.ψφ 0 hpI; rwa [hc.zero] at this
    · have := hc.ψφ 1 hpI; rwa [hc.one] at this
  refine ⟨ψ q, ψ' q', θ, m1, m2, rfl, z1, h1, h2, h3, h4, h5, ?_, ?_⟩
  · rw [h4, N29_5Fin.lineArc_mid m1, N29_5Fin.lineArc_mid m2, hi _ m1 _ m2 z1 z2]
  · rw [← h]
    show (Curve.ofFun fun s => X.run (p + (q - p) * s)).trace ⊆ _
    have hF : Continuous fun s => X.run (p + (q - p) * s) := (N17_2Window.continuous_run X).comp (by fun_prop)
    rw [N5_2.trace_ofFun hF.continuousOn]
    rintro _ ⟨x, hx, rfl⟩
    have hw : p + (q - p) * x ∈ uIcc p q := by
      rcases le_total p q with hl | hl
      · rw [uIcc_of_le hl]
        constructor <;> nlinarith [hx.1, hx.2]
      · rw [uIcc_of_ge hl]
        constructor <;> nlinarith [hx.1, hx.2]
    have hwI := uIcc_subset_Icc hpI hq hw
    refine ⟨ψ (p + (q - p) * x), ?_, ?_⟩
    · have hmono : MonotoneOn ψ I := by
        intro s hs t ht hst
        by_contra! hn
        have := hc.mono (hc.mψ ht) (hc.mψ hs) hn
        rw [hc.φψ s hs, hc.φψ t ht] at this
        exact absurd hst (not_le.2 this)
      rcases le_total p q with hl | hl
      · rw [uIcc_of_le hl] at hw
        have h6 := hmono hpI hwI hw.1
        rw [hψp] at h6
        exact Icc_subset_uIcc ⟨h6, hmono hwI hq hw.2⟩
      · rw [uIcc_of_ge hl] at hw
        have h6 := hmono hwI hpI hw.2
        rw [hψp] at h6
        exact Icc_subset_uIcc' ⟨hmono hq hwI hw.1, h6⟩
    · rw [← hc.run _ (hc.mψ hwI), hc.φψ _ hwI]

theorem stub_prefix (C : Curve) (h : stubGeometry C) (s : ℝ) : (orderedPrefix C s).Prefix C := by
  obtain ⟨t, ht, e⟩ := N77_5RayMeas.prefix_nonempty h s
  exact ⟨t, ht, e⟩

/-- The times of the tips and the changes of time on both sides. -/
structure Agree (a b b' : Passage) (w : Data) (T U T' U' : ℝ) (θ₁ θ₂ : ℝ → ℝ) : Prop where
  T0 : 0 < T
  TU : T < U
  U1 : U < 1
  mT' : T' ∈ Ioo (0 : ℝ) 1
  mU' : U' ∈ Ioo (0 : ℝ) 1
  head : Same b b' 0 T 0 T' θ₁
  mθ₁ : MapsTo θ₁ (Icc 0 T) I
  tail : Same b b' U 1 U' 1 θ₂
  mθ₂ : MapsTo θ₂ (Icc U 1) I
  gT : b.pos (N29_5Fin.lt T) ∈ gap a (a.translate 1)
  gU : b.pos (N29_5Fin.lt U) ∈ gap a (a.translate 1)
  tr₁ : w.1.trace ⊆ ex b '' Icc 0 T
  tr₂ : (outS w).trace ⊆ ex b '' Icc U 1

theorem stubs_agree {Y X X' : Curve} {s t : ℝ} (hn : Nice X Y) (hs : singleEnds X s t) (hk : Keep (retainedPair X s t) X' Y) :
    ∃ (T U T' U' : ℝ) (θ₁ θ₂ : ℝ → ℝ),
      Agree (heldLift Y) (relativeLift (heldLift Y) X) (relativeLift (heldLift Y) X') (retainedPair X s t) T U T' U' θ₁ θ₂ := by
  obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hk
  have ho := ord_lifts hn.ord
  have ho' := ord_lifts hk5
  obtain ⟨Tr, -, hlp⟩ := N77_5Second.triple_of ho
  obtain ⟨Tr', -, -⟩ := N77_5Second.triple_of ho'
  have hY := ho.1
  have hb := ho.2.1
  have hb' := ho'.2.1
  have hbij : InjOn Complex.exp (gap (heldLift Y) ((heldLift Y).translate 1)) := hlp.2.2.2.1.injOn
  generalize relativeLift (heldLift Y) X = b at *
  generalize relativeLift (heldLift Y) X' = b' at *
  have hX : X ∈ properCurves := N77_2Fin.proper_of_lift hb
  have hR : invertedReverse X ∈ properCurves := N77_5RayMeas.proper_invertedReverse hX
  -- a point over a point off `Y` is in the open gap
  have off : ∀ {z : ℂ}, z ≠ 0 → pt z ∉ Y.trace → ∀ {d : Passage}, N77_5Second.Triple (heldLift Y) d ((heldLift Y).translate 1) → ∀ x : ℝ,
      Complex.exp (d.pos x) = z → d.pos x ∈ gap (heldLift Y) ((heldLift Y).translate 1) := by
    intro z hz hzY d hd x hx
    refine N77_5Second.mem_gap hd ?_
    have key : ∀ y : ℝ, Complex.exp ((heldLift Y).pos y) ≠ z := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt y
      obtain ⟨φ, ψ, hc⟩ := exists_clk hY
      apply hzY
      rw [← hy, ← ex_mid hu, ← hc.run u (Ioo_subset_Icc_self hu)]
      exact ⟨_, hc.mφ (Ioo_subset_Icc_self hu), rfl⟩
    rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact key y (by rw [hy, hx])
    · refine key y ?_
      rw [← hx, ← hy]
      exact (N77_5Tips.exp_deck 1 _).symm
  obtain ⟨φ, ψ, hc⟩ := exists_clk hb
  -- the first stub
  have pre1 := stub_prefix X hn.geo s
  obtain ⟨z₁, hz₁, hf₁, ht₁⟩ := N77_5Tips.tip_data hX.1 hn.geo hs.1
  obtain ⟨q₁, hq₁, e₁⟩ := pre1
  obtain ⟨q₁', hq₁', e₁'⟩ := hk1
  have hz₁Y : pt z₁ ∉ Y.trace := by rw [← hf₁]; exact hk3
  obtain ⟨T, T', θ₁, mT, mT', eT, zT, c1, c2, c3, c4, c5, c6, c7⟩ := half_stub hc hb' (Or.inl rfl) hq₁ hq₁' e₁ e₁' hz₁ hf₁
    fun r _ r' _ h h' => hbij (off hz₁ hz₁Y Tr _ h) (off hz₁ hz₁Y Tr' _ h') (h.trans h'.symm)
  -- the second stub
  obtain ⟨z₂, hz₂, hf₂, ht₂⟩ := N77_5Tips.tip_data hR.1 hn.geo' hs.2.1
  have hz₂' : z₂⁻¹ ≠ 0 := inv_ne_zero hz₂
  have hst : (outS (retainedPair X s t)).start = pt z₂⁻¹ := by
    show (invertedReverse (orderedPrefix (invertedReverse X) t)).start = _
    rw [N77_5Tips.start_invertedReverse, hf₂, N77_5RayMeas.invert_pt, ite_eq_right hz₂]
  have pre2 : (outS (retainedPair X s t)).rev.Prefix X.rev :=
    N77_5Stubs.invertedReverse_prefix (stub_prefix _ hn.geo' t)
  have tailpart : ∀ {A : Curve}, (outS (retainedPair X s t)).rev.Prefix A.rev → ∃ q ∈ I, A.part 1 q = (outS (retainedPair X s t)).rev := by
    intro A hA
    have hF : ContinuousOn (fun x => A.run (1 + (0 - 1) * x)) I := ((N17_2Window.continuous_run A).comp (by fun_prop)).continuousOn
    obtain ⟨v, hv, e⟩ := (N11_1FinFin.prefix_iff hF).1 hA
    refine ⟨1 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
    rw [e]
    refine N1_2.ofFun_congr fun x _ => ?_
    show A.run _ = A.run _
    congr 1
    ring
  obtain ⟨q₂, hq₂, e₂⟩ := tailpart pre2
  obtain ⟨q₂', hq₂', e₂'⟩ := tailpart hk2
  have hf₃ : (outS (retainedPair X s t)).rev.finish = pt z₂⁻¹ := by rw [N31_6.finish_rev, hst]
  have hz₂Y : pt z₂⁻¹ ∉ Y.trace := by rw [← hst]; exact hk4
  obtain ⟨U, U', θ₂, mU, mU', eU, zU, d1, d2, d3, d4, d5, d6, d7⟩ := half_stub hc hb' (Or.inr rfl) hq₂ hq₂' e₂ e₂' hz₂' hf₃
    fun r _ r' _ h h' => hbij (off hz₂' hz₂Y Tr _ h) (off hz₂' hz₂Y Tr' _ h') (h.trans h'.symm)
  rw [uIcc_of_le mT.1.le] at c1 c2 c5 c7
  rw [uIcc_of_ge mU.2.le] at d1 d2 d5 d7
  rw [N14_1.trace_rev_eq] at d7
  have hTU : T < U := by
    have h1 : φ T = (coordinateRay X).capTime X s := by
      have : φ T ∈ X.times (pt z₁) := ⟨hc.mφ (Ioo_subset_Icc_self mT), by rw [hc.run _ (Ioo_subset_Icc_self mT), ex_mid mT, zT]⟩
      rw [ht₁] at this
      exact this
    have hη : (coordinateRay (invertedReverse X)).η t = z₂ :=
      OnePoint.coe_injective ((N27_1.PrefixState.finish_prefixTo hn.geo'.2.1 t).symm.trans hf₂)
    have h2 : outerTime X t ≤ φ U := by
      unfold outerTime Curve.firstTime
      refine csInf_le ⟨0, ?_⟩ (Or.inr ⟨hc.mφ (Ioo_subset_Icc_self mU), ?_⟩)
      · rintro x (rfl | hx)
        · exact zero_le_one
        · exact hx.1.1
      · rw [hη, N77_5RayMeas.invert_pt, ite_eq_right hz₂, hc.run _ (Ioo_subset_Icc_self mU), ex_mid mU, zU]
        rfl
    have h3 := hs.2.2
    rw [← h1] at h3
    exact (hc.mono.lt_iff_lt (Ioo_subset_Icc_self mT) (Ioo_subset_Icc_self mU)).1 (h3.trans_le h2)
  exact ⟨T, U, T', U', θ₁, θ₂, mT.1, hTU, mU.2, mT', mU',
    mk_same hb.1 hb'.1 mT.1 (Icc_subset_Icc_right mT.2.le) c1 c2 c3 c4 mT'.1.le c5 ⟨⟨mT.1.le, le_rfl⟩, mT⟩ c6, c2,
    mk_same hb.1 hb'.1 mU.2 (Icc_subset_Icc_left mU.1.le) d1 d2 d4 d3 mU'.2.le d5 ⟨⟨le_rfl, mU.2.le⟩, mU⟩ d6, d2,
    off hz₁ hz₁Y Tr _ zT, off hz₂' hz₂Y Tr _ zU, c7, d7⟩

end IGBlueprint.Lib.N77_5FinFst.Len
