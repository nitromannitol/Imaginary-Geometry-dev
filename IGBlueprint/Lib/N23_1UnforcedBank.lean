import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.N15_3Ins
import IGBlueprint.Lib.N2_7Run

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- Before the first right mark, a legal ordinary chord never visits
an original point of the unforced positive real interval. Inserting
a passive mark strictly between zero and a proposed landing makes
it the last swallowed mark, but its cumulative weight is zero.
The strict record and swallowing laws rule this out. -/
theorem ae_unforced_right_interval {k : ℝ} {w : Word} (hk : flowing k) (hw : w.legal)
    {b : ℝ} (hb : ∀ i : Fin w.right.length, b ≤ w.xR i) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace (Ioo 0 b) := by
  have hq (y : ℚ) : 0 < (y : ℝ) → (y : ℝ) < b →
      ∀ᵐ c ∂chordal k w, Disjoint c.realTrace (Ioo (y : ℝ) b) := by
    intro hy hyb
    let u := N15_3.insR w 0 y
    have hordered : u.ordered := N15_3.ordered_insR hw.1 (Nat.zero_le _) hy.le
      (fun i hi => by omega) (fun i _ => hyb.le.trans (hb i))
    have hu : u.legal := ⟨hordered,fun s r hr => by
      change -2 < (N15_3.insR w 0 y).cum s r
      rw [N15_3.cum_insR w (Nat.zero_le _) _ s r]
      exact hw.2 s r hr⟩
    have hsites : u.sites .right = insert (y : ℝ) (w.sites .right) := by
      ext z
      simp [u,N15_3.insR,Word.sites,Word.atSide,Side.select,List.insertIdx,exists_or]
    have hy0 : u.cum .right |(y : ℝ)| = 0 := by
      change (N15_3.insR w 0 y).cum .right |(y : ℝ)| = 0
      rw [N15_3.cum_insR w (Nat.zero_le _) _ .right _,abs_of_pos hy]
      unfold Word.cum Word.atSide Side.select
      apply Finset.sum_eq_zero
      intro i _
      change (if |w.xR i| ≤ (y : ℝ) then w.ρR i else 0) = 0
      rw [abs_of_nonneg (hw.1.2.2.2 i),if_neg (not_le.2 (hyb.trans_le (hb i)))]
    rw [← N15_3.chordal_insR hk.1 hw.1 (Nat.zero_le _) hy.le
      (fun i hi => by omega) (fun i _ => hyb.le.trans (hb i))]
    obtain ⟨e,X,⟨-,⟨F,B,hE⟩,hgen⟩,hXm,hlaw⟩ : IsStageLaw k u (stageLaw k u) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hu.1)
    haveI : IsProbabilityMeasure e.law := hE.1
    have hζ : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ :=
      Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hu.1 (N6_3.leftAdm hu) (N6_3.rightAdm hu) hE.2
    have hsim : ∀ᵐ ω ∂e.law, SimpleStage (X ω) := ae_of_ae_map hXm
      (by rw [hlaw]; exact n2_8 k u ⟨hk.1,hk.2.le⟩ (N5_2.ready_of_legal hu))
    have hswap : ∀ᵐ ω ∂e.law, ∀ x t, lastSwallowed (X ω).toDrive u .right x t →
        u.nearerLegal .right x → u.cum .right x < avoid k := ae_of_ae_map hXm
      (by rw [hlaw]; exact n2_7 k u hk.1 hu.1)
    have hp : AEMeasurable Stage.path (e.law.map X) := by
      rw [hlaw]
      exact PathMeasurable.aemeasurable_path hk.1 hu.1
    have hch : chordal k u = e.law.map (Stage.path ∘ X) := by
      unfold chordal
      rw [hlaw.symm,AEMeasurable.map_map_of_aemeasurable hp hXm]
    rw [hch,ae_map_iff (hp.comp_aemeasurable hXm)
      (N5_1.measurableSet_disjoint isOpen_Ioo)]
    filter_upwards [hζ,hsim,hswap,hgen,hE.2.2.2.2.2] with ω hl hs hsw hg hpath
    let a := X ω
    have hW : Continuous a.W := hg.1.1
    have hW0 : a.W 0 = 0 := hpath.1
    have ha : a.generated := hg.2
    rw [Set.disjoint_left]
    intro x hx hxb
    obtain ⟨t,ht⟩ := exists_tip_of_realTrace ha hl hx
    have ht0 : 0 < t := by
      by_contra! ht0
      have ht' : t = 0 := le_antisymm ht0 zero_le
      rw [ht',ha.1.1] at ht
      have he : x = 0 := by exact_mod_cast ht.symm
      linarith [hxb.1]
    have hx0 : 0 < x := hy.trans hxb.1
    have htL : (t : ℝ≥0∞) ≤ a.life := by rw [hl]; exact le_top
    have hxn : ¬ a.toDrive.exposed x t := fun he =>
      Restart.FCPlumb.not_alive_of_closed_real_visit ha.1 hW hW0 ht0 htL ht
        ((N2_6.exposed_iff_alive a.toDrive hW (by rw [hW0]; exact hx0) t).1 he)
    have hyn : ¬ a.toDrive.exposed (y : ℝ) t := fun he =>
      hxn (N2_7Run.exposed_of_le a.toDrive hW hW0 hy hxb.1.le he)
    have hDc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
    have hD0 : a.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
    obtain ⟨s,hsI,hsw'⟩ := exists_realSwallowAt hDc hD0 hy t.coe_nonneg hyn
    let r := s.toNNReal
    have hr : (r : ℝ) = s := Real.coe_toNNReal _ hsI.1.le
    have hrt : r ≤ t := by exact (Real.toNNReal_le_iff_le_coe.2 hsI.2)
    have hswY : a.toDrive.swallows (y : ℝ) r := by
      refine ⟨by dsimp [r]; exact (Real.toNNReal_pos.2 hsI.1).ne',?_,?_,?_⟩
      · rw [hl]; exact le_top
      · change ¬ ∃ v, QuantumZipper.IsForwardSol a.realDriver (y : ℂ) (r : ℝ) v
        rw [hr]
        exact hsw'.2.2
      · intro v hv
        exact hsw'.2.1 v ⟨v.coe_nonneg,by rw [← hr]; exact_mod_cast hv⟩
    have hrecord : N2_8.NewRecord a .right t := by
      have hi : InjOn a.η {v : ℝ≥0 | (v : ℝ≥0∞) ≤ a.life} :=
        hs.1.mono fun v _ => by rw [hl]; exact ENNReal.coe_lt_top
      exact N2_8.record_right ha.1 hW hW0 hi ht0 htL hx0 ht
    have hlast : lastSwallowed a.toDrive u .right (y : ℝ) r := by
      refine ⟨by rw [hsites]; exact mem_insert _ _,hswY,fun z hz hzsw => ?_⟩
      rw [hsites] at hz
      rcases hz with rfl | hz
      · exact le_rfl
      · obtain ⟨v,hv⟩ := hz
        obtain ⟨i,hi⟩ := List.mem_iff_get.1 hv
        have hzi : w.xR i = z := congrArg Prod.fst hi
        have hzx : b ≤ z := hzi ▸ hb i
        have hzpos : 0 < z := hy.trans (hyb.trans_le hzx)
        have hzray : z ∈ Side.right.ray := by simpa [Side.ray,Side.sign,Side.select] using hzpos
        have hrz := hs.2.2 .right z hzray r hzsw
        have hrpos : 0 < (a.η r).re := by simpa [Side.ray,Side.sign,Side.select] using hrz.1.2.1
        have hrmax : (a.η r).re ≤ x := by
          rcases hrt.lt_or_eq with hlt | he
          · have hrec := hrecord.2.2 r hlt hrz.1.1
            simpa [Side.sign,Side.select,ht] using hrec.le
          · rw [he,ht,Complex.ofReal_re]
        have hzr : |z| ≤ |(a.η r).re| := hrz.2
        rw [abs_of_pos hzpos,abs_of_pos hrpos] at hzr
        have hh : z ≤ (a.η r).re := hzr
        exact False.elim (not_lt_of_ge (hzx.trans (hh.trans hrmax)) hxb.2)
    have hbad := hsw (y : ℝ) r hlast (fun r hr _ => hu.2 _ _ hr)
    rw [← abs_of_pos hy,hy0] at hbad
    unfold avoid at hbad
    linarith [hk.2]
  have hq' (y : ℚ) : ∀ᵐ c ∂chordal k w, 0 < (y : ℝ) → (y : ℝ) < b →
      Disjoint c.realTrace (Ioo (y : ℝ) b) := by
    by_cases hy : 0 < (y : ℝ)
    · by_cases hyb : (y : ℝ) < b
      · exact (hq y hy hyb).mono fun c hc _ _ => hc
      · exact ae_of_all _ fun _ _ h => (hyb h).elim
    · exact ae_of_all _ fun _ h => (hy h).elim
  have hall := ae_all_iff.2 hq'
  filter_upwards [hall] with c hc
  rw [Set.disjoint_left]
  intro x hx hxb
  obtain ⟨y,hy,hyx⟩ := exists_rat_btwn hxb.1
  exact Set.disjoint_left.1 (hc y hy (hyx.trans hxb.2)) hx ⟨hyx,hxb.2⟩

end IGBlueprint.Lib.N23_1
