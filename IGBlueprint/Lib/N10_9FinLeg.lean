import IGBlueprint.Lib.N10_9FinBan
import IGBlueprint.Lib.N10_9RwFin
import IGBlueprint.Lib.N10_7FinSci

/-!
# Node 10.9: the sample of the single piece near an end

`leg_ban`: the chart of the successful sample, turned upwards, has near the tested end the wall and the middle as its
banks. `leg_occ`: the patterns of the shield there are patterns of the image of the sample, or the sample returns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N3_2 (exchange_exchange)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_sub cht_exchange)
open IGBlueprint.Lib.N10_8Fin (high_exch low_exch high_mono low_mono zp_zp)
open IGBlueprint.Lib.StrongMarkov (GoodSt)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Turning upwards -/

/-- The turn of a direction. -/
def Jb (b : Bool) : SphereMap := if b then exchange else id

/-- A curve seen from the start of a direction. -/
def cb (b : Bool) (c : Curve) : Curve := if b then changeEnds c else c

/-- The tested end seen from the start of a direction. -/
def eB (b : Bool) (e : End) : End := if b = aw e then .bottom else .top

theorem Jb_Jb (b : Bool) (p : Sph) : Jb b (Jb b p) = p := by
  cases b
  · rfl
  · exact exchange_exchange p

theorem Jb_inj (b : Bool) : Function.Injective (Jb b) := fun p q h => by rw [← Jb_Jb b p, h, Jb_Jb]

theorem Jb_cont (b : Bool) : Continuous (Jb b) := by
  cases b
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

theorem cht_Jb (b : Bool) : Cht (Jb b) := by
  cases b
  · exact turn_cht .bottom
  · exact cht_exchange

theorem Jb_near (b : Bool) (e : End) {d : ℝ} {q : Sph} : Jb b q ∈ e.near d ↔ q ∈ (eB b e).near d := by
  cases b <;> cases e
  · exact Iff.rfl
  · exact Iff.rfl
  · show exchange q ∈ End.bottom.near d ↔ q ∈ End.top.near d
    exact Iff.rfl
  · show exchange q ∈ End.top.near d ↔ q ∈ End.bottom.near d
    rw [near_top, high_exch]; exact Iff.rfl

theorem Jb_inter (b : Bool) (e : End) (A : Set Sph) (d : ℝ) :
    Jb b '' A ∩ (eB b e).near d = Jb b '' (A ∩ e.near d) := by
  rw [image_inter (Jb_inj b)]
  congr 1
  ext p
  constructor
  · exact fun hp => ⟨Jb b p, (Jb_near b e).2 hp, Jb_Jb b p⟩
  · rintro ⟨q, hq, rfl⟩; rw [← Jb_near, Jb_Jb]; exact hq

theorem eB_sign (b : Bool) (e : End) (h : ℝ) : (eB b e).sign * (if b then -h else h) = e.sign * h := by
  cases b <;> cases e <;> simp [eB, aw, End.sign]

theorem trace_cb (b : Bool) (c : Curve) : (cb b c).trace = Jb b '' c.trace := by
  cases b
  · exact (image_id _).symm
  · exact trace_ce c

theorem cb_half (b : Bool) {c : Curve} (h : halfChord c) : halfChord (cb b c) := by
  cases b
  · exact h
  · exact ce_half h

theorem cb_simple (b : Bool) {c : Curve} (h : c.Simple) : (cb b c).Simple := by
  cases b
  · exact h
  · exact simple_ce h

theorem cb_middle (b : Bool) {c : Curve} (h : Middle c) : Middle (cb b c) := by
  cases b
  · exact h
  · exact N9_4Fin.middle_ends h

variable {r : SideRun} {e : End} {h : HField} {i : Leg} {d ε : ℝ}

theorem out_ray (r : SideRun) (i : Leg) (s : Side) (hs : s = r.s) : Jb i.1 '' closure s.physicalRay = closure (r.outside i).physicalRay := by
  subst hs
  obtain ⟨b, n⟩ := i
  cases b
  · exact image_id _
  · exact ex_clos r.s

/-! ### The active piece -/

/-- The tested end seen in the outer chart. -/
theorem frame_tip (H : RunOK r e h) (b : Bool) : Jb b (r.frame h (b, 0) (tip (eB b e))) = tip (eB b e) := by
  obtain ⟨h1, -, h3⟩ := frame_out H
  cases b <;> cases e
  · exact h1
  · show r.frame h (false, 0) pole = pole
    have h4 : exchange (r.frame h (false, 0) pole) = pt 0 := h3
    rw [← exchange_exchange (r.frame h (false, 0) pole), h4, N17_2Ends.exchange_pt_zero]
  · show exchange (r.frame h (true, 0) pole) = pole
    have h4 : r.frame h (true, 0) pole = pt 0 := h3
    rw [h4, N17_2Ends.exchange_pt_zero]
  · exact h1

theorem frame_near (H : RunOK r e h) (b : Bool) (d : ℝ) : r.frame h (b, 0) (tip (eB b e)) ∈ e.near d := by
  have h1 := tip_near (eB b e) d
  rw [← frame_tip H b] at h1
  rw [← Jb_near, Jb_Jb] at h1
  exact h1

/-- What is known on the single piece. -/
structure Sgl (r : SideRun) (e : End) (h : HField) (i : Leg) : Prop where
  run : ((psg r h i.1).cursor i.2).done = false
  rdy : ((psg r h i.1).cursor i.2).w.ready
  away : i.away e → i.2 = 0
  into : ¬ i.away e → (stg (psg r h i.1) i.2).life = ⊤

theorem sgl_of (H : RunOK r e h) (hs : r.single e d h i) (h0 : e.displacement r.u ≠ 0) : Sgl r e h i := by
  obtain ⟨⟨hu, hr⟩, haw, hdis, -, -⟩ := hs
  obtain ⟨b, n⟩ := i
  obtain ⟨m, m0, m1⟩ := exists_end (H.ord b) (H.val b) (H.reg b)
  have hn := nd_le m0 ((used_iff b m0 m1 n).1 hu)
  by_cases ha : Leg.away (b, n) e
  · refine ⟨hn, hr, fun _ => ?_, fun h => absurd ha h⟩
    have hb : b = aw e := (away_iff _ _).1 ha
    subst hb
    by_contra hn0
    have hst : r.stochastic h (aw e, 0) := ⟨(used_iff _ m0 m1 0).2 (Nat.zero_le _),
      (N8_4Fin.pw_ready (H.ord _) _ (H.val _)).2 (H.fst.2 (haw.1 ha))⟩
    refine disjoint_left.1 (hdis _ hst fun h => hn0 (congrArg Prod.snd h).symm) (start_mem _) ?_
    rw [H.piece_start rfl]
    have := frame_near H (aw e) d
    rwa [show eB (aw e) e = .bottom by unfold eB; rw [ite_eq_left rfl]] at this
  · have hb : b = !aw e := by
      rcases Bool.eq_or_eq_not b (aw e) with h | h
      · exact absurd ((away_iff _ _).2 h) ha
      · exact h
    subst hb
    have hd : e.displacement r.u < 0 := lt_of_le_of_ne (not_lt.1 fun h => ha (haw.2 h)) h0
    obtain ⟨B, hB, hv⟩ := H.bd
    obtain ⟨h2, h3⟩ := last_ready (H.ord _) (H.val _) (H.reg _) hB (hv _) m0 m1 (H.lst.2 hd)
    have hnm : n = m := by
      by_contra hnm
      have hst : r.stochastic h (!aw e, m) := ⟨(used_iff _ m0 m1 m).2 le_rfl, h2⟩
      have hT := (st_all (H.ord _) (H.val _) (H.reg _) m m0).1.trav
      refine disjoint_left.1 (hdis _ hst fun h => hnm (congrArg Prod.snd h).symm) ?_ (frame_near H (!aw e) d)
      rw [H.piece_trace m0, show eB (!aw e) e = .top by cases e <;> rfl]
      refine ⟨pole, ⟨pole, ?_, hT.emb.inf⟩, rfl⟩
      unfold pieceOf
      rw [ite_eq_left h2, ← StrongMarkov.path_finish' (H.reg _ m m0 h2).gen h3]
      exact finish_mem _
    subst hnm
    exact ⟨hn, hr, fun h => absurd h ha, fun _ => h3⟩

/-- The chart of the piece, without the cut. -/
theorem lch_zp (H : RunOK r e h) (hg : Sgl r e h i) : Zp (r.launchMap h i) :=
  zp_zp (H.frame_cht i.1).zp (st_all (H.ord _) (H.val _) (H.reg _) i.2 hg.run).1.trav.emb.cht.zp

theorem zip0 {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) : EqOn (a.zipChart 0) id (closure half) := by
  have hW : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have h0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero, h0]
  have hu : ∀ z ∈ H, a.unzip 0 z = z := fun z hz => InteractingSLE.fwdMapInv_zero_time hW h0 hz
  have hs := Classical.epsilon_spec (p := fun f : SphereMap => ContinuousOn f (closure half) ∧
    ∀ z ∈ H, f (pt z) = pt (a.unzip 0 z)) ⟨id, continuousOn_id, fun z hz => by rw [hu z hz]; rfl⟩
  have hh : EqOn (a.zipChart 0) id half := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hs.2 z hz).trans (by rw [hu z hz]; rfl)
  exact hh.of_subset_closure hs.1 continuousOn_id subset_closure le_rfl

/-- The chart of the sample, turned upwards. -/
def Up (T : TailPlan) (r : SideRun) (e : End) (i : Leg) (h : HField) : SphereMap := Jb i.1 ∘ T.chart r e i h

theorem up_facts (H : RunOK r e h) (hg : Sgl r e h i) (T : TailPlan) :
    Zp (Up T r e i h) ∧ Up T r e i h (tip (eB i.1 e)) = tip (eB i.1 e) := by
  have hL := lch_zp H hg
  have hJ := (cht_Jb i.1).zp
  have hp0 : pt 0 ∈ closure half := rim_sub .left (Or.inl rfl)
  have hpp : pole ∈ closure half := N17_2Chart.pole_mem
  have hT := (st_all (H.ord _) (H.val _) (H.reg _) i.2 hg.run).1.trav
  by_cases ha : i.away e
  · have hf : EqOn (T.chart r e i h) (r.launchMap h i) (closure half) := fun q hq => by
      show (if q ∈ closure half then (if i.away e then _ else _ : SphereMap) q else pole) = _
      rw [ite_eq_left hq, ite_eq_left ha]
    refine ⟨zp_zp hJ (N10_4Fin.zp_congr hL hf), ?_⟩
    have he : eB i.1 e = .bottom := by unfold eB; rw [ite_eq_left ((away_iff _ _).1 ha)]
    have h1 := frame_tip H i.1
    rw [he] at h1 ⊢
    show Jb i.1 (T.chart r e i h (pt 0)) = pt 0
    rw [hf hp0]
    have h2 : r.launchMap h i (pt 0) = r.frame h (i.1, 0) (pt 0) := by
      show r.frame h i (((psg r h i.1).cursor i.2).chart (pt 0)) = _
      rw [hg.away ha]; rfl
    rw [h2]; exact h1
  · have hl := hg.into ha
    set a := stg (psg r h i.1) i.2 with had
    have hfit : Fit (psg r h i.1).side _ a := H.reg i.1 i.2 hg.run hg.rdy
    have haG : a ∈ N10_6Fin.GSt := ⟨hfit.gen, hfit.cont, hfit.zero⟩
    have hst : r.stage h i = a := by
      obtain ⟨b, n⟩ := i; exact stage_eq r h b n
    set t := (T.cut i h).time (r.stage h i)
    have hZ : Zp (a.zipChart t) ∧ a.zipChart t pole = pole := by
      rcases eq_or_ne t 0 with h0 | h0
      · have hz := zip0 hfit.cont hfit.zero
        rw [h0]
        exact ⟨N10_4Fin.zp_congr (turn_cht .bottom).zp hz, hz hpp⟩
      · have := zp_stage haG (pos_iff_ne_zero.2 h0) (by rw [hl]; exact ENNReal.coe_lt_top)
        exact ⟨this.1, this.2.2.1⟩
    have hf : EqOn (T.chart r e i h) (r.launchMap h i ∘ a.zipChart t) (closure half) := fun q hq => by
      show (if q ∈ closure half then (if i.away e then _ else _ : SphereMap) q else pole) = _
      rw [ite_eq_left hq, ite_eq_right ha, ← hst]
    refine ⟨zp_zp hJ (N10_4Fin.zp_congr (zp_zp hL hZ.1) hf), ?_⟩
    have he : eB i.1 e = .top := by unfold eB; rw [ite_eq_right fun h => ha ((away_iff _ _).2 h)]
    have h1 := frame_tip H i.1
    rw [he] at h1 ⊢
    show Jb i.1 (T.chart r e i h pole) = pole
    rw [hf hpp]
    show Jb i.1 (r.launchMap h i (a.zipChart t pole)) = pole
    rw [hZ.2]
    show Jb i.1 (r.frame h (i.1, 0) (((psg r h i.1).cursor i.2).chart pole)) = pole
    rw [hT.emb.inf]; exact h1

/-- **The banks of the chart of the sample.** -/
theorem leg_ban (H : RunOK r e h) (hg : Sgl r e h i) {T : TailPlan} (hsc : T.scene r e i h d ε) :
    Ban (Up T r e i h) (r.outside i) (cb i.1 r.M).trace (eB i.1 e) (d / 2) := by
  obtain ⟨hz, ht⟩ := up_facts H hg T
  obtain ⟨-, h1, h2, h3⟩ := hsc
  have hopp : closure (r.outside i).opp.physicalRay = closure (r.outside i).opp.physicalRay := rfl
  refine ⟨hz, ?_, ?_, ht, ?_⟩
  · show (Jb i.1 ∘ T.chart r e i h) '' _ ∩ _ = _
    rw [image_comp, Jb_inter, h1, ← Jb_inter, out_ray r i r.s rfl]
  · show (Jb i.1 ∘ T.chart r e i h) '' _ ∩ _ = _
    rw [image_comp, Jb_inter, h2, ← Jb_inter, trace_cb]
  · show Jb i.1 (T.chart r e i h _) ∉ _
    rw [← Jb_near, Jb_Jb]
    by_cases ha : i.away e
    · have he : eB i.1 e = .bottom := by unfold eB; rw [ite_eq_left ((away_iff _ _).1 ha)]
      rw [ite_eq_left ha] at h3
      rw [he, ite_eq_left rfl]; exact h3.2
    · have he : eB i.1 e = .top := by unfold eB; rw [ite_eq_right fun h => ha ((away_iff _ _).2 h)]
      rw [ite_eq_right ha] at h3
      rw [he, ite_eq_right (by decide)]; exact h3.2.1

end IGBlueprint.Lib.N10_9Fin
