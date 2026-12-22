import IGBlueprint.Lib.N8_4Carry
import IGBlueprint.Lib.N8_4SideState
import IGBlueprint.Lib.N8_1_FireRealized
import IGBlueprint.Lib.N8_1_WalkRealized
import IGBlueprint.Lib.N8_1_FireJoin
import IGBlueprint.Lib.N8_1_WalkJoin
import IGBlueprint.Lib.N8_1_TopAffine
import IGBlueprint.Lib.N8_1_RayAffine
import IGBlueprint.Lib.N8_1_ScaleAffine
import IGBlueprint.Lib.N8_1_ScaledUniform
import IGBlueprint.Lib.N8_1_FoldUniform
import IGBlueprint.Lib.N8_1_NormalLimit
import IGBlueprint.Lib.N8_1_ValueLimit
import IGBlueprint.Lib.N42_1UpdateExact

/-! 8.4: the joint limit of two finite passes, along walls which need not be close. The two passes
are followed state by state; at the end the arcs, their charts and the cut points of their
remaining walls converge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_1StageAlign

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- What is followed along a coupled pass. -/
structure Follow (k : ℝ) (s : Side) (u : Wall) (v : ℕ → Wall) (P : CodedCursor)
    (Q : ℕ → CodedCursor) : Prop where
  real : Realized k s u P
  reals : ∀ n, Realized k s (v n) (Q n)
  good : PassWordOK k s P.2.1
  goods : ∀ n, PassWordOK k s (Q n).2.1
  rep : ∃ (p : CodedCursor) (q : ℕ → CodedCursor), SideTravels k s p q ∧ SideRefine s p P ∧
    ∀ n, SideRefine s (q n) (Q n)
  sync : SyncPre s u v P.2.2.2 (fun n => (Q n).2.2.2)

/-- The limit required at the end of the two passes. -/
def EndLimit (s : Side) (u : Wall) (v : ℕ → Wall) (g : ℕ → Curve → ℝ) (f : Curve → ℝ) : Prop :=
  ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∀ (A : Curve) (D : ℕ → Curve), ArcGood8 s u A →
    (∀ n, ArcGood8 s (v (m n)) (D n)) → SyncPre s u (fun n => v (m n)) A D →
    Uniform8 (inc8 s A) (fun n => inc8 s (D n)) → Tendsto D atTop (𝓝 A) →
    Tendsto (fun n => g (m n) (D n)) atTop (𝓝 (f A))

theorem endLimit_sub {s : Side} {u : Wall} {v : ℕ → Wall} {g : ℕ → Curve → ℝ} {f : Curve → ℝ}
    (h : EndLimit s u v g f) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    EndLimit s u (fun n => v (m n)) (fun n => g (m n)) f :=
  fun m' hm' A D hA hD hS hU hT => h (fun n => m (m' n)) (hm.comp hm') A D hA hD hS hU hT

theorem side_cum_zero {s : Side} {w : Word} {v : ℕ → Word} (h : SideMoving s w v) (n : ℕ) :
    (v n).cum s 0 = w.cum s 0 := by
  have hmap := h.1 n s
  have hlen : ((v n).atSide s).length = (w.atSide s).length := by
    simpa using congrArg List.length hmap
  show (∑ i : Fin ((v n).atSide s).length,
      if |(((v n).atSide s).get i).1| ≤ 0 then (((v n).atSide s).get i).2 else 0) =
    ∑ i : Fin (w.atSide s).length,
      if |((w.atSide s).get i).1| ≤ 0 then ((w.atSide s).get i).2 else 0
  refine Fintype.sum_equiv (finCongr hlen) _ _ (fun i => ?_)
  have hi : i.val < (w.atSide s).length := hlen ▸ i.isLt
  have h2 : (((v n).atSide s).get i).2 = ((w.atSide s).get (finCongr hlen i)).2 := by
    have := congrArg (fun l => l[i.val]?) hmap
    simpa [List.getElem?_map, hi] using this
  have h1 : (((v n).atSide s).get i).1 = 0 ↔ ((w.atSide s).get (finCongr hlen i)).1 = 0 := by
    have := (h.2.1 n s i.val).symm
    unfold N8_2PassPrem.pos at this
    simpa [List.getD_eq_getElem?_getD, hi] using this
  simp only [abs_nonpos_iff, h1, h2]

theorem walk_refine {k : ℝ} {s : Side} {p P : CodedCursor} (h : SideRefine s p P) :
    (afterWalk k s p).1 = (afterWalk k s P).1 ∧ (afterWalk k s p).2.2 = (afterWalk k s P).2.2 ∧
      ((p.2.1.sites s ∩ s.ray).Nonempty → afterWalk k s p = afterWalk k s P) := by
  have h1 : p.1 = P.1 := h.chart
  have h3 : p.2.2.2 = P.2.2.2 := by rw [h.rest]
  obtain ⟨hm, hs, -⟩ := h
  have hsites : p.2.1.sites s = P.2.1.sites s := by
    unfold Word.sites
    rw [hs]
  by_cases hn : p.2.1.sites s ∩ s.ray = ∅
  · have hn' : P.2.1.sites s ∩ s.ray = ∅ := hsites ▸ hn
    have e1 : afterWalk k s p = (p.1, p.2.1, true,
        p.2.2.2.join (N42_1RecordOperations.mapCurve p.1 (alongRay s))) := if_pos hn
    have e2 : afterWalk k s P = (P.1, P.2.1, true,
        P.2.2.2.join (N42_1RecordOperations.mapCurve P.1 (alongRay s))) := if_pos hn'
    rw [e1, e2, h1, h3]
    exact ⟨rfl, rfl, fun hne => absurd hn hne.ne_empty⟩
  · have hn' : ¬P.2.1.sites s ∩ s.ray = ∅ := hsites ▸ hn
    have hx : connectX s p.2.1 = connectX s P.2.1 := by
      unfold connectX
      rw [hsites]
    have e : afterWalk k s p = afterWalk k s P := by
      unfold afterWalk
      rw [if_neg hn, if_neg hn']
      dsimp only
      rw [hx, hm.root_eq, h1, h3]
    exact ⟨by rw [e], by rw [e], fun _ => e⟩

theorem passValue_follow {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) (N : ℕ) :
    ∀ (v : ℕ → Wall) (g : ℕ → Curve → ℝ) (f : Curve → ℝ), (∀ n, (v n).valid) → Measurable f →
      (∀ n, Measurable (g n)) → ∀ C : ℝ, 0 ≤ C → (∀ c, |f c| ≤ C) → (∀ n c, |g n c| ≤ C) →
      EndLimit s u v g f → ∀ (P : CodedCursor) (Q : ℕ → CodedCursor), Follow k s u v P Q →
      sepSiteCount s P.2.1 < N →
      Tendsto (fun n => passValue k s N (arcTest (g n)) (Q n)) atTop
        (𝓝 (passValue k s N (arcTest f) P)) := by
  have hmeas : ∀ h : Curve → ℝ, Measurable h → Measurable (arcTest h) := fun h hh =>
    hh.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hbd : ∀ (h : Curve → ℝ) (C : ℝ), (∀ c, |h c| ≤ C) → ∀ p, |arcTest h p| ≤ C :=
    fun h C hh p => hh _
  have done : ∀ (M : ℕ) (h : Curve → ℝ), Measurable h → ∀ C : ℝ, 0 ≤ C → (∀ c, |h c| ≤ C) →
      ∀ x : CodedCursor, x.2.2.1 = true → passValue k s M (arcTest h) x = h x.2.2.2 :=
    fun M h hh C hC hb x hx =>
      (PassValueMeas (k:=k) hk s M (hmeas h hh) hC (hbd h C hb)).2.2.2.1 x hx
  have key : ∀ (M : ℕ) (h : Curve → ℝ), Measurable h → ∀ C : ℝ, 0 ≤ C → (∀ c, |h c| ≤ C) →
      ∀ a b : CodedCursor, SideRefine s a b → PassWordOK k s a.2.1 →
      passValue k s M (arcTest h) a = passValue k s M (arcTest h) b := by
    intro M h hh C hC hb a b hab hg
    exact (passValue_merged hk s (hmeas h hh) hC (hbd h C hb) (fun _ _ _ _ => rfl) M a b.2.1
      hab.1 hab.2.1 hg).trans (congrArg (passValue k s M (arcTest h)) hab.2.2)
  have free : ∀ (w : Wall) (A : Curve), ArcGood8 s w A → Free8 s A := by
    rintro w A ⟨Pa, rfl, -, hP, rfl⟩
    exact ⟨hP.2.2.1, hP.2.1, hP.2.2.2.1⟩
  induction N with
  | zero =>
    intro v g f _ _ _ C _ _ _ _ P Q _ hN
    omega
  | succ N IH =>
    intro v g f hv hfm hgm C hC hfb hgb Hend P Q hF hN
    obtain ⟨p, q, hpq, hpP, hqQ⟩ := hF.rep
    have eP := key (N+1) f hfm C hC hfb p P hpP hpq.good
    have eQ : (fun n => passValue k s (N+1) (arcTest (g n)) (Q n)) =
        fun n => passValue k s (N+1) (arcTest (g n)) (q n) :=
      funext fun n => (key (N+1) _ (hgm n) C hC (hgb n) _ _ (hqQ n) (hpq.goods n)).symm
    rw [← eP, eQ]
    have hcP : Tendsto (fun n => (Q n).1) atTop (𝓝 P.1) := by
      have e1 : (fun n => (Q n).1) = fun n => (q n).1 :=
        funext fun n => (hqQ n).chart.symm
      rw [e1, ← hpP.chart]
      exact hpq.charts
    have hppast : p.2.2.2 = P.2.2.2 := by rw [hpP.rest]
    have hqpast : ∀ n, (q n).2.2.2 = (Q n).2.2.2 := fun n => by rw [(hqQ n).rest]
    have hTP : Tendsto (fun n => (Q n).2.2.2) atTop (𝓝 P.2.2.2) := by
      rw [← hppast]
      exact hpq.pasts.congr hqpast
    obtain ⟨hready, -, -⟩ := side_pass_cases hk hpq.good hpq.goods hpq.moving
    by_cases hr : p.2.1.ready
    · have hrP : P.2.1.ready := hpP.1.ready_iff.1 hr
      have hqr : ∀ n, (q n).2.1.ready := fun n => (hready n).2 hr
      have hrQ : ∀ n, (Q n).2.1.ready := fun n => (hqQ n).1.ready_iff.1 (hqr n)
      obtain ⟨repL, repR, hxL, hxR, hL, hR⟩ := exists_reps hpP.1 hpP.2.1
      choose repLq repRq hxLq hxRq hLq hRq using fun n => exists_reps (hqQ n).1 (hqQ n).2.1
      set ms : Stage → Stage := mergeStage repL repR with hms
      set mq : ℕ → Stage → Stage := fun n => mergeStage (repLq n) (repRq n) with hmq
      have hsl := stageLaw_mergeStage hk hpP.1 hpq.good hr repL repR hxL hxR
      have hslq := fun n => stageLaw_mergeStage hk (hqQ n).1 (hpq.goods n) (hqr n) (repLq n)
        (repRq n) (hxLq n) (hxRq n)
      have hPp : ∀ᵐ a ∂stageLaw k p.2.1, FireOK k s p.2.1 a ∧ 0 < a.life ∧
          (FireOK k s P.2.1 (ms a) ∧ Source8 k s u P (ms a) ∧
            (a.life ≠ ⊤ → Realized k s u (afterFire P (ms a)))) := by
        have h0 := FireRealized hk hF.good hF.real hrP
        rw [hsl.2] at h0
        filter_upwards [(FireLaw hk hpq.good hr).2, N6_2Assembly.ae_life_pos hk hr,
          ae_of_ae_map hsl.1 h0] with a h1 h2 h3
        exact ⟨h1, h2, h3.1, h3.2.2.1, h3.2.2.2⟩
      have hQp : ∀ n, ∀ᵐ a ∂stageLaw k (q n).2.1, FireOK k s (q n).2.1 a ∧ 0 < a.life ∧
          (FireOK k s (Q n).2.1 (mq n a) ∧ Source8 k s (v n) (Q n) (mq n a) ∧
            (a.life ≠ ⊤ → Realized k s (v n) (afterFire (Q n) (mq n a)))) := by
        intro n
        have h0 := FireRealized hk (hF.goods n) (hF.reals n) (hrQ n)
        rw [(hslq n).2] at h0
        filter_upwards [(FireLaw hk (hpq.goods n) (hqr n)).2, N6_2Assembly.ae_life_pos hk (hqr n),
          ae_of_ae_map (hslq n).1 h0] with a h1 h2 h3
        exact ⟨h1, h2, h3.1, h3.2.2.1, h3.2.2.2⟩
      refine side_LiftFire hk hpq hr N (hmeas f hfm) (fun n => hmeas _ (hgm n)) hC
        (hbd f C hfb) (fun n => hbd _ C (hgb n)) hPp hQp ?_
      intro a ha m hm b hb' ε he hal
      obtain ⟨haf, hapos, haP, haS, haR⟩ := ha
      have h' := side_travelSub hpq hm
      have hpref : SideRefine s (afterFire p a) (afterFire P (ms a)) :=
        refine_fire hpP repL repR hxL hxR hL hR haf
      have hqref : ∀ j, SideRefine s (afterFire (q (m j)) (b j))
          (afterFire (Q (m j)) (mq (m j) (b j))) := fun j =>
        refine_fire (hqQ (m j)) (repLq _) (repRq _) (hxLq _) (hxRq _) (hLq _) (hRq _) (hb' j).1
      obtain ⟨B, hB, hBP⟩ := FireJoin haP haS
      have hD := fun j => FireJoin (hb' j).2.2.1 (hb' j).2.2.2.1
      choose D hD hDP using hD
      have hsync : SyncPre s u (fun j => v (m j)) (afterFire P (ms a)).2.2.2
          (fun j => (afterFire (Q (m j)) (mq (m j) (b j))).2.2.2) := by
        rw [hB, funext hD]
        exact syncPre_append (syncPre_sub hF.sync hm) (hTP.comp hm) hBP hDP
      obtain ⟨hpast, hdone, hdones⟩ := side_FirePieces h' haf (fun j => (hb' j).1) he hal
      have hpast' : Tendsto (fun j => (afterFire (Q (m j)) (mq (m j) (b j))).2.2.2) atTop
          (𝓝 (afterFire P (ms a)).2.2.2) := by
        rw [show (afterFire P (ms a)).2.2.2 = (afterFire p a).2.2.2 from
          (by rw [hpref.rest])]
        exact hpast.congr fun j => by rw [(hqref j).rest]
      by_cases ht : a.life = ⊤
      · have htb : ∀ j, (b j).life = ⊤ := by
          intro j
          have h1 := (hdones j).2 ht
          by_contra hne
          simp [afterFire, hne] at h1
        have dP : (afterFire p a).2.2.1 = true := hdone.2 ht
        have eqP : (afterFire P (ms a)).2.2.1 = true := by
          rw [← show (afterFire p a).2.2.1 = (afterFire P (ms a)).2.2.1 by rw [hpref.rest]]
          exact dP
        have eqQ : ∀ j, (afterFire (Q (m j)) (mq (m j) (b j))).2.2.1 = true := by
          intro j
          rw [← show (afterFire (q (m j)) (b j)).2.2.1 =
            (afterFire (Q (m j)) (mq (m j) (b j))).2.2.1 by rw [(hqref j).rest]]
          exact (hdones j).2 ht
        have pgood : PassWordOK k s (afterFire p a).2.1 := by
          have e : (afterFire p a).2.1 = p.2.1 := by simp [afterFire, ht]
          rw [e]
          exact hpq.good
        have qgood : ∀ j, PassWordOK k s (afterFire (q (m j)) (b j)).2.1 := by
          intro j
          have e : (afterFire (q (m j)) (b j)).2.1 = (q (m j)).2.1 := by simp [afterFire, htb j]
          rw [e]
          exact hpq.goods _
        rw [key N f hfm C hC hfb _ _ hpref pgood, done N f hfm C hC hfb _ eqP]
        have e : (fun j => passValue k s N (arcTest (g (m j))) (afterFire (q (m j)) (b j))) =
            fun j => g (m j) (afterFire (Q (m j)) (mq (m j) (b j))).2.2.2 := by
          funext j
          rw [key N _ (hgm _) C hC (hgb _) _ _ (hqref j) (qgood j),
            done N _ (hgm _) C hC (hgb _) _ (eqQ j)]
        rw [e]
        have hA := TopAffine hk hu haS hrP haP (show (ms a).life = ⊤ from ht)
        have hAq := fun j => TopAffine hk (hv (m j)) (hb' j).2.2.2.1 (hrQ (m j))
          (hb' j).2.2.1 (show (mq (m j) (b j)).life = ⊤ from htb j)
        obtain ⟨d, hd1, hsc, -, -⟩ := ScaleSequence haf (fun j => (hb' j).1) he hal
        have hsa := fun j => ScaleAffine (IGBlueprint.Lib.N8_2CodeCont.continuous_foldChart (Q (m j)).1) hA.1 (hAq j).1
          (NNReal.coe_pos.2 (hsc j).pos) (ScalePath (hsc j) haf.1).2.2.1 (hAq j).2.2
        have hU := ScaledUniform hA.1 (hcP.comp hm) hd1 (fun j => NNReal.coe_pos.2 (hsc j).pos)
        exact Hend m hm _ _ hA.2.1 (fun j => (hAq j).2.1) hsync
          (NormalLimit (free _ _ hA.2.1) (fun j => free _ _ (hAq j).2.1) hA.2.2 hsa hU) hpast'
      · obtain ⟨M, hM⟩ := side_FiniteTravel hk h' haf (fun j => (hb' j).1) hapos ht he hal
        have htb : ∀ j, (b j).life ≠ ⊤ := fun j hj =>
          ht (hdone.1 (by
            have h1 : (afterFire (q (m j)) (b j)).2.2.1 = true := by simp [afterFire, hj]
            exact hdone.2 ((hdones j).1 h1)))
        have hsh : Tendsto (fun j : ℕ => m (j+M)) atTop atTop :=
          hm.comp (tendsto_add_atTop_nat M)
        have hF' : Follow k s u (fun j => v (m (j+M))) (afterFire P (ms a))
            (fun j => afterFire (Q (m (j+M))) (mq (m (j+M)) (b (j+M)))) :=
          { real := haR ht
            reals := fun j => (hb' (j+M)).2.2.2.2 (htb _)
            good := hpref.1.passWordOK hM.good
            goods := fun j => (hqref (j+M)).1.passWordOK (hM.goods j)
            rep := ⟨_, _, hM, hpref, fun j => hqref (j+M)⟩
            sync := syncPre_sub hsync (tendsto_add_atTop_nat M) }
        have hcount : sepSiteCount s (afterFire P (ms a)).2.1 < N := by
          have htP : (ms a).life ≠ ⊤ := ht
          have e : (afterFire P (ms a)).2.1 =
              (ms a).reword P.2.1 (ms a).life.toNNReal := by
            unfold afterFire
            rw [if_neg htP, N42_1WordReads.rewordC_eq haP.2.2.2.2.2.2.2.2]
          have h1 := (haP.2.2.2.2.2.2.1 _ (ENNReal.coe_toNNReal htP)).2.1
          rw [e]
          omega
        have hlim := IH (fun j => v (m (j+M))) (fun j => g (m (j+M))) f (fun j => hv _) hfm
          (fun j => hgm _) C hC hfb (fun j => hgb _) (endLimit_sub Hend hsh) _ _ hF' hcount
        rw [← key N f hfm C hC hfb _ _ hpref hM.good] at hlim
        refine (tendsto_add_atTop_iff_nat
          (f := fun j => passValue k s N (arcTest (g (m j))) (afterFire (q (m j)) (b j))) M).1 ?_
        exact hlim.congr fun j =>
          (key N _ (hgm _) C hC (hgb _) _ _ (hqref (j+M)) (hM.goods j)).symm
    · have hrP : ¬P.2.1.ready := fun h => hr (hpP.1.ready_iff.2 h)
      have hqr : ∀ n, ¬(q n).2.1.ready := fun n h => hr ((hready n).1 h)
      have hrQ : ∀ n, ¬(Q n).2.1.ready := fun n h => hqr n ((hqQ n).1.ready_iff.2 h)
      refine side_LiftWalk hk hpq hr N (hmeas f hfm) (fun n => hmeas _ (hgm n)) hC
        (hbd f C hfb) (fun n => hbd _ C (hgb n)) ?_
      obtain ⟨B, hB, hBP⟩ := WalkJoin hk hF.good hF.real
      have hD := fun n => WalkJoin hk (hF.goods n) (hF.reals n)
      choose D hD hDP using hD
      have hx : ∀ n, (Q n).2.1.cum s 0 = P.2.1.cum s 0 := fun n => by
        rw [← (hqQ n).1.cum_eq, ← hpP.1.cum_eq]
        exact side_cum_zero hpq.moving n
      have hsync : SyncPre s u v (afterWalk k s P).2.2.2
          (fun n => (afterWalk k s (Q n)).2.2.2) := by
        rw [hB, funext hD]
        refine syncPre_append hF.sync hTP hBP (fun n => ?_)
        rw [← hx n]
        exact hDP n
      by_cases he : p.2.1.sites s ∩ s.ray = ∅
      · obtain ⟨hdone, hdones, hpast⟩ := side_WalkRay hpq hk hr he
        have hsP : P.2.1.sites s = p.2.1.sites s := by
          unfold Word.sites
          rw [hpP.2.1]
        have heP : P.2.1.sites s ∩ s.ray = ∅ := by rw [hsP]; exact he
        have heQ : ∀ n, (Q n).2.1.sites s ∩ s.ray = ∅ := by
          intro n
          have hsQ : (Q n).2.1.sites s = (q n).2.1.sites s := by
            unfold Word.sites
            rw [(hqQ n).2.1]
          rw [hsQ]
          exact ((side_pass_cases hk hpq.good hpq.goods hpq.moving).2.1 n).2 he
        have dP : (afterWalk k s P).2.2.1 = true := by
          rw [← show (afterWalk k s p).2.2.1 = (afterWalk k s P).2.2.1 by
            rw [(walk_refine hpP).2.1]]
          exact hdone
        have dQ : ∀ n, (afterWalk k s (Q n)).2.2.1 = true := fun n => by
          rw [← show (afterWalk k s (q n)).2.2.1 = (afterWalk k s (Q n)).2.2.1 by
            rw [(walk_refine (hqQ n)).2.1]]
          exact hdones n
        have pgood : PassWordOK k s (afterWalk k s p).2.1 := by
          have e : (afterWalk k s p).2.1 = p.2.1 := by simp [afterWalk, he]
          rw [e]
          exact hpq.good
        have qgood : ∀ n, PassWordOK k s (afterWalk k s (q n)).2.1 := by
          intro n
          have hen := ((side_pass_cases hk hpq.good hpq.goods hpq.moving).2.1 n).2 he
          have e : (afterWalk k s (q n)).2.1 = (q n).2.1 := by simp [afterWalk, hen]
          rw [e]
          exact hpq.goods n
        have href : ∀ c C' : CodedCursor, SideRefine s c C' → c.2.1.sites s ∩ s.ray = ∅ →
            SideRefine s (afterWalk k s c) (afterWalk k s C') := by
          intro c C' hc hce
          have hsc : C'.2.1.sites s = c.2.1.sites s := by
            unfold Word.sites
            rw [hc.2.1]
          have hCe : C'.2.1.sites s ∩ s.ray = ∅ := by rw [hsc]; exact hce
          have e1 : (afterWalk k s c).2.1 = c.2.1 := by simp [afterWalk, hce]
          have e2 : (afterWalk k s C').2.1 = C'.2.1 := by simp [afterWalk, hCe]
          refine ⟨?_, ?_, ?_⟩
          · rw [e1, e2]; exact hc.1
          · rw [e1, e2]; exact hc.2.1
          · exact Prod.ext (walk_refine hc).1 (Prod.ext rfl (walk_refine hc).2.1)
        have hen : ∀ n, (q n).2.1.sites s ∩ s.ray = ∅ := fun n =>
          ((side_pass_cases hk hpq.good hpq.goods hpq.moving).2.1 n).2 he
        rw [key N f hfm C hC hfb _ _ (href _ _ hpP he) pgood, done N f hfm C hC hfb _ dP]
        have e : (fun n => passValue k s N (arcTest (g n)) (afterWalk k s (q n))) =
            fun n => g n (afterWalk k s (Q n)).2.2.2 := by
          funext n
          rw [key N _ (hgm _) C hC (hgb _) _ _ (href _ _ (hqQ n) (hen n)) (qgood n),
            done N _ (hgm _) C hC (hgb _) _ (dQ n)]
        rw [e]
        have hA := RayAffine hk hu hF.good hF.real hrP heP
        have hAq := fun n => RayAffine hk (hv n) (hF.goods n) (hF.reals n) (hrQ n) (heQ n)
        have hpast' : Tendsto (fun n => (afterWalk k s (Q n)).2.2.2) atTop
            (𝓝 (afterWalk k s P).2.2.2) := by
          rw [← show (afterWalk k s p).2.2.2 = (afterWalk k s P).2.2.2 by
            rw [(walk_refine hpP).2.1]]
          exact hpast.congr fun n => by rw [(walk_refine (hqQ n)).2.1]
        exact Hend id tendsto_id _ _ hA.1 (fun n => (hAq n).1) hsync
          (NormalLimit (free _ _ hA.1) (fun n => free _ _ (hAq n).1) hA.2 (fun n => (hAq n).2)
            (FoldUniform hcP)) hpast'
      · have hne : (p.2.1.sites s ∩ s.ray).Nonempty := Set.nonempty_iff_ne_empty.2 he
        obtain ⟨M, p', q', h', hp, hq⟩ := side_walkLine hpq hk hr hne
        have ep : afterWalk k s p = afterWalk k s P := (walk_refine hpP).2.2 hne
        have hneq : ∀ n, ((q n).2.1.sites s ∩ s.ray).Nonempty := fun n =>
          Set.nonempty_iff_ne_empty.2 fun e =>
            he (((side_pass_cases hk hpq.good hpq.goods hpq.moving).2.1 n).1 e)
        have eq' : ∀ n, afterWalk k s (q n) = afterWalk k s (Q n) := fun n =>
          (walk_refine (hqQ n)).2.2 (hneq n)
        have hneP : (P.2.1.sites s ∩ s.ray).Nonempty := by
          have hsP : P.2.1.sites s = p.2.1.sites s := by
            unfold Word.sites
            rw [hpP.2.1]
          rw [hsP]; exact hne
        have hneQ : ∀ n, ((Q n).2.1.sites s ∩ s.ray).Nonempty := fun n => by
          have hsQ : (Q n).2.1.sites s = (q n).2.1.sites s := by
            unfold Word.sites
            rw [(hqQ n).2.1]
          rw [hsQ]; exact hneq n
        rw [ep] at hp
        have hq' : ∀ n, SideRefine s (q' n) (afterWalk k s (Q (n+M))) := fun n => by
          rw [← eq']; exact hq n
        have hsh : Tendsto (fun n : ℕ => n+M) atTop atTop := tendsto_add_atTop_nat M
        have hF' : Follow k s u (fun n => v (n+M)) (afterWalk k s P)
            (fun n => afterWalk k s (Q (n+M))) :=
          { real := WalkRealized hk hF.good hF.real hrP hneP
            reals := fun n => WalkRealized hk (hF.goods _) (hF.reals _) (hrQ _) (hneQ _)
            good := hp.1.passWordOK h'.good
            goods := fun n => (hq' n).1.passWordOK (h'.goods n)
            rep := ⟨p', q', h', hp, hq'⟩
            sync := syncPre_sub hsync hsh }
        have hcount : sepSiteCount s (afterWalk k s P).2.1 < N := by
          have e : (afterWalk k s P).2.1 = P.2.1.atNewRoot k (connectX s P.2.1) := by
            unfold afterWalk
            rw [if_neg hneP.ne_empty]
            exact N42_1UpdateExact.root_eq hF.good.1 k _
          have h1 : sepSiteCount s (P.2.1.atNewRoot k (connectX s P.2.1)) <
              sepSiteCount s P.2.1 := (connect_ok hk hF.good hrP hneP).2
          rw [e]
          omega
        have hlim := IH (fun n => v (n+M)) (fun n => g (n+M)) f (fun n => hv _) hfm
          (fun n => hgm _) C hC hfb (fun n => hgb _) (endLimit_sub Hend hsh) _ _ hF' hcount
        rw [ep]
        refine (tendsto_add_atTop_iff_nat
          (f := fun n => passValue k s N (arcTest (g n)) (afterWalk k s (q n))) M).1 ?_
        exact hlim.congr fun n => by rw [eq']

end IGBlueprint.Lib.N8_4
