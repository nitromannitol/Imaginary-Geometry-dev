import IGBlueprint.Lib.N47_4FinVRch
import IGBlueprint.Lib.N47_4FinWhd
import IGBlueprint.Lib.N47_3FinCon
import IGBlueprint.Lib.N47_3FinCnt

/-!
# Node 47.4, `DenseStep`

`prog_point`: a program with interior stops reaches its tests, and its path contains the path up to the last test. **`denseStep : DenseStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N47_2Fin (runOf dual_flowing placeStep atStage_append slit_ae)
open IGBlueprint.Lib.N47_2Fin.Pie (root place_eq)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {d : Candidate} {θ : ℝ} {i : HitName} {j : List (angs × ℕ) × angs}

theorem cns_letters : (cns θ i j).letters = θ :: (prg j.1 j.2).letters := rfl

theorem cns_rational (hθ : θ ∈ rationalAngles) : (cns θ i j).rational := by
  refine ⟨by rw [cns_letters]; exact List.cons_ne_nil _ _, fun x hx => ?_⟩
  rw [cns_letters, prg_letters] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hθ
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact a.1.2
  · rw [List.mem_singleton.1 hx]; exact j.2.2

theorem cns_avoids {z : Sph} (hz : (⟨[(θ, i)], none⟩ : HitProgram).avoids D z) : (cns θ i j).avoids D z := by
  intro a l h
  obtain ⟨rfl, -⟩ := List.cons.inj h
  exact hz _ [] rfl

theorem cns_case (hc : Case D K w u ⟨[(θ, i)], none⟩) (hθ : θ ∈ rationalAngles) : Case D K w u (cns θ i j) :=
  ⟨hc.hK, hc.hw, hc.hu, hc.hd, cns_avoids hc.hp.1, Or.inl ⟨(cns_rational hθ).1, fun x hx => ((cns_rational hθ).2 x hx).1⟩⟩

theorem cns_aim {m : ℕ} (hm : m < (cns θ i j).tests.length) : (cns θ i j).aim D m = pt '' D.tests (cns θ i j).tests[m].2 := by
  unfold HitProgram.aim
  rw [List.getElem?_eq_getElem hm]

theorem cns_length : (cns θ i j).tests.length = j.1.length + 1 := by
  show ((θ, i) :: (prg j.1 j.2).tests).length = _
  rw [List.length_cons]
  unfold prg
  rw [List.length_map]

/-- **One program with interior stops.** -/
theorem prog_point (hc : Case D K w u ⟨[(θ, i)], none⟩) (hθ : θ ∈ rationalAngles) (hd : d.valid K w) (hF : Fine K w u (cns θ i j) D d g) {C : Set Sample}
    {b : Steps} {ω : HField} (h : Prg (dual K) C b (root d) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) ω) {N : ℕ}
    (hN : Fst (dual K) ((d.slit K w g).stepMean (dual K)) θ i D (d.place u) (d.slit K w g).log (d.slit K w g).state.h N)
    (hj : ∀ m < j.1.length, (Outward.atStage (dual K) ((d.slit K w g).stepMean (dual K)) (PC θ i j.1 j.2 D (d.place u) (d.slit K w g).log)
      (d.slit K w g).state.h (N + m + 1)).insideTip) (ht : d.tip K w u g ∉ pt '' D.tests i) :
    reached D ((cns θ i j).path D K w u g d) (cns θ i j).tests ∧
      ∀ z ∈ (Outward.atStage (dual K) ((d.slit K w g).stepMean (dual K)) (PC θ i j.1 j.2 D (d.place u) (d.slit K w g).log)
        (d.slit K w g).state.h (N + j.1.length)).state.past.trace, d.chart K w u g z ∈ ((cns θ i j).path D K w u g d).trace := by
  have hcp : Case D K w u (cns θ i j) := cns_case hc hθ
  obtain ⟨hPc, -, -, -⟩ := placeStep d u hc.hu hd.1 hd.2.1
  have hA := aimed_of (p := cns θ i j) (D := D) hPc (fun q => congrFun (place_eq u hd.1 hd.2.1) q) hF.mv h
  obtain ⟨M, hM, hpath⟩ := disc_path hcp hd hF h
  have hv : after (PV (cns θ i j) D d u) (d.slit K w g).log = PC θ i j.1 j.2 D (d.place u) (d.slit K w g).log := cns_plan j
  have hlen : (after (PV (cns θ i j) D d u) (d.slit K w g).log).length = j.1.length + 2 := by rw [hv, List.length_cons, pl_length]
  have hfin : (runOf (dual K) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) M).state.past.finish = pole :=
    (h.st M).dead (hM.elim id fun h3 => complete_done (planOf_complete rfl _) _ h3)
  have hap : ∀ n ≤ N, runOf (dual K) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) n =
      Outward.atStage (dual K) ((d.slit K w g).stepMean (dual K)) [fst₁ θ i D (d.place u) (d.slit K w g).log] (d.slit K w g).state.h n := fun n hn => by
    unfold runOf
    rw [hv]
    exact atStage_append (u := [fst₁ θ i D (d.place u) (d.slit K w g).log]) (v := PL j.1 j.2 D (d.place u) (d.slit K w g).log) _ n
      fun m hm => hN.1 m (hm.trans_le hn)
  have h0 : ∀ n < N, (runOf (dual K) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) n).index = 0 ∧
      (runOf (dual K) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) n).state.done = false := fun n hn => by
    rw [hap n hn.le]
    have h1 := hN.1 n hn
    unfold Outward.ended at h1
    push Not at h1
    exact ⟨by have := h1.2; rw [List.length_singleton] at this; omega, by simpa using h1.1⟩
  have hi : (runOf (dual K) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) N).index = 1 := by rw [hap N le_rfl]; exact hN.2.2
  have h1 : ∀ m ≤ j.1.length, (runOf (dual K) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) (N + m)).insideTip := fun m hm => by
    rcases m with _ | m
    · rw [Nat.add_zero, hap N le_rfl]; exact hN.2.1
    · unfold runOf; rw [hv]; exact hj m hm
  have hnt : (runOf (dual K) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) M).state.past.Nontrivial :=
    ⟨pt 0, (h.st M).tame.start ▸ N7_3Fin.start_mem _, pole, hfin ▸ N7_3Fin.finish_mem _, OnePoint.coe_ne_infty _⟩
  obtain ⟨T, hL, hT⟩ := h.legs hA hM hnt
  have ha : emb (root d) (d.slit K w g) (pt 0) ∉ {q | roundOut u q ∈ (cns θ i j).aim D 0} := by
    intro h2
    refine ht ?_
    have h3 : roundOut u (emb (root d) (d.slit K w g) (pt 0)) = d.tip K w u g := by
      show (roundOut u ∘ translate ((root d : ℝ) : ℂ)) ((d.slit K w g).state.chart (pt 0)) = d.place u _
      rw [← place_eq u hd.1 hd.2.1, hF.geo.tip]
    rw [← h3]
    exact h2
  obtain ⟨t1, t2, t3⟩ := strict_times h hlen hM hfin h0 hi h1 hL hT ha
  have hsub := h.way_sub M
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen ((roundOut_cont hc.hu).mono hsub) ((roundOut_inj hc.hu).mono hsub)
  have hTI : ∀ n, T n ∈ unitInterval := fun n => ⟨hL.nonneg n, hL.le_one n⟩
  have hl := cns_length (θ := θ) (i := i) (j := j)
  constructor
  · rw [hpath]
    have hZ : ((hpth (dual K) (root d) (PV (cns θ i j) D d u) (d.slit K w g) M).map (roundOut u)).Simple := hσ.simple.2 hL.simple
    have key := reached_of_times (D := D) hZ (cns θ i j).tests (fun n => σ (T n)) (by rw [hL.zero, hσ.zero])
      (fun n hn => by
        have := hσ.mono (hTI n) ⟨zero_le_one, le_rfl⟩ (t1 n (by omega))
        rwa [hσ.one] at this)
      (fun n hn => hσ.mono (hTI n) (hTI (n + 1)) (t2 n (by omega)).1)
      (fun n hn => by
        refine ⟨?_, fun t ht' => ?_⟩
        · rw [← cns_aim hn, hσ.run _ (hTI (n + 1))]
          exact (t2 n (by omega)).2
        · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (hL.mono (Nat.le_succ n)) hσ.cont.continuousOn ⟨ht'.1, ht'.2.le⟩
          have hsI : s ∈ unitInterval := ⟨(hL.nonneg n).trans hs.1, hs.2.trans (hL.le_one _)⟩
          have hs' : s < T (n + 1) := hs.2.lt_of_ne fun e => ht'.2.ne (by rw [e])
          rw [← cns_aim hn, hσ.run s hsI]
          exact hL.miss n (by omega) s ⟨hs.1, hs'⟩)
    simp only [hL.zero, hσ.zero] at key
    rwa [N1_1.part_zero_one] at key
  · intro z hz
    have hz' : z ∈ (runOf (dual K) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) (N + j.1.length)).state.past.trace := by
      unfold runOf; rw [hv]; exact hz
    have h2 := N49_3Fin.trace_prefix (run_pre h.hk h.path t3) hz'
    rw [hpath, N19_2.trace_map_eq hsub (roundOut_cont hc.hu)]
    refine ⟨emb (root d) (d.slit K w g) z, by rw [(h.way_facts M).2.2]; exact mem_image_of_mem _ h2, ?_⟩
    show (roundOut u ∘ translate ((root d : ℝ) : ℂ)) ((d.slit K w g).state.chart z) = d.place u _
    rw [← place_eq u hd.1 hd.2.1]

theorem index_le {k : ℝ} {b : Steps} {v : BoundaryPlan} {h : HField} (n : ℕ) : (Outward.atStage k b v h n).index ≤ v.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [atStage_succ]
    by_cases he : (Outward.atStage k b v h n).ended v
    · rw [step_ended he]; exact ih
    · exact index_step.2.trans (Nat.succ_le_of_lt (index_lt he))

/-- **`DenseStep`.** -/
theorem denseStep : DenseStep := by
  intro _ D K w u θ i d hc hθ hd
  have hK : 4 < K := by linarith [hc.hK]
  obtain ⟨hPc, hPi, hPb, -⟩ := placeStep d u hc.hu hd.1 hd.2.1
  have : Countable angs := angs_countable.to_subtype
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded (dual_flowing hK).1
  have a2 : ∀ᵐ g ∂w.field K, ∀ j : List (angs × ℕ) × angs, d.available K w g → Fine K w u (cns θ i j) D d g ∧
      Prg (dual K) C (N59_1Fin.clean (w.outerSteps K)) (root d) (after (PV (cns θ i j) D d u) (d.slit K w g).log) (d.slit K w g) (centeredOut (dual K) g) :=
    ae_all_iff.2 fun j => by
      have hcp : Case D K w u (cns θ i j) := cns_case hc hθ
      filter_upwards [ae_fine hcp hd, ae_prg hK hC hc.hw hd (PV_valid hcp hd) (PV_angles hcp)] with g h1 h2 ha using ⟨h1 ha, h2 ha⟩
  filter_upwards [ae_fine hc hd, a2, slit_ae hK hc.hw hd (slit_cont (i := i) (D := D) hK hc.hw hd hθ hPc hPi hPb.mapsTo)] with g h1 h2 h3 ha
  have hF := h1 ha
  intro b F hin hused ht
  have hne : {n | (headProg θ i).ended ((headProg θ i).atStep D (d.chart K w u g) (dual K) (d.slit K w g) n)}.Nonempty := fine_ends hF hK hc hd
  set N := sInf {n | (headProg θ i).ended ((headProg θ i).atStep D (d.chart K w u g) (dual K) (d.slit K w g) n)} with hNd
  have hv : after (PV (headProg θ i) D d u) (d.slit K w g).log = [fst₁ θ i D (d.place u) (d.slit K w g).log] := planOf_one
  have heq : ∀ n, (headProg θ i).atStep D (d.chart K w u g) (dual K) (d.slit K w g) n =
      Outward.atStage (dual K) ((d.slit K w g).stepMean (dual K)) [fst₁ θ i D (d.place u) (d.slit K w g).log] (d.slit K w g).state.h n := fun n => by
    rw [hF.eq hc.hu hd n]; unfold runOf; rw [hv]
  have hb : b = Outward.atStage (dual K) ((d.slit K w g).stepMean (dual K)) [fst₁ θ i D (d.place u) (d.slit K w g).log] (d.slit K w g).state.h N :=
    (outcome_at (Nat.sInf_mem hne)).trans (heq N)
  have hst := hF.path.st N
  rw [hv, ← hb] at hst
  have hl : b.state.done = false := live_of_inside hst hin
  have hFst : Fst (dual K) ((d.slit K w g).stepMean (dual K)) θ i D (d.place u) (d.slit K w g).log (d.slit K w g).state.h N := by
    refine ⟨fun m hm he => ?_, hb ▸ hin, ?_⟩
    · refine Nat.notMem_of_lt_sInf hm ?_
      show (headProg θ i).ended _
      rw [ended_iff (D := D) (d := d) (u := u) _ (d.slit K w g).log, hv, heq]; exact he
    · have h4 : (headProg θ i).ended b := by
        have h5 := Nat.sInf_mem hne
        have h6 : b = (headProg θ i).atStep D (d.chart K w u g) (dual K) (d.slit K w g) N := outcome_at h5
        rw [h6]; exact h5
      have h5 : 1 ≤ b.index := h4.resolve_left (by rw [hl]; exact Bool.noConfusion)
      have h6 : b.index ≤ 1 := by rw [hb]; exact index_le N
      rw [← hb]; exact le_antisymm h6 h5
  have h3' : Cont K ((d.slit K w g).stepMean (dual K)) θ i D (d.place u) (d.slit K w g).log (d.slit K w g).state.h N := h3 hF.live N hFst
  obtain ⟨c1, c2⟩ := h3'
  rw [← hb] at c1 c2
  have hgeo := hF.geo
  have hgb := (hst.live hl).1.geo
  have hFc : ContinuousOn F (closure half) := hPc.comp hgeo.cont hgeo.maps
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hexm := N17_2Raw.mapsTo_exchange
  have hsub : goodC (dual K) ((d.slit K w g).stepMean (dual K)) θ i D (d.place u) (d.slit K w g).log (d.slit K w g).state.h N ⊆ closure half := by
    rintro z ⟨j, -, hz⟩
    have h5 := ((h2 j ha).1.path.st (N + j.1.length)).tame.sub
    rw [show after (PV (cns θ i j) D d u) (d.slit K w g).log = PC θ i j.1 j.2 D (d.place u) (d.slit K w g).log from cns_plan j] at h5
    exact h5 hz
  rw [N19_2.trace_map_eq c1 (hgb.cont.comp hex hexm)] at c2
  rw [N19_2.trace_map_eq c1 (hFc.comp (hgb.cont.comp hex hexm) (hgb.maps.comp hexm)), image_comp F]
  refine (image_mono c2).trans (((hFc.mono (closure_minimal hsub isClosed_closure)).image_closure).trans (closure_mono ?_))
  rintro _ ⟨z, ⟨j, hj, hz⟩, rfl⟩
  obtain ⟨r1, r2⟩ := prog_point hc hθ hd (h2 j ha).1 (h2 j ha).2 hFst hj ht
  exact mem_iUnion₂.2 ⟨cns θ i j, ⟨⟨cns_rational hθ, rfl, cns_avoids hc.hp.1⟩, rfl⟩, mem_iUnion.2 ⟨r1, r2 z hz⟩⟩

end IGBlueprint.Lib.N47_4Fin
