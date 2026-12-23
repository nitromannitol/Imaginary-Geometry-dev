import IGBlueprint.Lib.N47_3FinPol
import IGBlueprint.Lib.N47_3FinDefs
import IGBlueprint.Lib.N47_2FinPas
import IGBlueprint.Lib.N8_2FinJn

/-!
# Node 47.3, `RetainStep`

**`retainStep : RetainStep`**. The program of a candidate is the run of its plan at the tip of the slit (`cand_eq`), so node 42.1 gives the end and
the simple path, `run_offV` the heights and the simple union with the slit, and `cand_miss` the avoidance of the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N7_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel in
theorem robT_empty (G : HP → Sph) (X : ℝ≥0 → ℂ) : robT ∅ G X = ⊤ := by
  unfold robT
  have : {t | HitBy ∅ G X t} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨-, h⟩
    obtain ⟨q, -, -, k, -, h1⟩ := h 0
    rw [Metric.thickening_empty] at h1; exact h1
  rw [this, image_empty, sInf_empty]

variable {D : HitBook} {F : SphereMap} {p : HitProgram}

theorem planOf_extreme (s : Side) : planOf (HitProgram.extreme s) D F = [foreverTurn s.θ s] := by
  show [hitTurn F ((HitProgram.extreme s).aim D 0) (s.θ + π - π)] = _
  have h1 : (HitProgram.extreme s).aim D 0 = ∅ := rfl
  rw [h1, add_sub_cancel_right]
  unfold hitTurn foreverTurn
  simp only [robT_empty]
  congr 1
  cases s <;> simp [Side.θ, Side.sign] <;> linarith [Real.pi_pos]

theorem after_forever (θ : ℝ) (s : Side) (l : WordLog) : after [foreverTurn θ s] l = [foreverTurn θ s] := rfl

theorem planOf_complete (hl : p.last.isSome) (l : WordLog) : (after (planOf p D F) l).complete := by
  obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 hl
  have hle : p.letters = p.tests.map Prod.fst ++ [θ] := by unfold HitProgram.letters; rw [hθ]; rfl
  have hlen : p.letters.length = p.tests.length + 1 := by rw [hle]; simp
  have ha : p.aim D p.tests.length = ∅ := by unfold HitProgram.aim; rw [List.getElem?_eq_none le_rfl]
  have h1 := planOf_get (D := D) (F := F) (p := p) (j := p.tests.length) (by omega)
  refine ⟨shiftT l (hitTurn F (p.aim D p.tests.length) (p.letters[p.tests.length]?.getD 0 - π)), ?_, ?_, ?_⟩
  · rw [List.getLast?_eq_getElem?, after_length, planOf_length, hlen, Nat.add_sub_cancel, after_get, h1]; rfl
  · intro r a; show robT _ _ _ = ⊤; rw [ha, robT_empty]
  · intro r a; show robT _ _ _ = ⊤; rw [ha, robT_empty]

variable {K : ℝ} {w : Word} {d : Candidate} {u : ℂ} {g : HField}

/-- The good samples of a candidate for a program. -/
structure Fine (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (D : HitBook) (d : Candidate) (g : HField) : Prop where
  st : St (dual K) (cb d K w) (d.plan ++ PV p D d u) (d.slit K w g)
  live : (d.slit K w g).state.done = false
  mv : ∀ z : HP, pt (mv (d.slit K w g).log z) = (d.slit K w g).state.chart (pt z)
  path : N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g).state.h
  tip : (d.slit K w g).state.past.finish ∈ half

theorem PV_valid (hc : Case D K w u p) (hd : d.valid K w) : (PV p D d u).valid := planOf_valid (place_half hc.hu hd) hc.hp

theorem PV_angles (hc : Case D K w u p) : ∀ i ∈ PV p D d u, |i.θ| ≤ π / 2 := planOf_angles hc.hp

theorem ae_fine (hc : Case D K w u p) (hd : d.valid K w) : ∀ᵐ g ∂w.field K, d.available K w g → Fine K w u p D d g := by
  filter_upwards [cand_path (by linarith [hc.hK]) hc.hw hd (PV_valid hc hd) (PV_angles hc)] with g ⟨h1, h2⟩ ha
  exact ⟨h1, (h2 ha).1, (h2 ha).2.1, (h2 ha).2.2, ha.1⟩

namespace Fine

variable (hF : Fine K w u p D d g)
include hF

theorem geo : Geo (d.slit K w g).state.chart (d.slit K w g).state.past := (hF.st.live hF.live).1.geo

/-- The data at the tip for the turns of the program. -/
theorem fit : Fit (dual K) (cb d K w) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g).state.chart (d.slit K w g).state.past
    (d.slit K w g).state.w (d.slit K w g).state.last :=
  fit_after.2 (fit_mono (hF.st.live hF.live).1 fun _ hi => List.mem_append_right _ hi)

theorem eq (hu : u ∈ H) (hd : d.valid K w) (n : ℕ) : p.atStep D (d.chart K w u g) (dual K) (d.slit K w g) n =
    runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n := cand_eq hu hd hF.st hF.live hF.mv hF.path n

theorem off (hK : 4 < K) (hc : Case D K w u p) (hd : d.valid K w) (n : ℕ) :
    (∀ x : ℝ, x ≠ 0 → realPt x ∈ (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).state.past.trace →
      (d.slit K w g).state.chart (realPt x) ∉ (d.slit K w g).state.past.trace) ∧
    ((runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).state.done = false → ∃ q : Curve,
        q.trace = (d.slit K w g).state.past.trace ∪ (d.slit K w g).state.chart ''
          (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).state.past.trace ∧
        Fit (dual K) (cb d K w) (after (PV p D d u) (d.slit K w g).log)
          ((d.slit K w g).state.chart ∘ (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).state.chart) q
          (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).state.w
          (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).state.last) :=
  run_offV (dual_flowing hK) (after_valid (PV_valid hc hd) _).2.2 hF.fit hF.path n

/-- The chart of the slit is injective on the run. -/
theorem seen (hK : 4 < K) (hc : Case D K w u p) (hd : d.valid K w) (n : ℕ) :
    (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).state.past.trace ⊆
      N42_1Fin.Seen (d.slit K w g).state.chart (d.slit K w g).state.past :=
  Geo.seen_of (hF.path.st n).tame.sub fun _ _ hx hm => (hF.off hK hc hd n).1 _ (ray_ne hx) hm

/-- The outcome is a stage of the run. -/
theorem outcome (hK : 4 < K) (hc : Case D K w u p) (hd : d.valid K w) : ∃ n,
    p.outcome D K w u g d = runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n ∧
      (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).ended (after (PV p D d u) (d.slit K w g).log) := by
  have h1 := (after_valid (PV_valid hc hd) (d.slit K w g).log).2.2
  refine ⟨bound _ _, ?_, ended_bound (dual_flowing hK) h1 hF.path⟩
  rw [result_of_atStep hc.hu hd hF.st hF.live hF.mv hF.path]
  exact result_eq (dual_flowing hK) h1 hF.path

/-- **The conclusions for one good sample.** -/
theorem retains (hc : Case D K w u p) (hd : d.valid K w)
    (hmiss : ∀ x : ℂ, x ∈ H → d.place u (pt x) = pt 0 → ∀ m,
      ∀ q ∈ (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) m).state.past.trace, (d.slit K w g).state.chart q ≠ pt x) :
    retains p D K w u g d ∧ (p.path D K w u g d).trace ⊆ closure disc := by
  have hK : 4 < K := by linarith [hc.hK]
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u hc.hu hd.1 hd.2.1
  have hPcl : closure disc = d.place u '' closure half := (N38_1Fin.frontier_strip (strip_place hc.hu hd.1 hd.2.1)).2.1
  obtain ⟨N, hN, hend⟩ := hF.outcome hK hc hd
  have hgeo := hF.geo
  have hseen := hF.seen hK hc hd N
  have hT : Tame (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).state.past := (hF.path.st N).tame
  have hstart := hF.path.st N
  have hoff := (hF.off hK hc hd N).1
  have htip := hF.tip
  have hcomp : (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).ended (after (PV p D d u) (d.slit K w g).log) →
      p.last.isSome → (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).state.past.finish = pole := fun h1 h2 =>
    hstart.dead (h1.elim id fun h3 => complete_done (planOf_complete h2 _) _ h3)
  have hmN := fun x hx e => hmiss x hx e N
  set W := (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) N).state.past with hW
  set ch := (d.slit K w g).state.chart with hch
  set q₀ := (d.slit K w g).state.past with hq₀
  set P := d.place u with hP
  have hFe : d.chart K w u g = P ∘ ch := rfl
  have hZ : p.path D K w u g d = W.map (P ∘ ch) := by unfold HitProgram.path; rw [hN, hFe]
  have hWs : W.trace ⊆ closure half := hT.sub
  have hFc : ContinuousOn (P ∘ ch) (closure half) := hPc.comp hgeo.cont hgeo.maps
  have hFi : InjOn (P ∘ ch) W.trace := fun x hx y hy e =>
    hgeo.inj_seen (hseen hx) (hseen hy) (hPi (hgeo.maps (hWs hx)) (hgeo.maps (hWs hy)) e)
  obtain ⟨σ, hσ⟩ := exists_seen (hFc.mono hWs) hFi
  have hsub : (p.path D K w u g d).trace ⊆ closure disc := by
    rw [hZ, hσ.trace, hPcl]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem P (hgeo.maps (hWs hx))
  refine ⟨?_, hsub⟩
  show p.ended (p.outcome D K w u g d) ∧ ((p.path D K w u g d).Nontrivial → (p.path D K w u g d).Simple) ∧ pt 0 ∉ (p.path D K w u g d).trace ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN]
    unfold HitProgram.ended
    unfold Outward.ended at hend
    rwa [after_length, planOf_length] at hend
  · rw [hZ]
    intro h1
    have h2 : W.trace.Nontrivial := by
      have h3 : ((P ∘ ch) '' W.trace).Nontrivial := hσ.trace ▸ h1
      exact Set.nontrivial_of_image _ _ h3
    exact hσ.simple.2 (hT.simple h2)
  · rw [hZ, hσ.trace]
    rintro ⟨y, hy, e⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := hPb.surjOn (show pt 0 ∈ disc from ⟨0, by simp [IGBlueprint.D], rfl⟩)
    exact hmN x hx hx' y hy (hPi (hgeo.maps (hWs hy)) (subset_closure ⟨x, hx, rfl⟩) (e.trans hx'.symm))
  · obtain ⟨t1, t2, t3⟩ := hgeo.tame_append hT.start hWs hT.simple hT.inc fun s x hx hm => hoff x (ray_ne hx) hm
    set J := q₀.join (W.map ch) with hJ
    have hJn : J.Nontrivial := by
      refine ⟨pt 0, ?_, q₀.finish, ?_, fun e => real_not_half (e ▸ htip)⟩
      · rw [t3, ← hgeo.start]; exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · rw [t3]; exact Or.inl (finish_mem _)
    obtain ⟨m1, m2, m3⟩ := map_facts hWs hgeo.cont
    have hab : q₀.finish = (W.map ch).start := by rw [m1, hT.start, hgeo.tip]
    have hWc : (W.map ch).trace ⊆ closure half := by
      rw [m3]; rintro _ ⟨x, hx, rfl⟩; exact hgeo.maps (hWs hx)
    have e1 : J.map P = (q₀.map P).join (W.map (P ∘ ch)) := by
      rw [hJ, N8_2Fin.map_join' hab hgeo.sub hWc hPc]
      congr 1
      exact N17_2Chart.map_map compact_chalf compact_chalf hWs hgeo.cont hgeo.maps hPc
    obtain ⟨ρ, hρ⟩ := exists_seen (hPc.mono t1.sub) (hPi.mono t1.sub)
    rw [hZ, ← e1]
    exact hρ.simple.2 (t1.simple hJn)
  · intro s hs
    have h1 := hF.path
    have h2 : after (PV p D d u) (d.slit K w g).log = [foreverTurn s.θ s] := by
      unfold PV; rw [hs, planOf_extreme]; rfl
    have h3 := result_of_atStep hc.hu hd hF.st hF.live hF.mv hF.path
    rw [h2] at h3
    unfold HitProgram.path
    rw [h3]; rfl
  · intro hl
    rw [hZ, hσ.finish, hcomp hend hl]
    show P (ch pole) = _
    rw [hgeo.inf, hPp]; rfl
  · intro n
    rw [hF.eq hc.hu hd n]
    intro _ _ _ hl x hx y hy he hq
    obtain ⟨q, hq1, hfit⟩ := (hF.off hK hc hd n).2 hl
    have hlive := ((hF.path.st n).live hl).1
    have hTn : Tame (runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n).state.past := (hF.path.st n).tame
    set a := runOf (dual K) (after (PV p D d u) (d.slit K w g).log) (d.slit K w g) n with ha
    have hb' : (w.outerSteps K).valid := outerSteps_valid K w
    obtain ⟨S, hS, hcb⟩ := cb_out (d := d) (by linarith) hc.hw.1.1 hd
    -- the point in the half-plane of the program
    set z := ch (a.state.chart (realPt x)) with hz
    have hzc : z ∈ closure half := hgeo.maps (hlive.geo.maps (realPt_mem x))
    have e1 : translate ((root d : ℝ) : ℂ) z = realPt y := by
      have h1 : toOut u (P z) = realPt y := he
      have h2 : P z = roundIn u (exchange (translate ((root d : ℝ) : ℂ) z)) := by
        rw [hP, place_eq u hd.1 hd.2.1]; rfl
      rw [h2] at h1
      have h3 : exchange (translate ((root d : ℝ) : ℂ) z) ∈ closure half := N17_2Raw.mapsTo_exchange (tr_cl _ hzc)
      unfold toOut at h1
      rw [Function.comp_apply, (dth_roundIn hc.hu h3).2, N3_2.exchange_exchange] at h1
      exact h1
    have e2 : z = realPt (y - root d) := by
      refine tr_inj (root d) (e1.trans ?_)
      show realPt y = pt (((y - root d : ℝ) : ℂ) + ((root d : ℝ) : ℂ))
      rw [← Complex.ofReal_add, sub_add_cancel]; rfl
    have hq' : realPt (y - root d) ∉ q.trace := by
      rw [← e2, hq1]
      intro h1
      refine hq ?_
      have m4 := map_facts hTn.sub hFc
      have m5 := map_facts hgeo.sub hPc
      show P z ∈ (a.state.past.map (P ∘ ch)).trace ∪ (q₀.map P).trace
      rw [m4.2.2, m5.2.2]
      rcases h1 with h1 | ⟨y', hy', e3⟩
      · exact Or.inr ⟨z, h1, rfl⟩
      · exact Or.inl ⟨y', hy', congrArg P e3⟩
    have hx' : x ∉ a.state.w.marks := by
      rw [stepMean_eq, ← Finset.mem_coe, tipSteps_changes] at hx; exact hx
    have hy' : y - root d ∉ ((w.outerSteps K).moved (root d)).changes := fun h => by
      obtain ⟨t, ht, e3⟩ := Finset.mem_image.1 h
      exact hy ((sub_left_injective e3 : t = y) ▸ ht)
    have key := shownV (moved_valid hb' (root d)) hfit hS hcb hx' hy' (x := x) (y := y - root d) e2 hq'
    rw [stepMean_eq, tipSteps_value, key]
    show (w.outerSteps K).value (y - root d + root d) = _
    rw [sub_add_cancel]

end Fine

/-- **RetainStep**: the program of one candidate. -/
theorem retainStep : RetainStep := by
  intro D K w u p d hc hd
  have hK : 4 < K := by linarith [hc.hK]
  obtain ⟨hPc, hPi, hPb, hPp⟩ := placeStep d u hc.hu hd.1 hd.2.1
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := hPb.surjOn (show pt 0 ∈ disc from ⟨0, by simp [IGBlueprint.D], rfl⟩)
  filter_upwards [ae_fine hc hd, cand_miss hK hc.hw hd (PV_valid hc hd) (PV_angles hc) hx] with g h1 h2 ha
  refine (h1 ha).retains hc hd fun y hy e => ?_
  have h3 := hPi (subset_closure ⟨y, hy, rfl⟩) (subset_closure ⟨x, hx, rfl⟩) (e.trans hx'.symm)
  rw [h3]
  exact (h2 ha).2

end IGBlueprint.Lib.N47_3Fin
