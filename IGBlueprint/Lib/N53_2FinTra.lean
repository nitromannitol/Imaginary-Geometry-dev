import IGBlueprint.ConeBlocks
import IGBlueprint.Lib.N53_2FinDat
import IGBlueprint.Lib.N48_4FinTil
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N45_1FinNorm
import IGBlueprint.Lib.N42_4FinCpt

/-!
# Node 53.2: traces of maps and joins, the trace of the past, and the disk chart

`raw_tr`: the raw past of a marked cut is the path `S` up to the time of the chord. `disk_chart`: the component of the origin in the complement of a curve has a
normalized disk chart which is continuous on the closed disk. `dom_of`: this component is `Dom` for the lifted trace.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N45_1Fin (Chart)

/-- The trace of an image. -/
theorem trace_map_on {c : Curve} {g : SphereMap} (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  have h1 : ContinuousOn (g ∘ c.run) (Icc 0 1) := hg.comp (N17_2Window.continuous_run c).continuousOn fun u hu => ⟨u, hu, rfl⟩
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked h1
  rw [show c.map g = Curve.ofFun (g ∘ c.run) from rfl, h.trace, image_comp]; rfl

theorem start_map_on {c : Curve} {g : SphereMap} (hg : ContinuousOn g c.trace) : (c.map g).start = g c.start := by
  have h1 : ContinuousOn (g ∘ c.run) (Icc 0 1) := hg.comp (N17_2Window.continuous_run c).continuousOn fun u hu => ⟨u, hu, rfl⟩
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked h1
  exact h.start

/-- The trace of a join. -/
theorem trace_join_on {a b : Curve} (h : a.finish = b.start) : (a.join b).trace = a.trace ∪ b.trace := by
  have h1 : ContinuousOn (fun t : ℝ => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1)) (Icc 0 1) := by
    refine (Continuous.if_le ((N17_2Window.continuous_run a).comp (by fun_prop)) ((N17_2Window.continuous_run b).comp (by fun_prop))
      continuous_id continuous_const fun x hx => ?_).continuousOn
    have hx' : x = 1/2 := hx
    rw [hx']
    show a.run (2 * (1/2)) = b.run (2 * (1/2) - 1)
    rw [show (2 : ℝ) * (1/2) = 1 by norm_num, sub_self]; exact h
  obtain ⟨φ, h2⟩ := N62_7Fin.exists_clocked h1
  rw [show a.join b = Curve.ofFun _ from rfl, h2.trace]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hc : t ≤ 1/2
    · exact .inl ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, by simp only [hc, ite_true]⟩
    · exact .inr ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, by simp only [hc, ite_false]⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t/2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      have hc : t/2 ≤ 1/2 := by linarith [ht.2]
      simp only [hc, ite_true]; congr 1; ring
    · rcases ht.1.eq_or_lt with h0 | h0
      · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [le_refl, ite_true]
        rw [show (2 : ℝ) * (1/2) = 1 by norm_num, ← h0]; exact h
      · refine ⟨(t+1)/2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        have hc : ¬ (t+1)/2 ≤ 1/2 := by linarith
        simp only [hc, ite_false]; congr 1; ring

/-- **The disk chart of the domain at zero.** -/
theorem disk_chart {c : Curve} {U : Window} (h0 : pt 0 ∉ c.trace) (hn : c.trace.Nontrivial) (hU : zeroComponent c.trace = onSphere U) :
    ∃ s F, Chart U s F := by
  have hK := N19_2.isCompact_trace c
  have hc : IsConnected c.trace := (isConnected_Icc zero_le_one).image _ (N17_2Window.continuous_run c).continuousOn
  obtain ⟨f, hf⟩ := SphereRiemann.exists_extended hK hc hn (SphereRiemann.locallyConnectedSpace_of_locConn (N77_3Fin.locConn_trace c))
    (U := onSphere U) ⟨pt 0, h0, hU.symm⟩
  refine N45_1Fin.exists_norm hf ?_
  have h1 : pt 0 ∈ onSphere U := by rw [← hU]; exact mem_connectedComponentIn h0
  obtain ⟨w, hw, e⟩ := h1
  exact OnePoint.coe_injective e ▸ hw

/-- **The domain at zero in the logarithmic plane.** -/
theorem dom_of {c : Curve} {U : Window} {E : Set ℂ} (hE : ∀ z, z ∈ E ↔ pt (Complex.exp z) ∈ c.trace)
    (hU : zeroComponent c.trace = onSphere U) : Dom U E where
  closed := by
    have h1 : E = (fun z => pt (Complex.exp z)) ⁻¹' c.trace := Set.ext hE
    rw [h1]
    exact (N9_8.isClosed_trace c).preimage (OnePoint.continuous_coe.comp Complex.continuous_exp)
  off := fun z hz h => by
    have h1 : pt (Complex.exp z) ∈ zeroComponent c.trace := by rw [hU]; exact ⟨_, hz, rfl⟩
    exact connectedComponentIn_subset _ _ h1 ((hE z).1 h)
  comp := fun z hz h => by
    have h1 : pt (Complex.exp z) ∈ closure (zeroComponent c.trace) := by
      rw [hU]
      have h2 : MapsTo (fun z => pt (Complex.exp z)) (Om U) (onSphere U) := fun w hw => ⟨_, hw, rfl⟩
      exact h2.closure (OnePoint.continuous_coe.comp Complex.continuous_exp) hz
    have h2 : (zeroComponent c.trace).Nonempty := closure_nonempty_iff.1 ⟨_, h1⟩
    have h3 : pt 0 ∈ zeroComponent c.trace := by
      by_contra h3
      have h4 : pt 0 ∉ c.traceᶜ := fun h4 => h3 (mem_connectedComponentIn h4)
      unfold zeroComponent at h2
      rw [connectedComponentIn_eq_empty h4] at h2
      exact not_nonempty_empty h2
    have h4 : pt (Complex.exp z) ∈ zeroComponent c.trace := by
      have h5 : IsPreconnected (insert (pt (Complex.exp z)) (zeroComponent c.trace)) :=
        (isPreconnected_connectedComponentIn (F := c.traceᶜ) (x := pt 0)).subset_closure (subset_insert _ _)
          (insert_subset h1 subset_closure)
      refine h5.subset_connectedComponentIn (mem_insert_of_mem _ h3) ?_ (mem_insert _ _)
      refine insert_subset (fun h6 => h ((hE z).2 h6)) (connectedComponentIn_subset _ _)
    rw [hU] at h4
    obtain ⟨w, hw, e⟩ := h4
    show Complex.exp z ∈ points U
    exact OnePoint.coe_injective e ▸ hw

variable {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ}

/-- **The raw past is the path up to the time of the chord.** -/
theorem raw_tr (c : ThinCut) (hsh : sectorShape c.K c.p c.d) (R : Run (wallLines c.p c.d).1 (wallLines c.p c.d).2 T (crd c.K c.p c.h) φ S)
    (hT : ∀ l ∈ T, l.occupied c.p c.d ∧ l.scaled) (hlow : c.X = strip S) (h1 : c.l.occupied c.p c.d) (h2 : c.l.scaled)
    (hq : c.p.q = dual c.K) (h3 : c.stop ∈ Ioo (0 : ℝ) 1) :
    ∃ l ∈ T, points l.dom = points c.l.dom ∧ EqOn c.l.chart l.chart (closure half) ∧ c.chord = crd c.K c.p c.h l ∧
      c.raw.trace = (fun q => pt (stp S q)) '' Icc 0 (Real.sigmoid (φ l c.stop)) := by
  have la := R.str.la
  have lc := R.str.lc
  have hI : (wallLines c.p c.d).1.I = univ := hsh.1.1
  obtain ⟨l, hl, e⟩ := R.all c.l h1.1
  obtain ⟨e1, e2, e3⟩ := R.str.twin h1.1 (R.inc l hl) e
  obtain ⟨g1, g2⟩ := gapChord_same hsh.2.2.2.1 la lc hI h1.1 h1.2 h2 (R.inc l hl) (hT l hl).1.2 (hT l hl).2 e.symm e2.symm e3.symm c.p c.h
  have hch : c.chord = crd c.K c.p c.h l := by
    show graphPath c.K (criticalPair c.K) (c.l.signedGap c.p c.h) = graphPath c.K (criticalPair c.K) (sgn c.K (l.field c.p 0 c.h))
    unfold Lens.signedGap sgn; rw [g1, hq]
  have hsτ : c.stop ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h3
  refine ⟨l, hl, e, g2, hch, ?_⟩
  obtain ⟨χ, hX⟩ := R.exists_ck
  obtain ⟨u₀, u₁, v₀, v₁, -, W, -⟩ := exists_wal R.str R.inc R.all R.one
  obtain ⟨P, hP⟩ := R.exists_pos W
  have hv := (R.inc l hl).1
  have hs0 : Real.sigmoid (φ l 0) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (sig_mem _)
  have hsm : ∀ {v v'}, v ∈ Icc (0 : ℝ) 1 → v' ∈ Icc (0 : ℝ) 1 → v ≤ v' → Real.sigmoid (φ l v) ≤ Real.sigmoid (φ l v') := fun hv hv' h => by
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact (R.toBase.sig_mono hl hv hv' h).le
  have hle := hsm i0 hsτ h3.1.le
  -- the first piece
  have hth : (c.X.through {c.l.exit}).trace = (fun q => pt (stp S q)) '' Icc 0 (Real.sigmoid (φ l 0)) := by
    rw [hlow, ← e3]
    unfold Curve.through
    rw [R.first_exit W hP hX hl, N15_1.trace_part _ le_rfl (hX.maps hs0).1 (hX.maps hs0).2]
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hX.surj ⟨hr.1, hr.2.trans (hX.maps hs0).2⟩
      exact ⟨q, ⟨hq.1, (hX.mono.le_iff_le hq hs0).1 hr.2⟩, (hX.run q hq).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hs0.2⟩
      exact ⟨χ q, ⟨(hX.maps hq').1, (hX.mono.le_iff_le hq' hs0).2 hq.2⟩, hX.run q hq'⟩
  have hfin : (c.X.through {c.l.exit}).finish = c.l.exit := by
    rw [hlow, ← e3]
    unfold Curve.through
    rw [N1_1J.part_finish, R.first_exit W hP hX hl, hX.run _ hs0, R.stp_exit hl]
  -- the second piece
  have hcut : c.cut.trace = (crd c.K c.p c.h l).run '' Icc 0 c.stop := by
    unfold ThinCut.cut; rw [hch]; exact N15_1.trace_part _ le_rfl h3.1.le h3.2.le
  have hsub : c.cut.trace ⊆ closure half := by
    rw [hcut]; rintro _ ⟨v, hv, rfl⟩
    exact (R.ch l hl).sub ⟨v, ⟨hv.1, hv.2.trans h3.2.le⟩, rfl⟩
  have hCc : ContinuousOn c.C (closure half) :=
    h1.1.1.2.2.1.comp N17_2Rev.continuous_exchange.continuousOn fun x hx => exch_closure hx
  have hC : ∀ v ∈ Icc (0 : ℝ) 1, c.C ((crd c.K c.p c.h l).run v) = pt (stp S (Real.sigmoid (φ l v))) := fun v hv => by
    rw [R.stp_lens hl hv]
    exact g2 (exch_closure ((R.ch l hl).sub ⟨v, hv, rfl⟩))
  have hmap : (c.cut.map c.C).trace = (fun q => pt (stp S q)) '' Icc (Real.sigmoid (φ l 0)) (Real.sigmoid (φ l c.stop)) := by
    rw [trace_map_on (hCc.mono hsub), hcut, image_image]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans h3.2.le⟩
      exact ⟨_, ⟨hsm i0 hvI hv.1, hsm hvI hsτ hv.2⟩, (hC v hvI).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hc : ContinuousOn (fun v => Real.sigmoid (φ l v)) (Icc 0 c.stop) :=
        continuous_sigmoid.comp_continuousOn ((R.cont l hl).mono (Icc_subset_Icc le_rfl h3.2.le))
      obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc h3.1.le hc hq
      exact ⟨v, hv, hC v ⟨hv.1, hv.2.trans h3.2.le⟩⟩
  have hst : (c.cut.map c.C).start = c.l.exit := by
    have h4 : c.cut.start = pt 0 := by
      show (c.chord.part 0 c.stop).run 0 = _
      rw [run_part h3 i0, mul_zero, hch, (R.ch l hl).st]
    rw [start_map_on (hCc.mono hsub), h4]
    show c.l.chart (exchange (pt 0)) = _
    rw [N33_1Fin.exchange_zero]; rfl
  show ((c.X.through {c.l.exit}).join (c.cut.map c.C)).trace = _
  rw [trace_join_on (hfin.trans hst.symm), hth, hmap, ← image_union, Icc_union_Icc_eq_Icc hs0.1 hle]

end IGBlueprint.Lib.N53_2Fin
