import IGBlueprint.Lib.N29_12FinRuleA
import IGBlueprint.Lib.N28_2FinTwoB

/-!
# Node 29.12: strands in a disc

`start_plane`: the start of an ordinary plane ray in a window is the start of the ray of a proper
field which agrees with the plane field there. `Hlp`: the ordinary rays of a disc whose field is the
conic field on a sheet, with the frozen rule 27.5 at their fresh contacts with a conic line;
`ae_hlp`: they exist for almost every conic field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

/-- The trace of a fine ray stopped on leaving a rational window. -/
theorem stop_at {p : Seed} {V : Window} {γ : Ray} (hrg : Rg p V γ) (hfi : Fine V γ)
    (hloc : ∀ s ∈ N25_6Fin.Alive V γ, LocArc (N25_6Fin.posAt V γ) s) {W : Window}
    (h0a : (0 : ℂ) ∈ points W) (haV : insideCompactly W V) :
    ∃ T, T ∈ N25_6Fin.Alive V γ ∧
      Stp (Ray.stop V W γ) T ((Ray.stop V W γ).exitPath W) ∧
      ∀ q ≤ T, (Ray.stop V W γ).η q = N25_6Fin.posAt V γ q := by
  obtain ⟨N', hN⟩ := exists_level hrg.ex haV
  have hadm := hrg.adm_stop h0a haV
  set e1 := Ray.stop V W γ with he1
  have hstop : e1 = (γ N').exitRay W := hrg.stop_eq h0a haV (subset_closure.trans hN)
  have hNl := (hrg.adm N').leaves
  have hNout : (γ N').η ((γ N').exitTime (exhauster V N')) ∉ points W :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : Leaves W (γ N') :=
    leaves_of h0a (hrg.adm N').tendsto (hrg.adm N').continuous_η ⟨_, hNout⟩
  set T := (γ N').exitTime W with hT
  have hTe : T ≤ Ray.endTime V γ N' := exitTime_le h0a (hrg.adm N').tendsto hNout
  have hT1 : e1.exitTime W = T := by
    rw [hstop]; exact exitTime_congr (SamePast.absolute (γ N') _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = N25_6Fin.posAt V γ q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (γ N').η (min T q) = _
    rw [min_eq_right hq]
  refine ⟨T, ⟨N', hTe⟩, ⟨?_, fun q hq => ?_, ?_⟩, heη⟩
  · have := hadm.geometricTo_le le_rfl
    rwa [hT1] at this
  · refine LocArc.shiftBy (hloc q ⟨N', hq.le.trans hTe⟩) 0 ?_
    filter_upwards [Iio_mem_nhds hq] with q' hq'
    rw [heη q' (le_of_lt hq'), add_zero]
  · show e1.prefixTo T = e1.prefixTo (e1.exitTime W)
    rw [hT1]

/-- **The start of a plane ray is the start of a ray of a proper field.** -/
theorem start_plane {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)}
    {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {z : ℂ} {V : Window} {f : Fld V} {γ : Ray}
    {g : PlaneField} (h : Pd hk hG θ z f γ)
    (h' : Rd hk hG F θ z g) {N : Window} (hNV : N ≤ V)
    (hN : fieldCongr (sd k).r (restrictField N f) (restrictField N g)) (hz : z ∈ points N) {v : ℝ}
    (hpast : ∀ q ≤ v, ln F θ z g q ∈ points N) :
    ∃ T T' : ℝ, v < T ∧ T' ∈ N25_6Fin.Alive (around V z) γ ∧ ∃ e : Iic T ≃o Iic T',
      ∀ r : Iic T, N25_6Fin.posAt (around V z) γ (e r : ℝ) + z = ln F θ z g (r : ℝ) := by
  obtain ⟨a, b, hP, hb, hT⟩ := windows h'.nice (N := {w | w + z ∈ points N})
    (N.isOpen.preimage (continuous_id.add continuous_const)) (by simpa using hz) hpast
  have hbN : ∀ w ∈ points (cw b), w + z ∈ points N := fun w hw => hb (subset_closure hw)
  have hbV : insideCompactly (cw b) (around V z) :=
    ⟨compact_cw b, fun w hw => mem_around.2 (hNV (hb hw))⟩
  have haV : insideCompactly (cw a) (around V z) :=
    ⟨compact_cw a, hP.2.2.2.1.2.trans (subset_closure.trans hbV.2)⟩
  obtain ⟨T', hTa, hst, hη⟩ := stop_at h.rg h.fine h.arc hP.1 haV
  have h1 := h.read a b hP hbV
  rw [← move_restrict hNV (subset_closure.trans hbV.2) around_maps hbN, fc_move hbN hN,
    ← part_eq hk hbN, h'.read a b hP] at h1
  have hs' := stp_of_nice h'.nice (cw a)
  obtain ⟨e, he⟩ := iso_of_prefix hs'.geo hst.geo hs'.arc hst.arc 
    (hs'.pre.trans (h1.trans hst.pre.symm))
  refine ⟨_, T', hT, hTa, e, fun r => ?_⟩
  rw [← hη _ (e r).2, he r]; rfl

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}

/-- The helpers of a label. -/
structure Hlp (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (φ : ℝ) (γ : Ray) (H : PlaneField)
    (α : ℝ) (m : ℤ) (L : Lab) (V : Window) (f : Fld V) (δ : ℕ → Ray) : Prop where
  le : L.win ≤ V
  field : restrictField L.win f = L.sh.field L.win p H
  pd : ∀ n, rs n ∈ points V → Pd hk hG φ (rs n) f (δ n)
  rule : ∀ n, rs n ∈ points V → ∀ s t,
    (Passage.fromRay ⊤ 0 γ p α m).freshAt (Passage.fromRay V (rs n) (δ n) (.flow p.q 0 0) φ 0) s t →
    (Passage.fromRay ⊤ 0 γ p α m).pos s ∈ points L.win → L.sh.marked ⊤ γ s m →
      ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T (Passage.fromRay ⊤ 0 γ p α m)
        (Passage.fromRay V (rs n) (δ n) (.flow p.q 0 0) φ 0) s t

theorem ae_hlp (h27 : N28_4Fin.Frozen27_5) (hp : p.good) (hk : flowing p.q)
    (hG : PlaneGraph (sd p.q)) (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) (φ α : ℝ)
    (m : ℤ) : ∀ᵐ H ∂plaw p, ∀ L : Lab, L.ok ⊤ → ∃ (V : Window) (f : Fld V) (δ : ℕ → Ray),
      Hlp hk hG φ (S α H) H α m L V f δ := by
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok ⊤
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  obtain ⟨ρ', hρ, hsub⟩ := hL.wider
  have hρ0 : 0 < ρ' := hL.1.trans hρ
  set V := ballWin (ratC L.q) ρ' with hVd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) hρ0
  have hin : insideCompactly L.win V := inside_disc hρ
  have hLV : L.win ≤ V := subset_closure.trans hin.2
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC L.q) ρ' := fun h0 =>
    (hsub (Metric.ball_subset_closedBall h0)).2 rfl
  have hprob := isProb_plaw hp
  have hid : HasLawOn (plaw p) (id : PlaneField → PlaneField) (Background.plane p.r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hos : OnSheet (plaw p) p.q (.plane p.r) p α id (S α) L.win L.sh :=
    ⟨hp, rfl, fits_conic hp, hid, (hS α).sample, le_top, hL.over⟩
  classical
  let z : ℕ → ℂ := fun n => if rs n ∈ points V then rs n else ratC L.q
  have hzV : ∀ i, z i ∈ points V := fun i => by
    by_cases h : rs i ∈ points V
    · simp only [z, ite_eq_left h]; exact h
    · simp only [z, ite_eq_right h]
      rw [hVd, points_ball]; exact Metric.mem_ball_self hρ0
  obtain ⟨Λ, J, C, hJ, hJae, hΛ⟩ := exists_cast N22_1Fin.n22_1_of (Ω := PlaneField) (P := plaw p)
    (b := .plane p.r) (h := id) (γ := S α) hk.2 hos (discSheet_over hρ0 h0 L.N) g1 g2 g3 le_top hL.ne hin hzV φ
    (X := id) measurable_id (J₀ := plaw p) Measure.map_id
  -- the helpers are fine
  have a1 : ∀ᵐ e ∂J, ∀ i, Pd hk hG φ (z i) (e.2.1 : Fld V) (raysOf e.2 i) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := typical_hb hk hG V (z i) φ (hzV i) g1 g3
    rw [← hΛ i] at h1
    have h2 : ∀ᵐ y ∂Λ, (raysOf y i, moveField (around V (z i)) (z i) (φ * chi p.q) y.1) ∈
        hb hk hG V (z i) φ := by
      refine ae_of_ae_map (f := fun y : Std V => (raysOf y i,
        moveField (around V (z i)) (z i) (φ * chi p.q) y.1)) ?_ h1
      exact (((measurable_pi_iff.1 measurable_raysOf i)).prodMk
        ((measurable_moveField around_maps).comp measurable_fst)).aemeasurable
    have h3 := ae_of_ae_map C.mY.aemeasurable (C.lY.ae_le h2)
    filter_upwards [h3] with e he
    obtain ⟨b1, b2, b3⟩ := he (by
      rw [hVd, points_ball]
      exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall)
    exact ⟨b1, b2, b3⟩
  -- the frozen rule for small discs
  have a2 : ∀ᵐ e ∂J, ∀ (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) →
      ballWin (ratC q) ρ ≤ L.win → z i ∉ Metric.ball (ratC q) ρ → ∀ s t,
      (Passage.fromRay ⊤ 0 (S α e.1) p α m).freshAt
        (Passage.fromRay V (z i) (raysOf e.2 i) (.flow p.q 0 0) φ 0) s t →
      (Passage.fromRay ⊤ 0 (S α e.1) p α m).pos s ∈ points (ballWin (ratC q) ρ) →
      L.sh.marked ⊤ (S α e.1) s m → (discSheet (z i) (ratC q) N).marked V (raysOf e.2 i) t 0 →
        ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T
          (Passage.fromRay ⊤ 0 (S α e.1) p α m)
          (Passage.fromRay V (z i) (raysOf e.2 i) (.flow p.q 0 0) φ 0) s t := by
    simp only [ae_all_iff]
    intro i q ρ N h1 h2 h3
    have h4 := C.rule h27 (T := fun _ => univ) (fun _ _ => ae_of_all _ fun _ => trivial) h2
      (j := discSheet (z i) (ratC q) N) (i := i) rfl (discSheet_over h1 h3 N)
    filter_upwards [h4] with e he s t c1 c2 c3 c4
    exact ⟨_, _, he m 0 s t c1 c2 c3 c4⟩
  filter_upwards [hJae _ (C.field.and (a1.and a2))] with H ⟨y, b1, b2, b3⟩ _
  have hz : ∀ n, rs n ∈ points V → z n = rs n := fun n hn => ite_eq_left hn
  refine ⟨V, y.1, raysOf y, hLV, b1, fun n hn => ?_, fun n hn s t c1 c2 c3 => ?_⟩
  · have := b2 n
    rwa [hz n hn] at this
  · have d3 := b3 n
    have d2 := b2 n
    rw [hz n hn] at d2 d3
    have htI := c1.2.1.2.1.1
    have hx : (Passage.fromRay V (rs n) (raysOf y n) (.flow p.q 0 0) φ 0).pos t ∈ points L.win := by
      rw [← c1.2.2]; exact c2
    have hne := d2.fine.ray_ne htI p.q φ
    obtain ⟨q, ρ, hρ1, hq1, hq2, hq3⟩ := exists_ratball L.win.isOpen hx hne
    have hmem : (Passage.fromRay V (rs n) (raysOf y n) (.flow p.q 0 0) φ 0).pos t ∈
        points (ballWin (ratC q) ρ) := by rw [points_ball]; exact hq3
    obtain ⟨N, hN⟩ := exists_marked hρ1 hq2 d2.fine htI (by
      rw [d2.fine.ray_atPoint htI p.q φ]; exact hmem) 0
    refine d3 q ρ N hρ1 (fun v hv => hq1 ?_) hq2 s t c1 (by rw [c1.2.2]; exact hmem) c3 hN
    have hv' : v ∈ points (ballWin (ratC q) ρ) := hv
    rwa [points_ball] at hv'

end IGBlueprint.Lib.N29_12Fin
