import IGBlueprint.Lib.N40_4FinPtp

/-!
# Node 40.4: the values at the tip of the tail

`Gp.tipval`: the mean of the residual in the chart of the own state has the values of the outgoing word at the tip of the tail.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_8Fin (Run runPath Cross run_ck run_valid run_inj run_zero ck kp kp_ck kp_mem ck_kp ck_mono ck_pos exists_side)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N29_7Fin (Psi)
open IGBlueprint.Lib.N42_1Fin (Conf Geo)
open IGBlueprint.Lib.N42_4Fin (Crs crs_of ck_mem ck_lt)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i m : ℕ} {T : ℕ → OwnTest} {h : PlaneField} {σ : ℕ → ℝ} {b : Eh} {c : SwitchState}
  {G : ℂ → ℂ} {B : ℂ → ℝ} {W W' : ℝ≥0 → ℝ} {Z' : ℝ → ℂ} {q : ℝ} {e : PlaneRay}

theorem Fresh.low {a a' θ : ℝ} (F : Fresh e a q θ) (h : a' ≤ a) : Fresh e a' q θ :=
  ⟨F.vis, by obtain ⟨b, hb, h1⟩ := F.at_; exact ⟨b, ⟨h.trans hb.1, hb.2⟩, h1⟩, F.side⟩

/-- The chart is continuous at the points of the tail, and at its start. -/
theorem Pk.lim (P : Pk e p l i σ c G B W Z') {y w : ℂ} (hy : y ∈ closure H) (h : c.chart (pt y) = pt w) : Tendsto G (𝓝[H] y) (𝓝 w) := by
  have h1 : ContinuousWithinAt c.chart (closure half) (pt y) := P.geo.cont _ (StrongMarkov.pt_mem_closure_half' (N29_7Fin.mem_clH.1 hy))
  have h2 : Tendsto (fun z : ℂ => c.chart (pt z)) (𝓝[H] y) (𝓝 (c.chart (pt y))) := by
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto y).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with z hz using StrongMarkov.pt_mem_closure_half' (le_of_lt (show (0 : ℝ) < z.im from hz))
  rw [h] at h2
  refine (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff).2 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using P.chart z hz

/-- The start of the tail is at the last change. -/
theorem Pk.start (P : Pk e p l (m + 1) σ c G B W Z') : c.chart (pt 0) = pt (posIn l e (σ m)) := by
  obtain ⟨φ, R⟩ := P.runs
  have hm := P.mem m (Nat.lt_succ_self m)
  set I' := aft (timesIn l e) σ (m + 1) with hI'
  have hgt : ∀ t ∈ I', σ m < t := fun t ht => ht.2 m (Nat.lt_succ_self m)
  have hin : ∀ t, σ m < t → t ∈ timesIn l e → t ∈ I' := fun t h1 h2 => ⟨h2, fun r hr => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | rfl
    · exact (P.mono m (Nat.lt_succ_self m) r h).trans h1
    · exact h1⟩
  have hF : (𝓝[>] (σ m)).NeBot := inferInstance
  have hev : ∀ᶠ t in 𝓝[>] (σ m), t ∈ I' := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (R.run.op.mem_nhds hm)] with t h1 h2 using hin t h1 h2
  have h1 : Tendsto Z' (𝓝[>] (σ m)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨s, hs, h2⟩ := P.run.start ε hε
    filter_upwards [hev, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hgt s hs))] with t h3 h4
    rw [dist_zero_right]; exact h2 t h3 (le_of_lt h4)
  have h2 : Tendsto (fun t => c.chart (pt (Z' t))) (𝓝[>] (σ m)) (𝓝 (c.chart (pt 0))) := by
    have h3 : ContinuousWithinAt c.chart (closure half) (pt 0) := P.geo.cont _ (StrongMarkov.pt_mem_closure_half' (by simp))
    refine h3.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (0 : ℂ)).comp h1, ?_⟩)
    filter_upwards [hev] with t ht using StrongMarkov.pt_mem_closure_half' (N29_7Fin.mem_clH.1 (P.run.mem t ht).1)
  have h4 : Tendsto (fun t => pt (posIn l e t)) (𝓝[>] (σ m)) (𝓝 (pt (posIn l e (σ m)))) :=
    (OnePoint.continuous_coe.tendsto _).comp (((R.run.cont _ hm).continuousAt (R.run.op.mem_nhds hm)).tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_nhds_unique h2 (h4.congr' (by filter_upwards [hev] with t ht using (P.zip t ht).symm))

/-- **The values at the tip of the tail.** -/
theorem Gp.tipval (hu : u.valid) (hp : p.good) (hl : l.occupied p d) (hW : IsClosed (offW d p)ᶜ) (H₁ : Gp u p d l T n i b σ c h)
    (P : Pk (hr u p (n + i) h) p l i σ c G B W Z') {D : PlaneField → PlaneField} (hS : Sides (cut u (n + i)) p q d D h)
    (hO : offH (cut u (n + i)) p d q h = offW d p \ (hr u p (n + i) h).trace q)
    (hq : q ∈ aft (timesIn l (hr u p (n + i) h)) σ i) (hZ : Z' q ∈ H)
    (hW' : (runPath (aft (timesIn l (hr u p (n + i) h)) σ i) Z').driven W') :
    TipVal p.q (runPath (aft (timesIn l (hr u p (n + i) h)) σ i) Z') (ck (aft (timesIn l (hr u p (n + i) h)) σ i) Z' q).toNNReal
      (W' (ck (aft (timesIn l (hr u p (n + i) h)) σ i) Z' q).toNNReal)
      (mn p (fun z => l.liftMap (G z)) (fun z => l.argument (G z) - B z) (u.angle (n + i)) (hvalue (h - D h))) := by
  have hv := hl.1.1
  have Bt := H₁.gd.nic.btw (n + i)
  obtain ⟨φ, R⟩ := P.runs
  obtain ⟨hal, han⟩ := H₁.alive hu hv
  set e := hr u p (n + i) h with he
  have hE := spots_finite e q ((run (cut u (n + i)) p h).marks q)
  have hκ : kp (timesIn l e) (posIn l e) (ck (timesIn l e) (posIn l e) q).toNNReal = q := kp_ck R.run hq.1
  have hs : 0 < (ck (timesIn l e) (posIn l e) q).toNNReal := Real.toNNReal_pos.2 (ck_pos R.run hq.1)
  have hZ0 : posIn l e q ∈ H := by
    have h1 := P.zip q hq
    rw [P.chart _ hZ] at h1
    rw [← show G (Z' q) = posIn l e q from OnePoint.coe_injective h1]; exact P.conf.maps hZ
  have hsH : (runPath (timesIn l e) (posIn l e)).η (ck (timesIn l e) (posIn l e) q).toNNReal ∈ H := by rw [run_ck R.run hq.1]; exact hZ0
  have hO' : ∀ v ∈ H, v ∉ (runPath (timesIn l e) (posIn l e)).track (ck (timesIn l e) (posIn l e) q).toNNReal →
      Complex.exp (l.liftMap v) ∈ offH (cut u (n + i)) p d q h := by
    intro w hw h1
    rw [hO]
    refine ⟨gap_off Bt hl hW hw, ?_⟩
    rintro (h3 | ⟨r, h3, h4⟩)
    · exact Complex.exp_ne_zero _ h3
    · obtain ⟨h5, h6⟩ := vis R hw h4.symm
      refine h1 ?_
      have h7 : (runPath (timesIn l e) (posIn l e)).track (ck (timesIn l e) (posIn l e) q).toNNReal = insert 0 (posIn l e '' (timesIn l e ∩ Iic q)) :=
        run_track R.run hq.1
      rw [h7]
      exact Or.inr ⟨r, ⟨h5, h3⟩, h6⟩
  have hSd : ∀ a, (∀ x ∈ (run (cut u (n + i)) p h).stages, x.2 ≤ a) → a < q → ∀ θ ρ : ℝ, Fresh e a q θ →
      θ ∉ spots e q ((run (cut u (n + i)) p h).marks q) → 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi e q v) ∈ offH (cut u (n + i)) p d q h) →
      SideVal e p q (u.angle (n + i)) (hvalue (h - D h)) θ := by
    intro a h1 h2 θ ρ h3 h4 h5 h6
    have := hS hal a h1 h2 θ ρ h3 h4 h5 h6
    rw [han] at this
    exact this
  cases i with
  | zero =>
    obtain ⟨rfl, rfl, rfl⟩ := P.zero rfl
    simp only [aft_zero] at hq hW' hZ ⊢
    obtain ⟨S, S', R₁, R₁', L⟩ := loc_of hu hv H₁.gd.nic.btw H₁.gd.nic.crs H₁.arv.le
    have hbf := H₁.bf
    subst hbf
    have hst := H₁.last_zero hu L.C
    have hct := cr_times Bt hl L.C'
    obtain ⟨ζ, z, hS2⟩ := exists_side R.cross hW' hs hsH
    have hq' := ((hct q).1.1 hq).1
    have h9 := start_tip' R.cross hW' hs hS2 hsH (P := fun a => ∃ a' ≤ a, (∀ x ∈ (run (cut u (before u p l h + 0)) p h).stages, x.2 ≤ a') ∧ a' < q)
      (fun w hw => ?_) (fun τ hτ => ?_) hp (φ := u.angle (before u p l h + 0)) (J := hvalue (h - D h)) hE hO' (by
        rintro a θ ρ ⟨a', h1, h2, h3⟩ h4 h5 h6 h7
        rw [hκ] at h4 h7 ⊢
        exact hSd a' h2 h3 θ ρ (h4.low h1) h5 h6 h7)
    · simpa only [id, sub_zero] using h9
    · have h1 : min (kp (timesIn l e) (posIn l e) w) q ∈ timesIn l e := by
        rcases min_choice (kp (timesIn l e) (posIn l e) w) q with h | h <;> rw [h]
        · exact kp_mem R.run hw
        · exact hq
      have h8 : ∀ᶠ t in 𝓝[<] (min (kp (timesIn l e) (posIn l e) w) q), t ∈ timesIn l e :=
        mem_nhdsWithin_of_mem_nhds (R.run.op.mem_nhds h1)
      obtain ⟨a', h2, h3⟩ := (Filter.Eventually.and h8 self_mem_nhdsWithin).exists
      have h3 : a' < min (kp (timesIn l e) (posIn l e) w) q := h3
      refine ⟨a', (h3.trans_le (min_le_left _ _)).le, fun x hx => ?_, h3.trans_le (min_le_right _ _)⟩
      exact (ck_lt.2.lt_iff_lt.1 ((hst x hx).trans_lt ((hct a').1.1 h2).1)).le
    · rw [← Bt.pos] at hτ
      have h1 := entry_at (lens_ok Bt hl) hv Bt.hb L.C' hτ
      refine ⟨τ, le_rfl, fun x hx => ?_, ck_lt.2.lt_iff_lt.1 (h1.trans_lt hq')⟩
      have h2 := hst x hx
      rw [← h1] at h2
      exact not_lt.1 fun h3 => absurd (ck_lt.2 h3) (not_lt.2 h2)
  | succ m =>
    have hst := H₁.last_succ hu hv
    obtain ⟨ζ, z, hS2⟩ := exists_side R.cross P.drv hs hsH
    have hmq : σ m < q := hq.2 m (Nat.lt_succ_self m)
    have hm := P.mem m (Nat.lt_succ_self m)
    refine Tl.tip R.cross P.drv hs hS2 hsH (run_valid P.run) (run_inj P.run) hW' (P.rel q hq W' hW') (a := σ m) (fun w hw => ?_) hp hE hO' (by
        intro θ ρ h4 h5 h6 h7
        rw [hκ] at h4 h7 ⊢
        exact hSd (σ m) hst hmq θ ρ h4 h5 h6 h7)
    rcases eq_or_lt_of_le (zero_le (a := w)) with h0 | h0
    · subst h0
      refine ⟨(ck (timesIn l e) (posIn l e) (σ m)).toNNReal, Real.toNNReal_pos.2 (ck_pos R.run hm), ckn_le R.run hm hq.1 hmq.le, (kp_ck R.run hm).ge, ?_⟩
      rw [run_ck R.run hm, run_zero]
      exact P.lim (N29_7Fin.mem_clH.2 (by simp)) P.start
    · set r := kp (aft (timesIn l e) σ (m + 1)) Z' w with hr
      have h1 : r ∈ aft (timesIn l e) σ (m + 1) := kp_mem P.run h0
      have h2 : (ck (aft (timesIn l e) σ (m + 1)) Z' r).toNNReal = w := by rw [hr, ck_kp P.run h0, Real.toNNReal_coe]
      have h3 : r ≤ q := by
        by_contra h
        have := ckn_lt P.run hq h1 (not_le.1 h)
        rw [h2] at this
        exact absurd hw (not_le.2 this)
      refine ⟨(ck (timesIn l e) (posIn l e) r).toNNReal, Real.toNNReal_pos.2 (ck_pos R.run h1.1), ckn_le R.run h1.1 hq.1 h3, ?_, ?_⟩
      · rw [kp_ck R.run h1.1]; exact (h1.2 m (Nat.lt_succ_self m)).le
      · rw [run_ck R.run h1.1, ← h2, run_ck P.run h1]
        exact P.lim (P.run.mem r h1).1 (P.zip r h1)

end IGBlueprint.Lib.N40_4Fin
