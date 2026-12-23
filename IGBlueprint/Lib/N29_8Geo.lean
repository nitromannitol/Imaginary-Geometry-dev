import IGBlueprint.Lib.N29_8GeoLens
import IGBlueprint.Lib.N29_8GeoClock
import IGBlueprint.Lib.N29_7FinSwal
import IGBlueprint.Lib.N29_4FinFar

/-!
# Node 29.8, part A: the second ray runs through a lens

`run_cross`: the stretch of the second ray in a lens of the first ray and its next sheet, in the chart of
the lens, is a run which follows the second ray, and it is the traversal as a curve.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Fin

variable {e : PlaneRay} {l : Lens} {b : Passage} {t₀ t₁ : ℝ} {χ : ℝ → ℝ} {ρ : ℝ → ℂ}

namespace Trip

/-- The entrance of the lens: the left end, or an earlier point of the line. -/
theorem start (h : Trip e l b t₀ t₁ χ ρ) (hR : Run (timesIn l e) (posIn l e)) :
    Tendsto (fun z => (l.liftMap z).re) (𝓝[H] 0) atBot ∨
      ∃ τ, (∀ u : ℝ≥0, 0 < u → τ < kp (timesIn l e) (posIn l e) u) ∧ Tendsto l.liftMap (𝓝[H] 0) (𝓝 (e.tipLog τ)) := by
  have h1 : Tendsto (fun z => pk (l.liftMap z)) (𝓝[H] 0) (𝓝 (lineArc b.pos t₀)) :=
    (exists_ends h.val h.ok h.en h.ex).start.mono_left (nhdsWithin_mono _ H_sub)
  rcases h.t0.eq_or_lt with h0 | h0
  · left
    rw [← h0, lineArc_zero] at h1
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    rw [Filter.tendsto_atBot]
    intro M
    have h3 : (-1 : ℂ).re < squeeze M := by
      have := (abs_lt.1 (abs_squeeze_lt M)).1
      simpa using this
    filter_upwards [h2.eventually (gt_mem_nhds h3)] with z hz
    rw [Function.comp_apply, pk_re] at hz
    exact (strictMono_squeeze.lt_iff_lt.1 hz).le
  · right
    have h2 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨h0, by
      have h3 := h.chi_mem (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      linarith [h3.1, h3.2, h.t1]⟩
    refine ⟨lt t₀, fun u hu => ?_, ?_⟩
    · have h3 := (h.mem_iff.1 (kp_mem hR hu)).1
      rw [← il_lt h2] at h3
      exact il_mono.lt_iff_lt.1 h3
    · rw [lineArc_mid h2, h.pos] at h1
      have h3 := (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds (pk_mem (e.tipLog (lt t₀))))).tendsto.comp h1
      rw [unpk_pk] at h3
      exact h3.congr fun z => unpk_pk _

/-- The time `t` is in the lens at the clock reading `ck`. -/
theorem on_track (hR : Run (timesIn l e) (posIn l e)) {t : ℝ} (ht : t ∈ timesIn l e) {s : ℝ≥0} (hs : 0 < s)
    (hts : t ≤ kp (timesIn l e) (posIn l e) s) : posIn l e t ∈ (runPath (timesIn l e) (posIn l e)).track s := by
  refine ⟨(ck (timesIn l e) (posIn l e) t).toNNReal, ⟨zero_le, ?_⟩, run_ck hR ht⟩
  rw [Real.toNNReal_le_iff_le_coe, ← ck_kp hR hs]
  exact (ck_mono hR).monotoneOn ht (kp_mem hR hs) hts

/-- **The part of the lens behind the run is outside the ray.** -/
theorem ext (h : Trip e l b t₀ t₁ χ ρ) (hf : Fine e) (hR : Run (timesIn l e) (posIn l e))
    (hsep : ∀ z ∈ H, ∀ c : ℝ, ∀ k : ℤ, k ≠ 0 → l.liftMap z ≠ e.tipLog c + 2 * π * k * I) {s : ℝ≥0} (hs : 0 < s)
    {z : ℂ} (hz : z ∈ H \ N29_4Fin.Kf (runPath (timesIn l e) (posIn l e)) s) :
    cexp (l.liftMap z) ∈ e.exterior (kp (timesIn l e) (posIn l e) s) := by
  set X := runPath (timesIn l e) (posIn l e) with hX
  set T := kp (timesIn l e) (posIn l e) s with hT
  have hval : X.valid := run_valid hR
  have hTI : T ∈ timesIn l e := kp_mem hR hs
  -- the lens meets the ray only along the run
  have hmeet : ∀ w ∈ H, ∀ t : ℝ, cexp (l.liftMap w) = e.η t → t ∈ timesIn l e ∧ posIn l e t = w := by
    intro w hw t he
    rw [← hf.exp t, Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨k, hk⟩ := he
    have hk0 : k = 0 := by
      by_contra hne
      exact hsep w hw t k hne (by rw [hk]; ring)
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    have ht : t ∈ timesIn l e := ⟨w, H_sub hw, hk⟩
    exact ⟨ht, h.ok.inj (pos_spec ht).1 (H_sub hw) (by rw [(pos_spec ht).2, hk])⟩
  have hO : IsOpen (pt '' e.trace T)ᶜ := (N28_1Fin.isClosed_pt_trace hf.gen T).isOpen_compl
  -- a later point of the run off the hull
  obtain ⟨r, hrI, hrT, hrH, hrK⟩ : ∃ r ∈ timesIn l e, T < r ∧ posIn l e r ∈ H ∧ posIn l e r ∉ N29_4Fin.Kf X s := by
    obtain ⟨s₁, hs₁, h1⟩ := hR.far s
    have hm : max s₁ T ∈ timesIn l e := by rcases max_choice s₁ T with h2 | h2 <;> rw [h2] <;> assumption
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hR.op _ hm
    have h3 : max s₁ T + δ / 2 ∈ timesIn l e := h2 (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have h4 : Icc (max s₁ T) (max s₁ T + δ / 2) ⊆ timesIn l e := hR.conn.out hm h3
    obtain ⟨r, hr, hrH⟩ := hR.dense _ _ (by linarith) h4
    have hrI := h4 (Ioo_subset_Icc_self hr)
    refine ⟨r, hrI, (le_max_right _ _).trans_lt hr.1, hrH, fun hK => ?_⟩
    have h5 := N29_4Fin.Kf_subset (a := X) (t := s) (M := s) s.2 (fun u hu => (run_norm hR u).trans (by exact_mod_cast hu)) hK
    rw [mem_closedBall_zero_iff] at h5
    exact absurd (h1 r hrI ((le_max_left _ _).trans hr.1.le)) (not_lt.2 h5)
  have hoff : ∀ w ∈ H \ N29_4Fin.Kf X s, pt (cexp (l.liftMap w)) ∈ (pt '' e.trace T)ᶜ := by
    rintro w hw ⟨v, hv, he⟩
    have he : v = cexp (l.liftMap w) := OnePoint.coe_injective he
    rcases hv with rfl | ⟨t, ht, rfl⟩
    · exact Complex.exp_ne_zero _ he.symm
    · obtain ⟨htI, h1⟩ := hmeet w hw.1 t he.symm
      exact exterior_track hw (h1 ▸ on_track hR htI hs ht)
  set S := H \ N29_4Fin.Kf X s with hS
  have hSpre : IsPreconnected S := by
    have h1 := Fi_conf hval s
    have h2 : Fi X s '' H = S := h1.2.image_eq
    rw [← h2]
    exact convex_H.isPreconnected.image _ h1.1.continuousOn
  have himg : IsPreconnected ((fun w => pt (cexp (l.liftMap w))) '' S) := hSpre.image _
    (OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn
      (h.ok.diff.continuousOn.mono sdiff_subset)))
  have hrS : posIn l e r ∈ S := ⟨hrH, hrK⟩
  have hexp : cexp (l.liftMap (posIn l e r)) = e.η r := by rw [(pos_spec hrI).2, hf.exp]
  have hrO := hoff _ hrS
  rw [hexp] at hrO
  -- the later point is outside
  set V := connectedComponentIn (pt '' e.trace T)ᶜ (pt (e.η r)) with hV
  have hVn : V ∈ 𝓝 (pt (e.η r)) := hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hrO)
  obtain ⟨y, hyV, hyd⟩ := mem_closure_iff_nhds.1 (later_closure hf.gen hrT.le) V hVn
  have hVd : V = e.domain T := (connectedComponentIn_eq hyV).trans (connectedComponentIn_eq hyd).symm
  have h1 := himg.subset_connectedComponentIn (mem_image_of_mem _ hrS) (by rintro _ ⟨w, hw, rfl⟩; exact hoff w hw)
  have h2 := h1 (mem_image_of_mem _ hz)
  rw [hexp, ← hV, hVd] at h2
  exact h2

end Trip

/-- **The second ray runs through every lens of the first ray and its next sheet.** -/
theorem run_cross (p : Seed) (θ φ : ℝ) (e₁ e₂ : PlaneRay) (hP : Pair p θ φ e₁ e₂) (l : Lens)
    (hl : l.based p θ e₁.sequence) : Runs p φ e₂ l (timesIn l e₂) (posIn l e₂) := by
  obtain ⟨t₀, t₁, χ, h⟩ := hP.trip hl.1
  have hf := hP.new
  have hR := h.run (hP.dense hl.1 h)
  have hup := upright_middle hP.old hf p θ φ hP.part hl.1 hl.2
  obtain ⟨Φ, hΦ, hs, hX⟩ := h.exists_clock hR
  obtain ⟨hA1, hA2⟩ := h.secants
  set A := (boundaryPassage 0 0 (l.traversal (sheets p φ e₂.sequence 0).packedLine)).arg with hA
  set ρ := value ∘ (l.traversal (sheets p φ e₂.sequence 0).packedLine).run with hρ
  refine ⟨hR, ⟨hf, run_valid hR, run_inj hR, h.ok.diff, h.ok.cont, h.ok.inj, hl.1.1.2.2.2.2, kp_mono hR,
    fun u hu => ?_, fun s hs z hz => h.ext hf hR (fun w hw c k hk => hP.sep hl.1 hw c hk) hs hz,
    fun z hz c k hk => hP.sep hl.1 hz c hk, h.start hR, fun s s' h0 hss _ _ => ?_⟩, fun t ht => (Trip.pos_spec ht).2,
    Trip.curve hR h⟩
  · rw [run_eq hu]; exact (Trip.pos_spec (kp_mem hR hu)).2
  · have h0' := h0.trans hss
    obtain ⟨hx, hx'⟩ := hs s h0
    obtain ⟨hy, hy'⟩ := hs s' h0'
    set y := Φ (cp s') with hyd
    have hlt : ∀ u : ℝ, 0 ≤ u → u ≤ s → Φ (cp u) < y := fun u hu hus =>
      hΦ.mono (Ico_subset_Icc_self (cp_mem hu)) (Ico_subset_Icc_self (cp_mem s'.2))
        (cp_lt hu (hus.trans_lt (by exact_mod_cast hss)))
    have hdom : ∀ u ∈ Icc (0 : ℝ) s, (Φ (cp u), y) ∈ secantDomain (Ico (0 : ℝ) 1) := fun u hu =>
      ⟨⟨(hΦ.maps (Ico_subset_Icc_self (cp_mem hu.1))).1, (hlt u hu.1 hu.2).trans hy.2⟩, Ioo_subset_Ico_self hy,
        hlt u hu.1 hu.2⟩
    refine ⟨fun u => A (Φ (cp u)) y, ?_, fun u hu => ?_, ?_, ?_⟩
    · refine ContinuousOn.comp (g := Function.uncurry A) hA1.1 (ContinuousOn.prodMk ?_ continuousOn_const) hdom
      exact hΦ.cont.comp (cp_cont.mono fun u hu => hu.1) fun u hu => Ico_subset_Icc_self (cp_mem hu.1)
    · have h1 := hA1.2 _ (hdom u hu)
      rw [hX, hX, Real.coe_toNNReal _ hu.1]
      exact h1
    · have h1 := hA2 y hy
      have h2 : Φ (cp 0) = 0 := by rw [show cp 0 = 0 by simp [cp], hΦ.zero]
      rw [hX, hX, NNReal.coe_zero, h2]
      show A (Φ (cp 0)) y = _
      rw [h2]
      exact h1
    · have hxy : Φ (cp s) < y := hlt s s.2 le_rfl
      have hI := (sheet_line hf p φ 0).1
      have h1 := hup (Φ (cp s)) hx y hy hxy _ (by rw [hI]; trivial) _ (by rw [hI]; trivial)
        ((h.time_lt hx hy).2 hxy) (h.trav.lift _ hx).symm (h.trav.lift _ hy).symm
      rw [(sheet_line hf p φ 0).2.2, hx', hy'] at h1
      rw [h1, hX, hX]
      rfl

/-- The statement `RunCross` holds. -/
theorem runCross : RunCross := run_cross

end IGBlueprint.Lib.N29_8Geo
