import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N28_2FinTrackC
import IGBlueprint.Lib.N27_1FinSecant

/-!
# Node 28.2: the passage of one ray

For a fine ray the frozen passage `Passage.fromRay` has local arcs at every live time
(`Fine.isPath`), it is continuous on its own clock, fresh intervals are dense
(`Fine.exists_fresh`), and marks on a sheet persist along an arc (`Fine.marked_persist`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.N29_1

variable {V : Window} {γ : Ray}

theorem alive_eq (γ : Ray) (V : Window) : Alive V γ = {t | Ray.live V γ t} := rfl

theorem isOpen_alive (h : N25_6Fin.Walks V γ) : IsOpen (Alive V γ) := isOpen_iff_mem_nhds.2 fun _ ht => by
  obtain ⟨n, hn⟩ := h.level ht
  filter_upwards [Iio_mem_nhds hn] with s hs using ⟨n, le_of_lt hs⟩

theorem low_alive {t : ℝ} (ht : t ∈ Alive V γ) : Iic t ⊆ Alive V γ := fun s hs => by
  obtain ⟨n, hn⟩ := ht
  exact ⟨n, le_trans hs hn⟩

/-- The ordinary geometry of node 23.1 at a live time. -/
theorem Fine.at_live (h : Fine V γ) {T : ℝ} (hT : T ∈ Alive V γ) :
    ∃ n, T ≤ Ray.endTime V γ n ∧ (γ n).ordinaryTo T ∧ ∀ t ≤ T, posAt V γ t = (γ n).η t := by
  obtain ⟨n, hn⟩ := hT
  obtain ⟨h1, ⟨l, l1, l2, l3⟩, h3⟩ := h.ord n
  exact ⟨n, hn, ⟨fun s t hst ht => h1 s t hst (ht.trans hn),
    ⟨l, l1.mono (Iic_subset_Iic.2 hn), l2.mono (Iic_subset_Iic.2 hn), fun t ht => l3 t (ht.trans hn)⟩,
    fun t ht => h3 t (ht.trans hn)⟩, fun t ht => (h.walks.read (ht.trans hn)).2⟩

theorem Fine.ne_zero (h : Fine V γ) {t : ℝ} (ht : t ∈ Alive V γ) : posAt V γ t ≠ 0 := by
  obtain ⟨n, -, h1, h2⟩ := h.at_live ht
  rw [h2 t le_rfl]; exact (h1.2.2 t le_rfl).1

theorem Fine.logArc (h : Fine V γ) (j : ℤ) : LogArc (Alive V γ) (deck j ∘ Ray.logPath V γ) := by
  have hc : ContinuousOn (Ray.logPath V γ) (Alive V γ) := fun t ht =>
    (h.walks.continuousAt_logPath ht (h.ne_zero ht)).continuousWithinAt
  have he : ∀ t ∈ Alive V γ, Complex.exp (Ray.logPath V γ t) = posAt V γ t := fun t ht =>
    h.walks.exp_logPath ht (h.ne_zero ht)
  have hdeck : ∀ x y, deck j x = deck j y → x = y := fun x y hxy => add_right_cancel hxy
  refine ⟨isOpen_alive h.walks, fun t ht => low_alive ht, (hc.add continuousOn_const : _), ?_, ?_⟩
  · intro s hs t ht hst
    have hst' := hdeck _ _ hst
    wlog hle : s ≤ t generalizing s t
    · exact (this ht hs hst.symm hst'.symm (not_le.1 hle).le).symm
    obtain ⟨n, -, ⟨-, ⟨l, l1, l2, l3⟩, -⟩, h2⟩ := h.at_live ht
    have hsub : Iic t ⊆ Alive V γ := low_alive ht
    have key : ∀ u ∈ Iic t, ∃ m : ℤ, Ray.logPath V γ u - l u = m * (2 * Real.pi * Complex.I) :=
      fun u hu => by
        have : Complex.exp (Ray.logPath V γ u) = Complex.exp (l u) := by
          rw [he u (hsub hu), l3 u hu, h2 u hu]
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
        exact ⟨m, by rw [hm]; ring⟩
    have hd : ContinuousOn (fun u => (Ray.logPath V γ u - l u).im) (Iic t) :=
      Complex.continuous_im.comp_continuousOn ((hc.mono hsub).sub l1)
    have h3 : (Ray.logPath V γ s - l s).im = (Ray.logPath V γ t - l t).im := by
      refine connected_turn_constant isPreconnected_Iic hd (fun u hu => ?_) hle
        (mem_Iic.2 le_rfl)
      obtain ⟨m, hm⟩ := key u hu
      exact ⟨m, by rw [hm]; simp [fullTurn]⟩
    have h4 : ∀ u ∈ Iic t, (Ray.logPath V γ u - l u).re = 0 := fun u hu => by
      obtain ⟨m, hm⟩ := key u hu
      rw [hm]; simp
    have h5 : Ray.logPath V γ s - l s = Ray.logPath V γ t - l t :=
      Complex.ext (by rw [h4 s hle, h4 t (mem_Iic.2 le_rfl)]) h3
    rw [hst'] at h5
    exact l2 hle (mem_Iic.2 le_rfl) (sub_right_injective h5)
  · have hw := h.walks
    have h0 : Ray.endTime V γ 0 ∈ Alive V γ := endTime_alive 0
    have h1 : Tendsto (posAt V γ) atBot (𝓝 0) := by
      refine (hw.geo 0).1.congr' ?_
      filter_upwards [Iic_mem_atBot (Ray.endTime V γ 0)] with t ht
      exact (hw.read ht).2.symm
    have h2 : Tendsto (fun t => Real.log ‖posAt V γ t‖) atBot atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using h1.norm
      · filter_upwards [Iic_mem_atBot (Ray.endTime V γ 0)] with t ht
        exact norm_pos_iff.2 (h.ne_zero (low_alive h0 ht))
    refine h2.congr' ?_
    filter_upwards [Iic_mem_atBot (Ray.endTime V γ 0)] with t ht
    rw [← he t (low_alive h0 ht), Complex.norm_exp, Real.log_exp]
    simp [deck, fullTurn]

/-- `project_localArc_of_logSecants` on an open set of live times. -/
theorem localArc_of_logArc {a : Passage} (ha : LogArc a.I a.pos) (harg : a.arg = logSecants a.I a.pos)
    (z : ℂ) {s : ℝ} (hs : s ∈ a.I) : (a.project z).localArc s := by
  have h := ha.spec.1
  rw [← harg] at h
  obtain ⟨ε, hε, hpos⟩ := exp_slope_pos
  let r := min 1 (ε / 3)
  have hr : 0 < r := lt_min one_pos (by linarith)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrε : r ≤ ε / 3 := min_le_right _ _
  have hcs : ContinuousAt a.pos s := ha.cont.continuousAt (ha.op.mem_nhds hs)
  obtain ⟨δ₁, hδ₁, hδc⟩ := Metric.continuousAt_iff.1 hcs r hr
  obtain ⟨δ₂, hδ₂, hδI⟩ := Metric.isOpen_iff.1 ha.op s hs
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let J := Icc (s - δ / 2) (s + δ / 2)
  have hdist : ∀ t ∈ J, dist t s < δ := fun t ht => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hJ : J ⊆ a.I := fun t ht => hδI ((hdist t ht).trans_le (min_le_right _ _))
  have hrad (t : ℝ) (ht : t ∈ J) : dist (a.pos t) (a.pos s) < r :=
    hδc ((hdist t ht).trans_le (min_le_left _ _))
  have hJball : MapsTo a.pos J (Metric.ball (a.pos s) 1) := fun t ht => (hrad t ht).trans_le hr₁
  have hcJ : ContinuousOn a.pos J := ha.cont.mono hJ
  have hpc : ContinuousOn (a.project z).pos J :=
    (Complex.continuous_exp.comp_continuousOn hcJ).add continuousOn_const
  have hinj : InjOn (a.project z).pos J := fun x hx y hy hxy =>
    ha.inj (hJ hx) (hJ hy) (exp_injOn_ball _ (hJball hx) (hJball hy) (add_right_cancel hxy))
  have hsub : secantDomain J ⊆ secantDomain a.I := fun p hp => ⟨hJ hp.1, hJ hp.2.1, hp.2.2⟩
  let d := fun p : ℝ × ℝ => a.pos p.2 - a.pos p.1
  let q := fun p => (Complex.exp (d p) - 1) / d p
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => a.pos p.1) (secantDomain J) :=
    hcJ.comp continuousOn_fst fun p hp => hp.1
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => a.pos p.2) (secantDomain J) :=
    hcJ.comp continuousOn_snd fun p hp => hp.2.1
  have hdc : ContinuousOn d (secantDomain J) := hc2.sub hc1
  have hdne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : d p ≠ 0 :=
    sub_ne_zero.2 fun he => hp.2.2.ne' (ha.inj (hJ hp.2.1) (hJ hp.1) he)
  have hdlt (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : ‖d p‖ < ε := by
    calc
      ‖d p‖ ≤ dist (a.pos p.2) (a.pos s) + dist (a.pos p.1) (a.pos s) := by
        simpa [d, dist_eq_norm, norm_sub_rev] using dist_triangle (a.pos p.2) (a.pos s) (a.pos p.1)
      _ < ε := by linarith [hrad p.2 hp.2.1, hrad p.1 hp.1]
  have hqc : ContinuousOn q (secantDomain J) :=
    ((Complex.continuous_exp.comp_continuousOn hdc).sub continuousOn_const).div hdc hdne
  have hqpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (q p).re := hpos _ (hdlt p hp) (hdne p hp)
  have hqarg : ContinuousOn (fun p => (q p).arg) (secantDomain J) :=
    Complex.continuousOn_arg.comp hqc fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hqpos p hp))
  have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
      (a.project z).arg p.1 p.2 = a.arg p.1 p.2 + ((a.pos p.1).im + (q p).arg) := by
    have : a.pos p.1 ≠ a.pos p.2 := fun he => hdne p hp (sub_eq_zero.2 he.symm)
    simp [Passage.project, expTurn, q, d, this]
  refine ⟨δ / 2, by linarith, hJ, hpc, hinj, ?_, fun p hp => ?_⟩
  · exact ((h.1.mono hsub).add ((Complex.continuous_im.comp_continuousOn hc1).add
      hqarg)).congr hrewrite
  · rw [hrewrite p hp]
    have heq : (a.project z).pos p.2 - (a.project z).pos p.1 =
        d p * (Complex.exp (a.pos p.1) * q p) := by
      change Complex.exp (a.pos p.2) + z - (Complex.exp (a.pos p.1) + z) = _
      have hne := hdne p hp
      dsimp only [d, q] at hne ⊢
      rw [Complex.exp_sub]
      field_simp [hne, Complex.exp_ne_zero]
      ring
    rw [heq]
    have hqne : q p ≠ 0 := fun he => by simpa [he] using hqpos p hp
    exact argOf_product (h.2 p (hsub hp))
      (argOf_product (argOf_exp_im _) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)

variable {U : Window} {z : ℂ} {p : Seed} {θ : ℝ} {j : ℤ}

theorem Fine.isPath (h : Fine (around U z) γ) : IsPath (Passage.fromRay U z γ p θ j) :=
  ⟨ordConnected_alive, fun _ hs =>
    localArc_of_logArc (a := Passage.logLine (around U z) γ p θ j) (h.logArc j) rfl z hs⟩

theorem Fine.pos_eq (h : Fine (around U z) γ) {t : ℝ} (ht : t ∈ Alive (around U z) γ) :
    (Passage.fromRay U z γ p θ j).pos t = posAt (around U z) γ t + z := by
  show Complex.exp (deck j (Ray.logPath (around U z) γ t)) + z = _
  rw [N29_1.exp_deck, h.walks.exp_logPath ht (h.ne_zero ht)]

/-- The past up to a live time is relatively compact, and it only accumulates at the seed. -/
theorem Fine.earlier_subset (h : Fine (around U z) γ) {t : ℝ} (ht : t ∈ Alive (around U z) γ) :
    (Passage.fromRay U z γ p θ j).earlier t ⊆
      insert z ((Passage.fromRay U z γ p θ j).pos '' Iic t) := by
  obtain ⟨n, hn⟩ := ht
  have hsub : Iic t ⊆ Alive (around U z) γ := low_alive ⟨n, hn⟩
  have h1 : Tendsto (fun s => (γ n).η s + z) atBot (𝓝 z) := by
    simpa using (h.walks.geo n).1.add_const z
  have h2 : ContinuousOn (fun s => (γ n).η s + z) (Iic t) :=
    (h.walks.continuous_η n).continuousOn.add continuousOn_const
  have e : (Passage.fromRay U z γ p θ j).pos '' Iic t = (fun s => (γ n).η s + z) '' Iic t :=
    image_congr fun s hs => by
      rw [h.pos_eq (hsub hs), (h.walks.read (le_trans hs hn)).2]
  have hcl : IsClosed (insert z ((fun s => (γ n).η s + z) '' Iic t)) := by
    refine isClosed_of_closure_subset ?_
    rw [insert_eq, closure_union, closure_singleton]
    refine union_subset subset_union_left fun w hw => ?_
    rw [← insert_eq]
    by_cases hwz : w = z
    · exact hwz ▸ mem_insert _ _
    refine mem_insert_of_mem _ ?_
    obtain ⟨A, B, hA, hB, hAB⟩ := t2_separation_nhds hwz
    obtain ⟨m, hm⟩ := eventually_atBot.1 (h1.eventually hB)
    have h3 : (fun s => (γ n).η s + z) '' Iic t ⊆ B ∪ (fun s => (γ n).η s + z) '' Icc m t := by
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s m with hsm | hsm
      · exact Or.inl (hm s hsm)
      · exact Or.inr (mem_image_of_mem _ ⟨hsm, hs⟩)
    have h4 := closure_mono h3 hw
    rw [closure_union, (isCompact_Icc.image_of_continuousOn
      (h2.mono Icc_subset_Iic_self)).isClosed.closure_eq] at h4
    rcases h4 with h4 | ⟨s, hs, rfl⟩
    · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 h4 A hA
      exact absurd hy2 (disjoint_left.1 hAB hy1)
    · exact ⟨s, hs.2, rfl⟩
  refine closure_minimal ?_ ?_
  · exact (image_mono fun _ hs => hs.2).trans (subset_insert _ _)
  · rw [e]; exact hcl

/-! ### Fresh times -/

/-- A visit is fresh if the recent arc is simple and the earlier past stays away. -/
theorem fresh_of {a : Passage} (ha : IsPath a) {r t : ℝ} (hrt : r < t) (hr : r ∈ a.I) (ht : t ∈ a.I)
    (hi : InjOn a.pos (Icc r t)) (he : a.pos t ∉ a.earlier r) : a.fresh t := by
  refine ⟨ha.arc t ht, ⟨ht, mem_Iic.2 le_rfl⟩, fun N hN hc => ?_⟩
  have h1 : a.pos '' ((a.I ∩ Iic t) \ N) ⊆
      a.pos '' (a.I ∩ Iic r) ∪ a.pos '' (Icc r t \ interior N) := by
    rintro _ ⟨s, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    rcases le_total s r with h4 | h4
    · exact Or.inl ⟨s, ⟨h1, h4⟩, rfl⟩
    · exact Or.inr ⟨s, ⟨⟨h4, h2⟩, fun h5 => h3 (interior_subset h5)⟩, rfl⟩
  have h2 := closure_mono h1 hc
  have hK : IsCompact (Icc r t \ interior N) := isCompact_Icc.diff isOpen_interior
  rw [closure_union, (hK.image_of_continuousOn
    ((ha.contIcc hr ht).mono sdiff_subset)).isClosed.closure_eq] at h2
  rcases h2 with h2 | ⟨s, hs, h3⟩
  · exact he h2
  · have h4 : s = t := hi hs.1 ⟨hrt.le, le_rfl⟩ h3
    exact hs.2 (h4 ▸ mem_interior_iff_mem_nhds.2 hN)

theorem isClosed_earlier {a : Passage} {s : ℝ} : IsClosed (a.earlier s) := isClosed_closure

theorem earlier_mono {a : Passage} {r s : ℝ} (h : r ≤ s) : a.earlier r ⊆ a.earlier s :=
  closure_mono (image_mono fun _ hx => ⟨hx.1, hx.2.trans h⟩)

/-- **Fresh intervals are dense in the past of every live time.** -/
theorem Fine.exists_fresh (h : Fine (around U z) γ) {s₀ s : ℝ}
    (hs : s ∈ Alive (around U z) γ) (h0 : s₀ < s) :
    ∃ r u, s₀ < r ∧ r < u ∧ u < s ∧ (Passage.fromRay U z γ p θ j).freshInterval r u := by
  set a := Passage.fromRay U z γ p θ j with ha
  have hp : IsPath a := h.isPath
  obtain ⟨d, hd, hI, hc, hi, -⟩ := hp.arc s hs
  set s₁ := max s₀ (s - d) with hs₁
  have h1 : s₁ < s := max_lt h0 (by linarith)
  have hs1I : s₁ ∈ a.I := low_alive hs h1.le
  have hi' : InjOn a.pos (Icc s₁ s) := hi.mono (Icc_subset_Icc (le_max_right _ _) (by linarith))
  -- some time of the last arc leaves the past
  obtain ⟨t, ht, hte⟩ : ∃ t ∈ Ioo s₁ s, a.pos t ∉ a.earlier s₁ := by
    by_contra! hcon
    obtain ⟨n, hn, ho, hη⟩ := h.at_live hs
    set m := (s₁ + s) / 2 with hm
    have hm1 : s₁ < m := by linarith
    have hm2 : m < s := by linarith
    refine (ho.1 s₁ m hm1 hm2.le).1 fun w hw => ?_
    obtain ⟨u, hu, huw⟩ := hw
    have hcont : ContinuousOn (γ n).η (Icc s₁ m) := (h.walks.continuous_η n).continuousOn
    have e : (γ n).portion s₁ m = Curve.ofRaw (N27_3Fin.arcRaw (γ n).η s₁ m hm1.le hcont) :=
      N1_2.ofFun_eq_ofRaw fun _ => rfl
    have h5 : pt w ∈ ((γ n).portion s₁ m).trace := ⟨u, hu, huw⟩
    rw [e, N15_3G1Cut.trace_ofRaw] at h5
    obtain ⟨x, hx⟩ := h5
    have h6 : (γ n).η (s₁ + (m - s₁) * x) = w := OnePoint.coe_injective hx
    have h7 := N27_3Fin.affine_mem' hm1 x
    set q := s₁ + (m - s₁) * (x : ℝ) with hq
    have hqs : q ≤ s := h7.2.trans hm2.le
    have h8 : a.pos q ∈ a.earlier s₁ := by
      rcases h7.1.eq_or_lt with h9 | h9
      · rw [← h9]; exact subset_closure ⟨s₁, ⟨hs1I, mem_Iic.2 le_rfl⟩, rfl⟩
      · exact hcon q ⟨h9, h7.2.trans_lt hm2⟩
    have h9 := h.earlier_subset hs1I h8
    rw [ha, h.pos_eq (low_alive hs hqs), hη q hqs, h6] at h9
    rcases h9 with h9 | ⟨y, hy, h9⟩
    · exact Or.inl (by simpa using h9)
    · rw [h.pos_eq (low_alive hs1I hy), hη y (le_trans hy h1.le)] at h9
      exact Or.inr ⟨y, hy, add_right_cancel h9⟩
  have htI : t ∈ a.I := low_alive hs ht.2.le
  have h2 : ∀ᶠ r in 𝓝 t, a.pos r ∉ a.earlier s₁ ∧ r ∈ Ioo s₁ s :=
    ((localArc_cont (hp.arc t htI)).eventually (isClosed_earlier.isOpen_compl.mem_nhds hte)).and
      (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have h4 : ∀ r ∈ Icc t (t + ε / 2), a.pos r ∉ a.earlier s₁ ∧ r ∈ Ioo s₁ s := fun r hr => h3 (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])
  refine ⟨t, t + ε / 2, (le_max_left _ _).trans_lt ht.1, by linarith,
    (h4 _ ⟨by linarith, le_rfl⟩).2.2, by linarith, fun r hr => low_alive hs (h4 r hr).2.2.le,
    fun r hr => ?_⟩
  exact fresh_of hp (h4 r hr).2.1 hs1I (low_alive hs (h4 r hr).2.2.le)
    (hi'.mono (Icc_subset_Icc le_rfl (h4 r hr).2.2.le)) (h4 r hr).1

/-! ### Marks -/

theorem Fine.atPoint_eq (h : Fine (around U z) γ) {t : ℝ} (ht : t ∈ Alive (around U z) γ) :
    Ray.atPoint U z γ t = (Passage.fromRay U z γ p θ j).pos t := (h.pos_eq ht).symm

/-- A mark on a sheet persists along an arc inside the window of the sheet. -/
theorem Fine.marked_persist {O : Window} {l : Sheet} (h : Fine (around U l.z) γ) (hl : l.over O)
    {K : Set ℝ} (hK : IsPreconnected K) (hKI : K ⊆ Alive (around U l.z) γ)
    (hO : ∀ r ∈ K, (Passage.fromRay U l.z γ p θ j).pos r ∈ points O) {s t : ℝ} (hs : s ∈ K)
    (ht : t ∈ K) (hm : l.marked U γ s j) : l.marked U γ t j := by
  set a := Passage.fromRay U l.z γ p θ j with ha
  let f : ℝ → ℂ := fun r => l.log (a.pos r) - deck j (Ray.logPath (around U l.z) γ r)
  have hc : ContinuousOn f K := by
    refine ContinuousOn.sub (hl.1.continuousOn.comp ?_ hO) ((h.logArc j).cont.mono hKI)
    exact fun r hr => (localArc_cont ((h.isPath (p := p) (θ := θ) (j := j)).arc r
      (hKI hr))).continuousWithinAt
  have key : ∀ r ∈ K, ∃ m : ℤ, f r = m * (2 * Real.pi * Complex.I) := fun r hr => by
    have h1 : Complex.exp (l.log (a.pos r)) =
        Complex.exp (deck j (Ray.logPath (around U l.z) γ r)) := by
      rw [hl.2 _ (hO r hr), N29_1.exp_deck, h.walks.exp_logPath (hKI hr) (h.ne_zero (hKI hr)), ha,
        h.pos_eq (hKI hr)]
      ring
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨m, by simp only [f]; rw [hm]; ring⟩
  have h2 : (f s).im = (f t).im := by
    refine connected_turn_constant hK (Complex.continuous_im.comp_continuousOn hc)
      (fun r hr => ?_) hs ht
    obtain ⟨m, hm⟩ := key r hr
    exact ⟨m, by simp only [Function.comp_apply]; rw [hm]; simp [fullTurn]⟩
  have h3 : f s = 0 := by
    have hm' : l.log (Ray.atPoint U l.z γ s) = deck j (Ray.logPath (around U l.z) γ s) := hm
    rw [h.atPoint_eq (p := p) (θ := θ) (j := j) (hKI hs)] at hm'
    exact sub_eq_zero.2 hm'
  have h4 : f t = 0 := by
    obtain ⟨m, hm⟩ := key t ht
    refine Complex.ext ?_ ?_
    · rw [hm]; simp
    · rw [← h2, h3]
  show l.log (Ray.atPoint U l.z γ t) = deck j (Ray.logPath (around U l.z) γ t)
  rw [h.atPoint_eq (p := p) (θ := θ) (j := j) (hKI ht)]
  exact sub_eq_zero.1 h4

end IGBlueprint.Lib.N28_2Fin
