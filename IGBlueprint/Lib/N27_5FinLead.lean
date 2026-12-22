import IGBlueprint.Lib.N27_5FinGateB

/-!
# Node 27.5: a passage led by a gate line through a chart

`Lead k C a v τ s₀ s₁ n`: on `(s₀, s₁]` the passage `a` is the image under the gate chart `C` of the gate
line `v` run with the clock `τ` from its root, with the same real heights. The arguments are compared for
nearby pairs of times only: the argument of a projected passage is not continuous on long stretches.
`model a v τ C n` is the passage with the argument read from the gate line on all pairs; `Lead.view` reads
it in the form of node 27.3, and near the diagonal it is `a` (`Lead.near`, `localArc_congr`, `gap_near`). `carry_gap`, `carry_signed`, `carry_onSide`, `carry_noCommon` move the facts at a contact of
two gate lines to the passages, `carry_cross` and `carry_sameIn` go back and forth.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- The passage `a` follows the gate line `v` through the chart. -/
structure Lead (k : ℝ) (C : GateChart) (a v : Passage) (τ : ℝ → ℝ) (s₀ s₁ : ℝ) (n : ℤ) : Prop where
  lt : s₀ < s₁
  sub : Ioc s₀ s₁ ⊆ a.I
  cont : ContinuousOn τ (Icc s₀ s₁)
  mono : StrictMonoOn τ (Icc s₀ s₁)
  zero : τ s₀ = 0
  gate : v.gateArc (τ s₁)
  cap : ∀ r ∈ Ioc s₀ s₁, v.pos (τ r) ∈ points C.cap
  pos : ∀ r ∈ Ioc s₀ s₁, C.map (v.pos (τ r)) = a.pos r
  arg : ∀ r ∈ Ioc s₀ s₁, ∀ᶠ q in 𝓝 (r, r), q.1 ∈ Ioc s₀ s₁ → q.2 ∈ Ioc s₀ s₁ → q.1 < q.2 →
    a.arg q.1 q.2 = v.arg (τ q.1) (τ q.2) + C.turn (v.pos (τ q.1)) (v.pos (τ q.2)) + n * fullTurn
  off : a.offset + n * period k = v.offset

variable {k : ℝ} {C : GateChart} {a b v w : Passage} {τ σ : ℝ → ℝ} {s₀ s₁ t₀ t₁ s t x y : ℝ} {m n : ℤ}

/-- The passage `a` with the argument read from the gate line. -/
def model (a v : Passage) (τ : ℝ → ℝ) (C : GateChart) (n : ℤ) : Passage :=
  { a with arg := fun u w => v.arg (τ u) (τ w) + C.turn (v.pos (τ u)) (v.pos (τ w)) + n * fullTurn }

/-- Local arcs only look at the argument near the diagonal. -/
theorem localArc_congr {a a' : Passage} {s : ℝ} (hI : a'.I = a.I) (hp : a'.pos = a.pos)
    (h : ∀ᶠ q in 𝓝 (s, s), q.1 < q.2 → a'.arg q.1 q.2 = a.arg q.1 q.2) (ha : a.localArc s) : a'.localArc s := by
  obtain ⟨d, hd, h1, h2, h3, h4⟩ := ha
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hm : 0 < min d (ε / 2) := lt_min hd (by linarith)
  have hsub : Icc (s - min d (ε / 2)) (s + min d (ε / 2)) ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (ε / 2)]) (by linarith [min_le_left d (ε / 2)])
  have hball : ∀ u ∈ Icc (s - min d (ε / 2)) (s + min d (ε / 2)), dist u s < ε := fun u hu => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_right d (ε / 2)]
  have key : ∀ q ∈ secantDomain (Icc (s - min d (ε / 2)) (s + min d (ε / 2))), a'.arg q.1 q.2 = a.arg q.1 q.2 :=
    fun q hq => h5 q (by rw [mem_ball, Prod.dist_eq]; exact max_lt (hball _ hq.1) (hball _ hq.2.1)) hq.2.2
  refine ⟨_, hm, hI ▸ hsub.trans h1, hp ▸ h2.mono hsub, hp ▸ h3.mono hsub, ?_, fun q hq => ?_⟩
  · exact (h4.1.mono fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩).congr key
  · rw [key q hq, hp]; exact h4.2 q ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩

/-- Gaps only look at the arguments near the diagonal. -/
theorem gap_near {a a' b b' : Passage} {s t : ℝ} (hp : a'.pos = a.pos) (hp' : b'.pos = b.pos)
    (ho : a'.offset = a.offset) (ho' : b'.offset = b.offset)
    (h : ∀ᶠ q in 𝓝 (s, s), q.1 < q.2 → a'.arg q.1 q.2 = a.arg q.1 q.2)
    (h' : ∀ᶠ q in 𝓝 (t, t), q.1 < q.2 → b'.arg q.1 q.2 = b.arg q.1 q.2) (f : Flattening) (e : Side) (k d : ℝ) :
    f.gap e a' b' k s t d ↔ f.gap e a b k s t d := by
  have h1 : ∀ᶠ u in 𝓝[>] s, f.angle a' s u = f.angle a s u := by
    have h2 : Tendsto (fun u : ℝ => (s, u)) (𝓝[>] s) (𝓝 (s, s)) :=
      (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually h, self_mem_nhdsWithin] with u hu hsu
    unfold Flattening.angle; rw [hu hsu, hp]
  have h3 : ∀ᶠ u in 𝓝[<] t, f.angle b' u t = f.angle b u t := by
    have h2 : Tendsto (fun u : ℝ => (u, t)) (𝓝[<] t) (𝓝 (t, t)) :=
      (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually h', self_mem_nhdsWithin] with u hu hsu
    unfold Flattening.angle; rw [hu hsu, hp']
  unfold Flattening.gap Flattening.branches
  rw [ho, ho', hp']
  refine exists_congr fun M => exists_congr fun N => and_congr_left fun _ => and_congr ?_ ?_
  · exact eventually_congr (h1.mono fun u hu => by rw [hu])
  · exact eventually_congr (h3.mono fun u hu => by rw [hu])

theorem GoodLine.cont (h : GoodLine v x) : ContinuousOn v.pos (Ico 0 1) := by
  obtain ⟨⟨Γ, ζ, ρ, hr⟩, -⟩ := h; exact hr.posCont

theorem GoodLine.inj (h : GoodLine v x) : InjOn v.pos (Ico 0 1) := by
  obtain ⟨⟨Γ, ζ, ρ, hr⟩, -⟩ := h; exact hr.posInj

theorem GoodLine.localArc (h : GoodLine v x) (hs : s ∈ Ioo (0 : ℝ) 1) : v.localArc s := by
  obtain ⟨⟨Γ, ζ, ρ, hr⟩, -⟩ := h; exact hr.localArc hs

theorem GoodLine.I (h : GoodLine v x) : v.I = Ioo 0 1 := by
  obtain ⟨⟨Γ, ζ, ρ, hr⟩, -⟩ := h; exact hr.I

namespace Lead

theorem maps (h : Lead k C a v τ s₀ s₁ n) {r : ℝ} (hr : r ∈ Icc s₀ s₁) : τ r ∈ Icc 0 (τ s₁) := by
  rw [← h.zero]
  exact ⟨h.mono.monotoneOn ⟨le_rfl, h.lt.le⟩ hr hr.1, h.mono.monotoneOn hr ⟨h.lt.le, le_rfl⟩ hr.2⟩

theorem maps' (h : Lead k C a v τ s₀ s₁ n) {r : ℝ} (hr : r ∈ Icc s₀ s₁) : τ r ∈ Ico (0 : ℝ) 1 :=
  ⟨(h.maps hr).1, (h.maps hr).2.trans_lt h.gate.2.1⟩

theorem pos_of (h : Lead k C a v τ s₀ s₁ n) {r : ℝ} (hr : r ∈ Ioc s₀ s₁) : 0 < τ r := by
  rw [← h.zero]; exact h.mono ⟨le_rfl, h.lt.le⟩ (Ioc_subset_Icc_self hr) hr.1

theorem mem (h : Lead k C a v τ s₀ s₁ n) {r : ℝ} (hr : r ∈ Ioc s₀ s₁) : τ r ∈ Ioo (0 : ℝ) 1 :=
  ⟨h.pos_of hr, (h.maps' (Ioc_subset_Icc_self hr)).2⟩

theorem arc (h : Lead k C a v τ s₀ s₁ n) {r : ℝ} (hr : r ∈ Ioc s₀ s₁) : v.gateArc (τ r) := by
  have h1 := (h.maps (Ioc_subset_Icc_self hr)).2
  exact ⟨h.pos_of hr, (h.mem hr).2, h.gate.2.2.1.mono (Icc_subset_Icc le_rfl h1),
    h.gate.2.2.2.mono (Ioc_subset_Ioc le_rfl h1) subset_rfl⟩

theorem up (h : Lead k C a v τ s₀ s₁ n) {r : ℝ} (hr : r ∈ Ioc s₀ s₁) : v.pos (τ r) ∈ H :=
  (h.arc hr).2.2.2 ⟨h.pos_of hr, le_rfl⟩

/-- A shorter piece with the same start. -/
theorem shorten (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioc s₀ s₁) : Lead k C a v τ s₀ s n := by
  have h1 : Ioc s₀ s ⊆ Ioc s₀ s₁ := Ioc_subset_Ioc le_rfl hs.2
  have h2 : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hs.2
  exact ⟨hs.1, h1.trans h.sub, h.cont.mono h2, h.mono.mono h2, h.zero, h.arc hs, fun r hr => h.cap r (h1 hr),
    fun r hr => h.pos r (h1 hr), fun r hr => (h.arg r (h1 hr)).mono fun _ hq a b => hq (h1 a) (h1 b), h.off⟩

/-- Near the diagonal the passage is its model. -/
theorem near (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) :
    ∀ᶠ q in 𝓝 (s, s), q.1 < q.2 → (model a v τ C n).arg q.1 q.2 = a.arg q.1 q.2 := by
  have h1 : ∀ᶠ u in 𝓝 s, u ∈ Ioc s₀ s₁ :=
    mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Ioc_self
  filter_upwards [h.arg s (Ioo_subset_Ioc_self hs), h1.prod_nhds h1] with q hq h2 h3
  exact (hq h2.1 h2.2 h3).symm

theorem near_gt (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) : ∀ᶠ u in 𝓝[>] s,
    a.arg s u = v.arg (τ s) (τ u) + C.turn (v.pos (τ s)) (v.pos (τ u)) + n * fullTurn := by
  have h2 : Tendsto (fun u : ℝ => (s, u)) (𝓝[>] s) (𝓝 (s, s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually (h.near hs), self_mem_nhdsWithin] with u hu hsu using (hu hsu).symm

theorem near_lt (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) : ∀ᶠ u in 𝓝[<] s,
    a.arg u s = v.arg (τ u) (τ s) + C.turn (v.pos (τ u)) (v.pos (τ s)) + n * fullTurn := by
  have h2 : Tendsto (fun u : ℝ => (u, s)) (𝓝[<] s) (𝓝 (s, s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually (h.near hs), self_mem_nhdsWithin] with u hu hsu using (hu hsu).symm

/-- **The view of node 27.3**, of the model. -/
theorem view (h : Lead k C a v τ s₀ s₁ n) (hv : GoodLine v x) :
    View C.map C.turn (model a v τ C n) (v.pos ∘ τ) (fun u w => v.arg (τ u) (τ w)) n s₀ s₁ := by
  obtain ⟨⟨Γ, ζ, ρ, hr⟩, h0, him⟩ := hv
  have hm : MapsTo τ (Icc s₀ s₁) (Ico 0 1) := fun r hr => h.maps' hr
  refine ⟨h.lt, h.sub, hr.posCont.comp h.cont hm, hr.posInj.comp h.mono.injOn hm, ?_,
    fun u hu => h.up hu, fun u hu => (h.pos u hu).symm, ⟨?_, fun q hq => ?_⟩, fun u hu => ?_, fun _ _ _ _ _ => rfl⟩
  · show (v.pos (τ s₀)).im = 0
    rw [h.zero, h0]; simp
  · refine hr.sec.1.comp (f := fun q : ℝ × ℝ => (τ q.1, τ q.2)) ?_ fun q hq =>
      ⟨hm hq.1, hm hq.2.1, h.mono hq.1 hq.2.1 hq.2.2⟩
    exact (h.cont.comp continuousOn_fst fun q hq => hq.1).prodMk
      (h.cont.comp continuousOn_snd fun q hq => hq.2.1)
  · exact hr.sec.2 (τ q.1, τ q.2) ⟨hm hq.1, hm hq.2.1, h.mono hq.1 hq.2.1 hq.2.2⟩
  · show v.arg (τ s₀) (τ u) ∈ Icc 0 π
    rw [h.zero, hr.start _ (h.mem hu), h0]
    refine ⟨Complex.arg_nonneg_iff.2 ?_, Complex.arg_le_pi _⟩
    have := him _ (h.maps' (Ioc_subset_Icc_self hu))
    simpa using this

theorem localArc (h : Lead k C a v τ s₀ s₁ n) (hv : GoodLine v x) (hφ : IsChart C.map C.turn)
    (hs : s ∈ Ioo s₀ s₁) : a.localArc s :=
  localArc_congr (a := model a v τ C n) rfl rfl ((h.near hs).mono fun _ h1 h2 => (h1 h2).symm)
    ((h.view hv).localArc hφ hs)

/-- A lead gives the frozen `carries`. -/
theorem carries (h : Lead k C a v τ s₀ s₁ n) (hv : v.I = Ioo 0 1) (hs : s ∈ Ioo s₀ s₁) :
    C.carries k a s v (τ s) := by
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h.near hs)
  have h1 : Ioo s₀ s₁ ∩ ball s ε ⊆ Ioc s₀ s₁ := inter_subset_left.trans Ioo_subset_Ioc_self
  have h2 : Ioo s₀ s₁ ∩ ball s ε ⊆ Icc s₀ s₁ := inter_subset_left.trans Ioo_subset_Icc_self
  refine ⟨h.arc (Ioo_subset_Ioc_self hs), Ioo s₀ s₁ ∩ ball s ε, inter_mem (Ioo_mem_nhds hs.1 hs.2)
    (ball_mem_nhds _ hε), h1.trans h.sub, τ, rfl, fun r hr => ?_,
    h.mono.mono h2, h.cont.mono h2, fun r hr => ⟨h.cap r (h1 hr), h.pos r (h1 hr)⟩, fun r hr r' hr' hrr => ?_⟩
  · rw [hv]; exact h.mem (h1 hr)
  · have h6 := h5 (r, r') (by rw [mem_ball, Prod.dist_eq]; exact max_lt hr.2 hr'.2) hrr
    rw [← h6]
    show a.offset + chi k * (v.arg (τ r) (τ r') + C.turn (v.pos (τ r)) (v.pos (τ r')) + n * fullTurn) = _
    rw [← h.off, period_eq_chi]
    ring

theorem tendsto (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) : ContinuousAt τ s :=
  h.cont.continuousAt (Icc_mem_nhds hs.1 hs.2)

theorem tendsto_gt (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) :
    Tendsto τ (𝓝[>] s) (𝓝[>] (τ s)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.tendsto hs).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs.2] with u hu
  exact h.mono (Ioo_subset_Icc_self hs) ⟨hs.1.le.trans hu.1.le, hu.2.le⟩ hu.1

theorem tendsto_lt (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) :
    Tendsto τ (𝓝[<] s) (𝓝[<] (τ s)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.tendsto hs).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs.1] with u hu
  exact h.mono ⟨hu.1.le, hu.2.le.trans hs.2.le⟩ (Ioo_subset_Icc_self hs) hu.2

theorem image_Ioo (h : Lead k C a v τ s₀ s₁ n) {p q : ℝ} (hp : s₀ ≤ p) (hpq : p < q) (hq : q ≤ s₁) :
    τ '' Ioo p q = Ioo (τ p) (τ q) := by
  have hsub : Icc p q ⊆ Icc s₀ s₁ := Icc_subset_Icc hp hq
  refine subset_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨h.mono (hsub ⟨le_rfl, hpq.le⟩) (hsub (Ioo_subset_Icc_self hu)) hu.1,
      h.mono (hsub (Ioo_subset_Icc_self hu)) (hsub ⟨hpq.le, le_rfl⟩) hu.2⟩
  · obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hpq.le (h.cont.mono hsub) (Ioo_subset_Icc_self hz)
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, rfl⟩
    · rintro rfl; exact lt_irrefl _ hz.1
    · rintro rfl; exact lt_irrefl _ hz.2

theorem map_lt (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) : map τ (𝓝[<] s) = 𝓝[<] (τ s) := by
  refine le_antisymm (h.tendsto_lt hs) fun S hS => ?_
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs.1).1 hS
  have hl' : max l s₀ < s := max_lt hl hs.1
  refine mem_of_superset (Ioo_mem_nhdsLT (h.mono ⟨le_max_right _ _, hl'.le.trans hs.2.le⟩
    (Ioo_subset_Icc_self hs) hl')) ?_
  rw [← h.image_Ioo (le_max_right _ _) hl' hs.2.le]
  exact image_subset_iff.2 fun u hu => hsub ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩

theorem map_gt (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) : map τ (𝓝[>] s) = 𝓝[>] (τ s) := by
  refine le_antisymm (h.tendsto_gt hs) fun S hS => ?_
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hs.2).1 hS
  have hl' : s < min l s₁ := lt_min hl hs.2
  refine mem_of_superset (Ioo_mem_nhdsGT (h.mono (Ioo_subset_Icc_self hs)
    ⟨hs.1.le.trans hl'.le, min_le_right _ _⟩ hl')) ?_
  rw [← h.image_Ioo hs.1.le hl' (min_le_right _ _)]
  exact image_subset_iff.2 fun u hu => hsub ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩

/-- A straightening of the gate line straightens the reading. -/
theorem straight (h : Lead k C a v τ s₀ s₁ n) (hv : v.localArc (τ s)) (hs : s ∈ Ioo s₀ s₁)
    {F : Flattening} (hF : F.straight v (τ s)) : ∃ d₀ > 0, ∀ d, 0 < d → d ≤ d₀ →
      Icc (s - d) (s + d) ⊆ Ioo s₀ s₁ ∧ Straight F.F (v.pos ∘ τ) s d := by
  obtain ⟨d₁, hd₁, h1⟩ := straight_of hF hv
  obtain ⟨-, h2, -⟩ := h1 d₁ hd₁ le_rfl
  have h3 : ∀ᶠ u in 𝓝 s, u ∈ Ioo s₀ s₁ ∧ τ u ∈ Icc (τ s - d₁) (τ s + d₁) :=
    (show ∀ᶠ u in 𝓝 s, u ∈ Ioo s₀ s₁ from Ioo_mem_nhds hs.1 hs.2).and
      ((h.tendsto hs) (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨d₀, hd₀, h4⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h3
  refine ⟨d₀, hd₀, fun d hd hdd => ?_⟩
  have h5 : ∀ u ∈ Icc (s - d) (s + d), u ∈ Ioo s₀ s₁ ∧ τ u ∈ Icc (τ s - d₁) (τ s + d₁) := fun u hu =>
    h4 (by rw [Real.closedBall_eq_Icc]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  exact ⟨fun u hu => (h5 u hu).1, hd, h2.zero, fun u hu w hw huw => h2.mono (h5 u hu).2 (h5 w hw).2
    (h.mono (Ioo_subset_Icc_self (h5 u hu).1) (Ioo_subset_Icc_self (h5 w hw).1) huw),
    fun u hu => h2.real _ (h5 u hu).2⟩

end Lead

section Pair

variable (hφ : IsChart C.map C.turn) (ha : Lead k C a v τ s₀ s₁ m) (hb : Lead k C b w σ t₀ t₁ n)
  (hv : GoodLine v x) (hw : GoodLine w y) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
include hφ ha hb hs ht

theorem contact_iff : a.pos s = b.pos t ↔ v.pos (τ s) = w.pos (σ t) := by
  have h1 := Ioo_subset_Ioc_self hs
  have h2 := Ioo_subset_Ioc_self ht
  rw [← ha.pos s h1, ← hb.pos t h2]
  exact ⟨fun h => hφ.inj (ha.up h1) (hb.up h2) h, fun h => by rw [h]⟩

/-- The contact of the gate lines. -/
theorem gate_contact (h : a.pos s = b.pos t) : (τ s, σ t) ∈ v.gateContacts w :=
  ⟨ha.arc (Ioo_subset_Ioc_self hs), hb.arc (Ioo_subset_Ioc_self ht), (contact_iff hφ ha hb hs ht).1 h⟩

include hv hw

theorem paired (h : a.pos s = b.pos t) : a.pairedAt b s t :=
  ⟨ha.localArc hv hφ hs, hb.localArc hw hφ ht, h⟩

theorem gate_paired (h : a.pos s = b.pos t) : v.pairedAt w (τ s) (σ t) :=
  ⟨hv.localArc (ha.mem (Ioo_subset_Ioc_self hs)), hw.localArc (hb.mem (Ioo_subset_Ioc_self ht)),
    (contact_iff hφ ha hb hs ht).1 h⟩

/-- Sides at the contact, read on both levels, along the incoming passage. -/
theorem sides (h : a.pos s = b.pos t) {F f : Flattening} (hF : F.straight v (τ s)) (hf : f.straight a s) :
    ∀ᶠ u in 𝓝 t, ∀ e : Side, (0 < F.height e w (σ u) ↔ 0 < f.height e b u) := by
  have hp := gate_paired hφ ha hb hv hw hs ht h
  obtain ⟨d₀, hd₀, h1⟩ := ha.straight hp.1 hs hF
  obtain ⟨-, hS⟩ := h1 d₀ hd₀ le_rfl
  have key := (ha.view hv).side_iff hφ hs hf hF.1 hS
  have hc : Tendsto (fun u => w.pos (σ u)) (𝓝 t) (𝓝 ((v.pos ∘ τ) s)) := by
    have h2 : ContinuousAt w.pos (σ t) := localArc_continuousAt hp.2.1
    have h3 := h2.tendsto.comp (hb.tendsto ht)
    rw [show (v.pos ∘ τ) s = w.pos (σ t) from hp.2.2]; exact h3
  filter_upwards [hc.eventually key, Ioo_mem_nhds ht.1 ht.2] with u hu hut e
  rw [hb.pos u (Ioo_subset_Ioc_self hut)] at hu
  rw [height_pos_iff, height_pos_iff]
  cases e with
  | left => exact hu.1
  | right => exact hu.2

/-- One-sided facts at the contact are the same on both levels. -/
theorem side_facts (h : a.pos s = b.pos t) {F f : Flattening} (hF : F.straight v (τ s))
    (hf : f.straight a s) (e : Side) :
    ((∃ᶠ u in 𝓝[<] (σ t), 0 < F.height e w u) ↔ ∃ᶠ u in 𝓝[<] t, 0 < f.height e b u) ∧
    ((∃ᶠ u in 𝓝[>] (σ t), 0 < F.height e w u) ↔ ∃ᶠ u in 𝓝[>] t, 0 < f.height e b u) := by
  have key := sides hφ ha hb hv hw hs ht h hF hf
  rw [← hb.map_lt ht, ← hb.map_gt ht, frequently_map, frequently_map]
  exact ⟨frequently_congr ((key.filter_mono nhdsWithin_le_nhds).mono fun u hu => hu e),
    frequently_congr ((key.filter_mono nhdsWithin_le_nhds).mono fun u hu => hu e)⟩

theorem fromSide_iff (h : a.pos s = b.pos t) {F f : Flattening} (hF : F.straight v (τ s))
    (hf : f.straight a s) (e : Side) : F.fromSide e w (σ t) ↔ f.fromSide e b t := by
  have h1 := side_facts hφ ha hb hv hw hs ht h hF hf
  have h2 : ∀ (F : Flattening) (c : Passage) (l : Filter ℝ), (∀ᶠ u in l, 0 ≤ F.height e c u) ↔
      ¬ ∃ᶠ u in l, 0 < F.height e.opp c u := fun F c l => by
    rw [not_frequently]
    exact eventually_congr (Eventually.of_forall fun u => height_nonneg_iff)
  unfold Flattening.fromSide
  rw [h2, h2, (h1 e).1, (h1 e.opp).1]

theorem switched_iff (h : a.pos s = b.pos t) {F f : Flattening} (hF : F.straight v (τ s))
    (hf : f.straight a s) (e : Side) : F.switched e w (σ t) ↔ f.switched e b t := by
  have h1 := side_facts hφ ha hb hv hw hs ht h hF hf
  unfold Flattening.switched
  rw [(h1 e).1, (h1 e.opp).2]

/-- **Crossings are the same on both levels.** -/
theorem crosses_iff (h : a.pos s = b.pos t) (e : Side) :
    v.crossesAt w (τ s) (σ t) e ↔ a.crossesAt b s t e := by
  have hp := paired hφ ha hb hv hw hs ht h
  have hq := gate_paired hφ ha hb hv hw hs ht h
  constructor
  · rintro ⟨-, F, hF, hsw⟩
    obtain ⟨f, hf⟩ := exists_straight hp.1
    exact ⟨hp, f, hf, (switched_iff hφ ha hb hv hw hs ht h hF hf e).1 hsw⟩
  · rintro ⟨-, f, hf, hsw⟩
    obtain ⟨F, hF⟩ := exists_straight hq.1
    exact ⟨hq, F, hF, (switched_iff hφ ha hb hv hw hs ht h hF hf e).2 hsw⟩

theorem carry_onSide (h : a.pos s = b.pos t) {e : Side} (ho : v.onSide w (τ s) (σ t) e) :
    a.onSide b s t e := by
  have hp := paired hφ ha hb hv hw hs ht h
  obtain ⟨-, F, hF, hon⟩ := ho
  obtain ⟨f, hf⟩ := exists_straight hp.1
  refine ⟨hp, f, hf, ?_⟩
  filter_upwards [sides hφ ha hb hv hw hs ht h hF hf, (hb.tendsto ht).eventually hon] with u h1 h2
  rw [height_nonneg_iff] at h2 ⊢
  rwa [← h1 e.opp]

/-- **The gap at a contact of the gate lines is the gap of the passages.** -/
theorem carry_signed (h : a.pos s = b.pos t) {e : Side} {d : ℝ} (hd : v.signed w k (τ s) (σ t) e d) :
    a.signed b k s t e d := by
  have hp := paired hφ ha hb hv hw hs ht h
  obtain ⟨hq, F, hF, hfs, M, N, ⟨hM, hN⟩, rfl⟩ := hd
  obtain ⟨f, hf⟩ := exists_straight hp.1
  refine ⟨hp, f, hf, (fromSide_iff hφ ha hb hv hw hs ht h hF hf e).1 hfs, ?_⟩
  have hV := ha.view hv
  set α := v.pos ∘ τ with hα
  obtain ⟨d₁, hd₁, h1⟩ := ha.straight hq.1 hs hF
  obtain ⟨d₂, hd₂, h2⟩ := hV.straight hφ hs hf
  obtain ⟨hsub, hS⟩ := h1 (min d₁ d₂) (lt_min hd₁ hd₂) (min_le_left _ _)
  obtain ⟨-, -, hG⟩ := h2 (min d₁ d₂) (lt_min hd₁ hd₂) (min_le_right _ _)
  have hs' := Ioo_subset_Ioc_self hs
  have ht' := Ioo_subset_Ioc_self ht
  have hαH : α s ∈ H := ha.up hs'
  have hαβ : α s = w.pos (σ t) := hq.2.2
  obtain ⟨c, hc1, hc2⟩ := side_turn hF.1 (hφ.comp hf.1) (isOpen_H.mem_nhds hαH)
    (f.F.continuous.comp_continuousOn hφ.cont) hS hG (hV.cont.mono (hsub.trans Ioo_subset_Icc_self))
    (by filter_upwards [hV.side_iff hφ hs hf hF.1 hS] with z hz h0
        rcases lt_trichotomy (F.F z).im 0 with h3 | h3 | h3
        · have := hz.2.1 h3; rw [show (f.F (C.map z)).im = 0 from h0] at this; exact absurd this (lt_irrefl _)
        · exact h3
        · have := hz.1.1 h3; rw [show (f.F (C.map z)).im = 0 from h0] at this; exact absurd this (lt_irrefl _)) e
  refine ⟨M + c + m, N + c + n, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [(ha.tendsto_gt hs).eventually hM, hc1, Ioo_mem_nhdsGT hs.2, ha.near_gt hs] with u h3 h4 hu h9
    have hu' : u ∈ Ioc s₀ s₁ := ⟨hs.1.trans hu.1, hu.2.le⟩
    unfold Flattening.angle at h3 ⊢
    rw [h9, ← ha.pos s hs', ← ha.pos u hu']
    have h5 : chartLift C.turn C.map f (α s) (α u) = C.turn (v.pos (τ s)) (v.pos (τ u)) +
      f.L (C.map (v.pos (τ s))) (C.map (v.pos (τ u))) := rfl
    rw [h5] at h4
    simp only [hα, Function.comp] at h4
    push_cast; linarith
  · have hcb : Tendsto (fun u => w.pos (σ u)) (𝓝[<] t) (𝓝 (α s)) := by
      rw [hαβ]
      exact ((localArc_continuousAt hq.2.1).tendsto.comp (hb.tendsto ht)).mono_left nhdsWithin_le_nhds
    filter_upwards [(hb.tendsto_lt ht).eventually hN, hcb.eventually hc2,
      (hb.tendsto_lt ht).eventually hfs.1, (hb.tendsto_lt ht).eventually (ne_before hq.2.1),
      Ioo_mem_nhdsLT ht.1, hb.near_lt ht] with u h3 h4 h6 h7 hu h9
    have hu' : u ∈ Ioc t₀ t₁ := ⟨hu.1, hu.2.le.trans ht.2.le⟩
    have h8 := h4 (by rw [hαβ]; exact h7) h6
    unfold Flattening.angle at h3 ⊢
    rw [h9, ← hb.pos u hu', ← hb.pos t ht']
    rw [hαβ] at h8
    have h5 : chartLift C.turn C.map f (w.pos (σ u)) (w.pos (σ t)) = C.turn (w.pos (σ u)) (w.pos (σ t)) +
      f.L (C.map (w.pos (σ u))) (C.map (w.pos (σ t))) := rfl
    rw [h5] at h8
    simp only [Function.comp] at h8
    push_cast; linarith
  · rw [← ha.off, ← hb.off]; push_cast; ring

end Pair

end IGBlueprint.Lib.N27_5Fin
