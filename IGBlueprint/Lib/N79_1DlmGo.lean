import IGBlueprint.Lib.N79_1DlmRcv
import IGBlueprint.Lib.N79_1DlmWgt

/-!
# Node 79.1, a contact with line 1: the stage goes on along line 2

`go_on`: a small edge line of `J` which has come along line 2 of `I` to a contact with line 1 goes on along line 2 of `I`. This is node 62.8
(`carried_on`) with the receiver `rcv`: the wall is line 1 (`wall_down`, `wall_up`), the weight is that of `side_weight`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin IGBlueprint.Root79Tail
open IGBlueprint.Lib.N79_1RingEdge (τ)
open IGBlueprint.Lib.N28_4Fin (sd)

/-- A strict clock has a strict inverse. -/
theorem inv_clock {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (fc : ContinuousOn f (Icc a b)) (fm : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (f a) (f b)) ∧ StrictMonoOn g (Icc (f a) (f b)) ∧ MapsTo g (Icc (f a) (f b)) (Icc a b) ∧
      (∀ y ∈ Icc (f a) (f b), f (g y) = y) ∧ ∀ x ∈ Icc a b, g (f x) = x := by
  have hs : ∀ y ∈ Icc (f a) (f b), y ∈ f '' Icc a b := fun y hy => intermediate_value_Icc hab fc hy
  set g := Function.invFunOn f (Icc a b) with hg
  have h1 : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y := fun y hy => ⟨Function.invFunOn_mem (hs y hy), Function.invFunOn_eq (hs y hy)⟩
  have h2 : ∀ x ∈ Icc a b, g (f x) = x := fun x hx => by
    have : f x ∈ f '' Icc a b := mem_image_of_mem f hx
    exact fm.injOn (Function.invFunOn_mem this) hx (Function.invFunOn_eq this)
  have gm : StrictMonoOn g (Icc (f a) (f b)) := fun x hx y hy hxy =>
    (fm.lt_iff_lt (h1 x hx).1 (h1 y hy).1).1 (by rw [(h1 x hx).2, (h1 y hy).2]; exact hxy)
  refine ⟨g, ?_, gm, fun y hy => (h1 y hy).1, fun y hy => (h1 y hy).2, h2⟩
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hr : Continuous fun u : Icc a b => f u.1 := fc.comp_continuous continuous_subtype_val fun u => u.2
  have he : IsEmbedding fun u : Icc a b => f u.1 := (hr.isClosedEmbedding fun u v e => Subtype.ext (fm.injOn u.2 v.2 e)).isEmbedding
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun y : Icc (f a) (f b) => (⟨g y.1, (h1 y.1 y.2).1⟩ : Icc a b) := by
    refine he.continuous_iff.2 ?_
    have e : ((fun u : Icc a b => f u.1) ∘ fun y : Icc (f a) (f b) => (⟨g y.1, (h1 y.1 y.2).1⟩ : Icc a b)) = fun y => y.1 := funext fun y => (h1 y.1 y.2).2
    rw [e]; exact continuous_subtype_val
  exact continuous_subtype_val.comp hc

/-- `f` runs along the passage `P` on `(a, b]`, at the times `σ`. -/
def Runs (f : ℝ → Sph) (P : Passage) (a b : ℝ) (σ : ℝ → ℝ) : Prop :=
  ContinuousOn σ (Ioc a b) ∧ StrictMonoOn σ (Ioc a b) ∧ ∀ x ∈ Ioc a b, σ x ∈ P.I ∧ f x = pt (P.pos (σ x))

/-- The rays of line 1 (moved by `N` turns) at the time `v₀` and of line 2 at the time `t₀`, which meet at `W`. -/
def RaysAt (p : PairParameters) (I : AnnularCut) (Tt : GraphTest) (h : Fld I.window) (A₁ A : Curve) (N : ℤ) (v₀ t₀ : ℝ) (W : ℂ) : Prop :=
  ∃ (X : Window) (n : ℤ) (P Q : Passage), points X ⊆ I.openStrip ∧ InjOn (localCoord (I.logPoint ∘ value)) (points X) ∧ W ∈ points X ∧
    PairGood p.q Tt (shift (I.angularField p h X) (n * (sd p.q).r)) P Q ∧ Q.offset = -(pathAngle p true * chi p.q) ∧
    (∃ a b σ, a < v₀ ∧ v₀ < b ∧ Runs (fun x => translate (N * τ) (A₁.run x)) P a b σ) ∧ ∃ a b σ, a < t₀ ∧ t₀ < b ∧ Runs A.run Q a b σ

theorem go_on (p : PairParameters) (hp : p.good) {I J : AnnularCut} {A₁ : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A₁ T Φ) (hc : Closes I J Φ Φc)
    (h : Fld I.window) (hle : J.window ≤ I.window) {S : Set Sample} (hR : Rigid p.q S) (hRd : ∀ x ∈ S, N62_8Fin.Reads p.q x.1 x.2.2) {c ε y y₀ : ℝ}
    (hε0 : 0 < ε) (hε : 2 * ε < min π J.modulus) {a : Stage} {g : HField} (hst : EdgeStage p J true c ε y S (restrictField J.window h) a g)
    (hz : ∀ z ∈ Icc (c - 2*ε) (c + 2*ε), ∀ n : ℤ, z ≠ J.driver + fullTurn * n ∧ z ≠ J.force + fullTurn * n) (hy : |y₀ - c| < ε)
    (side : 0 < (y - y₀) * (J.force - y₀)) (hre : 0 < (Φc (y₀ * Complex.I)).re) {tc : ℝ} (htc : tc ∈ Ioo (0 : ℝ) 1)
    (hx : realPt (y - y₀) = a.path.run tc) {A : Curve} {t₀ : ℝ}
    (rays : ∀ (N : ℤ) (v₀ : ℝ), v₀ ∈ Ioo 0 T → Φc (y₀ * Complex.I) = value (A₁.run v₀) + N * τ → RaysAt p I (testOf S) h A₁ A N v₀ t₀ (Φc (y₀ * Complex.I)))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ico 0 tc) {w : ℝ → ℝ} (wc : ContinuousOn w (Icc r₀ tc)) (wm : StrictMonoOn w (Icc r₀ tc)) (wt : w tc = t₀)
    (hw : ∀ r ∈ Icc r₀ tc, A.run (w r) = pt (Φc (toStrip y (value (a.path.run r))))) :
    ∃ r₁ ∈ Ioo tc 1, ∃ w' : ℝ → ℝ, ContinuousOn w' (Icc tc r₁) ∧ StrictMonoOn w' (Icc tc r₁) ∧ w' tc = t₀ ∧
      ∀ r ∈ Icc tc r₁, A.run (w' r) = pt (Φc (toStrip y (value (a.path.run r)))) := by
  have hy' : y₀ ∈ Icc (c - 2*ε) (c + 2*ε) := by
    have := abs_lt.1 hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hG := hst.good.toStageGood
  -- the wall
  obtain ⟨s, N, e, v, q, hq, hsy, W, cum⟩ : ∃ (s : Side) (N : ℤ) (e : ℝ) (v : ℝ → ℝ) (q : ℝ), -2 < q ∧ 0 < s.sign * (y - y₀) ∧
      Wall A₁ T Φc N (-s.sign) y₀ e v ∧ ∀ r, 0 ≤ r → (eW p J true c ε y).cum s r = q := by
    obtain ⟨q, hq, ⟨h1, ⟨m, hm⟩, h2⟩ | ⟨h1, ⟨m, hm⟩, h2⟩⟩ := side_weight p J hp hg.sepJ hε0 hz hy' hst.good htc hx side
    · obtain ⟨e, v, W⟩ := wall_down hg hc m hm hre
      exact ⟨.right, m, e, v, q, hq, by simpa [Side.sign] using h1, W, h2⟩
    · obtain ⟨e, v, W⟩ := wall_up hg hc m hm hre
      exact ⟨.left, m + 1, e, v, q, hq, by simp only [Side.sign]; linarith, by simpa [Side.sign] using W, h2⟩
  have iy : y₀ ∈ Icc (y₀ - e) (y₀ + e) := ⟨by linarith [W.pos], by linarith [W.pos]⟩
  obtain ⟨X, n, P, Q, hXs, hXi, hWX, hP, hoff, ⟨a₁, b₁, σ₁, ha₁, hb₁, s1c, s1m, s1e⟩, ⟨a₂, b₂, σ₂, ha₂, hb₂, s2c, s2m, s2e⟩⟩ :=
    rays N (v y₀) (W.mem y₀ iy).1 (W.mem y₀ iy).2
  obtain ⟨ρ₀, hρ₀, tight⟩ := tight_exists hg hc (fun n => (hz y₀ hy' n).1) hy hWX
  have vnear : ∀ᶠ x in 𝓝 y₀, v x ∈ Ioo a₁ b₁ :=
    (W.cont.continuousAt (Icc_mem_nhds (by linarith [W.pos]) (by linarith [W.pos]))).eventually (isOpen_Ioo.mem_nhds ⟨ha₁, hb₁⟩)
  obtain ⟨ρ₁, hρ₁, hv⟩ := Metric.eventually_nhds_iff_ball.1 vnear
  set ρ : ℝ := min (min ρ₀ ρ₁) (min e (s.sign * (y - y₀))) with hρ
  have ρpos : 0 < ρ := lt_min (lt_min hρ₀ hρ₁) (lt_min W.pos hsy)
  have ht := tight ρ ⟨ρpos, (min_le_left _ _).trans (min_le_left _ _)⟩
  have ρ1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have ρe : ρ ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have ρs : ρ ≤ s.sign * (y - y₀) := (min_le_right _ _).trans (min_le_right _ _)
  set d : Receiver := rcv I J Φ Φc y y₀ ρ s n with hd
  have db : d.base = Ioo (y - y₀ - ρ) (y - y₀ + ρ) := rfl
  have dray : d.base ⊆ s.ray := by
    intro x hx
    rw [db] at hx
    show 0 < s.sign * x
    cases s
    · simp only [Side.sign] at ρs ⊢; linarith [hx.2]
    · simp only [Side.sign] at ρs ⊢; linarith [hx.1]
  have bI : ∀ x ∈ d.base, y - x ∈ Icc (y₀ - e) (y₀ + e) ∧ v (y - x) ∈ Ioo a₁ b₁ := fun x hx => by
    rw [db] at hx
    refine ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hv _ ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  -- the incoming arc
  have hz0 : ∀ r ∈ Ico (0 : ℝ) 1, a.path.run r = pt (value (a.path.run r)) ∧ 0 ≤ (value (a.path.run r)).im := fun r hr => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hG.finite r hr)
    have hm := hG.upper (mem_image_of_mem a.path.run (⟨hr.1, hr.2.le⟩ : r ∈ Icc (0:ℝ) 1))
    have e : value (a.path.run r) = z := by rw [← hz]; rfl
    refine ⟨by rw [e]; exact hz.symm, ?_⟩
    rw [e]
    rw [← hz] at hm
    exact closed_im hm
  have pc : ContinuousAt (fun r => value (a.path.run r)) tc := by
    have h1 : Continuous a.path.run := N17_2Window.continuous_run a.path
    have h2 : ContinuousAt value (a.path.run tc) := by
      rw [← hx]
      have := Root79Line2.cont_value univ (realPt (y - y₀)) ⟨_, mem_univ _, rfl⟩
      exact this.continuousAt ((OnePoint.isOpen_image_coe.2 isOpen_univ).mem_nhds ⟨_, mem_univ _, rfl⟩)
    exact ContinuousAt.comp (f := a.path.run) (g := value) h2 h1.continuousAt
  have vtc : value (a.path.run tc) = ((y - y₀ : ℝ) : ℂ) := by rw [← hx]; rfl
  have rimnear : ∀ᶠ r in 𝓝 tc, r ∈ Ico (0 : ℝ) 1 ∧ a.path.run r ∈ d.rim := by
    have h1 : ∀ᶠ r in 𝓝 tc, ‖value (a.path.run r) - ((y - y₀ : ℝ) : ℂ)‖ < ρ := by
      filter_upwards [Metric.tendsto_nhds.1 pc ρ ρpos] with r hr
      have hr' : dist (value (a.path.run r)) (value (a.path.run tc)) < ρ := hr
      rwa [vtc, dist_eq_norm] at hr'
    filter_upwards [h1, Ioo_mem_nhds htc.1 htc.2] with r h2 h3
    have h4 := hz0 r ⟨h3.1.le, h3.2⟩
    refine ⟨⟨h3.1.le, h3.2⟩, ?_⟩
    rw [h4.1]
    exact mem_rim (d := d) ρpos h4.2 h2.le
  have itc : tc ∈ Icc r₀ tc := ⟨hr₀.2.le, le_rfl⟩
  have innear : ∀ᶠ r in 𝓝[Icc r₀ tc] tc, w r ∈ Ioo a₂ b₂ :=
    (wc tc itc).eventually (isOpen_Ioo.mem_nhds (by rw [wt]; exact ⟨ha₂, hb₂⟩))
  obtain ⟨δ, hδ, near⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem innear (nhdsWithin_le_nhds rimnear))
  set s₁ : ℝ := max r₀ (tc - δ / 2) with hs₁
  have s₁t : s₁ < tc := max_lt hr₀.2 (by linarith)
  have sub : Icc s₁ tc ⊆ Icc r₀ tc := Icc_subset_Icc (le_max_left _ _) le_rfl
  have arc : ∀ r ∈ Icc s₁ tc, w r ∈ Ioo a₂ b₂ ∧ r ∈ Ico (0 : ℝ) 1 ∧ a.path.run r ∈ d.rim := fun r hr => near ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right r₀ (tc - δ / 2)).trans hr.1, hr.2], sub hr⟩
  have inc : Carried d a.path Q s₁ tc (fun r => σ₂ (w r)) := by
    refine ⟨s2c.comp (wc.mono sub) fun r hr => Ioo_subset_Ioc_self (arc r hr).1, fun r hr r' hr' hlt => ?_, fun r hr => ?_⟩
    · exact s2m (Ioo_subset_Ioc_self (arc r hr).1) (Ioo_subset_Ioc_self (arc r' hr').1) (wm (sub hr) (sub hr') hlt)
    · obtain ⟨h1, h2⟩ := s2e (w r) (Ioo_subset_Ioc_self (arc r hr).1)
      refine ⟨(arc r hr).2.2, h1, ?_⟩
      rw [← h2, hw r (sub hr)]; rfl
  -- node 62.8
  obtain ⟨m4, m5⟩ := rcv_lift (y := y) (s := s) (n := n) hg hc ht
  obtain ⟨r, hr, σ', σt, hC⟩ := carried_on hp.1 hR hRd hP hoff hst.good (d := d) hq ρpos (reading_of cum (show y - y₀ - ρ < y - y₀ + ρ by linarith) dray)
    (rcv_cont hc ht) (rcv_inj ht) m4 m5 (rcv_maps ht)
    (rcv_field p hp hg hc ht h hε hst.field hle hXs hXi (pathAngle p true * chi p.q))
    (ρ := fun x => σ₁ (v (y - x)))
    (s1c.comp (W.cont.comp (by fun_prop) fun x hx => (bI x hx).1) fun x hx => Ioo_subset_Ioc_self (bI x hx).2)
    (fun x hx x' hx' hlt => by
      have h1 := W.mono (bI x' hx').1 (bI x hx).1 (by linarith : y - x' < y - x)
      have i := Ioo_subset_Ioc_self (bI x hx).2
      have i' := Ioo_subset_Ioc_self (bI x' hx').2
      show s.sign * σ₁ (v (y - x)) < s.sign * σ₁ (v (y - x'))
      cases s
      · simp only [Side.sign] at h1 ⊢
        have := s1m i' i (by linarith)
        linarith
      · simp only [Side.sign] at h1 ⊢
        have := s1m i i' (by linarith)
        linarith)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := s1e _ (Ioo_subset_Ioc_self (bI x hx).2)
      refine ⟨h1, ?_⟩
      have hm := W.mem _ (bI x hx).1
      have hfin := (edgeRead hg hc).fin (v (y - x)) (Ioo_subset_Icc_self hm.1)
      rw [hd, rcv_real, hm.2, ← h2]
      show _ = translate (N * τ) (A₁.run (v (y - x)))
      rw [hfin]; rfl)
    htc (x₀ := y - y₀) (by rw [db]; exact ⟨by linarith, by linarith⟩) hx (s₁ := s₁) ⟨hr₀.1.trans (le_max_left _ _), s₁t⟩ inc
  -- back to the times of line 2
  have sub2 : Icc t₀ b₂ ⊆ Ioc a₂ b₂ := fun x hx => ⟨ha₂.trans_le hx.1, hx.2⟩
  obtain ⟨g', gc, gm, gI, gf, gg⟩ := inv_clock hb₂.le (s2c.mono sub2) (s2m.mono sub2)
  have i0 : tc ∈ Icc tc r := ⟨le_rfl, hr.1.le⟩
  have τt : σ' tc = σ₂ t₀ := by rw [σt, wt]
  have lt0 : σ₂ t₀ < σ₂ b₂ := s2m (sub2 ⟨le_rfl, hb₂.le⟩) (sub2 ⟨hb₂.le, le_rfl⟩) hb₂
  have out : ∀ᶠ x in 𝓝[Icc tc r] tc, σ' x < σ₂ b₂ := (hC.cont tc i0).eventually (gt_mem_nhds (by rw [τt]; exact lt0))
  obtain ⟨δ', hδ', near'⟩ := Metric.mem_nhdsWithin_iff.1 out
  set r₁ : ℝ := min r (tc + δ' / 2) with hr₁
  have r₁t : tc < r₁ := lt_min hr.1 (by linarith)
  have sub3 : Icc tc r₁ ⊆ Icc tc r := Icc_subset_Icc le_rfl (min_le_left _ _)
  have inJ : ∀ x ∈ Icc tc r₁, σ' x ∈ Icc (σ₂ t₀) (σ₂ b₂) := fun x hx => by
    refine ⟨τt ▸ hC.mono.monotoneOn i0 (sub3 hx) hx.1, le_of_lt (near' ⟨?_, sub3 hx⟩)⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2.trans (min_le_right _ _)]
  refine ⟨r₁, ⟨r₁t, (min_le_left _ _).trans_lt hr.2⟩, fun x => g' (σ' x), gc.comp (hC.cont.mono sub3) inJ,
    fun x hx x' hx' hlt => gm (inJ x hx) (inJ x' hx') (hC.mono (sub3 hx) (sub3 hx') hlt), ?_, fun x hx => ?_⟩
  · show g' (σ' tc) = t₀
    rw [τt, gg t₀ ⟨le_rfl, hb₂.le⟩]
  · obtain ⟨-, -, h3⟩ := hC.mem x (sub3 hx)
    have h4 := (s2e _ (sub2 (gI (inJ x hx)))).2
    rw [gf _ (inJ x hx)] at h4
    rw [h4, ← h3]; rfl

end IGBlueprint.Lib.N79_1Dlm
