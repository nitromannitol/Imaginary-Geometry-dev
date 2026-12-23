import IGBlueprint.Lib.N59_1FinTrkLaw

/-!
# Node 59.1, Step 1: the position of a walk

`Pos`: the chart of the domain which remains after the slit and the walk until the time `t`, with the word of the walk. `Pos.slit`,
`Pos.tip`: the chart as a `Slit` and a `Tip`. `Pos.near`: the reading of the data just after the tip. `Pos.free_comp`: the real points
after the tip are free when this holds for the last piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin (Reg St Fit Geo turnW)
open QuantumZipper (Hbar)

/-- A chart `f` of what remains after the curve `q`, moved to the root `r`. -/
structure Chart (r : ℝ) (F : SphereMap) (q : Curve) (f : ℂ → ℂ) (θ : ℂ → ℝ) (T : Set ℂ) : Prop where
  geo : Geo F q
  eq : ∀ z ∈ Hbar, pt (f z) = translate (r : ℂ) (F (pt z))
  plate : Plate f θ
  tame : ∀ e, FarTame e f θ
  same : ∀ z : ℂ, z ∈ T ↔ pt (z - r) ∈ q.trace

/-- The position of the walk `A` after the stem `S` at the time `t`. -/
structure Pos (k : ℝ) (b : Steps) (i : BoundaryTurn) (r : ℝ) (S A : Curve) (t : ℝ) (F : SphereMap) (q : Curve) (w : Word) (l : ℝ)
    (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  fit : Fit k (b.moved r) [i] F q w l
  eq : ∀ z ∈ Hbar, pt (f z) = translate (r : ℂ) (F (pt z))
  plate : Plate f θ
  tame : ∀ e, FarTame e f θ
  same : ∀ z : ℂ, pt z ∈ S.trace ∪ (A.part 0 t).trace ↔ pt (z - r) ∈ q.trace
  run : A.run t = translate (r : ℂ) (F (pt 0))

variable {k : ℝ} {b : Steps} {i : BoundaryTurn} {r : ℝ} {S A : Curve} {t : ℝ} {F : SphereMap} {q : Curve} {w : Word} {l : ℝ}
  {f : ℂ → ℂ} {θ : ℂ → ℝ} {σ : Side} {y : ℝ}

theorem pt_sub_eq {p : Sph} {z : ℂ} (h : pt z = translate (r : ℂ) p) : p = pt (z - r) := by
  induction p using OnePoint.rec with
  | infty => exact absurd h (OnePoint.coe_ne_infty _)
  | coe w =>
    have h1 : z = w + r := OnePoint.coe_injective h
    show pt w = _
    rw [h1, add_sub_cancel_right]

namespace Chart

variable {T : Set ℂ} (h : Chart r F q f θ T)
include h

theorem back {z : ℂ} (hz : z ∈ Hbar) : F (pt z) = pt (f z - r) := pt_sub_eq (h.eq z hz)

theorem mem_iff {z : ℂ} (hz : z ∈ Hbar) : f z ∈ T ↔ F (pt z) ∈ q.trace := by
  rw [h.back hz]; exact h.same (f z)

theorem real_iff {x v : ℝ} : F (realPt x) = realPt v ↔ f x = ((v + r : ℝ) : ℂ) := by
  have h1 := h.back (real_mem x)
  constructor
  · intro h2
    have h3 : pt (f x - r) = realPt v := h1.symm.trans h2
    have h4 : f x - r = v := OnePoint.coe_injective h3
    rw [Complex.ofReal_add, ← h4, sub_add_cancel]
  · intro h2
    show F (pt x) = _
    rw [h1, h2, Complex.ofReal_add, add_sub_cancel_right]; rfl

theorem bd {s : Side} {x : ℝ} (hx : x ∈ s.ray) : f x ∈ T ∨ ((f x).im = 0 ∧ 0 < s.sign * ((f x).re - r)) := by
  rcases h.geo.bd s x hx with h1 | ⟨v, hv, h1⟩
  · exact Or.inl ((h.mem_iff (real_mem x)).2 h1)
  · rw [h.real_iff] at h1
    refine Or.inr ⟨by rw [h1, Complex.ofReal_im], ?_⟩
    rw [h1, Complex.ofReal_re, add_sub_cancel_right]; exact hv

theorem closed : IsClosed T := by
  have h1 : T = (fun z : ℂ => pt (z - r)) ⁻¹' q.trace := by ext z; exact h.same z
  rw [h1]
  exact (N19_1Rep.trace_closed q).preimage (OnePoint.continuous_coe.comp (continuous_id.sub continuous_const))

/-- The chart is a slit. -/
theorem slit : Slit r T (f 0) f θ where
  plate := h.plate
  closed := h.closed
  disj z hz hm := (h.geo.up ⟨z, hz, rfl⟩).2 ((h.mem_iff (show (0 : ℝ) ≤ z.im from le_of_lt hz)).1 hm)
  tip := rfl
  mem := by
    have h0 : (0 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
    rw [h.mem_iff h0, h.geo.tip]
    exact N15_8Fin.finish_mem q
  bd s x hx := h.bd hx
  flat x hx hn := by
    obtain ⟨e, he⟩ : ∃ e : Side, x ∈ e.ray := by
      rcases side_cases .right hx with h1 | ⟨s, h1, -⟩
      exacts [⟨_, h1⟩, ⟨_, h1⟩]
    -- free points close to `x`
    have hc : ContinuousAt (fun v : ℝ => f v) x :=
      (h.plate.cont.comp_continuous Complex.continuous_ofReal real_mem).continuousAt
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (hc.eventually (h.closed.isOpen_compl.mem_nhds hn))
    have h2 : ∀ v : ℝ, |v - x| < ε → v ∈ e.ray → (f v).im = 0 := fun v hv hve =>
      ((h.bd hve).resolve_left (h1 (by rw [mem_ball, Real.dist_eq]; exact hv))).1
    refine flat_of_tame h.plate (h.tame e) (c := max 0 (e.sign * x - ε)) (max_lt he (by linarith)) fun v hv => ?_
    have hve : v ∈ e.ray := (le_max_left _ _).trans_lt hv
    rcases lt_or_ge (e.sign * x) (e.sign * v) with h3 | h3
    · obtain ⟨u, hu⟩ : ∃ u : ℝ, F (realPt x) = realPt u := by
        rcases h.geo.bd e x he with h4 | ⟨u, -, h4⟩
        · exact absurd ((h.mem_iff (real_mem x)).2 h4) hn
        · exact ⟨u, h4⟩
      obtain ⟨u', h5, -, -⟩ := h.geo.mono e x he v h3 u hu (hu ▸ fun h4 => hn ((h.mem_iff (real_mem x)).2 h4))
      rw [h.real_iff.1 h5, Complex.ofReal_im]
    · refine h2 v ?_ hve
      have h4 : |v - x| = |e.sign * v - e.sign * x| := by
        rw [← mul_sub, abs_mul]
        cases e <;> simp [Side.sign]
      rw [h4, abs_lt]
      have := (le_max_right 0 (e.sign * x - ε)).trans_lt hv
      constructor <;> linarith

/-- The chart at a real point, when all real points after the tip are free. -/
theorem tip (hy : f 0 = y) (hσ : 0 < σ.sign * (y - r)) (hf : ∀ x ∈ σ.ray, F (realPt x) ∉ q.trace) :
    Tip r σ T y f θ := by
  have h1 := h.slit
  rw [hy] at h1
  exact ⟨h1, hσ, fun x hx hm => hf x hx ((h.mem_iff (real_mem x)).1 hm)⟩

end Chart

namespace Pos

variable (h : Pos k b i r S A t F q w l f θ)
include h

theorem chart : Chart r F q f θ (seen S A t) := ⟨h.fit.geo, h.eq, h.plate, h.tame, h.same⟩

theorem mem_iff {z : ℂ} (hz : z ∈ Hbar) : f z ∈ seen S A t ↔ F (pt z) ∈ q.trace := h.chart.mem_iff hz

theorem real_iff {x v : ℝ} : F (realPt x) = realPt v ↔ f x = ((v + r : ℝ) : ℂ) := h.chart.real_iff

omit h in
theorem closed : IsClosed (seen S A t) :=
  ((N19_1Rep.trace_closed S).union (N19_1Rep.trace_closed _)).preimage OnePoint.continuous_coe

theorem at_zero : A.run t = pt (f 0) := by
  rw [h.run, ← h.eq 0 (by show (0 : ℝ) ≤ (0 : ℂ).im; simp)]

/-- The chart is a slit. -/
theorem slit : Slit r (seen S A t) (value (A.run t)) f θ := by
  rw [h.at_zero]; exact h.chart.slit

/-- The chart at a real point, when all real points after the tip are free. -/
theorem tip (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hf : ∀ x ∈ σ.ray, F (realPt x) ∉ q.trace) :
    Tip r σ (seen S A t) y f θ :=
  h.chart.tip (OnePoint.coe_injective (h.at_zero.symm.trans hy)) hσ hf

omit h in
theorem small_ray (v : Word) {T : Set ℝ} (hT : T.Finite) (σ : Side) :
    ∃ ε > 0, ∀ s ∈ Ioo 0 ε, v.cum σ s = v.cum σ 0 ∧ σ.sign * s ∉ T := by
  have h1 : ((fun r => σ.sign * r) ⁻¹' T).Finite := hT.preimage fun a _ b _ h => by
    cases σ <;> simpa [Side.sign] using h
  obtain ⟨ε, h2, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((N42_1Fin.cum_right v σ 0).and (N42_1Fin.avoid_finite h1 0))
  exact ⟨ε, h2, fun s hs => h3 hs⟩

/-- **The reading of the data just after the tip.** -/
theorem near (hk : 0 < k) (ht : Tip r σ (seen S A t) y f θ) {P : ℝ → Prop}
    (hP : P ((turnW k w (i.θ - l)).cum σ 0)) : Near b k i.θ σ y P := by
  obtain ⟨T, hT, hv⟩ := h.fit.vis
  set v := turnW k w (i.θ - l) with hvd
  have hvo : v.ordered := N42_1Fin.turnW_ordered h.fit.ord _
  obtain ⟨ε, hε, h1⟩ := small_ray v (hT.union (N7_1H.finite_marks v)) σ
  have h2 : 0 < pos σ f y (ε / 2) := ht.pos_pos (by linarith)
  refine eventually_nhdsWithin_iff.2 ?_
  have h3 : ∀ᶠ x : ℝ in 𝓝 y, σ.sign * (x - y) < pos σ f y (ε / 2) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds (by simpa using h2))
  filter_upwards [h3] with x hx hx0
  obtain ⟨s, hs, hsx⟩ := ht.pos_surj hx0
  have hse : s < ε / 2 := by
    by_contra hc
    have := ht.pos_mono (by linarith : (0 : ℝ) ≤ ε / 2) (not_lt.1 hc)
    linarith
  obtain ⟨h4, h5⟩ := h1 s ⟨hs, by linarith⟩
  rw [mem_union, not_or] at h5
  have hr := ray_of σ hs
  have h6 : f ((σ.sign * s : ℝ) : ℂ) = x := by
    rw [real_of (ht.im_ray hr)]
    congr 1
    have h7 : σ.sign * ((f ((σ.sign * s : ℝ) : ℂ)).re - y) = σ.sign * (x - y) := hsx
    have h8 := congrArg (σ.sign * ·) h7
    simp only [of_ray] at h8
    linarith
  have h7 : F (realPt (σ.sign * s)) = realPt (x - r) := h.real_iff.2 (by rw [h6, sub_add_cancel])
  have h8 := hv σ _ hr h5.1 _ h7 fun hm => ht.free _ hr ((h.mem_iff (real_mem _)).2 (by
    show F (realPt _) ∈ _
    rw [h7]; exact hm))
  have h9 : (b.moved r).value (x - r) = b.value x := by show b.value (x - r + r) = _; rw [sub_add_cancel]
  have h10 : b.reading k i.θ σ x = v.cum σ |σ.sign * s| := by
    rw [N42_1Fin.cum_heights hk hvo hr h5.2, hvd, N42_1Fin.turnW_heights hk _ _ (N7_2Fin.ray_ne hr)]
    unfold Steps.reading
    rw [← h9, ← h8]
    ring_nf
  have h11 : |σ.sign * s| = s := by
    rw [abs_mul, abs_of_pos hs]; cases σ <;> simp [Side.sign]
  rw [h10, h11, h4]
  exact hP

/-- The marks at free points are changes of the data. -/
theorem marks {x : ℝ} (hx : x ∈ w.marks) (h0 : x ≠ 0) (hn : f x ∉ seen S A t) : (f x).re ∈ b.changes := by
  obtain ⟨s, hs⟩ := N19_2.exists_side h0
  have h1 : F (realPt x) ∉ q.trace := fun hm => hn ((h.mem_iff (real_mem x)).2 hm)
  obtain ⟨v, -, hv⟩ := (h.fit.geo.bd s x hs).resolve_left h1
  have h2 := h.fit.mrk s x hs hx v hv (hv ▸ h1)
  rw [h.real_iff.1 hv, Complex.ofReal_re]
  obtain ⟨u, hu, he⟩ := Finset.mem_image.1 h2
  rw [← he, sub_add_cancel]; exact hu

end Pos

/-- **The real points after the tip are free**, when this holds for the last piece and its end is visible. -/
theorem free_comp {ζ : SphereMap} {c : Curve} (h : Geo F q) (g : Geo ζ c)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c.trace → F (realPt x) ∉ q.trace) {x₁ : ℝ} (hx₁ : x₁ ∈ σ.ray)
    (he : ζ (pt 0) = realPt x₁) (hf : ∀ x ∈ σ.ray, ζ (realPt x) ∉ c.trace) :
    ∀ x ∈ σ.ray, (F ∘ ζ) (realPt x) ∉ (q.join (c.map F)).trace := by
  intro x hx hm
  have hx₁m : realPt x₁ ∈ c.trace := by rw [← he, g.tip]; exact N15_8Fin.finish_mem c
  rcases h.hid_comp g hexp hx hm with h1 | ⟨a, ha, h1, h2, h3⟩
  · exact hf x hx h1
  · have h4 := g.far σ x hx a h1 h2 x₁ hx₁ hx₁m
    have h5 := hexp σ x₁ hx₁ hx₁m
    obtain ⟨v, -, hv⟩ := (h.bd σ x₁ hx₁).resolve_left h5
    obtain ⟨v', h6, h7, -⟩ := h.mono σ x₁ hx₁ a h4 v hv (hv ▸ h5)
    exact h7 (h6 ▸ h3)

end IGBlueprint.Lib.N59_1Fin
