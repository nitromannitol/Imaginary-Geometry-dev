import IGBlueprint.Lib.N11_4SdjRec
import IGBlueprint.Lib.N11_4SdeMid

/-!
# Node 11.4, `JoinPart` of the walks: the assembly

`WallStep`: a walk contains no interval of the wall near an end at which it is drawn as a random chord.
`joinPart_of`: `JoinPart` for both walks from `ShortStep` and `WallStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde

local notation "I" => unitInterval

/-- Near the end `e` the curve contains no interval of the wall. -/
def ThinAt (e : End) (d : ℝ) (c : Curve) : Prop :=
  ∀ x y : ℝ, x < y → realPt '' Icc x y ⊆ e.near d → ∃ z ∈ Icc x y, realPt z ∉ c.trace

/-- **No wall interval near a boxed end** (named, used as a hypothesis). Beside a middle, for heights `d` beyond the jumps of the wall:
the first walk has no wall interval near an end with positive value, the second one none near an end with negative value, where the
first one runs along the wall. -/
def WallStep : Prop := ∀ k : ℝ, ordinary k → ∀ p : Profile, p.valid → p.one = none → ∀ (s : Side) (x : Curve), Middle x →
  ∀ d : ℝ, p.clearEnds d → ∀ᵐ y ∂p.sideKernel k s x, ∀ e : End,
    (0 < e.wallValue (p.wall s) → ThinAt e d y.1) ∧
    (e.wallValue (p.wall s) < 0 → y.1.trace ∩ e.near d ⊆ closure s.physicalRay → ThinAt e d y.2)

theorem noReal_of_thin {e : End} {d : ℝ} {c o : Curve} (h : ThinAt e d c) (ho : o.trace ⊆ c.trace) (hn : o.trace ⊆ e.near d) (s : Side) :
    noRealInterval o s := by
  unfold noRealInterval
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have h2 : ∀ z ∈ Icc x (x + ε / 2), realPt z ∈ o.trace := fun z hz => (interior_subset (h1 (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2]))).1
  obtain ⟨z, hz, h3⟩ := h x (x + ε / 2) (by linarith) (by rintro _ ⟨z, hz, rfl⟩; exact hn (h2 z hz))
  exact h3 (ho (h2 z hz))

theorem meas_thin (e : End) (d : ℝ) : MeasurableSet {c : Curve | ThinAt e d c} := by
  have h : {c : Curve | ThinAt e d c} = ⋂ x : ℚ, ⋂ y : ℚ, {c : Curve | ((x : ℝ) < y ∧ realPt '' Icc (x : ℝ) y ⊆ e.near d) →
      ∃ z : ℚ, (z : ℝ) ∈ Icc (x : ℝ) y ∧ Disjoint c.trace {realPt z}} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h x y ⟨hxy, hn⟩
      by_contra hc
      push Not at hc
      obtain ⟨z, hz, hz'⟩ := h x y hxy hn
      refine hz' ?_
      have hC : IsClosed {t : ℝ | realPt t ∈ c.trace} := (N9_8.isClosed_trace c).preimage N6_6.isEmbedding_realPt.continuous
      have hsub : Ioo (x : ℝ) y ∩ range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | realPt t ∈ c.trace} := by
        rintro _ ⟨hq, q, rfl⟩
        have := hc q ⟨hq.1.le, hq.2.le⟩
        rw [disjoint_singleton_right, not_not] at this
        exact this
      have h3 : Ioo (x : ℝ) y ⊆ closure (Ioo (x : ℝ) y ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h4 : Icc (x : ℝ) y ⊆ {t : ℝ | realPt t ∈ c.trace} := by
        rw [← closure_Ioo hxy.ne]
        exact closure_minimal (h3.trans (closure_minimal hsub hC)) hC
      exact h4 hz
    · intro h x y hxy hn
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
      obtain ⟨r, h3, h4⟩ := exists_rat_btwn h2
      obtain ⟨z, hz, hz'⟩ := h q r ⟨h3, (image_mono (Icc_subset_Icc h1.le h4.le)).trans hn⟩
      exact ⟨z, ⟨h1.le.trans hz.1, hz.2.trans h4.le⟩, disjoint_singleton_right.1 hz'⟩
  rw [h]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => measurableSet_imp _ ?_
  rw [show {c : Curve | ∃ z : ℚ, (z : ℝ) ∈ Icc (x : ℝ) y ∧ Disjoint c.trace {realPt z}} =
    ⋃ z : ℚ, {c : Curve | (z : ℝ) ∈ Icc (x : ℝ) y ∧ Disjoint c.trace {realPt z}} by ext c; simp]
  exact MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter (N4_1.measurableSet_disjoint_trace isCompact_singleton)

theorem clear_mono {p : Profile} {d d' : ℝ} (h : p.clearEnds d) (hd : d ≤ d') : p.clearEnds d' :=
  ⟨h.1.trans_le hd, fun s i => (h.2 s i).trans_le hd⟩

variable {A : Scheme} {Φ : Strand A}

/-! ### The geometry of a strand -/

theorem tubeOK_edge {J : Junction} (h : J.OK) {s : Side} (hw : J.e.wallValue (J.p.wall s) ≠ 0) :
    TubeOK (wide (J.A.edge J.h s)) J.e J.L := by
  obtain ⟨v1, v2, -, -, v5, -, -⟩ := h.valid.2.1 J.h s hw
  have t := h.models.edgeThrough J.h s hw
  have b := h.models.edgeBox J.h s hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b12, b13, -⟩ := b.valid
  rw [b.box, b.outer] at b12 b13
  exact ⟨h.pos, v1, v2, v5, t.banks, t.banks, fun _ h => h, b12, b13⟩

theorem place_of {D : ℝ} (hv : ∀ e, (A e).valid Φ.p e Φ.L) (B₀ : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Strand.Based Φ.p Φ.L A Φ.b Φ.J₁)
    {M₀ M₁ : ℝ} (h₀ : Φ.a.wallValue Φ.u ≠ 0 → Short Φ.J₀ Φ.s M₀) (h₁ : Φ.b.wallValue Φ.u ≠ 0 → Short Φ.J₁ Φ.s M₁)
    (hD : 80 * Φ.L + |M₀| + |M₁| ≤ D) (ok : Φ.OK D) : Place Φ := by
  have L0 : 0 < Φ.L := B₀.len ▸ B₀.ok.pos
  have dp : ∀ e, Φ.D ≤ Φ.h e := fun e =>
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)
  have a0 := abs_nonneg M₀; have a1 := abs_nonneg M₁
  have hd := ok.deep
  have tb : ∀ e, e.wallValue Φ.u ≠ 0 → TubeOK (wide (lbl Φ e)) e Φ.L := fun e he => by
    have key : ∀ (J : Junction), Strand.Based Φ.p Φ.L A e J → lbl Φ e = J.A.edge J.h Φ.s → TubeOK (wide (lbl Φ e)) e Φ.L :=
      fun J B hl => by
        rw [hl, ← B.len]
        have := tubeOK_edge B.ok (s := Φ.s) (by rw [B.at_, B.prof]; exact he)
        rwa [B.at_] at this
    rcases end_cases Φ.i e with h | h
    · subst h; exact key _ B₀ (ok.tied₀.edges Φ.s)
    · subst h; exact key _ B₁ (ok.tied₁.edges Φ.s)
  refine ⟨⟨hv, L0, tb, fun e => by linarith [dp e]⟩, ⟨B₀.ok, B₀.at_, B₀.len, B₀.prof, ok.tied₀.edges Φ.s, fun h => ⟨M₀, h₀ h, ?_⟩⟩,
    ⟨B₁.ok, B₁.at_, B₁.len, B₁.prof, ok.tied₁.edges Φ.s, fun h => ⟨M₁, h₁ h, ?_⟩⟩⟩
  · linarith [dp (oth Φ.a), dp Φ.a, le_abs_self M₀]
  · linarith [dp (oth Φ.b), dp Φ.b, le_abs_self M₁]

/-! ### Almost sure facts on the walk -/

/-- Almost surely the walk is a simple chord without wall interval near its boxed ends. -/
theorem ae_walk (hW : WallStep) (hk : ordinary Φ.k) (hp : Φ.p.valid) (hw : Φ.p.one = none) (G : Geo Φ)
    (hd : ∀ e, Φ.p.clearEnds (Φ.h e - 40 * Φ.L)) {x : Curve} (hx : Middle x) :
    ∀ᵐ y ∂Φ.pre x, Before Φ y ∧ ∀ᵐ c ∂Φ.run x y, (chord Φ.i c).Simple ∧ halfChord (chord Φ.i c) ∧ NoWall Φ c := by
  have cE := N11_4.countable_end
  have L0 := G.pos
  have : IsProbabilityMeasure (Φ.p.sideKernel Φ.k Φ.s x) := N7_4Fin.sidek_prob x
  have safe := safe_side hk hp hw hx Φ.s
  have wall : ∀ᵐ y ∂Φ.p.sideKernel Φ.k Φ.s x, ∀ e₁ e : End,
      (0 < e.wallValue (Φ.p.wall Φ.s) → ThinAt e (Φ.h e₁ - 40 * Φ.L) y.1) ∧ (e.wallValue (Φ.p.wall Φ.s) < 0 →
        y.1.trace ∩ e.near (Φ.h e₁ - 40 * Φ.L) ⊆ closure Φ.s.physicalRay → ThinAt e (Φ.h e₁ - 40 * Φ.L) y.2) :=
    ae_all_iff.2 fun e₁ => hW Φ.k hk Φ.p hp hw Φ.s x hx _ (hd e₁)
  have near : ∀ e : End, e.near (Φ.h e - 4 * Φ.L) ⊆ e.near (Φ.h e - 40 * Φ.L) := fun e => near_mono (by linarith)
  cases hi : Φ.i
  · have hrun : ∀ y, Φ.run x y = (Φ.p.sideKernel Φ.k Φ.s x).condKernel y := fun y => by unfold Strand.run; rw [hi]; rfl
    have hpre : Φ.pre x = ((Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst).restrict (FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) := by
      unfold Strand.pre; rw [hi]; rfl
    have dis : (Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst ⊗ₘ (Φ.p.sideKernel Φ.k Φ.s x).condKernel = Φ.p.sideKernel Φ.k Φ.s x :=
      Measure.disintegrate _ _
    have two := safe.and wall
    rw [← dis] at two
    have two' := Measure.ae_ae_of_ae_compProd two
    rw [hpre]
    filter_upwards [ae_restrict_of_ae two', ae_restrict_mem (measurableSet_firstTest G.val Φ.C Φ.s)] with y h1 h2
    refine ⟨fun _ => h2, ?_⟩
    rw [hrun]
    filter_upwards [h1] with c h3
    obtain ⟨h4, h5⟩ := h3
    refine ⟨N14_1.simple_rev h4.2.2.2.1, h4.2.1, fun e he o ho hn => ?_⟩
    have he' : e.wallValue (Φ.p.wall Φ.s) < 0 := by unfold N11_4Sde.Boxed at he; rw [hi] at he; exact he
    exact noReal_of_thin ((h5 e e).2 he' (trace_outward e y ▸ (h2.2.2.1 e he'.le).1)) ho (hn.trans (near e)) Φ.s
  · have hrun : ∀ y, Φ.run x y = (Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst := fun y => by unfold Strand.run; rw [hi]; rfl
    refine Eventually.of_forall fun y => ⟨fun h => absurd (hi.symm.trans h) (by decide), ?_⟩
    rw [hrun]
    have h1 : ∀ᵐ c ∂(Φ.p.sideKernel Φ.k Φ.s x).map Prod.fst, c ∈ ({c : Curve | c.Simple} ∩ {c | halfChord c}) ∩
        ⋂ e : End, {c | 0 < e.wallValue (Φ.p.wall Φ.s) → ThinAt e (Φ.h e - 40 * Φ.L) c} := by
      refine (ae_map_iff (p := fun c => c ∈ ({c : Curve | c.Simple} ∩ {c | halfChord c}) ∩
        ⋂ e : End, {c | 0 < e.wallValue (Φ.p.wall Φ.s) → ThinAt e (Φ.h e - 40 * Φ.L) c}) measurable_fst.aemeasurable
          ((N4_5I.measurableSet_simple.inter measurableSet_halfChord_c).inter
            (MeasurableSet.iInter fun e => measurableSet_imp _ (meas_thin e _)))).2 ?_
      filter_upwards [safe, wall] with y h1 h2
      exact ⟨⟨h1.2.2.1, h1.1⟩, mem_iInter.2 fun e => (h2 e e).1⟩
    filter_upwards [h1] with c h2
    refine ⟨h2.1.1, h2.1.2, fun e he o ho hn => ?_⟩
    have he' : 0 < e.wallValue (Φ.p.wall Φ.s) := by unfold N11_4Sde.Boxed at he; rw [hi] at he; exact he
    exact noReal_of_thin (mem_iInter.1 h2.2 e he') ho (hn.trans (near e)) Φ.s

/-! ### The assembly -/

theorem holds_of (hW : WallStep) (hk : ordinary Φ.k) (hp : Φ.p.valid) (hw : Φ.p.one = none) (P : Place Φ)
    (hd : ∀ e, Φ.p.clearEnds (Φ.h e - 40 * Φ.L)) {Q : JoinData} (H : Good Q Φ) : JoinHolds Q Φ := by
  have G := P.geo
  refine ⟨fun w q m h => (H.ps _).trans (H.inv w q m h), fun x hx => Eventually.of_forall fun y => (meas_pieces G).aemeasurable,
    fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [ae_walk hW hk hp hw G hd hx.1] with y ⟨hy, h1⟩
    filter_upwards [h1] with c ⟨h2, h3, h4⟩
    exact ⟨fun hc => ⟨arr_of_test P hy hc, H.up y c hy hc _⟩, fun h => H.down y c (sees_of_arr P hy h2 h3 h4 h.1) _ h.2⟩
  · filter_upwards [ae_walk hW hk hp hw G hd hx.1] with y ⟨hy, _⟩
    exact Eventually.of_forall fun c hc => read_eq G hy hc

/-- **`JoinPart` for both walks**, from the two named steps. -/
theorem joinPart_of (h₁ : ShortStep) (h₂ : WallStep) (i : Bool) (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid)
    (hw : p.one = none) : JoinPart N11_4Gek.AdmUsedK i k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ B₀ B₁ s => ?_
  have hv : ∀ e, (A e).valid p e L := hA.1.1.redraw.1
  have sh : ∀ {e : End} {J : Junction}, Strand.Based p L A e J → ∃ M, e.wallValue (p.wall s) ≠ 0 → Short J s M := fun {e J} B => by
    by_cases h : e.wallValue (p.wall s) = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨M, hM⟩ := h₁ J B.ok s (by rw [B.at_, B.prof]; exact h)
      exact ⟨M, fun _ => hM⟩
  obtain ⟨M₀, m₀⟩ := sh B₀
  obtain ⟨M₁, m₁⟩ := sh B₁
  choose Q hQ using fun (C : Copy A) (D : ℝ) => exists_good (⟨k, p, L, i, s, C, D, J₀, J₁, 0, 0⟩ : Strand A)
  refine ⟨80 * L + |M₀| + |M₁|, 40 * L, Q, fun C D D₀ D₁ => ?_⟩
  intro Φ ok
  have P : Place Φ := place_of (Φ := Φ) hv B₀ B₁ m₀ m₁ le_rfl ok
  have G := P.geo
  have G₀ : Geo (⟨k, p, L, i, s, C, D, J₀, J₁, 0, 0⟩ : Strand A) := ⟨G.val, G.pos, G.tube, G.deep⟩
  have g := hQ C D G₀
  have H : Good (Q C D) Φ := ⟨g.ps, g.inv, g.shape, g.up, fun y c S => g.down y c ⟨S.before, S.simple, S.half, S.hit,
    ⟨S.oa.fin, S.oa.box, S.oa.flat, S.oa.twin⟩, ⟨S.ob.fin, S.ob.box, S.ob.flat, S.ob.twin⟩⟩⟩
  have L0 : 0 < L := G.pos
  have hd : ∀ e, Φ.p.clearEnds (Φ.h e - 40 * Φ.L) := fun e => clear_mono ok.clear (sub_le_sub_right
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)) _)
  exact ⟨holds_of h₂ hk hp hw P hd H, fun R hR => near_of_good G H hR⟩

end IGBlueprint.Lib.N11_4Sdj

end
