import IGBlueprint.Lib.N5_3FinMeanEx
import IGBlueprint.Lib.N5_3FinObs
import IGBlueprint.Lib.N5_3FinReads
import IGBlueprint.Lib.AeFactor

/-! A jointly measurable version of the two-curve mean. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N3_2 N6_6Region N4_5J

variable {σ : Side} {c y : Curve} {p q p' q' : Pocket} {k e b : ℝ} {w₁ w₂ v : Word}

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Which region is read, and the marks of the charts. -/
abbrev ReadIx : Type := Fin 3 × ℚ × ℚ

/-- The point read by an index. -/
def readPt (σ : Side) (i : ReadIx) (x : (Curve × Curve) × ℂ) : ℂ :=
  if i.1 = 0 then coordOf (markChart σ.opp i.2.1 x.1.1) x.2
  else if i.1 = 1 then coordOf (markChart σ i.2.1 x.1.2) x.2
  else coordOf (markChart σ i.2.1 x.1.1)
    (coordOf (markChart σ.opp i.2.2 (obsBranch σ i.2.1 x.1)) x.2)

/-- The value read by an index. -/
def readVal (k e : ℝ) (σ : Side) (M₁ M₂ : Curve → ℂ → ℝ) (i : ReadIx) (x : (Curve × Curve) × ℂ) : ℝ :=
  if i.1 = 0 then M₁ x.1.1 (readPt σ i x)
  else if i.1 = 1 then M₂ x.1.2 (readPt σ i x) - e
  else gapH k e σ x.2 + chi k *
    (argObs σ (markChart σ i.2.1 x.1.1) (coordOf (markChart σ.opp i.2.2 (obsBranch σ i.2.1 x.1)) x.2) +
      argObs σ.opp (markChart σ.opp i.2.2 (obsBranch σ i.2.1 x.1)) x.2)

/-- The marks are off the curves they are used for. -/
def readOk (σ : Side) (i : ReadIx) (x : (Curve × Curve) × ℂ) : Prop :=
  0 < x.2.im ∧ 0 < i.2.1 ∧ 0 < i.2.2 ∧
    (i.1 = 0 → realPt (σ.opp.sign * i.2.1) ∉ x.1.1.trace) ∧
    (i.1 = 1 → realPt (σ.sign * i.2.1) ∉ x.1.2.trace) ∧
    (i.1 = 2 → realPt (σ.sign * i.2.1) ∉ x.1.1.trace ∧
      realPt (σ.opp.sign * i.2.2) ∉ (obsBranch σ i.2.1 x.1).trace)

theorem measurable_mark_coord {X : Type} [MeasurableSpace X] (s : Side) (r : ℝ) {f : X → Curve}
    {g : X → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => coordOf (markChart s r (f x)) (g x) :=
  measurable_coordOf.comp (((measurable_markChart s r).comp hf).prodMk hg)

theorem measurable_mark_arg {X : Type} [MeasurableSpace X] (s : Side) (r : ℝ) {f : X → Curve}
    {g : X → ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => argObs s (markChart s r (f x)) (g x) := by
  have h1 : Measurable fun x => (markChart s r (f x), g x) :=
    ((measurable_markChart s r).comp hf).prodMk hg
  exact Measurable.comp (g := fun q : BankMap × ℂ => argObs s q.1 q.2)
    (f := fun x => (markChart s r (f x), g x)) (measurable_argObs s) h1

theorem measurable_readPt (σ : Side) (i : ReadIx) : Measurable (readPt σ i) := by
  have h1 : Measurable fun x : (Curve × Curve) × ℂ => x.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun x : (Curve × Curve) × ℂ => x.1.2 := measurable_snd.comp measurable_fst
  have h3 : Measurable fun x : (Curve × Curve) × ℂ => obsBranch σ i.2.1 x.1 :=
    (measurable_obsBranch σ _).comp measurable_fst
  by_cases h0 : i.1 = 0
  · have e : readPt σ i = fun x => coordOf (markChart σ.opp i.2.1 x.1.1) x.2 := by
      funext x; simp only [readPt, ite_eq_left h0]
    rw [e]; exact measurable_mark_coord σ.opp i.2.1 h1 measurable_snd
  by_cases h0' : i.1 = 1
  · have e : readPt σ i = fun x => coordOf (markChart σ i.2.1 x.1.2) x.2 := by
      funext x; simp only [readPt, ite_eq_right h0, ite_eq_left h0']
    rw [e]; exact measurable_mark_coord σ i.2.1 h2 measurable_snd
  · have e : readPt σ i = fun x => coordOf (markChart σ i.2.1 x.1.1)
        (coordOf (markChart σ.opp i.2.2 (obsBranch σ i.2.1 x.1)) x.2) := by
      funext x; simp only [readPt, ite_eq_right h0, ite_eq_right h0']
    rw [e]
    exact measurable_mark_coord σ i.2.1 h1 (measurable_mark_coord σ.opp i.2.2 h3 measurable_snd)

theorem measurable_gapH : Measurable (gapH k e σ) := by
  unfold gapH
  simp only [InteractingSLE.Impl.jumpExt_eq]
  have : Measurable fun ζ : ℂ => Complex.arg (ζ - ((0:ℝ):ℂ)) :=
    Complex.measurable_arg.comp (measurable_id.sub_const _)
  exact measurable_const.add (measurable_const.mul (measurable_const.sub (this.div_const _)))

theorem measurable_readVal {M₁ M₂ : Curve → ℂ → ℝ}
    (hM₁ : Measurable fun x : ℂ × Curve => M₁ x.2 x.1) (hM₂ : Measurable fun x : ℂ × Curve => M₂ x.2 x.1)
    (i : ReadIx) : Measurable (readVal k e σ M₁ M₂ i) := by
  have h1 : Measurable fun x : (Curve × Curve) × ℂ => x.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun x : (Curve × Curve) × ℂ => x.1.2 := measurable_snd.comp measurable_fst
  have h3 : Measurable fun x : (Curve × Curve) × ℂ => obsBranch σ i.2.1 x.1 :=
    (measurable_obsBranch σ _).comp measurable_fst
  by_cases h0 : i.1 = 0
  · have e : readVal k e σ M₁ M₂ i = fun x => M₁ x.1.1 (readPt σ i x) := by
      funext x; simp only [readVal, ite_eq_left h0]
    rw [e]; exact hM₁.comp ((measurable_readPt σ i).prodMk h1)
  by_cases h0' : i.1 = 1
  · have e' : readVal k e σ M₁ M₂ i = fun x => M₂ x.1.2 (readPt σ i x) - e := by
      funext x; simp only [readVal, ite_eq_right h0, ite_eq_left h0']
    rw [e']; exact (hM₂.comp ((measurable_readPt σ i).prodMk h2)).sub_const e
  · have e' : readVal k e σ M₁ M₂ i = fun x => gapH k e σ x.2 + chi k *
        (argObs σ (markChart σ i.2.1 x.1.1) (coordOf (markChart σ.opp i.2.2 (obsBranch σ i.2.1 x.1)) x.2) +
          argObs σ.opp (markChart σ.opp i.2.2 (obsBranch σ i.2.1 x.1)) x.2) := by
      funext x; simp only [readVal, ite_eq_right h0, ite_eq_right h0']
    rw [e']
    exact ((measurable_gapH (k := k) (e := e) (σ := σ)).comp measurable_snd).add
      (measurable_const.mul ((measurable_mark_arg σ i.2.1 h1
        (measurable_mark_coord σ.opp i.2.2 h3 measurable_snd)).add
        (measurable_mark_arg σ.opp i.2.2 h3 measurable_snd)))

theorem measurableSet_readOk (σ : Side) (i : ReadIx) : MeasurableSet {x | readOk σ i x} := by
  have h1 : Measurable fun x : (Curve × Curve) × ℂ => x.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun x : (Curve × Curve) × ℂ => x.1.2 := measurable_snd.comp measurable_fst
  have h3 : Measurable fun x : (Curve × Curve) × ℂ => obsBranch σ i.2.1 x.1 :=
    (measurable_obsBranch σ _).comp measurable_fst
  have hoff (z : Sph) {f : (Curve × Curve) × ℂ → Curve} (hf : Measurable f) :
      MeasurableSet {x | z ∉ (f x).trace} :=
    ((N15_3.measurableSet_mem_trace' z).compl).preimage hf
  refine (measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_snd)).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))))
  · exact MeasurableSet.imp (MeasurableSet.const _) (hoff _ h1)
  · exact MeasurableSet.imp (MeasurableSet.const _) (hoff _ h2)
  · exact MeasurableSet.imp (MeasurableSet.const _) ((hoff _ h1).inter (hoff _ h3))

/-- A mark off the curve picks a pocket and its observed chart. -/
theorem pocket_of_mark (hc : Good c) {r : ℚ} (hr : 0 < r) (hn : realPt (σ.sign * r) ∉ c.trace) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = σ ∧
      EqOn (fillChart (markChart σ r c)) q.chart (closure half) := by
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hn
  obtain ⟨h1, h2⟩ := markChart_spec hc (by exact_mod_cast hr) hq
  exact ⟨q, hq.1, h1, h2⟩

theorem coord_mark {F : BankMap} (hF : EqOn (fillChart F) q.chart (closure half)) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : coordOf F z = localCoord q.chart z :=
  (coordOf_eq F (le_of_lt hz)).trans (coord_congr hF hz)

/-- Every pocket point is read by a rational mark. -/
theorem read_point (hc : Good c) (hp : p.ofChord c) (hs : p.side = σ) {u : Sph}
    (hu : u ∈ onSphere p.dom) : ∃ (r : ℚ) (q : Pocket), 0 < r ∧ realPt (σ.sign * r) ∉ c.trace ∧
      q.ofChord c ∧ q.side = σ ∧ EqOn (fillChart (markChart σ r c)) q.chart (closure half) ∧
      ∃ ζ ∈ QuantumZipper.H, q.chart (pt ζ) = u := by
  obtain ⟨r, h0, hb⟩ := exists_rat hp hs
  obtain ⟨q, hq, hqs, hqd, hF⟩ := exists_mark hc hp (by exact_mod_cast h0 : (0:ℝ) < r) hb
  refine ⟨r, q, h0, Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hb, hq, hqs, hF, ?_⟩
  rw [← hqd, ← N9_8.image_half hq] at hu
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, h⟩ := hu
  exact ⟨ζ, hζ, h⟩

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem ne_opp {s : Side} (h : s ≠ σ) : s = σ.opp := by
  cases σ <;> cases s <;> simp_all [Side.opp]

variable {M₁ M₂ : Curve → ℂ → ℝ}

/-- The reading of an admissible index is the two-curve mean. -/
theorem readVal_eq (D : Duo c y σ) {i : ReadIx} {ζ : ℂ} (h : readOk σ i ((c, y), ζ)) :
    readVal k e σ M₁ M₂ i ((c, y), ζ) =
      jointMean k e σ c y (M₁ c) (M₂ y) (readPt σ i ((c, y), ζ)) := by
  classical
  obtain ⟨hζ, h0, h0', a0, a1, a2⟩ := h
  have hζ' : ζ ∈ QuantumZipper.H := hζ
  have hy := good_pasted D.fwd
  by_cases i0 : i.1 = 0
  · obtain ⟨q, hq, hqs, hF⟩ := pocket_of_mark D.good h0 (a0 i0)
    have hz : readPt σ i ((c, y), ζ) ∈ Zone c σ.opp := by
      simp only [readPt, ite_eq_left i0]
      rw [coord_mark hF hζ']
      exact hqs ▸ zone_mem hq hζ'
    simp only [readVal, jointMean, ite_eq_left i0, ite_eq_left hz]
  by_cases i1 : i.1 = 1
  · obtain ⟨q, hq, hqs, hF⟩ := pocket_of_mark hy h0 (a1 i1)
    have hz : readPt σ i ((c, y), ζ) ∈ Zone y σ := by
      simp only [readPt, ite_eq_right i0, ite_eq_left i1]
      rw [coord_mark hF hζ']
      exact hqs ▸ zone_mem hq hζ'
    simp only [readVal, jointMean, ite_eq_right i0, ite_eq_left i1, ite_eq_left hz,
      ite_eq_right (zone_disjoint D hz)]
  · have i2 : i.1 = 2 := by
      have := i.1.2; apply Fin.ext
      have h1 : i.1.1 ≠ 0 := fun h => i0 (Fin.ext h)
      have h2 : i.1.1 ≠ 1 := fun h => i1 (Fin.ext h)
      show i.1.1 = 2; omega
    obtain ⟨p, hp, hps, hF⟩ := pocket_of_mark D.good h0 (a2 i2).1
    have hb := (obs_eq hy hp hF (inside_branch D.fwd hp hps)).2
    have a3 := (a2 i2).2
    dsimp only at a3
    rw [hb] at a3
    obtain ⟨q, hq, hqs, hF'⟩ := pocket_of_mark (branch_good D.fwd hp hps) h0' a3
    have hw := (pocket_facts hq).2.1 hζ'
    have hz : readPt σ i ((c, y), ζ) = localCoord p.chart (localCoord q.chart ζ) := by
      simp only [readPt, ite_eq_right i0, ite_eq_right i1]
      rw [hb, coord_mark hF' hζ', coord_mark hF hw]
    have hg : GapAt c y σ (readPt σ i ((c, y), ζ)) (p, q, ζ) := ⟨hp, hps, hq, hqs, hζ', hz⟩
    have hg' : ∃ x, GapAt c y σ (readPt σ i ((c, y), ζ)) x := ⟨_, hg⟩
    unfold jointMean
    rw [ite_eq_right (gap_not_opp hg), ite_eq_right (gap_not_near D hg), dite_eq_left hg',
      gapRead_eq (e := e) D.good D.fwd hg'.choose_spec hg]
    simp only [readVal, ite_eq_right i0, ite_eq_right i1, gapRead]
    rw [hb, coord_mark hF' hζ', ← hps, argObs_eq hp (hps ▸ hF) hw, hps, ← hqs,
      argObs_eq hq (hqs ▸ hF') hζ']

theorem zone_read (hc : Good c) {s : Side} {z : ℂ} (hz : z ∈ Zone c s) :
    ∃ r : ℚ, 0 < r ∧ realPt (s.sign * r) ∉ c.trace ∧ ∃ ζ : ℂ, 0 < ζ.im ∧
      coordOf (markChart s r c) ζ = z := by
  obtain ⟨p, hp, hs, hz⟩ := hz
  obtain ⟨r, q, h0, hn, hq, -, hF, ζ, hζ, he⟩ := read_point hc hp hs (mem_image_of_mem pt hz)
  refine ⟨r, h0, hn, ζ, hζ, ?_⟩
  rw [coord_mark hF hζ]
  exact pt_inj ((dom_pt hq hζ).1.trans he)

theorem gap_read (D : Duo c y σ) {z : ℂ} {x : Pocket × Pocket × ℂ} (hx : GapAt c y σ z x) :
    ∃ i ζ, readOk σ i ((c, y), ζ) ∧ readPt σ i ((c, y), ζ) = z := by
  have hy := good_pasted D.fwd
  obtain ⟨p, q, ζ₀⟩ := x
  have hx' := hx
  obtain ⟨hp, hs, hq, hqs, hζ₀, hz⟩ := hx'
  dsimp only at *
  have hzp := (gap_pt hp hq hζ₀).2
  have hze := (gap_pt hp hq hζ₀).1
  rw [← hz] at hzp hze
  obtain ⟨r, p₀, h0, hn, hp₀, hps₀, hF, ζ₁, hζ₁, he⟩ := read_point D.good hp hs hzp
  have hoff := cell_off D.good D.fwd hp hs hq (mem_image_of_mem p.chart (dom_image hq (N4_5.pt_mem_half hζ₀)))
  rw [← hze] at hoff
  have hbr := branch_good D.fwd hp₀ hps₀
  have hu : pt ζ₁ ∈ half \ (p₀.branch y).trace := ⟨N4_5.pt_mem_half hζ₁, fun h => hoff.2 (Or.inr (he ▸
    N6_6Compose.map_branch hp₀ D.fwd.2.1 (D.fwd.2.2.2.1 p₀ hp₀ hps₀) h))⟩
  obtain ⟨q₀, hq₀, huq⟩ := exists_pocket_at hbr hu
  have hqs₀ : q₀.side = σ.opp := by
    refine ne_opp fun h => ?_
    obtain ⟨t, ht, hts, htd, -⟩ := exists_composite D.good D.fwd hp₀ hps₀ hq₀ h
    have h1 : pt z ∈ onSphere t.dom := by rw [htd, ← he]; exact mem_image_of_mem _ huq
    obtain ⟨z', hz', hzz⟩ := h1
    exact gap_not_near D hx ⟨t, ht, hts, pt_inj hzz ▸ hz'⟩
  obtain ⟨r', q₁, h0', hn', hq₁, hqs₁, hF', ζ, hζ, he'⟩ := read_point hbr hq₀ hqs₀ huq
  have hb := (obs_eq hy hp₀ hF (inside_branch D.fwd hp₀ hps₀)).2
  refine ⟨(2, r, r'), ζ, ⟨hζ, h0, h0', fun h => absurd h (show ¬ (2 : Fin 3) = 0 by decide),
    fun h => absurd h (show ¬ (2 : Fin 3) = 1 by decide),
    fun _ => ⟨hn, ?_⟩⟩, ?_⟩
  · dsimp only; rw [hb]; exact hn'
  · simp only [readPt]
    rw [ite_eq_right (show ¬ (2 : Fin 3) = 0 by decide),
      ite_eq_right (show ¬ (2 : Fin 3) = 1 by decide), hb, coord_mark hF' hζ,
      coord_mark hF ((pocket_facts hq₁).2.1 hζ)]
    refine pt_inj ?_
    rw [(gap_pt hp₀ hq₁ hζ).1, he', he]

/-- **A jointly measurable two-curve mean.** -/
theorem exists_joint_mean (hM₁ : Measurable fun x : ℂ × Curve => M₁ x.2 x.1)
    (hM₂ : Measurable fun x : ℂ × Curve => M₂ x.2 x.1) {G : Set (Curve × Curve)}
    (hG : MeasurableSet G) (hD : ∀ x ∈ G, Duo x.1 x.2 σ)
    (h₁ : ∀ x ∈ G, ∀ p : Pocket, p.ofChord x.1 → p.side = σ.opp → PointMean k w₁ p (M₁ x.1))
    (h₂ : ∀ x ∈ G, ∀ q : Pocket, q.ofChord x.2 → q.side = σ → PointMean k w₂ q (M₂ x.2)) :
    ∃ g : (Curve × Curve) × ℂ → ℝ, Measurable g ∧
      ∀ x ∈ G, Joint k w₁ w₂ e x.1 x.2 σ fun z => g (x, z) := by
  let E : Set (ReadIx × ((Curve × Curve) × ℂ)) := {a | a.2.1 ∈ G ∧ readOk σ a.1 a.2}
  have hE : MeasurableSet E := by
    have e : E = ⋃ i : ReadIx, {i} ×ˢ {x : (Curve × Curve) × ℂ | x.1 ∈ G ∧ readOk σ i x} := by
      ext ⟨i, x⟩
      simp [E]
    rw [e]
    exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod
      ((hG.preimage measurable_fst).inter (measurableSet_readOk σ i))
  let π : ReadIx × ((Curve × Curve) × ℂ) → (Curve × Curve) × ℂ := fun a => (a.2.1, readPt σ a.1 a.2)
  have hπ : Measurable π := (measurable_fst.comp measurable_snd).prodMk
    (measurable_from_prod_countable_right fun i => measurable_readPt σ i)
  let φ : ReadIx × ((Curve × Curve) × ℂ) → ℝ := fun a => readVal k e σ M₁ M₂ a.1 a.2
  have hφ : Measurable φ := measurable_from_prod_countable_right fun i => measurable_readVal hM₁ hM₂ i
  obtain ⟨g, hg, hgE⟩ := AeFactor.exists_factor hπ hφ hE
    (ψ := fun a => jointMean k e σ a.1.1 a.1.2 (M₁ a.1.1) (M₂ a.1.2) a.2) (by
      rintro ⟨i, ⟨c, y⟩, ζ⟩ ⟨h1, h2⟩
      exact readVal_eq (hD _ h1) h2)
  refine ⟨g, hg, ?_⟩
  rintro ⟨c, y⟩ hx
  have D := hD _ hx
  have hy := good_pasted D.fwd
  have key : ∀ i ζ, readOk σ i ((c, y), ζ) → g ((c, y), readPt σ i ((c, y), ζ)) =
      jointMean k e σ c y (M₁ c) (M₂ y) (readPt σ i ((c, y), ζ)) := fun i ζ h =>
    (hgE (i, (c, y), ζ) ⟨hx, h⟩).symm.trans (readVal_eq D h)
  have J := jointMean_spec (e := e) D (h₁ _ hx) (h₂ _ hx)
  refine ⟨fun p hp hs => pointMean_congr (J.near p hp hs) fun z hz => ?_,
    fun q hq hqs => pointMean_congr (J.far q hq hqs) fun z hz => ?_,
    fun p q hp hs hq hqs ζ hζ => (?_ : _ = _).trans (J.gap p q hp hs hq hqs ζ hζ)⟩
  · obtain ⟨r, h0, hn, ζ, hζ, he⟩ := zone_read D.good (hs ▸ zone_mem hp hz)
    have hr : readPt σ (0, r, 1) ((c, y), ζ) = localCoord p.chart z := by
      simp only [readPt, ite_true]; exact he
    rw [← hr]
    exact key _ _ ⟨hζ, h0, one_pos, fun _ => hn,
      fun h => absurd h (show ¬ (0 : Fin 3) = 1 by decide),
      fun h => absurd h (show ¬ (0 : Fin 3) = 2 by decide)⟩
  · obtain ⟨r, h0, hn, ζ, hζ, he⟩ := zone_read hy (hqs ▸ zone_mem hq hz)
    have hr : readPt σ (1, r, 1) ((c, y), ζ) = localCoord q.chart z := by
      unfold readPt
      rw [ite_eq_right (show ¬ (1 : Fin 3) = 0 by decide), ite_eq_left rfl]; exact he
    dsimp only
    rw [← hr]
    exact congrArg (· + e) (key _ _ ⟨hζ, h0, one_pos,
      fun h => absurd h (show ¬ (1 : Fin 3) = 0 by decide), fun _ => hn,
      fun h => absurd h (show ¬ (1 : Fin 3) = 2 by decide)⟩)
  · have hg : GapAt c y σ (localCoord p.chart (localCoord q.chart ζ)) (p, q, ζ) :=
      ⟨hp, hs, hq, hqs, hζ, rfl⟩
    obtain ⟨i, ζ', hok, he⟩ := gap_read D hg
    rw [← he]
    exact key _ _ hok

end

end IGBlueprint.Lib.N5_3Fin
