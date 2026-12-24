import IGBlueprint.Lib.N11_4MiddleRoot
import IGBlueprint.Lib.N11_4SlitGate
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.CurveBorel

/-!
# Node 11.4: the two gates at the first end from their physical pictures

`MidFirstQuads` is `MidFirstGates` with no gate in chart coordinates: one asks only for the
alternative chord and for physical pictures `W z i` of the two gates, measurable in the record and
clear for the chord.  `midFirstGates_of_quads` reads the gates in the coordinates of both chords.
The gate of the path's chord is `exists_rails`; the gate of the alternative chord is the same, and it
is measurable in the record because on the open rectangle it is the inverse of the chart, and on the
rails the limit of that inverse.
-/

noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib

/-! ## The inverse of a measurable family of charts -/

theorem isOpen_halfRegion : IsOpen half := N17_2Far.isOpen_half

/-- A chart value is found over an open set if it is found over one of countably many compact
sets, and there by approximation on a countable dense set. -/
theorem measurableSet_chart_hits {X : Type} [MeasurableSpace X] {f : X → SphereMap} {R : Set X}
    (hR : MeasurableSet R) (hm : ∀ u, Measurable fun x => f x u)
    (hc : ∀ x ∈ R, ContinuousOn (f x) half) {A : Set Sph} (hA : IsOpen A) (hAh : A ⊆ half) :
    MeasurableSet {p : X × Sph | p.1 ∈ R ∧ ∃ u ∈ A, f p.1 u = p.2} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  obtain ⟨F, hFc, -, hFU, -⟩ := hA.exists_iUnion_isClosed
  have hcp : ∀ n, IsCompact (F n) := fun n => (hFc n).isCompact
  have key : ∀ n, MeasurableSet {p : X × Sph | p.1 ∈ R ∧ ∃ u ∈ F n, f p.1 u = p.2} := by
    intro n
    obtain ⟨D, hDF, hDc, hFD⟩ :=
      TopologicalSpace.IsSeparable.exists_countable_dense_subset
        (TopologicalSpace.IsSeparable.of_separableSpace (F n))
    have e : {p : X × Sph | p.1 ∈ R ∧ ∃ u ∈ F n, f p.1 u = p.2} =
        (Prod.fst ⁻¹' R) ∩ ⋂ m : ℕ, ⋃ u ∈ D,
          {p : X × Sph | dist (f p.1 u) p.2 < 1 / ((m : ℝ) + 1)} := by
      ext p
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨hp, u, hu, e⟩
        refine ⟨hp, fun m => ?_⟩
        have hsub : F n ⊆ half := (subset_iUnion F n).trans (hFU ▸ hAh)
        have hcont : ContinuousOn (f p.1) (F n) := (hc _ hp).mono hsub
        obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hcont u hu) (1 / ((m : ℝ) + 1))
          (by positivity)
        obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.1 (hFD hu) δ hδ
        refine ⟨v, hv, ?_⟩
        rw [← e]
        exact h (hDF hv) (by rwa [dist_comm])
      · rintro ⟨hp, h⟩
        refine ⟨hp, ?_⟩
        choose v hv hd using h
        have hsub : F n ⊆ half := (subset_iUnion F n).trans (hFU ▸ hAh)
        have hcont : ContinuousOn (f p.1) (F n) := (hc _ hp).mono hsub
        obtain ⟨u, hu, σ, hσ, hlim⟩ := (hcp n).tendsto_subseq (fun m => hDF (hv m))
        refine ⟨u, hu, ?_⟩
        have h1 : Tendsto (fun j => f p.1 (v (σ j))) atTop (𝓝 (f p.1 u)) :=
          (hcont u hu).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨hlim, Eventually.of_forall fun j => hDF (hv (σ j))⟩)
        have h2 : Tendsto (fun j => f p.1 (v (σ j))) atTop (𝓝 p.2) := by
          rw [tendsto_iff_dist_tendsto_zero]
          have h0 : Tendsto (fun j => 1 / ((σ j : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
          exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hd (σ j)).le) h0
        exact tendsto_nhds_unique h1 h2
    rw [e]
    refine (measurable_fst hR).inter (MeasurableSet.iInter fun m =>
      MeasurableSet.biUnion hDc fun u _ => ?_)
    exact measurableSet_lt (((hm u).comp measurable_fst).dist measurable_snd) measurable_const
  have e : {p : X × Sph | p.1 ∈ R ∧ ∃ u ∈ A, f p.1 u = p.2} =
      ⋃ n, {p : X × Sph | p.1 ∈ R ∧ ∃ u ∈ F n, f p.1 u = p.2} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, ← hFU]
    constructor
    · rintro ⟨hp, u, ⟨n, hn⟩, e⟩
      exact ⟨n, hp, u, hn, e⟩
    · rintro ⟨n, hp, u, hn, e⟩
      exact ⟨hp, u, ⟨n, hn⟩, e⟩
  rw [e]
  exact MeasurableSet.iUnion key

/-- The inverse over `half` of a measurable family of injective charts is measurable. -/
theorem measurable_chart_inverse {X : Type} [MeasurableSpace X] {f : X → SphereMap} {R : Set X}
    (hR : MeasurableSet R) (hm : ∀ u, Measurable fun x => f x u)
    (hc : ∀ x ∈ R, ContinuousOn (f x) half) (hi : ∀ x ∈ R, InjOn (f x) half) :
    Measurable fun p : X × Sph => open Classical in
      if p.1 ∈ R then InverseOn (f p.1) half p.2 else pt 0 := by
  classical
  set d : Sph := Classical.epsilon (fun _ : Sph => False) with hd
  refine measurable_of_isOpen fun O hO => ?_
  have hH := measurableSet_chart_hits hR hm hc isOpen_halfRegion subset_rfl
  have hHO := measurableSet_chart_hits hR hm hc (isOpen_halfRegion.inter hO) inter_subset_left
  have hR' : MeasurableSet {p : X × Sph | p.1 ∈ R} := measurable_fst hR
  have e : (fun p : X × Sph => if p.1 ∈ R then InverseOn (f p.1) half p.2 else pt 0) ⁻¹' O =
      {p : X × Sph | p.1 ∈ R ∧ ∃ u ∈ half ∩ O, f p.1 u = p.2} ∪
      (({p : X × Sph | p.1 ∈ R} \ {p : X × Sph | p.1 ∈ R ∧ ∃ u ∈ half, f p.1 u = p.2}) ∩
        {_p : X × Sph | d ∈ O}) ∪
      ({p : X × Sph | p.1 ∈ R}ᶜ ∩ {_p : X × Sph | pt 0 ∈ O}) := by
    ext p
    by_cases hp : p.1 ∈ R
    · simp only [mem_preimage, if_pos hp, mem_union, mem_inter_iff, Set.mem_sdiff, mem_compl_iff,
        mem_setOf_eq, hp, true_and, not_true, false_and, or_false]
      by_cases hex : ∃ u ∈ half, f p.1 u = p.2
      · have hspec : InverseOn (f p.1) half p.2 ∈ half ∧
            f p.1 (InverseOn (f p.1) half p.2) = p.2 :=
          Classical.epsilon_spec (p := fun x => x ∈ half ∧ f p.1 x = p.2) hex
        constructor
        · intro h
          exact Or.inl ⟨_, ⟨hspec.1, h⟩, hspec.2⟩
        · rintro (⟨u, ⟨hu, huO⟩, e⟩ | ⟨h, -⟩)
          · rwa [hi _ hp hspec.1 hu (hspec.2.trans e.symm)]
          · exact absurd hex h
      · have h0 : InverseOn (f p.1) half p.2 = d := by
          have : (fun x => x ∈ half ∧ f p.1 x = p.2) = fun _ => False := by
            funext x
            exact eq_false fun h => hex ⟨x, h⟩
          show Classical.epsilon (fun x => x ∈ half ∧ f p.1 x = p.2) = d
          rw [this]
        rw [h0]
        constructor
        · exact fun h => Or.inr ⟨hex, h⟩
        · rintro (⟨u, ⟨hu, -⟩, e⟩ | ⟨-, h⟩)
          · exact absurd ⟨u, hu, e⟩ hex
          · exact h
    · rw [mem_preimage, if_neg hp]
      simp [hp]
  rw [e]
  exact (hHO.union ((hR'.diff hH).inter (MeasurableSet.const _))).union
    (hR'.compl.inter (MeasurableSet.const _))

/-! ## The points of the open rectangle near a point with rails -/

/-- Points of the open rectangle tending to a point of the rectangle with rails. -/
def inner (n : ℕ) (w : ℂ) : ℂ :=
  ⟨w.re, max (1 / ((n : ℝ) + 3)) (min w.im (1 - 1 / ((n : ℝ) + 3)))⟩

theorem inner_mem {w : ℂ} (hw : w ∈ withRails) (n : ℕ) : inner n w ∈ rect := by
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
  have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by have := n.cast_nonneg (α := ℝ); linarith)
  refine ⟨hw.1, ?_, ?_⟩
  · exact lt_of_lt_of_le h0 (le_max_left _ _)
  · show max (1 / ((n : ℝ) + 3)) (min w.im (1 - 1 / ((n : ℝ) + 3))) < 1
    exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))

theorem continuous_inner (n : ℕ) : Continuous (inner n) := by
  have e : inner n = fun w => (w.re : ℂ) +
      (max (1 / ((n : ℝ) + 3)) (min w.im (1 - 1 / ((n : ℝ) + 3))) : ℝ) * Complex.I := by
    funext w
    exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  fun_prop

theorem tendsto_inner {w : ℂ} (hw : w ∈ withRails) :
    Tendsto (fun n => inner n w) atTop (𝓝[rect] w) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => inner_mem hw n⟩
  have e : (fun n => inner n w) = fun n : ℕ => (w.re : ℂ) +
      (max (1 / ((n : ℝ) + 3)) (min w.im (1 - 1 / ((n : ℝ) + 3))) : ℝ) * Complex.I := by
    funext n
    exact Complex.mk_eq_add_mul_I _ _
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1 : Tendsto (fun n : ℕ => max (1 / ((n : ℝ) + 3)) (min w.im (1 - 1 / ((n : ℝ) + 3))))
      atTop (𝓝 (max 0 (min w.im (1 - 0)))) :=
    h0.max (tendsto_const_nhds.min (tendsto_const_nhds.sub h0))
  have h2 : max 0 (min w.im (1 - 0)) = w.im := by
    rw [sub_zero, min_eq_left hw.2.2, max_eq_right hw.2.1]
  rw [h2] at h1
  have h3 : Tendsto (fun n => inner n w) atTop (𝓝 ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) := by
    rw [e]
    exact tendsto_const_nhds.add
      (((Complex.continuous_ofReal.tendsto _).comp h1).mul tendsto_const_nhds)
  rwa [Complex.re_add_im] at h3

theorem measurableSet_withRails : MeasurableSet withRails :=
  (measurableSet_lt (Complex.continuous_re.abs.measurable) measurable_const).inter
    (Complex.continuous_im.measurable measurableSet_Icc)

/-! ## The statement -/

/-- `W` is the physical picture of a gate which is clear for `d`. -/
structure ClearPic (d : ChordData) (W : ℂ → Sph) : Prop where
  cont : ContinuousOn W withRails
  inj : InjOn W withRails
  maps : MapsTo W rect d.region
  off : ∀ z ∈ withRails \ rect, W z ∉ d.region ∧ W z ≠ d.goal ∧
    ∀ m ∈ insert (0 : ℝ) d.w.marks, W z ≠ d.f (realPt m)

/-- What is asked at one chord of the path. -/
structure QuadAt (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (x : MidChord) (N : ℕ) (B : ℝ) : Prop where
  bounded₀ : x.d.bounded N B
  bounded₁ : (alt (x.record J₀ κ)).bounded N B
  same : ∀ i, EqOn (W (x.record J₀ κ) i) (phys (x.key J₀ J₁ κ) i) withRails
  clear : ∀ i, ClearPic x.d (phys (x.key J₀ J₁ κ) i)
  disj : Disjoint (phys (x.key J₀ J₁ κ) 0 '' withRails) (phys (x.key J₀ J₁ κ) 1 '' withRails)
  -- the two preimages reached from inside a gate carry the same reading
  rails : ∀ i, ∀ z ∈ withRails \ rect, ∀ u v : Sph,
    Tendsto (fun n => InverseOn x.d.f half (phys (x.key J₀ J₁ κ) i (inner n z))) atTop (𝓝 u) →
    Tendsto (fun n => InverseOn (alt (x.record J₀ κ)).f half (phys (x.key J₀ J₁ κ) i (inner n z)))
      atTop (𝓝 v) →
    x.d.sameReading (alt (x.record J₀ κ)) u v
  part : ∃ U : Set Sph,
    U = connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    U = connectedComponentIn
      ((alt (x.record J₀ κ)).region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    (∀ i, ∀ w ∈ rect, phys (x.key J₀ J₁ κ) i w ∈ U ↔ w.re < 0) ∧
    ∀ m, x.Arc J₀ J₁ κ m → m.openTrace ⊆ U ∧
      Disjoint m.trace (⋃ i, phys (x.key J₀ J₁ κ) i '' withRails)

/-- The alternative chord and the physical pictures of the two gates at the first end. -/
def MidFirstQuads : Prop := MidSetup fun J₀ J₁ κ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → x.record J₀ κ ∈ R) ∧
      ∀ z ∈ R, (alt z).good ∧ ∀ i, ClearPic (alt z) (W z i)) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
        (alt (x.record J₀ κ)).agrees (alt (y.record J₀ κ)) Z) ∧
    GateBounds phys (midKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → QuadAt J₀ J₁ κ alt phys W x N B

/-! ## The gates -/

/-- The gate read in chart coordinates is, at every point with rails, the limit of the inverse of
the chart at points of the open rectangle. -/
theorem tendsto_gate_inverse {d : ChordData} (hd : d.good) {g : Gate} {W : ℂ → Sph} (hg : Rails g d)
    (he : EqOn (d.f ∘ g) W withRails) {z : ℂ} (hz : z ∈ withRails) :
    Tendsto (fun n => InverseOn d.f half (W (inner n z))) atTop (𝓝 (g z)) := by
  have hsub : rect ⊆ withRails := fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hi : InjOn d.f half := hd.2.1.1.2.2.1.injOn
  have h : ∀ n, InverseOn d.f half (W (inner n z)) = g (inner n z) := by
    intro n
    have hm := inner_mem hz n
    have hx : g (inner n z) ∈ half ∧ d.f (g (inner n z)) = W (inner n z) :=
      ⟨hg.maps hm, he (hsub hm)⟩
    have hs : InverseOn d.f half (W (inner n z)) ∈ half ∧
        d.f (InverseOn d.f half (W (inner n z))) = W (inner n z) :=
      Classical.epsilon_spec (p := fun x => x ∈ half ∧ d.f x = W (inner n z)) ⟨_, hx⟩
    exact hi hs.1 hx.1 (hs.2.trans hx.2.symm)
  refine Tendsto.congr (fun n => (h n).symm) ?_
  exact (hg.cont z hz).tendsto.comp ((tendsto_inner hz).mono_right (nhdsWithin_mono _ hsub))

theorem midFirstGates_of_quads (h : MidFirstQuads) : MidFirstGates := by
  classical
  intro J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, hB, alt, phys, W, halt, haltf, hW, ⟨R, hR, hOKR, hRa⟩, hloc, hgb, hat⟩ :=
    h J₀ J₁ hE κ hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  have hex : ∀ z ∈ R, ∀ i, ∃ g : Gate, Rails g (alt z) ∧ EqOn ((alt z).f ∘ g) (W z i) withRails :=
    fun z hz i => exists_rails (hRa z hz).1 ((hRa z hz).2 i).cont ((hRa z hz).2 i).inj
      ((hRa z hz).2 i).maps ((hRa z hz).2 i).off
  have hex0 : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → ∀ i, ∃ g : Gate, Rails g x.d ∧
      EqOn (x.d.f ∘ g) (phys (x.key J₀ J₁ κ) i) withRails := fun x ok i =>
    have c := (hat x ok).clear i
    exists_rails ok.good c.cont c.inj c.maps c.off
  choose g₁' hg₁r hg₁e using hex
  choose g₀' hg₀r hg₀e using hex0
  set g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate := fun z i w =>
    if h : z ∈ R ∧ w ∈ withRails then g₁' z h.1 i w else pt 0 with hg₁
  set g₀ : MidChord → Fin 2 → Gate := fun x i =>
    if ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ then g₀' x ok i else fun _ => pt 0 with hg₀
  have e₁ : ∀ z (hz : z ∈ R) i, EqOn (g₁ z i) (g₁' z hz i) withRails := by
    intro z hz i w hw
    rw [hg₁]
    exact dif_pos ⟨hz, hw⟩
  have e₀ : ∀ x (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) i, g₀ x i = g₀' x ok i := by
    intro x ok i
    rw [hg₀]
    dsimp only
    rw [dif_pos ok]
  have hr₁' : ∀ z (hz : z ∈ R) i, Rails (g₁ z i) (alt z) := by
    intro z hz i
    have hr := hg₁r z hz i
    have he := e₁ z hz i
    have hsub : rect ⊆ withRails := fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    refine ⟨hr.cont.congr he, hr.inj.congr he.symm, hr.maps.congr ((he.symm).mono hsub),
      fun w hw => ?_⟩
    rw [he hw.1]
    exact hr.rails w hw
  have heq₁ : ∀ z (hz : z ∈ R) i, EqOn ((alt z).f ∘ g₁ z i) (W z i) withRails := by
    intro z hz i w hw
    show (alt z).f (g₁ z i w) = W z i w
    rw [e₁ z hz i hw]
    exact hg₁e z hz i hw
  have hm₁ : ∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => g₁ p.1 i p.2 := by
    intro i
    letI : MetricSpace Sph := CurveBorel.sphMetric
    set S : Set (((ℝ × ℝ) × Key) × ℂ) := {p | p.1 ∈ R ∧ p.2 ∈ withRails} with hS
    have hSm : MeasurableSet S := (measurable_fst hR).inter
      (measurable_snd measurableSet_withRails)
    have hinv := measurable_chart_inverse (X := (ℝ × ℝ) × Key) (f := fun z => (alt z).f) hR
      (fun u => haltf.comp (measurable_id.prodMk measurable_const))
      (fun z hz => (hRa z hz).1.2.1.2.mono subset_closure)
      (fun z hz => (hRa z hz).1.2.1.1.2.2.1.injOn)
    set F : ℕ → ((ℝ × ℝ) × Key) × ℂ → Sph := fun n p =>
      if p ∈ S then (if p.1 ∈ R then InverseOn (alt p.1).f half (W p.1 i (inner n p.2)) else pt 0)
      else pt 0 with hF
    have hFm : ∀ n, Measurable (F n) := by
      intro n
      refine Measurable.ite hSm ?_ measurable_const
      exact hinv.comp (measurable_fst.prodMk ((hW i).comp
        (measurable_fst.prodMk ((continuous_inner n).measurable.comp measurable_snd))))
    refine measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.2 fun p => ?_)
    by_cases hp : p ∈ S
    · have hlim := tendsto_gate_inverse (hRa _ hp.1).1 (hr₁' _ hp.1 i) (heq₁ _ hp.1 i) hp.2
      refine hlim.congr fun n => ?_
      rw [hF]
      dsimp only
      rw [if_pos hp, if_pos hp.1]
    · have h0 : g₁ p.1 i p.2 = pt 0 := by
        rw [hg₁]
        exact dif_neg hp
      rw [h0]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hF]
      dsimp only
      rw [if_neg hp]
  refine ⟨N, B, hB, alt, phys, g₀, g₁, halt, haltf, hm₁, ⟨R, hR, hOKR, fun z hz => ?_⟩, hloc,
    hgb, fun x ok => ?_⟩
  · exact ⟨(hRa z hz).1.2.1.2, (hRa z hz).1.2.1.1.2.2.1.injOn, fun i => (hr₁' z hz i).cont⟩
  have hx := hat x ok
  have hz := hOKR x ok
  have hr₀ : ∀ i, Rails (g₀ x i) x.d := fun i => e₀ x ok i ▸ hg₀r x ok i
  have heq₀ : ∀ i, EqOn (x.d.f ∘ g₀ x i) (phys (x.key J₀ J₁ κ) i) withRails := fun i =>
    e₀ x ok i ▸ hg₀e x ok i
  have heq : ∀ i, EqOn ((alt (x.record J₀ κ)).f ∘ g₁ (x.record J₀ κ) i)
      (phys (x.key J₀ J₁ κ) i) withRails := fun i => (heq₁ _ hz i).trans (hx.same i)
  have hdisj : ∀ (g : Fin 2 → Gate) (f : SphereMap),
      (∀ i, EqOn (f ∘ g i) (phys (x.key J₀ J₁ κ) i) withRails) →
      Disjoint (g 0 '' withRails) (g 1 '' withRails) := by
    intro g f hg
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    refine disjoint_left.1 hx.disj ⟨a, ha, (hg 0 ha).symm⟩ ⟨b, hb, ?_⟩
    exact (hg 1 hb).symm.trans (congrArg f e)
  refine ⟨hx.bounded₀, (hRa _ hz).1, hx.bounded₁, hr₀, hr₁' _ hz,
    hdisj (g₀ x) x.d.f heq₀, hdisj (g₁ (x.record J₀ κ)) _ heq, heq₀, heq, fun i w hw => ?_,
    hx.part⟩
  refine hx.rails i w hw _ _ ?_ ?_
  · exact tendsto_gate_inverse ok.good (hr₀ i) (heq₀ i) hw.1
  · exact tendsto_gate_inverse (hRa _ hz).1 (hr₁' _ hz i) (heq i) hw.1

end IGBlueprint.Lib.N11_4
