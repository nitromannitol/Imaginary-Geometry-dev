import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N29_11LiftRules
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.PrintedP8dFacts
import IGBlueprint.Lib.PrintedP8dChart
import IGBlueprint.Lib.PrintedP8dFlows
import IGBlueprint.Lib.PrintedP8dProduct

/-!
# The two contact rules for the conic lines: charts of an off line

Lemmas R0 to R3 for `conic_zero_off_rule` and `conic_same_start_rule`.

`DiskSeeds` is the object shared with the later lemmas: on one probability space which carries the
field `h`, for every rational disc with a logarithm `L` the flow lines of angle `φ` from the seeds
of a larger disc `V L`, coupled with `h` so that the two fields agree on `L.win`. No conic line
belongs to it. Another angle, or a conic line, is added by extending the space.

* R0 `off_flow`: the off line is near every positive time an ordinary ray of a good plane field.
* R1 `exists_diskSeeds` (the space exists, over any given one), `DiskSeeds.comp` (so two angles
  live on one space) and `diskSeeds_rule_line` (the contact rule between a conic line from the
  cone and the seed flows, in both orders).
* R2 `off_chart`: at every contact with `L.win` some seed flow of `L` has the germ of the off line
  and is fresh there.
* R3 `onSheet_shift`: adding a constant to the field of a seed flow turns its angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.PrintedP8d

/-! ### R0 -/

/-- **R0.** The off line is continuous, avoids the cone, and is at every positive time an ordinary
ray of angle `v / σ`. -/
theorem off_flow (b : Background) (p : Seed) (u : ℂ) (v : ℝ) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    (hf : flowing p.q) (hG : PlaneGraph (sd p.q)) (F₀ : WPField (sd p.q).r → PlaneRay)
    (hF₀ : PlaneVersion (sd p.q) F₀) :
    ∀ᵐ h ∂b.law, Continuous (offGraph b p u v h).u ∧
      range (offGraph b p u v h).pos ⊆ points b.U \ {0} ∧
      ∀ t > 0, Fl hf hG F₀ (v / (sd p.q).σ) (Complex.exp u) p h (offGraph b p u v h).u t := by
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := frozen27_5
  have h273 : Frozen27_3 := frozen27_3
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  have h1 := part_one h273 h27 h28 hp hk hb v hu
  filter_upwards [h1.2, ae_gh h273 h27 h28 hp hf hb hG hF₀ (v / (sd p.q).σ) (Complex.exp u)]
    with h h2 h3
  exact ⟨h2.1.1.1, h2.1.1.2.2.1, fun t ht => fl_of_cont (div_mul_cancel₀ v hσ) h3 h2.1 ht⟩

/-! ### The shared object -/

/-- The flow line number `i` of a family on `V`, started at `z`, with the argument sheet `n`. -/
def seedLine {V : Window} (k φ : ℝ) (z : ℂ) (e : Std V) (i : ℕ) (n : ℤ) : Passage :=
  Passage.fromRay V z (raysOf e i) (.flow k 0 0) φ n

/-- The contact rule at the visits `s`, `t`, without field and gate. -/
def Meet (k : ℝ) (a b : Passage) (s t : ℝ) : Prop :=
  (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
    (¬ a.sameIn b s t → a.rule b k s t)

/-- **The chart of an off line** at the time `t`: the seed flow number `i`, at its time `t'`, is
fresh and has the germ of the off line. -/
structure SeedChart (a : OffRay) (k φ : ℝ) {V : Window} (z : ℂ) (e : Std V) (i : ℕ) (t t' : ℝ) :
    Prop where
  time : t' ∈ (seedLine k φ z e i 0).I
  fresh : (seedLine k φ z e i 0).fresh t'
  germ : Germ a.pos (seedLine k φ z e i 0).pos t t'

/-- **Disc seeds.** For every disc `L` of the domain: a disc `V L` around it, seed points `z L` in
`V L` which contain the rational points of `L.win`, the flow lines of angle `φ` from them in the
field of `V L` (law `Λ L`), and their realisation `Y L` on the space of the field `h`, with the
same field on `L.win`. -/
structure DiskSeeds {W : Type} [MeasurableSpace W] (J : Measure W) (b : Background) (p : Seed)
    (φ : ℝ) (h : W → Fld b.U) (V : Lab → Window) (z : Lab → ℕ → ℂ)
    (Λ : ∀ L, Measure (Std (V L))) (Y : ∀ L, W → Std (V L)) : Prop where
  prob : IsProbabilityMeasure J
  law : HasLawOn J h b.law
  disc : ∀ L : Lab, L.ok b.U → Greenian (V L) ∧ V L ≠ ⊤ ∧ L.win ≤ V L
  seeds : ∀ L : Lab, L.ok b.U →
    (∀ n, z L n ∈ points (V L)) ∧ ∀ n, rs n ∈ points L.win → z L n = rs n
  family : ∀ L : Lab, L.ok b.U →
    OrdinaryFamily (.proper (V L) 0) p.q (Λ L) (z L) (fun _ => φ) Prod.fst raysOf
  measurable : ∀ L, Measurable (Y L)
  ac : ∀ L : Lab, L.ok b.U → J.map (Y L) ≪ Λ L
  field : ∀ L : Lab, L.ok b.U → ∀ᵐ w ∂J, restrictField L.win (Y L w).1 = L.sh.field L.win p (h w)
  compact : ∀ L : Lab, L.ok b.U → IsCompact (closure (points (V L)))

/-! ### R1 -/

/-- **R1, existence.** Disc seeds of any angle exist on an extension of any space which carries
the field. The last but one clause returns from the larger space. -/
theorem exists_diskSeeds (b : Background) (p : Seed) (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (φ : ℝ) {W : Type} [MeasurableSpace W] (J₀ : Measure W) [IsProbabilityMeasure J₀]
    (h : W → Fld b.U) (hl : HasLawOn J₀ h b.law) :
    ∃ (V : Lab → Window) (z : Lab → ℕ → ℂ) (Λ : ∀ L, Measure (Std (V L)))
      (J : Measure (W × ∀ L, Std (V L))),
      J.map Prod.fst = J₀ ∧
      (∀ q : W × (∀ L, Std (V L)) → Prop, (∀ᵐ e ∂J, q e) → ∀ᵐ x ∂J₀, ∃ y, q (x, y)) ∧
      DiskSeeds J b p φ (fun e => h e.1) V z Λ (fun L e => e.2 L) := by
  classical
  have hk' : flowing p.q := ⟨hp.1, hk⟩
  have hr : ∀ L : Lab, ∃ r : ℝ, 0 < r ∧ (L.ok b.U → (L.ρ : ℝ) < r ∧
      Metric.closedBall (ratC L.q) r ⊆ points b.U \ {0}) := fun L => by
    by_cases hL : L.ok b.U
    · obtain ⟨r, h1, h2⟩ := hL.wider
      exact ⟨r, hL.1.trans h1, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hL⟩
  choose r hr0 hr using hr
  let V : Lab → Window := fun L => ballWin (ratC L.q) (r L)
  let z : Lab → ℕ → ℂ := fun L n => if rs n ∈ points (V L) then rs n else ratC L.q
  have hzV : ∀ L i, z L i ∈ points (V L) := fun L i => by
    by_cases h : rs i ∈ points (V L)
    · simp only [z, ite_eq_left h]; exact h
    · simp only [z, ite_eq_right h]
      show ratC L.q ∈ points (ballWin (ratC L.q) (r L))
      rw [points_ball]; exact Metric.mem_ball_self (hr0 L)
  have hfam := fun L : Lab => exists_family IGBlueprint.Lib.N22_1Fin.n22_1_of hk'
    (disc_facts (q := ratC L.q) (hr0 L)).1 (disc_facts (q := ratC L.q) (hr0 L)).2.1
    (disc_facts (q := ratC L.q) (hr0 L)).2.2 (z L) (hzV L) φ
  choose Λ hΛ _ using hfam
  have hPΛ : ∀ L, IsProbabilityMeasure (Λ L) := fun L => (hΛ L).2.2.1
  have hsub : ∀ L : Lab, L.ok b.U → points (V L) ⊆ points b.U := fun L hL => by
    show points (ballWin (ratC L.q) (r L)) ⊆ points b.U
    rw [points_ball]
    exact Metric.ball_subset_closedBall.trans ((hr L hL).2.trans sdiff_subset)
  have hker : ∀ L : Lab, ∃ κ : Kernel W (Std (V L)), IsMarkovKernel κ ∧ (L.ok b.U →
      (J₀ ⊗ₘ κ).map Prod.snd ≪ Λ L ∧
      ∀ᵐ e ∂(J₀ ⊗ₘ κ), restrictField L.win e.2.1 = L.sh.field L.win p (h e.1)) := fun L => by
    by_cases hL : L.ok b.U
    swap
    · exact ⟨Kernel.const W (Λ L), inferInstance, fun h => absurd h hL⟩
    obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) (hr0 L)
    have hin : insideCompactly L.win (V L) := inside_disc (hr L hL).1
    have hO : L.win ≤ V L := subset_closure.trans hin.2
    have hOU : L.win ≤ b.U := hL.le
    have h0 : (0 : ℂ) ∉ Metric.ball (ratC L.q) (r L) := fun h0 =>
      ((hr L hL).2 (Metric.ball_subset_closedBall h0)).2 rfl
    have hR : Measurable fun e : Std (V L) => restrictField L.win e.1 :=
      (IGBlueprint.Lib.N25_2.measurable_restrictField hO).comp measurable_fst
    have hF : AEMeasurable (fun x => L.sh.field L.win p (h x)) J₀ :=
      ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp
        (IGBlueprint.Lib.N25_2.measurable_restrictField hOU)).comp_aemeasurable hl.1
    have hlawF : (Λ L).map Prod.fst = gffLaw (V L) 0 := (hΛ L).2.2.2.1.2.trans (ite_eq_right g2)
    have hac : J₀.map (fun x => L.sh.field L.win p (h x))
        ≪ (Λ L).map fun e : Std (V L) => restrictField L.win e.1 := by
      have e2 : (Λ L).map (fun e : Std (V L) => restrictField L.win e.1) =
          (gffLaw (V L) 0).map (restrictField L.win) := by
        rw [← hlawF, Measure.map_map (IGBlueprint.Lib.N25_2.measurable_restrictField hO) measurable_fst]; rfl
      rw [e2]
      exact field_ac hp hb hl g1 (hsub L hL) hL.ne hin.1 hin.2 (discSheet_over (hr0 L) h0 L.N)
    have : Nonempty (Std (V L)) := inferInstance
    obtain ⟨JL, _, _, j2, j3, _, κ, hκ, F', hF1, _, _, k3⟩ :=
      exists_conditional_sample J₀ (Λ L) hF hR hac
    refine ⟨κ.comap F' hF1, inferInstance, fun _ => ?_⟩
    rw [← k3]
    exact ⟨j2, j3⟩
  choose κ hκ hκ2 using hker
  obtain ⟨J, hJ, j1, j2, j3⟩ := exists_product_ext J₀ κ
  have hm : ∀ L, Measurable fun e : W × (∀ L, Std (V L)) => (e.1, e.2 L) := fun L =>
    measurable_fst.prodMk ((measurable_pi_apply L).comp measurable_snd)
  have hsnd : ∀ L, J.map (fun e => e.2 L) = (J₀ ⊗ₘ κ L).map Prod.snd := fun L => by
    rw [← j2 L, Measure.map_map measurable_snd (hm L)]; rfl
  have hO : ∀ L : Lab, L.ok b.U → L.win ≤ V L := fun L hL =>
    subset_closure.trans (inside_disc (hr L hL).1).2
  refine ⟨V, z, Λ, J, j1, j3, ⟨hJ, hasLawOn_comp measurable_fst j1 hl,
    fun L hL => ⟨(disc_facts (q := ratC L.q) (hr0 L)).1, (disc_facts (q := ratC L.q) (hr0 L)).2.1,
      hO L hL⟩,
    fun L hL => ⟨hzV L, fun n hn => ite_eq_left (hO L hL hn)⟩, fun L _ => hΛ L,
    fun L => (measurable_pi_apply L).comp measurable_snd, fun L hL => ?_, fun L hL => ?_,
    fun L hL => ?_⟩⟩
  · rw [hsnd L]; exact (hκ2 L hL).1
  · have := (hκ2 L hL).2
    rw [← j2 L] at this
    exact ae_of_ae_map (hm L).aemeasurable this
  · show IsCompact (closure (points (ballWin (ratC L.q) (r L))))
    rw [points_ball]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall

/-- Disc seeds stay disc seeds on an extension of the space. -/
theorem DiskSeeds.comp {W W' : Type} [MeasurableSpace W] [MeasurableSpace W'] {J : Measure W}
    {J' : Measure W'} [IsProbabilityMeasure J'] {f : W' → W} (hf : Measurable f)
    (hJ : J'.map f = J) {b : Background} {p : Seed} {φ : ℝ} {h : W → Fld b.U} {V : Lab → Window}
    {z : Lab → ℕ → ℂ} {Λ : ∀ L, Measure (Std (V L))} {Y : ∀ L, W → Std (V L)}
    (H : DiskSeeds J b p φ h V z Λ Y) :
    DiskSeeds J' b p φ (fun w => h (f w)) V z Λ (fun L w => Y L (f w)) := by
  refine ⟨inferInstance, hasLawOn_comp hf hJ H.law, H.disc, H.seeds, H.family,
    fun L => (H.measurable L).comp hf, fun L hL => ?_, fun L hL => ?_, H.compact⟩
  · have e : J'.map (fun w => Y L (f w)) = J.map (Y L) := by
      rw [← hJ, Measure.map_map (H.measurable L) hf]; rfl
    rw [e]; exact H.ac L hL
  · have h1 := H.field L hL
    rw [← hJ] at h1
    exact ae_of_ae_map hf.aemeasurable h1

/-- **R1, the rule.** A conic line from the cone and a seed flow keep the contact rule at a fresh
contact in `L.win`, on every argument sheet of both, in both orders. -/
theorem diskSeeds_rule_line {W : Type} [MeasurableSpace W] {J : Measure W} {b : Background}
    {p : Seed} {φ : ℝ} {h : W → Fld b.U} {V : Lab → Window} {z : Lab → ℕ → ℂ}
    {Λ : ∀ L, Measure (Std (V L))} {Y : ∀ L, W → Std (V L)} (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (H : DiskSeeds J b p φ h V z Λ Y) (θ : ℝ) (γ : W → Ray)
    (hr : RaySample b p J 0 θ h γ) :
    ∀ᵐ w ∂J, ∀ L : Lab, L.ok b.U → ∀ (i : ℕ) (m n : ℤ) (s t : ℝ),
      let M := Passage.fromRay b.U 0 (γ w) p θ m
      let c := seedLine p.q φ (z L i) (Y L w) i n
      M.pos s ∈ points L.win → L.sh.marked b.U (γ w) s m →
        (M.freshAt c s t → Meet p.q M c s t) ∧ (c.freshAt M t s → Meet p.q c M t s) := by
  classical
  have := H.prob
  have hk' : flowing p.q := ⟨hp.1, hk⟩
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok b.U
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  obtain ⟨g1, g2, hLV⟩ := H.disc L hL
  have f := H.family L hL
  have hPΛ : IsProbabilityMeasure (Λ L) := f.2.2.1
  have hfine : ∀ᵐ w ∂J, ∀ i, Fine (around (V L) (z L i)) (raysOf (Y L w) i) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 (IGBlueprint.Lib.N26_1Fin.flow_good p.q f.1) f.1.2 f.2.1
      (f.2.2.2.2.1 i)
    exact ae_of_ae_map (H.measurable L).aemeasurable ((H.ac L hL).ae_le h1)
  have key : ∀ᵐ w ∂J, ∀ (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), 0 < (ρ : ℝ) →
      ballWin (ratC q) ρ ≤ L.win → z L i ∉ Metric.ball (ratC q) ρ →
      (∀ (m n : ℤ) (s t : ℝ),
        (Passage.fromRay b.U 0 (γ w) p θ m).freshAt (seedLine p.q φ (z L i) (Y L w) i n) s t →
        (Passage.fromRay b.U 0 (γ w) p θ m).pos s ∈ points (ballWin (ratC q) ρ) →
        L.sh.marked b.U (γ w) s m →
        (discSheet (z L i) (ratC q) N).marked (V L) (raysOf (Y L w) i) t n →
          Meet p.q (Passage.fromRay b.U 0 (γ w) p θ m)
            (seedLine p.q φ (z L i) (Y L w) i n) s t) ∧
      (∀ (m n : ℤ) (s t : ℝ),
        (seedLine p.q φ (z L i) (Y L w) i m).freshAt (Passage.fromRay b.U 0 (γ w) p θ n) s t →
        (seedLine p.q φ (z L i) (Y L w) i m).pos s ∈ points (ballWin (ratC q) ρ) →
        (discSheet (z L i) (ratC q) N).marked (V L) (raysOf (Y L w) i) s m →
        L.sh.marked b.U (γ w) t n →
          Meet p.q (seedLine p.q φ (z L i) (Y L w) i m)
            (Passage.fromRay b.U 0 (γ w) p θ n) s t) := by
    simp only [ae_all_iff]
    intro i q ρ N h1 h2 h3
    set B := ballWin (ratC q) ρ with hBd
    set j := discSheet (z L i) (ratC q) N with hjd
    have hj : j.over B := discSheet_over h1 h3 N
    have hBV : B ≤ V L := h2.trans hLV
    have hm : Measurable fun w => (w, Y L w) := measurable_id.prodMk (H.measurable L)
    have hR1 : (J.map fun w => (w, Y L w)).map Prod.fst ≪ J := by
      have e : (J.map fun w => (w, Y L w)).map Prod.fst = J := by
        rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
      rw [e]
    have hR2 : (J.map fun w => (w, Y L w)).map Prod.snd ≪ Λ L := by
      rw [Measure.map_map measurable_snd hm]
      exact H.ac L hL
    have hq := ae_of_couplings J (Λ L) (J.map fun w => (w, Y L w)) hR1 hR2
      (p := fun e => restrictField B e.2.1 = L.sh.field B p (h e.1) →
        (∀ (m n : ℤ) (s t : ℝ),
          (Passage.fromRay b.U 0 (γ e.1) p θ m).freshAt (seedLine p.q φ (z L i) e.2 i n) s t →
          (Passage.fromRay b.U 0 (γ e.1) p θ m).pos s ∈ points B →
          L.sh.marked b.U (γ e.1) s m → j.marked (V L) (raysOf e.2 i) t n →
            Meet p.q (Passage.fromRay b.U 0 (γ e.1) p θ m)
              (seedLine p.q φ (z L i) e.2 i n) s t) ∧
        (∀ (m n : ℤ) (s t : ℝ),
          (seedLine p.q φ (z L i) e.2 i m).freshAt (Passage.fromRay b.U 0 (γ e.1) p θ n) s t →
          (seedLine p.q φ (z L i) e.2 i m).pos s ∈ points B →
          j.marked (V L) (raysOf e.2 i) s m → L.sh.marked b.U (γ e.1) t n →
            Meet p.q (seedLine p.q φ (z L i) e.2 i m)
              (Passage.fromRay b.U 0 (γ e.1) p θ n) s t))
      (fun Q hQ q1 q2 => by
        have hconic : OnSheet Q p.q b p θ (fun e => h e.1) (fun e => γ e.1) B L.sh :=
          onSheet_comp measurable_fst q1
            ⟨hp, rfl, hb, H.law, hr, h2.trans hL.le, over_mono h2 hL.over⟩
        have hseed : OnSheet Q p.q (.proper (V L) 0) (.flow p.q 0 0) φ (fun e => e.2.1)
            (fun e => raysOf e.2 i) B j :=
          family_sheet f hBV rfl hj measurable_snd q2
        have n1 := frozen27_5 Q p.q B b (.proper (V L) 0) p (.flow p.q 0 0) L.sh j θ φ _ _ _ _
          hk' hQ hconic hseed (fun _ => univ) (fun _ _ => ae_of_all _ fun _ => trivial)
        have n2 := frozen27_5 Q p.q B (.proper (V L) 0) b (.flow p.q 0 0) p j L.sh φ θ _ _ _ _
          hk' hQ hseed hconic (fun _ => univ) (fun _ _ => ae_of_all _ fun _ => trivial)
        filter_upwards [n1, n2] with e e1 e2 he
        have hfield : L.sh.field B p (h e.1) = j.field B (.flow p.q 0 0) e.2.1 := by
          rw [flow_field hk'.1]; exact he.symm
        refine ⟨fun m n s t c1 c2 c3 c4 => ?_, fun m n s t c1 c2 c3 c4 => ?_⟩
        · have LR := e1 hfield m n s t c1 c2 c3 c4
          exact ⟨LR.1, fun h => (LR.2.1 h).2⟩
        · have LR := e2 hfield.symm m n s t c1 c2 c3 c4
          exact ⟨LR.1, fun h => (LR.2.1 h).2⟩)
    have h4 := ae_of_ae_map hm.aemeasurable hq
    filter_upwards [h4, H.field L hL] with w hw hfield
    refine hw ?_
    have e := congrArg (restrictField B) hfield
    rw [restrict_field h2 hL.le hL.over] at e
    exact (restrict_restrict h2 hLV _).symm.trans e
  filter_upwards [key, hfine] with w hw hf _ i m n s t M c hM hmk
  have hpos : ∀ u ∈ c.I, c.pos u ∈ points L.win → ∃ q : ℚ × ℚ, ∃ ρ : ℚ, ∃ N : ℤ, 0 < (ρ : ℝ) ∧
      ballWin (ratC q) ρ ≤ L.win ∧ z L i ∉ Metric.ball (ratC q) ρ ∧
      c.pos u ∈ points (ballWin (ratC q) ρ) ∧
      (discSheet (z L i) (ratC q) N).marked (V L) (raysOf (Y L w) i) u n := by
    intro u hu hx
    have hpos' : c.pos u = (Passage.ray (V L) (z L i) (raysOf (Y L w) i) p.q φ).pos u := by
      show Complex.exp (deck n (Ray.logPath (around (V L) (z L i)) (raysOf (Y L w) i) u)) + z L i
        = Complex.exp (deck 0 (Ray.logPath (around (V L) (z L i)) (raysOf (Y L w) i) u)) + z L i
      rw [IGBlueprint.Lib.N29_11.exp_deck, IGBlueprint.Lib.N29_11.exp_deck]
    have hne : c.pos u ≠ z L i := hpos' ▸ (hf i).ray_ne hu p.q φ
    obtain ⟨q, ρ, hρ1, hq1, hq2, hq3⟩ := exists_ratball L.win.isOpen hx hne
    have hmem : c.pos u ∈ points (ballWin (ratC q) ρ) := by rw [points_ball]; exact hq3
    obtain ⟨N, hN⟩ := exists_marked hρ1 hq2 (hf i) hu (by
      rw [(hf i).ray_atPoint hu p.q φ, ← hpos']; exact hmem) n
    refine ⟨q, ρ, N, hρ1, fun v hv => hq1 ?_, hq2, hmem, hN⟩
    have hv' : v ∈ points (ballWin (ratC q) ρ) := hv
    rwa [points_ball] at hv'
  refine ⟨fun c1 => ?_, fun c1 => ?_⟩
  · obtain ⟨q, ρ, N, a1, a2, a3, a4, a5⟩ := hpos t c1.2.1.2.1.1 (c1.2.2 ▸ hM)
    exact (hw i q ρ N a1 a2 a3).1 m n s t c1 (c1.2.2 ▸ a4) hmk a5
  · obtain ⟨q, ρ, N, a1, a2, a3, a4, a5⟩ := hpos t c1.1.2.1.1 (c1.2.2.symm ▸ hM)
    exact (hw i q ρ N a1 a2 a3).2 n m t s c1 a4 a5 hmk

/-! ### R2 -/

/-- **R2.** Whenever the off line is in `L.win` on the sheet of `L`, a seed flow of `L` has there
the germ of the off line and is fresh. -/
theorem off_chart {W : Type} [MeasurableSpace W] {J : Measure W} {b : Background} {p : Seed}
    (u : ℂ) (v : ℝ) {h : W → Fld b.U} {V : Lab → Window} {z : Lab → ℕ → ℂ}
    {Λ : ∀ L, Measure (Std (V L))} {Y : ∀ L, W → Std (V L)} (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    (H : DiskSeeds J b p (v / (sd p.q).σ) h V z Λ Y) :
    ∀ᵐ w ∂J, ∀ L : Lab, L.ok b.U → ∀ t > 0,
      let F := offGraph b p u v (h w)
      Complex.exp (F.u t) ∈ points L.win → L.sh.log (Complex.exp (F.u t)) = F.u t →
        ∃ (i : ℕ) (t' : ℝ), SeedChart F p.q (v / (sd p.q).σ) (z L i) (Y L w) i t t' := by
  have := H.prob
  have hf := flowing_of hp hk
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := frozen27_5
  obtain ⟨hG, ⟨F₀, hF₀⟩, -⟩ := graph28_3 h27 h28 hf
  set φ := v / (sd p.q).σ with hφ
  have h1 := (off_flow b p u v hp hk hb h₀ hu hf hG F₀ hF₀).and
    (ae_gh frozen27_3 h27 h28 hp hf hb hG hF₀ φ (Complex.exp u))
  rw [← H.law.2] at h1
  have h2 := ae_of_ae_map H.law.1 h1
  have hpd : ∀ᵐ w ∂J, ∀ L : Lab, L.ok b.U → ∀ i,
      Pd hf hG φ (z L i) (Y L w).1 (raysOf (Y L w) i) := by
    refine ae_all_iff.2 fun L => ?_
    by_cases hL : L.ok b.U
    swap
    · exact ae_of_all _ fun _ h => absurd h hL
    obtain ⟨g1, g2, -⟩ := H.disc L hL
    have f := H.family L hL
    have : IsProbabilityMeasure (Λ L) := f.2.2.1
    have g3 : IsConnected (points (V L)) := f.2.1.2.1
    have hzV := (H.seeds L hL).1
    have a : ∀ᵐ y ∂Λ L, ∀ i, Pd hf hG φ (z L i) y.1 (raysOf y i) := by
      refine ae_all_iff.2 fun i => ?_
      have hlaw : HasLawOn (Λ L) (fun y => (raysOf y i,
          moveField (around (V L) (z L i)) (z L i) (φ * (sd p.q).σ) y.1))
          (maximal (sd p.q) (around (V L) (z L i))
            (fun w => (0 : ℂ → ℝ) (w + z L i) + φ * (sd p.q).σ)) := by
        have := (f.2.2.2.2.1 i).2.2
        rw [if_neg (show (Background.proper (V L) 0).U ≠ ⊤ from g2)] at this
        exact this
      have e : (fun w : ℂ => (0 : ℂ → ℝ) (w + z L i) + φ * (sd p.q).σ)
          = fun _ => φ * chi p.q := by
        funext w; show (0 : ℝ) + φ * chi p.q = _; ring
      rw [e] at hlaw
      have h3 := typical_hb hf hG (V L) (z L i) φ (hzV i) g1 g3
      rw [show maximal (.flow p.q 0 0) (around (V L) (z L i)) (fun _ => φ * chi p.q)
          = maximal (sd p.q) (around (V L) (z L i)) (fun _ => φ * chi p.q) from rfl,
        ← hlaw.2] at h3
      filter_upwards [ae_of_ae_map hlaw.1 h3] with y hy
      obtain ⟨b1, b2, b3⟩ := hy (H.compact L hL)
      exact ⟨b1, b2, b3⟩
    exact (ae_of_ae_map (H.measurable L).aemeasurable ((H.ac L hL).ae_le a)).mono fun _ h _ => h
  have hfield : ∀ᵐ w ∂J, ∀ L : Lab, L.ok b.U →
      restrictField L.win (Y L w).1 = L.sh.field L.win p (h w) := by
    refine ae_all_iff.2 fun L => ?_
    by_cases hL : L.ok b.U
    · exact (H.field L hL).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h hL
  filter_upwards [h2, hpd, hfield] with w hw hpdw hfw L hL t ht F hx hlog
  obtain ⟨g, ⟨hg, -⟩, hfit⟩ := hw.2 L hL
  have hpd0 : ∀ n, rs n ∈ points L.win → Pd hf hG φ (rs n) (Y L w).1 (raysOf (Y L w) n) := by
    intro n hn
    have := hpdw L hL n
    rwa [(H.seeds L hL).2 n hn] at this
  obtain ⟨n, t', hz, htI, hfc, hgm⟩ := chart_at (hw.1.2.2 t ht) hL hg hfit hx hlog
    (H.disc L hL).2.2 (hfw L hL) hpd0
  have ez := (H.seeds L hL).2 n hz
  refine ⟨n, t', ?_⟩
  rw [show z L n = rs n from ez]
  exact ⟨htI, hfc, hgm⟩

/-! ### R3 -/

/-- **R3.** A seed flow of the field `g` is a seed flow of the field `g + a`, at the angle turned
by `a / σ`. -/
theorem onSheet_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : flowing k) {V : Window} (hV : Greenian V) (hVt : V ≠ ⊤) (φ : ℝ)
    (h : Ω → Fld V) (γ : Ω → Ray) {B : Window} {j : Sheet}
    (hs : OnSheet P k (.proper V 0) (.flow k 0 0) φ h γ B j) (a : ℝ) :
    OnSheet P k (.proper V fun _ => a) (.flow k 0 0) (φ - a / (Seed.flow k 0 0).σ)
      (fun x => moveField V 0 a (h x)) γ B j := by
  have e : (fun x => moveField V 0 a (h x)) = fun x => shift (h x) a := by
    funext x
    refine IGBlueprint.Lib.N25_2.fld_ext fun ψ => ?_
    rw [moveField_apply (U := V) (V := V) (z := 0) (c := a) (fun w hw => by rwa [add_zero]),
      IGBlueprint.Lib.N25_2Pin.shift_apply]
    congr 2
    ext w
    rw [IGBlueprint.Lib.N28_2Fin.bk_apply, sub_zero]
  rw [e]
  exact shift_sheet a hk hV hVt hs

end IGBlueprint.PrintedIV
