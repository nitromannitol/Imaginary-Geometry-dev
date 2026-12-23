import IGBlueprint.Lib.Stm29_2
import IGBlueprint.Lib.Stm29_1
import IGBlueprint.Lib.Stm29_5
import IGBlueprint.Lib.N29_14FinMid
import IGBlueprint.Lib.N29_9FinAsm
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N29_1RadialInterior

/-!
# Node 29.14: two rays with large weights are disjoint

`ae_apart`: let two conical rays have an angle difference for which both weights in the lenses are at least the weight of
boundary avoidance, and let the canonical ray be simple. Then the two rays are almost surely disjoint: in the one lens of
the first ray the second ray is a chordal path which avoids both walls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_14Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane IGBlueprint.Lib.N29_9Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe ae_map_of_ae' measurable_rayDecode measurable_rayCode Good
  rayDecode_rayCode measurable_addIndexP)

/-- The pairs of codes of rays with a common point. -/
theorem measurable_apart : MeasurableSet {z : RayPath × RayPath | Apart (rayDecode z.1) (rayDecode z.2)} := by
  have h1 : IsClosed {q : (RayPath × RayPath) × (ℝ × ℝ) | q.1.1.2.2 q.2.1 = q.1.2.2.2 q.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h2 := (meas_ex h1).not
  refine measurableSet_setOfPred.2 ?_
  convert h2 using 2 with z
  refine ⟨?_, ?_⟩
  · rintro h ⟨⟨s, t⟩, he⟩; exact h s t he
  · intro h s t he; exact h ⟨(s, t), he⟩

/-- **The path of a cone field avoids both walls.** -/
theorem ae_trace {p : Seed} (hp : p.good) (hk : p.q < 4) {d : ℝ} (h0 : 0 < d) (h1 : d < p.r)
    (w1 : avoid p.q ≤ (p.r - d) / lam p.q - 2) (w2 : avoid p.q ≤ d / lam p.q - 2) :
    ∀ᵐ g ∂(coneHeights p d).law, (path₃ p d g).realTrace ⊆ {0} := by
  have hw := cone_legal hp h0 h1
  have key : ∀ (s : Side) (r : ℝ), (∀ x : ℝ, 0 ≤ x → (coneWord p d).cum s x = r) → avoid p.q ≤ r →
      ∀ᵐ c ∂chordal p.q (coneWord p d), Disjoint c.realTrace s.ray := fun s r hr ha => by
    refine N5_1Full.n5_1_full p.q (coneWord p d) s s.ray r ⟨hp.1, hk.le⟩ (N5_2.ready_of_legal hw)
      ⟨?_, ?_, subset_rfl, fun x _ => hr _ (abs_nonneg _)⟩ ha
    · cases s
      · rw [show Side.left.ray = Iio 0 from ext fun x => mem_ray.2]; exact isOpen_Iio
      · rw [show Side.right.ray = Ioi 0 from ext fun x => mem_ray.1]; exact isOpen_Ioi
    · cases s
      · rw [show Side.left.ray = Iio 0 from ext fun x => mem_ray.2]; exact isConnected_Iio
      · rw [show Side.right.ray = Ioi 0 from ext fun x => mem_ray.1]; exact isConnected_Ioi
  have h2 := (key .left _ (fun x hx => N7_1.cum_adj_left _ _ hx) w1).and
    (key .right _ (fun x hx => N7_1.cum_adj_right _ _ hx) w2)
  have h4 := N15_6.hasLawOn_graphPath hp.1 hw.1
  rw [← h4.2] at h2
  have h3 := ae_of_ae_map h4.1 h2
  rw [cone_field hp] at h3
  filter_upwards [h3] with g hg x hx
  by_contra hne
  rcases lt_or_gt_of_ne (show x ≠ 0 from hne) with h | h
  · exact disjoint_left.1 hg.1 hx (mem_ray.2.2 h)
  · exact disjoint_left.1 hg.2 hx (mem_ray.1.2 h)

/-- A clean simple ray has one lens. -/
theorem solo_clean {a : PlaneRay} (h : Clean a) (hi : Function.Injective a.η) : Solo a :=
  ⟨h.fine, h.below, hi, slit_preconnected h.nice h.fine hi⟩

/-- **The second ray avoids a fixed first ray.** -/
theorem fibre_apart {p : Seed} (hp : p.good) (hk : p.q < 4) {θ φ : ℝ} (h0 : 0 < (φ - θ) * p.σ) (h1 : (φ - θ) * p.σ < p.r)
    (w1 : avoid p.q ≤ (p.r - (φ - θ) * p.σ) / lam p.q - 2) (w2 : avoid p.q ≤ (φ - θ) * p.σ / lam p.q - 2)
    {a : PlaneRay} {ρ : Measure (RayPath × PlaneField)} (hA : Solo a)
    (hpair : ∀ᵐ y ∂ρ, Pair p θ φ a (rayDecode y.1)) (hfield : LensFields p θ φ a.sequence (ρ.map Prod.snd))
    (hgraph : ∀ᵐ y ∂ρ, ∀ l : Lens, l.based p θ a.sequence → l.scaled →
      l.transit p φ (rayDecode y.1).sequence = path₃ p ((φ - θ) * p.σ) (l.field p φ y.2)) :
    ∀ᵐ y ∂ρ, Apart a (rayDecode y.1) := by
  by_cases hex : ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled
  · obtain ⟨l, hl, hs⟩ := hex
    have h2 := hfield.1 l hl
    have h3 := ae_trace hp hk h0 h1 w1 w2
    rw [← h2.2] at h3
    have h4 := ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map h2.1 h3)
    filter_upwards [hpair, hgraph, h4] with y b1 b2 b3
    refine apart_of_trace hA b1 hl.1 ?_
    rw [b2 l hl hs]; exact b3
  · filter_upwards [hpair] with y b1
    obtain ⟨r, -, hr⟩ := dense_gap b1 zero_lt_one
    obtain ⟨l, hl, hs, -⟩ := exists_lens_at b1 hr
    exact absurd ⟨l, hl, hs⟩ hex

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- **Two rays of a sample on a standard space are disjoint.** -/
theorem ae_apart_std (h291 : IGBlueprint.Lib.Stm.n29_1) (h292 : IGBlueprint.Lib.Stm.n29_2)
    (h295 : IGBlueprint.Lib.Stm.n29_5) (hPl : PlaneGraphs) (S : Smp P p θ h γ e j) (hP : StdAe P)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (hav : avoid p.q ≤ p.ρ)
    (w1 : avoid p.q ≤ (p.r - (θ 1 - θ 0) * p.σ) / lam p.q - 2) (w2 : avoid p.q ≤ (θ 1 - θ 0) * p.σ / lam p.q - 2) :
    ∀ᵐ x ∂P, Apart (e x 0) (e x 1) := by
  have hp := S.good
  have hk := S.lt
  have hPp := S.prob
  have hσ : 0 < p.σ := N29_2.seed_sigma_pos hp hk
  have h0 : 0 < (θ 1 - θ 0) * p.σ := mul_pos hd.1 hσ
  have h1 : (θ 1 - θ 0) * p.σ < p.r := by have := hd.2; rwa [lt_div_iff₀ hσ] at this
  -- the codes
  let cd : Ω → RayPath × (RayPath × PlaneField) := fun x => (rayCode (e x 0), (rayCode (nu e j x), gr p h j x))
  have hnu : AEMeasurable (nu e j) P :=
    measurable_addIndexP.comp_aemeasurable (((S.int 1).sub (S.int 0)).prodMk (S.meas_e 1))
  have hcd : AEMeasurable cd P := (measurable_rayCode.comp_aemeasurable (S.meas_e 0)).prodMk
    ((measurable_rayCode.comp_aemeasurable hnu).prodMk
      ((measurable_shift_int p.r).comp_aemeasurable ((S.int 0).prodMk S.fam.2.2.1.1)))
  obtain ⟨Z, hZ, hZe⟩ : ∃ Z : Ω → RayPath × (RayPath × PlaneField), Measurable Z ∧ ∀ᵐ x ∂P, Z x = cd x :=
    ⟨hcd.mk _, hcd.measurable_mk, hcd.ae_eq_mk.mono fun _ h => h.symm⟩
  have hread : ∀ᵐ x ∂P, rayDecode (Z x).1 = e x 0 ∧ rayDecode (Z x).2.1 = nu e j x ∧ (Z x).2.2 = gr p h j x := by
    filter_upwards [hZe, S.nice] with x h1 h2
    rw [h1]
    exact ⟨rayDecode_rayCode (h2 0).1.full.st.1, rayDecode_rayCode (N26_1Fin.good_addIndex (h2 1).1.full.st.1 _), rfl⟩
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : Nonempty (RayPath × PlaneField) := ⟨(default, 0)⟩
  have hQp : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 hPp
  obtain ⟨ν, κ, hν, hκ, hdis⟩ := exists_disint (P.map Z)
  have htr : ∀ {q : RayPath × (RayPath × PlaneField) → Prop}, (∀ᵐ x ∂P, q (Z x)) → ∀ᵐ a ∂ν, ∀ᵐ y ∂κ a, q (a, y) :=
    fun {q} hq => by
      have h1 := ae_map_of_ae' hZ hP (N24_2Fin.stdAe_std _) hq
      rw [hdis] at h1
      exact Measure.ae_ae_of_ae_compProd h1
  have hνZ : P.map (fun x => (Z x).1) = ν := by
    have h2 : (P.map Z).map Prod.fst = P.map fun x => (Z x).1 := Measure.map_map measurable_fst hZ
    rw [← h2, hdis]; exact Measure.fst_compProd ν κ
  -- the first ray is simple
  have hinj : ∀ᵐ a ∂ν, Function.Injective (rayDecode a).η := by
    have h3 : P.map (fun x => e x 0) = p.rayLaw := by
      rw [← N24_5.Closed.map_fst_entrance hp, ← (S.law 0).2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.law 0).1]
      rfl
    have h2 := N29_1.ae_injective_rayLaw_of_avoid hp hk hav
    rw [← h3] at h2
    rw [← hνZ]
    refine ae_map_of_ae' (measurable_fst.comp hZ) hP (N24_2Fin.stdAe_std _) ?_
    filter_upwards [hread, ae_of_ae_map (S.meas_e 0) h2] with x h4 h5
    show Function.Injective (rayDecode (Z x).1).η
    rw [h4.1]; exact h5
  have a1 := fibre_fields h295 S hd hZ hdis (g := Prod.snd) measurable_snd (by
    filter_upwards [hZe, hread] with x b1 b2
    exact ⟨by rw [b1], b2.1, b2.2.2⟩) hP
  have a2 := htr (q := fun z => Pair p (θ 0) (θ 1) (rayDecode z.1) (rayDecode z.2.1)) (by
    filter_upwards [N29_8Geo.ae_pair h291 h292 hp hk S.fam hd, S.frozen, S.nice, S.nu_fine, hread] with x b1 b2 b3 b4 b5
    show Pair p (θ 0) (θ 1) (rayDecode (Z x).1) (rayDecode (Z x).2.1)
    rw [b5.1, b5.2.1]; exact b1 _ _ (b3 0).2 b4 b2.1 b2.2.1)
  have a3 := htr (q := fun z => ∀ l : Lens, l.based p (θ 0) (rayDecode z.1).sequence → l.scaled →
      l.transit p (θ 1) (rayDecode z.2.1).sequence = path₃ p ((θ 1 - θ 0) * p.σ) (l.field p (θ 1) z.2.2)) (by
    filter_upwards [hPl p P _ h _ hp hk S.fam hd, S.frozen, hread] with x b1 b2 b3
    show ∀ l : Lens, l.based p (θ 0) (rayDecode (Z x).1).sequence → l.scaled →
      l.transit p (θ 1) (rayDecode (Z x).2.1).sequence = path₃ p ((θ 1 - θ 0) * p.σ) (l.field p (θ 1) (Z x).2.2)
    rw [b3.1, b3.2.1, b3.2.2]
    intro l hl hls
    have b4 := b1 l (by rw [b2.1]; exact hl) hls
    rw [b2.2.1, b2.2.2] at b4
    exact b4)
  have hE : MeasurableSet {z : RayPath × (RayPath × PlaneField) | Apart (rayDecode z.1) (rayDecode z.2.1)} :=
    measurable_apart.preimage (by fun_prop : Measurable fun z : RayPath × (RayPath × PlaneField) => (z.1, z.2.1))
  have h5 : ∀ᵐ z ∂(ν ⊗ₘ κ), Apart (rayDecode z.1) (rayDecode z.2.1) := by
    refine Measure.ae_compProd_of_ae_ae hE ?_
    filter_upwards [hinj, a1, a2, a3] with a b1 b2 b3 b4
    exact fibre_apart hp hk h0 h1 w1 w2 (solo_clean b2.1 b1) b3 b2.2 b4
  rw [← hdis] at h5
  filter_upwards [ae_of_ae_map hZ.aemeasurable h5, hread] with x b1 b2 s t
  have b3 := b1 s t
  rw [b2.1, b2.2.1] at b3
  exact b3

/-- **Two rays of a sample are disjoint.** -/
theorem ae_apart (h291 : IGBlueprint.Lib.Stm.n29_1) (h292 : IGBlueprint.Lib.Stm.n29_2)
    (h295 : IGBlueprint.Lib.Stm.n29_5) (hPl : PlaneGraphs) (S : Smp P p θ h γ e j)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (hav : avoid p.q ≤ p.ρ)
    (w1 : avoid p.q ≤ (p.r - (θ 1 - θ 0) * p.σ) / lam p.q - 2) (w2 : avoid p.q ≤ (θ 1 - θ 0) * p.σ / lam p.q - 2) :
    ∀ᵐ x ∂P, Apart (e x 0) (e x 1) := by
  obtain ⟨R, γ', hR, hRe, hstd, S'⟩ := exists_std S
  filter_upwards [ae_of_ae_map hR.aemeasurable (ae_apart_std h291 h292 h295 hPl S' hstd hd hav w1 w2), hRe] with x b1 b2
  rw [b2] at b1
  exact b1

end IGBlueprint.Lib.N29_14Fin
