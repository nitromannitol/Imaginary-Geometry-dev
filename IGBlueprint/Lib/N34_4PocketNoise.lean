import IGBlueprint.LensFields
import IGBlueprint.S29ConesData
import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_3_NoiseGlue
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N15_5LeftFree
import IGBlueprint.Lib.N14_1PocketShift
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N42_1WordField

/-! Node 34.4, `bandNoise`: a left pocket field is independent of the first ray, the
chord and the fields of any finite list of other pockets (`pocket_noise`). The lens
family and the pockets are good almost surely for the LAWS of the first ray and of ray
and chord. Only the flow-seed conditional law of `n29_8` is used. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (fp rayA rayB fieldS leftPocketSteps)

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## The objects -/

/-- The second ray and the field read in the lens `l a` of the first ray `a`. -/
def lensRead (k : ℝ) (l : Ray → Lens) (y : Ray × Ray × PlaneField) : Curve × HField :=
  ((l y.1).transit (fp k) (3*π/2) y.2.1, (l y.1).field (fp k) (3*π/2) y.2.2)

/-- The three data: the first ray, the second ray and the field. -/
def triple (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField) (x : Ω) :
    Ray × Ray × PlaneField :=
  (rayA γ x, rayB γ x, fieldS k γ H x)

/-- A measurable version of `lensRead`, for the law of the three data. -/
def Read (P : Measure Ω) (k : ℝ) (l : Ray → Lens) (γ : Ω → Fin 2 → Ray)
    (H : Ω → PlaneField) (Φ : Ray × Ray × PlaneField → Curve × HField) : Prop :=
  Measurable Φ ∧ ∀ᵐ t ∂P.map (triple k γ H), Φ t = lensRead k l t

def chordP (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (x : Ω) : Curve :=
  (Φ (rayA γ x, rayB γ x, fieldS k γ H x)).1

def fieldP (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (x : Ω) : HField :=
  (Φ (rayA γ x, rayB γ x, fieldS k γ H x)).2

/-- The law of the first ray and the chord. -/
def rayChordLaw (P : Measure Ω) (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (Φ : Ray × Ray × PlaneField → Curve × HField) : Measure (Ray × Curve) :=
  P.map fun x => (rayA γ x, chordP k γ H Φ x)

def pocketP (k : ℝ) (γ : Ω → Fin 2 → Ray) (H : Ω → PlaneField)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (q : Ray × Curve → Pocket) (x : Ω) :
    HField :=
  (q (rayA γ x, chordP k γ H Φ x)).inPocket k (fieldP k γ H Φ x)

/-! ## Parameters of the flow seed -/

theorem flow_params (k : ℝ) (hk : 0 < k) (hu : k < 4) :
    0 < chi k ∧ (Seed.flow k 0 0).r = 2*π*chi k := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ k = r^2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk, (Real.sq_sqrt hk.le).symm⟩
  have hs : Real.sqrt (r^2) = r := Real.sqrt_sq hr.le
  have hl : lam (r^2) = π / r := by
    show π / Real.sqrt (r^2) = π / r
    rw [hs]
  have hc : chi (r^2) = 2/r - r/2 := by
    show 2 / Real.sqrt (r^2) - Real.sqrt (r^2) / 2 = 2/r - r/2
    rw [hs]
  refine ⟨?_, ?_⟩
  · have h : 2/r - r/2 = (4 - r^2)/(2*r) := by
      field_simp
      ring
    rw [hc, h]
    exact div_pos (by linarith) (by positivity)
  · show (2 - r^2 + fullTurn*0/lam (r^2) + 2) * lam (r^2) = 2*π*chi (r^2)
    rw [hl, hc]
    field_simp
    ring

/-- The three data are measurable (first two clauses of `n29_8`). -/
theorem triple_aemeasurable (k : ℝ) (P : Measure Ω) (H : Ω → PlaneField)
    (γ : Ω → Fin 2 → Ray) (hk : flowing k)
    (hc : conicPair (fp k) P ![π/2,3*π/2] H γ)
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1))) :
    AEMeasurable (triple k γ H) P := by
  obtain ⟨hchi, hper⟩ := flow_params k hk.1 hk.2
  have hr : (![π/2,3*π/2] : Fin 2 → ℝ) 1 < (Seed.flow k 0 0).r/chi k := by
    rw [hper, mul_div_cancel_right₀ _ hchi.ne']
    have := Real.pi_pos
    change 3*π/2 < 2*π
    linarith
  obtain ⟨K, hG, -⟩ := h29_8 k 0 0 P ![π/2,3*π/2] γ hk (by linarith)
    (show 0 ≤ π/2 by positivity)
    (show π/2 < 3*π/2 by linarith [Real.pi_pos]) hr H hc
  exact hG.1.prodMk hG.2.1

/-! ## The word of the second ray in a lens of the first -/

/-- The cone word of the angle `3π/2` in a lens of the ray of angle `π/2`. -/
theorem coneWord_flow (k : ℝ) (hk : 0 < k) :
    coneWord (Seed.flow k 0 0) ((3*π/2-π/2)*(Seed.flow k 0 0).σ) =
      Word.adjacent (-k/2) (-k/2) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ k = r^2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk, (Real.sq_sqrt hk.le).symm⟩
  have hs : Real.sqrt (r^2) = r := Real.sqrt_sq hr.le
  have hl : lam (r^2) = π / r := by
    show π / Real.sqrt (r^2) = π / r
    rw [hs]
  have hc : chi (r^2) = 2/r - r/2 := by
    show 2 / Real.sqrt (r^2) - Real.sqrt (r^2) / 2 = 2/r - r/2
    rw [hs]
  have hq : (Seed.flow (r^2) 0 0).q = r^2 := rfl
  have hρ : (Seed.flow (r^2) 0 0).ρ = 2 - r^2 := by
    show 2 - r^2 + fullTurn*0/lam (r^2) = 2 - r^2
    ring
  have h1 : (3*π/2-π/2)*(Seed.flow (r^2) 0 0).σ / lam (r^2) - 2 = -(r^2)/2 := by
    unfold Seed.σ
    rw [hq, hl, hc]
    have := Real.pi_pos
    field_simp
    ring
  have h2 : ((Seed.flow (r^2) 0 0).r - (3*π/2-π/2)*(Seed.flow (r^2) 0 0).σ) / lam (r^2) - 2 =
      -(r^2)/2 := by
    unfold Seed.σ Seed.r
    rw [hρ, hq, hl, hc]
    have := Real.pi_pos
    field_simp
    ring
  unfold coneWord
  rw [hq, h1, h2]

/-- The heights of a left pocket of that word are the steps of `leftPocketSteps`. -/
theorem left_heights (k : ℝ) {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = .left) {x : ℝ} (hx : x ≠ 0) :
    p.pocketHeights (Word.adjacent (-k/2) (-k/2)) k x = (leftPocketSteps k).value x := by
  have hv : (leftPocketSteps k).value x =
      if x < 0 then -lam k*(1-k/2) else -lam k := rfl
  have hray : x ∈ p.side.ray ↔ x < 0 := by
    rw [hs]
    change 0 < (-1 : ℝ)*x ↔ x < 0
    constructor <;> intro h <;> linarith
  rw [hv]
  unfold Pocket.pocketHeights
  by_cases hx0 : x < 0
  · have hm := N14_1.pocket_atReal_mem_ray hp (hray.2 hx0)
    have ht : p.atReal x < 0 := by
      rw [hs] at hm
      change 0 < (-1 : ℝ)*p.atReal x at hm
      linarith
    rw [if_pos (hray.2 hx0), if_pos hx0]
    unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_pos ht]
    have hf : Finset.univ.filter (fun i => p.atReal x < (Word.adjacent (-k/2) (-k/2)).xL i) =
        Finset.univ := by
      refine Finset.filter_true_of_mem fun i _ => ?_
      have : (Word.adjacent (-k/2) (-k/2)).xL i = 0 := by
        obtain ⟨i, hi⟩ := i
        have : i = 0 := by simp [Word.adjacent] at hi; omega
        subst this
        rfl
      rw [this]
      exact ht
    have hsum : ∑ i, (Word.adjacent (-k/2) (-k/2)).ρL i = -k/2 :=
      (Fin.sum_univ_one (fun i : Fin 1 => (Word.adjacent (-k/2) (-k/2)).ρL i)).trans rfl
    rw [hf, hsum]
    change -(π/Real.sqrt k)*(1 + -k/2) = -(π/Real.sqrt k)*(1 - k/2)
    ring
  · rw [if_neg (mt hray.1 hx0), if_neg hx0, hs]
    change (-1 : ℝ)*lam k = -lam k
    ring

/-! ## The field of a measurably chosen pocket -/

/-- The fields of the pockets chosen by `q`, jointly measurable where they are pockets. -/
theorem exists_pocket_reader {Y : Type} [MeasurableSpace Y] (k : ℝ) (c : Y → Curve)
    (q : Y → Pocket) (hq : Measurable q) (M : Set Y) (hM : MeasurableSet M)
    (hof : ∀ y ∈ M, (q y).ofChord (c y)) :
    ∃ Z : HField × Y → HField, Measurable Z ∧
      ∀ y ∈ M, ∀ h, (q y).inPocket k h = Z (h, y) := by
  set f : Y → ℂ → ℂ := fun y z => if y ∈ M then localCoord (q y).chart z else z with hf
  set g : Y → ℂ → ℝ := fun y z => if y ∈ M then -chi k * (q y).arg z else 0 with hg
  have htup : Measurable fun y => ((q y).side, (q y).first, (q y).last, (q y).dom, (q y).chart,
      (q y).arg, decide (ContinuousOn (q y).chart (closure half) ∧
        ContinuousOn (q y).arg H)) :=
    (comap_measurable (fun p : Pocket => (p.side,p.first,p.last,p.dom,p.chart,p.arg,
      decide (ContinuousOn p.chart (closure half) ∧ ContinuousOn p.arg H)))).comp hq
  have h5 := htup.snd.snd.snd.snd
  have hchart : Measurable fun y => (q y).chart := h5.fst
  have harg : Measurable fun y => (q y).arg := h5.snd.fst
  have hfm : ∀ z, Measurable fun y => f y z := fun z => by
    refine Measurable.ite hM ?_ measurable_const
    exact N1_1.measurable_value.comp ((measurable_pi_apply (pt z)).comp hchart)
  have hgm : ∀ z, Measurable fun y => g y z := fun z => by
    refine Measurable.ite hM ?_ measurable_const
    exact measurable_const.mul ((measurable_pi_apply z).comp harg)
  have hchartfacts : ∀ y ∈ M, DifferentiableOn ℂ (localCoord (q y).chart) H ∧
      InjOn (localCoord (q y).chart) H := by
    intro y hy
    have hS := (hof y hy).2.2.2.2.1
    have hU : IsUniformization (q y).chart half (onSphere (q y).dom) := hS.1.1.1
    have hne : ∀ z ∈ H, (q y).chart (pt z) ≠ pole := by
      intro z hz he
      have hm : (q y).chart (pt z) ∈ onSphere (q y).dom := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
      rw [he] at hm
      obtain ⟨w, -, hw⟩ := hm
      exact OnePoint.coe_ne_infty w hw
    have hhalf : ∀ z ∈ H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
    refine ⟨fun z hz => (hU.2.2.2.2 z (hhalf z hz) (hne z hz)).differentiableWithinAt,
      fun z hz z' hz' he => ?_⟩
    have h' : (q y).chart (pt z) = (q y).chart (pt z') := by
      have hv : ∀ u : Sph, u ≠ pole → pt (value u) = u := fun u hu => by
        obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hu
        rfl
      rw [← hv _ (hne z hz), ← hv _ (hne z' hz')]
      exact congrArg pt he
    exact OnePoint.coe_injective (hU.2.2.1.injOn (hhalf z hz) (hhalf z' hz') h')
  have hfd : ∀ y, DifferentiableOn ℂ (f y) (points hWin) ∧ InjOn (f y) (points hWin) := by
    intro y
    by_cases hy : y ∈ M
    · have : f y = localCoord (q y).chart := by
        funext z; simp only [hf, if_pos hy]
      rw [this]
      exact hchartfacts y hy
    · have : f y = fun z => z := by
        funext z; simp only [hf, if_neg hy]
      rw [this]
      exact ⟨differentiableOn_id, fun a _ b _ h => h⟩
  have hgc : ∀ y, ContinuousOn (g y) (points hWin) := by
    intro y
    by_cases hy : y ∈ M
    · have : g y = fun z => -chi k * (q y).arg z := by
        funext z; simp only [hg, if_pos hy]
      rw [this]
      have hc : ContinuousOn (q y).arg H := (hof y hy).2.2.2.2.2.2.2.2.2.1.1
      exact continuousOn_const.mul hc
    · have : g y = fun _ => 0 := by
        funext z; simp only [hg, if_neg hy]
      rw [this]
      exact continuousOn_const
  have hmaps : ∀ y, MapsTo (f y) (points hWin) (points hWin) := by
    intro y z hz
    by_cases hy : y ∈ M
    · have e : f y z = localCoord (q y).chart z := by simp only [hf, if_pos hy]
      have hS := (hof y hy).2.2.2.2.1
      have hU : IsUniformization (q y).chart half (onSphere (q y).dom) := hS.1.1.1
      have hm : (q y).chart (pt z) ∈ onSphere (q y).dom := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
      obtain ⟨w, hw, he⟩ := hm
      have hw' : localCoord (q y).chart z = w := by
        show value ((q y).chart (pt z)) = w
        rw [← he]
        rfl
      rw [e, hw']
      obtain ⟨z0, -, hz0⟩ := (hof y hy).2.2.2.1
      rw [hz0] at hw
      exact (connectedComponentIn_subset _ _ hw).1
    · have e : f y z = z := by simp only [hf, if_neg hy]
      rw [e]
      exact hz
  refine ⟨fun a => pullAdd hWin (f a.2) (g a.2) a.1,
    N29_2.measurable_pullAdd_chartFamily f g (fun y => (hfd y).1) (fun y => (hfd y).2)
      hmaps (fun z _ => hfm z) hgc (fun z _ => hgm z), fun y hy h => ?_⟩
  have e1 : f y = localCoord (q y).chart := by
    funext z; simp only [hf, if_pos hy]
  have e2 : g y = fun z => -chi k * (q y).arg z := by
    funext z; simp only [hg, if_pos hy]
  change _ = pullAdd hWin (f y) (g y) h
  rw [e1, e2]
  rfl

/-! ## The independence -/

/-- The common form of the pocket independence (`n29_8`, then `n4_5` given the chord):
a left pocket field is independent of the first ray, the chord and the fields of any
finite list of other pockets. -/
theorem pocket_noise (k : ℝ) (P : Measure Ω) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (hc : conicPair (fp k) P ![π/2,3*π/2] H γ)
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)))
    (l : Ray → Lens)
    (hl : ∀ᵐ a ∂P.map (rayA γ), (l a).based (fp k) (π/2) a ∧ (l a).scaled)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k l γ H Φ)
    (n : ℕ) (q : Fin (n+1) → Ray × Curve → Pocket) (hq : ∀ i, Measurable (q i))
    (hof : ∀ᵐ y ∂rayChordLaw P k γ H Φ, ∀ i, (q i y).ofChord y.2)
    (hside : ∀ᵐ y ∂rayChordLaw P k γ H Φ, (q 0 y).side = .left)
    (hdom : ∀ᵐ y ∂rayChordLaw P k γ H Φ, Function.Injective fun i => (q i y).dom) :
    Given P (fun x => (rayA γ x, chordP k γ H Φ x,
        fun i : Fin n => pocketP k γ H Φ (q i.succ) x))
      (pocketP k γ H Φ (q 0)) (fun _ => (leftPocketSteps k).law) := by
  classical
  have hk0 : 0 < k := hk.1
  obtain ⟨hchi, hper⟩ := flow_params k hk.1 hk.2
  have hr : (![π/2,3*π/2] : Fin 2 → ℝ) 1 < (Seed.flow k 0 0).r/chi k := by
    rw [hper, mul_div_cancel_right₀ _ hchi.ne']
    have := Real.pi_pos
    change 3*π/2 < 2*π
    linarith
  have h8 := h29_8 k 0 0 P ![π/2,3*π/2] γ hk (by linarith)
    (show 0 ≤ π/2 by positivity)
    (show π/2 < 3*π/2 by linarith [Real.pi_pos]) hr H hc
  obtain ⟨K, hG, hK⟩ := h8
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty (Ray × PlaneField) :=
    ⟨(triple k γ H (Classical.arbitrary Ω)).2⟩
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hG
  have hTm : AEMeasurable (triple k γ H) P := hG.1.prodMk hG.2.1
  have hAm : AEMeasurable (rayA γ) P := hG.1
  set α : Measure Ray := P.map (rayA γ) with hα
  have : IsProbabilityMeasure α := (Measure.isProbabilityMeasure_map_iff hAm).2 inferInstance
  have hT : P.map (triple k γ H) = α ⊗ₘ κ := hpair
  set w : Word := Word.adjacent (-k/2) (-k/2) with hw
  have hkw : ordinary k := ⟨hk0, hk.2.le⟩
  have hwr : w.ready := N37_3.adjacent_ready (by linarith [hk.2]) (by linarith [hk.2])
  have hwl : w.legal := N15_5.legal_adjacent (by linarith [hk.2]) (by linarith [hk.2])
  set μ : Measure (Curve × HField) := paired k w with hμ
  have : IsProbabilityMeasure μ := N4_5K.isProb_paired hkw hwr
  -- the law of the reading given the first ray
  have hRead : ∀ᵐ a ∂α, ∀ᵐ b ∂κ a, Φ (a, b) = lensRead k l (a, b) := by
    have h := hΦ.2
    rw [hT] at h
    exact Measure.ae_ae_of_ae_compProd h
  have hfib : ∀ᵐ a ∂α, (κ a).map (fun b => Φ (a, b)) = μ := by
    filter_upwards [hRead, hl, hκK, hK] with a h1 h2 h3 h4
    have h5 := h4.1 (l a) h2
    change HasLawOn (K a) (fun b : Ray × PlaneField =>
      ((l a).transit (Seed.flow k 0 0) (3*π/2) b.1, (l a).field (Seed.flow k 0 0) (3*π/2) b.2))
      (paired k (coneWord (Seed.flow k 0 0) ((3*π/2-π/2)*(Seed.flow k 0 0).σ))) at h5
    rw [coneWord_flow k hk0] at h5
    rw [h3] at h1 ⊢
    rw [hμ, ← h5.2]
    exact Measure.map_congr h1
  have hΦm : Measurable Φ := hΦ.1
  have hprod : ∀ S : Set (Ray × Curve × HField), MeasurableSet S →
      (P.map (triple k γ H)) {t | (t.1, Φ t) ∈ S} = (α.prod μ) S := by
    intro S hS
    have hS' : MeasurableSet {t : Ray × Ray × PlaneField | (t.1, Φ t) ∈ S} :=
      (measurable_fst.prodMk hΦm) hS
    rw [hT, Measure.compProd_apply hS', Measure.prod_apply hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hfib] with a ha
    rw [← ha, Measure.map_apply (show Measurable fun b => Φ (a, b) from
      hΦm.comp measurable_prodMk_left) (measurable_prodMk_left hS)]
    rfl
  -- ray and chord are independent
  set ν : Measure Curve := μ.map Prod.fst with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hym : AEMeasurable (fun x => (rayA γ x, chordP k γ H Φ x)) P :=
    hAm.prodMk ((measurable_fst.comp hΦm).comp_aemeasurable hTm)
  have hyl : rayChordLaw P k γ H Φ = α.prod ν := by
    refine Measure.ext fun S hS => ?_
    have hS' : MeasurableSet {y : Ray × Curve × HField | (y.1, y.2.1) ∈ S} :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hS
    have h1 : rayChordLaw P k γ H Φ S =
        (P.map (triple k γ H)) {t | (t.1, Φ t) ∈ {y : Ray × Curve × HField | (y.1, y.2.1) ∈ S}} := by
      have hm2 : MeasurableSet {t : Ray × Ray × PlaneField | (t.1, (Φ t).1) ∈ S} :=
        (measurable_fst.prodMk (measurable_fst.comp hΦm)) hS
      rw [rayChordLaw, Measure.map_apply_of_aemeasurable hym hS]
      change _ = (P.map (triple k γ H)) {t | (t.1, (Φ t).1) ∈ S}
      rw [Measure.map_apply_of_aemeasurable hTm hm2]
      rfl
    rw [h1, hprod _ hS', Measure.prod_apply hS', Measure.prod_apply hS]
    refine lintegral_congr fun a => ?_
    rw [hν, Measure.map_apply measurable_fst (measurable_prodMk_left hS)]
    rfl
  -- the field given the chord
  obtain ⟨Kc, hGc, hKc⟩ := N4_5ConditionalAll.C2 hkw hwr
  have : Nonempty HField := (nonempty_of_isProbabilityMeasure μ).map Prod.snd
  obtain ⟨κ', hκ', hκ'K, hpair'⟩ := N1_1.map_pair_eq_compProd hGc
  have hμ' : μ = ν ⊗ₘ κ' := by
    rw [hν]
    refine Eq.trans ?_ hpair'
    exact (Measure.map_id (μ := μ)).symm
  -- the good pairs of ray and chord
  set good : Ray × Curve → Prop := fun y => (∀ i, (q i y).ofChord y.2) ∧ (q 0 y).side = .left ∧
    (Function.Injective fun i => (q i y).dom) ∧ PocketFields k w y.2 (κ' y.2) with hgood
  have hgae : ∀ᵐ y ∂α.prod ν, good y := by
    have hPF : ∀ᵐ c ∂ν, PocketFields k w c (κ' c) := by
      filter_upwards [hκ'K, hKc] with c h1 h2
      rw [h1]
      exact h2
    have h4 : ∀ᵐ y ∂α.prod ν, PocketFields k w y.2 (κ' y.2) :=
      Measure.quasiMeasurePreserving_snd.ae hPF
    rw [hyl] at hof hside hdom
    filter_upwards [hof, hside, hdom, h4] with y a b c d
    exact ⟨a, b, c, d⟩
  obtain ⟨M, hM, hMg, hMae⟩ : ∃ M : Set (Ray × Curve), MeasurableSet M ∧ (∀ y ∈ M, good y) ∧
      ∀ᵐ y ∂α.prod ν, y ∈ M := by
    refine ⟨(toMeasurable (α.prod ν) {y | good y}ᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun y hy => ?_, ?_⟩
    · by_contra h
      exact hy (subset_toMeasurable _ _ h)
    · refine compl_mem_ae_iff.2 ?_
      rw [measure_toMeasurable]
      exact ae_iff.1 hgae
  choose Z hZm hZ using fun i => exists_pocket_reader k Prod.snd (q i) (hq i) M hM
    (fun y hy => (hMg y hy).1 i)
  -- the joint law of ray, chord and field
  set W : Ω → (Ray × Curve) × HField :=
    fun x => ((rayA γ x, chordP k γ H Φ x), fieldP k γ H Φ x) with hW
  have hWm : AEMeasurable W P :=
    hym.prodMk ((measurable_snd.comp hΦm).comp_aemeasurable hTm)
  have hσ : ∀ S : Set ((Ray × Curve) × HField), MeasurableSet S →
      P.map W S = ∫⁻ y, κ' y.2 (Prod.mk y ⁻¹' S) ∂(α.prod ν) := by
    intro S hS
    have hS' : MeasurableSet {y : Ray × Curve × HField | ((y.1, y.2.1), y.2.2) ∈ S} :=
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)) hS
    have h1 : P.map W S = (P.map (triple k γ H))
        {t | (t.1, Φ t) ∈ {y : Ray × Curve × HField | ((y.1, y.2.1), y.2.2) ∈ S}} := by
      have hm2 : MeasurableSet {t : Ray × Ray × PlaneField | ((t.1, (Φ t).1), (Φ t).2) ∈ S} :=
        ((measurable_fst.prodMk (measurable_fst.comp hΦm)).prodMk
          (measurable_snd.comp hΦm)) hS
      rw [Measure.map_apply_of_aemeasurable hWm hS]
      change _ = (P.map (triple k γ H)) {t | ((t.1, (Φ t).1), (Φ t).2) ∈ S}
      rw [Measure.map_apply_of_aemeasurable hTm hm2]
      rfl
    have hmeas : Measurable fun y : Ray × Curve => κ' y.2 (Prod.mk y ⁻¹' S) :=
      Kernel.measurable_kernel_prodMk_left (κ := κ'.comap Prod.snd measurable_snd) hS
    rw [h1, hprod _ hS', Measure.prod_apply hS', lintegral_prod _ hmeas.aemeasurable]
    refine lintegral_congr fun a => ?_
    have hm3 : MeasurableSet
        (Prod.mk a ⁻¹' {y : Ray × Curve × HField | ((y.1, y.2.1), y.2.2) ∈ S}) :=
      measurable_prodMk_left hS'
    rw [hμ', Measure.compProd_apply hm3]
    rfl
  set Ψ1 : (Ray × Curve) × HField → Ray × Curve × (Fin n → HField) :=
    fun a => (a.1.1, a.1.2, fun i => Z i.succ (a.2, a.1)) with hΨ1
  set Ψ2 : (Ray × Curve) × HField → HField := fun a => Z 0 (a.2, a.1) with hΨ2
  have hΨ1m : Measurable Ψ1 :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun i => (hZm i.succ).comp (measurable_snd.prodMk measurable_fst)))
  have hΨ2m : Measurable Ψ2 := (hZm 0).comp (measurable_snd.prodMk measurable_fst)
  have hxM : ∀ᵐ x ∂P, (rayA γ x, chordP k γ H Φ x) ∈ M := by
    refine ae_of_ae_map hym (p := fun y => y ∈ M) ?_
    change ∀ᵐ y ∂rayChordLaw P k γ H Φ, y ∈ M
    rw [hyl]
    exact hMae
  have hF : (fun x => (rayA γ x, chordP k γ H Φ x,
      fun i : Fin n => pocketP k γ H Φ (q i.succ) x)) =ᵐ[P] Ψ1 ∘ W := by
    filter_upwards [hxM] with x hx
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    exact hZ i.succ _ hx (fieldP k γ H Φ x)
  have hGG : pocketP k γ H Φ (q 0) =ᵐ[P] Ψ2 ∘ W := by
    filter_upwards [hxM] with x hx
    exact hZ 0 _ hx (fieldP k γ H Φ x)
  -- the fields given a good pair of ray and chord
  have hind : ∀ y ∈ M, ∀ (A : Set (Ray × Curve × (Fin n → HField))) (B : Set HField),
      MeasurableSet A → MeasurableSet B →
      κ' y.2 (Prod.mk y ⁻¹' (Ψ1 ⁻¹' A ∩ Ψ2 ⁻¹' B)) =
        (leftPocketSteps k).law B * κ' y.2 (Prod.mk y ⁻¹' (Ψ1 ⁻¹' A)) := by
    intro y hy A B hA hB
    obtain ⟨hofy, hsy, hdy, hPF⟩ := hMg y hy
    have hel : ∀ i, (q i y).eligible w y.2 := fun i => ⟨hofy i, Or.inr (Or.inl hwl)⟩
    have hZy : ∀ i, (fun h => (q i y).inPocket k h) = fun h => Z i (h, y) :=
      fun i => funext fun h => hZ i y hy h
    have hi : iIndepFun (fun i h => Z i (h, y)) (κ' y.2) := by
      have h := hPF.2 (n+1) (fun i => q i y) hel hdy
      refine (show (fun i => (q i y).inPocket k) = fun i h => Z i (h, y) from
        funext hZy) ▸ h
    have hZyms : ∀ i, Measurable fun h => Z i (h, y) :=
      fun i => (hZm i).comp measurable_prodMk_right
    have h2 := hi.indepFun_finset (Finset.univ.erase 0) {0}
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _)) hZyms
    have h3 : IndepFun (fun h => fun i : Fin n => Z i.succ (h, y)) (fun h => Z 0 (h, y))
        (κ' y.2) :=
      h2.comp (φ := fun v i => v ⟨i.succ,
          Finset.mem_erase.2 ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩⟩)
        (ψ := fun v => v ⟨0, Finset.mem_singleton_self _⟩)
        (measurable_pi_iff.2 fun i => measurable_pi_apply _) (measurable_pi_apply _)
    have hlaw : (κ' y.2).map (fun h => Z 0 (h, y)) = (leftPocketSteps k).law := by
      have hgff := hPF.1 (q 0 y) (hel 0)
      rw [show (q 0 y).inPocket k = fun h => Z 0 (h, y) from hZy 0] at hgff
      have valid : (leftPocketSteps k).valid := by
        intro u hu
        have hu0 : u ≠ 0 := by simpa [leftPocketSteps] using hu
        rcases lt_or_gt_of_ne hu0 with h | h
        · filter_upwards [Iio_mem_nhds h] with z hz
          have hz' : z < 0 := hz
          simp [leftPocketSteps, hz', h]
        · filter_upwards [Ioi_mem_nhds h] with z hz
          have hz' : ¬ z < 0 := not_lt.2 (le_of_lt hz)
          simp [leftPocketSteps, hz', not_lt.2 h.le]
      have hm := N42_1WordField.steps_mean_spec valid
      have hloc : LocallyIntegrableOn (leftPocketSteps k).mean (points hWin) :=
        hm.1.continuousOn.locallyIntegrableOn hWin.isOpen.measurableSet
      have hb : InteractingSLE.IsBoundedHarmonicExtension ((q 0 y).pocketHeights w k)
          ((q 0 y).changes w) (leftPocketSteps k).mean := by
        refine ⟨hm.1, hm.2.1, fun x hx => ?_⟩
        have hx0 : x ≠ 0 := fun h => hx (h ▸ mem_insert _ _)
        have hx' : x ∉ ((leftPocketSteps k).changes : Set ℝ) := by
          simpa [leftPocketSteps] using hx0
        rw [left_heights k (hofy 0) hsy hx0]
        exact hm.2.2 x hx'
      exact N37_3.map_eq_gffLaw hloc ⟨inferInstance, hgff.1, hgff.2 _ hb⟩
    have e : Prod.mk y ⁻¹' (Ψ1 ⁻¹' A ∩ Ψ2 ⁻¹' B) =
        (fun h => fun i : Fin n => Z i.succ (h, y)) ⁻¹' {v | (y.1, y.2, v) ∈ A} ∩
          (fun h => Z 0 (h, y)) ⁻¹' B := rfl
    have hA' : MeasurableSet {v : Fin n → HField | (y.1, y.2, v) ∈ A} :=
      (measurable_prodMk_left.comp measurable_prodMk_left) hA
    rw [e, h3.measure_inter_preimage_eq_mul _ _ hA' hB,
      ← Measure.map_apply (hZyms 0) hB, hlaw, mul_comm]
    rfl
  have hGm : AEMeasurable (pocketP k γ H Φ (q 0)) P :=
    (hΨ2m.comp_aemeasurable hWm).congr hGG.symm
  have hFm : AEMeasurable (fun x => (rayA γ x, chordP k γ H Φ x,
      fun i : Fin n => pocketP k γ H Φ (q i.succ) x)) P :=
    (hΨ1m.comp_aemeasurable hWm).congr hF.symm
  have hprobl : IsProbabilityMeasure (leftPocketSteps k).law := by
    have hloc : LocallyIntegrableOn (leftPocketSteps k).mean (points hWin) := by
      have valid : (leftPocketSteps k).valid := by
        intro u hu
        have hu0 : u ≠ 0 := by simpa [leftPocketSteps] using hu
        rcases lt_or_gt_of_ne hu0 with h | h
        · filter_upwards [Iio_mem_nhds h] with z hz
          have hz' : z < 0 := hz
          simp [leftPocketSteps, hz', h]
        · filter_upwards [Ioi_mem_nhds h] with z hz
          have hz' : ¬ z < 0 := not_lt.2 (le_of_lt hz)
          simp [leftPocketSteps, hz', not_lt.2 h.le]
      exact (N42_1WordField.steps_mean_spec valid).1.continuousOn.locallyIntegrableOn
        hWin.isOpen.measurableSet
    exact (N25_2.gff_gffLaw N37_3.hWin_adm hloc).1
  refine ⟨hFm, hGm, aemeasurable_const, ae_of_all _ fun _ => hprobl, fun A B hA hB => ?_⟩
  have h1 : P {x | (rayA γ x, chordP k γ H Φ x,
        fun i : Fin n => pocketP k γ H Φ (q i.succ) x) ∈ A ∧ pocketP k γ H Φ (q 0) x ∈ B} =
      P.map W (Ψ1 ⁻¹' A ∩ Ψ2 ⁻¹' B) := by
    rw [Measure.map_apply_of_aemeasurable hWm ((hΨ1m hA).inter (hΨ2m hB))]
    refine measure_congr ?_
    filter_upwards [hF, hGG] with x a b
    change (_ ∈ A ∧ pocketP k γ H Φ (q 0) x ∈ B) = (Ψ1 (W x) ∈ A ∧ Ψ2 (W x) ∈ B)
    rw [a, b]
    rfl
  have h2 : P ((fun x => (rayA γ x, chordP k γ H Φ x,
        fun i : Fin n => pocketP k γ H Φ (q i.succ) x)) ⁻¹' A) = P.map W (Ψ1 ⁻¹' A) := by
    rw [Measure.map_apply_of_aemeasurable hWm (hΨ1m hA)]
    refine measure_congr ?_
    filter_upwards [hF] with x a
    exact congrArg (fun y => y ∈ A) a
  rw [setLIntegral_const, h1, h2, hσ _ ((hΨ1m hA).inter (hΨ2m hB)), hσ _ (hΨ1m hA),
    ← lintegral_const_mul]
  · refine lintegral_congr_ae ?_
    filter_upwards [hMae] with y hy
    exact hind y hy A B hA hB
  · exact Kernel.measurable_kernel_prodMk_left (κ := κ'.comap Prod.snd measurable_snd)
      (hΨ1m hA)

end IGBlueprint.Lib.N34_4
