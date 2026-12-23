import IGBlueprint.Lib.N35_1PlaneFill
import IGBlueprint.S31WindingData

/-! Node 35.1: in the plane, the contour visits two marks in the order read from the side on
which the branch of one attaches to the branch of the other (32.2). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

variable {Ω : Type} [MeasurableSpace Ω]

/-! The port reads only the positions of the sheets, and those only up to a common turn. -/

private theorem deck_above (p p' : Passage) (n : ℤ) (h : p'.pos = deck n ∘ p.pos)
    (w : ℂ) (hw : w ∈ p.above) : deck n w ∈ p'.above := by
  set e : ℂ ≃ₜ ℂ := Homeomorph.addRight ((fullTurn : ℂ) * n * Complex.I) with he
  have hed : ∀ v, deck n v = e v := fun v => rfl
  have hr : (range p'.pos)ᶜ = e '' (range p.pos)ᶜ := by
    rw [e.image_compl, h, range_comp]
    rfl
  have hw' : ∀ᶠ y : ℝ in atTop, w ∈ connectedComponentIn (range p.pos)ᶜ (y * Complex.I) := hw
  have hshift : Tendsto (fun y : ℝ => y - fullTurn * n) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  show ∀ᶠ y : ℝ in atTop, deck n w ∈ connectedComponentIn (range p'.pos)ᶜ (y * Complex.I)
  filter_upwards [hshift.eventually hw'] with y hy
  set q : ℂ := ((y - fullTurn * n : ℝ) : ℂ) * Complex.I with hq
  have hqm : q ∈ (range p.pos)ᶜ := by
    by_contra hc
    rw [connectedComponentIn_eq_empty hc] at hy
    exact hy
  have heq : e q = (y : ℂ) * Complex.I := by
    change q + (fullTurn : ℂ) * n * Complex.I = _
    rw [hq]
    push_cast
    ring
  rw [hr, ← heq, ← e.image_connectedComponentIn hqm, hed]
  exact mem_image_of_mem _ hy

private theorem deck_below (p p' : Passage) (n : ℤ) (h : p'.pos = deck n ∘ p.pos)
    (w : ℂ) (hw : w ∈ p.below) : deck n w ∈ p'.below := by
  set e : ℂ ≃ₜ ℂ := Homeomorph.addRight ((fullTurn : ℂ) * n * Complex.I) with he
  have hed : ∀ v, deck n v = e v := fun v => rfl
  have hr : (range p'.pos)ᶜ = e '' (range p.pos)ᶜ := by
    rw [e.image_compl, h, range_comp]
    rfl
  have hw' : ∀ᶠ y : ℝ in atBot, w ∈ connectedComponentIn (range p.pos)ᶜ (y * Complex.I) := hw
  have hshift : Tendsto (fun y : ℝ => y - fullTurn * n) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  show ∀ᶠ y : ℝ in atBot, deck n w ∈ connectedComponentIn (range p'.pos)ᶜ (y * Complex.I)
  filter_upwards [hshift.eventually hw'] with y hy
  set q : ℂ := ((y - fullTurn * n : ℝ) : ℂ) * Complex.I with hq
  have hqm : q ∈ (range p.pos)ᶜ := by
    by_contra hc
    rw [connectedComponentIn_eq_empty hc] at hy
    exact hy
  have heq : e q = (y : ℂ) * Complex.I := by
    change q + (fullTurn : ℂ) * n * Complex.I = _
    rw [hq]
    push_cast
    ring
  rw [hr, ← heq, ← e.image_connectedComponentIn hqm, hed]
  exact mem_image_of_mem _ hy

private theorem attaches_deck (c : Curve) (z : ℂ) (p p' : ℤ → Passage) (i : Fin 2) (n : ℤ)
    (h : ∀ j, (p' j).pos = deck n ∘ (p j).pos) (ha : c.attaches z p i) : c.attaches z p' i := by
  obtain ⟨l, hl, h0, hrun, s, hs, t, τ, hτ, hbij, heq⟩ := ha
  set e : ℂ ≃ₜ ℂ := Homeomorph.addRight ((fullTurn : ℂ) * n * Complex.I) with he
  have hed : ∀ v, deck n v = e v := fun v => rfl
  have hcl : ∀ (A B : Set ℂ), (∀ v ∈ A, deck n v ∈ B) → ∀ v ∈ closure A, deck n v ∈ closure B := by
    intro A B hAB v hv
    exact map_mem_closure e.continuous hv hAB
  refine ⟨deck n ∘ l, e.continuous.comp_continuousOn hl,
    ⟨deck_above _ _ n (h 0) _ h0.1, deck_below _ _ n (h 1) _ h0.2⟩,
    fun u hu => ⟨?_, ?_⟩, s, hs, t, τ, hτ, hbij, fun v hv => ?_⟩
  · have hexp : Complex.exp (deck n (l u)) = Complex.exp (l u) := by
      have h1 : deck n (l u) = l u + n * (2 * Real.pi * Complex.I) := by
        unfold deck fullTurn
        push_cast
        ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    change pt (Complex.exp (deck n (l u)) + z) = c.run u
    rw [hexp]
    exact (hrun u hu).1
  · exact ⟨hcl _ _ (fun v hv => deck_above _ _ n (h 0) v hv) _ (hrun u hu).2.1,
      hcl _ _ (fun v hv => deck_below _ _ n (h 1) v hv) _ (hrun u hu).2.2⟩
  · change deck n (l v) = (p' i.val).pos (τ v)
    rw [h, heq v hv]
    rfl

/-- **The port depends on the branch of `i` and on the log path of `j` up to a turn.** -/
theorem port_turn (k θ : ℝ) (z : SeedList) (L L' : Tree) (i j : ℕ) (n : ℤ)
    (hb : branches z L' i = branches z L i)
    (hl : ∀ t, Ray.logPath ⊤ (L' j) t = deck n (Ray.logPath ⊤ (L j) t)) :
    port k θ z L' i j = port k θ z L i j := by
  have h1 : ∀ q, (sheets (.flow k 0 0) θ (L' j) q).pos =
      deck n ∘ (sheets (.flow k 0 0) θ (L j) q).pos := by
    intro q
    funext t
    change deck q (Ray.logPath ⊤ (L' j) t) = deck n (deck q (Ray.logPath ⊤ (L j) t))
    rw [hl]
    unfold deck
    ring
  have h2 : ∀ q, (sheets (.flow k 0 0) θ (L j) q).pos =
      deck (-n) ∘ (sheets (.flow k 0 0) θ (L' j) q).pos := by
    intro q
    rw [h1]
    funext t
    change _ = deck (-n) (deck n _)
    unfold deck
    push_cast
    ring
  have h : attachesTo k θ z L' i j = attachesTo k θ z L i j := by
    funext e
    unfold attachesTo
    rw [hb]
    exact propext ⟨attaches_deck _ _ _ _ e (-n) h2, attaches_deck _ _ _ _ e n h1⟩
  unfold port
  rw [h]

/-- **The order of the visits of the contour is the order of the ports.** -/
theorem contour_order (h32_2 : type_of% @IGBlueprint.n32_2) (k : ℝ) (hk : flowing k)
    (P : Measure Ω) (z : SeedList) (h : Ω → PlaneField) (L R : Ω → Tree)
    (ht : WholeTrees k P z h L R) :
    ∀ᵐ x ∂P, ∀ i j, i ≠ j →
      ((planeContour k (reduceField (period k) (h x))).through (z i) <
          (planeContour k (reduceField (period k) (h x))).through (z j) ↔
        port k (Real.pi/2) z (L x) i j = 0) := by
  filter_upwards [(h32_2 k hk).1.2 P z h L R ht] with x hx i j hij
  obtain ⟨-, -, hu, hmark, -⟩ := hx
  obtain ⟨-, T, -, -, hT, hz⟩ := hu.1
  have hthr : ∀ l, T l = (planeContour k (reduceField (period k) (h x))).through (z l) := by
    intro l
    have h1 : T l ∈ (planeContour k (reduceField (period k) (h x))).η ⁻¹' {z l} := hz l
    rw [hmark l] at h1
    exact h1
  rw [← hthr i, ← hthr j, ← hT i j]
  exact ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩

/-- **The order of the visits of the entrance ray is the order of the ports.** The marks are the
inverses of entries `σ i` of a dense list, and `L` is the tree of that list in the field. The
port also tells whether the ray visits the first mark before the second one. -/
theorem entrance_order (h32_2 : type_of% @IGBlueprint.n32_2)
    (h34_5 : type_of% @IGBlueprint.n34_5) (z : SeedList) (hz : distinctDense z) (σ : ℕ → ℕ)
    (hσ : Function.Injective σ) :
    ∃ (L : PlaneField → Tree) (X : PlaneField → PlaneRay),
      (∀ i, RaySample (.plane (period 2)) (Seed.flow 2 0 0) (Background.plane (period 2)).law
        (z i) (Real.pi/2) id (fun x => L x i)) ∧
      HasLawOn (Background.plane (period 2)).law
        (fun x => (X x, invertedField (ordinaryInversion 2)
          (reduceField (ordinaryInversion 2).r (moveField ⊤ 0 0 x))))
        (entrance (ordinaryInversion 2)) ∧
      ∀ᵐ x ∂(Background.plane (period 2)).law, ∀ i j, i ≠ j →
        (∀ s t : ℝ, (X x).η s = (z (σ i))⁻¹ → (X x).η t = (z (σ j))⁻¹ →
          (s < t ↔ port 2 (Real.pi/2) z (L x) (σ i) (σ j) = 0)) ∧
        (((∃ s, (X x).η s = (z (σ i))⁻¹) ∨ ∃ s, (X x).η s = (z (σ j))⁻¹) →
          (port 2 (Real.pi/2) z (L x) (σ i) (σ j) = 0 ↔
            ∃ s, (X x).η s = (z (σ i))⁻¹ ∧ ∀ t ≤ s, (X x).η t ≠ (z (σ j))⁻¹)) := by
  have hk2 : flowing 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).1
  have hper : (Seed.flow 2 0 0).r = period 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).2.2.1
  set s := Seed.flow 2 0 0 with hs
  have hgood : s.good := PlaneTurn.flow_good hk2
  have hrs : 0 < s.r := N21_2.seed_r_pos hgood
  have hp : (ordinaryInversion 2).good := good_inversion
  set p := ordinaryInversion 2 with hpd
  set P : Measure PlaneField := (Background.plane (period 2)).law with hP
  have hlaw : P = (wpField s.r).map ModField.rep := by
    rw [hP, ← hper]
    exact N28_3.plane_background_law hgood
  haveI : IsProbabilityMeasure P := by
    rw [hlaw]
    haveI : IsProbabilityMeasure (wpField s.r) := (N21_2.wpField_isWP s hgood).1
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hrs).aemeasurable).2
      inferInstance
  have hh : HasLawOn P (id : PlaneField → PlaneField) (Background.plane (period 2)).law :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  obtain ⟨F, hF⟩ := N29_1.exists_planeVersion_of_good hgood (by
    change (2 : ℝ) < 4
    norm_num)
  have hsample : ∀ (w : ℂ) (θ : ℝ), ∃ Y : PlaneField → Ray,
      RaySample (.plane (period 2)) s P w θ id Y := by
    intro w θ
    have h1 := N34_3.exists_sample_at hgood (P := P) (h := id) (by rw [hper]; exact hh) hF w θ
    rwa [hper] at h1
  have hfit : (Background.plane (period 2)).fits (.flow 2 0 0) := by
    refine ⟨Or.inr ⟨rfl, rfl, ?_⟩, ?_, fun _ => by rw [← hs, hper]; rfl⟩
    · change 0 < period 2
      exact hper ▸ hrs
    · exact isConnected_univ
  choose YL hYL using fun i => hsample (z i) (π/2)
  choose YR hYR using fun i => hsample (z i) (-π/2)
  obtain ⟨hmarks, hproj⟩ := h34_5 2 P z (fun _ => 0) id (fun i => YL i) (fun i => YR i) hk2
    inferInstance (fun i => ⟨hfit, hh, hYL i⟩) (fun i => ⟨hfit, hh, hYR i⟩)
  obtain ⟨e, X, hX, -, -, hae, -⟩ := hproj 0
  have ht : WholeTrees 2 P z id (fun x i => YL i x) (fun x i => YR i x) :=
    ⟨hz, ⟨hk2, hfit, inferInstance, hh, fun i => hYL i⟩,
      ⟨hk2, hfit, inferInstance, hh, fun i => hYR i⟩⟩
  refine ⟨fun x i => YL i x, X, fun i => hYL i, hX, ?_⟩
  filter_upwards [hmarks, hae, contour_order h32_2 2 hk2 P z id _ _ ht]
    with x hm hx hco i j hij
  have hmono : StrictMonoOn (e x).A (e x).I := hx.2.2.2 (by
    change (8 : ℝ) ≤ 16 / 2
    norm_num)
  obtain ⟨hI, hη, hchain⟩ := hx.2.1
  obtain ⟨⟨-, -, -, -, -, -, hAs, hne⟩, -⟩ := hchain
  have hval : ∀ t ∈ (e x).I,
      (X x).η ((e x).A t) = ((ordinaryContour 2 x).η t)⁻¹ := by
    intro t ht
    have heq : (e x).η t = (ordinaryContour 2 x).η t := (hη t ht).trans (sub_zero _)
    have hz : (ordinaryContour 2 x).η t ≠ 0 := heq ▸ (hne t ht).1
    have hinc : (e x).increasingAt t := by
      refine ⟨ht, fun ⟨u, hu, v, hv, hut, htv, huv⟩ => ?_⟩
      exact absurd huv (hmono hu hv (hut.trans htv)).ne
    have h := hx.2.2.1.2 t hinc
    rw [heq, N21_3.invert_pt, if_neg hz] at h
    exact (OnePoint.coe_injective h).symm
  have key : ∀ u l, (X x).η u = (z l)⁻¹ →
      ∃ t ∈ (e x).I, (e x).A t = u ∧ t = (ordinaryContour 2 x).through (z l) := by
    intro u l hu
    have h0 : u ∈ (e x).A '' (e x).I := hAs ▸ mem_univ u
    obtain ⟨t, ht, htu⟩ := h0
    have h1 := hval t ht
    rw [htu, hu] at h1
    have h3 : t ∈ (ordinaryContour 2 x).η ⁻¹' ({z l} : Set ℂ) := (inv_injective h1).symm
    have h4 : (ordinaryContour 2 x).η ⁻¹' ({z l} : Set ℂ) =
        {(ordinaryContour 2 x).through (z l)} := hm l
    rw [h4] at h3
    exact ⟨t, ht, htu, h3⟩
  set ti := (ordinaryContour 2 x).through (z (σ i)) with hti
  set tj := (ordinaryContour 2 x).through (z (σ j)) with htj
  have hmark : ∀ l, (ordinaryContour 2 x).η ((ordinaryContour 2 x).through (z l)) = z l := by
    intro l
    have h : (ordinaryContour 2 x).through (z l) ∈ (ordinaryContour 2 x).η ⁻¹' ({z l} : Set ℂ) := by
      rw [show (ordinaryContour 2 x).η ⁻¹' ({z l} : Set ℂ) =
        {(ordinaryContour 2 x).through (z l)} from hm l]
      rfl
    exact h
  have hvisit : ∀ l, (ordinaryContour 2 x).through (z l) ∈ (e x).I →
      (X x).η ((e x).A ((ordinaryContour 2 x).through (z l))) = (z l)⁻¹ := by
    intro l h
    rw [hval _ h, hmark]
  have huniq : ∀ s l, (X x).η s = (z l)⁻¹ →
      (ordinaryContour 2 x).through (z l) ∈ (e x).I ∧
        s = (e x).A ((ordinaryContour 2 x).through (z l)) := by
    intro s l hs
    obtain ⟨t, ht, hta, ht2⟩ := key s l hs
    rw [← ht2]
    exact ⟨ht, hta.symm⟩
  have hne : ti ≠ tj := by
    intro h
    have h' : z (σ i) = z (σ j) := by
      rw [← hmark (σ i), ← hmark (σ j), ← hti, ← htj, h]
    exact hij (hσ (hz.2 h'))
  have hport : ti < tj ↔ port 2 (Real.pi/2) z (fun k => YL k x) (σ i) (σ j) = 0 :=
    hco _ _ (hσ.ne hij)
  refine ⟨fun s t hs htt => ?_, fun hvis => ?_⟩
  · obtain ⟨hs1, rfl⟩ := huniq s _ hs
    obtain ⟨ht1, rfl⟩ := huniq t _ htt
    rw [hmono.lt_iff_lt hs1 ht1]
    exact hport
  change port 2 (Real.pi/2) z (fun k => YL k x) (σ i) (σ j) = 0 ↔ _
  rw [← hport]
  have hdown : ∀ u v : ℝ, u ∈ (e x).I → v ∉ (e x).I → u < v := by
    intro u v hu hv
    rw [hI] at hu hv
    exact lt_of_lt_of_le (mem_Iio.1 hu) (not_lt.1 fun h => hv (mem_Iio.2 h))
  have hvis' : ti ∈ (e x).I ∨ tj ∈ (e x).I := by
    rcases hvis with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl (huniq s _ hs).1
    · exact Or.inr (huniq s _ hs).1
  constructor
  · intro hlt
    have hi : ti ∈ (e x).I := by
      rcases hvis' with h | h
      · exact h
      · by_contra hc
        exact lt_asymm hlt (hdown _ _ h hc)
    refine ⟨(e x).A ti, hvisit _ hi, fun t ht htj' => ?_⟩
    obtain ⟨hj1, rfl⟩ := huniq t _ htj'
    exact absurd ((hmono.le_iff_le hj1 hi).1 ht) (not_le.2 hlt)
  · rintro ⟨s, hs, hno⟩
    obtain ⟨hi, rfl⟩ := huniq s _ hs
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) hne
    by_cases hj : tj ∈ (e x).I
    · exact hno _ ((hmono.le_iff_le hj hi).2 h.le) (hvisit _ hj)
    · exact lt_asymm h (hdown _ _ hi hj)

end IGBlueprint.Lib.N35_1
