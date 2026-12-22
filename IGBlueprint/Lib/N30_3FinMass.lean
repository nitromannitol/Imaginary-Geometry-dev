import IGBlueprint.Lib.N30_3FinPre
import IGBlueprint.Lib.N30_2Ker

/-!
# Node 30.3: a translation identity in the kernel

`X` is the space of records, `C` a countable group. `K` is the law of `J : Ω → C` given the record
`Z`, `N` the mean of the field `φ` given both, and `g` its variance. `mass_tilt` reads an identity for
a translation of the field in terms of `K`, `N` and `g`; `mass_half` integrates a density.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint

variable {Ω X C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C]
  [MeasurableSingletonClass C] {P : Measure Ω} {Z : Ω → X} {J : Ω → C} {K : X → Measure C}

/-- The real exponential in `ℝ≥0∞`. -/
def ex (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp t)

theorem ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem ex_ne_zero (t : ℝ) : ex t ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

theorem ex_ne_top (t : ℝ) : ex t ≠ ⊤ := ENNReal.ofReal_ne_top

theorem ex_inj {s t : ℝ} (h : ex s = ex t) : s = t :=
  Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 h)

theorem measurable_ex : Measurable ex := ENNReal.measurable_ofReal.comp Real.measurable_exp

theorem dis (h : Given P Z J K) (hK : Measurable K) (k : C) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in {x | J x = k}, f (Z x) ∂P = ∫⁻ x, K (Z x) {k} * f (Z x) ∂P := by
  obtain ⟨hZ, hJ, -, -, hg⟩ := h
  have hKk : Measurable fun z => K z {k} :=
    (Measure.measurable_coe (measurableSet_singleton k)).comp hK
  have hE : NullMeasurableSet {x | J x = k} P := hJ.nullMeasurableSet_preimage (measurableSet_singleton k)
  have key : (P.restrict {x | J x = k}).map Z = (P.map Z).withDensity fun z => K z {k} := by
    ext A hA
    rw [Measure.map_apply_of_aemeasurable hZ.restrict hA, withDensity_apply _ hA,
      ← lintegral_indicator hA, lintegral_map' (hKk.indicator hA).aemeasurable hZ,
      Measure.restrict_apply₀ ((hZ.nullMeasurableSet_preimage hA).mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)),
      ]
    refine (hg A {k} hA (measurableSet_singleton k)).trans ?_
    rw [← lintegral_indicator₀ (hZ.nullMeasurableSet_preimage hA)]
    rfl
  calc ∫⁻ x in {x | J x = k}, f (Z x) ∂P = ∫⁻ z, f z ∂(P.restrict {x | J x = k}).map Z :=
        (lintegral_map' hf.aemeasurable hZ.restrict).symm
    _ = ∫⁻ z, K z {k} * f z ∂P.map Z := by
        rw [key, lintegral_withDensity_eq_lintegral_mul _ hKk hf]; rfl
    _ = _ := lintegral_map' (hKk.mul hf).aemeasurable hZ

/-- **Disintegration over a countable vector.** -/
theorem dis' [Countable C] (h : Given P Z J K) (hK : Measurable K) {F : X → C → ℝ≥0∞}
    (hF : ∀ k, Measurable fun z => F z k) :
    ∫⁻ x, F (Z x) (J x) ∂P = ∫⁻ x, ∑' k, K (Z x) {k} * F (Z x) k ∂P := by
  have hZ := h.1
  have hJ := h.2.1
  have hE : ∀ k, NullMeasurableSet {x | J x = k} P := fun k =>
    hJ.nullMeasurableSet_preimage (measurableSet_singleton k)
  have hKk : ∀ k, Measurable fun z => K z {k} := fun k =>
    (Measure.measurable_coe (measurableSet_singleton k)).comp hK
  refine Eq.trans ?_ (lintegral_tsum fun k => ((hKk k).mul (hF k)).comp_aemeasurable hZ).symm
  have hU : (⋃ k, {x | J x = k}) = univ := iUnion_eq_univ_iff.2 fun x => ⟨J x, rfl⟩
  have e0 : ∫⁻ x, F (Z x) (J x) ∂P = ∫⁻ x in ⋃ k, {x | J x = k}, F (Z x) (J x) ∂P := by
    rw [hU, setLIntegral_univ]
  rw [e0, lintegral_iUnion₀ hE fun a b hab =>
    (disjoint_left.2 fun x hx hy => hab (hx.symm.trans hy)).aedisjoint]
  refine tsum_congr fun k => Eq.trans ?_ (dis h hK k (hF k))
  refine lintegral_congr_ae ((ae_restrict_mem₀ (hE k)).mono fun x hx => ?_)
  show F (Z x) (J x) = F (Z x) k
  rw [show J x = k from hx]

variable [AddCommGroup C] [Countable C] {U : Window} {φ : Ω → Fld U} {N : X → C → Fld U}
  {g : X → Test U → ℝ}

/-- The Laplace transform of the field, weighted with a function of the record and the vector. -/
def Lap (P : Measure Ω) (Z : Ω → X) (J : Ω → C) (φ : Ω → Fld U) (N : X → C → Fld U)
    (g : X → Test U → ℝ) : Prop :=
  ∀ (θ : Test U) (F : X → C → ℝ≥0∞), (∀ k, Measurable fun z => F z k) →
    ∫⁻ x, F (Z x) (J x) * ex (φ x θ) ∂P =
      ∫⁻ x, F (Z x) (J x) * ex (N (Z x) (J x) θ + g (Z x) θ / 2) ∂P

omit [AddCommGroup C] in
theorem lap_dis (h : Given P Z J K) (hK : Measurable K) (hL : Lap P Z J φ N g)
    (hN : ∀ k, Measurable fun z => N z k) (hg : ∀ θ, Measurable fun z => g z θ) (θ : Test U)
    {F : X → C → ℝ≥0∞} (hF : ∀ k, Measurable fun z => F z k) :
    ∫⁻ x, F (Z x) (J x) * ex (φ x θ) ∂P =
      ∫⁻ x, ∑' k, K (Z x) {k} * (F (Z x) k * ex (N (Z x) k θ + g (Z x) θ / 2)) ∂P := by
  rw [hL θ F hF]
  exact dis' h hK fun k => (hF k).mul (measurable_ex.comp
    (((N30_2Ker.measurable_eval_fld θ).comp (hN k)).add ((hg θ).div_const 2)))

/-- **A translation identity in the kernel.** -/
theorem mass_tilt [IsFiniteMeasure P] (h : Given P Z J K) (hK : Measurable K) (hL : Lap P Z J φ N g)
    (hN : ∀ k, Measurable fun z => N z k) (hg : ∀ θ, Measurable fun z => g z θ)
    {H : Set X} (hH : MeasurableSet H) {ch : X → C} (hch : Measurable ch) (ψ : Test U) (s c : ℝ)
    (V : Test U → ℝ)
    (hS : ∀ (χ : Test U) (F : X → C → ℝ≥0∞), (∀ k, Measurable fun z => F z k) →
      ∫⁻ x, H.indicator 1 (Z x) * (F (Z x) (J x) * ex (φ x χ)) ∂P =
        ∫⁻ x, H.indicator 1 (Z x) * (ex (s * φ x ψ + c) *
          (F (Z x) (J x + ch (Z x)) * ex (φ x χ + V χ))) ∂P) (χ : Test U) :
    ∀ᵐ x ∂P, Z x ∈ H → ∀ k, K (Z x) {k + ch (Z x)} * ex (N (Z x) (k + ch (Z x)) χ + g (Z x) χ / 2) =
      K (Z x) {k} * ex (c + V χ + (N (Z x) k (χ + s • ψ) + g (Z x) (χ + s • ψ) / 2)) := by
  have hKk : ∀ k, Measurable fun z => K z {k} := fun k =>
    (Measure.measurable_coe (measurableSet_singleton k)).comp hK
  have hKch : ∀ k, Measurable fun z => K z {k - ch z} := fun k => by
    have h1 : Measurable fun q : X × C => K q.1 {q.2} :=
      measurable_from_prod_countable_left fun a => hKk a
    exact h1.comp (measurable_id.prodMk ((measurable_of_countable fun a : C => k - a).comp hch))
  have hNθ : ∀ (θ : Test U) k, Measurable fun z => N z k θ := fun θ k =>
    (N30_2Ker.measurable_eval_fld θ).comp (hN k)
  have hNch : ∀ (θ : Test U) k, Measurable fun z => N z (k - ch z) θ := fun θ k => by
    have h1 : Measurable fun q : X × C => N q.1 q.2 θ :=
      measurable_from_prod_countable_left fun a => hNθ θ a
    exact h1.comp (measurable_id.prodMk ((measurable_of_countable fun a : C => k - a).comp hch))
  have hZ := h.1
  let f₁ : C → X → ℝ≥0∞ := fun k z => H.indicator 1 z * (K z {k} * ex (N z k χ + g z χ / 2))
  let f₂ : C → X → ℝ≥0∞ := fun k z => H.indicator 1 z * (K z {k - ch z} *
    ex (c + V χ + (N z (k - ch z) (χ + s • ψ) + g z (χ + s • ψ) / 2)))
  have hi : Measurable (H.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hH
  have hf₁ : ∀ k, Measurable (f₁ k) := fun k => hi.mul ((hKk k).mul (measurable_ex.comp
    ((hNθ χ k).add ((hg χ).div_const 2))))
  have hf₂ : ∀ k, Measurable (f₂ k) := fun k => hi.mul ((hKch k).mul (measurable_ex.comp
    (measurable_const.add ((hNch _ k).add ((hg _).div_const 2)))))
  have hsingle : ∀ (k : C) (a : C → ℝ≥0∞) , ∑' j, a j * (if j = k then 1 else 0) = a k := fun k a => by
    rw [tsum_eq_single k fun j hj => by rw [ite_eq_right hj, mul_zero], ite_eq_left rfl, mul_one]
  have key : ∀ k, f₁ k =ᵐ[P.map Z] f₂ k := fun k => by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hf₁ k) (hf₂ k) fun B hB _ => ?_
    have hiB : Measurable (B.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hB
    let F : X → C → ℝ≥0∞ := fun z j => B.indicator 1 z * if j = k then 1 else 0
    have hF : ∀ j, Measurable fun z => F z j := fun j => hiB.mul measurable_const
    have e1 : ∀ {f : X → ℝ≥0∞}, Measurable f → ∫⁻ z in B, f z ∂P.map Z =
        ∫⁻ x, B.indicator 1 (Z x) * f (Z x) ∂P := fun {f} hf => by
      rw [← lintegral_indicator hB, lintegral_map' (hf.indicator hB).aemeasurable hZ]
      refine lintegral_congr fun x => ?_
      by_cases hx : Z x ∈ B <;> simp [hx]
    rw [e1 (hf₁ k), e1 (hf₂ k)]
    have e2 := lap_dis h hK hL hN hg χ (F := fun z j => H.indicator 1 z * F z j)
      fun j => hi.mul (hF j)
    have e3 := lap_dis h hK hL hN hg (χ + s • ψ)
      (F := fun z j => H.indicator 1 z * (ex (c + V χ) * F z (j + ch z))) fun j => by
        refine hi.mul (measurable_const.mul (hiB.mul ?_))
        exact (measurable_of_countable fun a : C => if j + a = k then (1 : ℝ≥0∞) else 0).comp hch
    calc ∫⁻ x, B.indicator 1 (Z x) * f₁ k (Z x) ∂P
        = ∫⁻ x, H.indicator 1 (Z x) * F (Z x) (J x) * ex (φ x χ) ∂P := by
          rw [e2]
          refine lintegral_congr fun x => ?_
          rw [← hsingle k fun j => B.indicator 1 (Z x) * f₁ j (Z x)]
          refine tsum_congr fun j => ?_
          show _ * (_ * (_ * _)) * _ = _ * (_ * (_ * _) * _)
          ring
      _ = ∫⁻ x, H.indicator 1 (Z x) * (ex (s * φ x ψ + c) *
          (F (Z x) (J x + ch (Z x)) * ex (φ x χ + V χ))) ∂P := by
          rw [← hS χ F hF]
          exact lintegral_congr fun x => mul_assoc _ _ _
      _ = ∫⁻ x, H.indicator 1 (Z x) * (ex (c + V χ) * F (Z x) (J x + ch (Z x))) *
            ex (φ x (χ + s • ψ)) ∂P := by
          refine lintegral_congr fun x => ?_
          have e4 : φ x (χ + s • ψ) = φ x χ + s * φ x ψ := by rw [map_add, map_smul]; rfl
          have e5 : ex (s * φ x ψ + c) * ex (φ x χ + V χ) = ex (c + V χ) * ex (φ x (χ + s • ψ)) := by
            rw [← ex_add, ← ex_add, e4]; congr 1; ring
          calc _ = H.indicator 1 (Z x) * F (Z x) (J x + ch (Z x)) *
                (ex (s * φ x ψ + c) * ex (φ x χ + V χ)) := by ring
            _ = _ := by rw [e5]; ring
      _ = ∫⁻ x, B.indicator 1 (Z x) * f₂ k (Z x) ∂P := by
          rw [e3]
          refine lintegral_congr fun x => ?_
          rw [← hsingle (k - ch (Z x)) fun j => B.indicator 1 (Z x) * (H.indicator 1 (Z x) *
            (K (Z x) {j} * ex (c + V χ + (N (Z x) j (χ + s • ψ) + g (Z x) (χ + s • ψ) / 2))))]
          refine tsum_congr fun j => ?_
          have e6 : (if j + ch (Z x) = k then (1 : ℝ≥0∞) else 0) = if j = k - ch (Z x) then 1 else 0 := by
            simp only [eq_sub_iff_add_eq]
          show K (Z x) {j} * (_ * (_ * (_ * if j + ch (Z x) = k then (1 : ℝ≥0∞) else 0)) * _) = _
          rw [e6, ex_add (c + V χ)]
          ring
  filter_upwards [ae_of_ae_map hZ (ae_all_iff.2 key)] with x hx hxH k
  have h1 := hx (k + ch (Z x))
  simp only [f₁, f₂, indicator_of_mem hxH, Pi.one_apply, one_mul, add_sub_cancel_right] at h1
  exact h1

omit [AddCommGroup C] in
/-- **A density in the kernel.** -/
theorem mass_half (h : Given P Z J K) (hK : Measurable K) (hL : Lap P Z J φ N g)
    (hN : ∀ k, Measurable fun z => N z k) (hg : ∀ θ, Measurable fun z => g z θ)
    {H : Set X} (hH : MeasurableSet H) (θ : Test U) (c : ℝ) (k : C) :
    ∫⁻ x in Z ⁻¹' H ∩ {x | J x = k}, ex (φ x θ + c) ∂P =
      ∫⁻ x in Z ⁻¹' H, K (Z x) {k} * ex (N (Z x) k θ + g (Z x) θ / 2 + c) ∂P := by
  have hZ := h.1
  have hi : Measurable (H.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hH
  have e2 := lap_dis h hK hL hN hg θ
    (F := fun z j => H.indicator 1 z * (ex c * if j = k then 1 else 0)) fun j => hi.mul measurable_const
  have hE : NullMeasurableSet {x | J x = k} P :=
    h.2.1.nullMeasurableSet_preimage (measurableSet_singleton k)
  have hHn := hZ.nullMeasurableSet_preimage hH
  rw [← lintegral_indicator₀ (hHn.inter hE), ← lintegral_indicator₀ hHn]
  refine Eq.trans (lintegral_congr fun x => ?_) (e2.trans (lintegral_congr fun x => ?_))
  · by_cases h1 : Z x ∈ H
    · by_cases h2 : J x = k
      · rw [indicator_of_mem (show x ∈ Z ⁻¹' H ∩ {x | J x = k} from ⟨h1, h2⟩)]
        simp [h1, h2, ex_add, mul_comm]
      · rw [indicator_of_notMem fun h3 => h2 h3.2]
        simp [h2]
    · rw [indicator_of_notMem fun h3 => h1 h3.1]
      simp [h1]
  · rw [tsum_eq_single k fun j hj => by rw [ite_eq_right hj]; simp]
    by_cases h1 : Z x ∈ H
    · rw [indicator_of_mem (show x ∈ Z ⁻¹' H from h1)]
      simp [h1, ex_add, mul_comm, mul_left_comm]
    · rw [indicator_of_notMem (show x ∉ Z ⁻¹' H from h1)]
      simp [h1]

end IGBlueprint.Lib.N30_3Fin
