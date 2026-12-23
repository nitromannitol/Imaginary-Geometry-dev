import IGBlueprint.Lib.N27_3K7Side

/-!
# Node 27.3, piece K7: two rays at a common tip in one fibre

`fibre_eq`: for almost every sample of the field given the two pasts, the readings of the field at the two rays
are the codes of one curve; so they agree after the two translations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_1Fin (phys kcap inest lch Logs Clear hat closure_kcap kcap_region)
open IGBlueprint.Lib.N25_6Fin (tm)

/-- The statement of the reader at one ray. -/
def Reads (k : ℝ) (V A : Window) (e : PlaneRay) (τ : ℝ) (D' D : Set ℂ) (Φ : (Ix → ℝ) → Cd) : Prop :=
  ∀ (o : Opening) (N : Nest), Seat V e τ (Seed.flow k 0 0).ρ o N →
    D' \ e.trace τ ⊆ phys (e.trace τ) o '' points N.inner.inside → ∀ (W : Window), points W = D \ e.trace τ →
    ∀ (B : Launch) (fi : ℂ → ℂ), B.valid N → o.model.matchesOn N k B → DifferentiableOn ℂ fi (points W) →
    MapsTo fi (points W) (points N.middle.inside) → (∀ z ∈ points W, phys (e.trace τ) o (fi z) = z) →
    ∀ᵐ w ∂paired k B.word, ccod (phys (e.trace τ) o) (e.η τ) D' (B.segment N w.1) =
      Φ (rd A W (pullAdd W fi (fun z => -tm (Seed.flow k 0 0) e τ o N (fi z)) (B.localField N k w.2)))

theorem meas_ne {X : Type*} [MeasurableSpace X] {f g : X → Cd} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x ≠ g x} := by
  have : {x | f x ≠ g x} = ⋃ b : ℚ × ℚ × ℚ, ({x | f x b} ∩ {x | g x b}ᶜ ∪ {x | f x b}ᶜ ∩ {x | g x b}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_union, mem_inter_iff, mem_compl_iff]
    rw [ne_eq, funext_iff, not_forall]
    refine exists_congr fun b => ?_
    rw [eq_iff_iff]; tauto
  rw [this]
  have key : ∀ {h : X → Cd}, Measurable h → ∀ b, MeasurableSet {x | h x b} := fun hh b =>
    measurableSet_setOfPred.2 (measurable_pi_iff.1 hh b)
  exact .iUnion fun b => ((key hf b).inter (key hg b).compl).union ((key hf b).compl.inter (key hg b))

theorem fibre_eq {k : ℝ} (hk : flowing k) {V A W : Fin 2 → Window} {e : Fin 2 → PlaneRay} {τ T : Fin 2 → ℝ}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {C : GateChart} {o : Fin 2 → Opening} {c : Fin 2 → ℝ}
    {G k₀ : Fin 2 → ℂ → ℂ} {δ : Fin 2 → ℝ} {ℓ₁ ℓ₂ ℓ₃ : Fin 2 → ℂ → ℂ} {m : Fin 2 → ℤ}
    (S : ∀ i, Spot k (V i) (e i) (τ i) (T i) (z i) C 0 (o i) (c i) (G i) (k₀ i) (δ i) (ℓ₁ i) (ℓ₂ i) (ℓ₃ i) (m i))
    (dC : DifferentiableOn ℂ C.map H) (iC : InjOn C.map H) (hL : Lift H C.map C.arg) (hne : C.map '' H ≠ univ)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : ∀ i, d < δ i) {D' D : Set ℂ} (hD' : IsOpen D')
    {Φ : Fin 2 → (Ix → ℝ) → Cd} (hΦ : ∀ i, Measurable (Φ i))
    (hR : ∀ i, Reads k (V i) (A i) (e i) (τ i) ((· + z i) ⁻¹' D') ((· + z i) ⁻¹' D) (Φ i))
    (h1 : ∀ i, ∀ w ∈ closure D', w - z i ∉ (e i).trace (τ i) → w ∈ C.map '' kcap a (d / 4))
    (htip : (e 0).η (τ 0) + z 0 = (e 1).η (τ 1) + z 1) (hη : (e 0).η (τ 0) + z 0 ∈ D')
    (hW : ∀ i, points (W i) = (· + z i) ⁻¹' D \ (e i).trace (τ i))
    (h2 : ∀ i, ∀ w ∈ D, w - z i ∉ (e i).trace (τ i) → w ∈ C.map '' kcap (a + 1) (d / 3))
    {B : Window} (hB : Greenian B) {g : ℂ → ℝ} (hg : Harmonic (points B) g) (hCB : MapsTo C.map H (points B))
    {δ' : ℝ} (hδ' : 0 < δ') (hδ1 : δ' ≤ 1) (hdd : d ≤ δ')
    (hp : ∀ t : ℝ, |t| < δ' → ∀ L ⊆ points B, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), C.map u ∉ L) {c₀ : ℝ}
    (hc : ∀ i, c₀ = -θ i * chi k + m i * period k)
    (hm : ∀ t : ℝ, |t| < δ' →
      Tendsto (fun u => g (C.map u) - chi k * C.arg u - heights k c₀ 0 u) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∀ᵐ f ∂gffLaw B g,
      sft (z 0) (Φ 0 (rd (A 0) (W 0) (pullAdd (W 0) (fun v => v + z 0) (fun _ => θ 0 * chi k) f))) =
        sft (z 1) (Φ 1 (rd (A 1) (W 1) (pullAdd (W 1) (fun v => v + z 1) (fun _ => θ 1 * chi k) f))) := by
  set r : ℝ := 7 * δ' / 8 with hr
  have hr0 : 0 < r := by positivity
  -- the window of the corridor
  obtain ⟨n, hn⟩ : ∃ n, closure (kcap (a + 3) (3 * d / 4)) ∩ H ⊆ N27_3K3.Rg 0 r n := by
    refine N27_3K3.exhaust hr0 (kcap_region (by linarith) (by linarith)).cpt fun w hw => ?_
    rw [closure_kcap (by linarith) (by linarith)] at hw
    rcases eq_or_lt_of_le hw.1 with h | h
    · refine Or.inr ⟨w.re, by apply Complex.ext <;> simp [← h], Or.inl ?_⟩
      have h3 := hw.2
      rw [← h] at h3
      have h4 : |w.re| ≤ 3 * d / 4 := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
      linarith
    · exact Or.inl h
  have hcapO : ∀ {a' d' : ℝ}, 0 < d' → a' ≤ a + 3 → d' ≤ 3 * d / 4 → kcap a' d' ⊆ points (Obs r n) :=
    fun hd' h3 h4 u hu => by
      rw [points_Obs]
      exact hn ⟨subset_closure (kcap_le h3 hd'.le h4 hu), hu.1⟩
  have hoC : ∀ {s : Set ℂ}, IsOpen s → s ⊆ H → IsOpen (C.map '' s) := fun hs hsH =>
    SmallGammaGeodesics.CC.isOpen_image_conf hs (dC.mono hsH) (iC.mono hsH)
  let Y : Window := ⟨C.map '' H, hoC QuantumZipper.isOpen_H subset_rfl⟩
  let Y' : Window := ⟨C.map '' points (Obs r n), hoC (Obs r n).isOpen (Obs_H r n)⟩
  have hYt : Y ≠ ⊤ := fun h => hne (by
    have : points Y = points ⊤ := by rw [h]
    exact this)
  have hYB : Y ≤ B := by rintro _ ⟨u, hu, rfl⟩; exact hCB hu
  have hY'B : Y' ≤ B := by rintro _ ⟨u, hu, rfl⟩; exact hCB (Obs_H r n hu)
  have hY'Y : Y' ≤ Y := image_mono (Obs_H r n)
  have hWY : ∀ i, MapsTo (fun v => v + z i) (points (W i)) (points Y') := fun i v hv => by
    rw [hW] at hv
    exact image_mono (hcapO (by positivity) (by linarith) (by linarith)) (h2 i _ hv.1 (by simpa using hv.2))
  have hres : ∀ i, ∀ (X : Window), Y' ≤ X → ∀ f : Fld X,
      pullAdd (W i) (fun v => v + z i) (fun _ => θ i * chi k) (restrictField Y' f) =
        pullAdd (W i) (fun v => v + z i) (fun _ => θ i * chi k) f := fun i X hX f =>
    N25_6Fin.pullAdd_restr (by fun_prop) (add_left_injective _).injOn (hWY i) hX continuousOn_const f
  let R : Fin 2 → Fld Y' → Cd := fun i y =>
    sft (z i) (Φ i (rd (A i) (W i) (pullAdd (W i) (fun v => v + z i) (fun _ => θ i * chi k) y)))
  have hRm : ∀ i, Measurable (R i) := fun i => (measurable_sft _).comp ((hΦ i).comp ((measurable_rd _ _).comp
    (meas_pull (by fun_prop) (add_left_injective _).injOn (hWY i) continuousOn_const)))
  -- the two rays
  have hside : ∀ i, ∀ᵐ w ∂paired k (farWord 1), ∀ y : Fld Y,
      coordField (Obs r n) C.map C.arg (chi k) y = restrictField (Obs r n) (mv hWin c₀ w.2) →
      sft (z i) (cod (fun u => if u ≤ 0 then (e i).η (τ i) else C.map (value (w.1.run u)) - z i) 0
        ((· + z i) ⁻¹' D')) = R i (restrictField Y' y) := by
    intro i
    have hh := side hk (S i) ha hd (hdδ i) (hdd.trans hδ1) (hD'.preimage (by fun_prop)) (hR i) (fun w hw => ?_)
      ?_ (hW i) (fun w hw => ?_) (Y := Y) (Ob := Obs r n) rfl hYt (Obs_H r n) dC iC hL
      (fun v hv => by rw [points_Obs]; exact hn hv) (hc i)
    · filter_upwards [hh] with w hw y hy
      show _ = sft (z i) (Φ i (rd (A i) (W i) (pullAdd (W i) _ _ (restrictField Y' y))))
      rw [hres i Y hY'Y y, hw y hy]
    · have h3 : w + z i ∈ closure D' := by
        have h4 : closure ((· + z i) ⁻¹' D') ⊆ (· + z i) ⁻¹' closure D' :=
          Continuous.closure_preimage_subset (by fun_prop) _
        exact h4 hw.1
      obtain ⟨u, hu, he⟩ := h1 i _ h3 (by simpa using hw.2)
      refine ⟨u, hu, ?_⟩
      beta_reduce
      rw [(S i).fit.eq u hu.1, Complex.ofReal_zero, add_zero, he, add_sub_cancel_right]
    · show (e i).η (τ i) + z i ∈ D'
      fin_cases i
      · exact hη
      · show (e 1).η (τ 1) + z 1 ∈ D'
        rw [← htip]; exact hη
    · rw [hW] at hw
      obtain ⟨u, hu, he⟩ := h2 i _ hw.1 (by simpa using hw.2)
      refine ⟨u, hu, ?_⟩
      beta_reduce
      rw [(S i).fit.eq u hu.1, Complex.ofReal_zero, add_zero, he, add_sub_cancel_right]
  have hcode : ∀ (i) (w : Curve), sft (z i) (cod (fun u => if u ≤ 0 then (e i).η (τ i) else C.map (value (w.run u)) - z i) 0
      ((· + z i) ⁻¹' D')) = cod (fun u => if u ≤ 0 then (e 0).η (τ 0) + z 0 else C.map (value (w.run u))) 0 D' := by
    intro i w
    rw [← cod_move]
    congr 1
    funext u
    by_cases hu : u ≤ 0
    · simp only [hu, ite_true]
      fin_cases i
      · rfl
      · exact htip.symm
    · simp only [hu, ite_false, sub_add_cancel]
  have hbad := transfer hk (Y := Y) (Y' := Y') (n := n) hB hg dC iC hL hr0 (show r < δ' by rw [hr]; linarith) hδ1 hp hm
    rfl hYB rfl (meas_ne (hRm 0) (hRm 1)) (by
      filter_upwards [hside 0, hside 1] with w a0 a1 y hy
      show ¬ (R 0 _ ≠ R 1 _)
      rw [not_not, ← a0 y hy, ← a1 y hy, hcode, hcode])
  filter_upwards [hbad] with f hf
  have h3 : R 0 (restrictField Y' f) = R 1 (restrictField Y' f) := not_not.1 hf
  simp only [R] at h3
  rwa [hres 0 B hY'B f, hres 1 B hY'B f] at h3

end IGBlueprint.Lib.N27_3K7
