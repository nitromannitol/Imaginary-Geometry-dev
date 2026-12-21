import IGBlueprint.Lib.N28_2RecruitReference
import IGBlueprint.Lib.N28_2DependentArray

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The countable array of full maximal helpers can be recruited on
one Markov extension. Every prescribed buffered observation reads
the same actual marked field and all marginal reference laws remain
absolutely continuous, including their full fields and ray codes. -/
theorem recruit_countably_many {X : Type*} [MeasurableSpace X]
    {p : Seed} (hp : p.good) (hk : p.q<4) {b : Background} (hb : b.fits p)
    (P : Measure X) [IsProbabilityMeasure P] (h : X→Fld b.U) (hh : Measurable h)
    (hLaw : P.map h=b.law)
    (V O : ℕ→Window) (l : ℕ→Sheet) (z : ℕ→ℂ) (β : ℕ→ℝ)
    (hData : ∀ n,Greenian (V n) ∧ V n≠⊤ ∧ IsConnected (points (V n)) ∧
      V n≤b.U ∧ insideCompactly (O n) (V n) ∧ (l n).«over» (V n) ∧ z n∈points (O n) ∧
      Greenian (around (V n) (z n)) ∧ around (V n) (z n)≠⊤ ∧ IsConnected (points (around (V n) (z n))))
    (B : (V : Window) → (w : ℂ) → ℝ → Set (MaxPair (around V w)))
    (hB : ∀ V w θ,w∈points V → Greenian V → IsConnected (points V) →
      ∀ᵐ y ∂maximal (.flow p.q 0 0) (around V w) (fun _ => θ*chi p.q), y∈B V w θ) :
    let W := fun n => around (V n) (z n)
    let μ := fun n => maximal (.flow p.q 0 0) (W n) (fun _ => β n*chi p.q)
    ∃ κ : Kernel X ((n : ℕ)→MaxPairCode (W n)), IsMarkovKernel κ ∧
      (P ⊗ₘ κ).map Prod.fst=P ∧
      (∀ n,(P ⊗ₘ κ).map (fun x => decodeMaxPair (x.2 n)) ≪ μ n) ∧
      ∀ᵐ x ∂P ⊗ₘ κ,∀ n,let y := decodeMaxPair (x.2 n);
        y∈B (V n) (z n) (β n) ∧
        moveField (O n) (-(z n)) (-(β n)*chi p.q) y.2=(l n).field (O n) p (h x.1) := by
  intro W μ
  have hEach (n : ℕ) : ∃ Q : Measure (X × MaxPair (W n)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst=P ∧ Q.map Prod.snd≪μ n ∧
      ∀ᵐ x ∂Q,x.2∈B (V n) (z n) (β n) ∧
        moveField (O n) (-(z n)) (-(β n)*chi p.q) x.2.2=(l n).field (O n) p (h x.1) := by
    obtain ⟨hV,hTop,hConn,hVU,hOV,hL,hz,hW,hWTop,hWConn⟩ := hData n
    exact recruit_reference_helper hp hk hb P h hh hLaw hV hTop hConn hVU hOV hL hz hW hWTop hWConn (β n) B hB
  choose Q hQ hQP hAC hEvent using hEach
  letI : ∀ n,IsProbabilityMeasure (Q n) := hQ
  let enc (n : ℕ) : X × MaxPair (W n) → X × MaxPairCode (W n) := Prod.map id encodeMaxPair
  let dec (n : ℕ) : X × MaxPairCode (W n) → X × MaxPair (W n) := Prod.map id decodeMaxPair
  have hEnc (n : ℕ) : Measurable (enc n) := measurable_id.prodMap (measurable_encodeMaxPair (W n))
  have hDec (n : ℕ) : Measurable (dec n) := measurable_id.prodMap (measurable_decodeMaxPair (W n))
  have hCar (n : ℕ) : ∀ᵐ x ∂Q n,dec n (enc n x)=x := by
    obtain ⟨_,_,_,_,hOV,_,hz,hW,hWT,hWC⟩ := hData n
    have h0 : (0:ℂ)∈points (W n) := by
      have hzV := hOV.2 (subset_closure hz)
      simpa only [sub_self] using (around_translate_bij (hData n).2.1 (z n)).2.mapsTo hzV
    have hRef := maximal_reference_law (ordinary_seed_calibration (⟨hp.1,hk⟩ : flowing p.q)).1
      (show properData (W n) (fun _ => β n*chi p.q) from
        ⟨hW,hWC,h0,hWT,fun _ _ => InnerProductSpace.harmonicAt_const _⟩)
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable ((hAC n).ae_le hRef.2.2)] with x hx
    exact Prod.ext rfl (decode_encodeMaxPair hx)
  let Q₀ (n : ℕ) := (Q n).map (enc n)
  haveI : ∀ n,IsProbabilityMeasure (Q₀ n) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hEnc n).aemeasurable).2 inferInstance
  have hQ₀P (n : ℕ) : (Q₀ n).map Prod.fst=P := by
    rw [show Q₀ n=(Q n).map (enc n) from rfl,Measure.map_map measurable_fst (hEnc n)]
    exact hQP n
  obtain ⟨κ,hκ,hκP,hκQ⟩ := glue_countable_extensions P Q₀ hQ₀P
  letI := hκ
  let R := P ⊗ₘ κ
  have hRead (n : ℕ) : R.map (fun x => (x.1,decodeMaxPair (x.2 n)))=Q n := by
    let π : X × ((i : ℕ)→MaxPairCode (W i)) → X × MaxPairCode (W n) := fun x => (x.1,x.2 n)
    have hπ : Measurable π := measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
    change R.map (dec n ∘ π)=Q n
    rw [← Measure.map_map (hDec n) hπ,hκQ n,show Q₀ n=(Q n).map (enc n) from rfl,
      Measure.map_map (hDec n) (hEnc n),Measure.map_congr (hCar n),Measure.map_id]
  refine ⟨κ,hκ,hκP,fun n => ?_,ae_all_iff.2 fun n => ?_⟩
  · have hm := measurable_fst.prodMk ((measurable_decodeMaxPair (W n)).comp
      ((measurable_pi_apply n).comp measurable_snd))
    rw [← show (Q n).map Prod.snd=R.map (fun x => decodeMaxPair (x.2 n)) from by
      rw [← hRead n,Measure.map_map measurable_snd hm];rfl]
    exact hAC n
  · have hm := measurable_fst.prodMk ((measurable_decodeMaxPair (W n)).comp
      ((measurable_pi_apply n).comp measurable_snd))
    exact ae_of_ae_map hm.aemeasurable ((hRead n).symm ▸ hEvent n)

end IGBlueprint.Lib.N28_2
