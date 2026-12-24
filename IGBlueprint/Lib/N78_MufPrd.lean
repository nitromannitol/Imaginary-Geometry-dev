import IGBlueprint.Lib.MathlibAll

/-!
# Independent chords: some of them kept, some of them drawn again

`T b` is a sequence of independent variables of laws `π n`, and `c b` has the law `L (S b)` given `S b`. What is kept is `S b` and a function `t` of the variables in `J`.
`rest_law`: given this, the variables in `I` (which does not meet `J`) and the variable `c`, put at the place `m₀`, are still independent, with the same laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Muf

variable {B V Y₁ Y₂ : Type} [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace Y₁] [MeasurableSpace Y₂]

theorem glue_prod (ρ π : ℕ → Measure V) [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsProbabilityMeasure (π i)] (J : Set ℕ) :
    ((Measure.infinitePi ρ).prod (Measure.infinitePi π)).map (fun q n => if n ∈ J then q.1 n else q.2 n) =
      Measure.infinitePi fun n => if n ∈ J then ρ n else π n := by
  have hm : Measurable fun (q : (ℕ → V) × (ℕ → V)) (n : ℕ) => if n ∈ J then q.1 n else q.2 n := measurable_pi_iff.2 fun n => by
    by_cases hn : n ∈ J
    · simp only [hn, ite_true]; exact (measurable_pi_apply n).comp measurable_fst
    · simp only [hn, ite_false]; exact (measurable_pi_apply n).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ => ht _)]
  have e : (fun (q : (ℕ → V) × (ℕ → V)) (n : ℕ) => if n ∈ J then q.1 n else q.2 n) ⁻¹' ((s : Set ℕ).pi t) =
      (((s.filter (· ∈ J) : Finset ℕ) : Set ℕ).pi t) ×ˢ (((s.filter (· ∉ J) : Finset ℕ) : Set ℕ).pi t) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun n hn => by have := h n hn.1; rwa [ite_eq_left hn.2] at this, fun n hn => by have := h n hn.1; rwa [ite_eq_right hn.2] at this⟩
    · rintro ⟨h1, h2⟩ n hn
      by_cases hJ : n ∈ J
      · rw [ite_eq_left hJ]; exact h1 n ⟨hn, hJ⟩
      · rw [ite_eq_right hJ]; exact h2 n ⟨hn, hJ⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun n _ => ht n, Measure.infinitePi_pi _ fun n _ => ht n,
    ← Finset.prod_filter_mul_prod_filter_not s (· ∈ J)]
  congr 1
  · exact Finset.prod_congr rfl fun n hn => by rw [ite_eq_left (Finset.mem_filter.1 hn).2]
  · exact Finset.prod_congr rfl fun n hn => by rw [ite_eq_right (Finset.mem_filter.1 hn).2]

/-- The variables which are drawn again. -/
def put (I : Set ℕ) (m₀ : ℕ) (d : V) (q : (ℕ → V) × V) (n : ℕ) : V := if n = m₀ then q.2 else if n ∈ I then q.1 n else d

theorem meas_keep (J : Set ℕ) (d : V) : Measurable fun (l : ℕ → V) (n : ℕ) => if n ∈ J then l n else d := measurable_pi_iff.2 fun n => by
  by_cases hn : n ∈ J
  · simp only [hn, ite_true]; exact measurable_pi_apply n
  · simp only [hn, ite_false]; exact measurable_const

theorem meas_put (I : Set ℕ) (m₀ : ℕ) (d : V) : Measurable (put I m₀ d) := measurable_pi_iff.2 fun n => by
  unfold put
  by_cases h1 : n = m₀
  · simp only [h1, ite_true]; exact measurable_snd
  · simp only [h1, ite_false]; exact (measurable_pi_iff.1 (meas_keep I d) n).comp measurable_fst

/-- Their law. -/
theorem put_law (π : ℕ → Measure V) [∀ i, IsProbabilityMeasure (π i)] (I : Set ℕ) (m₀ : ℕ) (d : V) (lam : Measure V) [IsProbabilityMeasure lam] :
    ((Measure.infinitePi π).prod lam).map (put I m₀ d) =
      Measure.infinitePi fun n => if n = m₀ then lam else if n ∈ I then π n else Measure.dirac d := by
  have h1 : (Measure.infinitePi π).map (fun (l : ℕ → V) (n : ℕ) => if n ∈ I then l n else d) =
      Measure.infinitePi fun n => if n ∈ I then π n else Measure.dirac d := by
    have a := Measure.infinitePi_map_pi π (f := fun n (v : V) => if n ∈ I then v else d) fun n => by
      by_cases hn : n ∈ I
      · simp only [hn, ite_true]; exact measurable_id
      · simp only [hn, ite_false]; exact measurable_const
    refine a.trans ?_
    congr 1
    funext n
    by_cases hn : n ∈ I
    · simp only [hn, ite_true]; exact Measure.map_id
    · simp only [hn, ite_false]; rw [Measure.map_const, measure_univ, one_smul]
  have h2 := glue_prod (fun _ => lam) (fun n => if n ∈ I then π n else Measure.dirac d) {m₀}
  have h3 : (Measure.infinitePi fun _ : ℕ => lam).map (fun l => l m₀) = lam := Measure.infinitePi_map_eval (fun _ : ℕ => lam) m₀
  simp only [mem_singleton_iff] at h2
  refine Eq.trans ?_ h2
  rw [← h1]
  conv_lhs => rw [← h3]
  have m1 : Measurable fun l : ℕ → V => l m₀ := measurable_pi_apply m₀
  have m2 := meas_keep I d
  have e1 := Measure.map_prod_map (Measure.infinitePi π) (Measure.infinitePi fun _ : ℕ => lam) measurable_id m1
  have e2 := Measure.map_prod_map (Measure.infinitePi fun _ : ℕ => lam) (Measure.infinitePi π) measurable_id m2
  rw [Measure.map_id] at e1 e2
  have m3 : Measurable fun (q : (ℕ → V) × (ℕ → V)) (n : ℕ) => if n = m₀ then q.1 n else q.2 n := measurable_pi_iff.2 fun n => by
    by_cases hn : n = m₀
    · simp only [hn, ite_true]; exact (measurable_pi_apply m₀).comp measurable_fst
    · simp only [hn, ite_false]; exact (measurable_pi_apply n).comp measurable_snd
  rw [e1, e2, Measure.map_map (meas_put I m₀ d) (measurable_id.prodMap m1), Measure.map_map m3 (measurable_id.prodMap m2), ← Measure.prod_swap,
    Measure.map_map ((meas_put I m₀ d).comp (measurable_id.prodMap m1)) measurable_swap]
  congr 1
  funext q n
  show (if n = m₀ then q.1 m₀ else if n ∈ I then q.2 n else d) = if n = m₀ then q.1 n else if n ∈ I then q.2 n else d
  by_cases hn : n = m₀
  · rw [ite_eq_left hn, ite_eq_left hn, hn]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- **The law of the rest**, given what is kept. -/
theorem rest_law {M : Measure B} [IsFiniteMeasure M] {S : B → Y₁} {T : B → ℕ → V} {c : B → V} {tl : B → Y₂} (hS : AEMeasurable S M) (hT : AEMeasurable T M)
    (hc : AEMeasurable c M) (π : ℕ → Measure V) [∀ i, IsProbabilityMeasure (π i)] (L : Kernel Y₁ V) [IsMarkovKernel L]
    (hj : ∀ Φ : Y₁ × (ℕ → V) × V → ℝ≥0∞, Measurable Φ →
      ∫⁻ b, Φ (S b, T b, c b) ∂M = ∫⁻ b, ∫⁻ l, ∫⁻ v, Φ (S b, l, v) ∂L (S b) ∂Measure.infinitePi π ∂M)
    {I J : Set ℕ} (hIJ : Disjoint I J) (m₀ : ℕ) (d : V) {t : (ℕ → V) → Y₂} (ht : Measurable t)
    (htl : ∀ᵐ b ∂M, tl b = t fun n => if n ∈ J then T b n else d) :
    ∃ Θ : Kernel (Y₁ × Y₂) (ℕ → V), IsMarkovKernel Θ ∧
      (∀ y, Θ y = Measure.infinitePi fun n => if n = m₀ then L y.1 else if n ∈ I then π n else Measure.dirac d) ∧
      M.map (fun b => ((S b, tl b), put I m₀ d (T b, c b))) = (M.map fun b => (S b, tl b)) ⊗ₘ Θ := by
  set Pi := Measure.infinitePi π with hPi
  have mk := meas_keep J d
  have mw := meas_put I m₀ d
  set Θ : Kernel (Y₁ × Y₂) (ℕ → V) := ((Kernel.const (Y₁ × Y₂) Pi) ×ₖ (L.comap Prod.fst measurable_fst)).map (put I m₀ d) with hΘ
  have hM : IsMarkovKernel Θ := Kernel.IsMarkovKernel.map _ mw
  have hΘa : ∀ y, Θ y = (Pi.prod (L y.1)).map (put I m₀ d) := fun y => by
    rw [hΘ, Kernel.map_apply _ mw, Kernel.prod_apply, Kernel.const_apply, Kernel.comap_apply]
  refine ⟨Θ, hM, fun y => by rw [hΘa, put_law], ?_⟩
  have htlm : AEMeasurable tl M := (((ht.comp mk).comp_aemeasurable hT).congr (htl.mono fun b hb => hb.symm))
  refine Measure.ext_of_lintegral _ fun Ψ hΨ => ?_
  set G : Y₁ × Y₂ → ℝ≥0∞ := fun y => ∫⁻ z, Ψ (y, z) ∂Θ y with hG
  have mG : Measurable G := hΨ.lintegral_kernel_prod_right'
  have eG : ∀ y, G y = ∫⁻ l, ∫⁻ v, Ψ (y, put I m₀ d (l, v)) ∂L y.1 ∂Pi := fun y => by
    rw [hG]
    show ∫⁻ z, Ψ (y, z) ∂Θ y = _
    rw [hΘa]
    exact (lintegral_map (f := fun z => Ψ (y, z)) (hΨ.comp measurable_prodMk_left) mw).trans
      (lintegral_prod (fun q => Ψ (y, put I m₀ d q)) ((hΨ.comp measurable_prodMk_left).comp mw).aemeasurable)
  have mL : Measurable fun q : Y₁ × (ℕ → V) => ((q.1, t fun n => if n ∈ J then q.2 n else d) : Y₁ × Y₂) :=
    measurable_fst.prodMk ((ht.comp mk).comp measurable_snd)
  have m1 : Measurable fun q : Y₁ × (ℕ → V) × V => Ψ ((q.1, t fun n => if n ∈ J then q.2.1 n else d), put I m₀ d q.2) :=
    hΨ.comp ((mL.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (mw.comp measurable_snd))
  have m2 : Measurable fun q : Y₁ × (ℕ → V) × V => G (q.1, t fun n => if n ∈ J then q.2.1 n else d) :=
    mG.comp (mL.comp (measurable_fst.prodMk measurable_snd.fst))
  have mW : AEMeasurable (fun b => put I m₀ d (T b, c b)) M := mw.comp_aemeasurable (hT.prodMk hc)
  rw [lintegral_map' hΨ.aemeasurable ((hS.prodMk htlm).prodMk mW), Measure.lintegral_compProd hΨ]
  refine Eq.trans ?_ (lintegral_map' mG.aemeasurable (hS.prodMk htlm)).symm
  have a1 : ∫⁻ b, Ψ ((S b, tl b), put I m₀ d (T b, c b)) ∂M = ∫⁻ b, Ψ ((S b, t fun n => if n ∈ J then T b n else d), put I m₀ d (T b, c b)) ∂M :=
    lintegral_congr_ae (htl.mono fun b hb => by simp only [hb])
  have a2 : ∫⁻ b, G (S b, tl b) ∂M = ∫⁻ b, G (S b, t fun n => if n ∈ J then T b n else d) ∂M :=
    lintegral_congr_ae (htl.mono fun b hb => by simp only [hb])
  rw [a1, a2]
  refine (hj _ m1).trans (Eq.trans (lintegral_congr fun b => ?_) (hj _ m2).symm)
  -- the kept variables and the others are independent
  set s := S b with hs
  have m3 : Measurable fun l : ℕ → V => ∫⁻ v, Ψ ((s, t fun n => if n ∈ J then l n else d), put I m₀ d (l, v)) ∂L s :=
    ((m1.comp (measurable_const.prodMk measurable_id) : Measurable fun q : (ℕ → V) × V =>
      Ψ ((s, t fun n => if n ∈ J then q.1 n else d), put I m₀ d q))).lintegral_prod_right'
  have hgl := glue_prod π π J
  simp only [ite_self] at hgl
  have mgl : Measurable fun (q : (ℕ → V) × (ℕ → V)) (n : ℕ) => if n ∈ J then q.1 n else q.2 n := measurable_pi_iff.2 fun n => by
    by_cases hn : n ∈ J
    · simp only [hn, ite_true]; exact (measurable_pi_apply n).comp measurable_fst
    · simp only [hn, ite_false]; exact (measurable_pi_apply n).comp measurable_snd
  show ∫⁻ l, ∫⁻ v, Ψ ((s, t fun n => if n ∈ J then l n else d), put I m₀ d (l, v)) ∂L s ∂Pi = ∫⁻ l, ∫⁻ _, G (s, t fun n => if n ∈ J then l n else d) ∂L s ∂Pi
  conv_lhs => rw [hPi, ← hgl]
  rw [lintegral_map m3 mgl]
  refine (lintegral_prod _ (m3.comp mgl).aemeasurable).trans (lintegral_congr fun l => ?_)
  show ∫⁻ l' : ℕ → V, ∫⁻ v, Ψ ((s, t fun n => if n ∈ J then (if n ∈ J then l n else l' n) else d), put I m₀ d (fun n => if n ∈ J then l n else l' n, v)) ∂L s
    ∂Measure.infinitePi π = _
  rw [lintegral_const, measure_univ, mul_one, eG]
  refine lintegral_congr fun l' => lintegral_congr fun v => ?_
  have e1 : (fun n => if n ∈ J then (if n ∈ J then l n else l' n) else d) = fun n => if n ∈ J then l n else d := by
    funext n
    by_cases hn : n ∈ J
    · simp only [hn, ite_true]
    · simp only [hn, ite_false]
  have e2 : put I m₀ d ((fun n => if n ∈ J then l n else l' n), v) = put I m₀ d (l', v) := by
    funext n
    unfold put
    by_cases hn : n ∈ I
    · have : n ∉ J := disjoint_left.1 hIJ hn
      simp only [this, ite_false]
    · simp only [hn, ite_false]
  simp only [e1, e2]

end IGBlueprint.Lib.N78_Muf
