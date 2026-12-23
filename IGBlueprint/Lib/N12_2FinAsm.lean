import IGBlueprint.Lib.N12_2FinDefs
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 12.2: the assembly

`goal_of`: the theorem from 11.4 and the steps of `N12_2FinDefs`.

`abs_of`: the exchanged law of an update is absolutely continuous (`NullStep`, with neighbourhoods of a closed null set).
`eq_of`: it is the same law (`SymStep`, `LocStep`). `given_of`: the conditional law of the input given the walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ} {p : Profile}

/-! ### The conditional law from the symmetry -/

/-- A kernel which reads the second variable only is measurable for the law of this variable. -/
theorem aem_snd {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    [MeasurableSpace Z] {L : Measure (X × Y)} [IsFiniteMeasure L] {K : Y → Measure Z}
    (h : AEMeasurable (fun z : X × Y => K z.2) L) : AEMeasurable K (L.map Prod.snd) := by
  set L' : Measure (Y × X) := L.map Prod.swap with hL'
  have hf : IsFiniteMeasure L' := by rw [hL']; infer_instance
  have e1 : L'.fst = L.map Prod.snd := by
    rw [hL', Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have h1 : AEMeasurable (fun z : Y × X => K z.1) L' := by
    have h2 : L = L'.map Prod.swap := by
      rw [hL', Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
    rw [h2] at h
    exact h.comp_measurable measurable_swap
  have h3 : ∀ᵐ z ∂(L'.fst ⊗ₘ L'.condKernel), K z.1 = h1.mk _ z := by
    rw [L'.disintegrate L'.condKernel]; exact h1.ae_eq_mk
  rw [← e1]
  refine ⟨fun y => (L'.condKernel y).bind fun x => h1.mk _ (y, x), ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h4 : ∀ y, ((L'.condKernel y).bind fun x => h1.mk _ (y, x)) B = ∫⁻ x, h1.mk _ (y, x) B ∂L'.condKernel y := fun y =>
      Measure.bind_apply hB (h1.measurable_mk.comp measurable_prodMk_left).aemeasurable
    simp only [h4]
    exact ((Measure.measurable_coe hB).comp h1.measurable_mk).lintegral_kernel_prod_right'
  · filter_upwards [Measure.ae_ae_of_ae_compProd h3] with y hy
    ext B hB
    have h5 : ((L'.condKernel y).bind fun x => h1.mk _ (y, x)) B = ∫⁻ x, h1.mk _ (y, x) B ∂L'.condKernel y :=
      Measure.bind_apply hB (h1.measurable_mk.comp measurable_prodMk_left).aemeasurable
    refine Eq.trans ?_ h5.symm
    rw [lintegral_congr_ae (g := fun _ => K y B) (hy.mono fun x hx => by simp only [← hx])]
    simp

theorem measurable_swapU : Measurable Update.swap :=
  (measurable_snd.comp measurable_snd).prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_fst)

theorem swap_swap (u : Update) : u.swap.swap = u := rfl

theorem given_of {ν : Measure Curve} {A : Measure Update} (hA : p.stepLaw k ν A) (hs : A.map Update.swap = A) :
    Given A Update.draws Update.old (p.redraw k ∘ shields) := by
  obtain ⟨hp, -, -, -, h1, h2, h3, h4, h5⟩ := hA
  have mo : Measurable Update.old := measurable_fst
  have md : Measurable Update.draws := measurable_fst.comp measurable_snd
  have mn : Measurable Update.new := measurable_snd.comp measurable_snd
  have mod : Measurable fun u : Update => (u.old, u.draws) := mo.prodMk md
  have e : (A.map fun u => (u.old, u.draws)).map Prod.snd = A.map Update.draws := by
    rw [Measure.map_map measurable_snd mod]; rfl
  refine ⟨md.aemeasurable, mo.aemeasurable, ?_, ?_, fun S B hS hB => ?_⟩
  · have h6 := aem_snd (K := fun w : Walks => p.redraw k (shields w)) h3
    rw [e] at h6; exact h6
  · rw [← e]
    have h7 : ∀ᵐ x ∂(A.map fun u => (u.old, u.draws)), IsProbabilityMeasure (p.redraw k (shields x.2)) := h4
    have h8 := aem_snd (K := fun w : Walks => p.redraw k (shields w)) h3
    have h9 : NullMeasurableSet {w : Walks | IsProbabilityMeasure (p.redraw k (shields w))}
        ((A.map fun u => (u.old, u.draws)).map Prod.snd) := by
      have := h8.nullMeasurableSet_preimage (s := {μ : Measure Curve | IsProbabilityMeasure μ}) (by
        have e2 : {μ : Measure Curve | IsProbabilityMeasure μ} = (fun μ : Measure Curve => μ univ) ⁻¹' {1} := by
          ext μ; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
        rw [e2]; exact Measure.measurable_coe .univ (measurableSet_singleton _))
      exact this
    rw [ae_iff]
    refine (Measure.map_apply₀ measurable_snd.aemeasurable h9.compl).trans ?_
    exact ae_iff.1 h7
  · have h6 := h5 (univ ×ˢ S) B (MeasurableSet.univ.prod hS) hB
    have e1 : A {u | u.draws ∈ S ∧ u.old ∈ B} = A {u | (u.old, u.draws) ∈ (univ : Set Curve) ×ˢ S ∧ u.new ∈ B} := by
      have hm : MeasurableSet {u : Update | u.draws ∈ S ∧ u.old ∈ B} := (md hS).inter (mo hB)
      conv_lhs => rw [← hs, Measure.map_apply measurable_swapU hm]
      congr 1; ext u
      show u.draws ∈ S ∧ u.new ∈ B ↔ _
      simp
    rw [e1, h6]
    congr 1
    congr 1
    ext u; simp

/-! ### Neighbourhoods -/

theorem dist_swap (u v : Update) : dist u.swap v.swap = dist u v := by
  show max (dist u.2.2 v.2.2) (max (dist u.2.1 v.2.1) (dist u.1 v.1)) =
    max (dist u.1 v.1) (max (dist u.2.1 v.2.1) (dist u.2.2 v.2.2))
  rw [max_comm (dist u.2.1 v.2.1) (dist u.1 v.1), max_left_comm, max_comm (dist u.2.2 v.2.2)]

section Limit

variable {S : Sys k p} [hne : Nonempty (Copy S.A)] {A : Measure Update} {P : Measure Chain}

/-- The selected copy fits. -/
theorem pick_fit {D : ℝ} (h : ∀ᵐ X ∂P, ∃ C : Copy S.A,
    S.Sel D (S.lev k p D true X 0) (S.lev k p D true X 1) (Sys.upd k p X) C ∧ C.compatible ∧
      Sys.upd k p X ∈ S.fit D C ∧ X ∈ S.past D C) :
    ∀ᵐ X ∂P, S.Sel D (S.lev k p D true X 0) (S.lev k p D true X 1) (Sys.upd k p X) (S.pick D X) := by
  filter_upwards [h] with X hX
  obtain ⟨C, hC, -⟩ := hX
  exact Classical.epsilon_spec (p := S.Sel D _ _ _) ⟨C, hC⟩

theorem first_unique {n : ℕ} {R : Fin n → Prop} {i j : Fin n} (hi : IsFirst R i) (hj : IsFirst R j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (hj.2 i h)
  · exact h
  · exact absurd hj.1 (hi.2 j h)

omit hne in
/-- At most one copy is read. -/
theorem sel_unique {D : ℝ} {a b : End → ℕ} {u : Update} {C C' : Copy S.A} (h : S.Sel D a b u C) (h' : S.Sel D a b u C') :
    C = C' := by
  obtain ⟨i, l, j, x, y⟩ := C
  obtain ⟨i', l', j', x', y'⟩ := C'
  obtain ⟨rfl, rfl, h1⟩ := h
  obtain ⟨h2, h3, h4⟩ := h'
  simp only at h1 h2 h3 h4
  subst h2 h3
  have e1 : i = i' := funext fun e => first_unique (h1 e).1 (h4 e).1
  have e2 : j = j' := funext fun e => first_unique (h1 e).2.1 (h4 e).2.1
  subst e1 e2
  have e3 : l = l' := funext fun e => first_unique (h1 e).2.2 (h4 e).2.2
  subst e3
  rfl

theorem pick_ok {D : ℝ} (h : ∀ᵐ X ∂P, ∃ C : Copy S.A,
    S.Sel D (S.lev k p D true X 0) (S.lev k p D true X 1) (Sys.upd k p X) C ∧ C.compatible ∧
      Sys.upd k p X ∈ S.fit D C ∧ X ∈ S.past D C) :
    ∀ᵐ X ∂P, (S.pick D X).compatible ∧ Sys.upd k p X ∈ S.fit D (S.pick D X) ∧ X ∈ S.past D (S.pick D X) := by
  filter_upwards [h, pick_fit h] with X hX h1
  obtain ⟨C, hC, h2⟩ := hX
  rwa [sel_unique h1 hC]

variable (hA : ChainOf k p A P)
include hA

/-- Lower and upper bounds for the records by the update. -/
theorem law_near {D ε : ℝ} (ha : AEMeasurable (fun X => (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X))) P)
    (hs : ∀ᵐ X ∂P, (S.pick D X).compatible ∧ Sys.upd k p X ∈ S.fit D (S.pick D X) ∧ X ∈ S.past D (S.pick D X))
    (hc : ∀ C : Copy S.A, C.compatible → ∀ u ∈ S.fit D C, dist (S.obs D C u) u ≤ ε) {G H : Set Update}
    (hG : MeasurableSet G) (hH : MeasurableSet H) (hGH : ∀ u v : Update, dist v u ≤ ε → u ∈ G → v ∈ H) :
    A G ≤ S.aLaw P D (Prod.snd ⁻¹' H) ∧ A (Update.swap ⁻¹' G) ≤ S.aLaw P D (S.flip ⁻¹' (Prod.snd ⁻¹' H)) := by
  have mf : Measurable S.flip := ((measurable_of_countable turn).comp measurable_fst).prodMk (measurable_swapU.comp measurable_snd)
  have m1 : MeasurableSet (Prod.snd ⁻¹' H : Set (Copy S.A × Update)) := measurable_snd hH
  constructor
  · rw [← hA.2.2, Measure.map_apply_of_aemeasurable hA.2.1 hG, Sys.aLaw, Measure.map_apply_of_aemeasurable ha m1]
    refine measure_mono_ae ?_
    filter_upwards [hs] with X hX h
    exact hGH _ _ (hc _ hX.1 _ hX.2.1) h
  · rw [← hA.2.2, Measure.map_apply_of_aemeasurable hA.2.1 (measurable_swapU hG), Sys.aLaw,
      Measure.map_apply_of_aemeasurable ha (mf m1)]
    refine measure_mono_ae ?_
    filter_upwards [hs] with X hX h
    refine hGH _ _ ?_ (show (Sys.upd k p X).swap ∈ G from h)
    exact (dist_swap _ _).trans_le (hc _ hX.1 _ hX.2.1)

theorem law_near' {D ε : ℝ} (ha : AEMeasurable (fun X => (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X))) P)
    (hs : ∀ᵐ X ∂P, (S.pick D X).compatible ∧ Sys.upd k p X ∈ S.fit D (S.pick D X) ∧ X ∈ S.past D (S.pick D X))
    (hc : ∀ C : Copy S.A, C.compatible → ∀ u ∈ S.fit D C, dist (S.obs D C u) u ≤ ε) {G H : Set Update}
    (hG : MeasurableSet G) (hH : MeasurableSet H) (hGH : ∀ u v : Update, dist v u ≤ ε → v ∈ G → u ∈ H) :
    S.aLaw P D (Prod.snd ⁻¹' G) ≤ A H := by
  rw [← hA.2.2, Measure.map_apply_of_aemeasurable hA.2.1 hH, Sys.aLaw, Measure.map_apply_of_aemeasurable ha (measurable_snd hG)]
  refine measure_mono_ae ?_
  filter_upwards [hs] with X hX h
  exact hGH _ _ (hc _ hX.1 _ hX.2.1) h

end Limit

theorem thick {ε : ℝ} {K : Set Update} {u v : Update} (hε : 0 ≤ ε) (h : dist v u ≤ ε) (hu : u ∈ cthickening ε K) :
    v ∈ cthickening (2 * ε) K := by
  rw [two_mul]
  exact cthickening_cthickening_subset hε hε K (mem_cthickening_of_dist_le v u ε _ hu h)

theorem chain_prob {A : Measure Update} {P : Measure Chain} (hA : ChainOf k p A P) : IsProbabilityMeasure A := by
  have := hA.1.1
  rw [← hA.2.2]
  exact (Measure.isProbabilityMeasure_map_iff hA.2.1).2 this

/-- **The exchanged law is absolutely continuous.** -/
theorem abs_of (hN : NullStep) (S : Sys k p) (hne : Nonempty (Copy S.A)) (h1 : DataStep S) (h2 : DomStep S) (h3 : CloseStep S)
    (h4 : SelStep S) {A : Measure Update} {P : Measure Chain} (hA : ChainOf k p A P) : A.map Update.swap ≪ A := by
  have hAp := chain_prob hA
  have hAp' : IsProbabilityMeasure (A.map Update.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swapU.aemeasurable).2 hAp
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
  by_contra hpos
  obtain ⟨K, hKB, hK, hKpos⟩ := MeasurableSet.exists_lt_isClosed_of_ne_top (μ := A.map Update.swap) hB (measure_ne_top _ _)
    (pos_iff_ne_zero.2 hpos)
  have hK0 : A K = 0 := measure_mono_null hKB h0
  obtain ⟨C, c, D₁, hC, hc, H1⟩ := h1 hne A P hA
  obtain ⟨C', D₂, hC', H2⟩ := h2 A P hA
  obtain ⟨D₃, H4⟩ := h4 A P hA
  set t := (A.map Update.swap K).toReal with ht
  have ht0 : 0 < t := ENNReal.toReal_pos hKpos.ne' (measure_ne_top _ _)
  obtain ⟨δ, hδ, HN⟩ := hN C c hC hc (t / 2) (half_pos ht0)
  have hlim : Tendsto (fun ε => ENNReal.ofReal C' * A (cthickening ε K)) (𝓝 0) (𝓝 0) := by
    have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C') (tendsto_measure_cthickening_of_isClosed (μ := A) (s := K)
      ⟨1, one_pos, measure_ne_top _ _⟩ hK) (Or.inr ENNReal.ofReal_ne_top)
    rwa [hK0, mul_zero] at h5
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  set ε := r / 4 with hε
  have hε0 : 0 < ε := by positivity
  have h6 := hr' (y := 2 * ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  obtain ⟨D₄, H3⟩ := h3 ε hε0
  set D := max (max D₁ D₂) (max D₃ D₄)
  obtain ⟨hAE, hE⟩ := H1 D ((le_max_left _ _).trans (le_max_left _ _))
  have hs := pick_ok (H4 D ((le_max_left _ _).trans (le_max_right _ _)))
  have hcl := H3 D ((le_max_right _ _).trans (le_max_right _ _))
  have mK : ∀ s, MeasurableSet (cthickening s K) := fun s => isClosed_cthickening.measurableSet
  have hq := H2 D ((le_max_right _ _).trans (le_max_left _ _)) (cthickening ε K) (A (cthickening (2 * ε) K)) (mK _)
    fun C hC => measure_mono fun u hu => thick hε0.le (by rw [dist_comm]; exact hcl C hC u hu.1) hu.2
  have h7 := HN _ _ _ _ _ _ _ hE (Prod.snd ⁻¹' cthickening ε K) (measurable_snd (mK _)) (hq.trans h6.le)
  have h8 := (law_near hA hAE hs hcl hK.measurableSet (mK ε)
    fun u v h hu => mem_cthickening_of_dist_le v u ε _ hu h).2
  have h9 : A.map Update.swap K ≤ ENNReal.ofReal (t / 2) := by
    rw [Measure.map_apply measurable_swapU hK.measurableSet]; exact h8.trans h7
  have h10 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h9
  rw [ENNReal.toReal_ofReal (by positivity), ← ht] at h10
  linarith

/-- **The exchanged law is the same law.** -/
theorem eq_of (hN : NullStep) (hY : SymStep) (S : Sys k p) (hne : Nonempty (Copy S.A)) (h1 : DataStep S) (h2 : DomStep S)
    (h3 : CloseStep S) (h4 : SelStep S) (h5 : LocStep S) {A : Measure Update} {P : Measure Chain} (hA : ChainOf k p A P) :
    A.map Update.swap = A := by
  have hAp := chain_prob hA
  have hAp' : IsProbabilityMeasure (A.map Update.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swapU.aemeasurable).2 hAp
  have hac := abs_of hN S hne h1 h2 h3 h4 hA
  obtain ⟨C, c, D₁, hC, hc, H1⟩ := h1 hne A P hA
  obtain ⟨D₃, H4⟩ := h4 A P hA
  have key : ∀ K : Set Update, IsClosed K → A.map Update.swap K ≤ A K := by
    intro K hK
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    have hη' : (0 : ℝ) < η / 2 := by exact_mod_cast half_pos hη
    obtain ⟨δ, hδ, HY⟩ := hY C c hC hc (η / 2) hη'
    obtain ⟨D₅, H5⟩ := h5 hne A P hA hac δ hδ
    have hlim := (tendsto_measure_cthickening_of_isClosed (μ := A) (s := K) ⟨1, one_pos, measure_ne_top _ _⟩ hK)
    have h6' : ∀ᶠ s in 𝓝 (0 : ℝ), A (cthickening s K) < A K + ENNReal.ofReal (η / 2) :=
      hlim.eventually (gt_mem_nhds (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hη').ne'))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h6'
    set ε := r / 4 with hε
    have hε0 : 0 < ε := by positivity
    have h6 := hr' (y := 2 * ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    obtain ⟨D₄, H3⟩ := h3 ε hε0
    set D := max (max D₁ D₅) (max D₃ D₄)
    obtain ⟨hAE, hE⟩ := H1 D ((le_max_left _ _).trans (le_max_left _ _))
    have hs := pick_ok (H4 D ((le_max_left _ _).trans (le_max_right _ _)))
    have hcl := H3 D ((le_max_right _ _).trans (le_max_right _ _))
    have mK : ∀ s, MeasurableSet (cthickening s K) := fun s => isClosed_cthickening.measurableSet
    obtain ⟨u, hu, hu0, hu1, hu2⟩ := H5 D ((le_max_right _ _).trans (le_max_left _ _))
    have h7 := HY _ _ _ _ _ _ _ hE u hu hu0 hu1 hu2 (Prod.snd ⁻¹' cthickening ε K) (measurable_snd (mK _))
    have h8 := (law_near hA hAE hs hcl hK.measurableSet (mK ε)
      fun u v h hu => mem_cthickening_of_dist_le v u ε _ hu h).2
    have h9 := law_near' hA hAE hs hcl (mK ε) (mK (2 * ε))
      fun u v h hv => thick hε0.le (by rw [dist_comm]; exact h) hv
    rw [Measure.map_apply measurable_swapU hK.measurableSet]
    calc _ ≤ _ := h8.trans h7
      _ ≤ A K + ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add (h9.trans h6.le) le_rfl
      _ = A K + η := by
        rw [add_assoc, ← ENNReal.ofReal_add hη'.le hη'.le, add_halves, ENNReal.ofReal_coe_nnreal]
  have hle : ∀ B : Set Update, MeasurableSet B → A.map Update.swap B ≤ A B := fun B hB => by
    rw [hB.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
    exact iSup₂_le fun K hKB => iSup_le fun hK => (key K hK).trans (measure_mono hKB)
  refine Measure.ext fun B hB => le_antisymm (hle B hB) ?_
  have h6 := hle Bᶜ hB.compl
  rw [prob_compl_eq_one_sub hB, prob_compl_eq_one_sub hB] at h6
  exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).1 h6

/-- **The assembly.** -/
theorem goal_of (hF : ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none → Nonempty (Sys k p))
    (hC : ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none → ChainStep k p)
    (hN : NullStep) (hY : SymStep)
    (hS : ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none → ∀ S : Sys k p,
      DataStep S ∧ DomStep S ∧ CloseStep S ∧ SelStep S ∧ LocStep S) : Goal12_2 := by
  intro k hk p hp hw ν A hA hs
  obtain ⟨S⟩ := hF k hk p hp hw
  obtain ⟨P, hP⟩ := hC k hk p hp hw ν A hA hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS k hk p hp hw S
  have hne : Nonempty (Copy S.A) := by
    obtain ⟨D₁, H⟩ := h4 A P hP
    have := hP.1.1
    obtain ⟨X, C, -⟩ := (H D₁ le_rfl).exists
    exact ⟨C⟩
  have h := eq_of hN hY S hne h1 h2 h3 h4 h5 hP
  exact ⟨h, given_of hA h⟩

end IGBlueprint.Lib.N12_2Fin
