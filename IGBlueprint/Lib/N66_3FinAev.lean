import IGBlueprint.Lib.N66_3FinPjt

/-!
# Node 66.3: observed times up to null sets

`Oba`: the facts of `Obs` where the measurability holds up to null sets. `Oba.graph`: with the kernels `Knl`, `Knh` on the good set, the path is the
graph path of its field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Fin (bR)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Y : Type} [MeasurableSpace Y]

/-- What is determined by the codes, up to null sets. -/
structure Oba (P : Measure Ω) (c : ℕ → Ω → Y) (s : ℕ → ℝ≥0) (G : Set Ω) (E : ℕ → Set Ω) (T : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) : Prop where
  code : ∀ i, AEMeasurable (c i) P
  inj : Function.Injective s
  nest : ∀ i j, s i < s j → ∃ f : Y → Y, Measurable f ∧ ∀ᵐ ω ∂P, f (c j ω) = c i ω
  good : ∀ᵐ ω ∂P, ω ∈ G
  ev : ∀ i, NullMeasurableSet (E i) P
  time : ∀ i, AEMeasurable ((E i).indicator (T i)) P
  path : ∀ i t, AEMeasurable ((E i).indicator fun ω => (X ω).η (min t (T i ω))) P
  det : ∀ i, ∀ ω ∈ G, ∀ ω' ∈ G, ω ∈ E i → c i ω = c i ω' → ω' ∈ E i ∧ T i ω = T i ω' ∧ ∀ t ≤ T i ω, (X ω).η t = (X ω').η t
  ord : ∀ ω ∈ G, ∀ i j, ω ∈ E i → ω ∈ E j → s i < s j → T i ω < T j ω
  dense : ∀ ω ∈ G, ∀ a b : ℝ≥0, a < b → ∃ i, ω ∈ E i ∧ a < T i ω ∧ T i ω < b
  val : ∀ ω ∈ G, (X ω).valid

variable {c : ℕ → Ω → Y} {s : ℕ → ℝ≥0} {G : Set Ω} {E : ℕ → Set Ω} {T : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

/-- A function which is a.e. measurable is measurable on a good measurable set. -/
theorem ind_mk {A : Type} [MeasurableSpace A] [Zero A] {S B : Set Ω} {f : Ω → A} (hf : AEMeasurable (B.indicator f) P) (hSB : MeasurableSet (S ∩ B))
    (hS : ∀ ω ∈ S, B.indicator f ω = hf.mk _ ω) : Measurable ((S ∩ B).indicator f) := by
  have e : (S ∩ B).indicator f = (S ∩ B).indicator (hf.mk _) := by
    funext ω
    by_cases hω : ω ∈ S ∩ B
    · rw [indicator_of_mem hω, indicator_of_mem hω, ← hS ω hω.1, indicator_of_mem hω.2]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  rw [e]; exact hf.measurable_mk.indicator hSB

/-- **A good measurable set.** -/
theorem Oba.obs (h : Oba P c s G E T X) : ∃ S, S ⊆ G ∧ (∀ i, ∀ ω ∈ S, (h.code i).mk _ ω = c i ω) ∧
    Obs P (fun i => (h.code i).mk _) s S (fun i => S ∩ E i) T X := by
  set u := TopologicalSpace.denseSeq ℝ≥0 with hu
  -- the good points
  have hae : ∀ᵐ ω ∂P, ω ∈ G ∧ (∀ i, c i ω = (h.code i).mk _ ω) ∧ (∀ i, (ω ∈ toMeasurable P (E i)) = (ω ∈ E i)) ∧ (∀ i, (E i).indicator (T i) ω = (h.time i).mk _ ω) ∧
      ∀ i m, (E i).indicator (fun ω => (X ω).η (min (u m) (T i ω))) ω = (h.path i (u m)).mk _ ω := by
    filter_upwards [h.good, ae_all_iff.2 fun i => (h.code i).ae_eq_mk, ae_all_iff.2 fun i => (h.ev i).toMeasurable_ae_eq, ae_all_iff.2 fun i => (h.time i).ae_eq_mk,
      ae_all_iff.2 fun i => ae_all_iff.2 fun m => (h.path i (u m)).ae_eq_mk] with ω a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hS : ∀ ω ∈ Nᶜ, ω ∈ G ∧ (∀ i, c i ω = (h.code i).mk _ ω) ∧ (∀ i, (ω ∈ toMeasurable P (E i)) = (ω ∈ E i)) ∧ (∀ i, (E i).indicator (T i) ω = (h.time i).mk _ ω) ∧
      ∀ i m, (E i).indicator (fun ω => (X ω).η (min (u m) (T i ω))) ω = (h.path i (u m)).mk _ ω := fun ω hω => by
    by_contra hn; exact hω (hN hn)
  have hE : ∀ i, MeasurableSet (Nᶜ ∩ E i) := fun i => by
    have e : Nᶜ ∩ E i = Nᶜ ∩ toMeasurable P (E i) := by
      ext ω; exact and_congr_right fun hω => (iff_of_eq ((hS ω hω).2.2.1 i)).symm
    rw [e]; exact hNm.compl.inter (measurableSet_toMeasurable _ _)
  refine ⟨Nᶜ, fun ω hω => (hS ω hω).1, fun i ω hω => ((hS ω hω).2.1 i).symm, fun i => (h.code i).measurable_mk, h.inj, fun i j hij => ?_, hNm.compl, by rwa [compl_compl], hE,
    fun i => ind_mk (h.time i) (hE i) fun ω hω => (hS ω hω).2.2.2.1 i, fun i t => ?_, fun i ω hω ω' hω' hEω e => ?_, fun ω hω i j hi hj hij => h.ord ω (hS ω hω).1 i j hi.2 hj.2 hij,
    fun ω hω a b hab => ?_, fun ω hω => h.val ω (hS ω hω).1⟩
  · obtain ⟨f, hf, h1⟩ := h.nest i j hij
    refine ⟨f, hf, ?_⟩
    filter_upwards [h1, (h.code i).ae_eq_mk, (h.code j).ae_eq_mk] with ω a1 a2 a3
    rw [← a2, ← a3, a1]
  · -- the path at a general time
    obtain ⟨φ, hφ, hlim⟩ : ∃ φ : ℕ → ℝ≥0, (∀ n, φ n ∈ range u) ∧ Tendsto φ atTop (𝓝 t) :=
      mem_closure_iff_seq_limit.1 ((TopologicalSpace.denseRange_denseSeq ℝ≥0) t)
    have hm : ∀ n, Measurable ((Nᶜ ∩ E i).indicator fun ω => (X ω).η (min (φ n) (T i ω))) := fun n => by
      obtain ⟨m, hm⟩ := hφ n
      rw [← hm]
      exact ind_mk (h.path i (u m)) (hE i) fun ω hω => (hS ω hω).2.2.2.2 i m
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ Nᶜ ∩ E i
    · simp only [indicator_of_mem hω]
      exact ((h.val ω (hS ω hω.1).1).1.tendsto _).comp (hlim.min tendsto_const_nhds)
    · simp only [indicator_of_notMem hω]; exact tendsto_const_nhds
  · have e' : c i ω = c i ω' := by rw [(hS ω hω).2.1 i, (hS ω' hω').2.1 i]; exact e
    obtain ⟨a1, a2, a3⟩ := h.det i ω (hS ω hω).1 ω' (hS ω' hω').1 hEω.2 e'
    exact ⟨⟨hω', a1⟩, a2, a3⟩
  · obtain ⟨i, a1, a2⟩ := h.dense ω (hS ω hω).1 a b hab
    exact ⟨i, ⟨hω, a1⟩, a2⟩

variable [IsProbabilityMeasure P] [StandardBorelSpace Ω] [StandardBorelSpace Y] {K : ℝ} {w : Word} {p : ℝ}
  {f : Ω → HField} {W : Ω → ℝ≥0 → ℝ} {n : ℕ → Ω → ℤ} {ℋ : ℕ → MeasurableSpace Ω} {M : ℕ → Ω → HField} {D : ℕ → Ω → Set ℂ}

/-- **The path of the kernels is the graph path of its field.** -/
theorem Oba.graph (h : Oba P c s G E T X) (k : Knl P c G E T X K w (bR K w) p f W n ℋ M D) (j : Knh P G E T X W M D) (hp : 0 < p)
    (hcum : ∀ s, 2 + w.cum s 0 ∈ Ioc 0 (p / 2)) (hf : GFF P f (w.mean K)) :
    ∀ᵐ ω ∂P, ∃ Y : Stage, (X ω).collapse Y ∧ Y.generated ∧ graphPath K w (f ω) = Y.path := by
  obtain ⟨S, hSG, hc, hO⟩ := h.obs
  refine Knl.graph hO (ℋ := ℋ) (M := M) (D := D) (W := W) (n := n) ?_ ?_ hp hcum hf
  · exact ⟨k.legal, k.pos, k.gff, fun ω hω => k.strict ω (hSG hω), fun ω hω => k.drv ω (hSG hω), fun ω hω => k.cont ω (hSG hω), fun ω hω => k.zero ω (hSG hω),
      fun i ω hω ω' hω' hE e => k.num i ω (hSG hω) ω' (hSG hω') hE.2 (by rw [← hc i ω hω, ← hc i ω' hω']; exact e),
      fun i => (N26_1Fin.readSigma_mono (f := id) measurable_id (h.code i).ae_eq_mk).trans (k.fine i), k.le, k.mM, k.char,
      fun i ω hω hE => k.mean i ω (hSG hω) hE.2⟩
  · exact ⟨fun ω hω => j.capc ω (hSG hω), j.sub, j.opn, j.harm, fun i ω hω hE => j.ext i ω (hSG hω) hE.2⟩

end IGBlueprint.Lib.N66_3Fin
