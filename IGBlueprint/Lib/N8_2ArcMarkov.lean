/-
Node 8.2: the law of a held coded pass advances by one step kernel, the same for every held set.
-/
import IGBlueprint.Lib.N8_2ArcUp
import IGBlueprint.Lib.N8_2Chain
import IGBlueprint.Lib.N8_2TV

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3OnePass
open IGBlueprint.Lib.N8_2TV (TVLe)

open Classical in
/-- A coded step that stops on the set `S` of coded states. -/
def holdOn (S : Set CodedCursor) (k : ℝ) (p : CodedCursor × HField) : CodedCursor × HField :=
  if p.1 ∈ S then p else stepCode k .left p

theorem holdOn_mem {S : Set CodedCursor} {k : ℝ} {p : CodedCursor × HField} (h : p.1 ∈ S) :
    holdOn S k p = p := by
  unfold holdOn
  exact if_pos h

theorem holdOn_notMem {S : Set CodedCursor} {k : ℝ} {p : CodedCursor × HField} (h : p.1 ∉ S) :
    holdOn S k p = stepCode k .left p := by
  unfold holdOn
  exact if_neg h

theorem measurable_holdOn {S : Set CodedCursor} (hS : MeasurableSet S) (k : ℝ) :
    Measurable (holdOn S k) := by
  classical
  unfold holdOn
  exact Measurable.ite (hS.preimage measurable_fst) measurable_id (measurable_stepCode k .left)

theorem stepCode_done {k : ℝ} {z : CodedCursor} (hd : z.2.2.1 = true) (y : HField) :
    stepCode k .left (z, y) = (z, y) := by
  unfold stepCode
  exact if_pos hd

open Classical in
/-- The one-step kernel of the held pass on coded states. -/
def stepKer (k : ℝ) (S : Set CodedCursor) (z : CodedCursor) : Measure CodedCursor :=
  if z.2.2.1 = true then Measure.dirac z
  else (z.2.1.field k).map fun y => (holdOn S k (z, y)).1

theorem isProbabilityMeasure_stepKer {k : ℝ} (hk : 0 < k) {S : Set CodedCursor}
    (hS : MeasurableSet S) (z : CodedCursor) : IsProbabilityMeasure (stepKer k S z) := by
  unfold stepKer
  split_ifs
  · infer_instance
  · haveI := isProbabilityMeasure_word_field hk z.2.1
    exact (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp
      ((measurable_holdOn hS k).comp measurable_prodMk_left)).aemeasurable).2 inferInstance

theorem measurable_stepKer {k : ℝ} (hk : 0 < k) {S : Set CodedCursor} (hS : MeasurableSet S) :
    Measurable (stepKer k S) := by
  classical
  have hw : Measurable fun z : CodedCursor => z.2.1.field k :=
    (measurable_word_field k hk).comp (measurable_fst.comp measurable_snd)
  let κ : Kernel CodedCursor HField := ⟨fun z => z.2.1.field k, hw⟩
  haveI : IsMarkovKernel κ := ⟨fun z => isProbabilityMeasure_word_field hk z.2.1⟩
  unfold stepKer
  refine Measurable.ite ?_ Measure.measurable_dirac ?_
  · exact (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurableSet_singleton true)
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hf : Measurable fun p : CodedCursor × HField => (holdOn S k p).1 :=
      measurable_fst.comp (measurable_holdOn hS k)
    have e : (fun z : CodedCursor => ((z.2.1.field k).map fun y => (holdOn S k (z, y)).1) B) =
        fun z => κ z (Prod.mk z ⁻¹' ((fun p => (holdOn S k p).1) ⁻¹' B)) := by
      funext z
      exact Measure.map_apply (hf.comp measurable_prodMk_left) hB
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left (hf hB)

theorem lintegral_stepKer {k : ℝ} (hk : 0 < k) {S : Set CodedCursor} (hS : MeasurableSet S)
    {f : CodedCursor → ℝ≥0∞} (hf : Measurable f) {z : CodedCursor}
    (hz : z.2.2.1 = true ∨ z ∈ S) : ∫⁻ x, f x ∂stepKer k S z = f z := by
  unfold stepKer
  split_ifs with hd
  · exact lintegral_dirac' z hf
  · have hzS : z ∈ S := hz.resolve_left hd
    haveI := isProbabilityMeasure_word_field hk z.2.1
    have e : (fun y : HField => (holdOn S k (z, y)).1) = fun _ => z := by
      funext y
      rw [holdOn_mem (p := (z, y)) hzS]
    rw [e, lintegral_map' hf.aemeasurable aemeasurable_const, lintegral_const, measure_univ,
      mul_one]

theorem lintegral_stepKer_go {k : ℝ} {S : Set CodedCursor} (hS : MeasurableSet S)
    {f : CodedCursor → ℝ≥0∞} (hf : Measurable f) {z : CodedCursor} (hd : ¬ z.2.2.1 = true)
    (hz : z ∉ S) :
    ∫⁻ x, f x ∂stepKer k S z = ∫⁻ y, f (stepCode k .left (z, y)).1 ∂z.2.1.field k := by
  unfold stepKer
  rw [if_neg hd, lintegral_map hf (show Measurable fun y => (holdOn S k (z, y)).1 from
    measurable_fst.comp ((measurable_holdOn hS k).comp measurable_prodMk_left))]
  refine lintegral_congr fun y => ?_
  rw [holdOn_notMem (p := (z, y)) hz]

/-- **The held pass is a Markov chain** with the step kernel `stepKer`. -/
theorem held_law {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) {S : Set CodedCursor}
    (hS : MeasurableSet S) (m : ℕ) :
    ((passWord k .left w).field k).map
        (fun h => ((holdOn S k)^[m + 1] (startState k w h)).1) =
      (((passWord k .left w).field k).map
        (fun h => ((holdOn S k)^[m] (startState k w h)).1)).bind (stepKer k S) := by
  haveI : IsProbabilityMeasure ((passWord k .left w).field k) :=
    isProbabilityMeasure_word_field hk.1 _
  set Q := (passWord k .left w).field k with hQ
  have h0 : Measurable (startState k w) :=
    (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_const))).prodMk measurable_id
  let t : ℕ → HField → CodedCursor × HField :=
    fun j h => (stepCode k .left)^[j] (startState k w h)
  let s : ℕ → HField → CodedCursor × HField :=
    fun j h => (holdOn S k)^[j] (startState k w h)
  have ht : ∀ j, Measurable (t j) := fun j => ((measurable_stepCode k .left).iterate j).comp h0
  have hs : ∀ j, Measurable (s j) := fun j => ((measurable_holdOn hS k).iterate j).comp h0
  have hsucc : ∀ j h, s (j + 1) h = holdOn S k (s j h) := fun j h =>
    Function.iterate_succ_apply' _ _ _
  have tsucc : ∀ j h, t (j + 1) h = stepCode k .left (t j h) := fun j h =>
    Function.iterate_succ_apply' _ _ _
  have ha : ∀ j h, (∀ i < j, (t i h).1 ∉ S) → s j h = t j h := by
    intro j h
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro H
      rw [hsucc, ih fun i hi => H i (Nat.lt_succ_of_lt hi), holdOn_notMem (H j (Nat.lt_succ_self j)),
        tsucc]
  have hb : ∀ j h, ¬ (∀ i ≤ j, (t i h).1 ∉ S) → s (j + 1) h = s j h ∧ (s j h).1 ∈ S := by
    intro j h
    induction j with
    | zero =>
      intro H
      have h0S : (s 0 h).1 ∈ S := by
        by_contra hc
        refine H fun i hi => ?_
        rw [Nat.le_zero.1 hi]
        exact hc
      exact ⟨by rw [hsucc, holdOn_mem h0S], h0S⟩
    | succ j ih =>
      intro H
      have hS' : (s (j + 1) h).1 ∈ S := by
        by_cases hj : ∀ i ≤ j, (t i h).1 ∉ S
        · have e : s (j + 1) h = t (j + 1) h := ha _ _ fun i hi => hj i (Nat.le_of_lt_succ hi)
          by_contra hc
          refine H fun i hi => ?_
          rcases Nat.of_le_succ hi with hi | hi
          · exact hj i hi
          · rw [hi, ← e]
            exact hc
        · obtain ⟨e, hm⟩ := ih hj
          rwa [e]
      exact ⟨by rw [hsucc (j + 1), holdOn_mem hS'], hS'⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hK : Measurable fun z => ∫⁻ x, f x ∂stepKer k S z :=
    (Measure.measurable_lintegral hf).comp (measurable_stepKer hk.1 hS)
  rw [Measure.lintegral_bind (measurable_stepKer hk.1 hS).aemeasurable hf.aemeasurable,
    lintegral_map hK (show Measurable fun h => (s m h).1 from measurable_fst.comp (hs m)),
    lintegral_map hf (show Measurable fun h => (s (m + 1) h).1 from
      measurable_fst.comp (hs (m + 1)))]
  show ∫⁻ h, f (s (m + 1) h).1 ∂Q = ∫⁻ h, ∫⁻ x, f x ∂stepKer k S (s m h).1 ∂Q
  let D : Set HField := {h | (t m h).1.2.2.1 = false}
  let Z : HField → ℕ → CodedCursor := fun h j => (t (min j m) h).1
  let A : Set (ℕ → CodedCursor) := {zs | ∀ j ≤ m, zs j ∉ S}
  have hZ : Measurable Z := Measurable.of_eval fun j => measurable_fst.comp (ht _)
  have hA : MeasurableSet A := by
    have e : A = ⋂ j, ⋂ (_ : j ≤ m), (fun zs : ℕ → CodedCursor => zs j) ⁻¹' Sᶜ := by
      ext zs
      simp only [mem_iInter, mem_preimage, mem_compl_iff]
      rfl
    rw [e]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      hS.compl.preimage (measurable_pi_apply j)
  have hD : MeasurableSet D :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_fst.comp (ht m))))) (measurableSet_singleton false)
  let E : Set HField := Z ⁻¹' A ∩ D
  have hE : MeasurableSet E := (hA.preimage hZ).inter hD
  have hZj : ∀ h, ∀ j ≤ m, Z h j = (t j h).1 := fun h j hj => by
    show (t (min j m) h).1 = _
    rw [min_eq_left hj]
  have hoff : ∀ h ∈ Eᶜ, f (s (m + 1) h).1 = ∫⁻ x, f x ∂stepKer k S (s m h).1 := by
    intro h hh
    by_cases hj : ∀ i ≤ m, (t i h).1 ∉ S
    · have hd : (t m h).1.2.2.1 = true := by
        by_contra hc
        refine hh ⟨fun j hj' => ?_, Bool.eq_false_iff.2 hc⟩
        rw [hZj h j hj']
        exact hj j hj'
      have e : s m h = t m h := ha _ _ fun i hi => hj i hi.le
      have e' : s (m + 1) h = s m h := by
        rw [hsucc, e, holdOn_notMem (hj m le_rfl)]
        exact stepCode_done hd _
      rw [e', lintegral_stepKer hk.1 hS hf (Or.inl (by rw [e]; exact hd))]
    · obtain ⟨e, hm⟩ := hb m h hj
      rw [e, lintegral_stepKer hk.1 hS hf (Or.inr hm)]
  have hon : ∀ h ∈ E, s m h = t m h ∧ (t m h).1 ∉ S ∧ ¬ (t m h).1.2.2.1 = true := by
    intro h hh
    have hj : ∀ i ≤ m, (t i h).1 ∉ S := fun i hi => by
      rw [← hZj h i hi]
      exact hh.1 i hi
    exact ⟨ha _ _ fun i hi => hj i hi.le, hj m le_rfl, Bool.eq_false_iff.1 hh.2⟩
  rw [← lintegral_add_compl (fun h => f (s (m + 1) h).1) hE,
    ← lintegral_add_compl (fun h => ∫⁻ x, f x ∂stepKer k S (s m h).1) hE]
  congr 1
  swap
  · exact setLIntegral_congr_fun hE.compl hoff
  have hG : Given (Q.restrict D) Z (fun h => (t m h).2) (fun zs => (zs m).2.1.field k) :=
    code_markov hk hw m
  have hG' := N8_2Chain.given_restrict_pre hG hA
  rw [Measure.restrict_restrict (hA.preimage hZ)] at hG'
  have hF : Measurable fun p : (ℕ → CodedCursor) × HField =>
      f (stepCode k .left (p.1 m, p.2)).1 :=
    hf.comp (measurable_fst.comp ((measurable_stepCode k .left).comp
      (((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd)))
  have key := lintegral_comp_of_given hG' hF
  calc ∫⁻ h in E, f (s (m + 1) h).1 ∂Q
      = ∫⁻ h in E, f (stepCode k .left (Z h m, (t m h).2)).1 ∂Q := by
        refine setLIntegral_congr_fun hE fun h hh => ?_
        obtain ⟨e, hn, -⟩ := hon h hh
        simp only [hZj h m le_rfl, Prod.mk.eta]
        rw [hsucc, e, holdOn_notMem hn]
    _ = ∫⁻ h in E, (∫⁻ y, f (stepCode k .left (Z h m, y)).1 ∂(Z h m).2.1.field k) ∂Q := key
    _ = ∫⁻ h in E, (∫⁻ x, f x ∂stepKer k S (s m h).1) ∂Q := by
        refine setLIntegral_congr_fun hE fun h hh => ?_
        obtain ⟨e, hn, hd⟩ := hon h hh
        simp only [hZj h m le_rfl]
        rw [e, lintegral_stepKer_go hS hf hd hn]

theorem measurableSet_lastConn_code : MeasurableSet {z : CodedCursor | lastConn z} :=
  measurableSet_lastConn.preimage (measurable_prodMk_right (y := (0 : HField)))

theorem measurableSet_lastConn_drop : MeasurableSet {z : CodedCursor | lastConn (dropCur z)} :=
  measurableSet_lastConn_code.preimage
    (measurable_fst.prodMk
      ((N8_2FarInv.measurable_dropFar.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))

theorem holdStep_eq_holdOn (k : ℝ) : holdStep k = holdOn {z | lastConn z} k := by
  funext p
  by_cases h : lastConn p.1
  · rw [holdOn_mem (S := {z | lastConn z}) h, holdStep, if_pos h]
  · rw [holdOn_notMem (S := {z | lastConn z}) h, holdStep, if_neg h]

theorem holdFar_eq_holdOn (k : ℝ) : holdFar k = holdOn {z | lastConn (dropCur z)} k := by
  funext p
  by_cases h : lastConn (dropCur p.1)
  · rw [holdOn_mem (S := {z | lastConn (dropCur z)}) h, holdFar, if_pos h]
  · rw [holdOn_notMem (S := {z | lastConn (dropCur z)}) h, holdFar, if_neg h]

/-- Kernels that converge in total variation at almost every point give mixtures that do. -/
theorem tvLe_bind_tendsto {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A] {μ : Measure Z}
    [IsFiniteMeasure μ] {κ' : ℕ → Z → Measure A} {κ : Z → Measure A}
    (hκ' : ∀ n, Measurable (κ' n)) (hκ : Measurable κ)
    (p' : ∀ n z, IsProbabilityMeasure (κ' n z)) (p : ∀ z, IsProbabilityMeasure (κ z))
    {c : ℕ → Z → ℝ≥0∞} (hc : ∀ᵐ z ∂μ, Tendsto (fun n => c n z) atTop (𝓝 0))
    (h : ∀ᵐ z ∂μ, ∀ᶠ n in atTop,
      TVLe (κ' n z) (κ z) (c n z) ∧ TVLe (κ z) (κ' n z) (c n z)) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ n,
      TVLe (μ.bind (κ' n)) (μ.bind κ) (δ n) ∧ TVLe (μ.bind κ) (μ.bind (κ' n)) (δ n) := by
  let F := {f : A → ℝ≥0∞ // Measurable f ∧ ∀ x, f x ≤ 1}
  let I' : ℕ → (A → ℝ≥0∞) → Z → ℝ≥0∞ := fun n f z => ∫⁻ x, f x ∂κ' n z
  let I : (A → ℝ≥0∞) → Z → ℝ≥0∞ := fun f z => ∫⁻ x, f x ∂κ z
  have mI' : ∀ n (f : F), Measurable (I' n f.1) := fun n f =>
    (Measure.measurable_lintegral f.2.1).comp (hκ' n)
  have mI : ∀ f : F, Measurable (I f.1) := fun f => (Measure.measurable_lintegral f.2.1).comp hκ
  let g : ℕ → F → Z → ℝ≥0∞ := fun n f z => (I' n f.1 z - I f.1 z) + (I f.1 z - I' n f.1 z)
  have mg : ∀ n (f : F), Measurable (g n f) := fun n f =>
    ((mI' n f).sub (mI f)).add ((mI f).sub (mI' n f))
  let δ : ℕ → ℝ≥0∞ := fun n => ⨆ f : F, ∫⁻ z, g n f z ∂μ
  have hle : ∀ (ν : Measure A) [IsProbabilityMeasure ν] (f : F), ∫⁻ x, f.1 x ∂ν ≤ 1 := by
    intro ν _ f
    refine (lintegral_mono f.2.2).trans ?_
    simp
  have gle : ∀ n f z, g n f z ≤ 1 := by
    intro n f z
    haveI := p' n z
    haveI := p z
    rcases le_total (I' n f.1 z) (I f.1 z) with hh | hh
    · simp only [g, tsub_eq_zero_of_le hh, zero_add]
      exact tsub_le_self.trans (hle (κ z) f)
    · simp only [g, tsub_eq_zero_of_le hh, add_zero]
      exact tsub_le_self.trans (hle (κ' n z) f)
  refine ⟨δ, ?_, fun n => ⟨fun f hf hf1 => ?_, fun f hf hf1 => ?_⟩⟩
  · rw [ENNReal.tendsto_atTop_zero]
    by_contra hcon
    push_neg at hcon
    obtain ⟨ε, hε, hfreq⟩ := hcon
    have hpick : ∀ n, ∃ f : F, ε < δ n → ε < ∫⁻ z, g n f z ∂μ := by
      intro n
      by_cases hn : ε < δ n
      · obtain ⟨f, hf⟩ := lt_iSup_iff.1 hn
        exact ⟨f, fun _ => hf⟩
      · exact ⟨⟨0, measurable_const, fun _ => zero_le⟩, fun H => absurd H hn⟩
    choose f hf using hpick
    have hz : ∀ᵐ z ∂μ, Tendsto (fun n => g n (f n) z) atTop (𝓝 0) := by
      filter_upwards [hc, h] with z hcz hz
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcz
        (Eventually.of_forall fun n => zero_le) (hz.mono fun n hn => ?_)
      have h1 : I' n (f n).1 z - I (f n).1 z ≤ c n z :=
        tsub_le_iff_left.2 (hn.1 _ (f n).2.1 (f n).2.2)
      have h2 : I (f n).1 z - I' n (f n).1 z ≤ c n z :=
        tsub_le_iff_left.2 (hn.2 _ (f n).2.1 (f n).2.2)
      rcases le_total (I' n (f n).1 z) (I (f n).1 z) with hh | hh
      · simpa only [g, tsub_eq_zero_of_le hh, zero_add] using h2
      · simpa only [g, tsub_eq_zero_of_le hh, add_zero] using h1
    have hlim : Tendsto (fun n => ∫⁻ z, g n (f n) z ∂μ) atTop (𝓝 (∫⁻ _ : Z, 0 ∂μ)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => mg n (f n))
        (fun n => ae_of_all _ fun z => gle n (f n) z) (by simp) hz
    rw [lintegral_zero] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
    obtain ⟨n, hn, hlt⟩ := hfreq N
    exact lt_asymm (hf n hlt) (hN n hn)
  · rw [Measure.lintegral_bind (hκ' n).aemeasurable hf.aemeasurable,
      Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
    refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun f : F => ∫⁻ z, g n f z ∂μ)
      ⟨f, hf, hf1⟩))
    rw [← lintegral_add_left (mI ⟨f, hf, hf1⟩)]
    exact lintegral_mono fun z => le_add_tsub.trans (add_le_add le_rfl le_self_add)
  · rw [Measure.lintegral_bind (hκ' n).aemeasurable hf.aemeasurable,
      Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
    refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun f : F => ∫⁻ z, g n f z ∂μ)
      ⟨f, hf, hf1⟩))
    rw [← lintegral_add_left (mI' n ⟨f, hf, hf1⟩)]
    exact lintegral_mono fun z => le_add_tsub.trans (add_le_add le_rfl le_add_self)

end IGBlueprint.Lib.N8_2Arc
