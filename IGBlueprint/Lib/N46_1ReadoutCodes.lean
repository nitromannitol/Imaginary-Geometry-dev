import IGBlueprint.Lib.N46_1ReadoutDefs
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2

/-! Node 46.1, piece 11 (readout): the decoder is measurable, and on the sampled points of an open
set of the packed plane it gives the three codes of the closure of the set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N29_8 IGBlueprint.Lib.N34_3

/-! ### Measurability -/

theorem measurable_option_elim {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (d : β)
    (g : α → β) (hg : Measurable g) : Measurable (fun o : Option α => o.elim d g) := by
  intro B hB
  have h1 : (fun o : Option α => o.elim d g) ⁻¹' B =
      (if d ∈ B then {none} else ∅) ∪ some '' (g ⁻¹' B) := by
    ext o
    cases o with
    | none => by_cases h : d ∈ B <;> simp [h]
    | some a => by_cases h : d ∈ B <;> simp [h]
  rw [h1]
  refine MeasurableSet.union ?_
    (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hg hB, rfl⟩))
  split_ifs
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · exact MeasurableSet.empty

theorem measurable_armPts (u : ℂ) (i : ℚ × ℚ) :
    Measurable fun s : ℚ → Option Curve => armPts u s i :=
  (measurable_option_elim (packedC u) (fun c : Curve => packedC (value (c.run i.2)))
    (continuous_packedC.measurable.comp
      (N1_1.measurable_value.comp (N1_1.measurable_run _)))).comp (measurable_pi_apply i.1)

theorem measurable_readPts (u : ℂ) (i : (ℚ × ℚ) ⊕ (ℚ × ℚ)) :
    Measurable fun m : RegularPair => readPts u m i := by
  cases i with
  | inl q => exact (measurable_armPts u q).comp (measurable_fst.comp measurable_fst)
  | inr q => exact (measurable_armPts u q).comp (measurable_fst.comp measurable_snd)

theorem measurable_missPts (u : ℂ) (b : ℕ × ℕ) :
    Measurable fun m : RegularPair => missPts (readPts u m) b :=
  Measurable.forall fun i => measurableSet_setOf.1
    (measurableSet_le measurable_const ((measurable_readPts u i).dist measurable_const))

theorem notMem_closure_iff {ι : Type} (w : ι → ℂ) (n : ℕ) :
    nth n ∉ closure (range w) ↔ ∃ k, missPts w (n,k) := by
  constructor
  · intro h
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ h
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k, (missPts_iff w (n,k)).2 ((ball_subset_ball hk.le).trans hb)⟩
  · rintro ⟨k, hk⟩
    exact (missPts_iff w (n,k)).1 hk (mem_ball_self (ratBall_radius (n,k)))

theorem measurable_insidePts (u : ℂ) (n : ℕ) :
    Measurable fun m : RegularPair => insidePts (readPts u m) n := by
  unfold insidePts
  simp only [notMem_closure_iff]
  exact (Measurable.exists fun k => measurable_missPts u _).and
    (measurable_ballChain (measurable_missPts u) _ _).not

theorem measurable_least {Ω : Type} [MeasurableSpace Ω] {M : Ω → ℕ → Prop}
    (hM : ∀ n, Measurable fun x => M x n) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) :
    Measurable fun x => least (M x) c := by
  refine measurable_of_Iio fun a => ?_
  have e : (fun x => least (M x) c) ⁻¹' Iio a =
      {x | (∃ n, M x n ∧ c n < a) ∨ ((∀ n, ¬ M x n) ∧ 0 < a)} := by
    ext x
    have hb : BddBelow {r | ∃ n, M x n ∧ r = c n} :=
      ⟨0, by rintro r ⟨n, -, rfl⟩; exact hc n⟩
    rcases em (∃ n, M x n) with ⟨n, hn⟩ | h
    · have hne : {r | ∃ n, M x n ∧ r = c n}.Nonempty := ⟨c n, n, hn, rfl⟩
      simp only [mem_preimage, mem_Iio, least, mem_setOf_eq, csInf_lt_iff hb hne]
      constructor
      · rintro ⟨r, ⟨m, hm, rfl⟩, h⟩
        exact Or.inl ⟨m, hm, h⟩
      · rintro (⟨m, hm, h⟩ | ⟨h, -⟩)
        · exact ⟨c m, ⟨m, hm, rfl⟩, h⟩
        · exact (h n hn).elim
    · push_neg at h
      have he : {r | ∃ n, M x n ∧ r = c n} = ∅ :=
        eq_empty_of_forall_notMem fun r ⟨m, hm, _⟩ => h m hm
      simp [least, he, h]
  rw [e]
  exact measurableSet_setOf.2 (((Measurable.exists fun n => (hM n).and measurable_const)).or
    ((Measurable.forall fun n => (hM n).not).and measurable_const))

theorem measurable_decode (u : ℂ) : Measurable (decode u) := by
  have hin := measurable_insidePts u
  have hmi : ∀ b, Measurable fun m : RegularPair => missImage (insidePts (readPts u m)) b :=
    fun b => Measurable.forall fun n => (hin n).imp measurable_const
  unfold decode codes
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_iff.2 fun z => measurable_least hin _ fun n => Lib.sdist_nonneg _ _
  · exact measurable_pi_iff.2 fun z => measurable_least hin _ fun n => Lib.sdist_nonneg _ _
  · exact measurable_pi_iff.2 fun z =>
      measurable_least (fun n => (measurable_ballChain hmi _ _).not) _
        fun n => Lib.sdist_nonneg _ _

/-! ### The codes of a domain -/

theorem code_eq (A : Set Sph) (f : ℕ → Sph) (M : ℕ → Prop) (hsubA : ∀ n, M n → f n ∈ A)
    (hd : A ⊆ closure (f '' {n | M n})) (hne : ∃ n, M n) :
    closedCode A = fun z => least M (fun n => sdist z (f n)) := by
  funext z
  have hcz : Continuous fun p => sdist z p :=
    CurveRepMeasurable.continuous_sdist.comp (continuous_const.prodMk continuous_id)
  unfold closedCode least
  have hbA : BddBelow {r | ∃ p ∈ A, r = sdist z p} :=
    ⟨0, by rintro r ⟨p, -, rfl⟩; exact Lib.sdist_nonneg _ _⟩
  have hbM : BddBelow {r | ∃ n, M n ∧ r = sdist z (f n)} :=
    ⟨0, by rintro r ⟨n, -, rfl⟩; exact Lib.sdist_nonneg _ _⟩
  obtain ⟨n, hn⟩ := hne
  apply le_antisymm
  · refine le_csInf ⟨_, n, hn, rfl⟩ ?_
    rintro r ⟨m, hm, rfl⟩
    exact csInf_le hbA ⟨f m, hsubA m hm, rfl⟩
  · refine le_csInf ⟨_, f n, hsubA n hn, rfl⟩ ?_
    rintro r ⟨p, hp, rfl⟩
    have h2 : f '' {n | M n} ⊆
        (fun p => sdist z p) ⁻¹' Ici (sInf {r | ∃ n, M n ∧ r = sdist z (f n)}) := by
      rintro _ ⟨m, hm, rfl⟩
      exact csInf_le hbM ⟨m, hm, rfl⟩
    exact closure_minimal h2 (isClosed_Ici.preimage hcz) (hd hp)

theorem codes_of_domain {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty)
    (hsub : O ⊆ range packedC) (hcl : closure O ⊆ range packedC ∪ {1})
    (h1 : (1:ℂ) ∈ closure O) :
    (closedCode (closure (pt '' O)), closedCode (expPacked '' closure (pt '' O)),
        closedCode (zeroComponent (expPacked '' closure (pt '' O)))ᶜ) =
      codes (fun n => nth n ∈ O) := by
  set M : ℕ → Prop := fun n => nth n ∈ O with hM
  set D0 := nth '' {n | M n} with hD0
  have hd0 : D0 ⊆ O := by
    rintro _ ⟨n, hn, rfl⟩
    exact hn
  have hOD : O ⊆ closure D0 := by
    refine ((TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter hO).trans
      (closure_mono ?_)
    rintro x ⟨hx, n, rfl⟩
    exact ⟨n, hx, rfl⟩
  have hMne : ∃ n, M n := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨_, n, hn, -⟩ := closure_nonempty_iff.1 ⟨x, hOD hx⟩
    exact ⟨n, hn⟩
  have hbd : O ⊆ closedBall 0 2 := by
    intro x hx
    obtain ⟨w, rfl⟩ := hsub hx
    have h2 := abs_squeeze_lt w.re
    have h3 := abs_squeeze_lt w.im
    have h4 := Complex.norm_le_abs_re_add_abs_im (packedC w)
    rw [packedC_re, packedC_im, abs_mul,
      abs_of_pos (by linarith : (0:ℝ) < 1 - |squeeze w.re|)] at h4
    rw [mem_closedBall_zero_iff]
    nlinarith [abs_nonneg (squeeze w.re), abs_nonneg (squeeze w.im)]
  have hKc : IsCompact (closure O) := (isBounded_closedBall.subset hbd).isCompact_closure
  have hpc : closure (pt '' O) = pt '' closure O :=
    le_antisymm (closure_minimal (image_mono subset_closure) (hKc.image continuous_pt).isClosed)
      (image_closure_subset_closure_image continuous_pt)
  have hd1 : closure (pt '' O) ⊆ closure (pt '' D0) := by
    refine closure_minimal ?_ isClosed_closure
    exact (image_mono hOD).trans (image_closure_subset_closure_image continuous_pt)
  have hcont : ContinuousOn expPacked (closure (pt '' O)) := by
    refine (continuousOn_expPacked_gap (packedC ⁻¹' closure O)).mono ?_
    rw [hpc]
    rintro _ ⟨x, hx, rfl⟩
    rcases hcl hx with ⟨w, rfl⟩ | h
    · exact Or.inr ⟨w, hx, rfl⟩
    · rw [mem_singleton_iff.1 h]
      exact Or.inl (Or.inr rfl)
  set Y := expPacked '' closure (pt '' O) with hY
  have hd2 : Y ⊆ closure (expPacked '' (pt '' D0)) :=
    (image_mono hd1).trans (ContinuousOn.image_closure
      (hcont.mono (closure_mono (image_mono hd0))))
  set V := (fun x => value (expPacked (pt x))) '' D0 with hV
  have hval : ∀ x ∈ D0, expPacked (pt x) = pt (value (expPacked (pt x))) := by
    intro x hx
    obtain ⟨v, rfl⟩ := hsub (hd0 hx)
    have : expPacked (pt (packedC v)) = pt (Complex.exp v) := expPacked_packed_gap v
    rw [this]
    rfl
  have himg : expPacked '' (pt '' D0) = pt '' V :=
    (image_image expPacked pt D0).trans ((image_congr hval).trans
      (image_image pt (fun x => value (expPacked (pt x))) D0).symm)
  have hYc : IsClosed Y := by
    have h := (hKc.image continuous_pt)
    rw [← hpc] at h
    exact (h.image_of_continuousOn hcont).isClosed
  have hYV : Y = closure (pt '' V) := by
    refine le_antisymm (himg ▸ hd2) (closure_minimal ?_ hYc)
    rw [← himg]
    exact image_mono ((image_mono hd0).trans subset_closure)
  set E := Complex.exp '' (packedC ⁻¹' O) with hE
  have hEo : IsOpen E := Complex.isOpenMap_exp _ (hO.preimage continuous_packedC)
  have hVE : V ⊆ E := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := hsub (hd0 hx)
    refine ⟨v, hd0 hx, ?_⟩
    show Complex.exp v = value (expPacked (pt (packedC v)))
    rw [show expPacked (pt (packedC v)) = pt (Complex.exp v) from expPacked_packed_gap v]
    rfl
  have hclo : ∀ A : Set ℂ, closure A = pt ⁻¹' closure (pt '' A) := fun A =>
    OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image A
  have hEV : E ⊆ closure V := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hclo, mem_preimage, ← hYV, ← expPacked_packed_gap v]
    exact mem_image_of_mem _ (subset_closure ⟨packedC v, hv, rfl⟩)
  have hpole : pole ∈ Y := by
    rw [← expPacked_one]
    refine mem_image_of_mem _ ?_
    rw [hpc]
    exact ⟨1, h1, rfl⟩
  set W := (closure V)ᶜ with hW
  have hWo : IsOpen W := isClosed_closure.isOpen_compl
  have hYcomp : Yᶜ = pt '' W := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      refine ⟨fun h => (h hpole).elim, ?_⟩
      rintro ⟨w, -, hw⟩
      exact (OnePoint.coe_ne_infty w hw).elim
    | coe w =>
      have h : (OnePoint.some w : Sph) ∈ Y ↔ w ∈ closure V := by
        rw [hclo V, hYV]
        rfl
      constructor
      · intro hw
        exact ⟨w, fun h' => hw (h.2 h'), rfl⟩
      · rintro ⟨x, hx, hxw⟩ hY'
        rw [OnePoint.coe_injective hxw] at hx
        exact hx (h.1 hY')
  set C := connectedComponentIn W 0 with hC
  have hcomp : connectedComponentIn Yᶜ (pt 0) = pt '' C := by
    rw [hYcomp]
    apply Subset.antisymm
    · intro z hz
      set D := connectedComponentIn (pt '' W) (pt 0) with hD
      have hDW : D ⊆ pt '' W := connectedComponentIn_subset _ _
      have h0 : pt 0 ∈ pt '' W := by
        by_contra h
        rw [hD, connectedComponentIn_eq_empty h] at hz
        exact hz
      have h0W : (0:ℂ) ∈ W := by
        obtain ⟨x, hx, hx0⟩ := h0
        rwa [OnePoint.coe_injective hx0] at hx
      obtain ⟨w, -, rfl⟩ := hDW hz
      have hpre : IsPreconnected (pt ⁻¹' D) :=
        isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
          OnePoint.isOpenEmbedding_coe.isOpenMap (hDW.trans (image_subset_range _ _))
      have hsubW : pt ⁻¹' D ⊆ W := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := hDW hx
        rwa [OnePoint.coe_injective hyx] at hy
      exact ⟨w, hpre.subset_connectedComponentIn (mem_connectedComponentIn h0) hsubW hz, rfl⟩
    · by_cases h0 : (0:ℂ) ∈ W
      · exact (isPreconnected_connectedComponentIn.image _
          continuous_pt.continuousOn).subset_connectedComponentIn
          ⟨0, mem_connectedComponentIn h0, rfl⟩ (image_mono (connectedComponentIn_subset _ _))
      · rw [hC, connectedComponentIn_eq_empty h0, image_empty]
        exact empty_subset _
  have hmiss : ∀ b, missImage M b ↔ ratBall b ⊆ W := by
    intro b
    have hr : range (fun n : {n // M n} => value (expPacked (pt (nth n.1)))) = V := by
      ext y
      constructor
      · rintro ⟨⟨n, hn⟩, rfl⟩
        exact ⟨nth n, ⟨n, hn, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨⟨n, hn⟩, rfl⟩
    rw [hW, ← hr, ← missPts_iff]
    exact ⟨fun h n => h n.1 n.2, fun h n hn => h ⟨n, hn⟩⟩
  have hchain : ∀ n, nth n ∈ C ↔ ballChain (missImage M) 0 (nth n) := fun n =>
    ballChain_iff hWo hmiss 0 (nth n)
  have hVC : V ⊆ Cᶜ := fun v hv h => connectedComponentIn_subset _ _ h (subset_closure hv)
  have hdense : Cᶜ ⊆ closure (range nth ∩ Cᶜ) := by
    intro w hw
    have hdr : Dense (range nth) := TopologicalSpace.denseRange_denseSeq ℂ
    by_cases hwW : w ∈ W
    · have hc : connectedComponentIn W w ⊆ Cᶜ := by
        intro x hx hxC
        apply hw
        have e1 := connectedComponentIn_eq hx
        have e2 := connectedComponentIn_eq hxC
        rw [hC, e2, ← e1]
        exact mem_connectedComponentIn hwW
      refine closure_mono ?_ (hdr.open_subset_closure_inter hWo.connectedComponentIn
        (mem_connectedComponentIn hwW))
      exact fun x hx => ⟨hx.2, hc hx.1⟩
    · have hwV : w ∈ closure V := not_not.1 hwW
      have hEC : E ⊆ Cᶜ := fun x hx h => connectedComponentIn_subset _ _ h (hEV hx)
      have h2 : closure E ⊆ closure (range nth ∩ Cᶜ) := by
        refine closure_minimal ((hdr.open_subset_closure_inter hEo).trans
          (closure_mono ?_)) isClosed_closure
        exact fun x hx => ⟨hx.2, hEC hx.1⟩
      exact h2 (closure_mono hVE hwV)
  set M3 : ℕ → Prop := fun n => ¬ ballChain (missImage M) 0 (nth n) with hM3
  have hD3 : pt '' (range nth ∩ Cᶜ) ⊆ (fun n => pt (nth n)) '' {n | M3 n} := by
    rintro _ ⟨_, ⟨⟨n, rfl⟩, hn⟩, rfl⟩
    exact ⟨n, fun h => hn ((hchain n).2 h), rfl⟩
  have hd3 : pt '' Cᶜ ⊆ closure ((fun n => pt (nth n)) '' {n | M3 n}) :=
    (image_mono hdense).trans ((image_closure_subset_closure_image continuous_pt).trans
      (closure_mono hD3))
  have hne3 : ∃ n, M3 n := by
    obtain ⟨n, hn⟩ := hMne
    have hv : value (expPacked (pt (nth n))) ∈ V := ⟨nth n, ⟨n, hn, rfl⟩, rfl⟩
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := closure_nonempty_iff.1 ⟨_, hdense (hVC hv)⟩
    exact ⟨m, fun h => hm ((hchain m).2 h)⟩
  unfold codes zeroComponent
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine code_eq _ (fun n => pt (nth n)) M
      (fun n hn => subset_closure ⟨nth n, hn, rfl⟩) ?_ hMne
    rwa [← image_image pt nth]
  · show closedCode Y = fun z => least M (fun n => sdist z (expPacked (pt (nth n))))
    refine code_eq _ (fun n => expPacked (pt (nth n))) M
      (fun n hn => mem_image_of_mem _ (subset_closure ⟨nth n, hn, rfl⟩)) ?_ hMne
    have e : (fun n => expPacked (pt (nth n))) '' {n | M n} = expPacked '' (pt '' D0) := by
      rw [hD0, image_image, image_image]
    rw [e]
    exact hd2
  · show closedCode (connectedComponentIn Yᶜ (pt 0))ᶜ =
      fun z => least M3 (fun n => sdist z (pt (nth n)))
    rw [hcomp]
    refine code_eq _ (fun n => pt (nth n)) M3 ?_ ?_ hne3
    · rintro n hn ⟨x, hx, hxn⟩
      rw [OnePoint.coe_injective hxn] at hx
      exact hn ((hchain n).1 hx)
    · intro z hz
      induction z using OnePoint.rec with
      | infty =>
        have h2 : pt '' V ⊆ closure ((fun n => pt (nth n)) '' {n | M3 n}) :=
          (image_mono hVC).trans hd3
        rw [hYV] at hpole
        exact closure_minimal h2 isClosed_closure hpole
      | coe w => exact hd3 ⟨w, fun h => hz ⟨w, h, rfl⟩, rfl⟩

end IGBlueprint.Lib.N46_1
