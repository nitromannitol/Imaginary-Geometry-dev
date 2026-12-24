import IGBlueprint.Lib.N78_MufJtp

/-!
# Node 78.1, `LawStep`, part (a): `LensStep`

`free_first`, `free_second` are about almost every fixed held path. `PlaneLaw` is about almost every pair, so the event must be measurable (`free_null`).
`TipLawMeas` is the one thing which is used for this and is not proved here: the law of the rest in the lens of the tip is measurable in the pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

/-- The law of the rest of the chord in the lens of the tip is measurable in the pair. -/
def TipLawMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) [IsProbabilityMeasure P], p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
  ∀ k m₀ : ℕ, AEMeasurable (fun x : DirectedPair => tipLaw p x.2 m₀ (orderedPrefix x.1 (u - (k : ℝ))) x.1)
    (P.restrict {x : DirectedPair | m₀ ∈ lensIdx x.2 ∧ TipIn x.2 m₀ (orderedPrefix x.1 (u - (k : ℝ)))})

section Abstract

variable {X V : Type} [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X}

theorem aem_ite {s : Set X} (hs : NullMeasurableSet s μ) {f g : X → V} (hf : AEMeasurable f (μ.restrict s)) (hg : AEMeasurable g (μ.restrict sᶜ)) :
    AEMeasurable (fun x => if x ∈ s then f x else g x) μ := by
  have h1 : AEMeasurable (fun x => if x ∈ s then f x else g x) (μ.restrict s) := hf.congr (by
    filter_upwards [ae_restrict_mem₀ hs] with x hx using (ite_eq_left hx).symm)
  have h2 : AEMeasurable (fun x => if x ∈ s then f x else g x) (μ.restrict sᶜ) := hg.congr (by
    filter_upwards [ae_restrict_mem₀ hs.compl] with x hx using (ite_eq_right hx).symm)
  have h3 := aemeasurable_union_iff.2 ⟨h1, h2⟩
  rwa [union_compl_self, Measure.restrict_univ] at h3

theorem eq_null [StandardBorelSpace V] {t : Set X} (ht : NullMeasurableSet t μ) {F G : X → Measure V} (hF : Measurable F) (h1 : ∀ x, IsProbabilityMeasure (F x))
    (hG : AEMeasurable G (μ.restrict t)) : NullMeasurableSet {x | x ∈ t → F x = G x} μ := by
  refine (ht.compl.union (meas_law_eq hF hG.measurable_mk h1).nullMeasurableSet).congr ?_
  filter_upwards [(ae_restrict_iff'₀ ht).1 hG.ae_eq_mk] with x hx
  refine propext ⟨fun h hxt => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact (h hxt).elim
    · exact (show F x = hG.mk G x from h).trans (hx hxt).symm
  · by_cases hxt : x ∈ t
    · exact Or.inr (show F x = hG.mk G x from (h hxt).trans (hx hxt))
    · exact Or.inl hxt

theorem indep_map {κ : Measure X} [IsProbabilityMeasure κ] {W : X → ℕ → V} (hW : Measurable W) :
    iIndepFun (fun (n : ℕ) (z : ℕ → V) => z n) (κ.map W) ↔ iIndepFun (fun (n : ℕ) x => W x n) κ := by
  have : IsProbabilityMeasure (κ.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hn : ∀ n, Measurable fun x => W x n := fun n => (measurable_pi_apply n).comp hW
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun n => measurable_pi_apply n, iIndepFun_iff_map_fun_eq_infinitePi_map hn]
  have e1 : (κ.map W).map (fun (z : ℕ → V) (n : ℕ) => z n) = κ.map fun x n => W x n := Measure.map_id
  have e2 : ∀ n, (κ.map W).map (fun z : ℕ → V => z n) = κ.map fun x => W x n := fun n => Measure.map_map (measurable_pi_apply n) hW
  rw [e1]
  simp only [e2]

end Abstract

variable {p : PairParameters} {P : Measure DirectedPair} [IsProbabilityMeasure P]

/-- The lens `n` is one of the lenses in question. -/
def InMid (j : Bool) (s : ℝ) (m n : ℕ) (x : DirectedPair) : Prop := m ∈ lensIdx (pr x j) ∧ n ∈ Mid (pr x j) m j (orderedPrefix x.1 s)

theorem idx_joint (hR : OrderedResampling p P) (j : Bool) (n : ℕ) : NullMeasurableSet {x : DirectedPair | n ∈ lensIdx (pr x j)} P := (joint_chart hR j n).1

theorem mid_null (hp : p.good) (hR : OrderedResampling p P) (j : Bool) {s : ℝ} (hS : AEMeasurable (fun x : DirectedPair => orderedPrefix x.1 s) P) (m n : ℕ) :
    NullMeasurableSet {x | InMid j s m n x} P := by
  have h1 := later_null hp hR j n m
  cases j
  · refine h1.congr (ae_of_all _ fun x => propext ?_)
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2, fun h' => by cases h'⟩, fun h => ⟨h.2.1, h.1, h.2.2.1⟩⟩
  · have h2 := (tip_joint hR true n hS).1
    have h3 : NullMeasurableSet (⋃ m₀ : ℕ, {x : DirectedPair | m₀ ∈ lensIdx (pr x true) ∧ TipIn (pr x true) m₀ (orderedPrefix x.1 s)} ∩
        {x : DirectedPair | m₀ ∈ lensIdx (pr x true) ∧ Later (pr x true) m₀ n}) P :=
      .iUnion fun m₀ => (tip_joint hR true m₀ hS).1.inter (later_null hp hR true m₀ n)
    refine (h1.inter (h2.union h3)).congr (ae_of_all _ fun x => propext ?_)
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩
      refine ⟨a2.1, a1, a2.2, fun _ => ?_⟩
      rcases a3 with a3 | a3
      · exact Or.inl a3.2
      · obtain ⟨m₀, b1, b2⟩ := mem_iUnion.1 a3
        exact Or.inr ⟨m₀, b1.1, b1.2, b2.2⟩
    · rintro ⟨a1, a2, a3, a4⟩
      refine ⟨⟨a2, a1, a3⟩, ?_⟩
      rcases a4 rfl with a4 | ⟨m₀, b1, b2, b3⟩
      · exact Or.inl ⟨a2, a4⟩
      · exact Or.inr (mem_iUnion.2 ⟨m₀, ⟨b1, b2⟩, b1, b3⟩)

/-- The chords in question, read from one pair. -/
def rd (j : Bool) (s : ℝ) (m : ℕ) (y : DirectedPair) (n : ℕ) : Curve :=
  if InMid j s m n y then fam (pr y j) j (orderedPrefix y.1 s) n (pr y (!j)) else default

theorem rest_joint (hR : OrderedResampling p P) {s : ℝ} (hS : AEMeasurable (fun x : DirectedPair => orderedPrefix x.1 s) P) (n : ℕ) :
    AEMeasurable (fun x : DirectedPair => restT x.2 n (orderedPrefix x.1 s) x.1)
      (P.restrict {x : DirectedPair | n ∈ lensIdx x.2 ∧ TipIn x.2 n (orderedPrefix x.1 s)}) := by
  obtain ⟨h1, h2⟩ := tip_joint hR true n hS
  obtain ⟨-, h3, -⟩ := joint_chart hR true n
  set ν := P.restrict {x : DirectedPair | n ∈ lensIdx x.2 ∧ TipIn x.2 n (orderedPrefix x.1 s)} with hν
  have h3' : AEMeasurable (fun x : DirectedPair => allT x.2 x.1 n) ν := h3.mono_measure Measure.restrict_le_self
  have h2' : AEMeasurable (fun x : DirectedPair => tipAt x.2 n (orderedPrefix x.1 s)) ν := h2
  refine ⟨_, N78_Mhg.past_meas h3'.measurable_mk h2'.measurable_mk, ?_⟩
  filter_upwards [h3'.ae_eq_mk, h2'.ae_eq_mk, ae_restrict_mem₀ h1] with x a b c
  rw [← a, ← b]
  have c1 : n ∈ lensIdx x.2 := c.1
  simp only [restT, headT, allT, c1, ite_true]

theorem rd_aem (hp : p.good) (hR : OrderedResampling p P) (j : Bool) {s : ℝ} (hS : AEMeasurable (fun x : DirectedPair => orderedPrefix x.1 s) P) (m : ℕ) :
    AEMeasurable (rd j s m) P := by
  refine aemeasurable_pi_iff.2 fun n => ?_
  have hM := mid_null hp hR j hS m n
  refine aem_ite hM ?_ aemeasurable_const
  have h3 : AEMeasurable (fun x => allT (pr x j) (pr x (!j)) n) P := (joint_chart hR j n).2.1
  have hall : ∀ᵐ x ∂P.restrict {x | InMid j s m n x}, n ∈ lensIdx (pr x j) := (ae_restrict_mem₀ hM).mono fun x hx => hx.2.1
  cases j
  · refine (h3.mono_measure Measure.restrict_le_self).congr (hall.mono fun x hx => ?_)
    simp only [allT, hx, fam, ite_true, Bool.false_eq_true, false_and, ite_false]
  · have hT := (tip_joint hR true n hS).1
    have hle : (P.restrict {x | InMid true s m n x}).restrict {x : DirectedPair | n ∈ lensIdx (pr x true) ∧ TipIn (pr x true) n (orderedPrefix x.1 s)} ≤
        P.restrict {x : DirectedPair | n ∈ lensIdx (pr x true) ∧ TipIn (pr x true) n (orderedPrefix x.1 s)} := Measure.restrict_mono_measure Measure.restrict_le_self _
    have h := aem_ite (μ := P.restrict {x | InMid true s m n x}) (hT.mono_ac Measure.restrict_le_self.absolutelyContinuous) ((rest_joint hR hS n).mono_measure hle)
      ((h3.mono_measure Measure.restrict_le_self).mono_measure Measure.restrict_le_self)
    refine h.congr (hall.mono fun x hx => ?_)
    by_cases ht : TipIn (pr x true) n (orderedPrefix x.1 s)
    · simp only [mem_ofPred_eq, hx, ht, fam, and_self, ite_true]; rfl
    · simp only [mem_ofPred_eq, hx, ht, fam, allT, and_false, ite_true, ite_false]

theorem law_aem (hm : TipLawMeas) (hp : p.good) (hR : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) (j : Bool) (k m n : ℕ)
    (hS : AEMeasurable (fun x : DirectedPair => orderedPrefix x.1 (u - (k : ℝ))) P) :
    AEMeasurable (fun x : DirectedPair => famLaw p (pr x j) j (orderedPrefix x.1 (u - (k : ℝ))) (pr x (!j)) n) (P.restrict {x | InMid j (u - (k : ℝ)) m n x}) := by
  cases j
  · refine aemeasurable_const (b := chordal p.q (movingWord p false)) |>.congr (ae_of_all _ fun x => ?_)
    simp only [famLaw, Bool.false_eq_true, false_and, ite_false]
  · have hM := mid_null hp hR true hS m n
    have hT := (tip_joint hR true n hS).1
    have hall : ∀ᵐ x ∂P.restrict {x | InMid true (u - (k : ℝ)) m n x}, n ∈ lensIdx (pr x true) := (ae_restrict_mem₀ hM).mono fun x hx => hx.2.1
    have hle : (P.restrict {x | InMid true (u - (k : ℝ)) m n x}).restrict {x : DirectedPair | n ∈ lensIdx (pr x true) ∧ TipIn (pr x true) n (orderedPrefix x.1 (u - (k : ℝ)))} ≤
        P.restrict {x : DirectedPair | n ∈ lensIdx (pr x true) ∧ TipIn (pr x true) n (orderedPrefix x.1 (u - (k : ℝ)))} := Measure.restrict_mono_measure Measure.restrict_le_self _
    have h := aem_ite (μ := P.restrict {x | InMid true (u - (k : ℝ)) m n x}) (hT.mono_ac Measure.restrict_le_self.absolutelyContinuous) ((hm p P hp hR u hu k n).mono_measure hle)
      (aemeasurable_const (b := chordal p.q (movingWord p true)))
    refine h.congr (hall.mono fun x hx => ?_)
    by_cases ht : TipIn (pr x true) n (orderedPrefix x.1 (u - (k : ℝ)))
    · simp only [mem_ofPred_eq, hx, ht, famLaw, and_self, ite_true]; rfl
    · simp only [mem_ofPred_eq, hx, ht, famLaw, and_false, ite_false]

/-- **The event of `PlaneLaw` is measurable.** -/
theorem free_null (hkm : KeptMeas) (hm : TipLawMeas) (hp : p.good) (hR : OrderedResampling p P) {u : ℝ} (hu : SingleTips P u) (j : Bool) (k m : ℕ) :
    NullMeasurableSet {x : DirectedPair | m ∈ lensIdx (pr x j) → Free p j m (pr x j) (orderedPrefix x.1 (u - (k : ℝ))) (pr x (!j))
      (redraw P j (u - (k : ℝ)) m (kept j (u - (k : ℝ)) m x))} P := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  set s := u - (k : ℝ) with hs
  have hk : AEMeasurable (kept j s m) P := hkm p P hp hR u hu j k m
  have hS : AEMeasurable (fun x : DirectedPair => orderedPrefix x.1 s) P := measurable_snd.fst.comp_aemeasurable hk
  have hW := rd_aem hp hR j hS m
  set W₀ := hW.mk _ with hW₀
  have mW : Measurable W₀ := hW.measurable_mk
  set O₀ := hk.mk _ with hO₀
  have hmk : IsMarkovKernel (redraw P j s m) := by unfold redraw; infer_instance
  set ρ : DirectedPair → Measure (ℕ → Curve) := fun x => (redraw P j s m (O₀ x)).map W₀ with hρ
  have hpρ : ∀ x, IsProbabilityMeasure (ρ x) := fun x => (Measure.isProbabilityMeasure_map_iff mW.aemeasurable).2 inferInstance
  have mρ : Measurable ρ := (Measure.measurable_map _ mW).comp ((redraw P j s m).measurable.comp hk.measurable_mk)
  have mρn : ∀ n : ℕ, Measurable fun x => (ρ x).map fun z => z n := fun n => (Measure.measurable_map _ (measurable_pi_apply n)).comp mρ
  have hN : NullMeasurableSet ({x | m ∈ lensIdx (pr x j)}ᶜ ∪ ((⋂ n : ℕ, {x | x ∈ {x | InMid j s m n x} → (ρ x).map (fun z => z n) =
      famLaw p (pr x j) j (orderedPrefix x.1 s) (pr x (!j)) n}) ∩ {x | iIndepFun (fun (n : ℕ) (z : ℕ → Curve) => z n) (ρ x)})) P :=
    (idx_joint hR j m).compl.union ((NullMeasurableSet.iInter fun n => eq_null (mid_null hp hR j hS m n) (mρn n)
      (fun x => (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).2 inferInstance) (law_aem hm hp hR hu j k m n hS)).inter
        (meas_indep mρ hpρ).nullMeasurableSet)
  refine hN.congr ?_
  filter_upwards [ae_of_ae_map hk (redraw_same hk hW.ae_eq_mk), hk.ae_eq_mk] with x hsame hx
  rw [hx] at hsame ⊢
  set κ := redraw P j s m (O₀ x) with hκ
  have hpκ : IsProbabilityMeasure κ := inferInstance
  have key : m ∈ lensIdx (pr x j) → ∀ᵐ y ∂κ, ∀ n, (n ∈ Mid (pr x j) m j (orderedPrefix x.1 s) → fam (pr x j) j (orderedPrefix x.1 s) n (pr y (!j)) = W₀ y n) ∧
      (n ∉ Mid (pr x j) m j (orderedPrefix x.1 s) → default = W₀ y n) := by
    intro hmx
    filter_upwards [hsame] with y hy n
    have h1 : kept j s m y = kept j s m x := hy.1.trans hx.symm
    have h2 : pr y j = pr x j := congrArg Prod.fst h1
    have h3 : orderedPrefix y.1 s = orderedPrefix x.1 s := congrArg (fun q : Curve × Curve × Curve => q.2.1) h1
    have h4 : rd j s m y n = W₀ y n := congrFun hy.2 n
    rw [← h4]
    unfold rd InMid
    rw [h2, h3]
    exact ⟨fun hn => (ite_eq_left ⟨hmx, hn⟩).symm, fun hn => (ite_eq_right fun h => hn h.2).symm⟩
  have hWn : ∀ n, Measurable fun y => W₀ y n := fun n => (measurable_pi_apply n).comp mW
  have hρn : ∀ n, (ρ x).map (fun z => z n) = κ.map fun y => W₀ y n := fun n => Measure.map_map (measurable_pi_apply n) mW
  refine propext ⟨?_, ?_⟩
  · rintro (h | ⟨h1, h2⟩) hmx
    · exact (h hmx).elim
    have h3 := (indep_map mW).1 h2
    have hk' := key hmx
    refine ⟨fun n hn => ?_, ?_⟩
    · have e : (fun y => fam (pr x j) j (orderedPrefix x.1 s) n (pr y (!j))) =ᵐ[κ] fun y => W₀ y n := hk'.mono fun y hy => (hy n).1 hn
      exact ⟨(hWn n).aemeasurable.congr e.symm, (Measure.map_congr e).trans ((hρn n).symm.trans (mem_iInter.1 h1 n ⟨hmx, hn⟩))⟩
    · exact (h3.precomp (g := fun n : Mid (pr x j) m j (orderedPrefix x.1 s) => (n : ℕ)) Subtype.val_injective).congr fun n =>
        hk'.mono fun y hy => ((hy n).1 n.2).symm
  · intro h
    by_cases hmx : m ∈ lensIdx (pr x j)
    swap
    · exact Or.inl hmx
    obtain ⟨h1, h2⟩ := h hmx
    have hk' := key hmx
    refine Or.inr ⟨mem_iInter.2 fun n hn => ?_, (indep_map mW).2 ?_⟩
    · have e : (fun y => fam (pr x j) j (orderedPrefix x.1 s) n (pr y (!j))) =ᵐ[κ] fun y => W₀ y n := hk'.mono fun y hy => (hy n).1 hn.2
      exact (hρn n).trans ((Measure.map_congr e).symm.trans (h1 n hn.2).2)
    · have h3 : iIndepFun (fun (n : ℕ) (y : DirectedPair) => if n ∈ Mid (pr x j) m j (orderedPrefix x.1 s) then
          fam (pr x j) j (orderedPrefix x.1 s) n (pr y (!j)) else default) κ :=
        indep_extend (I := Mid (pr x j) m j (orderedPrefix x.1 s)) (d := default)
          (h2.congr fun n => ae_of_all _ fun y => (ite_eq_left n.2).symm) fun n hn y => ite_eq_right hn
      refine h3.congr fun n => hk'.mono fun y hy => ?_
      by_cases hn : n ∈ Mid (pr x j) m j (orderedPrefix x.1 s)
      · exact (ite_eq_left hn).trans ((hy n).1 hn)
      · exact (ite_eq_right hn).trans ((hy n).2 hn)

/-- **Part (a)**, from the measurability of the law in the lens of the tip. -/
theorem lensStep_of (hm : TipLawMeas) : LensStep := by
  intro hTip hkm p P _ hp hR u hu j k m
  obtain ⟨K, hK, hPK, hfr⟩ := exists_frame hkm hp hR hu j k m
  have hμ : IsProbabilityMeasure (P.map fun x => pr x j) := (Measure.isProbabilityMeasure_map_iff (measurable_pr j).aemeasurable).2 inferInstance
  refine from_fibre (meas_ta j) (meas_sg j) (sg_ta j) hPK (free_null hkm hm hp hR hu j k m) ?_
  filter_upwards [hfr] with A F
  by_cases hmA : m ∈ lensIdx A
  swap
  · refine ae_of_all _ fun b h => ?_
    have e1 : pr (sg j (A, b)) j = A := by cases j <;> rfl
    rw [e1] at h
    exact (hmA h).elim
  cases j
  · exact (free_first hp F hmA).mono fun b hb _ => hb
  · exact (free_second hTip hp F hmA).mono fun b hb _ => hb

end IGBlueprint.Lib.N78_Muf
