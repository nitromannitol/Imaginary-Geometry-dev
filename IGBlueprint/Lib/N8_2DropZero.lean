/-
Node 8.2: a mark of weight zero at the head of a side can be removed. The field of the word is
unchanged, and the coupled stage of the smaller word is the stage of the larger one with the
corresponding force path forgotten.
-/
import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N62_4NormJoint
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N5_3ExteriorWord

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib

/-- `w'` is `w` with `δ s ≤ 1` marks of weight zero removed from the head of each side `s`. -/
structure HeadDrop (δ : Side → ℕ) (w w' : Word) : Prop where
  le_one : ∀ s, δ s ≤ 1
  drop : ∀ s, w'.atSide s = (w.atSide s).drop (δ s)
  len : ∀ s, (w.atSide s).length = (w'.atSide s).length + δ s
  zero : ∀ s, ∀ p ∈ (w.atSide s).take (δ s), p.2 = 0

theorem DropZero.headDrop {s : Side} {w w' : Word} (h : DropZero s w w') :
    ∃ δ : Side → ℕ, HeadDrop δ w w' := by
  classical
  have key : ∀ t, ∃ d : ℕ, d ≤ 1 ∧ w'.atSide t = (w.atSide t).drop d ∧
      (w.atSide t).length = (w'.atSide t).length + d ∧
      ∀ p ∈ (w.atSide t).take d, p.2 = 0 := by
    intro t
    have ht : w.atSide t = w'.atSide t ∨ ∃ x, w.atSide t = (x,0) :: w'.atSide t := by
      have ho : t = s ∨ t = s.opp := by cases s <;> cases t <;> simp [Side.opp]
      rcases ho with rfl | rfl
      · exact h.1.imp id fun e => ⟨0, e⟩
      · exact h.2
    rcases ht with e | ⟨x, e⟩
    · exact ⟨0, zero_le_one, by rw [e, List.drop_zero], by rw [e, Nat.add_zero], by simp⟩
    · refine ⟨1, le_rfl, by rw [e]; rfl, by rw [e]; rfl, fun p hp => ?_⟩
      rw [e] at hp
      simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hp
      rw [hp]
  choose δ h1 h2 h3 h4 using key
  exact ⟨δ, h1, h2, h3, h4⟩

theorem HeadDrop.cum {δ : Side → ℕ} {w w' : Word} (h : HeadDrop δ w w') (s : Side) (r : ℝ) :
    w.cum s r = w'.cum s r := by
  have key : ∀ l : List (ℝ × ℝ), (∑ i : Fin l.length, if |(l.get i).1| ≤ r then (l.get i).2 else 0)
      = (l.map fun p => if |p.1| ≤ r then p.2 else 0).sum := fun l =>
    Fin.sum_univ_fun_getElem l fun p => if |p.1| ≤ r then p.2 else 0
  unfold Word.cum
  simp only [key]
  conv_lhs => rw [← List.take_append_drop (δ s) (w.atSide s)]
  rw [List.map_append, List.sum_append, ← h.drop s]
  have h0 : (((w.atSide s).take (δ s)).map fun p => if |p.1| ≤ r then p.2 else 0).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [h.zero s p hp, ite_self]
  rw [h0, zero_add]

theorem HeadDrop.field {δ : Side → ℕ} {w w' : Word} (h : HeadDrop δ w w') (k : ℝ)
    (hw : w.ordered) (hw' : w'.ordered) : w.field k = w'.field k :=
  N5_3.word_field_eq_of_cum hw hw' fun s r _ => h.cum s r

theorem field_dropZero {k : ℝ} (hk : 0 < k) {s : Side} {w w' : Word} (h : DropZero s w w')
    (hw : w.ordered) (hw' : w'.ordered) : w.field k = w'.field k := by
  obtain ⟨δ, hd⟩ := h.headDrop
  exact hd.field k hw hw'

/-! ### The stage with the removed paths forgotten -/

/-- All paths of the record are continuous. -/
def ContStage (a : Stage) : Prop := Continuous a.W ∧ ∀ s i, Continuous (a.V s i)

private def bad : ℝ≥0 → ℝ := fun t => if t = 0 then 1 else 0

private theorem not_continuous_bad : ¬ Continuous bad := by
  intro h
  have h1 : Tendsto bad (𝓝[>] (0 : ℝ≥0)) (𝓝 (bad 0)) :=
    (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto bad (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [bad, (show 0 < t from ht).ne']
  have h3 := tendsto_nhds_unique h1 h2
  simp [bad] at h3

open Classical in
/-- Forget `δ s` force paths on side `s`; `n s` is the number of marks that remain. The last
branch only keeps the map measurable for the observation σ-field. -/
def dropStage (δ n : Side → ℕ) (a : Stage) : Stage :=
  { a with V := fun s i => if i < n s ∨ ContStage a then a.V s (i + δ s) else bad }

theorem contStage_dropStage (δ n : Side → ℕ) (a : Stage) :
    ContStage (dropStage δ n a) ↔ ContStage a := by
  classical
  constructor
  · intro h
    by_contra hc
    refine not_continuous_bad ?_
    have h1 := h.2 Side.left (n Side.left)
    have he : (dropStage δ n a).V Side.left (n Side.left) = bad := by
      change (if _ then _ else _) = _
      rw [if_neg]
      rintro (h' | h')
      · exact lt_irrefl _ h'
      · exact hc h'
    rwa [he] at h1
  · intro h
    refine ⟨h.1, fun s i => ?_⟩
    have he : (dropStage δ n a).V s i = a.V s (i + δ s) := if_pos (Or.inr h)
    rw [he]
    exact h.2 s _

theorem measurable_dropStage (δ n : Side → ℕ) : Measurable (dropStage δ n) := by
  classical
  have hbase : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
    comap_measurable _
  have hD : Measurable fun a : Stage => a.toDrive := hbase.fst
  have hobs : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  have hq := hobs.comp hD
  have hW : Measurable fun a : Stage => a.W := hq.fst
  have hV : Measurable fun a : Stage => a.V := hq.snd.fst
  have hlife : Measurable fun a : Stage => a.life := hq.snd.snd.fst
  have hdec : Measurable fun a : Stage => decide (ContStage a) := by
    have h : Measurable fun a : Stage =>
        decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) := hq.snd.snd.snd
    have e : (fun a : Stage => decide (ContStage a)) =
        fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
      funext fun _ => decide_eq_decide.2 Iff.rfl
    rw [e]
    exact h
  have hcont : MeasurableSet {a : Stage | ContStage a} := by
    have h := hdec (measurableSet_singleton true)
    simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using h
  have hV' : Measurable fun a : Stage => (dropStage δ n a).V := by
    refine Measurable.of_eval fun s => Measurable.of_eval fun i => ?_
    have hs : Measurable fun a : Stage => a.V s (i + δ s) :=
      (measurable_pi_apply (i + δ s)).comp ((measurable_pi_apply s).comp hV)
    by_cases hi : i < n s
    · have e : (fun a : Stage => (dropStage δ n a).V s i) = fun a : Stage => a.V s (i + δ s) :=
        funext fun a => by simp [dropStage, hi]
      rw [e]
      exact hs
    · have e : (fun a : Stage => (dropStage δ n a).V s i) =
          fun a : Stage => if ContStage a then a.V s (i + δ s) else bad :=
        funext fun a => by
          by_cases h : ContStage a <;> simp [dropStage, hi, h]
      rw [e]
      exact Measurable.ite hcont hs measurable_const
  have hdrive : Measurable fun a : Stage => (dropStage δ n a).toDrive := by
    refine measurable_comap_iff.2 ?_
    change Measurable fun a : Stage => (a.W, (dropStage δ n a).V, a.life,
      decide (Continuous (dropStage δ n a).W ∧
        ∀ s i, Continuous ((dropStage δ n a).V s i)))
    refine hW.prodMk (hV'.prodMk (hlife.prodMk ?_))
    have e : (fun a : Stage => decide (Continuous (dropStage δ n a).W ∧
          ∀ s i, Continuous ((dropStage δ n a).V s i))) =
        fun a : Stage => decide (ContStage a) :=
      funext fun a => decide_eq_decide.2 (contStage_dropStage δ n a)
    rw [e]
    exact hdec
  refine measurable_comap_iff.2 ?_
  change Measurable fun a : Stage => ((dropStage δ n a).toDrive, a.η, decide (Continuous a.η))
  exact hdrive.prodMk hbase.snd

/-! ### The coupled law of the smaller word -/

theorem coupled_drop {k : ℝ} (hk : 0 < k) {w w' : Word} (hw : w.ordered) (hw' : w'.ordered)
    {δ : Side → ℕ} (hd : HeadDrop δ w w') :
    coupled k w' = (coupled k w).map
      (Prod.map (dropStage δ fun s => (w'.atSide s).length) id) := by
  classical
  set n : Side → ℕ := fun s => (w'.atSide s).length with hn
  have hlenL : w.left.length = w'.left.length + δ .left := hd.len .left
  have hlenR : w.right.length = w'.right.length + δ .right := hd.len .right
  have hgetL : ∀ (i : ℕ) (hi : i < w'.left.length),
      w'.left[i] = w.left[i + δ .left]'(by omega) := by
    intro i hi
    have he : w'.left = w.left.drop (δ .left) := hd.drop .left
    simp only [he, List.getElem_drop, Nat.add_comm]
  have hgetR : ∀ (i : ℕ) (hi : i < w'.right.length),
      w'.right[i] = w.right[i + δ .right]'(by omega) := by
    intro i hi
    have he : w'.right = w.right.drop (δ .right) := hd.drop .right
    simp only [he, List.getElem_drop, Nat.add_comm]
  let eL : Fin w'.left.length ↪o Fin w.left.length :=
    OrderEmbedding.ofStrictMono (fun i => ⟨i.val + δ .left, by omega⟩)
      (fun a b h => Fin.mk_lt_mk.2 (Nat.add_lt_add_right h _))
  let eR : Fin w'.right.length ↪o Fin w.right.length :=
    OrderEmbedding.ofStrictMono (fun i => ⟨i.val + δ .right, by omega⟩)
      (fun a b h => Fin.mk_lt_mk.2 (Nat.add_lt_add_right h _))
  have hzL : ∀ i, i ∉ range eL → w.ρL i = 0 := by
    intro i hi
    have hlt : i.val < δ .left := by
      by_contra hc
      have h1 := i.isLt
      refine hi ⟨⟨i.val - δ .left, by omega⟩, Fin.ext ?_⟩
      show i.val - δ .left + δ .left = i.val
      omega
    refine hd.zero .left _ (List.mem_take_iff_getElem.2 ⟨i.val, ?_, rfl⟩)
    exact lt_min hlt i.isLt
  have hzR : ∀ i, i ∉ range eR → w.ρR i = 0 := by
    intro i hi
    have hlt : i.val < δ .right := by
      by_contra hc
      have h1 := i.isLt
      refine hi ⟨⟨i.val - δ .right, by omega⟩, Fin.ext ?_⟩
      show i.val - δ .right + δ .right = i.val
      omega
    refine hd.zero .right _ (List.mem_take_iff_getElem.2 ⟨i.val, ?_, rfl⟩)
    exact lt_min hlt i.isLt
  have hxL : (fun j => w.xL (eL j)) = w'.xL := funext fun j =>
    (congrArg Prod.fst (hgetL j.val j.isLt)).symm
  have hxR : (fun j => w.xR (eR j)) = w'.xR := funext fun j =>
    (congrArg Prod.fst (hgetR j.val j.isLt)).symm
  have hρL : (fun j => w.ρL (eL j)) = w'.ρL := funext fun j =>
    (congrArg Prod.snd (hgetL j.val j.isLt)).symm
  have hρR : (fun j => w.ρR (eR j)) = w'.ρR := funext fun j =>
    (congrArg Prod.snd (hgetR j.val j.isLt)).symm
  have hsum : ∀ (t : Side) (f : ℝ → ℝ),
      ((w.atSide t).map fun p => f p.1 * p.2).sum =
        ((w'.atSide t).map fun p => f p.1 * p.2).sum := by
    intro t f
    conv_lhs => rw [← List.take_append_drop (δ t) (w.atSide t)]
    rw [List.map_append, List.sum_append, ← hd.drop t]
    have h0 : (((w.atSide t).take (δ t)).map fun p => f p.1 * p.2).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      rw [hd.zero t p hp, mul_zero]
    rw [h0, zero_add]
  have hsumL : ∀ f : ℝ → ℝ, (∑ i, f (w.xL i) * w.ρL i) = ∑ i, f (w'.xL i) * w'.ρL i := by
    intro f
    have h1 := Fin.sum_univ_fun_getElem w.left fun p => f p.1 * p.2
    have h2 := Fin.sum_univ_fun_getElem w'.left fun p => f p.1 * p.2
    exact h1.trans ((hsum .left f).trans h2.symm)
  have hsumR : ∀ f : ℝ → ℝ, (∑ i, f (w.xR i) * w.ρR i) = ∑ i, f (w'.xR i) * w'.ρR i := by
    intro f
    have h1 := Fin.sum_univ_fun_getElem w.right fun p => f p.1 * p.2
    have h2 := Fin.sum_univ_fun_getElem w'.right fun p => f p.1 * p.2
    exact h1.trans ((hsum .right f).trans h2.symm)
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, hgen⟩, hae⟩, hlaw⟩ := N37_3.coupled_spec hk hw
  letI := hP
  set X' : e.space → Stage := fun ω => dropStage δ n (X ω) with hX'
  have hwE := N1_1.evo_congr (xL' := w'.xL) (xR' := w'.xR) (ρL' := w'.ρL) (ρR' := w'.ρR)
    hxL hxR hρL hρR (hC.1.compEmb eL eR hzL hzR)
  have hVL : (fun (j : Fin w'.left.length) t ω => (X ω).toDrive.left w (eL j) t) =
      fun j t ω => (X' ω).toDrive.left w' j t := by
    funext j t ω
    have he : (X' ω).V .left j.val = (X ω).V .left (j.val + δ .left) := if_pos (Or.inl j.isLt)
    exact (congrFun he t).symm
  have hVR : (fun (j : Fin w'.right.length) t ω => (X ω).toDrive.right w (eR j) t) =
      fun j t ω => (X' ω).toDrive.right w' j t := by
    funext j t ω
    have he : (X' ω).V .right j.val = (X ω).V .right (j.val + δ .right) := if_pos (Or.inl j.isLt)
    exact (congrFun he t).symm
  rw [hVL, hVR] at hwE
  have hC' := N62_4.optionalCoupling_same_weights hC hwE hsumL hsumR
  have hX'm : Measurable X' := (measurable_dropStage δ n).comp hXm
  have hae' : ∀ᵐ ω ∂e.law, (X' ω).toDrive.frozen w' ∧ (X' ω).generated := by
    filter_upwards [hae] with ω hω
    obtain ⟨⟨hWc, hVc, hV0, hlife⟩, hg⟩ := hω
    have hc : ContStage (X ω) := ⟨hWc, hVc⟩
    have hV : ∀ s i, (X' ω).V s i = (X ω).V s (i + δ s) := fun s i => if_pos (Or.inr hc)
    refine ⟨⟨hWc, fun s i => ?_, fun s i hi => ?_, fun t ht => ?_⟩, hg⟩
    · rw [hV]
      exact hVc s _
    · rw [hV]
      refine hV0 s _ ?_
      have := hd.len s
      omega
    · refine ⟨(hlife t ht).1, fun s i => ?_⟩
      rw [hV]
      exact (hlife t ht).2 s _
  have hhm : Measurable h := hC.2.1
  have h1 : IsCoupledLaw k w' (e.law.map fun ω => (X' ω, h ω)) :=
    ⟨e, X', h, ⟨hX'm, ⟨F, B, hP, hC', hgen⟩, hae'⟩, (hX'm.prodMk hhm).aemeasurable, rfl⟩
  have h2 : e.law.map (fun ω => (X' ω, h ω)) =
      (coupled k w).map (Prod.map (dropStage δ n) id) := by
    rw [← hlaw.2, Measure.map_map ((measurable_dropStage δ n).prodMap measurable_id)
      (hXm.prodMk hhm)]
    rfl
  rw [← h2]
  exact (n2_3.1 k hk w' hw').1.unique (N37_3.coupled_spec hk hw') h1

/-- The sampled stage of the smaller word, read from the same field. -/
theorem sample_drop {k : ℝ} (hk : ordinary k) {w w' : Word} (hw : w.ready) (hw' : w'.ready)
    {δ : Side → ℕ} (hd : HeadDrop δ w w') :
    ∀ᵐ p ∂coupled k w, sampleStage (k, w, p.2) = p.1 ∧
      sampleStage (k, w', p.2) = dropStage δ (fun s => (w'.atSide s).length) p.1 := by
  have h1 := N42_1Sampler.sampler_sampleStage.2 k hk w hw
  have h2 := N42_1Sampler.sampler_sampleStage.2 k hk w' hw'
  rw [coupled_drop hk.1 hw.1 hw'.1 hd] at h2
  have hm : Measurable (Prod.map (dropStage δ fun s => (w'.atSide s).length)
      (id : HField → HField)) := (measurable_dropStage _ _).prodMap measurable_id
  filter_upwards [h1, ae_of_ae_map hm.aemeasurable h2] with p hp1 hp2
  exact ⟨hp1, hp2⟩

end IGBlueprint.Lib.N8_2Arc
