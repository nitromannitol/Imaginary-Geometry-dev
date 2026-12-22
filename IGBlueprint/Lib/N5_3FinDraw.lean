import IGBlueprint.Lib.N5_3FinField

/-! For a fixed first curve: the second curve drawn from the pocket fields of the first. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K

variable {σ : Side} {c y : Curve} {p q : Pocket} {k e b : ℝ} {w w₁ w₂ v : Word}

/-- A Borel version of the image under the chart of a pocket. -/
def chartMap (k : ℝ) (v : Word) (p : Pocket) : Curve → Curve :=
  if h : AEMeasurable (fun y : Curve => y.map p.chart) (chordal k v) then h.mk _ else fun _ => default

theorem measurable_chartMap (k : ℝ) (v : Word) (p : Pocket) : Measurable (chartMap k v p) := by
  unfold chartMap
  split_ifs with h
  exacts [h.measurable_mk, measurable_const]

theorem ae_chartMap (hk : 0 < k) (hp : p.ofChord c) (hv : v.ordered) :
    ∀ᵐ y ∂chordal k v, chartMap k v p y = y.map p.chart := by
  have h := ae_chart hk hp hv
  rw [chartMap, dite_eq_left h]
  exact h.ae_eq_mk.symm

/-- The path determined by the field of the disk `i`. -/
def armPath (k : ℝ) (w₂ : Word) (b e : ℝ) (i : Disks σ c) (h : HField) : Curve :=
  graphPath k (armWord w₂ b i) ((representative i).inPocket k (shift h e))

/-- The glued curve. -/
def draw (k : ℝ) (w₂ : Word) (b e : ℝ) (σ : Side) (hc : Good c) (h : HField) : Curve :=
  glue (σ := σ) hc fun i =>
    chartMap k (armWord w₂ b i) (representative i) (armPath k w₂ b e i h)

/-- The assumptions on the first curve and on its field. -/
structure Fiber (k : ℝ) (w₁ w₂ : Word) (b e : ℝ) (σ : Side) (c : Curve) (μ : Measure HField) :
    Prop where
  hk : ordinary k
  prob : IsProbabilityMeasure μ
  legal₁ : w₁.legal
  legal₂ : w₂.legal
  hb : -2 < b
  off : Off k e w₁ w₂
  eq : e = -(σ.sign * lam k * (2 + b))
  good : Good c
  thin : Thin σ ∅ c
  fields : PocketFields k w₁ c μ

variable {μ : Measure HField}

namespace Fiber

theorem word (h : Fiber k w₁ w₂ b e σ c μ) (i : Disks σ c) :
    (armWord w₂ b i).legal ∧ (representative i).readsWord w₂ (armWord w₂ b i) b :=
  armWord_spec h.legal₂ h.hb i

theorem measurable_armPath (h : Fiber k w₁ w₂ b e σ c μ) (i : Disks σ c) :
    Measurable (armPath k w₂ b e i) :=
  (N15_6.fieldGraph_graphPath h.hk.1 (h.word i).1.1).1.comp (measurable_shifted (rep_info i).1 k e)

theorem measurable_draw (h : Fiber k w₁ w₂ b e σ c μ) : Measurable (draw k w₂ b e σ h.good) :=
  (measurable_glue h.good).comp (measurable_pi_iff.2 fun i =>
    (measurable_chartMap _ _ _).comp (h.measurable_armPath i))

theorem path_arm (h : Fiber k w₁ w₂ b e σ c μ) (i : Disks σ c) :
    PathOf k (armWord w₂ b i) μ (fun u => (representative i).inPocket k (shift u e))
      (armPath k w₂ b e i) := by
  have := h.prob
  obtain ⟨hp, hs, -⟩ := rep_info i
  exact path_of_graph h.hk.1 (h.word i).1.1 ⟨(measurable_shifted hp k e).aemeasurable,
    pocket_field h.legal₁ h.legal₂.1 h.off h.eq h.fields hp hs (h.word i).2⟩

theorem law_arm (h : Fiber k w₁ w₂ b e σ c μ) (i : Disks σ c) :
    μ.map (armPath k w₂ b e i) = chordal k (armWord w₂ b i) := by
  have h1 := h.path_arm i
  rw [← N15_6.paired_fst h.hk.1 (h.word i).1.1, ← h1.2,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1.1]
  rfl

theorem ae_arm (h : Fiber k w₁ w₂ b e σ c μ) {S : Curve → Prop} (i : Disks σ c)
    (hS : ∀ᵐ y ∂chordal k (armWord w₂ b i), S y) : ∀ᵐ u ∂μ, S (armPath k w₂ b e i u) := by
  rw [← h.law_arm i] at hS
  exact ae_of_ae_map (h.measurable_armPath i).aemeasurable hS

/-- What holds for almost every field. -/
theorem ae_draw (h : Fiber k w₁ w₂ b e σ c μ) : ∀ᵐ u ∂μ, Pasted c (draw k w₂ b e σ h.good u) σ ∧
    ∀ i : Disks σ c, (representative i).branch (draw k w₂ b e σ h.good u) = armPath k w₂ b e i u := by
  have := countable_disks (σ := σ) h.good
  have h1 : ∀ᵐ u ∂μ, ∀ i : Disks σ c, Good (armPath k w₂ b e i u) ∧
      chartMap k (armWord w₂ b i) (representative i) (armPath k w₂ b e i u) =
        (armPath k w₂ b e i u).map (representative i).chart := ae_all_iff.2 fun i =>
    h.ae_arm i ((legal_good h.hk (h.word i).1).and (ae_chartMap h.hk.1 (rep_info i).1 (h.word i).1.1))
  filter_upwards [h1] with u hu
  have hY : ∀ i : Disks σ c, Piece c i
      (chartMap k (armWord w₂ b i) (representative i) (armPath k w₂ b e i u)) := fun i => by
    obtain ⟨hp, hs, hd⟩ := rep_info i
    rw [(hu i).2]
    have := piece_of_good h.good hp hs (hu i).1
    rwa [show diskOf hp hs = i from Subtype.ext hd] at this
  refine ⟨?_, fun i => ?_⟩
  · rw [draw, glue_eq h.good hY]
    exact pasted h.good hY finite_empty h.thin
  · obtain ⟨hp, hs, hd⟩ := rep_info i
    rw [draw, glue_branch h.good hY hp hs, show diskOf hp hs = i from Subtype.ext hd, (hu i).2]
    exact N3_2.undo_chart hp (hu i).1.2

/-- Independence of the pocket fields on one side. -/
theorem across (h : Fiber k w₁ w₂ b e σ c μ) (s : Side) :
    Across μ (fun p => p.ofChord c ∧ p.side = s) fun p u => p.inPocket k (shift u e) := by
  intro n p hp hi
  have h1 := h.fields.2 n p (fun i => ⟨(hp i).1, Or.inr (Or.inl h.legal₁)⟩) hi
  have h2 := h1.comp (fun _ u => shift u e) fun _ => N25_2.measurable_add_fld _
  refine h2.congr fun i => Eventually.of_forall fun u => ?_
  exact (N14_1.inPocket_shift (hp i).1 k e u).symm

theorem map_draw (h : Fiber k w₁ w₂ b e σ c μ) :
    μ.map (draw k w₂ b e σ h.good) = resample k w₂ b σ h.good := by
  have := h.prob
  have := countable_disks (σ := σ) h.good
  have hm (i : Disks σ c) : Measurable fun u => chartMap k (armWord w₂ b i) (representative i)
      (armPath k w₂ b e i u) := (measurable_chartMap k (armWord w₂ b i) (representative i)).comp
    (h.measurable_armPath i)
  have hind : iIndepFun (fun (i : Disks σ c) u => chartMap k (armWord w₂ b i) (representative i)
      (armPath k w₂ b e i u)) μ := by
    have h1 := indep_disks (h.across σ)
    exact h1.comp (fun i Z => chartMap k (armWord w₂ b i) (representative i)
      (graphPath k (armWord w₂ b i) Z)) fun i => (measurable_chartMap _ _ _).comp
        (N15_6.fieldGraph_graphPath h.hk.1 (h.word i).1.1).1
  have hprod : μ.map (fun u (i : Disks σ c) => chartMap k (armWord w₂ b i) (representative i)
      (armPath k w₂ b e i u)) = armProd k w₂ b σ c := by
    rw [hind.map_fun_eq_infinitePi_map₀' fun i => (hm i).aemeasurable, armProd]
    congr 1
    funext i
    have e1 : μ.map (fun u => chartMap k (armWord w₂ b i) (representative i) (armPath k w₂ b e i u)) =
        (chordal k (armWord w₂ b i)).map (chartMap k (armWord w₂ b i) (representative i)) := by
      rw [← h.law_arm i, Measure.map_map (measurable_chartMap _ _ _) (h.measurable_armPath i)]
      rfl
    rw [e1, armLaw, inChart]
    exact Measure.map_congr (ae_chartMap h.hk.1 (rep_info i).1 (h.word i).1.1)
  rw [resample, ← hprod, Measure.map_map (measurable_glue h.good) (measurable_pi_iff.2 hm)]
  rfl

/-- **The fibre law reads the second curve as in the statement.** -/
theorem readsSecond (h : Fiber k w₁ w₂ b e σ c μ) :
    ReadsSecond k σ w₂ b c (μ.map fun u => (draw k w₂ b e σ h.good u, shift u e)) := by
  have := h.prob
  have hsm : Measurable fun u : HField => shift u e := N25_2.measurable_add_fld _
  have hD := h.measurable_draw
  have hmp := hD.prodMk hsm
  have hfst : (μ.map fun u => (draw k w₂ b e σ h.good u, shift u e)).map Prod.fst =
      resample k w₂ b σ h.good := by
    rw [Measure.map_map measurable_fst hmp]; exact h.map_draw
  have hH := resample_holder h.hk h.good h.legal₂ h.hb finite_empty h.thin
  have hread (i : Disks σ c) : PathOf k (armWord w₂ b i)
      (μ.map fun u => (draw k w₂ b e σ h.good u, shift u e))
      (fun x => (representative i).inPocket k x.2) (fun x => (representative i).branch x.1) := by
    obtain ⟨hp, hs, -⟩ := rep_info i
    have hbm : AEMeasurable (representative i).branch
        ((μ.map fun u => (draw k w₂ b e σ h.good u, shift u e)).map Prod.fst) := by
      rw [hfst]
      obtain ⟨v, -, hv⟩ := hH.2.2.1 _ hp hs
      exact hv.1
    have hip : Measurable ((representative i).inPocket k) := by
      rw [inPocket_transport hp]
      exact InteractingSLE.Chart.measurable_chartTransport _ 1 0 (-chi k)
    have hm : AEMeasurable (fun x : Curve × HField =>
        ((representative i).branch x.1, (representative i).inPocket k x.2))
        (μ.map fun u => (draw k w₂ b e σ h.good u, shift u e)) :=
      (hbm.comp_aemeasurable measurable_fst.aemeasurable).prodMk
        (hip.comp measurable_snd).aemeasurable
    refine ⟨hm, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hm hmp.aemeasurable, ← (h.path_arm i).2]
    refine Measure.map_congr ?_
    filter_upwards [h.ae_draw] with u hu
    exact Prod.ext (hu.2 i) rfl
  have hY : ∀ᵐ x ∂μ.map fun u => (draw k w₂ b e σ h.good u, shift u e), Pasted c x.1 σ := by
    have h1 := hH.2.1
    rw [← hfst] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  refine ⟨by rw [hfst]; exact hH, fun p hp hs => ?_, fun n p hp hi => ?_⟩
  · obtain ⟨hq, ht, hd⟩ := rep_info (diskOf hp hs)
    obtain ⟨v, hvo, hv, hP⟩ := path_transfer h.hk.1 h.good hY hp hq hs ht hd.symm
      (h.word (diskOf hp hs)).2 (h.word (diskOf hp hs)).1 (hread (diskOf hp hs))
    exact ⟨v, hv, hP, recovers_of_path h.hk.1 hvo hP⟩
  · have hip (i : Fin n) : Measurable fun x : Curve × HField => (p i).inPocket k x.2 := by
      rw [inPocket_transport (hp i).1]
      exact (InteractingSLE.Chart.measurable_chartTransport _ 1 0 (-chi k)).comp measurable_snd
    have h1 := h.across σ n p hp hi
    have hip' (i : Fin n) : Measurable fun u : HField => (p i).inPocket k (shift u e) :=
      measurable_shifted (hp i).1 k e
    have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hip').1 h1
    have : IsProbabilityMeasure (μ.map fun u => (draw k w₂ b e σ h.good u, shift u e)) :=
      (Measure.isProbabilityMeasure_map_iff hmp.aemeasurable).2 h.prob
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hip).2 ?_
    rw [Measure.map_map (measurable_pi_iff.2 hip) hmp]
    refine Eq.trans h1 ?_
    congr 1
    funext i
    rw [Measure.map_map (hip i) hmp]
    rfl

end Fiber
end IGBlueprint.Lib.N5_3Fin
