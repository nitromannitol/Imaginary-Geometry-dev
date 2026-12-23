import IGBlueprint.Lib.N5_3FinArms
import IGBlueprint.Lib.N3_2Left

/-! Existence and uniqueness of the resampling law on one side of a chord, for every legal word.
A curve pasted on one side is the glueing of its pocket paths. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region
open N3_2 (undo_chart law_factor)

variable {σ : Side} {c y : Curve} {p q : Pocket} {k : ℝ} {w v : Word} {b : ℝ}

/-- The physical path of `y` in the disk `i`. -/
def arms (c : Curve) (σ : Side) (y : Curve) (i : Disks σ c) : Curve :=
  ((representative i).branch y).map (representative i).chart

theorem arms_piece (hc : Good c) (h : Pasted c y σ) (i : Disks σ c) : Piece c i (arms c σ y i) := by
  obtain ⟨hp, hs, hd⟩ := rep_info i
  have := piece_of_good hc hp hs (branch_good h hp hs)
  rwa [show diskOf hp hs = i from Subtype.ext hd] at this

/-- **A pasted curve is the glueing of its pieces.** -/
theorem glue_arms (hc : Good c) (h : Pasted c y σ) : glue hc (arms c σ y) = y := by
  have hY := arms_piece hc h
  have hy := good_pasted h
  rw [glue_eq hc hY]
  obtain ⟨h0, h1, -⟩ := pasted_chord hc hY
  have hsub : (pastedPath hc hY).trace ⊆ y.trace := by
    rw [pasted_trace]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hn : x ∈ contacts σ c
    · rw [paste_contact hc hn]; exact contact_mem h hn
    obtain ⟨p, hp, hs, hu⟩ := interval_exists hc hx hn
    have hm : pasteRun hc (arms c σ y) x ∈ (arms c σ y (diskOf hp hs)).trace := by
      rw [in_pasted hc hY hp hs]
      exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)
    obtain ⟨hq, ht, -⟩ := rep_info (diskOf hp hs)
    rw [arms, N19_2.trace_map_eq (branch_good h hq ht).2.2.2 (chart_cont hq),
      branch_run h hq ht] at hm
    obtain ⟨u, -, hu⟩ := hm
    rw [← hu]
    exact N9_8.run_mem_trace y u
  have e0 : (pastedPath hc hY).start = y.start := h0.trans hy.2.1.symm
  have e1 : (pastedPath hc hY).finish = y.finish := h1.trans hy.2.2.1.symm
  have f0 : y.firstTime {y.start} = 0 := N14_1.firstTime_start rfl
  have f1 : y.firstTime {y.finish} = 1 := N14_1.firstTime_finish hy.1 rfl
  have hb := N3_2.between_simple hy.1 (pasted_simple hc hY) hsub (by
    rw [e0, e1]
    exact ⟨N9_8.run_mem_trace y 0, N9_8.run_mem_trace y 1, by rw [f0, f1]; exact zero_le_one⟩)
  rw [← hb, e0, e1]
  exact N14_1.between_chord hy.1 rfl rfl

theorem glue_branch (hc : Good c) {Y : Disks σ c → Curve} (hY : ∀ i, Piece c i (Y i))
    (hp : p.ofChord c) (hs : p.side = σ) :
    p.branch (glue hc Y) = pullArc p (Y (diskOf hp hs)) := by
  rw [glue_eq hc hY, Pocket.branch, between_pasted hc hY hp hs]
  rfl

/-- The product of the pocket laws. -/
def armProd (k : ℝ) (w : Word) (b : ℝ) (σ : Side) (c : Curve) : Measure (Disks σ c → Curve) :=
  Measure.infinitePi (armLaw k w b)

theorem ae_pieces (hk : ordinary k) (hc : Good c) (hw : w.legal) (hb : -2 < b) :
    ∀ᵐ Y ∂armProd k w b σ c, ∀ i, Piece c i (Y i) := by
  have := countable_disks (σ := σ) hc
  have : ∀ i : Disks σ c, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  refine ae_all_iff.mpr fun i => ?_
  have h := ae_piece hk hc hw hb i
  rw [← Measure.infinitePi_map_eval (armLaw (c := c) (σ := σ) k w b) i] at h
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h

/-- **The resampling law.** -/
def resample (k : ℝ) (w : Word) (b : ℝ) (σ : Side) (hc : Good c) : Measure Curve :=
  (armProd k w b σ c).map (glue hc)

theorem resample_holder (hk : ordinary k) (hc : Good c) (hw : w.legal) (hb : -2 < b)
    {F : Set ℝ} (hF : F.Finite) (hm : Thin σ F c) : HolderLaw k w σ b c (resample k w b σ hc) := by
  have := countable_disks (σ := σ) hc
  have : ∀ i : Disks σ c, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  have hP : IsProbabilityMeasure (armProd k w b σ c) := by unfold armProd; infer_instance
  have hG := measurable_glue (σ := σ) hc
  have hgood := ae_pieces (σ := σ) hk hc hw hb
  have he (p : Pocket) (hp : p.ofChord c) (hs : p.side = σ) :
      (fun Y => pullArc p (Y (diskOf hp hs))) =ᵐ[armProd k w b σ c] p.branch ∘ glue hc := by
    filter_upwards [hgood] with Y hY
    exact (glue_branch hc hY hp hs).symm
  have hread (p : Pocket) (hp : p.ofChord c) (hs : p.side = σ) {v : Word} (hl : v.legal)
      (hv : p.readsWord w v b) :
      HasLawOn (armProd k w b σ c) (fun Y => pullArc p (Y (diskOf hp hs))) (chordal k v) := by
    have h := pullArc_law hk hc hw hb hp hs hl hv
    have hm' := measurable_pi_apply (X := fun _ : Disks σ c => Curve) (diskOf hp hs)
    rw [← Measure.infinitePi_map_eval (armLaw (c := c) (σ := σ) k w b) (diskOf hp hs)] at h
    exact ⟨h.1.comp_aemeasurable hm'.aemeasurable,
      (AEMeasurable.map_map_of_aemeasurable h.1 hm'.aemeasurable).symm.trans h.2⟩
  have hl (p : Pocket) (hp : p.ofChord c) (hs : p.side = σ) {v : Word} (hl : v.legal)
      (hv : p.readsWord w v b) : HasLawOn (resample k w b σ hc) p.branch (chordal k v) :=
    law_factor hG (hread p hp hs hl hv) (he p hp hs)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 hP, ?_, ?_, ?_⟩
  · apply AeFactor.ae_map_of_ae hG
    filter_upwards [hgood] with Y hY
    rw [glue_eq hc hY]
    exact pasted hc hY hF hm
  · intro p hp hs
    obtain ⟨v, h1, h2⟩ := pocket_word hp hw hb
    exact ⟨v, h2, hl p hp hs h1 h2⟩
  · intro n p hp hi
    have hae (i : Fin n) : AEMeasurable (p i).branch (resample k w b σ hc) := by
      obtain ⟨v, h1, h2⟩ := pocket_word (hp i).1 hw hb
      exact (hl _ (hp i).1 (hp i).2 h1 h2).1
    refine N3_2.across_factor hG hae ?_ fun i => he _ (hp i).1 (hp i).2
    let j := fun i => diskOf (hp i).1 (hp i).2
    have hj : Function.Injective j := fun _ _ he => hi (congrArg Subtype.val he)
    have h : iIndepFun (fun i (Y : Disks σ c → Curve) => Y i) (armProd k w b σ c) :=
      iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
    refine (h.precomp hj).comp₀ (fun i => pullArc (p i))
      (fun i => (measurable_pi_apply (j i)).aemeasurable) ?_
    intro i
    rw [armProd, Measure.infinitePi_map_eval]
    obtain ⟨v, h1, h2⟩ := pocket_word (hp i).1 hw hb
    exact (pullArc_law hk hc hw hb (hp i).1 (hp i).2 h1 h2).1

/-- Independence of every finite choice of distinct disks gives independence over all disks. -/
theorem indep_disks {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    {obs : Pocket → Ω → Y} (h : Across P (fun p => p.ofChord c ∧ p.side = σ) obs) :
    iIndepFun (fun i : Disks σ c => obs (representative i)) P := by
  rw [iIndepFun_iff_finset]
  intro s
  have e := (s.equivFin).symm
  have h' := h s.card (fun j => representative (e j).1)
    (fun j => ⟨(rep_info _).1, (rep_info _).2.1⟩) fun i j hij => by
      have h1 : (representative (e i).1).dom = (representative (e j).1).dom := hij
      rw [(rep_info _).2.2, (rep_info _).2.2] at h1
      exact e.injective (Subtype.ext (Subtype.ext h1))
  exact iIndepFun.of_precomp (g := e) e.surjective h'

/-- **Uniqueness of the resampling law.** -/
theorem holder_unique (hk : ordinary k) (hc : Good c) (hw : w.legal) (hb : -2 < b)
    {P : Measure Curve} (hP : HolderLaw k w σ b c P) : P = resample k w b σ hc := by
  have := countable_disks (σ := σ) hc
  have : ∀ i : Disks σ c, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have hlaw (i : Disks σ c) : HasLawOn P (fun y => arms c σ y i) (armLaw k w b i) := by
    obtain ⟨hp, hs, hd⟩ := rep_info i
    obtain ⟨v, hv, hb1, hb2⟩ := h3 _ hp hs
    have hm := ae_chart hk.1 hp hv.1
    rw [← hb2] at hm
    refine ⟨hm.comp_aemeasurable hb1, ?_⟩
    have e : armLaw k w b i = inChart (representative i).chart (chordal k v) := by
      have := armLaw_eq hk.1 hw hb hc hp hs hv
      rwa [show diskOf hp hs = i from Subtype.ext hd] at this
    rw [e, inChart, ← hb2, AEMeasurable.map_map_of_aemeasurable hm hb1]
    rfl
  have hind : iIndepFun (fun i y => arms c σ y i) P := by
    refine (indep_disks h4).comp₀ (fun i z => z.map (representative i).chart) (fun i => ?_) fun i => ?_
    · obtain ⟨hp, hs, -⟩ := rep_info i
      obtain ⟨v, -, hb1, -⟩ := h3 _ hp hs
      exact hb1
    · obtain ⟨hp, hs, -⟩ := rep_info i
      obtain ⟨v, hv, hb1, hb2⟩ := h3 _ hp hs
      rw [hb2]
      exact ae_chart hk.1 hp hv.1
  have hprod : P.map (fun y i => arms c σ y i) = armProd k w b σ c := by
    rw [hind.map_fun_eq_infinitePi_map₀' fun i => (hlaw i).1, armProd]
    congr 1
    funext i
    exact (hlaw i).2
  have hG := measurable_glue (σ := σ) hc
  rw [resample, ← hprod, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable
    (aemeasurable_pi_iff.2 fun i => (hlaw i).1)]
  conv_lhs => rw [← Measure.map_id (μ := P)]
  refine Measure.map_congr ?_
  filter_upwards [h2] with y hy
  exact (glue_arms hc hy).symm

theorem reads_congr {w' : Word} (h : ∀ s r, 0 ≤ r → w.cum s r = w'.cum s r) :
    p.readsWord w v b ↔ p.readsWord w' v b := by
  have e : ∀ x, p.read w x = p.read w' x := fun x => h _ _ (abs_nonneg _)
  simp only [Pocket.readsWord, e]

/-- The resampling law sees the word through its cumulatives. -/
theorem holder_congr {w' : Word} (h : ∀ s r, 0 ≤ r → w.cum s r = w'.cum s r) {P : Measure Curve} :
    HolderLaw k w σ b c P ↔ HolderLaw k w' σ b c P := by
  simp only [HolderLaw, reads_congr h]

end IGBlueprint.Lib.N5_3Fin
