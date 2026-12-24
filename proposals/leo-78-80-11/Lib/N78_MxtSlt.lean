import IGBlueprint.Lib.S2_N11_4GateMarkov
import IGBlueprint.Lib.StrongMarkovGood
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N56_3FinStrand

/-!
# Node 78.1, `TipStep`: the slit law along a family of prefix stops

`joint_rest` gives one kernel `Q` for a family of stops `S u`, which is the slit law at almost every cut, for almost every `u`. `slit_ae`: this holds for
almost every pair of `u` and a chord, for the product law. The slit law itself is no given measurable function of the cut, so Fubini alone does not do;
on the stages it is almost surely the measurable function `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.StageMarkov (stSt wd GoodStart measurableSet_goodStart chordal_wd St)
open IGBlueprint.Lib.N10_6Fin (Kw measurable_Kw Kw_univ_le)
open IGBlueprint.Lib.N2_1 (Ψ measurable_Ψ)

/-- Two finite measures which agree on the countable generating family are equal, so equality is a measurable event. -/
theorem meas_eq {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] {F G : Ω → Measure Y}
    (hF : Measurable F) (hG : Measurable G) (h1 : ∀ ω, IsFiniteMeasure (F ω)) : MeasurableSet {ω | F ω = G ω} := by
  have e : {ω | F ω = G ω} = ⋂ s : Finset ℕ, {ω | F ω (AeFactor.piGen Y s) = G ω (AeFactor.piGen Y s)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h s => by rw [h], fun h => ?_⟩
    have := h1 ω
    exact AeFactor.ext_piGen h
  rw [e]
  exact MeasurableSet.iInter fun s => measurableSet_eq_fun ((Measure.measurable_coe (AeFactor.measurableSet_piGen s)).comp hF)
    ((Measure.measurable_coe (AeFactor.measurableSet_piGen s)).comp hG)

section Family

variable {U : Type} [MeasurableSpace U] {S : U → PrefixStop}

theorem meas_hitE (mh : MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).hits}) : Measurable fun z : U × Stage => hitE (S z.1) z.2 := by
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  have h : Measurable fun z : U × Stage => (z.1, dseg ((q : ℚ) : ℝ).toNNReal (N6_3.kpath z.2)) :=
    measurable_fst.prodMk ((measurable_dseg _).comp measurable_snd)
  exact h mh

theorem meas_hitT (mh : MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).hits}) : Measurable fun z : U × Stage => hitT (S z.1) z.2 :=
  (meas_hitE mh).ennreal_toNNReal

theorem meas_st (w : Word) (mh : MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).hits}) :
    Measurable fun z : U × Stage => cSt w (hitT (S z.1)) z.2 := by
  have hs : Measurable fun x : ℝ≥0 × (U × Stage) => (x.1, x.2.2) := by fun_prop
  exact measurable_startAtT (Ω := U × Stage) (W := fun s z => cW z.2 s) (VL := fun (i : Fin w.left.length) s z => cV .left i.val z.2 s)
    (VR := fun (j : Fin w.right.length) s z => cV .right j.val z.2 s) (T := fun z => hitT (S z.1) z.2)
    (measurable_cW_uncurry.comp hs) (fun i => (measurable_cV_uncurry .left i.val).comp hs) (fun j => (measurable_cV_uncurry .right j.val).comp hs)
    (meas_hitT mh)

theorem meas_rp (w : Word) (mh : MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).hits}) :
    Measurable fun z : U × Stage => rpathAt w (hitT (S z.1)) z.2 := by
  have hs : Measurable fun x : ℝ≥0 × (U × Stage) => (x.1, x.2.2) := by fun_prop
  exact (N61_1.measurable_pathOf.comp (measurable_Ψ w)).comp
    (measurable_shiftHistAt (Ω := U × Stage) (W := fun s z => cW z.2 s) (VL := fun (i : Fin w.left.length) s z => cV .left i.val z.2 s)
      (VR := fun (j : Fin w.right.length) s z => cV .right j.val z.2 s) (ζ := fun z => z.2.life) (T := fun z => hitT (S z.1) z.2)
      (measurable_cW_uncurry.comp hs) (fun i => (measurable_cV_uncurry .left i.val).comp hs) (fun j => (measurable_cV_uncurry .right j.val).comp hs)
      (PathMeasurable.measurable_life.comp measurable_snd) (meas_hitT mh))

omit [MeasurableSpace U] in
/-- The marks at the hitting time are a good start. -/
theorem ae_start {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {S : PrefixStop} (hS : S.Valid) :
    ∀ᵐ a ∂stageLaw k w, a ∈ GoodSt → 0 < hitT S a → cSt w (hitT S) a ∈ GoodStart := by
  have hTm := measurable_hitT hS
  have hSt : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, hfrz⟩, -, hlaw⟩ := hSt
  have hcont : ∀ᵐ ω ∂e.law, X ω ∈ ContStage := by
    filter_upwards [hfrz] with ω h
    exact ⟨h.1.1, h.1.2.1⟩
  have hGm : MeasurableSet {a : Stage | 0 < hitT S a → (hitT S a : ℝ≥0∞) < a.life → cSt w (hitT S) a ∈ GoodStart} := by
    have e1 : {a : Stage | 0 < hitT S a → (hitT S a : ℝ≥0∞) < a.life → cSt w (hitT S) a ∈ GoodStart} =
        {a | 0 < hitT S a}ᶜ ∪ ({a | (hitT S a : ℝ≥0∞) < a.life}ᶜ ∪ cSt w (hitT S) ⁻¹' GoodStart) := by
      ext a
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [e1]
    exact (measurableSet_lt measurable_const hTm).compl.union
      ((measurableSet_lt hTm.coe_nnreal_ennreal PathMeasurable.measurable_life).compl.union (measurable_cSt w hTm measurableSet_goodStart))
  have h : ∀ᵐ a ∂stageLaw k w, 0 < hitT S a → (hitT S a : ℝ≥0∞) < a.life → cSt w (hitT S) a ∈ GoodStart := by
    rw [← hlaw, ae_map_iff hXm.aemeasurable hGm]
    filter_upwards [hcont, ae_startAtT_good hEv.2 (fun ω => hitT S (X ω))] with ω h1 h2 h3 h4
    rw [cSt_eq w _ h1]
    exact h2 h3 h4
  filter_upwards [h] with a h ha h0
  exact h h0 (by rw [ha.2.1]; exact ENNReal.coe_lt_top)

/-- The path of a stage, read measurably. -/
def pM (a : Stage) : Curve := Curve.ofRaw (PathMeasurable.raw a)
/-- The cut of the path of a stage. -/
def cutY (S : U → PrefixStop) (z : U × Stage) : Curve := (S z.1).cut (pM z.2)
/-- The path of the stage is live. -/
def liv (S : U → PrefixStop) : Set (U × Stage) := {z | pM z.2 ∈ (S z.1).live}
/-- The marks at the hitting time. -/
def stZ (w : Word) (S : U → PrefixStop) (z : U × Stage) : St w.left.length w.right.length := cSt w (hitT (S z.1)) z.2
/-- The cut and the restarted path. -/
def res (w : Word) (S : U → PrefixStop) (z : U × Stage) : Curve × Curve := (cutY S z, rpathAt w (hitT (S z.1)) z.2)

theorem meas_pM : Measurable pM := PathMeasurable.measurable_path'

theorem path_pM {a : Stage} (ha : a ∈ GoodSt) : a.path = pM a := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)

theorem meas_live (mh : MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).hits}) (mc : Measurable fun z : U × Curve => (S z.1).cut z.2) :
    MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).live} := mh.inter (measurableSet_eq_fun mc measurable_snd).compl

theorem meas_fm : Measurable fun z : U × Stage => (z.1, pM z.2) := measurable_fst.prodMk (meas_pM.comp measurable_snd)

theorem meas_liv (mh : MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).hits}) (mc : Measurable fun z : U × Curve => (S z.1).cut z.2) :
    MeasurableSet (liv S) := meas_fm (meas_live mh mc)

theorem meas_cutY (mc : Measurable fun z : U × Curve => (S z.1).cut z.2) : Measurable (cutY S) := mc.comp meas_fm

theorem meas_res (w : Word) (mh : MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).hits}) (mc : Measurable fun z : U × Curve => (S z.1).cut z.2) :
    Measurable (res w S) := (meas_cutY mc).prodMk (meas_rp w mh)

section Point

variable (hv : ∀ u, (S u).Valid) (h0 : ∀ u, c0 ∉ (S u).hits)
include hv h0

omit [MeasurableSpace U] in
theorem hit_pos {z : U × Stage} (ha : z.2 ∈ GoodSt) (hp : z ∈ liv S) : 0 < hitT (S z.1) z.2 :=
  ENNReal.toNNReal_pos (hitE_ne_zero (hv z.1) (h0 z.1) ha) (hitE_lt_top (hv z.1) ha (by rw [path_pM ha]; exact hp)).ne

omit [MeasurableSpace U] h0 in
theorem seg_cut {z : U × Stage} (ha : z.2 ∈ GoodSt) (hp : z ∈ liv S) : z.2.segment (hitT (S z.1) z.2) = cutY S z := by
  have h := segment_hitE (hv z.1) ha (by rw [path_pM ha]; exact hp)
  rw [path_pM ha] at h
  exact h

omit [MeasurableSpace U] in
/-- The tail of the path is the restarted path in the chart of the cut. -/
theorem tail_res (w : Word) {z : U × Stage} (ha : z.2 ∈ GoodSt) (hp : z ∈ liv S) :
    (pM z.2).part (N1_1.Lc (cutY S z) / N1_1.Lc (pM z.2)) 1 = (res w S z).2.map (segChart (res w S z).1) := by
  have hpa := path_pM ha
  have hp' : z.2.path ∈ (S z.1).live := by rw [hpa]; exact hp
  have hL0 : 0 < N1_1.Lc z.2.path := Lc_path_pos ha.1 ha.2.1
  obtain ⟨t, ht, e⟩ := ((hv z.1).2.2 _ hp'.1).1
  have e1 : cutY S z = (pM z.2).part 0 t := by
    show (S z.1).cut (pM z.2) = _
    rw [← hpa]; exact e.symm
  have hL1 : 0 < N1_1.Lc (pM z.2) := by rw [← hpa]; exact hL0
  have e2 : N1_1.Lc (cutY S z) / N1_1.Lc (pM z.2) = t := by
    rw [e1, N1_1.Lc_part _ ht, mul_div_assoc, div_self hL1.ne', mul_one]
  have e3 : (pM z.2).part (N1_1.Lc (cutY S z) / N1_1.Lc (pM z.2)) 1 = (S z.1).tail z.2.path := by
    show _ = z.2.path.after ((S z.1).cut z.2.path)
    rw [e2, ← e, after_part hL0 ht, hpa]
  rw [e3, (tail_hitE w (hv z.1) ha hp' (hitE_ne_zero (hv z.1) (h0 z.1) ha)).1]
  show _ = (rpathAt w (hitT (S z.1)) z.2).map (segChart (cutY S z))
  have hT := hit_pos hv h0 ha hp
  rw [rpathAt_congr w (T := hitT (S z.1)) (T' := fun _ => hitT (S z.1) z.2) rfl, ← seg_cut hv ha hp]
  exact (map_congr_half (segChart_spec ha hT) (rpath_trace w ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 hT)).symm

end Point

section Prob

variable [StandardBorelSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
  (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) (hv : ∀ u, (S u).Valid) (h0 : ∀ u, c0 ∉ (S u).hits)
  (mh : MeasurableSet {z : U × Curve | z.2 ∈ (S z.1).hits}) (mc : Measurable fun z : U × Curve => (S z.1).cut z.2)
include hk hw hL hR hv h0 mh mc

/-- The code of a pair. -/
def cd (z : U × Stage) : U × N2_3.StageCode := (z.1, N2_3.code z.2)
def dc (z : U × N2_3.StageCode) : U × Stage := (z.1, N2_3.decode z.2)

omit [StandardBorelSpace U] hk hw hL hR hv h0 mh mc in
theorem meas_cd : Measurable (cd (U := U)) := measurable_fst.prodMk (N2_3.measurable_code.comp measurable_snd)
omit [StandardBorelSpace U] hk hw hL hR hv h0 mh mc in
theorem meas_dc : Measurable (dc (U := U)) := measurable_fst.prodMk (N2_3.measurable_decode.comp measurable_snd)

omit [StandardBorelSpace U] hL hR hv h0 mh mc in
theorem ae_dc : ∀ᵐ z ∂μ.prod (stageLaw k w), dc (cd z) = z := by
  have := isProbabilityMeasure_stageLaw' hk hw
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_decode_stage hk hw)] with z hz
  exact Prod.ext rfl hz

/-- The chart of the cut acts as a Borel map on the restarted paths, off a null set. -/
theorem exists_g : ∃ (g : Curve × Curve → Curve) (N : Set (Curve × Curve)), Measurable g ∧ MeasurableSet N ∧
    (∀ x ∉ N, x.2.map (segChart x.1) = g x) ∧ ∀ᵐ z ∂μ.prod (stageLaw k w), z ∈ liv S → res w S z ∉ N := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have := N2_3.standardBorelSpace_stageCode
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : Nonempty Curve := ⟨c0⟩
  have mE := meas_liv mh mc
  have mP := meas_res w mh mc
  have mG : Measurable fun z : U × Stage => (pM z.2).part (N1_1.Lc (cutY S z) / N1_1.Lc (pM z.2)) 1 := by
    have h2 : Measurable fun z : U × Stage => pM z.2 := meas_pM.comp measurable_snd
    have h1 : Measurable fun z : U × Stage => (pM z.2, N1_1.Lc (cutY S z) / N1_1.Lc (pM z.2), (1 : ℝ)) :=
      h2.prodMk (((N1_1.measurable_Lc.comp (meas_cutY mc)).div (N1_1.measurable_Lc.comp h2)).prodMk measurable_const)
    exact CurveMeas.measurable_part.comp h1
  have hg2 : ∀ᵐ z ∂μ.prod (stageLaw k w), z.2 ∈ GoodSt := Measure.quasiMeasurePreserving_snd.ae (ae_goodSt hk hw hL hR)
  have hfac : ∀ᵐ z ∂(μ.prod (stageLaw k w)).restrict (liv S), (pM z.2).part (N1_1.Lc (cutY S z) / N1_1.Lc (pM z.2)) 1 =
      (fun x : Curve × Curve => x.2.map (segChart x.1)) (res w S z) := by
    rw [ae_restrict_iff' mE]
    filter_upwards [hg2] with z hz hp using tail_res hv h0 w hz hp
  have hdc : ∀ᵐ z ∂(μ.prod (stageLaw k w)).restrict (liv S), dc (cd z) = z := ae_restrict_of_ae (ae_dc hk hw)
  obtain ⟨g, mg, hg, -⟩ := AeFactor.ae_factor (P := ((μ.prod (stageLaw k w)).restrict (liv S)).map cd) (mP.comp meas_dc) (mG.comp meas_dc)
    (ψ := fun x : Curve × Curve => x.2.map (segChart x.1)) (AeFactor.ae_map_code meas_cd meas_dc hdc hfac)
  rw [AeFactor.map_code meas_cd meas_dc hdc mP] at hg
  refine ⟨g, toMeasurable (((μ.prod (stageLaw k w)).restrict (liv S)).map (res w S)) {x | ¬ x.2.map (segChart x.1) = g x}, mg,
    measurableSet_toMeasurable _ _, fun x hx => ?_, ?_⟩
  · by_contra hne
    exact hx (subset_toMeasurable _ _ hne)
  · have h := ae_iff.1 hg
    rw [← measure_toMeasurable, measure_eq_zero_iff_ae_notMem] at h
    rw [← ae_restrict_iff' mE]
    exact ae_of_ae_map mP.aemeasurable h

omit [StandardBorelSpace U] mc in
/-- For almost every `u` and almost every stage the restart law does not see a null set. -/
theorem fib {N : Set (Curve × Curve)} (mN : MeasurableSet N) (hN : ∀ᵐ z ∂μ.prod (stageLaw k w), z ∈ liv S → res w S z ∉ N) :
    ∀ᵐ u ∂μ, ∀ᵐ a ∂stageLaw k w, (u, a) ∈ liv S → Kw k w (stZ w S (u, a)) (Prod.mk (cutY S (u, a)) ⁻¹' N) = 0 ∧ stZ w S (u, a) ∈ GoodStart := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have hgood := ae_goodSt hk hw hL hR
  filter_upwards [Measure.ae_ae_of_ae_prod hN] with u hu
  have h2 : ∀ᵐ a ∂stageLaw k w, ∀ n : ℕ, a ∈ hitB (S u) ((n : ℝ≥0) + 1) univ → rker k w (hitT (S u)) a (Prod.mk (cutM (S u) a) ⁻¹' N) = 0 := by
    rw [ae_all_iff]
    intro n
    have hj := joint_hitB hk hw (hv u) hgood (N := (n : ℝ≥0) + 1) (by positivity) MeasurableSet.univ mN
    have hz : stageLaw k w {a | a ∈ hitB (S u) ((n : ℝ≥0) + 1) univ ∧ (cutM (S u) a, rpathAt w (hitT (S u)) a) ∈ N} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hu, hgood] with a ha hga hn
      have h5 := ((live_iff_hitB (hv u) (h0 u) hga univ).2 ⟨n, hn.1⟩).1
      rw [path_pM hga] at h5
      exact ha h5 hn.2
    rw [hz, eq_comm, lintegral_eq_zero_iff (measurable_rker_sec hk w (hv u) mN)] at hj
    rw [← ae_restrict_iff' (measurableSet_hitB (hv u) _ MeasurableSet.univ)]
    exact hj
  filter_upwards [h2, ae_start hk hw (hv u), hgood] with a h2 h3 hga haE
  obtain ⟨n, hn⟩ := (live_iff_hitB (hv u) (h0 u) hga univ).1 ⟨by rw [path_pM hga]; exact haE, mem_univ _⟩
  exact ⟨h2 n hn, h3 hga (hit_pos hv h0 (z := (u, a)) hga haE)⟩

omit [StandardBorelSpace U] [MeasurableSpace U] hw hL hR mh mc in
/-- The slit law, in the state at the hitting time. -/
theorem slit_eq {g : Curve × Curve → Curve} {N : Set (Curve × Curve)} (hg : ∀ x ∉ N, x.2.map (segChart x.1) = g x) {z : U × Stage}
    (hz : z.2 ∈ GoodSt) (hwz : z.2 ∈ wordM w) (hp : z ∈ liv S)
    (h : Kw k w (stZ w S z) (Prod.mk (cutY S z) ⁻¹' N) = 0 ∧ stZ w S z ∈ GoodStart) :
    chordIn (segChart (cutY S z)) k (segWord w (cutY S z)) = (Kw k w (stZ w S z)).map fun r => g (cutY S z, r) := by
  have e1 : chordal k (segWord w (cutY S z)) = Kw k w (stZ w S z) := by
    rw [← seg_cut hv hz hp, ← reword_eq_segWord w hz hwz (hit_pos hv h0 hz hp), N10_6Fin.reword_eq_wd]
    have e2 : stZ w S z = stSt w (hitT (S z.1) z.2) z.2 := cSt_eq w (hitT (S z.1)) hz.2.2.1
    rw [← e2]
    exact chordal_wd hk h.2
  rw [chordIn, inChart, e1]
  refine Measure.map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.1] with r hr
  exact hg _ hr

omit [StandardBorelSpace U] hL hR hv h0 in
/-- The restart laws in the chart are one kernel. -/
theorem exists_F {g : Curve × Curve → Curve} (mg : Measurable g) : ∃ F : Kernel (U × Stage) Curve, IsFiniteKernel F ∧
    ∀ z, F z = (Kw k w (stZ w S z)).map fun r => g (cutY S z, r) := by
  set K : Kernel (U × Stage) Curve := ⟨fun z => Kw k w (stZ w S z), (measurable_Kw hk w).comp (meas_st w mh)⟩ with hK
  have : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, fun z => Kw_univ_le k w (stZ w S z)⟩⟩
  have mg' : Measurable fun x : (U × Stage) × Curve => g (cutY S x.1, x.2) := mg.comp (((meas_cutY mc).comp measurable_fst).prodMk measurable_snd)
  refine ⟨(Kernel.id ×ₖ K).map fun x => g (cutY S x.1, x.2), Kernel.IsFiniteKernel.map _ _, fun z => ?_⟩
  rw [Kernel.map_apply _ mg', Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mg' measurable_prodMk_left]
  rfl

omit [StandardBorelSpace U] hL hR hv h0 in
theorem meas_sec {N : Set (Curve × Curve)} (mN : MeasurableSet N) :
    MeasurableSet {z : U × Stage | z ∈ liv S → Kw k w (stZ w S z) (Prod.mk (cutY S z) ⁻¹' N) = 0 ∧ stZ w S z ∈ GoodStart} := by
  set K : Kernel (U × Stage) Curve := ⟨fun z => Kw k w (stZ w S z), (measurable_Kw hk w).comp (meas_st w mh)⟩ with hK
  have : IsFiniteKernel K := ⟨⟨1, ENNReal.one_lt_top, fun z => Kw_univ_le k w (stZ w S z)⟩⟩
  have msec : Measurable fun z => K z (Prod.mk (cutY S z) ⁻¹' N) :=
    Kernel.measurable_kernel_prodMk_left (κ := K) (t := {p : (U × Stage) × Curve | (cutY S p.1, p.2) ∈ N})
      ((((meas_cutY mc).comp measurable_fst).prodMk measurable_snd) mN)
  have e : {z : U × Stage | z ∈ liv S → Kw k w (stZ w S z) (Prod.mk (cutY S z) ⁻¹' N) = 0 ∧ stZ w S z ∈ GoodStart} =
      (liv S)ᶜ ∪ ({z | K z (Prod.mk (cutY S z) ⁻¹' N) = 0} ∩ stZ w S ⁻¹' GoodStart) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage]
    exact imp_iff_not_or
  rw [e]
  exact (meas_liv mh mc).compl.union ((msec (measurableSet_singleton 0)).inter (meas_st w mh measurableSet_goodStart))

/-- **The slit law at the cut, for almost every pair of `u` and a chord.** -/
theorem slit_ae (Q : Kernel (U × Curve) Curve) [IsFiniteKernel Q]
    (hQ : ∀ᵐ u ∂μ, ∀ᵐ y ∂(((chordal k w).restrict (S u).live).map (S u).cut), Q (u, y) = chordIn (segChart y) k (segWord w y)) :
    ∀ᵐ z ∂μ.prod (chordal k w), z.2 ∈ (S z.1).live →
      Q (z.1, (S z.1).cut z.2) = chordIn (segChart ((S z.1).cut z.2)) k (segWord w ((S z.1).cut z.2)) := by
  have := isProbabilityMeasure_stageLaw' hk hw
  have := N2_3.standardBorelSpace_stageCode
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : Nonempty Curve := ⟨c0⟩
  have hgood := ae_goodSt hk hw hL hR
  have hword := ae_wordM hk hw hL hR
  obtain ⟨g, N, mg, mN, hg, hN⟩ := exists_g (μ := μ) hk hw hL hR hv h0 mh mc
  obtain ⟨F, hFf, hF⟩ := exists_F hk hw mh mc mg
  have hfib := fib hk hw hL hR hv h0 mh mN hN
  have hfib2 := (Measure.ae_prod_iff_ae_ae (meas_sec hk hw mh mc mN)).2 hfib
  have hQF : ∀ᵐ z ∂μ.prod (stageLaw k w), z ∈ liv S → Q (z.1, cutY S z) = F z := by
    have m1 : MeasurableSet {z : U × Stage | z ∈ liv S → Q (z.1, cutY S z) = F z} := by
      have e : {z : U × Stage | z ∈ liv S → Q (z.1, cutY S z) = F z} = (liv S)ᶜ ∪ {z | Q (z.1, cutY S z) = F z} := by
        ext z
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
        exact imp_iff_not_or
      rw [e]
      exact (meas_liv mh mc).compl.union (meas_eq (Q.measurable.comp (measurable_fst.prodMk (meas_cutY mc))) F.measurable fun _ => inferInstance)
    refine (Measure.ae_prod_iff_ae_ae m1).2 ?_
    filter_upwards [hQ, hfib] with u hu hfu
    have h1 := ae_of_ae_map (hv u).2.1.aemeasurable hu
    rw [ae_restrict_iff' (measurableSet_live (hv u))] at h1
    have h2 : ∀ᵐ a ∂stageLaw k w, a.path ∈ (S u).live → Q (u, (S u).cut a.path) =
        chordIn (segChart ((S u).cut a.path)) k (segWord w ((S u).cut a.path)) :=
      ae_of_ae_map (PathMeasurable.aemeasurable_path hk hw) h1
    filter_upwards [h2, hfu, hgood, hword] with a h2 h3 hga hwa haE
    rw [hF, ← slit_eq hk hv h0 hg (z := (u, a)) hga hwa haE (h3 haE)]
    rw [path_pM hga] at h2
    exact h2 haE
  have hend : ∀ᵐ z ∂μ.prod (stageLaw k w), z ∈ liv S → Q (z.1, cutY S z) = chordIn (segChart (cutY S z)) k (segWord w (cutY S z)) := by
    filter_upwards [hQF, hfib2, Measure.quasiMeasurePreserving_snd.ae hgood, Measure.quasiMeasurePreserving_snd.ae hword] with z h1 h2 h3 h4 hp
    rw [h1 hp, hF, slit_eq hk hv h0 hg h3 h4 hp (h2 hp)]
  have hlaw : μ.prod (chordal k w) = (μ.prod (stageLaw k w)).map fun z => (z.1, pM z.2) := by
    have e1 : chordal k w = (stageLaw k w).map pM := Measure.map_congr (hgood.mono fun a ha => path_pM ha)
    rw [e1]
    have h5 := Measure.map_prod_map μ (stageLaw k w) measurable_id meas_pM
    rw [Measure.map_id] at h5
    exact h5
  have h3 := AeFactor.ae_map_of_ae (P := (μ.prod (stageLaw k w)).map cd) (π := (fun z : U × Stage => (z.1, pM z.2)) ∘ dc) (meas_fm.comp meas_dc)
    (p := fun z : U × Curve => z.2 ∈ (S z.1).live → Q (z.1, (S z.1).cut z.2) = chordIn (segChart ((S z.1).cut z.2)) k (segWord w ((S z.1).cut z.2)))
    (AeFactor.ae_map_code meas_cd meas_dc (ae_dc hk hw) hend)
  rwa [AeFactor.map_code meas_cd meas_dc (ae_dc hk hw) meas_fm, ← hlaw] at h3

end Prob

end Family

end IGBlueprint.Lib.N78_Mxt
