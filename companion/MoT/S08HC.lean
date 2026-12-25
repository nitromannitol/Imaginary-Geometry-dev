import MoT.S08HB

/-!
# 8h, part C: the field on the left half-strip is progressive (8h1, second clause)

At a fixed time it is read from the record. For a variable time `t ≤ T` in a gap, take a later time `q ≤ T` of the same gap from a countable
set; the field left of the cut at `t` is the field left of the cut at `q`, moved by the displacement, which is known.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08H

open Anc6 Sk08

/-! ## Translations of the strip -/

theorem conf_add (c : ℝ) : Conf (fun z : ℂ => z + c) quantumStrip quantumStrip where
  diff := (differentiable_id.add_const _).differentiableOn
  inj := (add_left_injective (c : ℂ)).injOn
  maps := S06O2.points_shift c

theorem slide_eq_chg (γ c : ℝ) (H : Fld quantumStrip) : slide c H = chg γ quantumStrip (fun z => z + c) H := by
  refine Lib.N21_2Fin.pullAdd_congr_window H (fun _ _ => rfl) fun z _ => ?_
  simp [corr]

theorem conf_left {c : ℝ} (hc : c ≤ 0) : Conf (fun z : ℂ => z + c) leftStrip leftStrip where
  diff := (differentiable_id.add_const _).differentiableOn
  inj := (add_left_injective (c : ℂ)).injOn
  maps z hz := by
    rw [S06O3.points_left] at hz ⊢
    refine ⟨by simpa [stripArea] using hz.1, ?_⟩
    have h1 : z.re < 0 := hz.2
    show (z + (c : ℂ)).re < 0
    rw [Complex.add_re, Complex.ofReal_re]; linarith

theorem rest_slide {c : ℝ} (hc : c ≤ 0) (H : Fld quantumStrip) :
    restrictField leftStrip (slide c H) = chg 1 leftStrip (fun z => z + c) (restrictField leftStrip H) := by
  rw [slide_eq_chg 1, S03S2.rest_chg 1 (conf_add c) S06O3.left_le, S03S2.chg_rest 1 (conf_left hc) S06O3.left_le]

/-- Measurability of a partly defined field, from countably many pieces on each of which it is a translate of a measurable one. -/
theorem meas_pieces {Y ι : Type} [Countable ι] [MeasurableSpace Y] {E : Set Y} (hE : MeasurableSet E) {u : Y → Fld leftStrip} {A : ι → Set Y}
    (hA : ∀ i, MeasurableSet (A i)) (hcov : ∀ y ∈ E, ∃ i, y ∈ A i) {L : ι → Y → Fld leftStrip} (hL : ∀ i, Measurable (L i))
    {c : ι → Y → ℝ} (hc : ∀ i, Measurable (c i)) (hu : ∀ i, ∀ y ∈ A i, y ∈ E → c i y ≤ 0 ∧ u y = chg 1 leftStrip (fun z => z + (c i y : ℂ)) (L i y)) :
    Measurable fun y => if y ∈ E then some (u y) else none := by
  have h1 : ∀ i, Measurable fun y => chg 1 leftStrip (fun z : ℂ => z + (min (c i y) 0 : ℝ)) (L i y) := fun i =>
    (S05M6.measurable_chg_family (Ω := ℝ) 1 (F := fun a z => z + (min a 0 : ℝ)) (fun a => conf_left (min_le_right a 0)) fun z _ =>
      measurable_const.add (Complex.measurable_ofReal.comp (measurable_id.min measurable_const))).comp ((hL i).prodMk (hc i))
  refine S05M6.meas_cover (A := fun i : Option ι => i.elim Eᶜ fun i => A i ∩ E) ?_ (fun y => ?_) ?_
  · rintro (_ | i)
    exacts [hE.compl, (hA i).inter hE]
  · by_cases hy : y ∈ E
    · obtain ⟨i, hi⟩ := hcov y hy
      exact ⟨some i, hi, hy⟩
    · exact ⟨none, hy⟩
  · rintro (_ | i)
    · refine (congrArg Measurable (funext fun y => ?_)).mp (measurable_const (a := none))
      exact (ite_eq_right y.2).symm
    · refine (congrArg Measurable (funext fun y => ?_)).mp ((Lib.N36_3.measurable_some.comp (h1 i)).comp measurable_subtype_coe)
      have hy : (y : Y) ∈ A i ∩ E := y.2
      obtain ⟨h2, h3⟩ := hu i y hy.1 hy.2
      refine Eq.trans ?_ (ite_eq_left hy.2).symm
      simp only [Function.comp, h3, min_eq_left h2]

/-! ## The strip field -/

variable {D : Anc6.Frame} {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {R : Run D Ω} {γ : ℝ}

theorem strip_move (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) {ω : Ω} {s t : ℝ≥0}
    (hst : s ≤ t) (h : Together R.sep R.stop ω s t) : R.strip γ t ω = slide (R.pos t ω - R.pos s ω) (R.strip γ s ω) := by
  have h1 := (G.free ω s (act_left h)).conf
  unfold Run.strip
  rw [slide_eq_chg γ, chg_comp γ h1 (conf_add _), hc ω s t hst, chg_comp γ (G.conf ω s t hst) (h1.comp (conf_add _))]
  exact S03S2.chg_congr' γ (fun z hz => G.move ω s t hst h z hz) _

theorem strip_back (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) {ω : Ω} {s t : ℝ≥0}
    (hst : s ≤ t) (h : Together R.sep R.stop ω s t) : R.strip γ s ω = slide (R.pos s ω - R.pos t ω) (R.strip γ t ω) := by
  rw [strip_move G hc hst h, S06O3.slide_slide, show R.pos s ω - R.pos t ω + (R.pos t ω - R.pos s ω) = 0 by ring, S06O3.slide_zero]

/-- The left field in the strip is read from the exterior. -/
theorem left_eq (G : R.Geom) {ω : Ω} {t : ℝ≥0} (h : R.Active t ω) : restrictField leftStrip (R.strip γ t ω) =
    chg γ leftStrip (R.chart t ω) (restrictField (exterior D (R.chart t ω)) (R.field t ω)) := by
  have h1 := (G.free ω t h).conf
  have h2 : Conf (R.chart t ω) leftStrip (exterior D (R.chart t ω)) :=
    ⟨h1.diff.mono S06O3.left_le, h1.inj.mono S06O3.left_le, left_ext h1⟩
  unfold Run.strip
  rw [S03S2.rest_chg γ h1 S06O3.left_le, S03S2.chg_rest γ h2 (ext_le _ _)]

theorem left_aux (G : R.Geom) (t : ℝ≥0) (h1 : R.info t ≤ m) (h2 : Measurable[m] (R.record t)) :
    Measurable[m] fun ω => if ω ∈ {ω | R.Active t ω} then restrictField leftStrip (R.strip γ t ω) else 0 := by
  have hv : @Measurable _ _ (MeasurableSpace.comap (Subtype.val : {ω | R.Active t ω} → Ω) m) m Subtype.val := comap_measurable _
  refine @meas_ite Ω m _ _ _ (h1 _ (meas_active G t)) _ ?_ _
  refine @meas_of_patch _ (MeasurableSpace.comap Subtype.val m) leftStrip _ ?_
  have h3 : @Measurable _ _ (MeasurableSpace.comap (Subtype.val : {ω | R.Active t ω} → Ω) m) _
      fun x : {ω | R.Active t ω} => seenPatch D (R.chart t) (R.field t) x := by
    refine (congrArg (@Measurable _ _ (MeasurableSpace.comap Subtype.val m) _) (funext fun x => ?_)).mp
      ((@meas_getD Ω m _ _ _ h2 default).comp hv)
    have hx : R.Active t x := x.2
    simp [Run.record, hx.1, hx.2]
  have h4 := @meas_tr {ω | R.Active t ω} (MeasurableSpace.comap Subtype.val m) γ quantumStrip _ h3 (fun _ => leftStrip)
    (@measurable_const _ _ _ (MeasurableSpace.comap Subtype.val m) _) (fun _ => S06O3.left_le) (fun x => R.chart t x)
    (fun z hz => @meas_on Ω m _ _ _ _ _ ((meas_chart_at G t hz).mono h1 le_rfl)) fun x =>
      ⟨(G.free x t x.2).conf.diff.mono S06O3.left_le, (G.free x t x.2).conf.inj.mono S06O3.left_le, left_ext (G.free x t x.2).conf⟩
  refine (congrArg (@Measurable _ _ (MeasurableSpace.comap Subtype.val m) _) (funext fun x => ?_)).mp h4
  rw [left_eq G x.2]; rfl

/-- **8h1, second clause.** -/
theorem left_prog (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω))
    {𝒪 : Filtration ℝ≥0 mΩ} (h𝒪 : ∀ t, 𝒪 t = R.obs t) :
    Prog 𝒪 (fun t ω => if R.stop 0 ω ≤ t ∧ 0 < R.sep t ω then some (restrictField leftStrip (R.strip γ t ω)) else none) := by
  intro T
  have hinfo : R.info T ≤ 𝒪 T := by rw [h𝒪]; exact le_sup_left.trans le_sup_left
  have hrec : ∀ q ≤ T, Measurable[𝒪 T] (R.record q) := fun q hq =>
    (show Measurable[𝒪 q] (R.record q) by
      rw [h𝒪]
      exact Measurable.mono (comap_measurable _) ((le_iSup (fun r : Iic q => MeasurableSpace.comap (R.record r) inferInstance) ⟨q, mem_Iic.2 le_rfl⟩).trans
        le_sup_right) le_rfl).mono (𝒪.mono hq) le_rfl
  have hsh : @Measurable ((Iic T × Iic T) × Ω) _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) _ fun p =>
      if Together R.sep R.stop p.2 p.1.1 p.1.2 then some (R.pos p.1.2 p.2 - R.pos p.1.1 p.2) else none :=
    (G.shift T).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hinfo)) le_rfl
  let q : Option ℕ → Iic T := fun i => i.elim ⟨T, mem_Iic.2 le_rfl⟩ fun n => ⟨min (TopologicalSpace.denseSeq ℝ≥0 n) T, mem_Iic.2 (min_le_right _ _)⟩
  have hpair : ∀ i, @Measurable (Iic T × Ω) ((Iic T × Iic T) × Ω) (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T))
      (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) fun p => ((p.1, q i), p.2) := fun i =>
    @Measurable.prodMk _ _ _ _ _ (𝒪 T) _ _
      ((@measurable_fst _ _ _ (𝒪 T)).prodMk (@measurable_const _ _ _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) _))
      (@measurable_snd _ _ _ (𝒪 T))
  have hdiag : @Measurable (Iic T × Ω) ((Iic T × Iic T) × Ω) (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T))
      (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) fun p => ((p.1, p.1), p.2) :=
    @Measurable.prodMk _ _ _ _ _ (𝒪 T) _ _
      ((@measurable_fst _ _ _ (𝒪 T)).prodMk (@measurable_fst _ _ _ (𝒪 T))) (@measurable_snd _ _ _ (𝒪 T))
  have key := @meas_pieces (Iic T × Ω) (Option ℕ) _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T))
    {p | R.Active p.1 p.2} ?_ (fun p => restrictField leftStrip (R.strip γ p.1 p.2))
    (fun i => {p | p.1 ≤ q i ∧ Together R.sep R.stop p.2 p.1 (q i)}) ?_ ?_
    (fun i p => if p.2 ∈ {ω | R.Active (q i) ω} then restrictField leftStrip (R.strip γ (q i) p.2) else 0) ?_
    (fun i p => -(if Together R.sep R.stop p.2 p.1 (q i) then some (R.pos (q i) p.2 - R.pos p.1 p.2) else none).getD 0) ?_ ?_
  · refine (congrArg (@Measurable _ _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) _) (funext fun p => ?_)).mp key
    by_cases h : R.Active p.1 p.2
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  · have h := @meas_isSome _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) _ _ _ (hsh.comp hdiag)
    refine (congrArg (@MeasurableSet _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T))) (Set.ext fun p => ?_)).mp h
    show (if Together R.sep R.stop p.2 p.1 p.1 then some _ else none).isSome = true ↔ R.Active p.1 p.2
    rw [act_iff]; split_ifs with h <;> simp [h]
  · intro i
    have h := @meas_isSome _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) _ _ _ (hsh.comp (hpair i))
    have h' : @MeasurableSet _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) {p : Iic T × Ω | p.1 ≤ q i} :=
      (@measurable_fst _ _ _ (𝒪 T)) (measurableSet_Iic (a := q i))
    refine (congrArg (@MeasurableSet _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T))) (Set.ext fun p => ?_)).mp
      (@MeasurableSet.inter _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) _ _ h' h)
    refine and_congr_right fun _ => ?_
    show (if Together R.sep R.stop p.2 p.1 (q i) then some _ else none).isSome = true ↔ _
    split_ifs with h <;> simp [h]
  · rintro ⟨⟨t, ht⟩, ω⟩ hp
    have hp : R.Active t ω := hp
    obtain ⟨g, hg⟩ := gap_of G hp
    rcases eq_or_lt_of_le (show t ≤ T from ht) with rfl | htT
    · exact ⟨none, le_rfl, act_iff.1 hp⟩
    · obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between (lt_min hg.2 htT)
      have h3 : min (TopologicalSpace.denseSeq ℝ≥0 n) T = TopologicalSpace.denseSeq ℝ≥0 n := min_eq_left (h2.le.trans (min_le_right _ _))
      refine ⟨some n, ?_, ?_⟩
      · show t ≤ min _ T
        rw [h3]; exact h1.le
      · show Together R.sep R.stop ω t (min _ T)
        rw [h3]; exact gap_tog G g hg ⟨hg.1.trans h1, h2.trans_le (min_le_left _ _)⟩
  · intro i
    exact (@left_aux D Ω (𝒪 T) mΩ R γ G (q i) ((R.info.mono (q i).2).trans hinfo) (hrec _ (q i).2)).comp (@measurable_snd _ _ _ (𝒪 T))
  · intro i
    exact (@meas_getD _ (@Prod.instMeasurableSpace _ _ inferInstance (𝒪 T)) _ _ _ (hsh.comp (hpair i)) 0).neg
  · rintro i ⟨t, ω⟩ ⟨h1, h2⟩ -
    have h3 : R.Active (q i) ω := act_right h2
    have h4 : -(if Together R.sep R.stop ω t (q i) then some (R.pos (q i) ω - R.pos t ω) else none).getD 0 =
        R.pos t ω - R.pos (q i) ω := by rw [ite_eq_left h2]; simp
    have h5 : R.pos t ω - R.pos (q i) ω ≤ 0 := sub_nonpos.2 (pos_le G h1 h2)
    refine ⟨h4.trans_le h5, ?_⟩
    show restrictField leftStrip (R.strip γ t ω) = chg 1 leftStrip (fun z => z + ((-(if Together R.sep R.stop ω t (q i) then
      some (R.pos (q i) ω - R.pos t ω) else none).getD 0 : ℝ) : ℂ)) (if ω ∈ {ω | R.Active (q i) ω} then _ else 0)
    rw [h4, ite_eq_left (show ω ∈ {ω | R.Active (q i) ω} from h3), strip_back G hc h1 h2, rest_slide h5]

end MoT.S08H
