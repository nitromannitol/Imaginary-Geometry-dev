import MoT.S08HA
import MoT.S03S2A
import MoT.S05M6
import MoT.SrfGroup

/-!
# 8h, part B: the observations are known from the present exterior (8h1, last clause), and they form a filtration

`trace m E`: the events which agree on `E` with an event of `m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08H

open Anc6 Sk08

/-! ## Measurability on an event -/

section Meas

variable {X : Type} [MeasurableSpace X]

theorem meas_if {β : Type} [MeasurableSpace β] {p : X → Prop} (hp : MeasurableSet {x | p x}) {f g : X → β} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => if p x then f x else g x := Measurable.ite hp hf hg

theorem meas_ite {β : Type} [MeasurableSpace β] {E : Set X} (hE : MeasurableSet E) {f : X → β} (hf : Measurable fun x : E => f x) (c : β) :
    Measurable fun x => if x ∈ E then f x else c := by
  refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
  · refine (congrArg Measurable (funext fun x => ?_)).mp hf
    exact (ite_eq_left x.2).symm
  · refine (congrArg Measurable (funext fun x => ?_)).mp (measurable_const (a := c))
    exact (ite_eq_right x.2).symm

theorem meas_on {β : Type} [MeasurableSpace β] {E : Set X} {f : X → β} {c : β} (hf : Measurable fun x => if x ∈ E then f x else c) :
    Measurable fun x : E => f x := by
  refine (congrArg Measurable (funext fun x => ?_)).mp (hf.comp measurable_subtype_coe)
  exact ite_eq_left x.2

/-- The window of the record, for data on any space. -/
theorem meas_win (D : Anc6.Frame) {E : Set X} (hE : MeasurableSet E) {F : X → ℂ → ℂ}
    (hc : ∀ x ∈ E, ContinuousOn (F x) (points quantumStrip))
    (hF : ∀ z ∈ points quantumStrip, Measurable fun x => if x ∈ E then F x z else 0) :
    Measurable fun x => if x ∈ E then exterior D (F x) else D.win :=
  meas_ite hE (meas_exterior D (F := fun x : E => F x) (fun x => hc x x.2) fun z hz => meas_on (hF z hz)) _

/-- Transport of a patch by a chart, for a window inside `D`. -/
theorem meas_tr (γ : ℝ) {W : Window} {p : X → Patch} (hp : Measurable p) {V : X → Window} (hV : Measurable V) (hle : ∀ x, V x ≤ W)
    {F : X → ℂ → ℂ} (hF : ∀ z ∈ points W, Measurable fun x => F x z) (hc : ∀ x, Conf (F x) (V x) (p x).dom) :
    Measurable fun x => (⟨V x, chg γ (V x) (F x) (p x).h⟩ : Patch) := by
  refine S05M6.measurable_chg_patch γ hp hV hc fun z => ?_
  by_cases hz : z ∈ points W
  · have h1 : MeasurableSet {x | z ∈ points (V x)} := by
      have := hV (Lib.N2_3.measurableSet_subset_window (isCompact_singleton (x := z)))
      simp only [singleton_subset_iff] at this
      exact this
    refine (congrArg Measurable (funext fun x => ?_)).mp (meas_if h1 (hF z hz) (measurable_const (a := (0 : ℂ))))
    simp only [indicator_apply]
  · refine (congrArg Measurable (funext fun x => ?_)).mp (measurable_const (a := (0 : ℂ)))
    exact (indicator_of_notMem (fun h => hz (hle x h)) _).symm

end Meas

/-- The events which agree on `E` with an event of `m`. -/
@[reducible] def trace {Ω : Type} (m : MeasurableSpace Ω) (E : Set Ω) : MeasurableSpace Ω :=
  MeasurableSpace.map (Subtype.val : E → Ω) (MeasurableSpace.comap Subtype.val m)

theorem mem_trace {Ω : Type} {m : MeasurableSpace Ω} {E A : Set Ω} (h : MeasurableSet[trace m E] A) :
    ∃ A', MeasurableSet[m] A' ∧ A ∩ E = A' ∩ E := by
  obtain ⟨A', hA', e⟩ := h
  refine ⟨A', hA', ?_⟩
  ext ω
  refine and_congr_left fun hω => ?_
  exact (Set.ext_iff.1 e ⟨ω, hω⟩).symm

theorem le_trace {Ω : Type} {m : MeasurableSpace Ω} {E : Set Ω} : m ≤ trace m E := fun A hA => ⟨A, hA, rfl⟩

theorem comap_le_trace {Ω β : Type} [MeasurableSpace β] {m : MeasurableSpace Ω} {E : Set Ω} {f : Ω → β}
    (hf : Measurable[MeasurableSpace.comap (Subtype.val : E → Ω) m] fun x : E => f x) :
    MeasurableSpace.comap f inferInstance ≤ trace m E := by
  rintro _ ⟨B, hB, rfl⟩
  exact hf hB

/-! ## The records -/

variable {D : Anc6.Frame} {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {R : Run D Ω}

theorem rest_self {U : Window} (h : Fld U) : restrictField U h = h := by
  rw [← S03S2.chg_incl 1 le_rfl, chg_id]

theorem record_eq {s : ℝ≥0} {ω : Ω} : R.record s ω =
    if R.stop 0 ω ≤ s then some ⟨recWin R s ω, restrictField (recWin R s ω) (R.field s ω)⟩ else none := by
  unfold Run.record
  split_ifs with h0 h1
  · have : recWin R s ω = exterior D (R.chart s ω) := ite_eq_left ⟨h0, h1⟩
    rw [this]; rfl
  · have : recWin R s ω = D.win := ite_eq_right fun h => h1 h.2
    rw [this, rest_self]
  · rfl

theorem meas_stop (G : R.Geom) (t : ℝ≥0) : MeasurableSet[R.info t] {ω | R.stop 0 ω ≤ t} := by
  have h := G.stopping 0 t
  have e : {ω | R.stop 0 ω ≤ t} = {ω | (R.stop 0 ω : WithTop ℝ≥0) ≤ t} := Set.ext fun ω => (WithTop.coe_le_coe (a := t) (b := R.stop 0 ω)).symm
  rw [e]; exact h

theorem meas_active (G : R.Geom) (t : ℝ≥0) : MeasurableSet[R.info t] {ω | R.Active t ω} := by
  exact (meas_stop G t).inter (G.adapted t measurableSet_Ioi)

theorem meas_chart_at (G : R.Geom) (t : ℝ≥0) {z : ℂ} (hz : z ∈ points quantumStrip) :
    Measurable[R.info t] fun ω => if ω ∈ {ω | R.Active t ω} then R.chart t ω z else 0 :=
  (G.meas_chart z hz t).comp (@Measurable.prodMk _ _ _ _ _ (R.info t) _ _
    (@measurable_const _ _ _ (R.info t) (⟨t, le_refl t⟩ : Iic t)) (@measurable_id _ (R.info t)))

theorem meas_map_at (G : R.Geom) {s t : ℝ≥0} (hst : s ≤ t) {z : ℂ} (hz : z ∈ points D.win) :
    Measurable[R.info t] fun ω => R.map s t ω z := by
  have h := (G.meas_map z hz t).comp (@Measurable.prodMk _ _ _ _ _ (R.info t) _ _
    (@measurable_const _ _ _ (R.info t) ((⟨s, hst⟩, ⟨t, le_refl t⟩) : Iic t × Iic t)) (@measurable_id _ (R.info t)))
  refine (congrArg (@Measurable _ _ (R.info t) _) (funext fun ω => ?_)).mp h
  exact ite_eq_left hst

theorem meas_recWin (G : R.Geom) (s : ℝ≥0) : Measurable[R.info s] (recWin R s) :=
  @meas_win Ω (R.info s) D {ω | R.Active s ω} (meas_active G s) (R.chart s) (fun ω h => (G.free ω s h).conf.diff.continuousOn)
    fun _ hz => meas_chart_at G s hz

theorem meas_record (G : R.Geom) (hm : ∀ t, Measurable (R.field t)) (s : ℝ≥0) : Measurable (R.record s) := by
  have h0 : MeasurableSet {ω | R.stop 0 ω ≤ s} := R.info.le s _ (meas_stop G s)
  have h1 := meas_tr 1 ((Lib.N30_4FinCap.measurable_mkPatch D.win).comp (hm s)) ((meas_recWin G s).mono (R.info.le s) le_rfl)
    (W := D.win) (recWin_le s) (F := fun _ => id) (fun z _ => measurable_const) fun ω => S03S2.conf_incl (U := D.win) (recWin_le s ω)
  refine (congrArg Measurable (funext fun ω => ?_)).mp
    (meas_if h0 (Lib.N36_3.measurable_some.comp h1) (measurable_const (a := none)))
  rw [record_eq]
  simp only [Function.comp, S03S2.chg_incl 1 (recWin_le s ω)]

/-- **The observations form a filtration.** -/
theorem exists_filt (G : R.Geom) (hm : ∀ t, Measurable (R.field t)) : ∃ 𝒪 : Filtration ℝ≥0 mΩ, ∀ t, 𝒪 t = R.obs t := by
  refine ⟨⟨R.obs, fun s t hst => ?_, fun t => ?_⟩, fun _ => rfl⟩
  · refine sup_le (sup_le ((R.info.mono hst).trans (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)) ?_
    refine iSup_le fun r => le_trans ?_ le_sup_right
    exact le_iSup (fun r : Iic t => MeasurableSpace.comap (R.record r) inferInstance) ⟨r.1, r.2.trans hst⟩
  · exact sup_le (sup_le (R.info.le t) (hm 0).comap_le) (iSup_le fun r => (meas_record G hm r).comap_le)

/-! ## All earlier observations are known from the present exterior -/

variable {γ : ℝ}

/-- The field at an earlier time, on a window which is carried into the exterior, is read from the exterior. -/
theorem read_back (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {ω : Ω} {W : Window} (hW : W ≤ D.win) (hm : MapsTo (R.map s t ω) (points W) (points (exterior D (R.chart t ω)))) :
    restrictField W (R.field s ω) = chg γ W (R.map s t ω) (restrictField (exterior D (R.chart t ω)) (R.field t ω)) := by
  have h1 := G.conf ω s t hst
  have h2 : Conf (R.map s t ω) W (exterior D (R.chart t ω)) := ⟨h1.diff.mono hW, h1.inj.mono hW, hm⟩
  rw [hc ω s t hst, S03S2.rest_chg γ h1 hW, S03S2.chg_rest γ h2 (ext_le _ _)]

theorem known_patch (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) {s t : ℝ≥0} (hst : s ≤ t)
    (h1 : R.info t ≤ m) (h2 : Measurable[m] (seenPatch D (R.chart t) (R.field t)))
    {V : Ω → Window} (hV : Measurable[m] V) (hle : ∀ ω, V ω ≤ D.win)
    (hmaps : ∀ ω, R.Active t ω → MapsTo (R.map s t ω) (points (V ω)) (points (exterior D (R.chart t ω)))) :
    Measurable[MeasurableSpace.comap (Subtype.val : {ω | R.Active t ω} → Ω) m]
      fun x : {ω | R.Active t ω} => (⟨V x, restrictField (V x) (R.field s x)⟩ : Patch) := by
  have hv : @Measurable _ _ (MeasurableSpace.comap (Subtype.val : {ω | R.Active t ω} → Ω) m) m Subtype.val := comap_measurable _
  have h := @meas_tr {ω | R.Active t ω} (MeasurableSpace.comap Subtype.val m) γ D.win (fun x => seenPatch D (R.chart t) (R.field t) x)
    (h2.comp hv) (fun x => V x) (hV.comp hv) (fun x => hle x) (fun x => R.map s t x)
    (fun z hz => ((meas_map_at G hst hz).mono h1 le_rfl).comp hv)
    fun x => ⟨(G.conf x s t hst).diff.mono (hle x), (G.conf x s t hst).inj.mono (hle x), hmaps x x.2⟩
  refine (congrArg (@Measurable _ _ (MeasurableSpace.comap Subtype.val m) _) (funext fun x => ?_)).mp h
  rw [read_back G hc hst (hle x) (hmaps x x.2)]
  rfl

theorem obs_le_aux (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) (t : ℝ≥0)
    (h1 : R.info t ≤ m) (h2 : Measurable[m] (seenPatch D (R.chart t) (R.field t))) : R.obs t ≤ trace m {ω | R.Active t ω} := by
  have hv : @Measurable _ _ (MeasurableSpace.comap (Subtype.val : {ω | R.Active t ω} → Ω) m) m Subtype.val := comap_measurable _
  refine sup_le (sup_le (h1.trans le_trace) (comap_le_trace ?_)) (iSup_le fun s => comap_le_trace ?_)
  · have h := known_patch G hc (zero_le : 0 ≤ t) h1 h2 (V := fun _ => D.win) (@measurable_const _ _ _ m _) (fun _ => le_rfl)
      fun ω hω => map_zero G hω
    refine @meas_of_patch _ (MeasurableSpace.comap Subtype.val m) D.win _ ?_
    refine (congrArg (@Measurable _ _ (MeasurableSpace.comap Subtype.val m) _) (funext fun x => ?_)).mp h
    rw [rest_self]
  · obtain ⟨s, hs⟩ := s
    have hst : s ≤ t := hs
    have h := known_patch G hc hst h1 h2 ((meas_recWin G s).mono ((R.info.mono hst).trans h1) le_rfl) (recWin_le s)
      fun ω hω => map_seen G hst hω
    have h0 : MeasurableSet[m] {ω | R.stop 0 ω ≤ s} := h1 _ (R.info.mono hst _ (meas_stop G s))
    have h3 := @meas_if _ (MeasurableSpace.comap Subtype.val m) _ _ (fun x : {ω | R.Active t ω} => R.stop 0 x ≤ s) (hv h0) _ _
      ((Lib.N36_3.measurable_some).comp h) (@measurable_const _ _ _ (MeasurableSpace.comap Subtype.val m) none)
    refine (congrArg (@Measurable _ _ (MeasurableSpace.comap Subtype.val m) _) (funext fun x => ?_)).mp h3
    rw [record_eq]; rfl

/-- **8h1, last clause.** On the event that `t` is in an open gap, everything observed through `t` is known from the geometry and the
field on the exterior at the time `t`. -/
theorem obs_le_trace (G : R.Geom) (hc : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)) (t : ℝ≥0) :
    R.obs t ≤ trace (seen (R.info t) D (R.chart t) (R.field t)) {ω | R.Active t ω} :=
  obs_le_aux G hc t le_sup_left (Measurable.mono (comap_measurable _) le_sup_right le_rfl)

end MoT.S08H
