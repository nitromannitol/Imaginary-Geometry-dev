import IGBlueprint.Lib.N36_3BranchMeas
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import MoT.Sk08Def
import MoT.S06P1B
import MoT.S03F1D
import MoT.S05M6B

/-!
# 8h, part A: geometry of the exteriors, and measurability of the random exterior

* `map_seen`: everything observed at an earlier time is carried by the transition into the present exterior ("the present right
  half-strip and its relative closure in the current domain are disjoint from the earlier open observation"); `map_frame`: the same for the
  whole frame, if a zero intervenes.
* `meas_exterior`: the exterior is a measurable function of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08H

open Anc6 Sk08

/-! ## Exteriors -/

theorem points_ext (D : Anc6.Frame) (F : ℂ → ℂ) : points (exterior D F) = points D.win \ closure (F '' points rightStrip) :=
  (D.win.isOpen.sdiff isClosed_closure).interior_eq

theorem ext_le (D : Anc6.Frame) (F : ℂ → ℂ) : exterior D F ≤ D.win := by
  show points (exterior D F) ⊆ points D.win
  rw [points_ext]; exact sdiff_subset

theorem isOpen_img {U V : Window} {f : ℂ → ℂ} (h : Conf f V U) {A : Set ℂ} (hA : IsOpen A) (hAV : A ⊆ points V) : IsOpen (f '' A) :=
  QuantumZipper.CA.isOpen_image_of_injOn' hA (h.diff.mono hAV) (h.inj.mono hAV)

/-- An open set which misses the right half of the component lies in the exterior. -/
theorem sub_ext {D : Anc6.Frame} {F : ℂ → ℂ} {A : Set ℂ} (hA : IsOpen A) (hD : A ⊆ points D.win)
    (hd : Disjoint A (F '' points rightStrip)) : A ⊆ points (exterior D F) := by
  rw [points_ext]
  exact fun z hz => ⟨hD hz, fun h => (hd.closure_right hA).le_bot ⟨hz, h⟩⟩

/-- The chart maps the left half-strip into the exterior. -/
theorem left_ext {D : Anc6.Frame} {F : ℂ → ℂ} (h : Conf F quantumStrip D.win) : MapsTo F (points leftStrip) (points (exterior D F)) := by
  have hl : points leftStrip ⊆ points quantumStrip := S06O3.left_le
  refine fun z hz => sub_ext (isOpen_img h leftStrip.isOpen hl) (h.maps.mono_left hl).image_subset ?_ (mem_image_of_mem _ hz)
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  replace ha : a ∈ points leftStrip := ha
  have := h.inj (S03F5.right_le hb) (hl ha) e
  subst this
  rw [S06O3.points_left] at ha
  rw [S03F5.points_right] at hb
  exact lt_asymm ha.2 hb.2

/-! ## One path -/

section Path

variable {D : Anc6.Frame} {Ω : Type} [mΩ : MeasurableSpace Ω] {R : Run D Ω} {ω : Ω} {s t : ℝ≥0}

theorem act_left (h : Together R.sep R.stop ω s t) : R.Active s ω := ⟨h.1.trans (min_le_left _ _), h.2 s left_mem_uIcc⟩
theorem act_right (h : Together R.sep R.stop ω s t) : R.Active t ω := ⟨h.1.trans (min_le_right _ _), h.2 t right_mem_uIcc⟩

theorem act_iff : R.Active t ω ↔ Together R.sep R.stop ω t t :=
  ⟨fun h => ⟨by rw [min_self]; exact h.1, fun r hr => by rw [uIcc_self] at hr; rw [mem_singleton_iff.1 hr]; exact h.2⟩, act_left⟩

theorem gap_of (G : R.Geom) (h : R.Active t ω) : ∃ g : Gap R.sep R.stop ω, t ∈ Ioo g.1.1 g.1.2 :=
  S06P1.exists_gap (G.cont ω) (fun j => G.zero j ω) (G.exhaust ω) h.1 h.2

theorem gap_tog (G : R.Geom) (g : Gap R.sep R.stop ω) (hs : s ∈ Ioo g.1.1 g.1.2) (ht : t ∈ Ioo g.1.1 g.1.2) :
    Together R.sep R.stop ω s t :=
  ⟨le_min (g.2.2.trans hs.1.le) (g.2.2.trans ht.1.le), fun r hr =>
    lt_of_le_of_ne (G.nonneg r ω) fun h => g.2.1.empty r (ordConnected_Ioo.uIcc_subset hs ht hr) h.symm⟩

theorem tog_mem (g : Gap R.sep R.stop ω) (hs : s ∈ Ioo g.1.1 g.1.2) (h : Together R.sep R.stop ω s t) : t ∈ Ioo g.1.1 g.1.2 := by
  constructor <;> by_contra hn <;> rw [not_lt] at hn
  · exact (h.2 _ (mem_uIcc.2 (Or.inr ⟨hn, hs.1.le⟩))).ne' g.2.1.left
  · exact (h.2 _ (mem_uIcc.2 (Or.inl ⟨hs.2.le, hn⟩))).ne' g.2.1.right

theorem pos_le (G : R.Geom) (hst : s ≤ t) (h : Together R.sep R.stop ω s t) : R.pos s ω ≤ R.pos t ω := by
  obtain ⟨g, hg⟩ := gap_of G (act_left h)
  exact (G.cut ω g).2.1.monotoneOn hg (tog_mem g hg h) hst

/-- The window of the record at the time `s`. -/
def recWin (R : Run D Ω) (s : ℝ≥0) (ω : Ω) : Window := if R.Active s ω then exterior D (R.chart s ω) else D.win

theorem recWin_le (s : ℝ≥0) (ω : Ω) : recWin R s ω ≤ D.win := by
  unfold recWin; split_ifs
  · exact ext_le _ _
  · exact le_rfl

/-- If a zero intervenes, the earlier frame lies in the present exterior. -/
theorem map_frame (G : R.Geom) {r : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t) (hr : R.sep r ω = 0) (ht : R.Active t ω) :
    MapsTo (R.map s t ω) (points D.win) (points (exterior D (R.chart t ω))) := by
  have hc := G.conf ω s t (hsr.trans hrt)
  exact fun z hz => sub_ext (isOpen_img hc D.win.isOpen subset_rfl) hc.maps.image_subset
    ((G.apart ω s r t hsr hrt hr ht).mono_right (image_mono S03F5.right_le)) (mem_image_of_mem _ hz)

theorem map_zero (G : R.Geom) (ht : R.Active t ω) :
    MapsTo (R.map 0 t ω) (points D.win) (points (exterior D (R.chart t ω))) :=
  map_frame G (r := R.stop 0 ω) zero_le ht.1 (G.zero 0 ω) ht

/-- **What is observed at an earlier time lies in the present exterior.** -/
theorem map_seen (G : R.Geom) (hst : s ≤ t) (ht : R.Active t ω) :
    MapsTo (R.map s t ω) (points (recWin R s ω)) (points (exterior D (R.chart t ω))) := by
  by_cases hz : ∃ r, s ≤ r ∧ r ≤ t ∧ R.sep r ω = 0
  · obtain ⟨r, h1, h2, h3⟩ := hz
    exact (map_frame G h1 h2 h3 ht).mono_left (recWin_le s ω)
  · push Not at hz
    have h0 : R.stop 0 ω ≤ s := by
      by_contra h
      exact hz (R.stop 0 ω) (not_le.1 h).le ht.1 (G.zero 0 ω)
    have htog : Together R.sep R.stop ω s t := ⟨le_min h0 ht.1, fun r hr => by
      rw [uIcc_of_le hst] at hr
      exact lt_of_le_of_ne (G.nonneg r ω) (hz r hr.1 hr.2).symm⟩
    have hs := act_left htog
    have hc := G.conf ω s t hst
    have hw : recWin R s ω = exterior D (R.chart s ω) := ite_eq_left hs
    rw [hw]
    have hle : points (exterior D (R.chart s ω)) ⊆ points D.win := ext_le _ _
    have hfs := (G.free ω s hs).conf
    refine fun z hz => sub_ext (isOpen_img hc (exterior D (R.chart s ω)).isOpen hle) (hc.maps.mono_left hle).image_subset ?_
      (mem_image_of_mem _ hz)
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    replace ha : a ∈ points (exterior D (R.chart s ω)) := ha
    have hb1 : b ∈ points quantumStrip := S03F5.right_le hb
    have hb2 : b + ((R.pos t ω - R.pos s ω : ℝ) : ℂ) ∈ points rightStrip := by
      rw [S03F5.points_right] at hb ⊢
      refine ⟨by simpa [stripArea] using hb.1, ?_⟩
      have h1 : 0 < b.re := hb.2
      have h2 := pos_le G hst htog
      show 0 < (b + ((R.pos t ω - R.pos s ω : ℝ) : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    rw [G.move ω s t hst htog b hb1] at e
    have h3 := hc.inj (hfs.maps (S03F5.right_le hb2)) (hle ha) e
    rw [points_ext] at ha
    exact ha.2 (subset_closure ⟨_, hb2, h3⟩)

end Path

/-! ## Measurability -/

section Meas

variable {X : Type} [MeasurableSpace X]

theorem meas_window {V : X → Window} (h : ∀ U : Set ℂ, IsOpen U → MeasurableSet {x | (U \ points (V x)).Nonempty}) : Measurable V := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  exact h U hU

theorem meas_exterior (D : Anc6.Frame) {F : X → ℂ → ℂ} (hc : ∀ x, ContinuousOn (F x) (points quantumStrip))
    (hF : ∀ z ∈ points quantumStrip, Measurable fun x => F x z) : Measurable fun x => exterior D (F x) := by
  refine meas_window fun U hU => ?_
  obtain ⟨C, hC, hCc, hCd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (points rightStrip)).exists_countable_dense_subset
  have hr : points rightStrip ⊆ points quantumStrip := S03F5.right_le
  have e : {x | (U \ points (exterior D (F x))).Nonempty} =
      {x | (U \ points D.win).Nonempty} ∪ ⋃ z ∈ C, {x | F x z ∈ U} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, points_ext]
    constructor
    · rintro ⟨z, hz, h⟩
      by_cases hD : z ∈ points D.win
      · right
        have h1 : z ∈ closure (F x '' points rightStrip) := by by_contra h2; exact h ⟨hD, h2⟩
        obtain ⟨_, hy, w, hw, rfl⟩ := mem_closure_iff.1 h1 U hU hz
        have h2 : IsOpen (points rightStrip ∩ F x ⁻¹' U) := ((hc x).mono hr).isOpen_inter_preimage rightStrip.isOpen hU
        obtain ⟨c, hc1, hc2⟩ := mem_closure_iff.1 (hCd hw) _ h2 ⟨hw, hy⟩
        exact ⟨c, hc2, hc1.2⟩
      · exact Or.inl ⟨z, hz, hD⟩
    · rintro (⟨z, hz, h⟩ | ⟨c, hc1, h⟩)
      · exact ⟨z, hz, fun h' => h h'.1⟩
      · exact ⟨_, h, fun h' => h'.2 (subset_closure ⟨c, hC hc1, rfl⟩)⟩
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.biUnion hCc fun z hz => hF z (hr (hC hz)) hU.measurableSet)

/-- A field on a fixed window is measurable if it is so as a patch. -/
theorem meas_of_patch {V : Window} {h : X → Fld V} (hm : Measurable fun x => (⟨V, h x⟩ : Patch)) : Measurable h := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have hs : tsupport (asTest ⊤ φ : PlaneTest) ⊆ points V := by
    have : ((asTest ⊤ φ : PlaneTest) : ℂ → ℝ) = φ := funext fun z => S03F1.asTest_apply (le_top : V ≤ ⊤) φ z
    rw [this]; exact φ.tsupport_subset
  have h1 := S05M6.meas_eval hm (T := fun _ => (asTest ⊤ φ : PlaneTest)) (fun _ => measurable_const) fun _ => hs
  refine (congrArg Measurable (funext fun x => ?_)).mp h1
  show h x _ = h x _
  congr 1
  ext z
  refine (Lib.N2_3.asTest_val _ hs z).trans ?_
  exact S03F1.asTest_apply (le_top : V ≤ ⊤) φ z

theorem meas_getD {β : Type} [MeasurableSpace β] {f : X → Option β} (hf : Measurable f) (b : β) : Measurable fun x => (f x).getD b := by
  refine Measurable.comp (g := fun o : Option β => o.getD b) (fun B hB => ?_) hf
  have hs : MeasurableSet (some '' B : Set (Option β)) := MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)
  have hn : MeasurableSet ({none} : Set (Option β)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have e : (fun o : Option β => o.getD b) ⁻¹' B = some '' B ∪ ({none} ∩ {_o | b ∈ B}) := by
    ext o; cases o <;> simp
  rw [e]
  exact hs.union (hn.inter (MeasurableSet.const _))

theorem meas_isSome {β : Type} [MeasurableSpace β] {f : X → Option β} (hf : Measurable f) : MeasurableSet {x | (f x).isSome} := by
  have hn : MeasurableSet ({none} : Set (Option β)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have e : {x | (f x).isSome} = f ⁻¹' {none}ᶜ := by ext x; simp [Option.isSome_iff_ne_none]
  rw [e]; exact hf hn.compl

end Meas

end MoT.S08H
