import IGBlueprint.Lib.N69_2FinGapUni
import IGBlueprint.Lib.N64_6FinEvt

/-!
# Node 69.2, `GapStep`: the condition on the pieces is universally measurable

`Wd`: the data (path `X`, chord `T`, two walks, a lap, the values of the slit chart at a dense sequence). `Cnd`: `Φ` is a lift of the slit chart and `c` is the code
of a cell between the walks. `Draw`: the piece of `X` in the image of the cell is the image of the piece of `T`. **`um_draw'`**: the set of data for which
all `Φ`, `c` with `Cnd` satisfy `Draw` is universally measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open IGBlueprint.Lib.N29_8Plane (Hs meas_ex)

attribute [-instance] IGBlueprint.curveTopology

instance sphSec : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
instance sphStd : StandardBorelSpace Sph := N51_1Fin.Tre.sb_sph

variable {u : ℂ} {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The data of the event. -/
abbrev Wd := (Curve × Curve) × (Curve × Curve) × ℤ × (ℕ → Sph)

/-- A map on the closed half of the sphere, extended. -/
def evC (Φ : C(Cp, Sph)) (x : Sph) : Sph := open Classical in if h : x ∈ closure half then Φ ⟨x, h⟩ else pole

theorem evC_in (Φ : C(Cp, Sph)) {x : Sph} (h : x ∈ closure half) : evC Φ x = Φ ⟨x, h⟩ := dite_eq_left h

theorem evC_cont (Φ : C(Cp, Sph)) : ContinuousOn (evC Φ) (closure half) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact Φ.continuous.congr fun z => (evC_in Φ z.2).symm

theorem meas_ev {f : Ω → C(Cp, Sph)} {x : Ω → Sph} (hf : Measurable f) (hx : Measurable x) : Measurable fun ω => evC (f ω) (x ω) := by
  classical
  have hc : MeasurableSet (closure half) := isClosed_closure.measurableSet
  let r : Sph → Cp := fun y => ⟨if y ∈ closure half then y else pt 0, by split_ifs with h; exacts [h, N17_2Chart.pt_zero_mem]⟩
  have hr : Measurable r := (Measurable.ite hc measurable_id measurable_const).subtype_mk
  have hK : CompactSpace Cp := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have h1 : Continuous fun p : C(Cp, Sph) × Cp => p.1 p.2 := ContinuousEval.continuous_eval
  have h2 : Measurable fun ω => f ω (r (x ω)) := h1.measurable.comp (hf.prodMk (hr.comp hx))
  have h3 := @Measurable.ite Ω Sph _ _ _ _ _ (fun _ => Classical.propDecidable _) (hx hc) h2 (measurable_const (a := (pole : Sph)))
  convert h3 using 2 with ω
  unfold evC
  by_cases h : x ω ∈ closure half
  · rw [dite_eq_left h, ite_eq_left h]
    congr 1
    exact Subtype.ext (ite_eq_left h).symm
  · rw [dite_eq_right h, ite_eq_right h]

theorem meas_mapE {f : Ω → C(Cp, Sph)} (hf : Measurable f) {G : Ω → Curve} (hG : Measurable G) : Measurable fun ω => mapOn (evC (f ω)) (closure half) (G ω) := by
  classical
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hS : MeasurableSet {ω | (G ω).trace ⊆ closure half} := meas_half.preimage hG
  have h2 := (CurveBorel.continuous_ofRaw.measurable.comp (N4_6RandomMap.measurable_rawImage hK ⟨pt 0, N17_2Chart.pt_zero_mem⟩)).comp (hf.prodMk hG)
  have h3 := @Measurable.ite Ω Curve _ _ _ _ _ (fun _ => Classical.propDecidable _) hS h2 hG
  convert h3 using 2 with ω
  unfold mapOn
  split_ifs with h
  · exact (N4_6RandomMap.rawImage_eq hK (evC_cont (f ω)) (fun z => (evC_in (f ω) z.2).symm) h).symm
  · rfl

/-- A dense sequence of the half-plane. -/
def zz (k : ℕ) : ℂ := haveI : Nonempty Hs := ⟨⟨Complex.I, N64_6Fin.I_mem⟩⟩; (denseSeq Hs k : Hs).1
theorem zz_mem (k : ℕ) : zz k ∈ H := by unfold zz; exact Subtype.prop _

/-- Two continuous maps on the half-plane which are equal at the sequence are equal. -/
theorem zz_ext {f g : ℂ → Sph} (hf : ContinuousOn f H) (hg : ContinuousOn g H) (h : ∀ k, f (zz k) = g (zz k)) : EqOn f g H := by
  have : Nonempty Hs := ⟨⟨Complex.I, N64_6Fin.I_mem⟩⟩
  have h1 : (fun z : Hs => f z.1) = fun z : Hs => g z.1 :=
    (denseRange_denseSeq Hs).equalizer (continuousOn_iff_continuous_domRestrict.1 hf) (continuousOn_iff_continuous_domRestrict.1 hg) (funext h)
  exact fun z hz => congrFun h1 ⟨z, hz⟩

/-- The covering map on the half-plane. -/
def Tc (u : ℂ) (x : Sph) : Sph := open Classical in if x ∈ half then coverOut u x else pole

theorem out_contH (hu : u ∈ H) : ContinuousOn (coverOut u) half := by
  rintro _ ⟨v, hv, rfl⟩
  have h1 := N59_2Fin.ne_zero_of_im hv
  have h2 := N59_2Fin.ne_one_of_norm (N59_2Fin.norm_ec_lt hv)
  have h3 : ContinuousAt (fun z : ℂ => coverOut u (pt z)) v := by
    have h4 : ContinuousAt (fun z : ℂ => pt (N59_2Fin.cv u z)) v := OnePoint.continuous_coe.continuousAt.comp (N59_2Fin.hasDerivAt_cv hu h1 h2).continuousAt
    refine h4.congr ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hv] with z hz
    exact (N59_2Fin.pt_cv hu (N59_2Fin.ne_zero_of_im hz) (N59_2Fin.ne_one_of_norm (N59_2Fin.norm_ec_lt hz))).symm
  exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 h3).continuousWithinAt

theorem meas_Tc (hu : u ∈ H) : Measurable (Tc u) := by
  classical
  have h := (out_contH hu).measurable_piecewise (continuousOn_const (c := (pole : Sph))) N17_2Far.isOpen_half.measurableSet
  convert h using 1
  funext x; unfold Tc Set.piecewise; split_ifs <;> rfl

/-- The conditions on a lift `Φ` and a code `c`. -/
structure Cnd (u : ℂ) (n : ℕ) (x : Wd) (Φ : C(Cp, Sph)) (c : Cod) : Prop where
  cov : ∀ k, Tc u (evC Φ (pt (zz k))) = x.2.2.2 k
  maps : ∀ z ∈ H, evC Φ (pt z) ∈ half
  lap : ∃ y ∈ closure half, evC Φ y = lapAt x.2.2.1
  cht : ChtRel x.2.1.1 x.2.1.2 n c

/-- The piece of the path in the image of the cell is the image of the piece of the chord. -/
def Draw (x : Wd) (Φ : C(Cp, Sph)) (c : Cod) : Prop :=
  x.1.1.between (evC Φ (c.sp pole)) (evC Φ (c.sp (pt 0))) = mapOn (evC Φ) (closure half) (x.1.2.between (c.sp pole) (c.sp (pt 0)))

theorem meas_maps : MeasurableSet {Φ : C(Cp, Sph) | ∀ z ∈ H, evC Φ (pt z) ∈ half} := by
  have hK : CompactSpace Cp := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hc : Continuous fun q : C(Cp, Sph) × Hs => q.1 (⟨pt q.2.1, subset_closure ⟨_, q.2.2, rfl⟩⟩ : Cp) :=
    ContinuousEval.continuous_eval.comp (continuous_fst.prodMk ((OnePoint.continuous_coe.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
  have h := (measurableSet_setOfPred.2 (meas_ex (S := {q : C(Cp, Sph) × Hs | q.1 (⟨pt q.2.1, subset_closure ⟨_, q.2.2, rfl⟩⟩ : Cp) ∈ halfᶜ})
    (N17_2Far.isOpen_half.isClosed_compl.preimage hc))).compl
  convert h using 1
  ext Φ
  have e : ∀ z (hz : z ∈ H), evC Φ (pt z) = Φ ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩ := fun z hz => evC_in Φ _
  constructor
  · rintro h1 ⟨⟨z, hz⟩, h2⟩; exact h2 (e z hz ▸ h1 z hz)
  · intro h1 z hz
    by_contra h2
    exact h1 ⟨⟨z, hz⟩, fun h3 => h2 (by rw [e z hz]; exact h3)⟩

theorem meas_lap (y : Sph) : MeasurableSet {Φ : C(Cp, Sph) | ∃ x ∈ closure half, evC Φ x = y} := by
  have hK : CompactSpace Cp := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have h1 : IsOpen {Φ : C(Cp, Sph) | MapsTo Φ univ {y}ᶜ} := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_compl_singleton
  convert h1.measurableSet.compl using 1
  ext Φ
  constructor
  · rintro ⟨x, hx, e⟩ h; exact h (mem_univ (⟨x, hx⟩ : Cp)) (by rw [← evC_in Φ hx]; exact e)
  · intro h
    by_contra h2
    exact h fun x _ e => h2 ⟨x.1, x.2, (evC_in Φ x.2).trans e⟩

theorem meas_cnd (hu : u ∈ H) (n : ℕ) : MeasurableSet {q : Wd × (C(Cp, Sph) × Cod) | Cnd u n q.1 q.2.1 q.2.2} := by
  have mΦ : Measurable fun q : Wd × (C(Cp, Sph) × Cod) => q.2.1 := measurable_fst.comp measurable_snd
  have h1 : MeasurableSet {q : Wd × (C(Cp, Sph) × Cod) | ∀ k, Tc u (evC q.2.1 (pt (zz k))) = q.1.2.2.2 k} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun ((meas_Tc hu).comp (meas_ev mΦ measurable_const)) ((measurable_pi_apply k).comp measurable_fst.snd.snd.snd)
  have h2 : MeasurableSet {q : Wd × (C(Cp, Sph) × Cod) | ∀ z ∈ H, evC q.2.1 (pt z) ∈ half} := meas_maps.preimage mΦ
  have h3 : MeasurableSet {q : Wd × (C(Cp, Sph) × Cod) | ∃ y ∈ closure half, evC q.2.1 y = lapAt q.1.2.2.1} := by
    have e : {q : Wd × (C(Cp, Sph) × Cod) | ∃ y ∈ closure half, evC q.2.1 y = lapAt q.1.2.2.1} =
        ⋃ m : ℤ, {q | q.1.2.2.1 = m} ∩ {q | ∃ y ∈ closure half, evC q.2.1 y = lapAt m} := by
      ext q; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, h, h'⟩ => h ▸ h'⟩
    rw [e]
    exact MeasurableSet.iUnion fun m => (measurable_fst.snd.snd.fst (measurableSet_singleton m)).inter ((meas_lap _).preimage mΦ)
  have h4 : MeasurableSet {q : Wd × (C(Cp, Sph) × Cod) | ChtRel q.1.2.1.1 q.1.2.1.2 n q.2.2} :=
    (chtStep n).preimage (measurable_fst.snd.fst.prodMk (measurable_snd.comp measurable_snd))
  convert h1.inter (h2.inter (h3.inter h4)) using 1
  ext q
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem meas_draw : MeasurableSet {q : Wd × (C(Cp, Sph) × Cod) | Draw q.1 q.2.1 q.2.2} := by
  have mΦ : Measurable fun q : Wd × (C(Cp, Sph) × Cod) => q.2.1 := measurable_fst.comp measurable_snd
  have mc : Measurable fun q : Wd × (C(Cp, Sph) × Cod) => q.2.2 := measurable_snd.comp measurable_snd
  exact measurableSet_eq_fun (meas_between measurable_fst.fst.fst (meas_ev mΦ (meas_csp mc pole)) (meas_ev mΦ (meas_csp mc (pt 0))))
    (meas_mapE mΦ (meas_between measurable_fst.fst.snd (meas_csp mc pole) (meas_csp mc (pt 0))))

/-- **The condition on the pieces is universally measurable.** -/
theorem um_draw' (hu : u ∈ H) : UM {x : Wd | ∀ n Φ c, Cnd u n x Φ c → Draw x Φ c} := by
  have h : ∀ n, UM {x : Wd | ∀ y : C(Cp, Sph) × Cod, (x, y) ∈ {q : Wd × (C(Cp, Sph) × Cod) | Cnd u n q.1 q.2.1 q.2.2} → Draw (x, y).1 (x, y).2.1 (x, y).2.2} :=
    fun n => um_forall (Q := fun q => Draw q.1 q.2.1 q.2.2) (meas_cnd hu n) (meas_draw.preimage measurable_subtype_coe)
  convert UM.iInter h using 1
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  exact ⟨fun h n y h1 => h n y.1 y.2 h1, fun h n Φ c h1 => h n (Φ, c) h1⟩

end IGBlueprint.Lib.N69_2Fin
