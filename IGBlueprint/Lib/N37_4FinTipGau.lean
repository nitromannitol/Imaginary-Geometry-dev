import IGBlueprint.Lib.N37_4FinTipNor
import IGBlueprint.Lib.N37_4FinTipDrp
import IGBlueprint.Lib.N37_4FinTipOrd
import IGBlueprint.Lib.N37_4FinLawDefs

/-!
# Node 37.4: the field in a face given a stopped part with a free tip

`zOf`: the part and the field in the face `C`, read from the field. `wOt`: the fields in the other faces. They are independent (`indep_zw`),
the event of a stop at a free tip is a condition on each of them (`ok_iff`), and the record of the ray up to the stop is a function of the
stopped part and of the fields in the other faces (`ft_read`). `tip_char`: each test of the field in `C` is normal given the stopped part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive encR decR)
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {p : Seed} {U C : Window} {a : Ray} {S : PrefixStop} {J : Measure (MaxPair U)} {D₀ : Window → SlitFace}
  {G : (C : Window) → Fld C → Response} {f : ℚ → Ray → ℤ}

/-- The other faces. -/
abbrev Oth (U : Window) (a : Ray) (C : Window) := {V : Window // Face U a V ∧ V ≠ C}

/-- The part and the field in `C`, from the field. -/
def zOf (G : (C : Window) → Fld C → Response) (C : Window) (y : MaxPair U) : Reply C := (G C (restrictField C y.2), restrictField C y.2)

/-- The fields in the other faces. -/
def wOt (U : Window) (a : Ray) (C : Window) (y : MaxPair U) : (V : Oth U a C) → Fld V.1 := fun V => restrictField V.1 y.2

/-- The parts which are stopped at a free tip. -/
def Rs (S : PrefixStop) (C : Window) : Set (Reply C) := {x | x.1.reaches S ∧ atFreeTip C (tipPart S x)}

/-- The earlier faces are crossed. -/
def Wo (U : Window) (a : Ray) (C : Window) (D₀ : Window → SlitFace) (G : (C : Window) → Fld C → Response) : Set ((V : Oth U a C) → Fld V.1) :=
  {w | ∀ V : Oth U a C, (D₀ V.1).inOrder (D₀ C) → (G V.1 (w V)).closed = true}

/-- Good samples. -/
structure TOk (p : Seed) (U : Window) (a : Ray) (D₀ : Window → SlitFace) (G : (C : Window) → Fld C → Response) (f : ℚ → Ray → ℤ)
    (y : MaxPair U) : Prop where
  gd : TGd U y.1
  rg : N25_1Fin.Rg p U y.1
  psv : Psv U y.1
  idx : IdxR U a y.1 f
  pas : Passes U a y.1 D₀
  read : ∀ C, Face U a C → Enters U y.1 C → resp U y.1 C = G C (restrictField C y.2)
  ent : ∀ C, Face U a C → (Enters U y.1 C ↔ ∀ V, Face U a V → (D₀ V).inOrder (D₀ C) → (G V (restrictField V y.2)).closed = true)

theorem ae_tok (h : Fib p U a J) (F : Fibre p U a D₀ J G) : ∃ f, ∀ᵐ y ∂J, TOk p U a D₀ G f y := by
  obtain ⟨f, hf⟩ := h.idx
  refine ⟨f, ?_⟩
  filter_upwards [h.good, h.rg, h.psv, hf, F.passes, F.ae_read, F.enters_iff] with y h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

namespace TOk

variable {y y' : MaxPair U} (hy : TOk p U a D₀ G f y) (hD : SlitFace.decomposition p U a D₀) (hC : Face U a C)
include hy hC

include hD in
theorem ent_iff : Enters U y.1 C ↔ wOt U a C y ∈ Wo U a C D₀ G := by
  rw [hy.ent C hC]
  exact ⟨fun h V hV => h V.1 V.2.1 hV, fun h V hV ho => h ⟨V, hV, ord_ne hD hC ho⟩ ho⟩

/-- **The stopped part is the part up to the hitting time.** -/
theorem tip_eq (hS : S.Valid) (hE : Ev U C S y.1) : tipPart S (zOf G C y) = Bt U C y.1 (Tt U C S y.1) := by
  have hT := Tt_hit hy.gd.fine hS hE
  have he : Enters U y.1 C := ⟨_, hT.1⟩
  show (G C (restrictField C y.2)).cut S = _
  rw [← hy.read C hC he]
  exact (hit_reach hy.gd.fine hS he).2 _ hT

include hD in
theorem ev_iff (hS : S.Valid) : Ev U C S y.1 ↔ zOf G C y ∈ Rs S C ∧ wOt U a C y ∈ Wo U a C D₀ G := by
  rw [← hy.ent_iff hD hC]
  have key : ∀ he : Enters U y.1 C, zOf G C y ∈ Rs S C ↔ Ev U C S y.1 := fun he => by
    have h1 := (hit_reach hy.gd.fine hS he).1
    rw [hy.read C hC he] at h1
    exact h1
  constructor
  · intro hE
    have he : Enters U y.1 C := ⟨_, (Tt_hit hy.gd.fine hS hE).1⟩
    exact ⟨(key he).2 hE, he⟩
  · rintro ⟨h1, he⟩; exact (key he).1 h1

include hD in
/-- **The stopped part and the fields in the other faces determine the record up to the stop.** -/
theorem ft_inj (ho : IsOpen (points U \ Ray.rangeAt U 0 a)) (hS : S.Valid) (hy' : TOk p U a D₀ G f y') (hE : Ev U C S y.1) (hE' : Ev U C S y'.1)
    (hc : tipPart S (zOf G C y) = tipPart S (zOf G C y')) (hw : wOt U a C y = wOt U a C y') : Ft U C S y = Ft U C S y' := by
  have hT := Tt_hit hy.gd.fine hS hE
  have hT' := Tt_hit hy'.gd.fine hS hE'
  rw [hy.tip_eq hC hS hE, hy'.tip_eq hC hS hE'] at hc
  have h1 := front_of_parts hy.gd.fine hy'.gd.fine hD hy.pas hy'.pas ho hC hT.1 hT'.1 hc fun V hV hne h2 h3 => by
    rw [hy.read V hV h2, hy'.read V hV h3]
    exact congrArg (G V) (congrFun hw ⟨V, hV, hne⟩)
  obtain ⟨h2, h3⟩ := sample_of_front hy.rg hy'.rg hy.gd.fine hy'.gd.fine hy.psv hy'.psv hy.idx hy'.idx hT.1.1 hT'.1.1 h1
  rw [Ft_ev hE, Ft_ev hE', ← h2, h3]

end TOk

/-! ### Independence -/

section Meas

variable (F : Fibre p U a D₀ J G) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) (hC : Face U a C)
include F hr hC

theorem measurable_zOf : Measurable (zOf (U := U) G C) :=
  ((F.readG C hC).comp ((hr C hC).comp measurable_snd)).prodMk ((hr C hC).comp measurable_snd)

omit F hC in
theorem measurable_wOt : Measurable (wOt U a C) := measurable_pi_iff.2 fun V => (hr V.1 V.2.1).comp measurable_snd

/-- **The field in the face is independent of the fields in the other faces.** -/
theorem indep_zw : IndepFun (zOf G C) (wOt U a C) J := by
  have := F.prob
  let μ : {C : Window // Face U a C} → MeasurableSpace (MaxPair U) := fun V =>
    MeasurableSpace.comap (fun y : MaxPair U => restrictField V.1 y.2) inferInstance
  have hle : ∀ V, μ V ≤ (inferInstance : MeasurableSpace (MaxPair U)) := fun V => ((hr V.1 V.2).comp measurable_snd).comap_le
  have hdis : Disjoint ({⟨C, hC⟩} : Set {C : Window // Face U a C}) {V | V.1 ≠ C} := by
    rw [Set.disjoint_singleton_left]; exact fun h => h rfl
  have h1 := indep_iSup_of_disjoint hle F.indep_all hdis
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h1 ?_) ?_
  · have h2 : μ ⟨C, hC⟩ ≤ ⨆ V ∈ ({⟨C, hC⟩} : Set {C : Window // Face U a C}), μ V := le_iSup₂ (f := fun V (_ : V ∈ _) => μ V) _ (mem_singleton _)
    refine le_trans ?_ h2
    have e : zOf G C = (fun x : Fld C => ((G C x, x) : Reply C)) ∘ fun y : MaxPair U => restrictField C y.2 := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((F.readG C hC).prodMk measurable_id).comap_le
  · refine measurable_iff_comap_le.1 (@measurable_pi_iff _ _ _ (_) _ _ |>.2 fun V => ?_)
    have h2 : μ ⟨V.1, V.2.1⟩ ≤ ⨆ V ∈ {V : {C : Window // Face U a C} | V.1 ≠ C}, μ V :=
      le_iSup₂ (f := fun V (_ : V ∈ {V : {C : Window // Face U a C} | V.1 ≠ C}) => μ V) ⟨V.1, V.2.1⟩ V.2.2
    exact measurable_iff_comap_le.2 h2

omit hr hC in
theorem measurable_wo : MeasurableSet (Wo U a C D₀ G) := by
  have : Countable (Oth U a C) := by
    have := (faces_countable U a).to_subtype
    exact Function.Injective.countable (f := fun V : Oth U a C => (⟨V.1, V.2.1⟩ : {C : Window | Face U a C})) fun V W h => Subtype.ext (Subtype.mk.inj h)
  have e : Wo U a C D₀ G = ⋂ V : Oth U a C, ⋂ _ : (D₀ V.1).inOrder (D₀ C), {w | (G V.1 (w V)).closed = true} := by
    ext w; simp only [Wo, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun V => MeasurableSet.iInter fun _ => ?_
  exact (measurable_closed.comp ((F.readG V.1 V.2.1).comp (measurable_pi_apply V))) (measurableSet_singleton true)

end Meas

theorem measurable_rs (hS : S.Valid) : MeasurableSet (Rs S C) := by
  have h1 : MeasurableSet {x : Reply C | x.1.reaches S} := by
    have e : {x : Reply C | x.1.reaches S} = ⋃ i, {x : Reply C | x.1.pieces i ∈ S.live} := by
      ext x; rw [mem_iUnion]; rfl
    rw [e]
    exact MeasurableSet.iUnion fun i => ((measurable_pi_apply i).comp (measurable_pieces.comp measurable_fst)) (StrongMarkov.measurableSet_live hS)
  exact h1.inter (measurable_tipPart hS (measurable_free C))

end IGBlueprint.Lib.N37_4Fin
