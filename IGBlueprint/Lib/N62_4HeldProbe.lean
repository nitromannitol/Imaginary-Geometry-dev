import IGBlueprint.Lib.N62_4ProbeSide
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N2_3Obs

/-! Both held stages carry simultaneous strictly overshot terminal probe
tests, read under each of their own conditional initial laws. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N62_4

open N1_1 N15_3
local instance : Countable Side := Function.Injective.countable
  (f := fun s : Side => match s with | .left => false | .right => true)
  (by intro s t h; cases s <;> cases t <;> simp_all)
local notation "Initial" => Word × (ℕ → ℝ)
local notation "Output" => Stage × HField

/-- A Borel read of the total weight of the finite original word. -/
theorem measurable_total (s : Side) : Measurable fun w : Word => w.total s := by
  have hm (n : ℕ) : Measurable fun w : Word => w.cum s (n:ℝ) :=
    (N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk measurable_id)
  have he : (fun w : Word=>w.total s) = fun w=>limUnder atTop (fun n : ℕ=>w.cum s (n:ℝ)) := by
    funext w
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (N5_2.eventually_cum_total w s)
    have hlim : Tendsto (fun n : ℕ=>w.cum s (n:ℝ)) atTop (𝓝 (w.total s)) :=
      tendsto_const_nhds.congr' (Filter.Eventually.mono h fun _ he => he.symm)
    exact hlim.limUnder_eq.symm
  rw [he]
  exact (StronglyMeasurable.limUnder fun n=>(hm n).stronglyMeasurable).measurable

/-- The probe is beyond every original labelled vertex on its side.
The total padded reads are suitable for measurable varying words. -/
def Far (w : Word) (s : Side) (x : ℝ) : Prop :=
  ∀ i : ℕ, |((w.atSide s).getD i (0,0)).1|≤|x|

theorem measurableSet_far (s : Side) : MeasurableSet {p : Word × ℝ | Far p.1 s p.2} := by
  have he : {p : Word × ℝ | Far p.1 s p.2} = ⋂ i : ℕ,
      {p : Word × ℝ | |((p.1.atSide s).getD i (0,0)).1|≤|p.2|} := by ext p; simp [Far]
  rw [he]
  exact MeasurableSet.iInter fun i=>measurableSet_le
    (((N42_1WordReads.measurable_getD s i).fst.comp measurable_fst).abs) measurable_snd.abs

theorem far_member {w : Word} {s : Side} {x : ℝ} (h : Far w s x) {q : ℝ×ℝ}
    (hq : q∈w.atSide s) : |q.1|≤|x| := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.1 hq
  have he := h i.val
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.2] at he
  simp only [Option.getD_some] at he
  rw [← List.get_eq_getElem,hi] at he
  exact he

/-- Beyond all original force locations the cumulative is the total. -/
theorem far_cum_total {w : Word} {s : Side} {x : ℝ} (h : Far w s x) : w.cum s |x|=w.total s := by
  unfold Word.cum Word.total
  apply Finset.sum_congr rfl
  intro i hi
  exact if_pos (far_member h (List.get_mem _ i))

/-- The reflected representation makes the left and right tests use the
same jointly measurable strict overshoot event. -/
def SideOvershot (s : Side) (c : Curve) (x : ℝ) : Prop :=
  s.select (Overshot (cmap iso_mirror c) (-x)) (Overshot c x)

theorem measurableSet_sideOvershot (s : Side) :
    MeasurableSet {p : Curve × ℝ | SideOvershot s p.1 p.2} := by
  cases s with
  | right => exact measurableSet_overshot
  | left => exact ((measurable_cmap iso_mirror).comp measurable_fst |>.prodMk measurable_snd.neg) measurableSet_overshot

/-- Under each ready word, every fixed eligible probe passes its entire
terminal test. Earlier inadmissible separated intervals are permitted. -/
theorem ae_side_probe {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) (s : Side) (x : ℝ)
    (hx : x∈s.ray) (hf : Far w s x) (hL : w.total s∈Ioo (-2) (avoid k))
    (hR : -2<w.total s.opp) :
    ∀ᵐ c ∂chordal k w,c.finish=pole → SideOvershot s c x := by
  have hcrit : crit k<w.cum s |x| := by
    rw [far_cum_total hf]
    unfold crit
    linarith [hk.2,hL.1]
  cases s with
  | right =>
    have hxp : 0<x := by simpa [Side.ray,Side.sign] using hx
    have hfar : ∀ q∈w.right,q.1≤x := fun q hq =>
      (le_abs_self q.1).trans (by simpa [abs_of_pos hxp] using far_member hf hq)
    exact ae_chord_overshot hk hw hxp hfar hcrit hL.2 hR
  | left =>
    have hxneg : x<0 := by simpa [Side.ray,Side.sign] using hx
    have hfar : ∀ q∈w.left,x≤q.1 := by
      intro q hq
      have hq' := far_member hf hq
      rw [abs_of_neg hxneg] at hq'
      linarith [neg_le_abs q.1]
    have hfar' : ∀ q∈w.swap.right,q.1≤-x := by
      rintro _ hq
      change _∈w.left.map (fun p : ℝ×ℝ=>(-p.1,p.2)) at hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hq
      exact neg_le_neg (hfar p hp)
    have hg := ae_chord_overshot hk (N5_4.swap_ready w hw) (neg_pos.2 hxneg) hfar'
      (by rw [cum_swap_right,abs_neg]; exact hcrit) (by rw [total_swap]; exact hL.2)
      (by rw [total_swap]; exact hR)
    have hE : MeasurableSet {c : Curve | c.finish=pole → Overshot c (-x)} := by
      rw [show {c : Curve | c.finish=pole → Overshot c (-x)} =
        {c : Curve | c.finish=pole}ᶜ ∪ {c | Overshot c (-x)} by
        ext c; simp only [mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]]
      exact N15_3.measurableSet_finish_pole.compl.union ((measurable_id.prodMk measurable_const) measurableSet_overshot)
    rw [chordal_swap hk.1 hw.1] at hg
    have hg' := (ae_map_iff (measurable_cmap iso_mirror).aemeasurable hE).1 hg
    filter_upwards [hg'] with c h hfin
    apply h
    rw [finish_cmap,hfin]
    rfl

/-- All eligible probes, including their randomly chosen coordinates,
are tested jointly on a single measurable set of initial data and
actual field/stage pairs. -/
def ProbeTests (k : ℝ) (p : Initial × Output) : Prop :=
  let c := Curve.ofRaw (PathMeasurable.raw p.2.1)
  ∀ (s : Side) (n : ℕ),
    p.1.2 n∈s.ray → Far p.1.1 s (p.1.2 n) → p.1.1.total s∈Ioo (-2) (avoid k) →
    -2<p.1.1.total s.opp → c.finish=pole → SideOvershot s c (p.1.2 n)

/-- The paired law read on the Borel path version is the actual chordal
law of the fixed initial word. -/
theorem coupled_raw_path (k : ℝ) (hk : 0<k) (w : Word) (hw : w.ordered) :
    (coupled k w).map (fun p=>Curve.ofRaw (PathMeasurable.raw p.1))=chordal k w := by
  show (coupled k w).map ((fun a=>Curve.ofRaw (PathMeasurable.raw a))∘Prod.fst)=_
  rw [←Measure.map_map PathMeasurable.measurable_path' measurable_fst,N15_6.coupled_fst hk hw]
  unfold chordal
  exact Measure.map_congr ((N3_2.ae_good (N2_6.isStageLaw_stageLaw hk hw)).mono fun a ha=>
    (PathMeasurable.path_eq_raw ha).symm)

/-- All elements of the two countable probe lists are tested before
choosing any particular terminal neighborhood or late probe. -/
theorem measurableSet_probeTests (k : ℝ) : MeasurableSet {p : Initial × Output | ProbeTests k p} := by
  let E (s : Side) (n : ℕ) : Set (Initial × Output) := {p |
    p.1.2 n∈s.ray ∧ Far p.1.1 s (p.1.2 n) ∧ p.1.1.total s∈Ioo (-2) (avoid k) ∧
    -2<p.1.1.total s.opp ∧ (Curve.ofRaw (PathMeasurable.raw p.2.1)).finish=pole}
  let S (s : Side) (n : ℕ) : Set (Initial × Output) := {p |
    SideOvershot s (Curve.ofRaw (PathMeasurable.raw p.2.1)) (p.1.2 n)}
  have he : {p : Initial × Output | ProbeTests k p} = ⋂ s : Side, ⋂ n : ℕ, (E s n)ᶜ ∪ S s n := by
    ext p
    simp only [ProbeTests,mem_setOf_eq,mem_iInter,mem_union,mem_compl_iff,E,S]
    constructor
    · intro h s n
      by_cases hh : p.1.2 n∈s.ray ∧ Far p.1.1 s (p.1.2 n) ∧ p.1.1.total s∈Ioo (-2) (avoid k) ∧
          -2<p.1.1.total s.opp ∧ (Curve.ofRaw (PathMeasurable.raw p.2.1)).finish=pole
      · exact Or.inr (h s n hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2)
      · exact Or.inl hh
    · intro h s n h₁ h₂ h₃ h₄ h₅
      exact (h s n).resolve_left (fun hn=>hn ⟨h₁,h₂,h₃,h₄,h₅⟩)
  have hW : Measurable (fun p : Initial × Output=>p.1.1) := measurable_fst.fst
  have hC : Measurable (fun p : Initial × Output=>Curve.ofRaw (PathMeasurable.raw p.2.1)) :=
    PathMeasurable.measurable_path'.comp measurable_snd.fst
  have hX (n : ℕ) : Measurable (fun p : Initial × Output=>p.1.2 n) := (measurable_pi_apply n).comp measurable_fst.snd
  have hE (s : Side) (n : ℕ) : MeasurableSet (E s n) := by
    apply MeasurableSet.inter
    · change MeasurableSet {p : Initial × Output | 0<s.sign*p.1.2 n}
      exact measurableSet_lt measurable_const ((hX n).const_mul s.sign)
    · exact ((hW.prodMk (hX n)) (measurableSet_far s)).inter
        (((measurable_total s).comp hW measurableSet_Ioo).inter
          ((measurableSet_lt measurable_const ((measurable_total s.opp).comp hW)).inter
            (hC N15_3.measurableSet_finish_pole)))
  have hS (s : Side) (n : ℕ) : MeasurableSet (S s n) :=
    (hC.prodMk (hX n)) (measurableSet_sideOvershot s)
  rw [he]
  exact MeasurableSet.iInter fun s=>MeasurableSet.iInter fun n=>(hE s n).compl.union (hS s n)

/-- The complete countable terminal test transfers through one held
stage's own conditional law. -/
theorem ae_held_probes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : flowing k) {w : Ω→Word} {probes : Ω→ℕ→ℝ} {X : Ω→Stage} {f : Ω→HField}
    (hD : Conditional P (fun x => (w x,probes x)) (fun x => (X x,f x))
      (fun b J => b.1.ready ∧ J ≪ coupled k b.1)) :
    ∀ᵐ x ∂P, ∀ (s : Side) (n : ℕ),
      probes x n∈s.ray → Far (w x) s (probes x n) →
      (w x).total s∈Ioo (-2) (avoid k) → -2<(w x).total s.opp →
      (X x).life=⊤ → SideOvershot s (X x).path (probes x n) := by
  have transfer {E : Set (Initial × Output)} (hE : MeasurableSet E)
      (h : ∀ b : Initial, b.1.ready → ∀ᵐ z ∂coupled k b.1, (b,z)∈E) :
      ∀ᵐ x ∂P, ((w x,probes x),(X x,f x))∈E := by
    apply N1_1.ae_of_conditional hD hE
    intro b J hJ
    exact hJ.2.ae_le (h b hJ.1)
  have htest : ∀ᵐ x ∂P, ProbeTests k ((w x,probes x),(X x,f x)) := by
    apply transfer (measurableSet_probeTests k)
    intro b hb
    unfold ProbeTests
    dsimp only
    apply ae_all_iff.2
    intro s
    apply ae_all_iff.2
    intro n
    by_cases h : b.2 n∈s.ray ∧ Far b.1 s (b.2 n) ∧ b.1.total s∈Ioo (-2) (avoid k) ∧ -2<b.1.total s.opp
    · have ht := ae_side_probe hk hb s (b.2 n) h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [←coupled_raw_path k hk.1 b.1 hb.1] at ht
      have hu := ae_of_ae_map (PathMeasurable.measurable_path'.comp measurable_fst).aemeasurable ht
      exact hu.mono fun p hp _ _ _ _=>hp
    · exact ae_of_all _ fun p h₁ h₂ h₃ h₄ _=>(h ⟨h₁,h₂,h₃,h₄⟩).elim
  have hgood : ∀ᵐ x ∂P, X x∈PathMeasurable.good := by
    apply transfer
      (show MeasurableSet {p : Initial × Output | p.2.1∈PathMeasurable.good} from
        measurable_snd.fst PathMeasurable.measurableSet_good)
    intro b hb
    have h := N3_2.ae_good (N2_6.isStageLaw_stageLaw hk.1 hb.1)
    rw [←N15_6.coupled_fst hk.1 hb.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [htest,hgood] with x ht hg s n hx hf hL hR htop
  have hend : (Curve.ofRaw (PathMeasurable.raw (X x))).finish=pole := by
    rw [N4_3Rep.finish_ofRaw,PathMeasurable.raw_apply,if_pos hg]
    simp [Stage.fromTime,Stage.endPoint,htop]
  rw [PathMeasurable.path_eq_raw hg]
  exact ht s n hx hf hL hR hend

end IGBlueprint.Lib.N62_4
