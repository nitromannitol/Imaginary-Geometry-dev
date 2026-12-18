import IGBlueprint.Lib.N28_3DiskBank
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N29_1EntranceRestart
import IGBlueprint.Lib.RMkStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The reciprocal one-mark words with appropriate strength and ordered
cut coordinate form a Borel set of actual entrance records. -/
def reciprocalRecordSet (ρ : ℝ) : Set CircleWord :=
  {a | a.data[1]? = none ∧ a.data[0]? ∈ (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ,1)})} ∩
  {a | RMk.headV a+fullTurn-a.w ∈ Icc (0 : ℝ) fullTurn}

theorem measurableSet_reciprocalRecordSet (ρ : ℝ) : MeasurableSet (reciprocalRecordSet ρ) := by
  have hdata : MeasurableSet {a : CircleWord | a.data[1]? = none ∧
      a.data[0]? ∈ (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ,1)})} := by
    show MeasurableSet ((fun a : CircleWord => a.data[1]?) ⁻¹' {none} ∩
      (fun a : CircleWord => a.data[0]?) ⁻¹' (some '' {p : ℝ × ℝ × ℤ | p.2 = (ρ,1)}))
    refine ((RMk.measurable_getElem 1) ?_).inter ((RMk.measurable_getElem 0) ?_)
    · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_,?_,rfl⟩)
      exact measurable_snd (measurableSet_singleton _)
  exact hdata.inter (isClosed_Icc.measurableSet.preimage ((RMk.measurable_headV.add_const fullTurn).sub RMk.measurable_cw))

theorem reciprocalRecordSet_word {ρ : ℝ} {a : CircleWord} (ha : a ∈ reciprocalRecordSet ρ) :
    a = CircleWord.reciprocal a.w (RMk.headV a) ρ := by
  obtain ⟨⟨h1,⟨p,hp,h0⟩⟩,-⟩ := ha
  rcases a with ⟨w,l⟩
  rcases l with _ | ⟨p', _ | ⟨p'',l⟩⟩
  · simp at h0
  · simp only [List.getElem?_cons_zero,Option.some.injEq] at h0
    subst h0
    obtain ⟨v,ρ',j⟩ := p
    have hp' : (ρ',j) = (ρ,1) := hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp'
    rfl
  · simp at h1

theorem legal_reciprocalRecord {ρ : ℝ} (hρ : -2 < ρ) {a : CircleWord} (ha : a ∈ reciprocalRecordSet ρ) :
    (CircleWord.reciprocal a.w (RMk.headV a) ρ).legal := by
  have hGap (i : Fin 1) : (CircleWord.reciprocal a.w (RMk.headV a) ρ).gap i = RMk.headV a+fullTurn-a.w := by
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    simp [CircleWord.gap,CircleWord.v,CircleWord.offset,CircleWord.turns,CircleWord.reciprocal,fullTurn]
  constructor
  · exact ⟨fun i j _ => le_of_eq ((hGap i).trans (hGap j).symm),fun i => by
      change (CircleWord.reciprocal a.w (RMk.headV a) ρ).gap (i : Fin 1) ∈ Icc 0 (2*Real.pi)
      rw [hGap i]; exact ha.2⟩
  · intro x hx
    change -2 < (∑ i : Fin 1, if (CircleWord.reciprocal a.w (RMk.headV a) ρ).gap i ≤ x then
      (CircleWord.reciprocal a.w (RMk.headV a) ρ).ρ i else 0) ∧
      -2 < (∑ i : Fin 1, if x ≤ (CircleWord.reciprocal a.w (RMk.headV a) ρ).gap i then
      (CircleWord.reciprocal a.w (RMk.headV a) ρ).ρ i else 0)
    have hv : (CircleWord.reciprocal a.w (RMk.headV a) ρ).ρ (0 : Fin 1) = ρ := rfl
    simp only [Fin.sum_univ_one,hv]
    split_ifs <;> constructor <;> linarith

theorem initial_mem_reciprocalRecordSet {e : PlaneRay} (he : e.generated) (ρ t : ℝ) :
    e.initial ρ t ∈ reciprocalRecordSet ρ := by
  change CircleWord.reciprocal (e.w t) (e.v t) ρ ∈ reciprocalRecordSet ρ
  refine ⟨⟨rfl,⟨(e.v t,ρ,1),rfl,rfl⟩⟩,?_⟩
  have hX := ((he t).2.2.2 t le_rfl).1
  change e.v t+fullTurn-e.w t ∈ Icc (0 : ℝ) fullTurn
  unfold PlaneRay.v
  exact ⟨by linarith [hX.2],by linarith [hX.1]⟩

set_option maxHeartbeats 800000 in
/-- A bank test in the conditional disk is a measurable real observation
of the record, the angular marks and the regular disk representative. -/
theorem measurable_record_bank (p : Seed) (hp : p.good) (n : ℕ) :
    Measurable (fun z : ExteriorRecord × (Radial × ModField punctured p.r) =>
      capBankRead p z.1.2.2.w (RMk.headV z.1.2.2) z.2.2.rep n) := by
  have hV : (points punctured).Nonempty := by
    rw [PlaneTurn.points_punctured]
    refine ⟨(1/2 : ℂ),?_,?_⟩
    · change (1/2 : ℂ) ∈ ball (0 : ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  let X := ExteriorRecord × (Radial × ModField punctured p.r)
  have hW : Measurable (fun z : X => z.1.2.2) := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hK : Measurable (fun z : X => z.2.2.rep) :=
    (measurable_rep_window (U := punctured) (r := p.r) hV (N21_2.seed_r_pos hp)).comp
      (measurable_snd.comp measurable_snd)
  have hMarks : Measurable (fun z : X => (z.1.2.2.w,RMk.headV z.1.2.2)) :=
    (RMk.measurable_cw.prodMk RMk.measurable_headV).comp hW
  have hInput : Measurable (fun z : X => (z.2.2.rep,z.1.2.2.w,RMk.headV z.1.2.2)) := hK.prodMk hMarks
  change Measurable ((fun y : Fld punctured × (ℝ × ℝ) => capBankRead p y.2.1 y.2.2 y.1 n) ∘
    (fun z : X => (z.2.2.rep,z.1.2.2.w,RMk.headV z.1.2.2)))
  exact (measurable_capBankRead p n).comp hInput

/-- A countable integer bank-limit event is Borel in the literal entrance
record and the regular reciprocal disk field. -/
theorem measurableSet_disk_bank_limit (p : Seed) (hp : p.good) :
    MeasurableSet {z : ExteriorRecord × (Radial × ModField punctured p.r) | ∃ j : ℤ,
      Tendsto (fun n => capBankRead p z.1.2.2.w (RMk.headV z.1.2.2) z.2.2.rep n) atTop
        (𝓝 ((j : ℝ)*p.r))} := by
  let X := ExteriorRecord × (Radial × ModField punctured p.r)
  let B := fun n (z : X) => capBankRead p z.1.2.2.w (RMk.headV z.1.2.2) z.2.2.rep n
  have hB (n : ℕ) : Measurable (B n) := measurable_record_bank p hp n
  let E := fun j : ℤ => {z : X | Tendsto (fun n => B n z) atTop (𝓝 ((j : ℝ)*p.r))}
  have he : {z : X | ∃ j : ℤ, Tendsto (fun n => B n z) atTop (𝓝 ((j : ℝ)*p.r))} = ⋃ j, E j := by
    ext z
    simp only [mem_setOf_eq,mem_iUnion,E]
  change MeasurableSet {z : X | ∃ j : ℤ, Tendsto (fun n => B n z) atTop (𝓝 ((j : ℝ)*p.r))}
  rw [he]
  exact MeasurableSet.iUnion (fun j => measurableSet_tendsto_fun (l := atTop) hB measurable_const)

/-- For any actual valid reciprocal record, its conditional opening-graph
law gives a real integer bank limit at the selected opening. -/
theorem ae_fiber_disk_bank_limit {p : Seed} (hp : p.good) {a : CircleWord}
    (ha : a ∈ reciprocalRecordSet p.ρ) {μ : Measure (Radial × ModField punctured p.r)}
    (hR : ∀ o : Opening, o.a = a → o.valid → o.unforced → o.planeGraph p μ) :
    ∀ᵐ y ∂μ, ∃ j : ℤ,
      Tendsto (fun n => capBankRead p a.w (RMk.headV a) y.2.rep n) atTop (𝓝 ((j : ℝ)*p.r)) := by
  let w := a.w
  let v := RMk.headV a
  let b := code (openingCodeIndex p.ρ w v)
  let o := PlaneTurn.before w v p.ρ (target b) (radius b) (anchor b)
  have ho : o.a = a := (reciprocalRecordSet_word ha).symm
  have hw := legal_reciprocalRecord hp.2 ha
  obtain ⟨hv,hu,hI⟩ := openingCodeIndex_spec hw
  have hgraph := hR o ho hv hu
  filter_upwards [hgraph.2.1] with y hy
  obtain ⟨-,k,hk,-⟩ := hy
  exact capBankRead_integer_of_anchor hw y.2.rep ⟨k,hk.1,hk.2⟩

/-- At time zero the actual reciprocal disk representative admits the
integer bank limit supplied by the frozen local opening theorem.
The selected opening is a countable Borel function of the observed record. -/
theorem ae_rechart_bank_integer {p : Seed} (hp : p.good) :
    ∀ᵐ x ∂entrance p, ∃ j : ℤ,
      Tendsto (fun n => capBankRead p (x.1.w 0) (x.1.v 0) (x.1.rechart p 0 x.2).rep n)
        atTop (𝓝 ((j : ℝ)*p.r)) := by
  let P := entrance p
  haveI : IsProbabilityMeasure P := N24_5.isProb_entrance hp
  let F : PlanePair p → ExteriorRecord := fun x => x.1.record p.ρ 0
  let G : PlanePair p → Radial × ModField punctured p.r := fun x => (x.1.inward 0,x.1.rechart p 0 x.2)
  have hstop : RecordStop p.rayLaw PlaneRay.past (fun _ => 0) := by
    rw [← N24_5.map_fst_entrance hp]
    exact N21_3.recordStop_const P 0
  obtain ⟨Q,hGiven,hQ⟩ := (n24_1.1 p hp) (fun _ => 0) hstop
  change Given P F G Q at hGiven
  change ∀ᵐ z ∂P.map F, ∀ o : Opening, o.a = z.2.2 → o.valid → o.unforced → o.planeGraph p (Q z) at hQ
  have hword : ∀ᵐ z ∂P.map F, z.2.2 ∈ reciprocalRecordSet p.ρ := by
    have hm : MeasurableSet {z : ExteriorRecord | z.2.2 ∈ reciprocalRecordSet p.ρ} :=
      (measurableSet_reciprocalRecordSet p.ρ).preimage (measurable_snd.comp measurable_snd)
    refine (ae_map_iff hGiven.1 hm).2 ?_
    filter_upwards [(N24_5.isEntrance hp).2.2.1] with x hx
    exact initial_mem_reciprocalRecordSet (fun t => (hx.2 t).1) p.ρ 0
  have hfiber : ∀ᵐ z ∂P.map F, ∀ᵐ y ∂Q z, ∃ j : ℤ,
      Tendsto (fun n => capBankRead p z.2.2.w (RMk.headV z.2.2) y.2.rep n) atTop (𝓝 ((j : ℝ)*p.r)) := by
    filter_upwards [hword,hQ] with z hz hQz
    exact ae_fiber_disk_bank_limit hp hz hQz
  exact N1_1.ae_of_given hGiven (measurableSet_disk_bank_limit p hp) hfiber

/-- The same conditional opening law gives a real integer bank limit in
the actual unreduced exterior field, without assuming field determination
or replacing the entrance ray by a field-measurable version. -/
theorem ae_entrance_bank_integer {p : Seed} (hp : p.good) :
    ∀ᵐ x ∂entrance p, ∃ j : ℤ,
      Tendsto (fun n => cutBankRead p x.1 0 x.2.rep n) atTop (𝓝 ((j : ℝ)*p.r)) := by
  have hV : (points punctured).Nonempty := by
    rw [PlaneTurn.points_punctured]
    refine ⟨(1/2 : ℂ),?_,?_⟩
    · change (1/2 : ℂ) ∈ ball (0 : ℂ) 1
      norm_num [Metric.mem_ball,dist_zero_right,Complex.norm_div]
    · norm_num
  filter_upwards [ae_rechart_bank_integer hp,(N24_5.isEntrance hp).2.2.1] with x hx hc
  obtain ⟨j,hj⟩ := hx
  let e := x.1
  let K := cutExteriorField p e 0 x.2.rep
  let m : ℤ := -⌊K (unitTest punctured)/p.r⌋
  have hrep : (e.rechart p 0 x.2).rep = shift K ((m : ℝ)*p.r) :=
    N25_2Pin.rep_reduce hV (N21_2.seed_r_pos hp) K
  have he : e.generated := fun t => (hc.2 t).1
  have hN : fracTurn (e.U 0) = e.U 0 := hc.1.symm
  have hw : (CircleWord.reciprocal (e.w 0) (e.v 0) p.ρ).legal := by
    have hw0 : e.w 0 = -e.U 0 := by unfold PlaneRay.w; rw [hN]
    have hv0 : e.v 0 = -e.V 0 := by unfold PlaneRay.v PlaneRay.V; rw [hw0]; ring
    have hw' : e.lifted p.ρ 0 = CircleWord.reciprocal (e.w 0) (e.v 0) p.ρ := by rw [hw0,hv0]; rfl
    exact hw' ▸ legal_lifted_of_generated he hp.2 0
  have hs := capBankRead_shift hw K ((m : ℝ)*p.r)
  change Tendsto (fun n => capBankRead p (e.w 0) (e.v 0) (e.rechart p 0 x.2).rep n) atTop
      (𝓝 ((j : ℝ)*p.r)) at hj
  rw [hrep] at hj
  refine ⟨j-m,?_⟩
  have hlim := hj.sub_const ((m : ℝ)*p.r)
  have hreal : (j : ℝ)*p.r-(m : ℝ)*p.r = ((j-m : ℤ) : ℝ)*p.r := by push_cast; ring
  rw [hreal] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs] with n hn
  change capBankRead p (e.w 0) (e.v 0) (shift K ((m : ℝ)*p.r)) n-(m : ℝ)*p.r = cutBankRead p e 0 x.2.rep n
  rw [hn,add_sub_cancel_right]
  change _ = capBankRead p (e.w 0) (e.v 0) K n+(fracTurn (e.U 0)-e.U 0)*(p.r/fullTurn)*capBankMass p (e.w 0) (e.v 0) n
  rw [hN,sub_self,zero_mul,zero_mul,add_zero]

end IGBlueprint.Lib.N28_3
