import IGBlueprint.Lib.N28_2ClosureOpening
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Positive scaling of the finite half-plane target leaves the
physical pole and pivot unchanged and scales every reference force
coordinate by precisely the same factor. -/
theorem opening_scale_mark (o : Opening) {c : ℝ} (hc : 0<c) (hz : o.z≠0) :
    let O : Opening := {o with z:=(c:ℂ)*o.z}
    O.poleImage=o.poleImage ∧ O.pivot=o.pivot ∧
      (∀ i,O.location i=c*o.location i) ∧
      ∀ u : ℂ,O.inv u=(c:ℂ)*o.inv u := by
  intro O
  have hc0 : (c:ℂ)≠0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hstar : star ((c:ℂ)*o.z)=(c:ℂ)*star o.z := by simp [mul_comm]
  have hPole : O.poleImage=o.poleImage := by
    unfold Opening.poleImage
    change cis o.a.w*star ((c:ℂ)*o.z)/((c:ℂ)*o.z)=_
    rw [hstar]
    field_simp [hc0,hz]
    ring
  have hPivot : O.pivot=o.pivot := by
    unfold Opening.pivot
    change (Classical.epsilon fun y=>y∈Ioo 0 fullTurn ∧ cis (o.a.w+y)=O.poleImage)=_
    rw [hPole]
  have hInv (u : ℂ) : O.inv u=(c:ℂ)*o.inv u := by
    unfold Opening.inv
    change (u*star ((c:ℂ)*o.z)-O.poleImage*((c:ℂ)*o.z))/(u-O.poleImage)=_
    rw [hstar,hPole,←mul_div_assoc]
    congr 1
    ring
  refine ⟨hPole,hPivot,?_,hInv⟩
  intro i
  unfold Opening.location
  rw [show O.a.v i=o.a.v i from rfl,hInv]
  simp [Complex.mul_re]

/-- Any nonzero actual force coordinate admits arbitrarily small
positive rescalings to a rational coordinate; at a collision the
unscaled force coordinate is already rational. -/
theorem rational_scale_near (x : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ,0<c ∧ |c-1|<ε ∧ ∃ q : ℚ,c*x=(q:ℝ) := by
  by_cases hx : x=0
  · exact ⟨1,one_pos,by simpa using hε,0,by simp [hx]⟩
  let δ := min (ε*|x|/2) (|x|/2)
  have hδ : 0<δ := lt_min (half_pos (mul_pos hε (abs_pos.2 hx))) (half_pos (abs_pos.2 hx))
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show x-δ<x+δ by linarith)
  let c := (q:ℝ)/x
  have hcEq : c*x=(q:ℝ) := div_mul_cancel₀ _ hx
  have hclose : |(q:ℝ)-x|<δ := abs_lt.2 ⟨by linarith,by linarith⟩
  have hcloseC : |c-1|<min ε 1 := by
    have h := hclose.trans_le (min_le_left (ε*|x|/2) (|x|/2))
    have h' := hclose.trans_le (min_le_right (ε*|x|/2) (|x|/2))
    have hEq : |c-1|=|(q:ℝ)-x|/|x| := by
      have he : c-1=((q:ℝ)-x)/x := by dsimp [c];field_simp [hx]
      rw [he,abs_div]
    rw [hEq]
    refine lt_min ((div_lt_iff₀ (abs_pos.2 hx)).2 (by linarith [mul_pos hε (abs_pos.2 hx)]))
      ((div_lt_iff₀ (abs_pos.2 hx)).2 (by linarith [abs_pos.2 hx]))
  exact ⟨c,by linarith [(abs_lt.1 (hcloseC.trans_le (min_le_right _ _))).1],
    hcloseC.trans_le (min_le_left _ _),q,hcEq⟩

/-- A reciprocal one-force opening with a strict pivot inequality
has exactly that one mark on its actual side, including a separated
nonzero mark. -/
theorem reciprocal_word_one {w v ρ : ℝ} {z : ℂ} {R x : ℝ}
    (hz : 0<z.im) (hne : cis v≠(PlaneTurn.before w v ρ z R x).poleImage) :
    let o := PlaneTurn.before w v ρ z R x
    ∃ s : Side,o.word=Word.one s (o.location (0:Fin 1)) ρ := by
  intro o
  let i : o.a.Idx := (0:Fin 1)
  have hp := (N29_1.opening_pivot_spec w v ρ z R x hz).2
  have hneq : o.a.gap i≠o.pivot := by
    intro he
    apply hne
    rw [←hp,←he]
    change cis v=cis (w+(v+2*π*((1:ℤ):ℝ)-w))
    rw [show w+(v+2*π*((1:ℤ):ℝ)-w)=v+fullTurn by unfold fullTurn;push_cast;ring]
    have hh := PlaneTurn.cis_sub_two_pi (v+fullTurn)
    rw [show v+fullTurn-2*π=v by unfold fullTurn;ring] at hh
    exact hh
  have hi : List.ofFn (fun j : o.a.Idx=>j)=[i] := by
    change List.ofFn (fun j : Fin 1=>j)=[0]
    simp [List.ofFn_succ]
  rcases lt_or_gt_of_ne hneq with hh|hh
  · refine ⟨.right,?_⟩
    unfold Opening.word
    rw [hi,List.reverse_singleton]
    simp [hh,not_lt_of_ge hh.le,Word.one,Side.select,show o.a.ρ i=ρ from rfl]
  · refine ⟨.left,?_⟩
    unfold Opening.word
    rw [hi,List.reverse_singleton]
    simp [hh,not_lt_of_ge hh.le,Word.one,Side.select,show o.a.ρ i=ρ from rfl]

/-- The record-dependent rescaling can be arbitrarily close to one
while keeping the unit cap valid and its unforced anchor fixed.
The new reference belongs to a countable family indexed by its
side and rational force location. -/
theorem normalized_rational_record {w v ρ : ℝ} {z : ℂ} {x : ℝ}
    (hv : (PlaneTurn.before w v ρ z 1 x).valid)
    (hu : (PlaneTurn.before w v ρ z 1 x).unforced)
    {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ,0<c ∧ |c-1|<ε ∧ ∃ s : Side,∃ y : ℚ,
      let o := PlaneTurn.before w v ρ ((c:ℂ)*z) 1 x
      o.valid ∧ o.unforced ∧ o.word=Word.one s (y:ℝ) ρ := by
  let o := PlaneTurn.before w v ρ z 1 x
  let i : o.a.Idx := (0:Fin 1)
  have hz : 8<z.im := by exact_mod_cast hv.2.2.1
  have hz0 : o.z≠0 := by intro h;change z=0 at h;simp [h] at hz
  have hPole : cis v≠o.poleImage := hv.2.2.2.1 i
  obtain ⟨s,hs⟩ := reciprocal_word_one (by linarith : 0<z.im) hPole
  let u := o.location i
  have hsite {s : Side} {a b : ℝ} : a∈(Word.one s a b).marks := by
    cases s
    · exact Or.inr (Or.inl ⟨⟨0,by simp [Word.one,Side.select]⟩,rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨0,by simp [Word.one,Side.select]⟩,rfl⟩)
  have hux : u≠x := by
    intro he
    apply hv.2.2.2.2.2
    rw [←he,hs]
    exact hsite
  let A : Set ℝ := {c | 8<c*z.im ∧ c*u≠x}
  have hAo : IsOpen A := (isOpen_lt continuous_const (continuous_id.mul_const _)).inter
    (isOpen_ne_fun (continuous_id.mul_const _) continuous_const)
  have hA1 : (1:ℝ)∈A := ⟨by simpa using hz,by simpa using hux⟩
  obtain ⟨δ,hδ,hδA⟩ := Metric.isOpen_iff.1 hAo 1 hA1
  obtain ⟨c,hc,hcδ,y,hy⟩ := rational_scale_near u (lt_min hε hδ)
  have hcA : c∈A := hδA (by rw [Real.mem_ball,Real.dist_eq];exact hcδ.trans_le (min_le_right _ _))
  let O := PlaneTurn.before w v ρ ((c:ℂ)*z) 1 x
  obtain ⟨hP,hPv,hloc,_⟩ := opening_scale_mark o hc hz0
  have hPO : O.poleImage=o.poleImage := hP
  have hPvO : O.pivot=o.pivot := hPv
  have hlocO : O.location i=c*o.location i := hloc i
  obtain ⟨e,he⟩ := reciprocal_word_one (w:=w) (v:=v) (ρ:=ρ) (R:=1) (x:=x)
    (by rw [Complex.mul_im];simp;positivity) (show cis v≠O.poleImage by rwa [hPO])
  have heq : O.word=Word.one e (y:ℝ) ρ := by rw [he,hlocO,hy]
  have hmarks : x∉O.word.marks := by
    rw [heq]
    have hx0 : x≠0 := by
      intro h
      have hh := hv.2.2.2.2.1.1
      simpa [h] using hh
    have hxy : x≠(y:ℝ) := fun h=>hcA.2 (hy.trans h.symm)
    cases e <;> simp [Word.one,Side.select,Word.marks,Word.xL,Word.xR,
      InteractingSLE.forceJumpSet,hx0,hxy]
  have hOv : O.valid := by
    refine ⟨hv.1,hv.2.1,?_,?_,hv.2.2.2.2.1,hmarks⟩
    · change 8*1<((c:ℂ)*z).im
      simpa [Complex.mul_im] using hcA.1
    · intro j
      change cis (o.a.v j)≠O.poleImage
      rw [hPO]
      exact hv.2.2.2.1 j
  have hOu : O.unforced := by
    intro j
    change (o.a.gap j<O.pivot→x<0)∧(O.pivot<o.a.gap j→0<x)
    rw [hPvO]
    exact hu j
  exact ⟨c,hc,hcδ.trans_le (min_le_left _ _),e,y,hOv,hOu,heq⟩

/-- The physical coordinate of a rescaled opening is the original
coordinate evaluated at the inversely scaled argument. This holds
at the real endpoints as well as in the open cap. -/
theorem opening_scale_coordinate (o : Opening) {c : ℝ} (hc : 0<c) (hz : o.z≠0) :
    let O : Opening := {o with z:=(c:ℂ)*o.z}
    ∀ u : ℂ,O.f u=o.f (u/(c:ℂ)) := by
  intro O u
  obtain ⟨hp,_,_,_⟩ := opening_scale_mark o hc hz
  have hc0 : (c:ℂ)≠0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hstar : star ((c:ℂ)*o.z)=(c:ℂ)*star o.z := by simp [mul_comm]
  change O.poleImage*(u-(c:ℂ)*o.z)/(u-star ((c:ℂ)*o.z)) =
    o.poleImage*(u/(c:ℂ)-o.z)/(u/(c:ℂ)-star o.z)
  rw [hp,hstar]
  have h1 : u/(c:ℂ)-o.z=(u-(c:ℂ)*o.z)/(c:ℂ) := by field_simp [hc0]
  have h2 : u/(c:ℂ)-star o.z=(u-(c:ℂ)*star o.z)/(c:ℂ) := by field_simp [hc0]
  rw [h1,h2,←mul_div_assoc,div_div_div_cancel_right₀ hc0]

/-- Strict optical room in the original larger cap survives every
sufficiently small rescaling of its target, and the actual normalized
interior trajectory stays inside the unit cap up to its prescribed
compact observation. -/
theorem rational_record_buffer {o : Opening} {R m : ℝ}
    (hR : 2<R) (hm : 0≤m) (hm1 : m<1)
    {a : ℝ≥0→ℂ} {T : ℝ≥0} (hObs : ∀ u∈Icc 0 T,‖o.inv (a u)‖≤m)
    (hz : o.z≠0) :
    ∃ ε>0,∀ c>0,|c-1|<ε →
      let O : Opening := {o with z:=(c:ℂ)*o.z}
      O.f '' N6_3Nest.cdisk 2 ⊆ o.f '' N6_3Nest.cdisk R ∧
      ∀ u∈Icc 0 T,‖O.inv (a u)‖<1 := by
  have hA : IsOpen {c : ℝ | 2<c*R ∧ c*m<1} :=
    (isOpen_lt continuous_const (continuous_id.mul_const _)).inter
      (isOpen_lt (continuous_id.mul_const _) continuous_const)
  have h1 : (1:ℝ)∈{c : ℝ | 2<c*R ∧ c*m<1} := by simp [hR,hm1]
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.1 hA 1 h1
  refine ⟨ε,hε,fun c hc hclose=>?_⟩
  have hcA := he (by rwa [Real.mem_ball,Real.dist_eq])
  change 2<c*R ∧ c*m<1 at hcA
  obtain ⟨_,_,_,hInv⟩ := opening_scale_mark o hc hz
  have hF := opening_scale_coordinate o hc hz
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨u/(c:ℂ),⟨?_,?_⟩,(hF u).symm⟩
    · rw [Complex.div_ofReal_im]
      exact div_nonneg hu.1 hc.le
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact (div_le_iff₀ hc).2 (hu.2.trans (by linarith [hcA.1]))
  · intro u hu
    rw [hInv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hObs u hu) hc.le).trans_lt hcA.2

/-- The rationalizing rescaling can be selected by a measurable
countable choice in each marked past fiber. The chosen site is an
original rational label, including zero at a collision. -/
theorem measurable_rational_scale {X : Type*} [MeasurableSpace X]
    (f ε : X→ℝ) (hf : Measurable f) (hε : Measurable ε) (hεpos : ∀ x,0<ε x) :
    ∃ c : X→ℝ,Measurable c ∧ ∃ q : X→ℚ,Measurable q ∧
      ∀ x,0<c x ∧ |c x-1|<ε x ∧ c x*f x=(q x:ℝ) := by
  classical
  let Q : ℕ→ℚ := fun i=>(Encodable.decode ℚ i).getD 0
  have hQs : Function.Surjective Q := by
    intro q
    exact ⟨Encodable.encode q,by simp [Q,Encodable.encodek]⟩
  let C (i : ℕ) (x : X) := if f x=0 then 1 else (Q i:ℝ)/f x
  have hC (i : ℕ) : Measurable (C i) := Measurable.piecewise
    (measurableSet_eq_fun hf measurable_const) measurable_const (measurable_const.div hf)
  let OK (x : X) (i : ℕ) :=
    0<C i x ∧ |C i x-1|<ε x ∧ C i x*f x=(Q i:ℝ)
  have hOK (i : ℕ) : MeasurableSet {x | OK x i} :=
    (measurableSet_lt measurable_const (hC i)).inter
      ((measurableSet_lt ((hC i).sub_const 1).abs hε).inter
        (measurableSet_eq_fun ((hC i).mul hf) measurable_const))
  have hex (x : X) : ∃ i,OK x i := by
    by_cases hz : f x=0
    · obtain ⟨i,hi⟩ := hQs 0
      exact ⟨i,by simp [OK,C,hz,hi,hεpos x]⟩
    · obtain ⟨c,hc,hclose,q,hq⟩ := rational_scale_near (f x) (hεpos x)
      obtain ⟨i,hi⟩ := hQs q
      have hc' : C i x=c := by
        simp only [C,hz,if_false,hi]
        exact (div_eq_iff hz).2 hq.symm
      exact ⟨i,by simp only [OK,hc',hi];exact ⟨hc,hclose,hq⟩⟩
  let i (x : X) := Nat.find (hex x)
  have hi : Measurable i := measurable_find hex hOK
  have hiSpec (x : X) : OK x (i x) := Nat.find_spec (hex x)
  let g (x : X) := C (i x) x
  have hg : Measurable g := by
    have h : Measurable (fun p : ℕ×X=>C p.1 p.2) := measurable_from_prod_countable_left hC
    exact h.comp (hi.prodMk measurable_id)
  exact ⟨g,hg,Q∘i,(measurable_of_countable Q).comp hi,hiSpec⟩

end IGBlueprint.Lib.N28_2
