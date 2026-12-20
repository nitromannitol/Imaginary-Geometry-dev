import IGBlueprint.Lib.N5_2PocketField
import IGBlueprint.Lib.N5_2ProfileHeight

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3

/-- An open interval assertion about finite piecewise constant data extends
across any additional finite set of excluded candidates away from its marks. -/
theorem height_pred_of_finite_exception {b : Steps} (hb : b.valid) {S U : Set ℝ}
    (hS : S.Finite) (hU : IsOpen U) {P : ℝ → Prop}
    (hP : ∀ y∈U,y∉S → P (b.value y)) {y : ℝ} (hy : y∈U) (hyJ : y∉b.changes) : P (b.value y) := by
  have he : ∀ᶠ z in 𝓝[>] y,z∈U ∧ z∉S ∧ b.value z=b.value y := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hy),eventually_nmem hS y,
      nhdsWithin_le_nhds (hb y hyJ)] with z hz hs he
    exact ⟨hz,hs,he⟩
  obtain ⟨z,hz,hs,heq⟩ := he.exists
  rw [←heq]
  exact hP z hz hs

/-- Reading the same boundary datum in the genuine pocket base and at
the second ambient seed agrees off a single finite set of candidates. -/
theorem pocket_height_read {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    let a := b.word k u θ
    let B := b.word k v θ
    let d := wordSteps k (pocketWord p a (-2))
    ∃ S : Set ℝ,S.Finite ∧ ∀ y∈p.side.ray,y∉S →
      let z := p.atReal y-(v-u)
      d.value y=B.heights k z ∧ realPt (z+v-u)∈p.base ∧ z∉B.marks ∧
      d.value y=b.value (p.atReal y+u)+θ*QuantumZipper.chiC k := by
  intro a B d
  have ha := word_ordered b k u θ
  have hmono := pocket_atReal_strictMono hp
  let E := a.marks ∪ B.marks ∪ {y | y+u∈b.changes}
  -- The original finite candidate set is pulled back injectively on the genuine ray.
  have hE : E.Finite := ((marks_finite a).union (marks_finite B)).union
    ((b.changes.finite_toSet).preimage (fun y _ z _ h=>add_right_cancel h))
  let S := insert 0 {y∈p.side.ray | p.atReal y∈E ∪ {z | z-(v-u)∈B.marks}}
  have hS : S.Finite := by
    have hE' : (E ∪ {z : ℝ | z-(v-u)∈B.marks}).Finite := hE.union
      ((marks_finite B).preimage (fun y _ z _ h=>by linarith))
    apply Set.Finite.insert
    apply Set.Finite.of_finite_image (s := {y∈p.side.ray | p.atReal y∈E ∪ {z | z-(v-u)∈B.marks}})
      (f := p.atReal) (hE'.subset ?_) (hmono.injOn.mono fun _ hy=>hy.1)
    rintro _ ⟨y,hy,rfl⟩
    exact hy.2
  refine ⟨S,hS,?_⟩
  intro y hyr hyS z
  have hyE : p.atReal y∉E ∪ {z | z-(v-u)∈B.marks} := fun he=>hyS (Or.inr ⟨hyr,he⟩)
  have hya : p.atReal y∉a.marks := fun he=>hyE (Or.inl (Or.inl (Or.inl he)))
  have hyJ : p.atReal y+u∉b.changes := fun he=>hyE (Or.inl (Or.inr he))
  have hzJ : z+v∉b.changes := by
    have he : z+v=p.atReal y+u := by dsimp [z]; ring
    rwa [he]
  have hpmark : y∉p.changes a := by
    rintro (rfl|⟨_,hm⟩)
    · exact hyS (Or.inl rfl)
    · exact hya hm
  have hy0 : p.atReal y≠0 := fun he=>hya (Or.inl he)
  have hzM : z∉B.marks := fun he=>hyE (Or.inr he)
  have hz0 : z≠0 := fun he=>hzM (Or.inl he)
  have hv : d.value y=b.value (p.atReal y+u)+θ*QuantumZipper.chiC k := by
    change (pocketWord p a (-2)).heights k y=_
    rw [pocketWord_heights_eqOn (k := k) ha hp hpmark,Pocket.pocketHeights,if_pos hyr]
    exact heights_flowWord hk hb u θ _ hy0 hyJ
  refine ⟨?_,?_,hzM,hv⟩
  · rw [hv,heights_flowWord hk hb v θ z hz0 hzJ]
    rw [show z+v=p.atReal y+u from by dsimp [z]; ring]
  · have he : z+v-u=p.atReal y := by dsimp [z]; ring
    have he' : p.chart (realPt y)=realPt (p.atReal y) := (N4_5ZE.base_pt hp hyr).1
    rw [he,←he']
    exact ⟨realPt y,⟨y,hyr,rfl⟩,rfl⟩

/-- The physical base of the pocket lies on the admissible sides of the
second seed. On a left pocket its local continuation has the unique
minus-two right threshold at the entry vertex. -/
theorem left_pocket_profile {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side=.left)
    {x : ℝ} (hx : x<0) (h0 : p.chart (realPt x)=realPt (v-u))
    (hstrict : ∀ s : Side,∀ z∈s.ray,realPt (z+v-u)∈p.base → -2<(b.word k v θ).cum s |z|) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let w := d.word k x 0
    (∀ i : Fin w.right.length,w.xR i ≤ -x) ∧ w.cum .right (-x)= -2 ∧
    (∀ r,0 ≤ r → r< -x → -2<w.cum .right r) ∧ (∀ r,0 ≤ r → -2<w.cum .left r) := by
  intro d w
  let a := b.word k u θ
  let B := b.word k v θ
  have ha := word_ordered b k u θ
  have hB := word_ordered b k v θ
  have hlam := lam_pos hk
  have hmono := pocket_atReal_strictMono hp
  have hxray : x∈p.side.ray := by simp [hs,Side.ray,Side.sign,hx]
  have hx0 : p.atReal x=v-u := by rw [Pocket.atReal,h0]; rfl
  obtain ⟨S,hS,hreads⟩ := pocket_height_read (v := v) (u := u) (θ := θ) hk hb hp
  have hleft (y : ℝ) (hy : y<x) (hyJ : y∉d.changes) : d.value y<lam k := by
    apply height_pred_of_finite_exception (wordSteps_valid k _) hS isOpen_Iio (P := fun a=>a<lam k) ?_ hy hyJ
    intro t ht htS
    have htn : t<0 := ht.trans hx
    obtain ⟨he,hbase,hm,_⟩ := hreads t (by simp [hs,Side.ray,Side.sign,htn]) htS
    let z := p.atReal t-(v-u)
    have hz : z<0 := by
      have hm := hmono (show t∈p.side.ray from by simp [hs,Side.ray,Side.sign,htn]) hxray ht
      rw [hx0] at hm
      dsimp [z]; linarith
    have hc := hstrict .left z (by simp [Side.ray,Side.sign,hz]) hbase
    rw [he,heights_left hB k hz (fun i hi=>hm (Or.inr (Or.inl ⟨i,hi⟩)))]
    nlinarith [mul_pos hlam (show 0<2+B.cum .left |z| by linarith)]
  have hright (y : ℝ) (hy : y∈Ioo x 0) (hyJ : y∉d.changes) : -lam k<d.value y := by
    apply height_pred_of_finite_exception (wordSteps_valid k _) hS isOpen_Ioo (P := fun a=> -lam k<a) ?_ hy hyJ
    intro t ht htS
    obtain ⟨he,hbase,hm,_⟩ := hreads t (by simp [hs,Side.ray,Side.sign,ht.2]) htS
    let z := p.atReal t-(v-u)
    have hz : 0<z := by
      have hm := hmono hxray (show t∈p.side.ray from by simp [hs,Side.ray,Side.sign,ht.2]) ht.1
      rw [hx0] at hm
      dsimp [z]; linarith
    have hc := hstrict .right z (by simp [Side.ray,Side.sign,hz]) hbase
    rw [he,heights_right hB k hz.le]
    rw [abs_of_pos hz] at hc
    nlinarith [mul_pos hlam (show 0<2+B.cum .right z by linarith)]
  have hbank (y : ℝ) (hy : 0<y) (_ : y∉d.changes) : d.value y= -lam k := by
    have hnot : y∉p.changes a := by simp [Pocket.changes,hs,Side.ray,Side.sign,hy.ne',hy.not_gt]
    change (pocketWord p a (-2)).heights k y= -lam k
    rw [pocketWord_heights_eqOn (k := k) ha hp hnot,Pocket.pocketHeights]
    simp [hs,Side.ray,Side.sign,hy.not_gt]
  exact right_profile_of_heights hk hx (wordSteps_valid k _) hleft hright hbank

/-- The right pocket has the reflected unique illegal prefix. -/
theorem right_pocket_profile {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side=.right)
    {x : ℝ} (hx : 0<x) (h0 : p.chart (realPt x)=realPt (v-u))
    (hstrict : ∀ s : Side,∀ z∈s.ray,realPt (z+v-u)∈p.base → -2<(b.word k v θ).cum s |z|) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let w := d.word k x 0
    (∀ i : Fin w.left.length,-w.xL i ≤ x) ∧ w.cum .left x= -2 ∧
    (∀ r,0 ≤ r → r<x → -2<w.cum .left r) ∧ (∀ r,0 ≤ r → -2<w.cum .right r) := by
  intro d w
  let a := b.word k u θ
  let B := b.word k v θ
  have ha := word_ordered b k u θ
  have hB := word_ordered b k v θ
  have hlam := lam_pos hk
  have hmono := pocket_atReal_strictMono hp
  have hxray : x∈p.side.ray := by simp [hs,Side.ray,Side.sign,hx]
  have hx0 : p.atReal x=v-u := by rw [Pocket.atReal,h0]; rfl
  obtain ⟨S,hS,hreads⟩ := pocket_height_read (v := v) (u := u) (θ := θ) hk hb hp
  have hright (y : ℝ) (hy : x<y) (hyJ : y∉d.changes) : -lam k<d.value y := by
    apply height_pred_of_finite_exception (wordSteps_valid k _) hS isOpen_Ioi (P := fun a=> -lam k<a) ?_ hy hyJ
    intro t ht htS
    have htn : 0<t := hx.trans ht
    obtain ⟨he,hbase,hm,_⟩ := hreads t (by simp [hs,Side.ray,Side.sign,htn]) htS
    let z := p.atReal t-(v-u)
    have hz : 0<z := by
      have hm := hmono hxray (show t∈p.side.ray from by simp [hs,Side.ray,Side.sign,htn]) ht
      rw [hx0] at hm
      dsimp [z]; linarith
    have hc := hstrict .right z (by simp [Side.ray,Side.sign,hz]) hbase
    rw [he,heights_right hB k hz.le]
    rw [abs_of_pos hz] at hc
    nlinarith [mul_pos hlam (show 0<2+B.cum .right z by linarith)]
  have hleft (y : ℝ) (hy : y∈Ioo 0 x) (hyJ : y∉d.changes) : d.value y<lam k := by
    apply height_pred_of_finite_exception (wordSteps_valid k _) hS isOpen_Ioo (P := fun a=>a<lam k) ?_ hy hyJ
    intro t ht htS
    obtain ⟨he,hbase,hm,_⟩ := hreads t (by simp [hs,Side.ray,Side.sign,ht.1]) htS
    let z := p.atReal t-(v-u)
    have hz : z<0 := by
      have hm := hmono (show t∈p.side.ray from by simp [hs,Side.ray,Side.sign,ht.1]) hxray ht.2
      rw [hx0] at hm
      dsimp [z]; linarith
    have hc := hstrict .left z (by simp [Side.ray,Side.sign,hz]) hbase
    rw [he,heights_left hB k hz (fun i hi=>hm (Or.inr (Or.inl ⟨i,hi⟩)))]
    nlinarith [mul_pos hlam (show 0<2+B.cum .left |z| by linarith)]
  have hbank (y : ℝ) (hy : y<0) (_ : y∉d.changes) : d.value y=lam k := by
    have hnot : y∉p.changes a := by simp [Pocket.changes,hs,Side.ray,Side.sign,hy.ne,hy.not_gt]
    change (pocketWord p a (-2)).heights k y=lam k
    rw [pocketWord_heights_eqOn (k := k) ha hp hnot,Pocket.pocketHeights]
    simp [hs,Side.ray,Side.sign,hy.not_gt]
  exact left_profile_of_heights hk hx (wordSteps_valid k _) hright hleft hbank

end IGBlueprint.Lib.N5_2
