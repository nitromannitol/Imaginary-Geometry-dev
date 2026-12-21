import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1SurvivingRewordHeights
import InteractingSLE.Spec.Sec2.T2426Cert
import IGBlueprint.S42Continuation
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N31_6


/-! A surviving original marked point stays marked in the new word.
Consequently a current unmarked boundary observation has an unmarked
preimage whenever it lies off the newly explored trace. -/

set_option autoImplicit false
noncomputable section

open Set Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SurvivingMarks

open InteractingSLE QuantumZipper N4_1 Certify2426 MartChar.RealFlow

/-- Exact transport of a labelled force point whose real forward
solution exists through the closed stop. -/
theorem marked_image {q : ℝ} {w : Word} {a : Stage} {β : ℝ≥0 → ℝ}
    (hw : w.ordered) (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞) ≤ a.life) {x : ℝ} (hx : x ∈ w.marks)
    {u : ℝ → ℂ} (hu : IsForwardSol a.toDrive.realDriver (x:ℂ) T u) :
    (u T).re ∈ (a.reword w T).marks := by
  let W := a.toDrive.realDriver
  have hW := hf.1
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have h0 : W 0=0 := by simpa [W,Drive.realDriver] using hp.1
  have hx0 : x≠0 := ne_zero_of_isForwardSol hp.1 hu
  obtain ⟨hL,hR⟩ := stopped_force_read hp hW (fun i => hf.2.1 _ _) (fun j => hf.2.1 _ _)
    hT hTl hW (fun _ _ => rfl)
  have hmap : fwdMap W T (x:ℂ) = u T := fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩
  rw [reword_boundary_marks]
  unfold Word.marks forceJumpSet at hx
  unfold forceJumpSet
  rcases hx with h|⟨i,rfl⟩|⟨j,rfl⟩
  · exact (hx0 h).elim
  · apply Or.inr ∘ Or.inl
    refine ⟨i,?_⟩
    have hr := hL i ⟨bot_le,le_rfl⟩
    change a.toDrive.left w i T = -rightImg (fun r => -W r) (-w.xL i) T at hr
    have hxneg : w.xL i < W 0 := by rw [h0]; exact lt_of_le_of_ne (hw.2.1 i) hx0
    have hpos : (fun r => -W r) 0 < -w.xL i := by dsimp; linarith
    have halive := (exists_isForwardSol_iff_alive hWc.neg hpos).1
      ((Certify2426.exists_isForwardSol_neg_iff (W := W)).1 ⟨u,hu⟩)
    change a.toDrive.left w i T - a.W T = (u T).re
    rw [hr,rightImg_eq_gImg hWc.neg T.coe_nonneg halive,gImg]
    have h := re_fwdMap_eq_neg_cflow hWc hxneg T.coe_nonneg ⟨u,hu⟩
    rw [hmap] at h
    change -(cflow (fun r => -W r) (-w.xL i) T + -(W T)) - a.W T = _
    have hWT : W T=a.W T := by simp [W,Drive.realDriver]
    linarith
  · refine Or.inr (Or.inr ⟨j,?_⟩)
    have hr := hR j ⟨bot_le,le_rfl⟩
    change a.toDrive.right w j T = rightImg W (w.xR j) T at hr
    have hxpos : W 0 < w.xR j := by rw [h0]; exact lt_of_le_of_ne (hw.2.2.2 j) hx0.symm
    have halive := (exists_isForwardSol_iff_alive hWc hxpos).1 ⟨u,hu⟩
    change a.toDrive.right w j T - a.W T = (u T).re
    rw [hr,rightImg_eq_gImg hWc T.coe_nonneg halive,gImg]
    have h := re_fwdMap_eq_cflow hWc hxpos T.coe_nonneg ⟨u,hu⟩
    rw [hmap] at h
    change cflow W (w.xR j) T + W T - a.W T = _
    have hWT : W T=a.W T := by simp [W,Drive.realDriver]
    linarith

end IGBlueprint.Lib.N42_1SurvivingMarks

#print axioms IGBlueprint.Lib.N42_1SurvivingMarks.marked_image



/-! Chronological geometry of an outward join. A zero-duration piece
is a pause and leaves the curve unchanged; nontrivial simple pieces
meeting only at the junction remain simple. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1JoinGeometry

open N1_1J N4_5B N4_3Rep

/-- Incident joins have exactly the union of the two directed traces. -/
theorem trace_join {a b : Curve} (h : a.finish=b.start) :
    (a.join b).trace=a.trace∪b.trace := by
  rw [join_eq,N5_2.trace_ofFun (continuous_joinF h).continuousOn]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases hhalf : t≤1/2
    · exact Or.inl ⟨2*t,⟨by linarith [ht.1],by linarith⟩,(if_pos hhalf).symm⟩
    · exact Or.inr ⟨2*t-1,⟨by linarith [lt_of_not_ge hhalf],by linarith [ht.2]⟩,(if_neg hhalf).symm⟩
  · rintro (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · refine ⟨u/2,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
      change (if u/2≤1/2 then a.run (2*(u/2)) else b.run (2*(u/2)-1))=_
      rw [if_pos (by linarith [hu.2])]
      congr 1
      ring
    · refine ⟨(u+1)/2,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
      by_cases hz : u=0
      · subst u
        norm_num [joinF]
        exact h
      · change (if (u+1)/2≤1/2 then a.run (2*((u+1)/2)) else b.run (2*((u+1)/2)-1))=_
        rw [if_neg (by linarith [lt_of_le_of_ne hu.1 (Ne.symm hz)])]
        congr 1
        ring

/-- A nontriviality failure means that all times of a curve return its
one initial point. -/
theorem run_eq_of_trivial {a : Curve} (h : ¬ a.Nontrivial) {t : ℝ} (ht : t∈unitInterval) :
    a.run t=a.start :=
  (Set.not_nontrivial_iff.1 h) ⟨t,ht,rfl⟩ ⟨0,unitInterval.zero_mem,rfl⟩

/-- A zero-duration first or second piece is an invisible pause. -/
theorem join_trivial_left {a b : Curve} (h : a.finish=b.start) (ha : ¬a.Nontrivial) :
    a.join b=b := by
  have h0 : a.start=b.start := (run_eq_of_trivial ha unitInterval.one_mem).symm.trans h
  let φ (t : ℝ) := max 0 (2*t-1)
  have he : a.join b=Curve.ofFun (b.run ∘ φ) := by
    rw [join_eq]
    apply N1_2.ofFun_congr
    intro t ht
    by_cases hh : t≤1/2
    · change (if t≤1/2 then a.run (2*t) else b.run (2*t-1))=b.run (max 0 (2*t-1))
      rw [if_pos hh,max_eq_left (by linarith),run_eq_of_trivial ha ⟨by linarith [ht.1],by linarith⟩,h0]
      rfl
    · change (if t≤1/2 then a.run (2*t) else b.run (2*t-1))=b.run (max 0 (2*t-1))
      rw [if_neg hh,max_eq_right (by linarith)]
  have hφc : Continuous φ := continuous_const.max ((continuous_id.const_mul 2).sub continuous_const)
  have hφmap : ∀ u∈unitInterval,φ u∈unitInterval := fun u hu=>⟨le_max_left _ _,max_le zero_le_one (by linarith [hu.2])⟩
  have hφm : MonotoneOn φ unitInterval := fun u _ v _ huv=>max_le_max_left _ (by linarith)
  rw [he,N5_2.ofFun_comp (N1_2.continuousOn_run b) hφmap hφc.continuousOn hφm
    (by norm_num [φ]) (by norm_num [φ]),N1_2.ofFun_run (hasRep b)]

theorem join_trivial_right {a b : Curve} (h : a.finish=b.start) (hb : ¬b.Nontrivial) :
    a.join b=a := by
  let φ (t : ℝ) := min 1 (2*t)
  have he : a.join b=Curve.ofFun (a.run ∘ φ) := by
    rw [join_eq]
    apply N1_2.ofFun_congr
    intro t ht
    by_cases hh : t≤1/2
    · change (if t≤1/2 then a.run (2*t) else b.run (2*t-1))=a.run (min 1 (2*t))
      rw [if_pos hh,min_eq_right (by linarith)]
    · change (if t≤1/2 then a.run (2*t) else b.run (2*t-1))=a.run (min 1 (2*t))
      rw [if_neg hh,min_eq_left (by linarith [lt_of_not_ge hh]),
        run_eq_of_trivial hb ⟨by linarith [lt_of_not_ge hh],by linarith [ht.2]⟩,←h]
      rfl
  have hφc : Continuous φ := continuous_const.min (continuous_id.const_mul 2)
  have hφmap : ∀ u∈unitInterval,φ u∈unitInterval := fun u hu=>⟨le_min zero_le_one (by linarith [hu.1]),min_le_left _ _⟩
  have hφm : MonotoneOn φ unitInterval := fun u _ v _ huv=>min_le_min_left _ (by linarith)
  rw [he,N5_2.ofFun_comp (N1_2.continuousOn_run a) hφmap hφc.continuousOn hφm
    (by norm_num [φ]) (by norm_num [φ]),N1_2.ofFun_run (hasRep a)]

/-- The two raw traversals are jointly injective when they only share
their incident endpoint. -/
theorem joinF_inj {a b : Curve} (ha : a.Simple) (hb : b.Simple) (h : a.finish=b.start)
    (hcross : ∀ z∈a.trace∩b.trace, z=a.finish) :
    InjOn (joinF a b) unitInterval := by
  intro u hu v hv he
  by_cases hu' : u≤1/2 <;> by_cases hv' : v≤1/2
  · have he' : a.run (2*u)=a.run (2*v) := by simpa only [joinF,if_pos hu',if_pos hv'] using he
    have := ha (show 2*u∈unitInterval from ⟨by linarith [hu.1],by linarith⟩)
      (show 2*v∈unitInterval from ⟨by linarith [hv.1],by linarith⟩) he'
    linarith
  · have he' : a.run (2*u)=b.run (2*v-1) := by simpa only [joinF,if_pos hu',if_neg hv'] using he
    have hvm : 2*v-1∈unitInterval := ⟨by linarith [lt_of_not_ge hv'],by linarith [hv.2]⟩
    have hj := hcross (b.run (2*v-1)) ⟨⟨2*u,⟨by linarith [hu.1],by linarith⟩,he'⟩,⟨_,hvm,rfl⟩⟩
    have := hb hvm unitInterval.zero_mem (hj.trans h)
    linarith [lt_of_not_ge hv']
  · have he' : b.run (2*u-1)=a.run (2*v) := by simpa only [joinF,if_neg hu',if_pos hv'] using he
    have hum : 2*u-1∈unitInterval := ⟨by linarith [lt_of_not_ge hu'],by linarith [hu.2]⟩
    have hj := hcross (b.run (2*u-1)) ⟨⟨2*v,⟨by linarith [hv.1],by linarith⟩,he'.symm⟩,⟨_,hum,rfl⟩⟩
    have := hb hum unitInterval.zero_mem (hj.trans h)
    linarith [lt_of_not_ge hu']
  · have he' : b.run (2*u-1)=b.run (2*v-1) := by simpa only [joinF,if_neg hu',if_neg hv'] using he
    have := hb (show 2*u-1∈unitInterval from ⟨by linarith [lt_of_not_ge hu'],by linarith [hu.2]⟩)
      (show 2*v-1∈unitInterval from ⟨by linarith [lt_of_not_ge hv'],by linarith [hv.2]⟩) he'
    linarith

theorem simple_join {a b : Curve} (ha : a.Simple) (hb : b.Simple) (h : a.finish=b.start)
    (hcross : ∀ z∈a.trace∩b.trace, z=a.finish) : (a.join b).Simple := by
  rw [join_eq]
  let p : RawCurve := N5_2.rawOf (joinF a b)
  have hp (t : unitInterval) : p t=joinF a b t := N1_2.ofFun_spec (continuous_joinF h).continuousOn t
  change (Curve.ofRaw p).Simple
  apply simple_ofRaw
  intro u v huv
  apply Subtype.ext
  exact joinF_inj ha hb h hcross u.2 v.2 ((hp u).symm.trans (huv.trans (hp v)))

/-- If the individual paths have only new real records, so does the
whole path, provided every different cross-junction pair of real
contacts has the strictly increasing radius. -/
theorem records_join {a b : Curve} (ha : a.Nontrivial→a.Simple) (hb : b.Nontrivial→b.Simple)
    (hA : Outward.recordsOnly a) (hB : Outward.recordsOnly b)
    (h : a.finish=b.start) (hcross : ∀ z∈a.trace∩b.trace, z=a.finish)
    (hrecords : ∀ (s : Side) (x y : ℝ), x∈s.ray → y∈s.ray → realPt x∈a.trace → realPt y∈b.trace →
      x≠y → |x| < |y|) :
    ((a.join b).Nontrivial→(a.join b).Simple) ∧ Outward.recordsOnly (a.join b) := by
  by_cases ha' : a.Nontrivial
  · by_cases hb' : b.Nontrivial
    · have hi := joinF_inj (ha ha') (hb hb') h hcross
      refine ⟨fun _=>simple_join (ha ha') (hb hb') h hcross,?_⟩
      let p : RawCurve := N5_2.rawOf (joinF a b)
      have hp (t : unitInterval) : p t=joinF a b t := N1_2.ofFun_spec (continuous_joinF h).continuousOn t
      have hpi : Function.Injective p := fun u v huv => Subtype.ext (hi u.2 v.2 ((hp u).symm.trans (huv.trans (hp v))))
      intro s u hu v hv huv x y hx hy hxu hyv
      rw [join_eq] at hxu hyv
      change (Curve.ofRaw p).run u=realPt x at hxu
      change (Curve.ofRaw p).run v=realPt y at hyv
      obtain ⟨u',hu'⟩ := Phi_surj p (clock_pos hpi) ⟨u,hu⟩
      obtain ⟨v',hv'⟩ := Phi_surj p (clock_pos hpi) ⟨v,hv⟩
      have hu₁ : (Phi p u':ℝ)=u := congrArg Subtype.val hu'
      have hv₁ : (Phi p v':ℝ)=v := congrArg Subtype.val hv'
      have hlt : u'<v' := by
        apply lt_of_not_ge
        intro hn
        have he := Phi_mono p hn
        change (Phi p v':ℝ)≤(Phi p u':ℝ) at he
        rw [hu₁,hv₁] at he
        exact huv.not_ge he
      rw [←hu₁,run_Phi hpi,hp] at hxu
      rw [←hv₁,run_Phi hpi,hp] at hyv
      have huv' : (u':ℝ)<(v':ℝ) := hlt
      by_cases hu₂ : (u':ℝ)≤1/2 <;> by_cases hv₂ : (v':ℝ)≤1/2
      · exact hA s _ ⟨by linarith [u'.2.1],by linarith⟩ _ ⟨by linarith [v'.2.1],by linarith⟩
          (by linarith) x y hx hy (by simpa only [joinF,if_pos hu₂] using hxu) (by simpa only [joinF,if_pos hv₂] using hyv)
      · apply hrecords s x y hx hy
        · exact ⟨2*(u':ℝ),⟨by linarith [u'.2.1],by linarith⟩,by simpa only [joinF,if_pos hu₂] using hxu⟩
        · exact ⟨2*(v':ℝ)-1,⟨by linarith [lt_of_not_ge hv₂],by linarith [v'.2.2]⟩,by simpa only [joinF,if_neg hv₂] using hyv⟩
        · intro he
          rw [he] at hxu
          exact huv'.ne (hi u'.2 v'.2 (hxu.trans hyv.symm))
      · exfalso
        linarith [lt_of_not_ge hu₂]
      · exact hB s _ ⟨by linarith [lt_of_not_ge hu₂],by linarith [u'.2.2]⟩
          _ ⟨by linarith [lt_of_not_ge hv₂],by linarith [v'.2.2]⟩
          (by linarith) x y hx hy (by simpa only [joinF,if_neg hu₂] using hxu) (by simpa only [joinF,if_neg hv₂] using hyv)
    · rw [join_trivial_right h hb']
      exact ⟨ha,hA⟩
  · rw [join_trivial_left h ha']
    exact ⟨hb,hB⟩

end IGBlueprint.Lib.N42_1JoinGeometry

#print axioms IGBlueprint.Lib.N42_1JoinGeometry.trace_join
#print axioms IGBlueprint.Lib.N42_1JoinGeometry.simple_join
#print axioms IGBlueprint.Lib.N42_1JoinGeometry.records_join
