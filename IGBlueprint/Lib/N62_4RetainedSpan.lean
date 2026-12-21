import IGBlueprint.Lib.N62_4ForwardSpan
import IGBlueprint.Lib.N62_4RestartGeometry
import IGBlueprint.Lib.N62_4ForwardCarrier

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar fwdMap)
open N4_6ForwardValue

/-- Real lifted contacts in a retained suffix on one genuine bank
lie in the actual forward coordinate span. Every separated restarted
mark is absent throughout that span if the physical bank is unmarked. -/
theorem retained_forward_span {a b : Stage} {w : Word}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤) (haS : N2_8.SimpleStage a)
    (hForce : (w,a)∈forceCarrier) {t q : ℝ≥0} (ht0 : 0<t)
    {s : Side} (hrec : N2_8.NewRecord a s t)
    (htip : ∀ u : ℝ≥0,a.zipChart t (pt (b.η u))=pt (a.η (t+u)))
    (hWord : (a.reword w t).ordered)
    {d : ℝ} (hd : 0<d)
    (hBank : ∀ u∈Ioc 0 q,(a.η (t+u)).im=0 →
      (a.η (t+u)).re∈s.ray ∧
      s.sign*((a.η (t+u)).re-(a.η t).re)≤d)
    (hClear : ∀ v∈Ioc 0 d,(a.η t).re+s.sign*v∈s.ray ∧
      (a.η t).re+s.sign*v∉w.marks) :
    ∃ l r : ℝ,l≤0 ∧ 0≤r ∧
      (∀ u≤q,(b.η u).im=0 → (b.η u).re∈Icc l r) ∧
      (∀ y∈Icc l r,y≠0 → y∉(a.reword w t).marks) ∧
      (∀ y∈Icc l r,∃ v∈Icc 0 d,
        zipComplex a t (y:ℂ)=((a.η t).re+s.sign*v:ℝ) ∧ (y≠0 → 0<v)) := by
  have ht : (t:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  obtain ⟨p,hpc,hpm,hp0,hpb,hpzip,hplive⟩ := forward_span ha haW ha0 ht0 ht hrec hd
  have hpp : 0<p d := by rw [←hp0]; exact hpm ⟨le_rfl,hd.le⟩ ⟨hd.le,le_rfl⟩ hd
  let l := min 0 (s.sign*p d)
  let r := max 0 (s.sign*p d)
  have hs2 : s.sign*s.sign=1 := by cases s <;> norm_num [Side.sign]
  have hneg : -(p d)≤0 := neg_nonpos.mpr hpp.le
  have hI (v : ℝ) (hv : v∈Icc 0 (p d)) : s.sign*v∈Icc l r := by
    cases s
    · change (-1:ℝ)*v∈Icc (min 0 ((-1:ℝ)*p d)) (max 0 ((-1:ℝ)*p d))
      simp only [neg_one_mul,min_eq_right hneg,max_eq_left hneg,mem_Icc]
      exact ⟨by linarith [hv.2],by linarith [hv.1]⟩
    · change (1:ℝ)*v∈Icc (min 0 ((1:ℝ)*p d)) (max 0 ((1:ℝ)*p d))
      simpa only [one_mul,min_eq_left hpp.le,max_eq_right hpp.le] using hv
  have hIinv (y : ℝ) (hy : y∈Icc l r) : s.sign*y∈Icc 0 (p d) := by
    cases s
    · change y∈Icc (min 0 ((-1:ℝ)*p d)) (max 0 ((-1:ℝ)*p d)) at hy
      simp only [neg_one_mul,min_eq_right hneg,max_eq_left hneg,mem_Icc] at hy
      change (-1:ℝ)*y∈Icc 0 (p d)
      exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
    · change y∈Icc (min 0 ((1:ℝ)*p d)) (max 0 ((1:ℝ)*p d)) at hy
      simpa only [Side.sign,one_mul,min_eq_left hpp.le,max_eq_right hpp.le] using hy
  have hRe (u : ℝ≥0) (hu : u∈Ioc 0 q) (hreal : (b.η u).im=0) :
      (b.η u).re∈Icc l r := by
    have haReal := (restart_real_iff ha hb haW ha0 haTop haS ht0 htip hbTop hu.1).mp hreal
    obtain ⟨hside,hupper⟩ := hBank u hu haReal
    obtain ⟨s',hrec'⟩ := haS.2.1 (t+u) (by positivity) (by rw [haTop]; exact ENNReal.coe_lt_top) haReal
    have hse : s'=s := by
      have h := hrec'.2.1
      cases s' <;> cases s <;> simp [Side.ray,Side.sign] at h hside ⊢ <;> linarith
    subst s'
    let v := s.sign*((a.η (t+u)).re-(a.η t).re)
    have hvpos : 0<v := by
      have h := hrec'.2.2 t (lt_add_of_pos_right _ hu.1) hrec.1
      dsimp [v]
      rw [mul_sub]
      linarith
    have hv : v∈Ioc 0 d := ⟨hvpos,hupper⟩
    have hphys : (a.η t).re+s.sign*v=(a.η (t+u)).re := by
      dsimp [v]
      rw [←mul_assoc,hs2,one_mul]
      ring
    obtain ⟨f,hf,hfp⟩ := hplive v hv
    have hfp' : fwdMap a.toDrive.realDriver t ((a.η (t+u)).re:ℂ)=(s.sign*p v:ℝ) := by
      rwa [hphys] at hfp
    have he : a.zipChart t (realPt (b.η u).re)=realPt (a.η (t+u)).re := by
      have h := htip u
      rw [show b.η u=((b.η u).re:ℂ) from Complex.ext rfl (by simp [hreal]),
        show a.η (t+u)=((a.η (t+u)).re:ℂ) from Complex.ext rfl (by simp [haReal])] at h
      exact h
    have hf' : QuantumZipper.IsForwardSol a.toDrive.realDriver ((a.η (t+u)).re:ℂ) t f := by rwa [hphys] at hf
    have hEq := (forward_eq_of_zip_live ha haW ha0 ht0 ht he ⟨f,hf'⟩).symm.trans hfp'
    have hEq' := Complex.ofReal_injective hEq
    rw [hEq']
    exact hI _ (hpb.1 ⟨hv.1.le,hv.2⟩)
  refine ⟨l,r,min_le_left _ _,le_max_left _ _,?_,?_,?_⟩
  · intro u hu hreal
    rcases eq_or_lt_of_le (show (0:ℝ≥0)≤u by positivity) with he|he
    · rw [←he]
      rw [hb.1.1,zero_re]
      exact ⟨min_le_left _ _,le_max_left _ _⟩
    · exact hRe u ⟨he,hu⟩ hreal
  · intro y hy hy0
    obtain ⟨v,hv,he⟩ := hpb.2.2 (hIinv y hy)
    have hey : s.sign*p v=y := by rw [he,←mul_assoc,hs2,one_mul]
    have hv0 : 0<v := by
      by_contra! hn
      have hvz := le_antisymm hn hv.1
      rw [hvz,hp0,mul_zero] at hey
      exact hy0 hey.symm
    obtain ⟨f,hf,hfp⟩ := hplive v ⟨hv0,hv.2⟩
    have hside : y∈s.ray := by
      change 0<s.sign*y
      rw [←he]
      have h := hpm ⟨le_rfl,hd.le⟩ hv hv0
      rwa [hp0] at h
    exact carrier_forward_not_reword_mark haW ha0 hForce haTop ht
      (hClear v ⟨hv0,hv.2⟩).1 (hClear v ⟨hv0,hv.2⟩).2 hside hf
      (by rwa [hey] at hfp) hWord
  · intro y hy
    obtain ⟨v,hv,he⟩ := hpb.2.2 (hIinv y hy)
    have hey : s.sign*p v=y := by rw [he,←mul_assoc,hs2,one_mul]
    refine ⟨v,hv,?_,?_⟩
    · have hh := hpzip v hv
      rw [hey] at hh
      exact OnePoint.coe_injective (((zipComplex_geom ha haW ha0 ht0 ht).2.1 y (by simp [Hbar])).trans hh)
    · intro hy0
      by_contra! hn
      have hv0 := le_antisymm hn hv.1
      rw [hv0,hp0,mul_zero] at hey
      exact hy0 hey.symm

end IGBlueprint.Lib.N62_4
