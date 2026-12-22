import IGBlueprint.Lib.N62_4ZipComplex
import IGBlueprint.Lib.N62_4RestartGeometry
import IGBlueprint.Lib.N4_6ForwardValue

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)
open N4_6ForwardValue

/-- Every tip of the actual retained first restart is carried to the
matched tip of the actual second restart by the reflected transition.
Interior uniqueness uses the active inverse, and real uniqueness uses
the surviving forward solution at the matched physical bank. -/
theorem restart_retained_pair {a b a' b' : Stage}
    (ha : a.generated) (hb : b.generated)
    (ha' : a'.generated) (hb' : b'.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haTop' : a'.life=⊤) (hbTop' : b'.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    {t u : ℝ≥0} (ht0 : 0<t) (hu0 : 0<u)
    (hTipA : ∀ v : ℝ≥0,a.zipChart t (pt (a'.η v))=pt (a.η (t+v)))
    (hTipB : ∀ v : ℝ≥0,b.zipChart u (pt (b'.η v))=pt (b.η (u+v)))
    {U K : Set ℂ} {T P : ℂ→ℂ} (hKU : K⊆U) (hP0 : P 0=0)
    (hPs : ∀ z∈U,P (conj z)=conj (P z))
    (hPH : MapsTo P (U∩H) H)
    (hClosed : EqOn (zipComplex b u ∘ P) (T ∘ zipComplex a t) (U∩Hbar))
    {p q : ℝ≥0} {ψ : ℝ≥0→ℝ≥0}
    (hψm : MapsTo ψ (Icc 0 p) (Icc 0 q))
    (hψs : SurjOn ψ (Icc 0 p) (Icc 0 q))
    (hψ0 : ψ 0=0) (hψPos : ∀ v∈Ioc 0 p,0<ψ v)
    (hRet : a'.η '' Icc 0 p⊆K)
    (hMatch : ∀ v∈Icc 0 p,T (a.η (t+v))=b.η (u+ψ v))
    (hAlive : ∀ v∈Ioc 0 p,(a'.η v).im=0 →
      (b.η (u+ψ v)).im=0 ∧
      ∃ f,QuantumZipper.IsForwardSol b.toDrive.realDriver (b.η (u+ψ v)) u f) :
    (∀ v∈Icc 0 p,P (a'.η v)=b'.η (ψ v)) ∧
      b'.η '' Icc 0 q⊆P '' K := by
  have ht : (t:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  have hu : (u:ℝ≥0∞)<b.life := by rw [hbTop]; exact ENNReal.coe_lt_top
  obtain ⟨hAc,hApt,hAe,hAd,hAi,hAm,hA0⟩ := zipComplex_geom ha haW ha0 ht0 ht
  obtain ⟨hBc,hBpt,hBe,hBd,hBi,hBm,hB0⟩ := zipComplex_geom hb hbW hb0 hu0 hu
  have hTipA' (v : ℝ≥0) : zipComplex a t (a'.η v)=a.η (t+v) :=
    OnePoint.coe_injective ((hApt _ (ha'.2.1 v (by rw [haTop']; exact le_top))).trans (hTipA v))
  have hTipB' (v : ℝ≥0) : zipComplex b u (b'.η v)=b.η (u+v) :=
    OnePoint.coe_injective ((hBpt _ (hb'.2.1 v (by rw [hbTop']; exact le_top))).trans (hTipB v))
  have hEq (v : ℝ≥0) (hv : v∈Icc 0 p) : P (a'.η v)=b'.η (ψ v) := by
    rcases eq_or_lt_of_le hv.1 with he|he
    · subst v
      rw [hψ0,ha'.1.1,hb'.1.1,hP0]
    · have hUa : a'.η v∈U := hKU (hRet ⟨v,hv,rfl⟩)
      have hBa : a'.η v∈Hbar := ha'.2.1 v (by rw [haTop']; exact le_top)
      have hBb : b'.η (ψ v)∈Hbar := hb'.2.1 _ (by rw [hbTop']; exact le_top)
      have hPhys := hClosed ⟨hUa,hBa⟩
      change zipComplex b u (P (a'.η v))=T (zipComplex a t (a'.η v)) at hPhys
      rw [hTipA',hMatch v hv,←hTipB'] at hPhys
      rcases eq_or_lt_of_le (show 0≤(a'.η v).im from hBa) with hr|hH
      · have hRealA : (a'.η v).im=0 := hr.symm
        obtain ⟨hRealPhys,hAliveB⟩ := hAlive v ⟨he,hv.2⟩ hRealA
        have hRealB := (restart_real_iff hb hb' hbW hb0 hbTop hbS hu0 hTipB hbTop'
          (hψPos v ⟨he,hv.2⟩)).mpr hRealPhys
        have hPReal : (P (a'.η v)).im=0 := by
          have hh := hPs _ hUa
          rw [conj_eq_iff_im.mpr hRealA] at hh
          exact conj_eq_iff_im.mp hh.symm
        let y := (b.η (u+ψ v)).re
        let r := (P (a'.η v)).re
        let s := (b'.η (ψ v)).re
        have hy : b.η (u+ψ v)=(y:ℂ) := Complex.ext rfl (by simp [hRealPhys])
        have hr : P (a'.η v)=(r:ℂ) := Complex.ext rfl (by simp [hPReal])
        have hs : b'.η (ψ v)=(s:ℂ) := Complex.ext rfl (by simp [hRealB])
        have hzr : b.zipChart u (realPt r)=realPt y := by
          change b.zipChart u (pt (r:ℂ))=pt (y:ℂ)
          rw [←hBpt (r:ℂ) (by change 0≤(r:ℂ).im; simp),←hr,hPhys,hTipB',hy]
        have hzs : b.zipChart u (realPt s)=realPt y := by
          change b.zipChart u (pt (s:ℂ))=pt (y:ℂ)
          rw [←hs,hTipB,hy]
        have hAlive' : ∃ f,QuantumZipper.IsForwardSol b.toDrive.realDriver (y:ℂ) u f := hy ▸ hAliveB
        have hEq := (forward_eq_of_zip_live hb hbW hb0 hu0 hu hzr hAlive').symm.trans
          (forward_eq_of_zip_live hb hbW hb0 hu0 hu hzs hAlive')
        exact hr.trans (hEq.trans hs.symm)
      · have hPb := hPH ⟨hUa,hH⟩
        have hBPhysH : b.η (u+ψ v)∈H := by
          have hh := (hBm hPb).1
          rwa [hPhys,hTipB'] at hh
        have hBReal : (b'.η (ψ v)).im≠0 := fun h=>
          (ne_of_gt (show 0<(b.η (u+ψ v)).im from hBPhysH))
            ((restart_real_iff hb hb' hbW hb0 hbTop hbS hu0 hTipB hbTop'
              (hψPos v ⟨he,hv.2⟩)).mp h)
        exact hBi hPb (lt_of_le_of_ne (show 0≤(b'.η (ψ v)).im from hBb) (Ne.symm hBReal)) hPhys
  refine ⟨hEq,?_⟩
  rintro z ⟨v,hv,rfl⟩
  obtain ⟨w,hw,rfl⟩ := hψs hv
  exact ⟨a'.η w,hRet ⟨w,hw,rfl⟩,hEq w hw⟩

end IGBlueprint.Lib.N62_4
