import IGBlueprint.Lib.N62_4RetainedSpan
import IGBlueprint.Lib.N62_4RetainedPiece

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- A genuine positive restart before the last retained physical contact
admits a symmetric full compact buffer, whose finite stopped inverse
lies in the original physical comparison collar and whose real section
contains no separated restarted marks. -/
theorem retained_restart_piece {a b : Stage} {w : Word}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0) (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    (hForce : (w,a)∈forceCarrier) {t q₀ q : ℝ≥0} (hq : q₀≤q) (ht0 : 0<t)
    {s : Side} (hrec : N2_8.NewRecord a s t)
    (htip : ∀ v : ℝ≥0,a.zipChart t (pt (b.η v))=pt (a.η (t+v)))
    (hWord : (a.reword w t).ordered)
    {d : ℝ} (hd : 0<d)
    (hBank : ∀ v∈Ioc 0 q,(a.η (t+v)).im=0 →
      (a.η (t+v)).re∈s.ray ∧
      s.sign*((a.η (t+v)).re-(a.η t).re)≤d)
    (hClear : ∀ v∈Ioc 0 d,(a.η t).re+s.sign*v∈s.ray ∧
      (a.η t).re+s.sign*v∉w.marks)
    (hLast : (a.η (t+q₀)).im=0)
    (hAfter : ∀ v∈Ioc q₀ q,(a.η (t+v)).im≠0)
    {p : ℂ} {R : ℝ} {O : Set ℂ}
    (hOld : ∀ v∈Icc 0 q₀,‖a.η (t+v)-p‖≤R)
    (hRealBound : ∀ v∈Icc 0 d,‖(((a.η t).re+s.sign*v:ℝ):ℂ)-p‖≤R)
    (hBall : closedBall p R⊆O)
    (hAll : ∀ v∈Icc 0 q,a.η (t+v)∈O) :
    ∃ K : Set ℂ,IsCompact K ∧ IsPreconnected K ∧ IsPreconnected Kᶜ ∧
      MapsTo conj K K ∧ (0:ℂ)∈K ∧ b.η '' Icc 0 q⊆K ∧
      MapsTo (zipComplex a t) (K∩Hbar) O ∧
      (∀ y∈(a.reword w t).marks,(y:ℂ)∈K → y=0) ∧
      (∀ y : ℝ,(y:ℂ)∈K → ∃ v∈Icc 0 d,
        zipComplex a t (y:ℂ)=((a.η t).re+s.sign*v:ℝ) ∧ (y≠0→0<v)) := by
  have ht : (t:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  obtain ⟨l,r,hl,hr,hSpan,hMarks,hForward⟩ := retained_forward_span ha hb haW ha0
    haTop hbTop haS hForce ht0 hrec htip hWord hd hBank hClear
  obtain ⟨hZc,hZpt,hZe,hZd,hZi,hZm,hZ0⟩ := zipComplex_geom ha haW ha0 ht0 ht
  have hTip (v : ℝ≥0) : zipComplex a t (b.η v)=a.η (t+v) :=
    OnePoint.coe_injective ((hZpt _ (hb.2.1 v (by rw [hbTop]; exact le_top))).trans (htip v))
  have hbLast : (b.η q₀).im=0 := by
    rcases eq_or_lt_of_le (show 0≤q₀ from zero_le) with he|he
    · rw [←he,hb.1.1,zero_im]
    · exact (restart_real_iff ha hb haW ha0 haTop haS ht0 htip hbTop he).mpr hLast
  have hbAfter (v : ℝ≥0) (hv : v∈Ioc q₀ q) : 0<(b.η v).im := by
    have h := hb.2.1 v (by rw [hbTop]; exact le_top)
    exact lt_of_le_of_ne h (fun hzero=>hAfter v hv
      ((restart_real_iff ha hb haW ha0 haTop haS ht0 htip hbTop (zero_le.trans_lt hv.1)).mp hzero.symm))
  have hbOld (z : ℂ) (hz : z∈b.η '' Icc 0 q₀) : ‖zipComplex a t z-p‖≤R := by
    obtain ⟨v,hv,rfl⟩ := hz
    rw [hTip]
    exact hOld v hv
  have hbBank (y : ℝ) (hy : y∈Icc l r) : ‖zipComplex a t y-p‖≤R := by
    obtain ⟨v,hv,he,-⟩ := hForward y hy
    rw [he]
    exact hRealBound v hv
  have hbSlit : MapsTo (zipComplex a t) (b.η '' Icc q₀ q) O := by
    rintro z ⟨v,hv,rfl⟩
    rw [hTip]
    exact hAll v ⟨by positivity,hv.2⟩
  obtain ⟨K,hK,hKc,hKfull,hKs,hK0,hRet,hReal,hKO⟩ := exists_retained_piece hq
    (N2_5.continuous_eta_of_generated hb) (hbS.1.mono (fun z _=>by rw [hbTop]; exact ENNReal.coe_lt_top))
    hb.1.1 (fun v _=>hb.2.1 v (by rw [hbTop]; exact le_top)) hbLast hbAfter hl hr hSpan
    hZd hZc hbOld hbBank hBall hbSlit
  refine ⟨K,hK,hKc,hKfull,hKs,hK0,hRet,hKO,?_,fun y hy=>hForward y (hReal y hy)⟩
  intro y hy hyK
  by_contra hy0
  exact hMarks y (hReal y hyK) hy0 hy

end IGBlueprint.Lib.N62_4
