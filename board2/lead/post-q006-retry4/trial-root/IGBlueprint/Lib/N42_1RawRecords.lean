import IGBlueprint.OutwardAssertions
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N5_2RayGeometry

/-! Chronological real-record order survives the actual directed-curve
normalization. A finite straight connector and an entire real ray are
the two deterministic examples needed by the outward program. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1RawRecords

open N4_3Rep N4_5B N42_1RecordOperations N5_2

/-- A raw simple traversal with strictly increasing same-side contacts
has that same property in its canonical directed parameterization. -/
theorem records_of_param {p : RawCurve} {c : Curve} (hp : 0<Curve.clock p 1)
    (hrun : ∀ u : unitInterval,c.run (Phi p u)=p u)
    (hread : ∀ (s : Side) (u v : unitInterval), u<v →
      ∀ x∈s.ray, ∀ y∈s.ray, p u=realPt x → p v=realPt y → |x| < |y|) :
    Outward.recordsOnly c := by
  intro s u hu v hv huv x hx y hy hxu hyv
  obtain ⟨u',hu'⟩ := Phi_surj p hp ⟨u,hu⟩
  obtain ⟨v',hv'⟩ := Phi_surj p hp ⟨v,hv⟩
  have hu₁ : (Phi p u':ℝ)=u := congrArg Subtype.val hu'
  have hv₁ : (Phi p v':ℝ)=v := congrArg Subtype.val hv'
  have hlt : u'<v' := by
    apply lt_of_not_ge
    intro hn
    have he := Phi_mono p hn
    change (Phi p v':ℝ)≤(Phi p u':ℝ) at he
    rw [hu₁,hv₁] at he
    exact huv.not_ge he
  have hxu' : p u'=realPt x := (hrun u').symm.trans ((congrArg c.run hu₁).trans hxu)
  have hyv' : p v'=realPt y := (hrun v').symm.trans ((congrArg c.run hv₁).trans hyv)
  exact hread s u' v' hlt x hx y hy hxu' hyv'

/-- The canonical parametrization of a raw simple traversal is one
instance of the preceding chronological comparison. -/
theorem records_ofRaw {p : RawCurve} (hp : Function.Injective p)
    (hread : ∀ (s : Side) (u v : unitInterval),u<v →
      ∀ x∈s.ray,∀ y∈s.ray,p u=realPt x → p v=realPt y → |x| < |y|) :
    Outward.recordsOnly (Curve.ofRaw p) :=
  records_of_param (clock_pos hp) (run_Phi hp) hread

/-- The literal finite real connector is simple when its endpoint differs
from the initial root, and its canonical real records increase. -/
theorem rawLine_injective {d : ℝ} (hd : d≠0) : Function.Injective (rawLine d) := by
  intro u v h
  apply Subtype.ext
  exact mul_right_cancel₀ hd (N61_1.realPt_injective h)

theorem line_records (d : ℝ) : Outward.recordsOnly (linePiece 0 d) := by
  by_cases hd : d=0
  · subst d
    have he : linePiece 0 0=Curve.ofFun (fun _=>realPt 0) := by
      unfold linePiece
      simp
    rw [he]
    intro s u hu v hv huv x hx y hy hxu hyv
    have hxmem : realPt x∈(Curve.ofFun (fun _=>realPt 0)).trace := ⟨u,hu,hxu⟩
    rw [N5_2.trace_ofFun continuous_const.continuousOn] at hxmem
    obtain ⟨t,ht,hxEq⟩ := hxmem
    have hx0 : x=0 := (N61_1.realPt_injective hxEq).symm
    exact False.elim (by simp [hx0,Side.ray] at hx)
  · rw [←linePiece_eq]
    apply records_ofRaw (rawLine_injective hd)
    intro s u v huv x hx y hy hxu hyv
    have hX : (u:ℝ)*d=x := N61_1.realPt_injective hxu
    have hY : (v:ℝ)*d=y := N61_1.realPt_injective hyv
    rw [←hX,←hY,abs_mul,abs_mul,abs_of_nonneg u.2.1,abs_of_nonneg v.2.1]
    exact mul_lt_mul_of_pos_right huv (abs_pos.2 hd)

/-- The local finite connector retains exactly the closed real interval
between its actual root and endpoint, irrespective of normalization. -/
theorem line_trace (d : ℝ) : (linePiece 0 d).trace=realPt '' uIcc 0 d := by
  rw [←linePiece_eq,N19_2.trace_ofRaw]
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨(u:ℝ)*d,?_,rfl⟩
    rcases le_or_gt 0 d with hd|hd
    · rw [uIcc_of_le hd]
      exact ⟨mul_nonneg u.2.1 hd,mul_le_of_le_one_left hd u.2.2⟩
    · rw [uIcc_of_ge hd.le]
      exact ⟨by nlinarith [mul_le_mul_of_nonpos_right u.2.2 hd.le],mul_nonpos_of_nonneg_of_nonpos u.2.1 hd.le⟩
  · rintro ⟨x,hx,rfl⟩
    by_cases hd : d=0
    · simp [hd] at hx
      refine ⟨0,?_⟩
      simp [rawLine,hd,hx]
    · have hu : x/d∈unitInterval := by
        rcases lt_or_gt_of_ne hd with hn|hp
        · rw [uIcc_of_ge hn.le] at hx
          exact ⟨div_nonneg_of_nonpos hx.2 hn.le,(div_le_iff_of_neg hn).2 (by simpa using hx.1)⟩
        · rw [uIcc_of_le hp.le] at hx
          exact ⟨div_nonneg hx.1 hp.le,(div_le_iff₀ hp).2 (by simpa using hx.2)⟩
      refine ⟨⟨x/d,hu⟩,?_⟩
      change realPt ((x/d)*d)=realPt x
      rw [div_mul_cancel₀ _ hd]

end IGBlueprint.Lib.N42_1RawRecords

#print axioms IGBlueprint.Lib.N42_1RawRecords.records_of_param
#print axioms IGBlueprint.Lib.N42_1RawRecords.records_ofRaw
#print axioms IGBlueprint.Lib.N42_1RawRecords.rawLine_injective
#print axioms IGBlueprint.Lib.N42_1RawRecords.line_records
#print axioms IGBlueprint.Lib.N42_1RawRecords.line_trace
