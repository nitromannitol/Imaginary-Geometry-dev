import IGBlueprint.Lib.N4_6CommonClock
import IGBlueprint.Lib.N4_6LandingDensity

/-! Matched interior cuts of the common incoming clock have identical local
past traces, after discarding the two cleared divergent histories. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6CommonPrefix

open IGBlueprint IGBlueprint.Lib.N4_6CommonClock IGBlueprint.Lib.N4_6ClearArc
open IGBlueprint.Lib.N4_6LandingDensity IGBlueprint.Lib.N2_8

/-- The proper part of the canonical curve of a simple generating stage is
injective, including for a finite lifetime. -/
theorem injOn_run_before_end {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hl : 0 < a.life) (hs : SimpleStage a) : InjOn a.path.run (Ico (0 : ℝ) 1) := by
  intro u hu v hv he
  obtain ⟨t,ht,hct,het⟩ := exists_alive_time_of_run hg hW h0 hl hu
  obtain ⟨s,hs',hcs,hes⟩ := exists_alive_time_of_run hg hW h0 hl hv
  have hη : a.η t = a.η s := OnePoint.coe_injective (het.symm.trans (he.trans hes))
  have ht' := hs.1 ht hs' hη
  rw [ht',hcs] at hct
  exact hct.symm

/-- Membership in an initial subarc of the physical incoming piece can be
read in its original clock using the corresponding affine raw parameter. -/
theorem mem_incoming_prefix {C : Cap} {A : BankView} {v : ℝ} {s : Side} (hA : A.good C v s)
    {c : Curve} {u t x : ℝ} (hc : A.clear C c u t x) {p : RawCurve}
    (hp : ∀ θ : unitInterval, p θ = InverseOn A.f (closure (onSphere C.inside))
      (c.run (u+(t-u)*θ))) {z : Sph} (hz : z ∈ closure (onSphere C.inside)) (η : unitInterval) :
    A.f z ∈ c.run '' Icc u (u+(t-u)*(η : ℝ)) ↔ ∃ θ ≤ η, p θ = z := by
  have hu := hc.1
  have hut := hc.2.1
  have ht := hc.2.2.1
  have hinside := hc.2.2.2.2.1
  have hcoef : 0 < t-u := sub_pos.2 hut
  constructor
  · rintro ⟨r,hr,he⟩
    let θ : unitInterval := ⟨(r-u)/(t-u),div_nonneg (sub_nonneg.2 hr.1) hcoef.le,
      (div_le_one hcoef).2 (by nlinarith [hr.2,η.2.2])⟩
    have hθη : θ ≤ η := (div_le_iff₀ hcoef).2 (by linarith [hr.2,mul_comm (t-u) (η : ℝ)])
    have he' : u+(t-u)*(θ : ℝ) = r := by
      change u+(t-u)*((r-u)/(t-u)) = r
      rw [mul_div_cancel₀ _ hcoef.ne']
      ring
    refine ⟨θ,hθη,?_⟩
    rw [hp θ,he',he,inverse_left hA hz]
  · rintro ⟨θ,hθη,rfl⟩
    have hθ : (θ : ℝ) ≤ η := hθη
    have hi : u+(t-u)*(θ : ℝ) ∈ Icc u t := by
      constructor <;> nlinarith [θ.2.1,θ.2.2]
    refine ⟨u+(t-u)*(θ : ℝ),⟨hi.1,?_⟩,?_⟩
    · exact add_le_add_right (mul_le_mul_of_nonneg_left hθ hcoef.le) u
    · rw [hp θ,(inverse_spec hA (hinside ⟨_,hi,rfl⟩)).2]

/-- The common directed incoming piece provides a whole family of paired
cuts whose past traces agree inside the cleared physical neighborhood. -/
theorem common_prefix_neighborhood {C : Cap} {A B : BankView} {v : ℝ} {s : Side}
    (hC : C.valid) (hA : A.good C v s) (hB : B.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {c d : Curve} {u t r q : ℝ} (hc : A.clear C c u t x) (hd : B.clear C d r q x)
    (hic : InjOn c.run (Icc u t)) (hid : InjOn d.run (Icc r q))
    (he : A.piece C c u t = B.piece C d r q) :
    ∃ (e : unitInterval ≃o unitInterval) (p : RawCurve), ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧
      (∀ θ : unitInterval, p θ ∈ closure (onSphere C.inside) ∧
        A.f (p θ) = c.run (u+(t-u)*(θ : ℝ)) ∧ B.f (p θ) = d.run (r+(q-r)*(e θ : ℝ))) ∧
      ∀ θ : unitInterval, ∀ z ∈ O ∩ closure (onSphere C.inside),
        (A.f z ∈ c.run '' Icc 0 (u+(t-u)*(θ : ℝ)) ↔
          B.f z ∈ d.run '' Icc 0 (r+(q-r)*(e θ : ℝ))) := by
  obtain ⟨p,hp,hip,hpa⟩ := bank_piece_raw hA hc hic
  obtain ⟨p',hp',hip',hpb⟩ := bank_piece_raw hB hd hid
  obtain ⟨e,heq⟩ := exists_common_clock hip hip' (hp.symm.trans (he.trans hp'))
  obtain ⟨O,hO,hxO,hpast⟩ := common_past_nhd hC hA hB hx hc hd he
  refine ⟨e,p,O,hO,hxO,?_,?_⟩
  · intro θ
    have hθ : u+(t-u)*(θ : ℝ) ∈ Icc u t := by
      constructor <;> nlinarith [θ.2.1,θ.2.2,hc.2.1]
    have hθ' : r+(q-r)*(e θ : ℝ) ∈ Icc r q := by
      constructor <;> nlinarith [(e θ).2.1,(e θ).2.2,hd.2.1]
    have hspec := inverse_spec hA (hc.2.2.2.2.1 ⟨_,hθ,rfl⟩)
    have hspec' := inverse_spec hB (hd.2.2.2.2.1 ⟨_,hθ',rfl⟩)
    refine ⟨?_,?_,?_⟩
    · rw [hpa θ]; exact hspec.1
    · rw [hpa θ]; exact hspec.2
    · rw [heq θ,hpb (e θ)]; exact hspec'.2
  intro θ z hz
  obtain ⟨hAc,hBd,-⟩ := hpast z hz
  have ha : A.f z ∈ c.run '' Icc 0 (u+(t-u)*(θ : ℝ)) ↔
      A.f z ∈ c.run '' Icc u (u+(t-u)*(θ : ℝ)) := by
    constructor
    · rintro ⟨j,hj,hje⟩
      have hju : u ≤ j := by by_contra! h; exact hAc ⟨j,⟨hj.1,h.le⟩,hje⟩
      exact ⟨j,⟨hju,hj.2⟩,hje⟩
    · rintro ⟨j,hj,hje⟩
      exact ⟨j,⟨hc.1.trans hj.1,hj.2⟩,hje⟩
  have hb : B.f z ∈ d.run '' Icc 0 (r+(q-r)*(e θ : ℝ)) ↔
      B.f z ∈ d.run '' Icc r (r+(q-r)*(e θ : ℝ)) := by
    constructor
    · rintro ⟨j,hj,hje⟩
      have hjr : r ≤ j := by by_contra! h; exact hBd ⟨j,⟨hj.1,h.le⟩,hje⟩
      exact ⟨j,⟨hjr,hj.2⟩,hje⟩
    · rintro ⟨j,hj,hje⟩
      exact ⟨j,⟨hd.1.trans hj.1,hj.2⟩,hje⟩
  rw [ha,hb,mem_incoming_prefix hA hc hpa hz.2 θ,mem_incoming_prefix hB hd hpb hz.2 (e θ)]
  constructor
  · rintro ⟨i,hi,he'⟩
    exact ⟨e i,e.monotone hi,(heq i).symm.trans he'⟩
  · rintro ⟨i,hi,he'⟩
    have h := e.symm.monotone hi
    rw [e.symm_apply_apply] at h
    exact ⟨e.symm i,h,(heq (e.symm i)).trans (by rwa [e.apply_symm_apply])⟩

end IGBlueprint.Lib.N4_6CommonPrefix
