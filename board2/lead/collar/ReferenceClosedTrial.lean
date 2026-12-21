import IGBlueprint.Lib.N4_3Start
import InteractingSLE.Frozen.Spec.IsGeneratingTrace
import InteractingSLE.Foundations.Loewner.TraceClose
import InteractingSLE.Foundations.Loewner.YuanSimpleApprox
import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import InteractingSLE.Spec.Sec7.ContinuityProbCollision
import QuantumZipper.Proofs.RS.HullBasics

/-! At a finite positive continuation threshold or cap exit,
the continuous stopped trace fills the actual hull at the closed
horizon. This includes any pocket completed at the last contact. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem closed_generating_hull {T : ℝ≥0} (hT : 0<T) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (hw0 : w 0=0) {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w T η) :
    fwdHull (fun t : ℝ => w t.toNNReal) T=fillH (η '' Icc 0 T) := by
  let W := fun r : ℝ => w r.toNNReal
  let γ := fun r : ℝ => η r.toNNReal
  have hηc : ContinuousOn η (Icc 0 T) := hη.2.1.mono (fun _ ht => ENNReal.coe_le_coe.2 ht.2)
  have hγc : ContinuousOn γ (Icc 0 (T:ℝ)) := hηc.comp continuous_real_toNNReal.continuousOn
    (fun t ht => ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩)
  have hIm (r : ℝ) (hr : 0≤r) : γ '' Icc 0 r=η '' Icc 0 r.toNNReal := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.toNNReal,⟨bot_le,Real.toNNReal_le_toNNReal hu.2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(u:ℝ),⟨u.coe_nonneg,?_⟩,by simp [γ]⟩
      rw [← Real.coe_toNNReal _ hr]
      exact NNReal.coe_le_coe.2 hu.2
  have htrace : IsLoewnerTraceLT W T γ := by
    refine ⟨by simpa [γ] using hη.1,hγc.mono Ico_subset_Icc_self,?_⟩
    intro r hr hrT
    have hrT' : (r.toNNReal:ℝ≥0∞)<T :=
      ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hr).2 hrT)
    have hfill := hη.2.2 r.toNNReal hrT'
    have hcompact := isCompact_Icc.image_of_continuousOn (hηc.mono (Icc_subset_Icc_right (ENNReal.coe_lt_coe.1 hrT').le))
    have heq := (fillH_eq_iff_isFilling_of_isClosed hcompact.isBounded hcompact.isClosed
      (fun z hz => hz.1)).1 hfill
    rw [hIm r hr]
    rw [Real.coe_toNNReal _ hr] at heq
    exact heq
  have heq := TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT htrace
    (hw.comp continuous_real_toNNReal) (by simpa [W] using hw0) (NNReal.coe_pos.2 hT) hγc
  rw [hIm T T.coe_nonneg,Real.toNNReal_coe] at heq
  exact heq

end IGBlueprint.Lib.N4_1

/-! A trace continuous through its finite terminal capacity is
still uniformly approximable by simple curves. Reparametrize a
strictly earlier approximant onto the whole closed interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE
open QuantumZipper (H)
namespace IGBlueprint.Lib.N4_1

theorem finite_closed_simple_approx {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ}
    (hT : 0<T) (hη : IsLoewnerTraceLT W T η) (hW : Continuous W) (hW0 : W 0=0)
    (hc : ContinuousOn η (Icc 0 T)) : Sec6.HasSimpleApproxOn η T := by
  have existsApprox (ε : ℝ) (hε : 0<ε) :
      ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 T) ∧ InjOn γ (Icc 0 T) ∧ γ 0=0 ∧
        MapsTo γ (Ioc 0 T) H ∧ ∀ t∈Icc 0 T, dist (γ t) (η t)<ε := by
    obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/2) (by positivity)
    obtain ⟨R,hR0,hRT⟩ := exists_between (show max 0 (T-δ)<T by
      exact max_lt hT (sub_lt_self _ hδ))
    have hR : 0<R := (le_max_left _ _).trans_lt hR0
    have hTR : T-R<δ := by
      have h := (le_max_right 0 (T-δ)).trans_lt hR0
      linarith
    obtain ⟨γ,hγ,hconv⟩ := hη.hasSimpleApproxOn hW hW0 hRT
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hconv (ε/2) (by positivity)).exists
    let k := R/T
    have hk : 0<k := div_pos hR hT
    have hk1 : k≤1 := (div_le_one hT).2 hRT.le
    have hkT : T*k=R := by dsimp [k]; field_simp
    have hmap (t : ℝ) (ht : t∈Icc 0 T) : t*k∈Icc 0 R :=
      ⟨mul_nonneg ht.1 hk.le,(mul_le_mul_of_nonneg_right ht.2 hk.le).trans_eq hkT⟩
    refine ⟨fun t => γ n (t*k),(hγ n).1.comp (continuous_id.mul continuous_const).continuousOn hmap,
      ?_,by simp [(hγ n).2.2.1],?_,?_⟩
    · intro t ht s hs he
      exact mul_right_cancel₀ hk.ne' ((hγ n).2.1 (hmap t ht) (hmap s hs) he)
    · intro t ht
      exact (hγ n).2.2.2 ⟨mul_pos ht.1 hk,(hmap t ⟨ht.1.le,ht.2⟩).2⟩
    · intro t ht
      have htR := hmap t ht
      have htT : t*k∈Icc 0 T := ⟨htR.1,htR.2.trans hRT.le⟩
      have hdist : dist (t*k) t<δ := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 (mul_le_of_le_one_right ht.1 hk1))]
        have hle := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 hk1)
        nlinarith [hkT]
      calc
        _ ≤ dist (γ n (t*k)) (η (t*k)) + dist (η (t*k)) (η t) := dist_triangle _ _ _
        _ < ε := by
          have h₁ : dist (γ n (t*k)) (η (t*k))<ε/2 := by rw [dist_comm]; exact hn (t*k) htR
          linarith [h₁,hδc (t*k) htT t ht hdist]
  have hex (n : ℕ) := existsApprox (1/((n:ℝ)+1)) (by positivity)
  choose γ hγc hγi hγ0 hγH hγdist using hex
  refine ⟨γ,fun n => ⟨hγc n,hγi n,hγ0 n,hγH n⟩,Metric.tendstoUniformlyOn_iff.2 ?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop n] with k hk t ht
  have hnk : (n:ℝ)≤k := Nat.cast_le.2 hk
  rw [dist_comm]
  exact (hγdist k t ht).trans_le ((one_div_le_one_div_of_le (by positivity) (by linarith : (n:ℝ)+1≤k+1)).trans hn.le)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.finite_closed_simple_approx

/-! Any finite positive closed prefix of a generated reference stage
has strictly increasing filled hulls and uniform simple approximation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem reference_closed_trace {a : Stage} (ha : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0=0) {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) :
    let η := fun r : ℝ => a.η r.toNNReal
    ContinuousOn η (Icc 0 (T:ℝ)) ∧ η 0=0 ∧ Sec6.HasSimpleApproxOn η T ∧
      StrictMonoOn (fun t => fillH (η '' Icc 0 t)) (Icc 0 (T:ℝ)) := by
  intro η
  let W := fun r : ℝ => a.W r.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have h0 : W 0=0 := by simpa [W] using hW0
  have hη0 : η 0=0 := by simpa [η] using ha.1.1
  have hηc : Continuous η := (N4_3Start.eta_continuous ha).comp continuous_real_toNNReal
  have hI (r : ℝ) (hr : 0≤r) : η '' Icc 0 r=a.η '' Icc 0 r.toNNReal := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.toNNReal,⟨bot_le,Real.toNNReal_le_toNNReal hu.2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(u:ℝ),⟨u.coe_nonneg,?_⟩,by simp [η]⟩
      rw [← Real.coe_toNNReal _ hr]
      exact NNReal.coe_le_coe.2 hu.2
  have hfill (r : ℝ) (hr : r∈Icc 0 (T:ℝ)) : fwdHull W r=fillH (η '' Icc 0 r) := by
    rcases lt_or_eq_of_le hr.1 with hp|hp
    · have hrT : (r.toNNReal:ℝ≥0∞)≤a.life :=
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
      have h := closed_generating_hull (Real.toNNReal_pos.2 hp) hW hW0 (ha.1.mono_horizon hrT)
      rw [Real.coe_toNNReal _ hr.1,← hI r hr.1] at h
      exact h
    · rw [← hp,RS.fwdHull_zero_eq_empty hWc,YuanCharacterisation.fillH_image_Icc_zero hη0]
  have hηLT : IsLoewnerTraceLT W T η := by
    exact ⟨hη0,hηc.continuousOn,fun r hr hrT => hfill r ⟨hr,hrT.le⟩⟩
  refine ⟨hηc.continuousOn,hη0,finite_closed_simple_approx (NNReal.coe_pos.2 hT) hηLT hWc h0 hηc.continuousOn,?_⟩
  intro u hu v hv huv
  change fillH (η '' Icc 0 u) ⊂ fillH (η '' Icc 0 v)
  rw [← hfill u hu,← hfill v hv]
  exact RS.fwdHull_ssubset hWc h0 hu.1 huv

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_closed_trace
