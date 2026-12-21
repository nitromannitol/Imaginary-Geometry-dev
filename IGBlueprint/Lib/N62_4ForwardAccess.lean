import IGBlueprint.Lib.N62_4ZipComplex
import IGBlueprint.Lib.N4_6ForwardValue

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N4_6Zip N4_6ForwardBank N4_6ForwardValue
open QuantumZipper (fwdMap fwdMapInv IsForwardSol)
open MartChar.RealFlow

/-- Every genuine forward physical point beyond an actual real record
is alive, has a real centered image on the indicated side, and the
stopped inverse reads it back. The centered coordinate tends to zero
as the physical point approaches the record. -/
theorem forward_access {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0=0) {t : ℝ≥0}
    (ht0 : 0<t) (ht : (t:ℝ≥0∞)<a.life) {s : Side} (hrec : N2_8.NewRecord a s t) :
    let x := (a.η t).re
    ∃ p : ℝ→ℝ,
      Tendsto p (𝓝[{y | s.sign*x<s.sign*y}] x) (𝓝 0) ∧
      (∀ y,s.sign*x<s.sign*y → p y∈s.ray ∧
        a.zipChart t (realPt (p y))=realPt y ∧
        (∃ u,IsForwardSol a.toDrive.realDriver (y:ℂ) t u) ∧
        fwdMap a.toDrive.realDriver t (y:ℂ)=(p y:ℂ)) := by
  let x := (a.η t).re
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,hγE⟩ := exists_global_prefix hg hW h0 ht
  have htip : γ t=(x:ℂ) := by
    rw [hγE ⟨t.coe_nonneg,hr.le⟩]
    change a.η ((t:ℝ).toNNReal)=(x:ℂ)
    rw [Real.toNNReal_coe]
    exact Complex.ext rfl (by simp [hrec.1])
  have hfirst (u : ℝ) (hu : u∈Ico 0 (t:ℝ)) : γ u≠(x:ℂ) := by
    intro he
    have hu' : u.toNNReal<t := by rw [←NNReal.coe_lt_coe,Real.coe_toNNReal _ hu.1]; exact hu.2
    rw [hγE ⟨hu.1,hu.2.le.trans hr.le⟩] at he
    have hi := congrArg Complex.im he
    have hRe := congrArg Complex.re he
    simp only [ofReal_im,ofReal_re] at hi hRe
    have hbad := hrec.2.2 _ hu' hi
    rw [hRe] at hbad
    exact (lt_irrefl _) hbad
  have hγLT : IsLoewnerTraceLT V r γ :=
    ⟨hγ.1,hγ.2.1.mono Ico_subset_Ici_self,fun u hu _=>hγ.2.2 u hu⟩
  have hZ := zipChart_of_global ht0 hγ hV hV0 hr hVE
  have hback (y p : ℝ)
      (he : extendFrom QuantumZipper.H (fwdMapInv V t) (p:ℂ)=(y:ℂ))
      (hlive : ∃ u,IsForwardSol V (y:ℂ) t u) :
      a.zipChart t (realPt p)=realPt y ∧
      (∃ u,IsForwardSol a.toDrive.realDriver (y:ℂ) t u) ∧
      fwdMap a.toDrive.realDriver t (y:ℂ)=(p:ℂ) := by
    have he' : a.zipChart t (realPt p)=realPt y := by
      change a.zipChart t (pt (p:ℂ))=pt (y:ℂ)
      rw [hZ.2 (N1_1.pt_mem_cl (by simp)),uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (p:ℂ)∈QuantumZipper.Hbar),he]
    obtain ⟨u,hu⟩ := hlive
    have hU := QuantumZipper.isForwardSol_congr_drive (fun z hz=>hVE ⟨hz.1,hz.2.trans hr.le⟩) hu
    exact ⟨he',⟨u,hU⟩,forward_eq_of_zip_live hg hW h0 ht0 ht he' ⟨u,hU⟩⟩
  cases s with
  | left =>
    have hx : x<0 := by simpa [x,Side.ray,Side.sign] using hrec.2.1
    obtain ⟨hl,ha⟩ := left_record_access hV hV0 hγLT (NNReal.coe_pos.2 ht0) hr hx htip hfirst
    let p (y : ℝ) := -rightImg (-V) (-y) t-V t
    refine ⟨p,?_,?_⟩
    · have he : {y : ℝ | Side.left.sign*x<Side.left.sign*y}=Iio x := by ext y; simp [Side.sign]
      change Tendsto p (𝓝[{y | Side.left.sign*x<Side.left.sign*y}] x) (𝓝 0)
      rw [he]
      exact hl
    · intro y hy
      have hy' : y<x := by simpa [Side.sign] using hy
      obtain ⟨hp,he⟩ := ha y hy'
      exact ⟨by simpa [Side.ray,Side.sign,p] using hp,hback y (p y) he
        (left_record_live hV hV0 hγLT (NNReal.coe_pos.2 ht0) hr hx htip hfirst hy')⟩
  | right =>
    have hx : 0<x := by simpa [x,Side.ray,Side.sign] using hrec.2.1
    obtain ⟨hl,ha⟩ := right_record_access hV hV0 hγLT (NNReal.coe_pos.2 ht0) hr hx htip hfirst
    let p (y : ℝ) := rightImg V y t-V t
    refine ⟨p,?_,?_⟩
    · have he : {y : ℝ | Side.right.sign*x<Side.right.sign*y}=Ioi x := by ext y; simp [Side.sign]
      change Tendsto p (𝓝[{y | Side.right.sign*x<Side.right.sign*y}] x) (𝓝 0)
      rw [he]
      exact hl
    · intro y hy
      have hy' : x<y := by simpa [Side.sign] using hy
      obtain ⟨hp,he⟩ := ha y hy'
      exact ⟨by simpa [Side.ray,Side.sign,p] using hp,hback y (p y) he
        (right_record_live hV hV0 hγLT (NNReal.coe_pos.2 ht0) hr hx htip hfirst hy')⟩

end IGBlueprint.Lib.N62_4
