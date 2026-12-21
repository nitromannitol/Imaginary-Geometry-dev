import InteractingSLE.Spec.ZhanGT4.TwoTime2Flow
import QuantumZipper.Proofs.Zipper.JointModDet
import InteractingSLE.Foundations.Loewner.ConformalImageFullAux8
import InteractingSLE.Foundations.Loewner.ConformalImageFullRate
import InteractingSLE.Foundations.Loewner.ConformalImageReflect
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.HeineCantor


/-! Joint interior continuity of the actual two-flow transition on
its live coordinate region. At each live point one can use a short
longer forward solution and a fixed disc of nearby initial points. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

def LiveFlow (W : ℝ → ℝ) : Set (ℝ × ℂ) :=
  {p | 0 ≤ p.1 ∧ p.2 ∈ H \ fwdHull W p.1}

theorem continuousOn_liveFwdMap {W : ℝ → ℝ} (hW : Continuous W) :
    ContinuousOn (fun p : ℝ × ℂ => fwdMap W p.1 p.2) (LiveFlow W) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  obtain ⟨-,S,hTS,v,hv⟩ := (FwdHolo.mem_compl_fwdHull_iff ht).1 hz
  have hS : 0 ≤ S := ht.trans hTS.le
  obtain ⟨δ,hδ,hl⟩ := exists_two_mul_le_norm_of_isForwardSol hS hv
  have hr : 0 < ZhanGT4.aliveRad S δ := ZhanGT4.aliveRad_pos hδ
  have hc := ZhanGT4.continuousOn_fwdMap_aliveDisc hW hv hδ hl (t,z)
    ⟨⟨ht,hTS.le⟩,mem_ball_self hr⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  have ht' : ∀ᶠ q : ℝ × ℂ in 𝓝[LiveFlow W] (t,z), q.1 < S :=
    ((continuous_fst.tendsto (t,z)).eventually (Iio_mem_nhds hTS)).filter_mono nhdsWithin_le_nhds
  have hz' : ∀ᶠ q : ℝ × ℂ in 𝓝[LiveFlow W] (t,z), q.2 ∈ ball z (ZhanGT4.aliveRad S δ) :=
    ((continuous_snd.tendsto (t,z)).eventually (ball_mem_nhds z hr)).filter_mono nhdsWithin_le_nhds
  have hlive : ∀ᶠ q in 𝓝[LiveFlow W] (t,z), q ∈ LiveFlow W := self_mem_nhdsWithin
  filter_upwards [ht',hz',hlive] with q hqt hqz hq
  exact ⟨⟨hq.1,hqt.le⟩,hqz⟩

def transitionInterior (W V : ℝ → ℝ) (φ : ℂ → ℂ) (s : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  fwdMap V (s t) (φ (fwdMapInv W t (z-W t))) + V (s t)

theorem continuousOn_transitionInterior {W V : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hV : Continuous V) {T : ℝ} {J : Set ℝ} (hJ : J ⊆ Icc 0 T) {O D : Set ℂ} (hOH : O ⊆ H)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hD : ∀ t ∈ J, ∀ z ∈ O, fwdMapInv W t (z-W t) ∈ D)
    (hlive : ∀ t ∈ J, ∀ z ∈ O, (s t,φ (fwdMapInv W t (z-W t))) ∈ LiveFlow V) :
    ContinuousOn (fun p : ℝ × ℂ => transitionInterior W V φ s p.1 p.2) (J ×ˢ O) := by
  let P := J ×ˢ O
  have hshift : Continuous (fun p : ℝ × ℂ => (p.1,p.2-(W p.1 : ℂ))) :=
    continuous_fst.prodMk (continuous_snd.sub (continuous_ofReal.comp (hW.comp continuous_fst)))
  have hmap : MapsTo (fun p : ℝ × ℂ => (p.1,p.2-(W p.1 : ℂ))) P (Icc 0 T ×ˢ H) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    refine ⟨hJ ht,?_⟩
    change 0 < (z-(W t : ℂ)).im
    rw [sub_im,ofReal_im,sub_zero]
    exact hOH hz
  have hinv : ContinuousOn (fun p : ℝ × ℂ => fwdMapInv W p.1 (p.2-W p.1)) P :=
    (RegUnif.continuousOn_fwdMapInv_joint hW hW0 T).comp hshift.continuousOn hmap
  have hφc : ContinuousOn (fun p : ℝ × ℂ => φ (fwdMapInv W p.1 (p.2-W p.1))) P :=
    hφ.comp hinv fun p hp => hD _ hp.1 _ hp.2
  have hsc : ContinuousOn (fun p : ℝ × ℂ => s p.1) P := hs.comp continuous_fst.continuousOn fun p hp => hJ hp.1
  have hF := (continuousOn_liveFwdMap hV).comp (hsc.prodMk hφc) fun p hp => hlive _ hp.1 _ hp.2
  exact hF.add (continuous_ofReal.continuousOn.comp (hV.continuousOn.comp hsc (mapsTo_univ _ _)) (mapsTo_univ _ _))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.LiveFlow
#print axioms IGBlueprint.Lib.N4_1.continuousOn_liveFwdMap
#print axioms IGBlueprint.Lib.N4_1.transitionInterior
#print axioms IGBlueprint.Lib.N4_1.continuousOn_transitionInterior


/-! Joint interior continuity of the actual moving map-out of a remote
obstacle, using the conformal-image hull and its capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_movingMapOut {W V : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hV : Continuous V) {T : ℝ} {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull W T))) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hspos : ∀ t ∈ Icc 0 T, 0 ≤ s t)
    (hhull : ∀ t ∈ Icc 0 T, fwdHull V (s t) = φ '' fwdHull W t)
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ H \ (K ∪ fwdHull W t),
      gmap V (s t) (φ z) = mapOut (obstacle W K t) (gmap W t z))
    {J : Set ℝ} (hJ : J ⊆ Icc 0 T) {O : Set ℂ} (hOH : O ⊆ H) (hO : ∀ t ∈ J, Disjoint O (obstacle W K t)) :
    ContinuousOn (fun p : ℝ × ℂ => mapOut (obstacle W K p.1) p.2) (J ×ˢ O) := by
  have hshift : ∀ t ∈ J, ∀ z ∈ O, z - (W t : ℂ) ∈ H := by
    intro t ht z hz
    change 0 < (z-(W t : ℂ)).im
    rw [sub_im,ofReal_im,sub_zero]
    exact hOH hz
  have hpre : ∀ t ∈ J, ∀ z ∈ O, fwdMapInv W t (z-W t) ∈ H \ (K ∪ fwdHull W t) := by
    intro t ht z hz
    have hp := RS.fwdMapInv_mem_compl_fwdHull hW hW0 (hJ ht).1 (hshift t ht z hz)
    refine ⟨hp.1,fun h => h.elim ?_ hp.2⟩
    intro hk
    have him : gmap W t (fwdMapInv W t (z-W t)) = z := by
      rw [gmap,RS.fwdMap_fwdMapInv hW hW0 (hJ ht).1 (hshift t ht z hz),sub_add_cancel]
    exact Set.disjoint_left.1 (hO t ht) hz ⟨_,hk,him⟩
  have hpreK : ∀ t ∈ J, ∀ z ∈ O, fwdMapInv W t (z-W t) ∈ H \ K := fun t ht z hz =>
    ⟨(hpre t ht z hz).1,fun h => (hpre t ht z hz).2 (Or.inl h)⟩
  have hlive : ∀ t ∈ J, ∀ z ∈ O, (s t,φ (fwdMapInv W t (z-W t))) ∈ LiveFlow V := by
    intro t ht z hz
    refine ⟨hspos t (hJ ht),hφ.1.2.mapsTo (hpreK t ht z hz),?_⟩
    rw [hhull t (hJ ht)]
    rintro ⟨w,hw,he⟩
    have hwK : w ∈ H \ K := ⟨(fwdHull_mono.2 t) hw,fun h => Set.disjoint_left.1 hd
      (subset_closure h) (subset_closure ((fwdHull_mono.1 (hJ ht).2) hw))⟩
    have h := hφ.1.2.injOn hwK (hpreK t ht z hz) he
    exact (hpre t ht z hz).2 (Or.inr (h ▸ hw))
  have hc := continuousOn_transitionInterior hW hW0 hV hJ hOH hφ.1.1.continuousOn hs hpreK hlive
  refine hc.congr ?_
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change t ∈ J at ht
  change z ∈ O at hz
  have he := heq t (hJ ht) _ (hpre t ht z hz)
  have hi : gmap W t (fwdMapInv W t (z-W t)) = z := by
    rw [gmap,RS.fwdMap_fwdMapInv hW hW0 (hJ ht).1 (hshift t ht z hz),sub_add_cancel]
  rw [hi] at he
  exact he.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_movingMapOut


/-! The reflected collar is a canonical function of the map-out, so
reflections on different protected discs agree on their overlaps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE ConformalImage QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem reflectMapOut_eqOn_extension {g G : ℂ → ℂ} {x ρ : ℝ}
    (hG : ContinuousOn G (ball (x : ℂ) ρ)) (hEq : EqOn G g (ball (x : ℂ) ρ ∩ H))
    (hconj : ∀ z ∈ ball (x : ℂ) ρ, G (conj z) = conj (G z)) :
    EqOn (reflectMapOut g) G (ball (x : ℂ) ρ) := by
  intro z hz
  rcases lt_trichotomy z.im 0 with hneg|hzero|hpos
  · rw [reflectMapOut_of_neg g hneg,← hEq ⟨ConformalImageFull.conj_mem_ball hz,show 0 < (conj z).im by simp; linarith⟩,hconj z hz,conj_conj]
  · rw [reflectMapOut_of_eq g hzero]
    have hnhds : 𝓝[ball (x : ℂ) ρ ∩ H] z = 𝓝[H] z :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz))
    have ht : Tendsto g (𝓝[ball (x : ℂ) ρ ∩ H] z) (𝓝 (G z)) :=
      (hG z hz).mono_left (nhdsWithin_mono _ inter_subset_left) |>.congr' (hEq.eventuallyEq_of_mem self_mem_nhdsWithin)
    have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (closure_mono inter_subset_right (subset_closure_ball_inter_H _ _ ⟨hz,hzero.ge⟩))
    rw [hnhds] at ht
    exact ht.limUnder_eq
  · rw [reflectMapOut_of_pos g hpos]
    exact (hEq ⟨hz,hpos⟩).symm

theorem reflectMapOut_protected {E : Set ℂ} {g : ℂ → ℂ} (hE : IsHPHull E) (hg : IsMapOut E g)
    {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E) :
    let G := reflectMapOut g
    DifferentiableOn ℂ G (ball (x : ℂ) (ρ/2)) ∧
    InjOn G (ball (x : ℂ) (ρ/2)) ∧
    (∀ z ∈ ball (x : ℂ) (ρ/2), G (conj z) = conj (G z)) ∧
    (∀ z ∈ ball (x : ℂ) (ρ/2) ∩ Hbar, ∀ w ∈ ball (x : ℂ) (ρ/2) ∩ Hbar,
      ‖G w - G z‖ ≤ 48 * ‖w-z‖) ∧
    (∀ z ∈ ball (x : ℂ) (ρ/2), z.im = 0 → (G z).im = 0) := by
  intro G
  obtain ⟨F,hFd,hFe,hFc,-,-,hFi,-,-,hFr⟩ := ConformalImageFull.IsMapOut.exists_reflection_full hE hg hρ hd
  have hF := reflectMapOut_eqOn_extension hFd.continuousOn hFe hFc
  obtain ⟨B,hBd,hBe,hBc,-,hBl,-⟩ := hg.exists_reflection hE hd
  have hB := reflectMapOut_eqOn_extension hBd.continuousOn hBe hBc
  refine ⟨hFd.congr hF,hFi.congr hF.symm,?_,?_,?_⟩
  · intro z hz
    change reflectMapOut g (conj z) = conj (reflectMapOut g z)
    rw [hF (ConformalImageFull.conj_mem_ball hz),hF hz,hFc z hz]
  · intro z hz w hw
    change ‖reflectMapOut g w - reflectMapOut g z‖ ≤ 48 * ‖w-z‖
    rw [hB hz.1,hB hw.1]
    exact hBl z hz w hw
  · intro z hz hz0
    change (reflectMapOut g z).im = 0
    rw [hF hz]
    exact hFr z hz hz0

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reflectMapOut_eqOn_extension
#print axioms IGBlueprint.Lib.N4_1.reflectMapOut_protected


/-! A common spatial Lipschitz bound extends time continuity from a
dense set to the closed upper collar. Reflection gives joint
continuity on the complete open disk through the real wall. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_family_of_dense {J : Set ℝ} {D O : Set ℂ} (hDO : D ⊆ O)
    (hD : O ⊆ closure D) {f : ℝ → ℂ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ t ∈ J, ∀ z ∈ O, ∀ w ∈ O, dist (f t z) (f t w) ≤ L * dist z w)
    (hc : ∀ z ∈ D, ContinuousOn (fun t => f t z) J) :
    ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ O) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  let δ := ε / (4 * (L+1))
  have hδ : 0 < δ := by positivity
  obtain ⟨w,hw,hwz⟩ := Metric.mem_closure_iff.1 (hD hz) δ hδ
  obtain ⟨η,hη,hcont⟩ := Metric.continuousWithinAt_iff.1 (hc w hw t ht) (ε/4) (by positivity)
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  rintro ⟨s,y⟩ ⟨hs,hy⟩ hdist
  rw [Prod.dist_eq,max_lt_iff,lt_min_iff,lt_min_iff] at hdist
  have hdy : dist y z < δ := hdist.2.1
  have hds : dist s t < η := hdist.1.2
  change dist z w < δ at hwz
  have hyw : dist y w < 2*δ := by
    linarith [dist_triangle y z w]
  have hwz' : dist w z < δ := by rwa [dist_comm]
  have h₁ := hl s hs y hy w (hDO hw)
  have h₂ := hcont hs hds
  have h₃ := hl t ht w (hDO hw) z hz
  have htri : dist (f s y) (f t z) ≤ dist (f s y) (f s w) + (dist (f s w) (f t w) + dist (f t w) (f t z)) := by
    linarith [dist_triangle (f s y) (f s w) (f t z),dist_triangle (f s w) (f t w) (f t z)]
  have hA : L*δ ≤ ε/4 := by
    have he : δ * (4*(L+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [hδ.le]
  calc dist (f s y) (f t z) ≤ dist (f s y) (f s w) + (dist (f s w) (f t w) + dist (f t w) (f t z)) := htri
    _ < ε := by
      have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hyw.le hL)
      have h₃' := h₃.trans (mul_le_mul_of_nonneg_left hwz'.le hL)
      linarith

theorem reflected_joint_continuity {J : Set ℝ} {x r : ℝ} {f : ℝ → ℂ → ℂ} {L : ℝ}
    (hL : 0 ≤ L)
    (hupper : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ (ball (x : ℂ) r ∩ H)))
    (hl : ∀ t ∈ J, ∀ z ∈ ball (x : ℂ) r ∩ Hbar, ∀ w ∈ ball (x : ℂ) r ∩ Hbar,
      ‖f t z - f t w‖ ≤ L * ‖z-w‖)
    (href : ∀ t ∈ J, ∀ z ∈ ball (x : ℂ) r, f t (conj z) = conj (f t z)) :
    ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ ball (x : ℂ) r) := by
  let O := ball (x : ℂ) r
  let U := O ∩ Hbar
  let D := O ∩ H
  have hDO : D ⊆ U := fun z hz => ⟨hz.1,(show 0 < z.im from hz.2).le⟩
  have hD : U ⊆ closure D := subset_closure_ball_inter_H _ _
  have htime : ∀ z ∈ D, ContinuousOn (fun t => f t z) J := fun z hz =>
    hupper.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht,hz⟩
  have hu : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ U) :=
    continuousOn_family_of_dense hDO hD hL (by
      intro t ht z hz w hw
      rw [dist_eq_norm,dist_eq_norm]
      exact hl _ ht _ hz _ hw) htime
  let B := O ∩ {z : ℂ | z.im ≤ 0}
  have hconj : MapsTo (fun p : ℝ × ℂ => (p.1,conj p.2)) (J ×ˢ B) (J ×ˢ U) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    refine ⟨ht,?_,?_⟩
    · have he : conj (x : ℂ) = (x : ℂ) := conj_ofReal x
      change dist (conj z) (x : ℂ) < r
      rw [← he,dist_conj_conj]
      exact hz.1
    · change 0 ≤ (conj z).im
      rw [conj_im]
      exact neg_nonneg.2 hz.2
  have hb : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ B) := by
    have h := (continuous_conj.comp_continuousOn (hu.comp
      (continuous_fst.prodMk (continuous_conj.comp continuous_snd)).continuousOn hconj))
    refine h.congr ?_
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change f t z = conj (f t (conj z))
    rw [href t ht z hz.1,conj_conj]
  let P := ↥(J ×ˢ O)
  let Pu : Set P := {p | 0 ≤ p.1.2.im}
  let Pb : Set P := {p | p.1.2.im ≤ 0}
  have hPu : IsClosed Pu := isClosed_le continuous_const (continuous_im.comp (continuous_snd.comp continuous_subtype_val))
  have hPb : IsClosed Pb := isClosed_le (continuous_im.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hpu : ContinuousOn (fun p : P => f p.1.1 p.1.2) Pu := hu.comp continuous_subtype_val.continuousOn
    fun p hp => ⟨p.2.1,p.2.2,hp⟩
  have hpb : ContinuousOn (fun p : P => f p.1.1 p.1.2) Pb := hb.comp continuous_subtype_val.continuousOn
    fun p hp => ⟨p.2.1,p.2.2,hp⟩
  have hall : Pu ∪ Pb = univ := by
    apply eq_univ_of_forall
    intro p
    exact le_total 0 p.1.2.im
  apply continuousOn_iff_continuous_domRestrict.2
  exact continuousOn_univ.1 (hall ▸ hpu.union_of_isClosed hpb hPu hPb)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_family_of_dense
#print axioms IGBlueprint.Lib.N4_1.reflected_joint_continuity


/-! On a compact time interval, joint continuity of holomorphic
maps on a fixed open reflected region implies joint continuity of
each spatial derivative there. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_deriv_family {J : Set ℝ} (hJ : IsCompact J) {O : Set ℂ} (hO : IsOpen O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have hloc : TendstoLocallyUniformlyOn f (f t) (𝓝[J] t) O := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).2 ?_
    intro K hKO hK
    exact ((hJ.prod hK).uniformContinuousOn_of_continuous (hc.mono (prod_mono subset_rfl hKO))).tendstoUniformlyOn ht
  have he : ∀ᶠ s in 𝓝[J] t, s ∈ J := self_mem_nhdsWithin
  have hd' : TendstoLocallyUniformlyOn (fun t => deriv (f t)) (deriv (f t)) (𝓝[J] t) O :=
    hloc.deriv (he.mono fun s hs => hf s hs) hO
  have hu := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hd') z hz
  rw [ContinuousWithinAt,nhdsWithin_prod_eq]
  have htend : Tendsto (fun p : ℝ × ℂ => deriv (f t) p.2) (𝓝[J] t ×ˢ 𝓝[O] z) (𝓝 (deriv (f t) z)) :=
    ((hf t ht).deriv hO).continuousOn z hz |>.tendsto.comp tendsto_snd
  exact htend.congr_uniformity hu

theorem continuousOn_second_deriv_family {J : Set ℝ} (hJ : IsCompact J) {O : Set ℂ} (hO : IsOpen O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (J ×ˢ O) :=
  continuousOn_deriv_family hJ hO (fun t ht => (hf t ht).deriv hO)
    (continuousOn_deriv_family hJ hO hf hc)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_deriv_family
#print axioms IGBlueprint.Lib.N4_1.continuousOn_second_deriv_family


/-! On a common protected real disc the actual reflected moving
map-out and all first two spatial derivatives are jointly continuous. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem moving_reflection_on_disc {W V : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hV : Continuous V) {T : ℝ} {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull W T))) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hspos : ∀ t ∈ Icc 0 T, 0 ≤ s t)
    (hhull : ∀ t ∈ Icc 0 T, fwdHull V (s t) = φ '' fwdHull W t)
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ H \ (K ∪ fwdHull W t),
      gmap V (s t) (φ z) = mapOut (obstacle W K t) (gmap W t z))
    {J : Set ℝ} (hJ : J ⊆ Icc 0 T) (hJc : IsCompact J) {x ρ : ℝ} (hρ : 0 < ρ)
    (hO : ∀ t ∈ J, Disjoint (ball (x : ℂ) ρ) (obstacle W K t)) :
    let O := ball (x : ℂ) (ρ/2)
    let F := fun t => reflectMapOut (mapOut (obstacle W K t))
    (∀ t ∈ J, DifferentiableOn ℂ (F t) O ∧ InjOn (F t) O) ∧
      (∀ t ∈ J, ∀ z ∈ O, F t (conj z) = conj (F t z)) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) := by
  intro O F
  have hE : ∀ t ∈ J, IsHPHull (obstacle W K t) := by
    intro t ht
    have ht' := hJ ht
    exact (ConformalImageFull.gmap_isMapOut hW hW0 ht'.1).isHPHull_image_of_disjoint_closure
      (isHPHull_fwdHull hW ht'.1) hK (hd.mono_right (closure_mono (QuantumZipper.fwdHull_mono.1 ht'.2))).symm
  have hF := fun t ht => reflectMapOut_protected (hE t ht) (isMapOut_mapOut (hE t ht)) hρ (hO t ht)
  have hupper := continuousOn_movingMapOut hW hW0 hV hK hφ hd hs hspos hhull heq hJ
    (show O ∩ H ⊆ H from inter_subset_right) (fun t ht => (hO t ht).mono_left (inter_subset_left.trans
      (ball_subset_ball (by linarith))))
  have hupper' : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ (O ∩ H)) := by
    apply hupper.congr
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    exact reflectMapOut_of_pos _ hz.2
  have hcont : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) :=
    reflected_joint_continuity (L := 48) (by norm_num) hupper'
      (fun t ht z hz w hw => (hF t ht).2.2.2.1 w hw z hz) (fun t ht => (hF t ht).2.2.1)
  exact ⟨fun t ht => ⟨(hF t ht).1,(hF t ht).2.1⟩,fun t ht => (hF t ht).2.2.1,hcont,
    continuousOn_deriv_family hJc isOpen_ball (fun t ht => (hF t ht).1) hcont,
    continuousOn_second_deriv_family hJc isOpen_ball (fun t ht => (hF t ht).1) hcont⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.moving_reflection_on_disc
