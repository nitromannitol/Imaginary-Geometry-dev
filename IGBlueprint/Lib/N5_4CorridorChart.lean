import IGBlueprint.Lib.N5_4MarkFreeCorridor
import IGBlueprint.Lib.N5_4PoleOrder

/-! A conformal chart of a Jordan corridor with its artificial pole
above the real line and its receiving interval on the positive
boundary ray. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter Function InteractingSLE
open InteractingSLE.WangWu (jordanIn JordanSides)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.Sec7.Lemma71E
open InteractingSLE.Sec7.Lemma71F
open InteractingSLE.Foundations.Schoenflies
namespace IGBlueprint.Lib.N5_4

open N30_1Disk

/-- One can choose the pole on the oriented complementary boundary
arc through the real-coordinate gap between launch and receiving
collars. The normalized receiving coordinate is then positive. -/
theorem exists_ordered_jordan_chart {Γ : Set ℂ} {x : ℝ}
    (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ)
    (h0 : (0 : ℂ) ∈ Γ) (hx : (x : ℂ) ∈ Γ) (hxpos : 0 < x)
    (hΓH : ∀ z ∈ Γ, 0 ≤ z.im) (hgap : (↑(x/2) : ℂ) ∉ Γ) :
    ∃ y : ℂ, y ∈ Γ ∧ 0 < y.im ∧ ∃ Ψ : ℂ → ℂ,
      IsConformalBijection Ψ (jordanIn Γ) H ∧
      ContinuousOn Ψ (closure (jordanIn Γ) \ {y}) ∧
      InjOn Ψ (closure (jordanIn Γ) \ {y}) ∧
      MapsTo Ψ (closure (jordanIn Γ) \ {y}) QuantumZipper.Hbar ∧
      Ψ 0 = 0 ∧ 0 < (Ψ (x : ℂ)).re ∧ (Ψ (x : ℂ)).im = 0 ∧
      Tendsto (fun z => ‖Ψ z‖) (𝓝[closure (jordanIn Γ) \ {y}] y) atTop := by
  let U := jordanIn Γ
  obtain ⟨hUo,hUc,hUb,hUne,_,_,_,hfr,_⟩ := JordanSides hΓ
  obtain ⟨z,hz⟩ := hUne
  have hzΓ : z ∈ Γᶜ := hz.1
  have hcomp : connectedComponentIn Γᶜ z = U :=
    InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hΓ hzΓ hz.2
  obtain ⟨φ,hφc,hφi,hφd,-,hφb,hφs⟩ := schoenflies_disc hΓ hzΓ hz.2
  rw [hcomp] at hφb
  have hφbij : IsConformalBijection φ (ball 0 1) U := by
    refine ⟨hφd,?_⟩
    rw [← hφb]
    exact (hφi.mono ball_subset_closedBall).bijOn_image
  have hcl : φ '' closedBall 0 1 = closure U := by
    rw [← ball_union_sphere,image_union,hφb,hφs,closure_eq_self_union_frontier,hfr]
  obtain ⟨p,hp,hp0⟩ := hφs.symm ▸ h0
  obtain ⟨b,hb,hbx⟩ := hφs.symm ▸ hx
  have hpb : p ≠ b := by
    intro he
    have h := congrArg φ he
    rw [hp0,hbx] at h
    exact hxpos.ne' (by exact_mod_cast h.symm)
  obtain ⟨α,L,hL,hL',hpα,hbα⟩ := exists_angles hp hb hpb
  let V := Icc (α+L) (α+2*Real.pi)
  have hV : MapsTo e V (sphere (0:ℂ) 1) := fun t ht =>
    mem_sphere_zero_iff_norm.2 (norm_e t)
  have hcont : ContinuousOn (fun t => (φ (e t)).re) V :=
    Complex.continuous_re.comp_continuousOn
      (hφc.comp (by unfold e; fun_prop) (fun t ht => sphere_subset_closedBall (hV ht)))
  have ha : (φ (e (α+L))).re = x := by rw [← hbα,hbx,Complex.ofReal_re]
  have hlast : (φ (e (α+2*Real.pi))).re = 0 := by
    rw [show α+2*Real.pi = α+(1:ℤ)*(2*Real.pi) by push_cast; ring,
      e_add_int,← hpα,hp0,Complex.zero_re]
  obtain ⟨β,hβ,hβre⟩ := intermediate_value_Icc' (by linarith : α+L ≤ α+2*Real.pi)
    hcont (by rw [ha,hlast]; exact ⟨by linarith,by linarith⟩ :
      x/2 ∈ Icc (φ (e (α+2*Real.pi))).re (φ (e (α+L))).re)
  change (φ (e β)).re = x/2 at hβre
  have hβ0 : α+L < β := by
    refine hβ.1.lt_of_ne ?_
    intro he
    rw [← he,ha] at hβre
    linarith
  have hβ1 : β < α+2*Real.pi := by
    refine hβ.2.lt_of_ne ?_
    intro he
    rw [he,hlast] at hβre
    linarith
  let q := e β
  let y := φ q
  have hqs : q ∈ sphere (0:ℂ) 1 := hV hβ
  have hy : y ∈ Γ := hφs ▸ mem_image_of_mem φ hqs
  have hyim : 0 < y.im := by
    refine lt_of_le_of_ne (hΓH y hy) ?_
    intro he
    apply hgap
    have hyreal : y = (↑(x/2) : ℂ) := Complex.ext hβre (by simpa using he.symm)
    exact hyreal ▸ hy
  have hpq : p ≠ q := fun he => by
    have h := congrArg φ he
    rw [hp0] at h
    have hi := congrArg Complex.im h
    exact hyim.ne' (by simpa [y] using hi.symm)
  have hbq : b ≠ q := fun he => by
    have h := congrArg φ he
    rw [hbx] at h
    have hi := congrArg Complex.im h
    exact hyim.ne' (by simpa [y] using hi.symm)
  let G := invFunOn φ (closedBall (0:ℂ) 1)
  have hGmem (w : ℂ) (hw : w ∈ closure U) :
      G w ∈ closedBall 0 1 ∧ φ (G w) = w := by
    rw [← hcl] at hw
    exact invFunOn_pos hw
  have hGφ (w : ℂ) (hw : w ∈ closedBall 0 1) : G (φ w) = w :=
    hφi.leftInvOn_invFunOn hw
  have hGc : ContinuousOn G (closure U) := fun w hw =>
    tendsto_inv_of_isCompact (isCompact_closedBall 0 1) hφc hφi
      nhdsWithin_le_nhds (hGmem w hw).1 (hGmem w hw).2
      (eventually_nhdsWithin_of_forall fun v hv => (hGmem v hv).1)
      (eventually_nhdsWithin_of_forall fun v hv => (hGmem v hv).2)
  have hGi : InjOn G (closure U) := fun u hu v hv he => by
    rw [← (hGmem u hu).2,← (hGmem v hv).2,he]
  have hG0 : G 0 = p := hp0 ▸ hGφ p (sphere_subset_closedBall hp)
  have hGx : G (x : ℂ) = b := hbx ▸ hGφ b (sphere_subset_closedBall hb)
  have hGy : G y = q := hGφ q (sphere_subset_closedBall hqs)
  have hycl : y ∈ closure U := frontier_subset_closure (hfr.symm ▸ hy)
  have hmaps : MapsTo G (closure U \ {y}) {w | w ≠ q} :=
    fun w hw he => hw.2 (hGi hw.1 hycl (he.trans hGy.symm))
  have hq1 : ‖q‖ = 1 := norm_e _
  let Ψ := bdryMob p q ∘ G
  refine ⟨y,hy,hyim,Ψ,?_,(continuousOn_bdryMob hq1).comp (hGc.mono sdiff_subset) hmaps,
    (injOn_bdryMob hq1).comp (hGi.mono sdiff_subset) hmaps,
    fun w hw => bdryMob_mem_Hbar hq1 (hGmem w hw.1).1,?_,?_,?_,?_⟩
  · have hG' := isConformalBijection_invFunOn isOpen_ball hφbij
    have hψ := isConformalBijection_comp (isConformalBijection_bdryMob (p := p) hq1) hG'
    have heq : EqOn Ψ (bdryMob p q ∘ invFunOn φ (ball (0 : ℂ) 1)) U := by
      intro w hw
      have ht := hG'.2.mapsTo hw
      have hφt := invFunOn_eq (hφbij.2.surjOn hw)
      change bdryMob p q (G w) = _
      conv_lhs => rw [← hφt]
      rw [hGφ _ (ball_subset_closedBall ht)]
      rfl
    exact ⟨hψ.1.congr heq, hψ.2.congr heq.symm⟩
  · simp [Ψ,hG0,bdryMob_self (mem_sphere_zero_iff_norm.1 hp) hq1 hpq]
  · simpa [Ψ,hGx,hpα,hbα,q] using bdryMob_receiving_pos hL hβ0 hβ1
  · change (bdryMob p q (G (x : ℂ))).im = 0
    rw [hGx,bdryMob,Complex.sub_im,Complex.ofReal_im,sub_zero,
      InteractingSLE.Sec7.Prop74B.cayleyInv_of_norm_eq_one
        (by rw [norm_mul,Complex.norm_conj,hq1,mem_sphere_zero_iff_norm.1 hb,one_mul])
        (conj_mul_ne_one_of_ne hq1 hbq),Complex.ofReal_im]
  · have hlim : Tendsto G (𝓝[closure U \ {y}] y) (𝓝[≠] q) :=
      tendsto_nhdsWithin_iff.2 ⟨hGy ▸ ((hGc y hycl).mono sdiff_subset).tendsto,
        eventually_nhdsWithin_of_forall hmaps⟩
    exact (tendsto_norm_bdryMob_nhdsNE (p := p) hq1).comp hlim

end IGBlueprint.Lib.N5_4
