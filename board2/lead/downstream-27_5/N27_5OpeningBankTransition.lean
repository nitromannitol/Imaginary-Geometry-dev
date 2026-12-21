import IGBlueprint.Lib.N27_5OwnOpeningRead
import IGBlueprint.Lib.N27_5ExposedCollar

/-! The earlier-record rational bank and the actual free opening are
coordinates of the same reciprocal exterior map. Their literal
Möbius transition carries the original 25.5 odd remainder onto a
whole smaller physical launch collar. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical Real N25Bank
open QuantumZipper.CA

namespace IGBlueprint.Lib.N27_5OpeningBankTransition
open N27_5PhysicalOpening N27_5OpeningAccess N27_5OpeningBoundaryRead
open N27_5BankCharts N27_5CommonBankMatch

/-- A rational earlier-bank collar covering the actual driver admits
a genuine real transition from a sufficiently small free opening.
The composed physical map is literally the same chart on every
point of that collar. -/
theorem exists_transition {e : PlaneRay} {q ρ : ℝ} {z₀ : ℂ} {S : Set ℂ}
    (P : Protected e q z₀ ρ S) {α t r s : ℝ}
    (ht : t∈Ioo (-s) s) (hSr : s<r)
    (hTip : diskBank α (t:ℂ)=cis (-e.U q)) :
    ∃ δ>0,δ<3*P.o.R ∧ ∃ T : ℂ→ℂ,
      MapsTo T (halfDisk δ) (halfDisk s) ∧
      EqOn (actual e q z₀ α∘T) (physical e q z₀ P.o) (halfDisk δ) ∧
      ∀ x∈Ioo (-δ) δ,∃ y∈Ioo (-r) r,Tendsto T (𝓝[H] (x:ℂ)) (𝓝[H] (y:ℂ)) := by
  let o := P.o
  let T (w : ℂ) := cayleyInv ((cis α)⁻¹*o.f w)
  have hz : 0<P.target.im := by
    rcases P.target_mem with h|h
    · rw [h];simp
    · rw [mem_singleton_iff] at h;rw [h];simp
  have hF0 : o.f 0=cis (-e.U q) := by
    rw [P.o_eq]
    exact f_at_zero _ _ _ _ _ _ hz
  have hcis : cis α≠0 := exp_ne_zero _
  have hRot : (cis α)⁻¹*o.f 0=cayley (t:ℂ) := by
    rw [hF0,←hTip,diskBank,←mul_assoc,inv_mul_cancel₀ hcis,one_mul]
  have hNe : (cis α)⁻¹*o.f 0≠1 := by
    rw [hRot]
    exact cayley_ne_one (add_I_ne_zero_of_im_nonneg (by simp))
  have hT0 : T 0=(t:ℂ) := by rw [T,hRot,cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (by simp))]
  have hOD (w : ℂ) (hw : w∈ball (0:ℂ) (3*o.R)) : DifferentiableAt ℂ o.f w := by
    have hDen : w-star P.target≠0 := by
      intro he
      have hn := mem_ball_zero_iff.1 hw
      have h8 := P.valid.2.2.1
      change 8*o.R<P.target.im at h8
      rw [sub_eq_zero.1 he,norm_star] at hn
      linarith [im_le_norm P.target,P.valid.2.1]
    rw [P.o_eq]
    exact (PlaneTurn.hasDerivAt_f _ _ _ _ _ _ hDen).differentiableAt
  have hr₀ : 0<3*o.R := by linarith [P.valid.2.1]
  have hO0 := (hOD 0 (mem_ball_self hr₀)).continuousAt
  have hCG : ContinuousAt T 0 := (differentiableAt_cayleyInv hNe).continuousAt.comp (hO0.const_mul _)
  have htB : (t:ℂ)∈ball (0:ℂ) s := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt];exact ht
  have hEvent : ∀ᶠ w in 𝓝 (0:ℂ),(cis α)⁻¹*o.f w≠1 ∧ T w∈ball (0:ℂ) s :=
    ((hO0.const_mul ((cis α)⁻¹)).preimage_mem_nhds (isOpen_ne.mem_nhds hNe)).and
      (hCG.preimage_mem_nhds (by rw [hT0];exact isOpen_ball.mem_nhds htB))
  obtain ⟨ε,hε,hεGood⟩ := Metric.eventually_nhds_iff.1 hEvent
  let δ := min (3*o.R) ε/2
  have hδ : 0<δ := half_pos (lt_min hr₀ hε)
  have hδr : δ<3*o.R := (half_lt_self (lt_min hr₀ hε)).trans_le (min_le_left _ _)
  have hδε : δ<ε := (half_lt_self (lt_min hr₀ hε)).trans_le (min_le_right _ _)
  have hGood (w : ℂ) (hw : w∈ball (0:ℂ) δ) := hεGood (by
    rw [dist_zero_right]
    exact (mem_ball_zero_iff.1 hw).trans hδε)
  have hFull := N29_1.opening_full_disk (-e.U q) (-(e.U q+e.X q)) ρ P.target
    (N27_5SmallOpening.radius P.index) P.anchor hz
  have hD (w : ℂ) (hw : w∈H) : (cis α)⁻¹*o.f w∈D := by
    have h := hFull.2.mapsTo hw
    rw [show points dWin=D from isOpen_ball.interior_eq] at h
    have h' : o.f w∈D := P.o_eq.symm ▸ h
    rw [mem_ball_zero_iff,norm_mul,norm_inv,IGBlueprint.Lib.norm_cis,inv_one,one_mul]
    exact mem_ball_zero_iff.1 h'
  have hMap : MapsTo T (halfDisk δ) (halfDisk s) :=
    fun w hw=>⟨cayleyInv_mem_H (hD w hw.1),(hGood w hw.2).2⟩
  refine ⟨δ,hδ,hδr,T,hMap,?_,?_⟩
  · intro w hw
    have hDen := (hGood w hw.2).1
    have hInv : diskBank α (T w)=o.f w := by
      rw [diskBank,T,cayley_cayleyInv hDen,←mul_assoc,mul_inv_cancel₀ hcis,one_mul]
    change chart (e.inv q) (diskBank α (T w))+z₀=chart (e.inv q) (o.f w)+z₀
    rw [hInv]
  · intro x hx
    have hxB : (x:ℂ)∈ball (0:ℂ) δ := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt];exact hx
    have hxR := ball_subset_ball hδr.le hxB
    have hNorm : ‖o.f (x:ℂ)‖=1 := by rw [P.o_eq];exact f_real_norm _ _ _ _ _ _ _ hz
    have hRotNorm : ‖(cis α)⁻¹*o.f (x:ℂ)‖=1 := by
      rw [norm_mul,norm_inv,IGBlueprint.Lib.norm_cis,inv_one,one_mul,hNorm]
    have hReal : (T (x:ℂ)).im=0 := by rw [T,im_cayleyInv,hRotNorm];norm_num
    let y := (T (x:ℂ)).re
    have hY : (y:ℂ)=T (x:ℂ) := Complex.ext (by simp [y]) (by simp [hReal])
    have hyS : y∈Ioo (-s) s := by
      have hb := (hGood (x:ℂ) hxB).2
      rw [←hY,mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt] at hb
      exact hb
    have hAt : ContinuousAt T (x:ℂ) :=
      (differentiableAt_cayleyInv (hGood _ hxB).1).continuousAt.comp ((hOD _ hxR).continuousAt.const_mul _)
    have hT : Tendsto T (𝓝[H] (x:ℂ)) (𝓝[H] (y:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · rw [hY]
        exact hAt.tendsto.mono_left nhdsWithin_le_nhds
      · exact self_mem_nhdsWithin.mono fun z hz=>cayleyInv_mem_H (hD z hz)
    exact ⟨y,⟨by linarith [hyS.1],by linarith [hyS.2]⟩,hT⟩

/-- Transport the literal recorded odd correction, with the actual
common and individual harmonic representatives, onto the free
opening. The real transition and the compact bound are from the
same earlier-record rational collar. -/
theorem exists_opening_remainder {e : PlaneRay} {q ρ : ℝ} {z₀ : ℂ}
    {W A B : Window} {S : Set ℂ} (P : Protected e q z₀ ρ S)
    {M M₀ : Fld W} {m m₀ : ℂ→ℝ} (hBA : B≤A) (hBW : B≤W)
    (hm : Harmonic (points B) m) (hm₀ : Harmonic (points A) m₀)
    (hM : Represents M (points B) m) (hM₀ : Represents M₀ (points A) m₀)
    {α t r : ℝ} (ht : t∈Ioo (-r) r) (hTip : diskBank α (t:ℂ)=cis (-e.U q))
    (hBank : MapsTo (actual e q z₀ α) (halfDisk r) (points B))
    (hOdd : OddAcrossHyp[r,hvalue (M-M₀)∘actual e q z₀ α]) :
    ∃ δ>0,δ<3*P.o.R ∧
      (∃ C : ℝ,∀ w∈halfDisk δ,|m (physical e q z₀ P.o w)-m₀ (physical e q z₀ P.o w)|≤C) ∧
      ∀ t∈Ioo (-δ) δ,Tendsto (fun w=>m (physical e q z₀ P.o w)-m₀ (physical e q z₀ P.o w)) (𝓝[H] (t:ℂ)) (𝓝 0) := by
  have ht' : |t|<r := abs_lt.2 ht
  let s := (|t|+r)/2
  have hs : s<r := by dsimp [s];linarith
  have hts : t∈Ioo (-s) s := abs_lt.1 (show |t|<s by dsimp [s];linarith)
  obtain ⟨δ,hδ,hδr,T,hMap,hEq,hAccess⟩ := exists_transition P hts hs hTip
  obtain ⟨hBound,hZero⟩ := transported_union_remainder hBA hBW hm hm₀ hM hM₀ hs hBank hOdd hMap hEq hAccess
  exact ⟨δ,hδ,hδr,hBound,hZero⟩

end IGBlueprint.Lib.N27_5OpeningBankTransition

#print axioms IGBlueprint.Lib.N27_5OpeningBankTransition.exists_transition
#print axioms IGBlueprint.Lib.N27_5OpeningBankTransition.exists_opening_remainder
