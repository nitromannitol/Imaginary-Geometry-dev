import IGBlueprint.Lib.N4_6ForwardCoord
import IGBlueprint.Lib.N4_6ActualRotation

/-! The common normalized forward boundary coordinate tends to zero at the
matched opening. Its increasing order identifies a full real interval
between the opening and any later genuine forward bank point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ForwardLimit

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6BankAccess
open IGBlueprint.Lib.N4_6CommonRotation IGBlueprint.Lib.N4_6ReceiveCoord
open IGBlueprint.Lib.N4_6ForwardCoord IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar)
open QuantumZipper.CA

/-- At any sufficiently nearby genuine forward-bank point the disk value
read in the reflected opening chart is the physical boundary value. -/
theorem forward_opening_limit {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hcontact : pt (a.η t) = A.f (realPt x))
    {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H)
    {ψ G : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    {r : ℝ} (hr : 0 < r)
    (hPc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar))
    (hPm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hGc : ContinuousOn G (ball (0 : ℂ) r))
    (hGe : EqOn G (ψ ∘ postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H))
    {β γ : ℂ} (hβ0 : β*G 0 = -1) (hγ0 : -γ ≠ 1)
    {Y : Set ℝ} (hY : Y ⊆ forward C s x)
    (hcol : ∀ y ∈ Y, ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ U)
    (hfinite : ∀ y ∈ Y, ∀ w : ℂ, Tendsto ψ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 w) → γ*(β*w) ≠ 1) :
    Tendsto (realValue (receiveCoord β γ ψ)) (𝓝[Y] x) (𝓝 0) := by
  obtain ⟨p,hplim,hp⟩ := exists_bank_access hC hA hx hg hW h0 ht0 ht hrec hcontact
  have hpC := (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
    (hplim.mono_left (nhdsWithin_mono x hY))
  rw [ofReal_zero] at hpC
  have hGlim := ((hGc _ (mem_ball_self hr)).continuousAt (ball_mem_nhds _ hr)).tendsto.comp hpC
  have hrot : Tendsto (fun y : ℝ => γ*(β*G (p y))) (𝓝[Y] x) (𝓝 (γ*(β*G 0))) :=
    (hGlim.const_mul β).const_mul γ
  rw [hβ0,mul_neg_one] at hrot
  have hclim := (differentiableAt_cayleyInv hγ0).continuousAt.tendsto.comp hrot
  have hzero := hclim.sub_const (cayleyInv (-γ))
  rw [sub_self] at hzero
  have hRe := continuous_re.continuousAt.tendsto.comp hzero
  rw [zero_re] at hRe
  refine hRe.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hpC.eventually (ball_mem_nhds (0 : ℂ) hr)] with y hy hyP
  obtain ⟨ε,hε,hεcol⟩ := hcol y hy
  obtain ⟨w,hw⟩ := disk_bank_limit hU hUH hψ hε hεcol
  have he := extension_at_access hUH hPc hPm hGc hGe hyP (hp y (hY hy)).2.2 hw
  have hQlim : Tendsto (receiveCoord β γ ψ) (𝓝[QuantumZipper.H] (y : ℂ))
      (𝓝 (cayleyInv (γ*(β*w))-cayleyInv (-γ))) :=
    ((differentiableAt_cayleyInv (hfinite y hy w hw)).continuousAt.tendsto.comp
      ((hw.const_mul β).const_mul γ)).sub_const _
  haveI : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot y
  change (cayleyInv (γ*(β*G (p y)))-cayleyInv (-γ)).re = realValue (receiveCoord β γ ψ) y
  rw [he,realValue,Tendsto.limUnder_eq hQlim]

/-- Rightward real boundary values are positive and fill the interval from
zero to the value at any chosen forward endpoint. -/
theorem right_forward_range {f : ℝ → ℝ} {x b : ℝ} (hxb : x < b)
    (hc : ContinuousOn f (Ioo x b)) (hm : StrictMonoOn f (Ioo x b))
    (hl : Tendsto f (𝓝[Ioo x b] x) (𝓝 0)) :
    (∀ y ∈ Ioo x b, 0 < f y) ∧
    ∀ y ∈ Ioo x b, Ioo (0 : ℝ) (f y) ⊆ f '' Ioo x y := by
  have hnear {y : ℝ} (hy : y ∈ Ioo x b) {v : ℝ} (hv : 0 < v) :
      ∃ z ∈ Ioo x y, f z < v := by
    have hcl : x ∈ closure (Ioo x y) := by rw [closure_Ioo hy.1.ne]; exact ⟨le_rfl,hy.1.le⟩
    haveI : (𝓝[Ioo x y] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlim := hl.mono_left (nhdsWithin_mono x (Ioo_subset_Ioo_right hy.2.le))
    have hs : ∀ᶠ z in 𝓝[Ioo x y] x, z ∈ Ioo x y := self_mem_nhdsWithin
    exact (hs.and (hlim.eventually (Iio_mem_nhds hv))).exists
  have hnon (y : ℝ) (hy : y ∈ Ioo x b) : 0 ≤ f y := by
    have hcl : x ∈ closure (Ioo x y) := by rw [closure_Ioo hy.1.ne]; exact ⟨le_rfl,hy.1.le⟩
    haveI : (𝓝[Ioo x y] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    apply le_of_tendsto (hl.mono_left (nhdsWithin_mono x (Ioo_subset_Ioo_right hy.2.le)))
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hm (Ioo_subset_Ioo_right hy.2.le hz) hy hz.2).le
  refine ⟨?_,?_⟩
  · intro y hy
    let z := (x+y)/2
    have hz : z ∈ Ioo x y := by dsimp [z]; exact ⟨by linarith [hy.1],by linarith [hy.1]⟩
    exact (hnon z (Ioo_subset_Ioo_right hy.2.le hz)).trans_lt (hm (Ioo_subset_Ioo_right hy.2.le hz) hy hz.2)
  · intro y hy v hv
    obtain ⟨z,hz,hzv⟩ := hnear hy hv.1
    have hsub : Icc z y ⊆ Ioo x b := fun w hw => ⟨hz.1.trans_le hw.1,hw.2.trans_lt hy.2⟩
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc hz.2.le (hc.mono hsub) (show v ∈ Icc (f z) (f y) from ⟨hzv.le,hv.2.le⟩)
    have hwy : w < y := lt_of_le_of_ne hw.2 (by intro h; rw [h] at he; linarith [hv.2])
    exact ⟨w,⟨hz.1.trans_le hw.1,hwy⟩,he⟩


/-- Leftward boundary values are negative and fill the interval from the
value at a chosen forward endpoint to the opening zero. -/
theorem left_forward_range {f : ℝ → ℝ} {b x : ℝ} (hbx : b < x)
    (hc : ContinuousOn f (Ioo b x)) (hm : StrictMonoOn f (Ioo b x))
    (hl : Tendsto f (𝓝[Ioo b x] x) (𝓝 0)) :
    (∀ y ∈ Ioo b x, f y < 0) ∧
    ∀ y ∈ Ioo b x, Ioo (f y) (0 : ℝ) ⊆ f '' Ioo y x := by
  have hnear {y : ℝ} (hy : y ∈ Ioo b x) {v : ℝ} (hv : v < 0) :
      ∃ z ∈ Ioo y x, v < f z := by
    have hcl : x ∈ closure (Ioo y x) := by rw [closure_Ioo hy.2.ne]; exact ⟨hy.2.le,le_rfl⟩
    haveI : (𝓝[Ioo y x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlim := hl.mono_left (nhdsWithin_mono x (Ioo_subset_Ioo_left hy.1.le))
    have hs : ∀ᶠ z in 𝓝[Ioo y x] x, z ∈ Ioo y x := self_mem_nhdsWithin
    exact (hs.and (hlim.eventually (Ioi_mem_nhds hv))).exists
  have hnon (y : ℝ) (hy : y ∈ Ioo b x) : f y ≤ 0 := by
    have hcl : x ∈ closure (Ioo y x) := by rw [closure_Ioo hy.2.ne]; exact ⟨hy.2.le,le_rfl⟩
    haveI : (𝓝[Ioo y x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hl.mono_left (nhdsWithin_mono x (Ioo_subset_Ioo_left hy.1.le)))
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hm hy (Ioo_subset_Ioo_left hy.1.le hz) hz.1).le
  refine ⟨?_,?_⟩
  · intro y hy
    let z := (x+y)/2
    have hz : z ∈ Ioo y x := by dsimp [z]; exact ⟨by linarith [hy.2],by linarith [hy.2]⟩
    exact (hm hy (Ioo_subset_Ioo_left hy.1.le hz) hz.1).trans_le (hnon z (Ioo_subset_Ioo_left hy.1.le hz))
  · intro y hy v hv
    obtain ⟨z,hz,hzv⟩ := hnear hy hv.2
    have hsub : Icc y z ⊆ Ioo b x := fun w hw => ⟨hy.1.trans_le hw.1,hw.2.trans_lt hz.2⟩
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc hz.1.le (hc.mono hsub) (show v ∈ Icc (f y) (f z) from ⟨hv.1.le,hzv.le⟩)
    have hwy : y < w := lt_of_le_of_ne hw.1 (by intro h; rw [← h] at he; linarith [hv.1])
    exact ⟨w,⟨hwy,hw.2.trans_lt hz.2⟩,he⟩

end IGBlueprint.Lib.N4_6ForwardLimit
