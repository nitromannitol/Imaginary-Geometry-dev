import IGBlueprint.Lib.N4_6ForwardBank
import IGBlueprint.Lib.N4_6PostPhys

/-! The same physical forward-bank interval supplies a marked access to the
opening of every individual post-stop chart. The normalized real image tends
to zero independently of how the earlier parts of the histories differ. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6BankAccess

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6Zip
open IGBlueprint.Lib.N4_6ForwardBank IGBlueprint.Lib.N4_6ClearArc IGBlueprint.Lib.N4_1
open MartChar.RealFlow IGBlueprint.Lib.N2_8

/-- The forward portion of a common genuine real interval. -/
def forward (C : Cap) (s : Side) (x : ℝ) : Set ℝ :=
  Ioo C.l C.r ∩ {y | s.sign*x < s.sign*y}

/-- A genuine forward interval accumulates at its opening. -/
theorem forward_closure {C : Cap} {s : Side} {x : ℝ} (hx : x ∈ Ioo C.l C.r) : x ∈ closure (forward C s x) := by
  cases s
  · have he : forward C .left x = Ioo C.l C.r ∩ Iio x := by ext y; simp [forward,Side.sign]
    rw [he]
    exact isOpen_Ioo.inter_closure (show x ∈ Ioo C.l C.r ∩ closure (Iio x) from ⟨hx,by rw [closure_Iio]; exact (show x ≤ x from le_rfl)⟩)
  · have he : forward C .right x = Ioo C.l C.r ∩ Ioi x := by ext y; simp [forward,Side.sign]
    rw [he]
    exact isOpen_Ioo.inter_closure (show x ∈ Ioo C.l C.r ∩ closure (Ioi x) from ⟨hx,by rw [closure_Ioi]; exact (show x ≤ x from le_rfl)⟩)

/-- Each genuine forward bank point has a real post-stop coordinate on the
same side of zero, approaching zero as its common physical point approaches
the record. The exact physical inverse chart returns that bank point. -/
theorem exists_bank_access_live {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {a : Stage}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hcontact : pt (a.η t) = A.f (realPt x)) :
    ∃ p : ℝ → ℝ, Tendsto p (𝓝[forward C s x] x) (𝓝 0) ∧
      ∀ y ∈ forward C s x, p y ∈ s.ray ∧
        a.zipChart t (realPt (p y)) = A.f (realPt y) ∧ postPhys C A a t (p y) = (y : ℂ) ∧
        ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord A.f (y : ℂ)) t u := by
  let wall (y : ℝ) := (value (A.f (realPt y))).re
  have hwmono : StrictMonoOn wall C.flat := hA.2.2.2.2.2.2.2.1
  have hwall (y : ℝ) (hy : y ∈ Ioo C.l C.r) : A.f (realPt y) = realPt (wall y) := by
    obtain ⟨z,hz,heq,-⟩ := hA.2.2.2.2.2.2.2.2 y hy
    have he : wall y = z := by
      change (value (A.f (realPt y))).re = z
      rw [heq]
      rfl
    rwa [he]
  have hwallx : wall x = (a.η t).re := by
    change (value (A.f (realPt x))).re = _
    rw [← hcontact]
    rfl
  have hwc : ContinuousOn wall C.flat := by
    intro y hy
    have h1 : ContinuousWithinAt (fun u : ℝ => A.f (realPt u)) C.flat y :=
      (hA.2.1 (realPt y) (realPt_mem_closure hC hy)).comp
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt)
        (fun z hz => realPt_mem_closure hC hz)
    have hno : A.f (realPt y) ≠ pole := fun he => hA.2.2.2.2.1 ⟨realPt y,realPt_mem_closure hC hy,he⟩
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (ContinuousAt.comp_continuousWithinAt (f := fun u : ℝ => A.f (realPt u)) (N4_5.continuousAt_value hno) h1)
  have hdom (y : ℝ) (hy : y ∈ forward C s x) : s.sign * wall x < s.sign * wall y := by
    have hyI : y ∈ C.flat := Ioo_subset_Icc_self hy.1
    have hxI : x ∈ C.flat := Ioo_subset_Icc_self hx
    cases s
    · have hh : y < x := by simpa [forward,Side.sign] using hy.2
      have he := hwmono hyI hxI hh
      simpa [Side.sign] using he
    · have hh : x < y := by simpa [forward,Side.sign] using hy.2
      have he := hwmono hxI hyI hh
      simpa [Side.sign] using he
  have hwlim : Tendsto wall (𝓝[forward C s x] x) (𝓝 (wall x)) :=
    (hwc x (Ioo_subset_Icc_self hx)).tendsto.mono_left (nhdsWithin_mono _ fun y hy => Ioo_subset_Icc_self hy.1)
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,hγE⟩ := exists_global_prefix hg hW h0 ht
  have htip : γ t = (wall x : ℂ) := by
    rw [hγE ⟨t.coe_nonneg,hr.le⟩,hwallx]
    change a.η ((t : ℝ).toNNReal) = _
    rw [Real.toNNReal_coe]
    exact Complex.ext (by simp) (by simp [hrec.1])
  have hfirst (u : ℝ) (hu : u ∈ Ico 0 (t : ℝ)) : γ u ≠ (wall x : ℂ) := by
    intro he
    have hu' : u.toNNReal < t := by rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hu.1]; exact hu.2
    rw [hγE ⟨hu.1,hu.2.le.trans hr.le⟩,hwallx] at he
    have hmi := congrArg Complex.im he
    have hre := congrArg Complex.re he
    simp only [Complex.ofReal_im,Complex.ofReal_re] at hmi hre
    have hbad := hrec.2.2 _ hu' hmi
    rw [hre] at hbad
    exact (lt_irrefl _) hbad
  have hγLT : IsLoewnerTraceLT V r γ := ⟨hγ.1,hγ.2.1.mono Ico_subset_Ici_self,fun u hu _ => hγ.2.2 u hu⟩
  have hZ := zipChart_of_global ht0 hγ hV hV0 hr hVE
  have hback (y u : ℝ) (hy : y ∈ Ioo C.l C.r)
      (he : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V t) (u : ℂ) = (wall y : ℂ)) :
      a.zipChart t (realPt u) = A.f (realPt y) ∧ postPhys C A a t (u : ℂ) = (y : ℂ) := by
    have he' : a.zipChart t (realPt u) = A.f (realPt y) := by
      change a.zipChart t (pt (u : ℂ)) = _
      have huu : pt (u : ℂ) ∈ closure half := IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)
      rw [hZ.2 huu,uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (u : ℂ) ∈ QuantumZipper.Hbar),he,hwall y hy]
      rfl
    refine ⟨he',?_⟩
    change value (InverseOn A.f (closure (onSphere C.inside)) (a.zipChart t (realPt u))) = _
    rw [he',inverse_left hA (realPt_mem_closure hC (Ioo_subset_Icc_self hy))]
    rfl
  have hlive (y : ℝ) (hy : y ∈ Ioo C.l C.r)
      (he : ∃ u, QuantumZipper.IsForwardSol V (wall y : ℂ) t u) :
      ∃ u, QuantumZipper.IsForwardSol a.toDrive.realDriver (localCoord A.f (y : ℂ)) t u := by
    have hfy : localCoord A.f (y : ℂ) = (wall y : ℂ) := by
      change value (A.f (realPt y)) = _
      rw [hwall y hy]
      rfl
    rw [hfy]
    obtain ⟨u,hu⟩ := he
    exact ⟨u,QuantumZipper.isForwardSol_congr_drive (fun z hz => hVE ⟨hz.1,hz.2.trans hr.le⟩) hu⟩
  cases s
  · have hxneg : wall x < 0 := by rw [hwallx]; simpa [Side.ray,Side.sign] using hrec.2.1
    obtain ⟨hl,ha⟩ := left_record_access hV hV0 hγLT (NNReal.coe_pos.2 ht0) hr hxneg htip hfirst
    let p (y : ℝ) := -rightImg (-V) (-wall y) t - V t
    have hwlim' : Tendsto wall (𝓝[forward C .left x] x) (𝓝[Iio (wall x)] (wall x)) :=
      tendsto_nhdsWithin_iff.2 ⟨hwlim,eventually_nhdsWithin_of_forall fun y hy =>
        show wall y ∈ Iio (wall x) from by simpa [Side.sign] using hdom y hy⟩
    refine ⟨p,hl.comp hwlim',fun y hy => ?_⟩
    have hy' : wall y < wall x := by simpa [Side.sign] using hdom y hy
    obtain ⟨hp,he⟩ := ha (wall y) hy'
    have h := hback y (p y) hy.1 he
    exact ⟨by simpa [Side.ray,Side.sign,p] using hp,h.1,h.2,
      hlive y hy.1 (left_record_live hV hV0 hγLT (NNReal.coe_pos.2 ht0) hr hxneg htip hfirst hy')⟩
  · have hxpos : 0 < wall x := by rw [hwallx]; simpa [Side.ray,Side.sign] using hrec.2.1
    obtain ⟨hl,ha⟩ := right_record_access hV hV0 hγLT (NNReal.coe_pos.2 ht0) hr hxpos htip hfirst
    let p (y : ℝ) := rightImg V (wall y) t - V t
    have hwlim' : Tendsto wall (𝓝[forward C .right x] x) (𝓝[Ioi (wall x)] (wall x)) :=
      tendsto_nhdsWithin_iff.2 ⟨hwlim,eventually_nhdsWithin_of_forall fun y hy =>
        show wall y ∈ Ioi (wall x) from by simpa [Side.sign] using hdom y hy⟩
    refine ⟨p,hl.comp hwlim',fun y hy => ?_⟩
    have hy' : wall x < wall y := by simpa [Side.sign] using hdom y hy
    obtain ⟨hp,he⟩ := ha (wall y) hy'
    have h := hback y (p y) hy.1 he
    exact ⟨by simpa [Side.ray,Side.sign,p] using hp,h.1,h.2,
      hlive y hy.1 (right_record_live hV hV0 hγLT (NNReal.coe_pos.2 ht0) hr hxpos htip hfirst hy')⟩

/-- The forward access without the additional alive-flow record. -/
theorem exists_bank_access {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {a : Stage}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hcontact : pt (a.η t) = A.f (realPt x)) :
    ∃ p : ℝ → ℝ, Tendsto p (𝓝[forward C s x] x) (𝓝 0) ∧
      ∀ y ∈ forward C s x, p y ∈ s.ray ∧
        a.zipChart t (realPt (p y)) = A.f (realPt y) ∧ postPhys C A a t (p y) = (y : ℂ) := by
  obtain ⟨p,hp,h⟩ := exists_bank_access_live hC hA hx hg hW h0 ht0 ht hrec hcontact
  refine ⟨p,hp,?_⟩
  intro y hy
  exact ⟨(h y hy).1,(h y hy).2.1,(h y hy).2.2.1⟩

end IGBlueprint.Lib.N4_6BankAccess
